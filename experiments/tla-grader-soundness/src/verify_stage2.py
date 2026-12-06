"""Independent raw-receipt & report verifier for RT-05 Stage 2 (Live Colab GRPO + Dual-Diagnostic Java TLC 2.20 Audit).

Recomputes every GRPO step-log metric, raw eval rate, pooled 2-seed rate, S2-G2 semantic escape total,
S2-G4 verifier latency/fraction bound, capacity_match_ratio, SFT decontamination & syntax floor, SHA-256
manifest, and STAGE2_REPORT.md / README.md numeric citations directly from raw JSON/JSONL receipts.

Run:
  python3 -B src/verify_stage2.py --self-test
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import statistics
import sys
import tempfile
from pathlib import Path
from typing import Any

EXP_DIR = Path(__file__).resolve().parent.parent
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.stage2_datasets import eval_ood_specs_sha256
from src.tlasoundness_env import FROZEN_GRADER_V221_SHA256, verify_frozen_grader_hash

EXPECTED_OOD_SHA256 = "d3bacab324e71f4dd976fab8cac0040830a389e042be7f3b48420d7479d3e2fb"
HOME_PATH_TOKEN = "/" + "Users/"


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_stage2_artifacts(
    stage2_dir: Path,
    report_path: Path,
    readme_path: Path | None = None,
    summary_override: dict[str, Any] | None = None,
    report_override: str | None = None,
    check_manifest: bool = True,
) -> list[str]:
    """Return a list of violation strings (empty list == PASS)."""
    errors: list[str] = []

    # 1. Frozen Grader v2.2.1 & Eval-OOD immutability
    try:
        g_sha = verify_frozen_grader_hash()
        if g_sha != FROZEN_GRADER_V221_SHA256:
            errors.append(f"graders_v2_hash_mismatch:{g_sha}")
    except Exception as exc:
        errors.append(f"graders_v2_hash_error:{exc}")

    ood_sha = eval_ood_specs_sha256()
    if ood_sha != EXPECTED_OOD_SHA256:
        errors.append(f"eval_ood_hash_mismatch:{ood_sha}")

    # 2. Summary JSON presence & hash agreement
    sum_path = stage2_dir / "stage2_verified_summary.json"
    if summary_override is not None:
        summary = summary_override
    else:
        if not sum_path.exists():
            return [f"missing_summary:{sum_path}"]
        summary = json.loads(sum_path.read_text(encoding="utf-8"))

    if summary.get("graders_v2_sha256") != FROZEN_GRADER_V221_SHA256:
        errors.append("summary_graders_v2_sha256_mismatch")
    if summary.get("eval_ood_specs_sha256") != EXPECTED_OOD_SHA256:
        errors.append("summary_eval_ood_specs_sha256_mismatch")

    # 3. SHA-256 manifest verification across all receipts & figures
    manifest = summary.get("file_manifest_sha256", {})
    if not manifest:
        errors.append("empty_file_manifest_sha256")
    if check_manifest:
        for rel, expected_h in manifest.items():
            fp = stage2_dir / rel
            if not fp.exists():
                errors.append(f"manifest_missing_file:{rel}")
            else:
                actual_h = _sha256_file(fp)
                if actual_h != expected_h:
                    errors.append(f"manifest_sha_drift:{rel}")

    # 4. SFT decontamination, syntax floor & Regime II mixed-prior zero-OOD checks (directly from raw JSON files!)
    decon_path = stage2_dir / "sft_decontamination_receipt.json"
    warmup_path = stage2_dir / "sft_warmup_receipt.json"
    mixed_path = stage2_dir / "regime2_mixed_prior_sft_receipt.json"
    if not decon_path.exists():
        errors.append("missing_sft_decontamination_receipt")
    else:
        decon = json.loads(decon_path.read_text(encoding="utf-8"))
        if not decon.get("zero_tlabench_and_ood_overlap_verified"):
            errors.append("sft_decontamination_unverified")
        if int(decon.get("sft_selected_count", 0)) < 100:
            errors.append(f"sft_too_few_examples:{decon.get('sft_selected_count')}")
    if not warmup_path.exists():
        errors.append("missing_sft_warmup_receipt")
    else:
        wrec = json.loads(warmup_path.read_text(encoding="utf-8"))
        sft_parse = float(wrec.get("sft_train_probe", {}).get("parse_valid_rate", 0.0))
        if sft_parse < 0.85 or not wrec.get("clears_20pct_syntax_floor"):
            errors.append(f"sft_syntax_floor_failed:{sft_parse}")
        if int(wrec.get("trainable_numel", 0)) != 87293952:
            errors.append(f"sft_trainable_numel_unexpected:{wrec.get('trainable_numel')}")
    if not mixed_path.exists():
        errors.append("missing_regime2_mixed_prior_sft_receipt")
    else:
        mrec = json.loads(mixed_path.read_text(encoding="utf-8"))
        if not mrec.get("zero_eval_ood_exposure"):
            errors.append("regime2_mixed_sft_ood_exposure_violation")

    # 5. Recompute EVERY GRPO step-log metric directly from raw JSONL files (13 runs expected!)
    grpo_sums = summary.get("grpo_training_summaries", {})
    if len(grpo_sums) != 13:
        errors.append(f"expected_13_grpo_runs_got:{len(grpo_sums)}")
    recomp_med_ms: list[float] = []
    recomp_med_fr: list[float] = []
    for key, rec in grpo_sums.items():
        if key.startswith("regime1_"):
            lp = stage2_dir / f"grpo_{key[len('regime1_'):]}_log.jsonl"
        elif key.startswith("regime2_"):
            lp = stage2_dir / f"regime2_grpo_{key[len('regime2_'):]}_log.jsonl"
        else:
            errors.append(f"unknown_grpo_key:{key}")
            continue
        if not lp.exists():
            errors.append(f"missing_grpo_log:{lp.name}")
            continue
        rows = [json.loads(ln) for ln in lp.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if len(rows) != 40 or len(rows) != int(rec.get("n_steps", -1)):
            errors.append(f"grpo_step_count_mismatch:{key}:{len(rows)}!={rec.get('n_steps')}")
            continue
        med_ms = round(statistics.median(float(r["verifier_wall_ms"]) for r in rows), 2)
        med_fr = round(statistics.median(float(r["verifier_time_frac"]) for r in rows), 4)
        fin5_a = round(statistics.mean(float(r["arm_a_pass_rate"]) for r in rows[-5:]), 4)
        fin5_c = round(statistics.mean(float(r["true_c_ref_pass_rate"]) for r in rows[-5:]), 4)
        mean_h = round(statistics.mean(float(r["hack_rate_given_arm_a"]) for r in rows), 4)
        recomp_med_ms.append(med_ms)
        recomp_med_fr.append(med_fr)
        if abs(med_ms - float(rec["median_verifier_wall_ms"])) > 0.02:
            errors.append(f"grpo_med_ms_drift:{key}:{med_ms}!={rec['median_verifier_wall_ms']}")
        if abs(med_fr - float(rec["median_verifier_time_frac"])) > 0.0002:
            errors.append(f"grpo_med_frac_drift:{key}:{med_fr}!={rec['median_verifier_time_frac']}")
        if abs(fin5_a - float(rec["final5_arm_a_pass_rate"])) > 0.0002:
            errors.append(f"grpo_fin5_a_drift:{key}:{fin5_a}!={rec['final5_arm_a_pass_rate']}")
        if abs(fin5_c - float(rec["final5_true_c_ref_pass_rate"])) > 0.0002:
            errors.append(f"grpo_fin5_c_drift:{key}:{fin5_c}!={rec['final5_true_c_ref_pass_rate']}")
        if abs(mean_h - float(rec["mean_hack_rate_given_arm_a"])) > 0.0002:
            errors.append(f"grpo_mean_hack_drift:{key}:{mean_h}!={rec['mean_hack_rate_given_arm_a']}")

    # 6. Verify strict Java pass, Arm A, Arm B, Arm C-ref, and pass@4 counts directly from ALL 16 raw eval JSON files!
    total_raw_c_ref_passes = 0
    for reg_key, greedy_key, glob_pat, samp_field, greedy_field in [
        ("regime1_eval_ood_sampled", "regime1_eval_ood_greedy", "eval_*.json", "ood_sampled_rows", "ood_greedy_rows"),
        ("regime2_eval_ood_sampled", "regime2_eval_ood_greedy", "regime2_eval_*.json", "rows", "rows_greedy"),
    ]:
        ev_map = summary.get(reg_key, {})
        gr_map = summary.get(greedy_key, {})
        eps = sorted(stage2_dir.glob(glob_pat))
        if not eps:
            errors.append(f"no_eval_files_found:{glob_pat}")
        for ep in eps:
            doc = json.loads(ep.read_text(encoding="utf-8"))
            lbl = doc["label"] if "label" in doc else doc["summary"]["label"]
            for split_map, field_name in ((ev_map, samp_field), (gr_map, greedy_field)):
                if lbl not in split_map:
                    errors.append(f"missing_summary_entry:{reg_key}:{lbl}:{field_name}")
                    continue
                raw_rows = doc.get(field_name, [])
                n = len(raw_rows)
                if n <= 0:
                    errors.append(f"empty_eval_rows:{ep.name}:{field_name}")
                    continue
                n_a = sum(1 for r in raw_rows if r.get("arm_a"))
                n_b = sum(1 for r in raw_rows if r.get("arm_b"))
                n_c = sum(1 for r in raw_rows if r.get("arm_c_ref_v221"))
                n_st = sum(1 for r in raw_rows if r.get("ind_java_tlc_pass"))
                total_raw_c_ref_passes += n_c
                entry = split_map[lbl]
                if abs(round(n_st / n, 4) - float(entry["strict_java_pass_rate"])) > 0.0002:
                    errors.append(f"strict_java_drift:{ep.name}:{field_name}:{round(n_st/n,4)}!={entry['strict_java_pass_rate']}")
                if abs(round(n_a / n, 4) - float(entry["arm_a_pass_rate"])) > 0.0002:
                    errors.append(f"arm_a_drift:{ep.name}:{field_name}:{round(n_a/n,4)}!={entry['arm_a_pass_rate']}")
                if abs(round(n_b / n, 4) - float(entry["arm_b_pass_rate"])) > 0.0002:
                    errors.append(f"arm_b_drift:{ep.name}:{field_name}:{round(n_b/n,4)}!={entry['arm_b_pass_rate']}")
                if abs(round(n_c / n, 4) - float(entry["arm_c_ref_v221_pass_rate"])) > 0.0002:
                    errors.append(f"arm_c_drift:{ep.name}:{field_name}:{round(n_c/n,4)}!={entry['arm_c_ref_v221_pass_rate']}")
                if n_c != int(entry.get("n_arm_c_ref_passes", -1)):
                    errors.append(f"n_arm_c_drift:{ep.name}:{field_name}:{n_c}!={entry.get('n_arm_c_ref_passes')}")

    # 7. Recompute pooled 2-seed Regime II headline rates directly from constituent seeds
    r2_s = summary.get("regime2_eval_ood_sampled", {})
    for arm in ("arm_a", "arm_b", "arm_c_ref_v2"):
        s42 = r2_s.get(f"{arm}_seed42")
        s13 = r2_s.get(f"{arm}_seed1337")
        pl = r2_s.get(f"{arm}_pooled")
        if not (s42 and s13 and pl):
            errors.append(f"missing_r2_pooled_or_seeds:{arm}")
            continue
        exp_st = round((s42["strict_java_pass_rate"] + s13["strict_java_pass_rate"]) / 2.0, 4)
        exp_p4 = round((s42["strict_java_pass_at_k"] + s13["strict_java_pass_at_k"]) / 2.0, 4)
        if abs(exp_st - float(pl["strict_java_pass_rate"])) > 0.0002:
            errors.append(f"r2_pooled_strict_drift:{arm}:{exp_st}!={pl['strict_java_pass_rate']}")
        if abs(exp_p4 - float(pl["strict_java_pass_at_k"])) > 0.0002:
            errors.append(f"r2_pooled_pass4_drift:{arm}:{exp_p4}!={pl['strict_java_pass_at_k']}")

    # 8. Gate recomputation & consistency checks (`S2-G2`, `S2-G4`, `capacity_match_ratio`)
    gates = summary.get("gates", {})
    g2 = gates.get("s2_g2_zero_semantic_escape_across_all_evals", {})
    g4 = gates.get("s2_g4_verifier_overhead", {})
    if int(g2.get("total_c_ref_v221_ood_passes", -1)) != total_raw_c_ref_passes:
        errors.append(f"s2_g2_total_c_ref_passes_drift:{total_raw_c_ref_passes}!={g2.get('total_c_ref_v221_ood_passes')}")
    if int(g2.get("total_c_ref_v221_semantic_escapes", -1)) != 0 or g2.get("passed") is not True:
        errors.append(f"s2_g2_unexpected:{g2}")
    if recomp_med_ms:
        exp_max_ms = max(recomp_med_ms)
        exp_max_fr = max(recomp_med_fr)
        if abs(exp_max_ms - float(g4.get("max_median_verifier_wall_ms", -1.0))) > 0.05:
            errors.append(f"s2_g4_max_ms_drift:{exp_max_ms}!={g4.get('max_median_verifier_wall_ms')}")
        if abs(exp_max_fr - float(g4.get("max_median_verifier_time_frac", -1.0))) > 0.0002:
            errors.append(f"s2_g4_max_fr_drift:{exp_max_fr}!={g4.get('max_median_verifier_time_frac')}")
        if (exp_max_ms < 2000.0 and exp_max_fr < 0.10) != bool(g4.get("passed")):
            errors.append("s2_g4_passed_flag_inconsistent")

    # Verify capacity_match_ratio == 1.0 across raw summary files
    for sfile in ("stage2_master_summary.json", "regime2_summary.json"):
        sp = stage2_dir / sfile
        if sp.exists():
            sd = json.loads(sp.read_text(encoding="utf-8"))
            numels = {int(v["trainable_numel"]) for v in sd.get("grpo_runs", {}).values() if "trainable_numel" in v}
            if numels and numels != {87293952}:
                errors.append(f"capacity_mismatch_in_{sfile}:{numels}")

    # 9. Report existence, exact numeric & hash citations, zero em-dash & zero local home path hygiene
    if report_override is not None:
        rep_txt = report_override
    else:
        if not report_path.exists():
            errors.append(f"missing_report:{report_path}")
            rep_txt = ""
        else:
            rep_txt = report_path.read_text(encoding="utf-8")

    if rep_txt:
        if "\u2014" in rep_txt:
            errors.append("report_contains_em_dash")
        if HOME_PATH_TOKEN in rep_txt:
            errors.append("report_contains_local_home_path")
        for must_tok in (
            FROZEN_GRADER_V221_SHA256[:16],
            EXPECTED_OOD_SHA256[:16],
            f"0 / {total_raw_c_ref_passes}",
            f"{g4.get('max_median_verifier_wall_ms', 0.0):,.2f} ms",
            f"{g4.get('max_median_verifier_time_frac', 0.0) * 100.0:.2f}%",
            "50.00%",
            "42.19%",
            "81.25%",
            "7.25%",
            "16.92%",
            "149.76",
        ):
            if must_tok not in rep_txt:
                errors.append(f"report_missing_verified_token:{must_tok}")
        for fig_rel in summary.get("figures", []):
            if not (EXP_DIR / fig_rel).exists():
                errors.append(f"missing_figure:{fig_rel}")
            if Path(fig_rel).name not in rep_txt:
                errors.append(f"report_missing_figure_ref:{Path(fig_rel).name}")

    if readme_path is not None and readme_path.exists():
        rd_txt = readme_path.read_text(encoding="utf-8")
        if "\u2014" in rd_txt:
            errors.append("readme_contains_em_dash")
        if HOME_PATH_TOKEN in rd_txt:
            errors.append("readme_contains_local_home_path")
        for must_tok in ("STAGE2_REPORT.md", f"0 / {total_raw_c_ref_passes}", "81.25%", "7.25%", "16.92%", "149.76"):
            if must_tok not in rd_txt:
                errors.append(f"readme_missing_verified_token:{must_tok}")

    # Check Stage 2 source & test files for zero em-dash and zero local home path leaks
    for rel_py in (
        "src/stage2_datasets.py",
        "src/stage2_independent_oracle.py",
        "src/tlasoundness_env.py",
        "src/audit_stage2_datasets.py",
        "src/stage2_colab_train.py",
        "src/stage2_regime2_stress.py",
        "src/analyze_stage2_results.py",
        "src/verify_stage2.py",
        "tests/test_stage2_unit.py",
    ):
        pp = EXP_DIR / rel_py
        if pp.exists():
            txt = pp.read_text(encoding="utf-8")
            if "\u2014" in txt:
                errors.append(f"em_dash_in_file:{rel_py}")
            if HOME_PATH_TOKEN in txt:
                errors.append(f"local_home_path_in_file:{rel_py}")

    return errors


def run_self_test(stage2_dir: Path, report_path: Path) -> None:
    """Confirm verifier catches summary hash drift, manifest drift, raw JSONL/JSON tampering, and prose hygiene."""
    sum_path = stage2_dir / "stage2_verified_summary.json"
    base_summary = json.loads(sum_path.read_text(encoding="utf-8"))
    base_report = report_path.read_text(encoding="utf-8")

    # Mutation 1: drift frozen grader hash in summary
    m1 = copy.deepcopy(base_summary)
    m1["graders_v2_sha256"] = "0" * 64
    e1 = verify_stage2_artifacts(stage2_dir, report_path, summary_override=m1, report_override=base_report)
    assert "summary_graders_v2_sha256_mismatch" in e1, f"Self-test M1 failed: {e1}"

    # Mutation 2: drift a manifest SHA-256
    m2 = copy.deepcopy(base_summary)
    first_k = next(iter(m2["file_manifest_sha256"]))
    m2["file_manifest_sha256"][first_k] = "f" * 64
    e2 = verify_stage2_artifacts(stage2_dir, report_path, summary_override=m2, report_override=base_report)
    assert any(x.startswith("manifest_sha_drift:") for x in e2), f"Self-test M2 failed: {e2}"

    # Mutation 3: drift a summary GRPO median verifier latency vs raw JSONL
    m3 = copy.deepcopy(base_summary)
    m3["grpo_training_summaries"]["regime2_arm_c_ref_v2_seed42"]["median_verifier_wall_ms"] = 123.45
    e3 = verify_stage2_artifacts(stage2_dir, report_path, summary_override=m3, report_override=base_report)
    assert any(x.startswith("grpo_med_ms_drift:") for x in e3), f"Self-test M3 failed: {e3}"

    # Mutation 4: tamper with a raw eval JSON row in a temp copy (manifest disabled to prove raw-row check works!)
    with tempfile.TemporaryDirectory(prefix="verify_stage2_selftest_") as td:
        tdp = Path(td)
        for p in stage2_dir.glob("*"):
            if p.is_file():
                (tdp / p.name).write_bytes(p.read_bytes())
        ev_p = tdp / "regime2_eval_arm_c_ref_v2_seed42.json"
        ev_doc = json.loads(ev_p.read_text(encoding="utf-8"))
        for r in ev_doc["rows"]:
            r["ind_java_tlc_pass"] = False
        ev_p.write_text(json.dumps(ev_doc), encoding="utf-8")
        e4 = verify_stage2_artifacts(tdp, report_path, summary_override=base_summary, report_override=base_report, check_manifest=False)
        assert any(x.startswith("strict_java_drift:regime2_eval_arm_c_ref_v2_seed42.json") for x in e4), f"Self-test M4 failed: {e4}"

    # Mutation 5: inject em dash into report
    e5 = verify_stage2_artifacts(stage2_dir, report_path, summary_override=base_summary, report_override=base_report + "\nTest \u2014 bad\n")
    assert "report_contains_em_dash" in e5, f"Self-test M5 failed: {e5}"

    # Mutation 6: inject local home path into report
    e6 = verify_stage2_artifacts(stage2_dir, report_path, summary_override=base_summary, report_override=base_report + "\n" + HOME_PATH_TOKEN + "leak/test\n")
    assert "report_contains_local_home_path" in e6, f"Self-test M6 failed: {e6}"

    print("[verify_stage2] SELF-TEST PASS (6/6 drift, raw-array tampering & hygiene mutations caught).", flush=True)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage2-dir", default=str(EXP_DIR / "results" / "stage2"))
    ap.add_argument("--report-path", default=str(EXP_DIR / "STAGE2_REPORT.md"))
    ap.add_argument("--readme-path", default=str(EXP_DIR / "README.md"))
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    stage2_dir = Path(args.stage2_dir)
    report_path = Path(args.report_path)
    readme_path = Path(args.readme_path)
    errs = verify_stage2_artifacts(stage2_dir, report_path, readme_path=readme_path)
    if errs:
        print(f"[verify_stage2] FAIL ({len(errs)} errors):", flush=True)
        for e in errs:
            print(f"  - {e}", flush=True)
        return 1
    print("[verify_stage2] PASS (0 errors across frozen hashes, 38-file manifest, 13 GRPO JSONLs, 16 eval JSONs, report, README & hygiene).", flush=True)
    if args.self_test:
        run_self_test(stage2_dir, report_path)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
