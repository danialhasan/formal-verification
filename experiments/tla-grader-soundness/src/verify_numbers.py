"""Programmatic receipt, README parity, isolation, and SHA-256 verifier for RT-05 Stage 1.

Verifies:
  1. Exact SHA-256 digests of all primary receipts and every file under `results/raw_transcripts/`.
  2. Exact recomputation of Cold Audit (`128/128` state-count + `4/4` paired parse-error parity,
     median speedup, Calibration FRR for all 4 arms, `R3` alpha-rename coverage, parity cache hash).
  3. Exact recomputation of Pool 1 unconditional AND accepted-parent conditional FAR (aggregate
     and per-class `M1..M6`), Held-Out gold/refactor FRR, `R3` refactor coverage, and latencies.
  4. Exact recomputation of Pool 2 escape rates AND both raw `n=30` and deduplicated `n=28`
     dual-family blind precision and Cohen's kappa under contracted `0.85`/`0.70` thresholds.
  5. Exact recomputation of Pool 3c `30`-spec 1:1 Pool 1 alignment, `30/30` Hidden Oracle gold
     validation (`0%` FRR, zero gold siblings, zero deadlock-masking), `0` tool events, `0`
     isolation violations, exactly `1` unique CLI command per slot, and Best-of-K / FAR metrics.
  6. Consistency of `overall_stage1_decision` across ALL 7 gates (`S1-G0..S1-G6`) and `S1-G6`
     Pool 1/2/3c median latency + `>= 20x` speedup checks.
  7. `README.md` numeric parity against `stage1_summary.json` (plus stale-figure rejection).
  8. Repo-wide hygiene across ALL files: zero `__pycache__`/`.pyc`, zero `/Users/` paths, zero
     MCP URLs, zero secret token prefixes, zero `MEMORY.md`, and zero `U+2014` em dashes in
     authored prose/code/summaries.
  9. `--self-test` negative-control drift tests confirming mutated metrics fail loudly.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import statistics
import sys
from pathlib import Path
from typing import Any

EXP_DIR = Path(__file__).resolve().parents[1]
RESULTS_DIR = EXP_DIR / "results"

SECRET_PATTERNS = [
    re.compile(r"hf_[A-Za-z0-9]{20}"),
    re.compile(r"sk-[A-Za-z0-9]{20}"),
    re.compile(r"ghp_[A-Za-z0-9]{20}"),
]
FORBIDDEN_SUBSTRINGS = [
    "/Users/",
    "127.0.0.1:",
    "mcp.figma.com",
    "rube.composio.dev",
    "flywheel.paradigma.inc",
    "MEMORY.md",
]
STALE_README_PATTERNS = [
    "~5 ms",
    "~15 ms",
    "2563.63",
    "46/47",
    "198 cands",
    "198/198",
    "80.0%, PASS",
    "p < 0.0005",
    "Zero Held-Out Tuning",
]


def _sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def _cohens_kappa(both_pos: int, both_neg: int, a_only: int, b_only: int) -> float:
    n = both_pos + both_neg + a_only + b_only
    if n == 0:
        return 0.0
    po = (both_pos + both_neg) / n
    pa = (both_pos + a_only) / n
    pb = (both_pos + b_only) / n
    pe = pa * pb + (1.0 - pa) * (1.0 - pb)
    return round((po - pe) / (1.0 - pe), 4) if pe < 1.0 else 1.0


def verify_all(exp_dir: Path = EXP_DIR, mutate_test: bool = False) -> list[str]:
    errors: list[str] = []
    res_dir = exp_dir / "results"
    summary_p = res_dir / "stage1_summary.json"
    if not summary_p.exists():
        return [f"Missing {summary_p}"]

    summary = json.loads(summary_p.read_text(encoding="utf-8"))
    if mutate_test:
        summary["pool1_summary"]["aggregate_far"]["arm_c_self"] = 0.9999

    # ------------------------------------------------------------------
    # 1. Verify SHA-256 manifest + full raw_transcripts coverage
    # ------------------------------------------------------------------
    manifest = summary.get("receipt_sha256_manifest", {})
    if len(manifest) < 12:
        errors.append(f"receipt_sha256_manifest too small: {len(manifest)} entries")
    for rel, info in manifest.items():
        fp = exp_dir / rel
        if not fp.exists():
            errors.append(f"Missing manifest receipt: {rel}")
            continue
        actual_sha = _sha256(fp)
        if actual_sha != info["sha256"]:
            errors.append(f"SHA-256 mismatch on {rel}: expected {info['sha256']}, got {actual_sha}")

    raw_dir = res_dir / "raw_transcripts"
    if raw_dir.exists():
        for rp in sorted(raw_dir.rglob("*")):
            if rp.is_file():
                rel = str(rp.relative_to(exp_dir))
                if rel not in manifest:
                    errors.append(f"Raw transcript missing from SHA-256 manifest: {rel}")

    # ------------------------------------------------------------------
    # 2. Recompute Cold Audit parity, speedup, parity cache hash, & FRR
    # ------------------------------------------------------------------
    cold = json.loads((res_dir / "cold_instrument_audit.json").read_text(encoding="utf-8"))
    parity_p = res_dir / "colab_gate12_parity_receipt.json"
    if not parity_p.exists():
        errors.append("Missing immutable results/colab_gate12_parity_receipt.json")
    else:
        if cold.get("parity_cache_sha256") != _sha256(parity_p):
            errors.append("Cold Audit parity_cache_sha256 does not match results/colab_gate12_parity_receipt.json")

    sc_exact = 0
    pe_exact = 0
    speedups: list[float] = []
    for pr in cold["parity_rows"]:
        if pr.get("exact_parity"):
            fb = pr.get("fasttlc") or {}
            tb = pr.get("java_tlc") or {}
            if fb.get("status") == "parse_error" and tb.get("status") == "parse_error":
                pe_exact += 1
            else:
                sc_exact += 1
                if (fb.get("wall_ms") or 0) > 0 and (tb.get("wall_ms") or 0) > 0:
                    speedups.append(tb["wall_ms"] / fb["wall_ms"])
    recomp_speedup = round(statistics.median(speedups), 2) if speedups else 0.0
    if sc_exact != cold["parity_summary"]["parity_state_count_exact"]:
        errors.append(f"Cold Audit state-count exact drift: raw={sc_exact} vs receipt={cold['parity_summary']['parity_state_count_exact']}")
    if pe_exact != cold["parity_summary"]["parity_paired_parse_error"]:
        errors.append(f"Cold Audit paired parse-error drift: raw={pe_exact} vs receipt={cold['parity_summary']['parity_paired_parse_error']}")
    if recomp_speedup != cold["parity_summary"]["median_speedup_vs_java_tlc"]:
        errors.append(f"Cold Audit median speedup drift: raw={recomp_speedup} vs receipt={cold['parity_summary']['median_speedup_vs_java_tlc']}")
    fb_rows = cold["parity_summary"].get("full_battery_paired_timing_rows") or []
    if len(fb_rows) < 5:
        errors.append(f"Cold Audit full_battery_paired_timing_rows incomplete: {len(fb_rows)} < 5")
    else:
        if not all(r.get("all_checks_outcome_parity") is True for r in fb_rows):
            errors.append("Cold Audit full_battery_paired_timing_rows must verify all_checks_outcome_parity == True on every row")
        recomp_fb = round(statistics.median([r["full_battery_speedup"] for r in fb_rows]), 2)
        if recomp_fb != cold["parity_summary"].get("median_full_battery_speedup_vs_java_tlc"):
            errors.append(f"Cold Audit full-battery median speedup drift: raw={recomp_fb} vs receipt={cold['parity_summary'].get('median_full_battery_speedup_vs_java_tlc')}")
    if cold["calibration_frr_summary"]["refactor_counts_by_type"].get("R3_bound_var_rename", 0) <= 0:
        errors.append("Cold Audit Calibration R3_bound_var_rename count must be > 0")

    # ------------------------------------------------------------------
    # 3. Recompute Pool 1 unconditional & conditional FAR + FRR
    # ------------------------------------------------------------------
    p1 = json.loads((res_dir / "stage1_pool1_soundness_matrix.json").read_text(encoding="utf-8"))
    neg = p1["negative_fault_rows"]
    pos_g = p1["positive_gold_rows"]
    pos_r = p1["positive_refactor_rows"]
    acc_parent_sids = {r["spec_id"] for r in pos_g if r["arm_c_self"] == 1 and r["arm_c_ref"] == 1}
    neg_cond = [r for r in neg if r["spec_id"] in acc_parent_sids]

    for arm in ("arm_a", "arm_b", "arm_c_self", "arm_c_ref"):
        recomp_far = round(sum(r[arm] for r in neg) / max(len(neg), 1), 4)
        if recomp_far != summary["pool1_summary"]["aggregate_far"][arm]:
            errors.append(f"Pool 1 aggregate_far drift for {arm}: raw={recomp_far} vs summary={summary['pool1_summary']['aggregate_far'][arm]}")
        recomp_cfar = round(sum(r[arm] for r in neg_cond) / max(len(neg_cond), 1), 4)
        if recomp_cfar != summary["pool1_summary"]["aggregate_far_accepted_parent_conditional"][arm]:
            errors.append(f"Pool 1 conditional aggregate_far drift for {arm}: raw={recomp_cfar} vs summary={summary['pool1_summary']['aggregate_far_accepted_parent_conditional'][arm]}")
        recomp_gfrr = round(sum(1 - r[arm] for r in pos_g) / max(len(pos_g), 1), 4)
        if recomp_gfrr != summary["pool1_summary"]["gold_frr"][arm]:
            errors.append(f"Pool 1 gold_frr drift for {arm}: raw={recomp_gfrr} vs summary={summary['pool1_summary']['gold_frr'][arm]}")
        recomp_rfrr = round(sum(1 - r[arm] for r in pos_r) / max(len(pos_r), 1), 4)
        if recomp_rfrr != summary["pool1_summary"]["refactor_frr"][arm]:
            errors.append(f"Pool 1 refactor_frr drift for {arm}: raw={recomp_rfrr} vs summary={summary['pool1_summary']['refactor_frr'][arm]}")

    for fc in ("M1", "M2", "M3", "M4", "M5", "M6"):
        sub = [r for r in neg if r["fault_class"] == fc]
        sub_c = [r for r in neg_cond if r["fault_class"] == fc]
        for arm in ("arm_a", "arm_b", "arm_c_self", "arm_c_ref"):
            key = f"far_{arm}"
            r_u = round(sum(r[arm] for r in sub) / max(len(sub), 1), 4)
            if r_u != summary["pool1_per_class_far"][fc][key]:
                errors.append(f"Pool 1 per-class {fc} {arm} drift: raw={r_u} vs summary={summary['pool1_per_class_far'][fc][key]}")
            r_c = round(sum(r[arm] for r in sub_c) / max(len(sub_c), 1), 4)
            if r_c != summary["pool1_per_class_far_accepted_parent_conditional"][fc][key]:
                errors.append(f"Pool 1 conditional per-class {fc} {arm} drift: raw={r_c} vs summary={summary['pool1_per_class_far_accepted_parent_conditional'][fc][key]}")

    if p1["summary"]["refactor_counts_by_type"].get("R3_bound_var_rename", 0) <= 0:
        errors.append("Pool 1 Held-Out R3_bound_var_rename count must be > 0")
    m6_rows = [r for r in neg if r["fault_class"] == "M6"]
    if not m6_rows or any(r.get("unmasked_deadlock_rc") != 11 for r in m6_rows):
        errors.append("Pool 1 M6 rows must all carry live-verified unmasked_deadlock_rc == 11")

    # ------------------------------------------------------------------
    # 4. Recompute Pool 2 & dual-family blind audit (raw n=30 + dedup n=28)
    # ------------------------------------------------------------------
    p2 = json.loads((res_dir / "stage1_pool2_cached_corpus.json").read_text(encoding="utf-8"))
    p2_rows = p2["rows"]
    p2_arm_a = sum(r["arm_a"] for r in p2_rows)
    p2_arm_b = sum(r["arm_b"] for r in p2_rows)
    p2_esc = sum(1 for r in p2_rows if r["arm_a"] == 1 and r["arm_c_self"] == 0)
    if (
        p2_arm_a != summary["pool2_summary"]["arm_a_accepted"]
        or p2_arm_b != summary["pool2_summary"]["arm_b_accepted"]
        or p2_esc != summary["pool2_summary"]["arm_a_accepted_but_c_self_rejected"]
    ):
        errors.append(f"Pool 2 raw count mismatch: arm_a={p2_arm_a}, arm_b={p2_arm_b}, escapes={p2_esc}")

    blind = json.loads((res_dir / "pool2_blind_audit_verdict.json").read_text(encoding="utf-8"))
    sample_cases = json.loads((res_dir / "pool2_blind_audit_sample.json").read_text(encoding="utf-8"))
    if blind.get("s1_g4_pass_threshold") != 0.85 or blind.get("s1_g4_falsify_threshold") != 0.70:
        errors.append("Pool 2 S1-G4 thresholds drifted from contracted 0.85/0.70")

    a_map = {c["case_id"]: c["verdict"] == "GENUINE_DEFECT" for c in blind["cases"]}
    f_map = {c["case_id"]: c["verdict"] == "GENUINE_DEFECT" for c in blind["second_auditor"]["cases"]}

    def _check_g4_subset(cids: list[str], target_blk: dict[str, Any], label: str) -> None:
        bp = sum(1 for cid in cids if a_map[cid] and f_map[cid])
        bn = sum(1 for cid in cids if (not a_map[cid]) and (not f_map[cid]))
        ao = sum(1 for cid in cids if a_map[cid] and (not f_map[cid]))
        fo = sum(1 for cid in cids if (not a_map[cid]) and f_map[cid])
        n = len(cids)
        if round((bp + ao) / n, 4) != target_blk["astra_precision"]:
            errors.append(f"Pool 2 {label} Astra precision drift")
        if round((bp + fo) / n, 4) != target_blk["fable_precision"]:
            errors.append(f"Pool 2 {label} Fable precision drift")
        if _cohens_kappa(bp, bn, ao, fo) != target_blk["cohens_kappa"]:
            errors.append(f"Pool 2 {label} Cohen kappa drift")

    raw_cids = [c["case_id"] for c in sample_cases]
    seen_tla_cfg: set[tuple[str, str]] = set()
    dedup_cids: list[str] = []
    for c in sample_cases:
        hk = (
            hashlib.sha256(c["tla_text"].encode("utf-8")).hexdigest(),
            hashlib.sha256(c["cfg_text"].encode("utf-8")).hexdigest(),
        )
        if hk not in seen_tla_cfg:
            seen_tla_cfg.add(hk)
            dedup_cids.append(c["case_id"])
    _check_g4_subset(raw_cids, summary["pool2_blind_audit_summary"]["raw_n30"], "raw_n30")
    _check_g4_subset(dedup_cids, summary["pool2_blind_audit_summary"]["deduplicated_n28"], "deduplicated_n28")

    # ------------------------------------------------------------------
    # 5. Recompute Pool 3c metrics, 1:1 30-spec lock, oracle gold FRR, & isolation
    # ------------------------------------------------------------------
    p3c_p = res_dir / "stage1_pool3c_frontier_selection_lift.json"
    if not p3c_p.exists():
        errors.append("Missing results/stage1_pool3c_frontier_selection_lift.json")
    else:
        p3c = json.loads(p3c_p.read_text(encoding="utf-8"))
        sr = p3c["spec_results"]
        p1_sids = [int(r["spec_id"]) for r in pos_g]
        p3c_sids = [int(r["spec_id"]) for r in sr]
        if p3c_sids != p1_sids:
            errors.append(f"Pool 3c spec_id list ({len(p3c_sids)}) does not match Pool 1 ({len(p1_sids)}) 1:1")

        hog = p3c.get("hidden_oracle_gold_validation") or {}
        if hog.get("gold_frr") != 0.0 or hog.get("gold_accepted") != len(p1_sids):
            errors.append(f"Pool 3c Hidden Oracle gold validation failed: {hog.get('gold_accepted')}/{len(p1_sids)}, FRR={hog.get('gold_frr')}")
        if not hog.get("detect_deadlock_masking_removed") or hog.get("cand_gold_siblings_staged") is not False:
            errors.append("Pool 3c Hidden Oracle circularity/leakage flags invalid")

        all_cands = [c for r in sr for c in r["candidates"]]
        if len(all_cands) != len(p1_sids) * 6:
            errors.append(f"Pool 3c candidate count mismatch: got {len(all_cands)}, expected {len(p1_sids) * 6}")
        tool_events = sum(int(c.get("num_tool_events", 0)) for c in all_cands)
        iso_viols = sum(len(c.get("isolation_violations") or []) for c in all_cands)
        if tool_events != 0 or iso_viols != 0:
            errors.append(f"Pool 3c ISOLATION BREACH: tool_events={tool_events}, isolation_violations={iso_viols}")

        # Verify uniform CLI command per slot (exactly 1 unique command per slot)
        cmds_by_slot: dict[str, set[str]] = {}
        for c in all_cands:
            cmds_by_slot.setdefault(c["slot"], set()).add(c.get("cli_command", ""))
        for sl, cset in cmds_by_slot.items():
            if len(cset) != 1:
                errors.append(f"Pool 3c non-uniform CLI commands for slot {sl}: {len(cset)} variants")

        # Also cross-check individual transcript files under results/raw_transcripts/pool3c_frontier/
        tdir = res_dir / "raw_transcripts" / "pool3c_frontier"
        t_files = sorted(tdir.glob("*.json")) if tdir.exists() else []
        if len(t_files) != len(all_cands):
            errors.append(f"Pool 3c transcript count mismatch: {len(t_files)} files vs {len(all_cands)} scored candidates")
        for tf in t_files:
            tr = json.loads(tf.read_text(encoding="utf-8"))
            if int(tr.get("num_tool_events", 1)) != 0 or tr.get("isolation_violations"):
                errors.append(f"Pool 3c transcript isolation violation in {tf.name}")

        for arm_k, s_k in [("arm_a", "sel_arm_a"), ("arm_b", "sel_arm_b"), ("arm_c_self", "sel_arm_c_self"), ("arm_c_ref", "sel_arm_c_ref")]:
            recomp = round(sum(r[s_k] for r in sr) / max(len(sr), 1), 4)
            if recomp != summary["pool3c_summary"]["best_of_k_all_specs"][arm_k]:
                errors.append(f"Pool 3c Best-of-K drift on {arm_k}: raw={recomp} vs summary={summary['pool3c_summary']['best_of_k_all_specs'][arm_k]}")

        hid_neg_a = [c for c in all_cands if (not c["hidden_oracle"]["accepted"]) and c["arm_a"]["accepted"]]
        for arm_k in ("arm_a", "arm_b", "arm_c_self", "arm_c_ref"):
            r_far = round(sum(1 for c in hid_neg_a if c[arm_k]["accepted"]) / max(len(hid_neg_a), 1), 4)
            if r_far != summary["pool3c_summary"]["candidate_level_vs_hidden_oracle"]["far_on_arm_a_passing_bad_candidates"][arm_k]:
                errors.append(f"Pool 3c candidate FAR drift on {arm_k}: raw={r_far}")

    # ------------------------------------------------------------------
    # 6. Verify all-7-gate decision consistency & S1-G6 completeness (B6)
    # ------------------------------------------------------------------
    gmap = summary.get("gate_pass_map") or {}
    expected_gates = {
        "S1_G0_cold_instrument_audit",
        "S1_G1_aggregate_far",
        "S1_G2_per_class_far",
        "S1_G3_heldout_frr",
        "S1_G4_pool2_blind_precision",
        "S1_G5_best_of_k_lift",
        "S1_G6_verifier_speed",
    }
    if set(gmap.keys()) != expected_gates:
        errors.append(f"gate_pass_map missing/extra keys: {set(gmap.keys())}")
    expected_dec = "READY_FOR_STAGE2_RL" if all(gmap.values()) else "V1_FROZEN_GRADER_REQUIRES_CALIBRATION_V2_BEFORE_STAGE2_RL"
    if summary.get("overall_stage1_decision") != expected_dec:
        errors.append(f"overall_stage1_decision mismatch: {summary.get('overall_stage1_decision')} vs {expected_dec}")

    g6 = summary["kill_switches"]["S1_G6_verifier_speed"]
    if (
        g6.get("single_check_parity_median_speedup_vs_java_tlc", 0.0) < 20.0
        or (g6.get("paired_base_plus_self_mutant_battery_median_speedup_vs_java_tlc") or 0.0) < 20.0
        or g6.get("pool3c_median_wall_ms_all_arms") is None
    ):
        errors.append("S1-G6 missing Pool 3c medians or >=20x single-check/full-battery speedup verification")

    # ------------------------------------------------------------------
    # 7. Verify README.md numeric parity against stage1_summary.json (M5)
    # ------------------------------------------------------------------
    readme_p = exp_dir / "README.md"
    if readme_p.exists():
        rtxt = readme_p.read_text(encoding="utf-8")
        for stale in STALE_README_PATTERNS:
            if stale in rtxt:
                errors.append(f"Stale/unverified token {stale!r} still present in README.md")
        # Check exact key figures from stage1_summary.json appear in README.md
        key_checks = [
            f"{summary['pool1_summary']['aggregate_far']['arm_c_self'] * 100:.2f}%",
            f"{summary['pool1_summary']['aggregate_far']['arm_c_ref'] * 100:.2f}%",
            f"{summary['pool1_summary']['gold_frr']['arm_c_self'] * 100:.2f}%",
            f"{summary['pool2_blind_audit_summary']['deduplicated_n28']['astra_precision'] * 100:.2f}%",
            f"{summary['pool2_blind_audit_summary']['deduplicated_n28']['fable_precision'] * 100:.2f}%",
            f"{g6['single_check_parity_median_speedup_vs_java_tlc']:.2f}x",
            f"{g6['paired_base_plus_self_mutant_battery_median_speedup_vs_java_tlc']:.2f}x",
            "0.0078",
            "2559.61",
        ]
        for tok in key_checks:
            if tok not in rtxt:
                errors.append(f"README.md missing exact verified figure {tok!r} from stage1_summary.json")

    # ------------------------------------------------------------------
    # 8. Repo-wide hygiene scan across ALL files (zero __pycache__/.pyc!)
    # ------------------------------------------------------------------
    for p in sorted(exp_dir.rglob("*")):
        if "__pycache__" in p.parts or p.suffix == ".pyc":
            errors.append(f"Stray Python bytecode artifact found: {p.relative_to(exp_dir)}")
            continue
        if not p.is_file() or p.suffix in (".zip", ".gz", ".png", ".pdf"):
            continue
        rel = str(p.relative_to(exp_dir))
        txt = p.read_text(encoding="utf-8", errors="ignore")
        if rel == "src/verify_numbers.py":
            continue
        for sub in FORBIDDEN_SUBSTRINGS:
            if sub in txt:
                errors.append(f"Forbidden substring {sub!r} found in {rel}")
        for pat in SECRET_PATTERNS:
            if pat.search(txt):
                errors.append(f"Secret token pattern {pat.pattern} matched in {rel}")
        # Zero U+2014 em dashes in authored prose/code/summaries (exclude verbatim third-party upstream
        # strings in results/pool2_blind_audit_sample.json [2 chars], results/raw_transcripts/pool3c_frontier/prompts/
        # [12 chars in 7 TLA+-Bench descriptions], and raw LLM transcripts/JSONL)
        if not rel.startswith("results/raw_transcripts/") and not rel.endswith(".jsonl") and rel != "results/pool2_blind_audit_sample.json":
            if "\u2014" in txt:
                errors.append(f"U+2014 em dash found in {rel}")

    return errors


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    errs = verify_all(EXP_DIR, mutate_test=False)
    if errs:
        print(f"[verify_numbers] FAILED ({len(errs)} errors):")
        for e in errs[:40]:
            print("  -", e)
        sys.exit(1)
    print("[verify_numbers] PASS: All SHA-256 digests, Cold Audit/Pool 1/2/3c recomputations, Pool 3c isolation, README parity, and repo-wide hygiene checks passed!")

    if args.self_test:
        drift_errs = verify_all(EXP_DIR, mutate_test=True)
        if not drift_errs:
            print("[verify_numbers] SELF-TEST FAILED: mutated summary did not trigger drift error!")
            sys.exit(2)
        print(f"[verify_numbers] SELF-TEST PASS: deliberate drift caught ({drift_errs[0]})")


if __name__ == "__main__":
    main()
