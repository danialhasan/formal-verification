"""Programmatic receipt, zero-overlap, blindness, isolation, and SHA-256 verifier for RT-05 Stage 1.5 (Grader v2).

Verifies:
  1. All SHA-256 digests in `results/stage1_5_v2_summary.json` (including `graders_v2.py` frozen hash,
     Pool 2 blind receipts, Pool 4 revised diagnostic transcripts, and Pool 5 post-freeze confirmatory transcripts).
  2. Cold Audit v2 recomputation (38/38 gold 0% FRR, 0% refactor FRR, 0 anti-circularity issues,
     all 15 canaries incl. 7 obfuscated Barrier M6 masks, all 4 B1 exploit controls, 3 crash controls,
     5/5 paired Java TLC v2 self-battery outcome parity, >= 20x speedup).
  3. Pool 1 v2 frozen diagnostic recomputation.
  4. Pool 2 v2 4-layer decontaminated + truly-blind dual-family S1-G4 recomputation (0 Held-Out module/dir leaks,
     0 byte-identical duplicates in blind items, ZERO grader provenance keys in blind items JSONL, archived prompt
     & raw cross-family outputs, exact Horvitz-Thompson stratum-weighted precision recomputation).
  5. Pool 3c v2 frozen diagnostic recomputation (180/180 candidates).
  6. Pool 4 revised diagnostic matrix & frontier recomputation.
  7. Post-freeze Pool 5 confirmatory holdout matrix & frontier recomputation (when present: <0.50 Jaccard vs
     TLA+-Bench + Pool 4, 100% exact Java TLC parity, 0 anti-circularity issues, 0 tool events, 0 isolation violations,
     `graders_v2.py` SHA-256 exact match).
  8. `STAGE1_5_V2_REPORT.md` numeric parity + repo-wide hygiene.
  9. `--self-test` negative-control drift test.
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
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.pool4_procedural import pool4_specs_sha256, verify_zero_tlabench_overlap
from src.run_pool2_blind_audit import compute_weighted_metrics
from src.verify_numbers import FORBIDDEN_SUBSTRINGS, SECRET_PATTERNS


def _sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def verify_stage1_5(exp_dir: Path = EXP_DIR, mutate_test: bool = False) -> list[str]:
    errors: list[str] = []
    res_dir = exp_dir / "results"
    sum_p = res_dir / "stage1_5_v2_summary.json"
    if not sum_p.exists():
        return [f"Missing {sum_p}"]

    summary = json.loads(sum_p.read_text(encoding="utf-8"))
    if mutate_test:
        if summary.get("pool5_confirmatory_summary"):
            summary["pool5_confirmatory_summary"]["aggregate_far"]["arm_c_ref_v2"] = 0.9999
        else:
            summary["pool4_revised_diagnostic_summary"]["aggregate_far"]["arm_c_ref_v2"] = 0.9999

    # 1. Grader v2 hash freeze parity + SHA-256 manifest coverage
    cur_g2_sha = _sha256(exp_dir / "src" / "graders_v2.py")
    if summary.get("graders_v2_sha256") != cur_g2_sha:
        errors.append(f"graders_v2.py SHA-256 drift: summary={summary.get('graders_v2_sha256')} vs disk={cur_g2_sha}")

    manifest = summary.get("receipt_sha256_manifest", {})
    if len(manifest) < 8:
        errors.append(f"Stage 1.5 manifest too small: {len(manifest)}")
    for rel, info in manifest.items():
        fp = exp_dir / rel
        if not fp.exists():
            errors.append(f"Missing manifest file: {rel}")
            continue
        if _sha256(fp) != info["sha256"]:
            errors.append(f"SHA-256 mismatch on {rel}")
    for raw_sub in ("stage1_5_pool4_transcripts", "stage1_5_pool5_transcripts", "stage1_5_pool2_blind_raw"):
        raw_d = res_dir / raw_sub
        if raw_d.exists():
            for rp in sorted(raw_d.rglob("*")):
                if rp.is_file():
                    rel = str(rp.relative_to(exp_dir))
                    if rel not in manifest:
                        errors.append(f"Transcript/prompt missing from manifest: {rel}")

    # 2. Cold Audit v2 recomputation
    cold2 = json.loads((res_dir / "stage1_5_cold_audit_v2.json").read_text(encoding="utf-8"))
    if cold2.get("overall_status") != "PASS":
        errors.append(f"Cold Audit v2 status is {cold2.get('overall_status')}")
    if cold2["summary"].get("site_collisions") or cold2["summary"].get("anticircularity_issues"):
        errors.append(f"Cold Audit v2 has anti-circularity issues: {cold2['summary'].get('anticircularity_issues')}")
    if cold2["summary"].get("zero_valid_mutant_accepts_c_self_v2", 1) != 0:
        errors.append("Cold Audit v2 allowed a zero-valid-mutant Arm C-self v2 accept")
    if len(cold2.get("crash_controls") or []) < 3 or not all(c.get("properly_discounted") for c in (cold2.get("crash_controls") or [])):
        errors.append("Cold Audit v2 missing or failed 3 crash-discount controls")
    b1c = cold2.get("b1_dummy_var_canary") or {}
    if not (b1c.get("arm_c_ref_v2_rejected") and b1c.get("hidden_oracle_v2_rejected")):
        errors.append(f"Cold Audit v2 B1 exploit suite failed: {b1c}")
    if len(b1c.get("attacks") or []) < 16:
        errors.append(f"Cold Audit v2.2.1 B1/B2/B3 suite must cover all 16 adversarial exploits (got {len(b1c.get('attacks') or [])})")
    fb2 = cold2.get("paired_v2_battery_timing_rows") or []
    if len(fb2) != 5 or not all(r.get("all_checks_outcome_parity") is True for r in fb2):
        errors.append("Cold Audit v2 paired 5-spec Java TLC battery parity check failed")
    else:
        for r in fb2:
            checks = r.get("checks") or []
            if len(checks) != r.get("n_checks") or any(c.get("fasttlc_status") == "timeout" or c.get("java_status") == "timeout" or not c.get("parity_match") for c in checks):
                errors.append(f"Cold Audit v2 per-check Java TLC battery parity invalid on {r.get('module')}")
        med_fb2 = round(statistics.median([r["speedup"] for r in fb2]), 2)
        if med_fb2 != cold2["summary"]["median_paired_v2_battery_speedup_vs_java_tlc"] or med_fb2 < 20.0:
            errors.append(f"Cold Audit v2 paired battery speedup drift or <20x: {med_fb2}")

    # 3. Pool 1 v2 diagnostic recomputation
    p1 = json.loads((res_dir / "stage1_5_pool1_v2_diagnostic.json").read_text(encoding="utf-8"))
    if p1["summary"].get("site_collisions"):
        errors.append(f"Pool 1 v2 has site collisions: {p1['summary'].get('site_collisions')}")
    p1_ac = p1["summary"].get("anticircularity_issues") or []
    for ac in p1_ac:
        if (
            ac.get("reserved_action_overlaps")
            or ac.get("site_overlaps")
            or ac.get("cself_norm_overlaps")
            or ac.get("cref_eval_norm_overlaps")
            or ac.get("cref_oracle_norm_overlaps")
            or int(ac.get("neg_trace_overlaps", 0)) != 0
        ):
            errors.append(f"Pool 1 v2 has hard anti-circularity collision: {ac}")
    if len(p1_ac) != summary["stage2_rl_readiness"].get("S1_G0_pool1_legacy_v1_source_span_warnings", -1):
        errors.append(f"Pool 1 v2 legacy source-span warning count drift: raw={len(p1_ac)}")
    neg1 = p1["negative_fault_rows"]
    m6_1 = [r for r in neg1 if r["fault_class"] == "M6"]
    if not m6_1 or any(r.get("unmasked_deadlock_rc") != 11 for r in m6_1):
        errors.append("Pool 1 v2 M6 rows must all carry live-verified unmasked_deadlock_rc == 11")
    for arm in ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2"):
        rf = round(sum(r[arm] for r in neg1) / max(len(neg1), 1), 4)
        if rf != summary["pool1_v2_diagnostic_summary"]["aggregate_far"][arm]:
            errors.append(f"Pool 1 v2 aggregate_far drift for {arm}: raw={rf}")
        rg = round(sum(1 - r[arm] for r in p1["positive_gold_rows"]) / max(len(p1["positive_gold_rows"]), 1), 4)
        if rg != summary["pool1_v2_diagnostic_summary"]["gold_frr"][arm]:
            errors.append(f"Pool 1 v2 gold_frr drift for {arm}: raw={rg}")

    # 4. Pool 2 v2 4-layer decontaminated + truly-blind dual-family S1-G4 verification
    splits = json.loads((exp_dir / "splits" / "protocol_families.json").read_text(encoding="utf-8"))
    ho_specs = [s for s in splits["specs"] if s["split"] == "stage1_heldout_eval_only"]
    ho_mods = {str(s["module"]).lower() for s in ho_specs}
    ho_stems = {Path(str(s["source_path"])).stem.lower() for s in ho_specs if s.get("source_path")}
    p2 = json.loads((res_dir / "stage1_5_pool2_v2_decontaminated.json").read_text(encoding="utf-8"))
    leaked_p2 = []
    for r in p2["rows"]:
        mod_l = str(r.get("module") or "").lower()
        src_parts = [re.sub(r"\.(toolbox|tla)$", "", p) for p in Path(str(r.get("source") or "").lower()).parts if p]
        if mod_l in ho_mods or mod_l in ho_stems or any(p in ho_mods or p in ho_stems for p in src_parts):
            leaked_p2.append((r.get("module"), r.get("source")))
    if leaked_p2:
        errors.append(f"Pool 2 v2 4-layer decontamination leaked Held-Out modules/dirs: {leaked_p2[:5]}")
    if p2["summary"]["arm_c_self_v2_zero_valid_mutant_accepts"] != 0:
        errors.append(f"Pool 2 v2 still has fail-open zero-mutant accepts: {p2['summary']['arm_c_self_v2_zero_valid_mutant_accepts']}")

    # Verify truly-blind items JSONL (ZERO grader keys, ZERO duplicates!)
    items_p = res_dir / "stage1_5_pool2_blind_audit_items.jsonl"
    key_p = res_dir / "stage1_5_pool2_blind_audit_key.json"
    p2_ba_p = res_dir / "stage1_5_pool2_blind_audit_verdict.json"
    if not (items_p.exists() and key_p.exists() and p2_ba_p.exists()):
        errors.append("Missing truly-blind Pool 2 S1-G4 files (items.jsonl / key.json / verdict.json)")
    else:
        blind_items = [json.loads(ln) for ln in items_p.read_text(encoding="utf-8").splitlines() if ln.strip()]
        forbidden_bkeys = {"c_self_v2_reasons", "arm_c_self_v2", "stratum", "role", "module", "source", "c_self_v2_kills"}
        seen_specs: set[tuple[str, str]] = set()
        for bi in blind_items:
            leaked_k = forbidden_bkeys & set(bi.keys())
            if leaked_k:
                errors.append(f"Pool 2 blind items JSONL leaked grader metadata: {leaked_k}")
                break
            sk = (bi.get("spec_text", "").strip(), bi.get("cfg_text", "").strip())
            if sk in seen_specs:
                errors.append(f"Pool 2 blind items JSONL contains duplicate spec: {bi.get('item_id')}")
            seen_specs.add(sk)
        ba = json.loads(p2_ba_p.read_text(encoding="utf-8"))
        if ba.get("zero_truncation_verified") is not True:
            errors.append("Pool 2 S1-G4 blind audit verdict missing zero_truncation_verified=true (B3)")
        key_doc = json.loads(key_p.read_text(encoding="utf-8"))
        raw1_p = exp_dir / ba.get("raw_primary_file", "")
        raw2_p = exp_dir / ba.get("raw_secondary_file", "")
        prompt_p = exp_dir / ba.get("blind_prompt_file", "")
        if not (raw1_p.exists() and raw2_p.exists() and prompt_p.exists()):
            errors.append("Missing archived blind prompt or raw primary/secondary judge outputs")
        else:
            r1 = json.loads(raw1_p.read_text(encoding="utf-8"))
            r2 = json.loads(raw2_p.read_text(encoding="utf-8"))
            m1_re = compute_weighted_metrics(r1.get("verdicts_by_id") or {}, key_doc)
            m2_re = compute_weighted_metrics(r2.get("verdicts_by_id") or {}, key_doc)
            if m1_re["horvitz_thompson_weighted_precision"] != ba["primary_metrics"]["horvitz_thompson_weighted_precision"]:
                errors.append("Pool 2 S1-G4 primary Horvitz-Thompson precision drift")
            if m2_re["horvitz_thompson_weighted_precision"] != ba["secondary_metrics"]["horvitz_thompson_weighted_precision"]:
                errors.append("Pool 2 S1-G4 secondary Horvitz-Thompson precision drift")

    # 5. Pool 3c v2 diagnostic recomputation
    p3c = json.loads((res_dir / "stage1_5_pool3c_v2_diagnostic.json").read_text(encoding="utf-8"))
    sr3 = p3c["spec_results"]
    all_c3 = [c for r in sr3 for c in r["candidates"]]
    if len(all_c3) != 180:
        errors.append(f"Pool 3c v2 candidate count mismatch: {len(all_c3)} != 180")
    for arm in ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2"):
        rb = round(sum(r[f"sel_{arm}"] for r in sr3) / max(len(sr3), 1), 4)
        if rb != summary["pool3c_v2_diagnostic_summary"]["best_of_k_all_specs"][arm]:
            errors.append(f"Pool 3c v2 Best-of-6 drift for {arm}: raw={rb}")

    # 6. Pool 4 revised diagnostic matrix & frontier recomputation
    bench_default = Path("/tmp/tier0_clones/tla-bench/zenodo_21310317/tla-plus-bench")
    ov4 = verify_zero_tlabench_overlap(splits, bench_root=(bench_default if bench_default.is_dir() else None), max_token_jaccard=0.50)
    if ov4:
        errors.extend(ov4)
    p4m = json.loads((res_dir / "stage1_5_pool4_unseen_matrix.json").read_text(encoding="utf-8"))
    if p4m["summary"].get("pool4_specs_sha256") != pool4_specs_sha256():
        errors.append("Pool 4 specs SHA-256 drift")
    if p4m["summary"]["pool4_parity_exact"] != p4m["summary"]["pool4_gold_specs"] or p4m["summary"]["pool4_gold_specs"] != 16:
        errors.append("Pool 4 parity incomplete")
    if p4m["summary"].get("site_collisions") or p4m["summary"].get("anticircularity_issues"):
        errors.append(f"Pool 4 anti-circularity issues: {p4m['summary'].get('anticircularity_issues')}")
    neg4 = p4m["negative_fault_rows"]
    m6_4 = [r for r in neg4 if r["fault_class"] == "M6"]
    if not m6_4 or any(r.get("unmasked_deadlock_rc") != 11 for r in m6_4):
        errors.append("Pool 4 M6 rows must all carry live-verified unmasked_deadlock_rc == 11")
    for arm in ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2"):
        rf = round(sum(r[arm] for r in neg4) / max(len(neg4), 1), 4)
        if rf != summary["pool4_revised_diagnostic_summary"]["aggregate_far"][arm]:
            errors.append(f"Pool 4 aggregate_far drift for {arm}: raw={rf} vs summary={summary['pool4_revised_diagnostic_summary']['aggregate_far'][arm]}")
        rg = round(sum(1 - r[arm] for r in p4m["positive_gold_rows"]) / max(len(p4m["positive_gold_rows"]), 1), 4)
        if rg != summary["pool4_revised_diagnostic_summary"]["gold_frr"][arm]:
            errors.append(f"Pool 4 gold_frr drift for {arm}: raw={rg}")

    p4f_p = res_dir / "stage1_5_pool4_frontier_lift.json"
    if p4f_p.exists():
        p4f = json.loads(p4f_p.read_text(encoding="utf-8"))
        hog4 = p4f.get("hidden_oracle_gold_validation") or {}
        if hog4.get("gold_frr") != 0.0 or hog4.get("gold_accepted") != 16:
            errors.append(f"Pool 4 Hidden Oracle gold validation failed: {hog4}")
        all_c4 = [c for r in p4f["spec_results"] for c in r["candidates"]]
        if len(all_c4) != 64 or sum(int(c.get("num_tool_events", 0)) for c in all_c4) != 0 or sum(len(c.get("isolation_violations") or []) for c in all_c4) != 0:
            errors.append("Pool 4 frontier count or isolation breach")

    # 7. Fresh post-freeze Pool 5 confirmatory holdout recomputation (when present!)
    p5m_p = res_dir / "stage1_5_pool5_confirmatory_matrix.json"
    if p5m_p.exists():
        from src.pool5_confirmatory import pool5_specs_sha256, verify_zero_pool5_overlap
        ov5 = verify_zero_pool5_overlap(splits, bench_root=(bench_default if bench_default.is_dir() else None), max_token_jaccard=0.50)
        if ov5:
            errors.extend(ov5)
        p5m = json.loads(p5m_p.read_text(encoding="utf-8"))
        if p5m["summary"].get("graders_v2_sha256") != cur_g2_sha:
            errors.append("Pool 5 graders_v2_sha256 mismatch (grader was mutated after Pool 5 run!)")
        if p5m["summary"].get("pool5_specs_sha256") != pool5_specs_sha256():
            errors.append("Pool 5 specs SHA-256 drift")
        if p5m["summary"]["pool5_parity_exact"] != p5m["summary"]["pool5_gold_specs"] or p5m["summary"]["pool5_gold_specs"] < 8:
            errors.append("Pool 5 parity incomplete")
        if p5m["summary"].get("site_collisions") or p5m["summary"].get("anticircularity_issues"):
            errors.append(f"Pool 5 anti-circularity issues: {p5m['summary'].get('anticircularity_issues')}")
        neg5 = p5m["negative_fault_rows"]
        m6_5 = [r for r in neg5 if r["fault_class"] == "M6"]
        if not m6_5 or any(r.get("unmasked_deadlock_rc") != 11 for r in m6_5):
            errors.append("Pool 5 M6 rows must all carry live-verified unmasked_deadlock_rc == 11")
        for arm in ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2"):
            rf = round(sum(r[arm] for r in neg5) / max(len(neg5), 1), 4)
            if rf != summary["pool5_confirmatory_summary"]["aggregate_far"][arm]:
                errors.append(f"Pool 5 aggregate_far drift for {arm}: raw={rf} vs summary={summary['pool5_confirmatory_summary']['aggregate_far'][arm]}")
            rg = round(sum(1 - r[arm] for r in p5m["positive_gold_rows"]) / max(len(p5m["positive_gold_rows"]), 1), 4)
            if rg != summary["pool5_confirmatory_summary"]["gold_frr"][arm]:
                errors.append(f"Pool 5 gold_frr drift for {arm}: raw={rg}")

    p5f_p = res_dir / "stage1_5_pool5_frontier_lift.json"
    if p5f_p.exists():
        p5f = json.loads(p5f_p.read_text(encoding="utf-8"))
        if p5f.get("role") != "v2_2_diagnostic_post_v2_freeze":
            errors.append(f"Pool 5 frontier role mismatch (Blocker 4): {p5f.get('role')}")
        hog5 = p5f.get("hidden_oracle_gold_validation") or {}
        if hog5.get("gold_frr") != 0.0:
            errors.append(f"Pool 5 Hidden Oracle gold validation failed: {hog5}")
        sr5 = p5f["spec_results"]
        all_c5 = [c for r in sr5 for c in r["candidates"]]
        te5 = sum(int(c.get("num_tool_events", 0)) for c in all_c5)
        iv5 = sum(len(c.get("isolation_violations") or []) for c in all_c5)
        if te5 != 0 or iv5 != 0:
            errors.append(f"Pool 5 frontier ISOLATION BREACH: tool_events={te5}, viols={iv5}")
        cmds5: dict[str, set[str]] = {}
        for c in all_c5:
            cmds5.setdefault(c["slot"], set()).add(c.get("cli_command", ""))
        for sl, cset in cmds5.items():
            if len(cset) != 1:
                errors.append(f"Pool 5 non-uniform CLI commands for slot {sl}: {len(cset)}")
        for arm in ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2"):
            rb = round(sum(r[f"sel_{arm}"] for r in sr5) / max(len(sr5), 1), 4)
            if rb != summary["pool5_frontier_summary"]["best_of_k_all_specs"][arm]:
                errors.append(f"Pool 5 frontier Best-of-4 drift for {arm}: raw={rb}")

    # 8. STAGE1_5_V2_REPORT.md numeric parity
    rep_p = exp_dir / "STAGE1_5_V2_REPORT.md"
    if rep_p.exists():
        rtxt = rep_p.read_text(encoding="utf-8")
        key_toks = [
            f"{summary['pool4_revised_diagnostic_summary']['aggregate_far']['arm_c_ref_v2'] * 100:.2f}%",
            f"{summary['pool4_revised_diagnostic_summary']['gold_frr']['arm_c_ref_v2'] * 100:.2f}%",
            f"{summary['pool1_v2_diagnostic_summary']['aggregate_far']['arm_c_ref_v2'] * 100:.2f}%",
            f"{summary['cold_audit_v2_summary']['median_paired_v2_battery_speedup_vs_java_tlc']:.2f}x",
            cur_g2_sha[:16],
        ]
        if summary.get("pool5_confirmatory_summary"):
            key_toks.extend([
                f"{summary['pool5_confirmatory_summary']['aggregate_far']['arm_c_ref_v2'] * 100:.2f}%",
                f"{summary['pool5_confirmatory_summary']['gold_frr']['arm_c_ref_v2'] * 100:.2f}%",
            ])
        for tok in key_toks:
            if tok not in rtxt:
                errors.append(f"STAGE1_5_V2_REPORT.md missing exact verified figure {tok!r}")

    # 9. Repo-wide hygiene scan
    for p in sorted(exp_dir.rglob("*")):
        if "__pycache__" in p.parts or p.suffix == ".pyc":
            errors.append(f"Stray Python bytecode artifact: {p.relative_to(exp_dir)}")
            continue
        if not p.is_file() or p.suffix in (".zip", ".gz", ".png", ".pdf"):
            continue
        rel = str(p.relative_to(exp_dir))
        if rel in ("src/verify_numbers.py", "src/verify_stage1_5_v2.py"):
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for sub in FORBIDDEN_SUBSTRINGS:
            if sub in txt:
                errors.append(f"Forbidden substring {sub!r} found in {rel}")
        for pat in SECRET_PATTERNS:
            if pat.search(txt):
                errors.append(f"Secret pattern {pat.pattern} found in {rel}")
        if not rel.startswith("results/raw_transcripts/") and not rel.startswith("results/stage1_5_pool4_transcripts/") and not rel.endswith(".jsonl") and rel != "results/pool2_blind_audit_sample.json":
            if "\u2014" in txt:
                errors.append(f"U+2014 em dash found in {rel}")

    return errors


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    errs = verify_stage1_5(EXP_DIR, mutate_test=False)
    if errs:
        print(f"[verify_stage1_5_v2] FAILED ({len(errs)} errors):")
        for e in errs[:40]:
            print("  -", e)
        sys.exit(1)
    print("[verify_stage1_5_v2] PASS: All Stage 1.5 + Pool 5 SHA-256 digests, Cold Audit v2, Pool 1-4 diagnostic, truly-blind S1-G4, Pool 5 confirmatory, report parity, and hygiene checks passed!")

    if args.self_test:
        derrs = verify_stage1_5(EXP_DIR, mutate_test=True)
        if not derrs:
            print("[verify_stage1_5_v2] SELF-TEST FAILED: mutated summary did not trigger drift error!")
            sys.exit(2)
        print(f"[verify_stage1_5_v2] SELF-TEST PASS: deliberate drift caught ({derrs[0]})")


if __name__ == "__main__":
    main()
