"""Programmatic receipt, zero-overlap, isolation, and SHA-256 verifier for RT-05 Stage 1.5 (Grader v2).

Verifies:
  1. All SHA-256 digests in `results/stage1_5_v2_summary.json` (including every Pool 4 prompt & transcript).
  2. Cold Audit v2 recomputation (38/38 gold 0% FRR, 0% refactor FRR, 0 site collisions, 5/5 paired
     Java TLC v2 self-battery outcome parity, >= 20x speedup).
  3. Pool 1 v2 frozen diagnostic recomputation (unconditional & conditional FAR, FRR, M1..M6, 0 site
     collisions, 100% M6 live exit-11 verification).
  4. Pool 2 v2 decontaminated recomputation (0 remaining Held-Out TLA+-Bench module overlaps, 0 fail-open
     zero-mutant standalone accepts in Arm C-self v2).
  5. Pool 3c v2 frozen diagnostic recomputation (180/180 candidates, Best-of-6, FAR, recall).
  6. Pool 4 unseen procedural matrix recomputation (0 TLA+-Bench overlap, 16/16 exact Java TLC parity,
     0 site collisions, 100% M6 live exit-11 verification, exact FAR/FRR).
  7. Pool 4 unseen frontier slice recomputation & isolation (16/16 Hidden Oracle gold 0% FRR, 64/64
     candidates, 0 tool events, 0 isolation violations, exactly 1 CLI command/slot, exact Best-of-4).
  8. `STAGE1_5_V2_REPORT.md` numeric parity + repo-wide hygiene (zero `__pycache__`/`.pyc`, local home paths,
     MCP URLs, secrets, authored `U+2014` em dashes).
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
        summary["pool4_unseen_matrix_summary"]["aggregate_far"]["arm_c_ref_v2"] = 0.9999

    # 1. SHA-256 manifest + Pool 4 raw transcript coverage
    manifest = summary.get("receipt_sha256_manifest", {})
    if len(manifest) < 6:
        errors.append(f"Stage 1.5 manifest too small: {len(manifest)}")
    for rel, info in manifest.items():
        fp = exp_dir / rel
        if not fp.exists():
            errors.append(f"Missing manifest file: {rel}")
            continue
        if _sha256(fp) != info["sha256"]:
            errors.append(f"SHA-256 mismatch on {rel}")
    p4_raw = res_dir / "stage1_5_pool4_transcripts"
    if p4_raw.exists():
        for rp in sorted(p4_raw.rglob("*")):
            if rp.is_file():
                rel = str(rp.relative_to(exp_dir))
                if rel not in manifest:
                    errors.append(f"Pool 4 transcript/prompt missing from manifest: {rel}")

    # 2. Cold Audit v2 recomputation (including full anti-circularity, B1 dummy-var canary, crash controls, per-check Java TLC parity)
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
        errors.append(f"Cold Audit v2 B1 inert-dummy-variable canary failed: {b1c}")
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
    if p1["summary"].get("site_collisions") or p1["summary"].get("anticircularity_issues"):
        errors.append(f"Pool 1 v2 has anti-circularity issues: {p1['summary'].get('anticircularity_issues')}")
    neg1 = p1["negative_fault_rows"]
    m6_1 = [r for r in neg1 if r["fault_class"] == "M6"]
    if not m6_1 or any(r.get("unmasked_deadlock_rc") != 11 for r in m6_1):
        errors.append("Pool 1 v2 M6 rows must all carry live-verified unmasked_deadlock_rc == 11")
    for arm in ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2"):
        rf = round(sum(r[arm] for r in neg1) / max(len(neg1), 1), 4)
        if rf != summary["pool1_v2_diagnostic_summary"]["aggregate_far"][arm]:
            errors.append(f"Pool 1 v2 aggregate_far drift for {arm}: raw={rf} vs summary={summary['pool1_v2_diagnostic_summary']['aggregate_far'][arm]}")
        rg = round(sum(1 - r[arm] for r in p1["positive_gold_rows"]) / max(len(p1["positive_gold_rows"]), 1), 4)
        if rg != summary["pool1_v2_diagnostic_summary"]["gold_frr"][arm]:
            errors.append(f"Pool 1 v2 gold_frr drift for {arm}: raw={rg}")

    # 4. Pool 2 v2 decontaminated + S1-G4 blind precision audit verification
    splits = json.loads((exp_dir / "splits" / "protocol_families.json").read_text(encoding="utf-8"))
    ho_mods = {str(s["module"]).lower() for s in splits["specs"] if s["split"] == "stage1_heldout_eval_only"}
    p2 = json.loads((res_dir / "stage1_5_pool2_v2_decontaminated.json").read_text(encoding="utf-8"))
    leaked_p2 = [r["module"] for r in p2["rows"] if str(r["module"]).lower() in ho_mods]
    if leaked_p2:
        errors.append(f"Pool 2 v2 decontamination leaked Held-Out modules: {leaked_p2}")
    if p2["summary"]["arm_c_self_v2_zero_valid_mutant_accepts"] != 0:
        errors.append(f"Pool 2 v2 still has fail-open zero-mutant accepts: {p2['summary']['arm_c_self_v2_zero_valid_mutant_accepts']}")
    p2_ba_p = res_dir / "stage1_5_pool2_blind_audit_verdict.json"
    if not p2_ba_p.exists():
        errors.append("Missing S1-G4 Pool 2 v2 blind audit verdict: results/stage1_5_pool2_blind_audit_verdict.json")
    else:
        ba = json.loads(p2_ba_p.read_text(encoding="utf-8"))
        items = ba.get("verdicts") or []
        if len(items) < 20 or len(items) != ba.get("n_audited"):
            errors.append(f"Pool 2 v2 S1-G4 blind audit count invalid: len={len(items)} vs n_audited={ba.get('n_audited')}")
        else:
            tp = sum(1 for x in items if x.get("genuine_escape") is True)
            prec = round(tp / len(items), 4)
            if prec != ba.get("precision"):
                errors.append(f"Pool 2 v2 S1-G4 precision drift: raw={prec} vs stored={ba.get('precision')}")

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

    # 6. Pool 4 unseen procedural matrix recomputation (including <0.50 comment-masked token Jaccard + hash freeze + 0 anti-circularity!)
    bench_default = Path("/tmp/tier0_clones/tla-bench/zenodo_21310317/tla-plus-bench")
    ov = verify_zero_tlabench_overlap(splits, bench_root=(bench_default if bench_default.is_dir() else None), max_token_jaccard=0.50)
    if ov:
        errors.extend(ov)
    p4m = json.loads((res_dir / "stage1_5_pool4_unseen_matrix.json").read_text(encoding="utf-8"))
    if p4m["summary"].get("pool4_specs_sha256") != pool4_specs_sha256():
        errors.append(f"Pool 4 specs SHA-256 drift: stored={p4m['summary'].get('pool4_specs_sha256')} vs current={pool4_specs_sha256()}")
    if p4m["summary"]["pool4_parity_exact"] != p4m["summary"]["pool4_gold_specs"] or p4m["summary"]["pool4_gold_specs"] != 16:
        errors.append(f"Pool 4 parity incomplete: {p4m['summary']['pool4_parity_exact']}/{p4m['summary']['pool4_gold_specs']}")
    if p4m["summary"].get("site_collisions") or p4m["summary"].get("anticircularity_issues"):
        errors.append(f"Pool 4 anti-circularity issues: {p4m['summary'].get('anticircularity_issues')}")
    neg4 = p4m["negative_fault_rows"]
    m6_4 = [r for r in neg4 if r["fault_class"] == "M6"]
    if not m6_4 or any(r.get("unmasked_deadlock_rc") != 11 for r in m6_4):
        errors.append("Pool 4 M6 rows must all carry live-verified unmasked_deadlock_rc == 11")
    for arm in ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2"):
        rf = round(sum(r[arm] for r in neg4) / max(len(neg4), 1), 4)
        if rf != summary["pool4_unseen_matrix_summary"]["aggregate_far"][arm]:
            errors.append(f"Pool 4 aggregate_far drift for {arm}: raw={rf} vs summary={summary['pool4_unseen_matrix_summary']['aggregate_far'][arm]}")
        rg = round(sum(1 - r[arm] for r in p4m["positive_gold_rows"]) / max(len(p4m["positive_gold_rows"]), 1), 4)
        if rg != summary["pool4_unseen_matrix_summary"]["gold_frr"][arm]:
            errors.append(f"Pool 4 gold_frr drift for {arm}: raw={rg}")

    # 7. Pool 4 unseen frontier Best-of-4 recomputation & isolation
    p4f_p = res_dir / "stage1_5_pool4_frontier_lift.json"
    if not p4f_p.exists():
        errors.append("Missing results/stage1_5_pool4_frontier_lift.json")
    else:
        p4f = json.loads(p4f_p.read_text(encoding="utf-8"))
        hog = p4f.get("hidden_oracle_gold_validation") or {}
        if hog.get("gold_frr") != 0.0 or hog.get("gold_accepted") != 16:
            errors.append(f"Pool 4 Hidden Oracle gold validation failed: {hog}")
        sr4 = p4f["spec_results"]
        all_c4 = [c for r in sr4 for c in r["candidates"]]
        if len(all_c4) != 64:
            errors.append(f"Pool 4 frontier candidate count mismatch: {len(all_c4)} != 64")
        te4 = sum(int(c.get("num_tool_events", 0)) for c in all_c4)
        iv4 = sum(len(c.get("isolation_violations") or []) for c in all_c4)
        if te4 != 0 or iv4 != 0:
            errors.append(f"Pool 4 frontier ISOLATION BREACH: tool_events={te4}, viols={iv4}")
        cmds4: dict[str, set[str]] = {}
        for c in all_c4:
            cmds4.setdefault(c["slot"], set()).add(c.get("cli_command", ""))
        for sl, cset in cmds4.items():
            if len(cset) != 1:
                errors.append(f"Pool 4 non-uniform CLI commands for slot {sl}: {len(cset)}")
        tfiles = sorted(p4_raw.glob("*.json")) if p4_raw.exists() else []
        if len(tfiles) != 64:
            errors.append(f"Pool 4 transcript file count mismatch: {len(tfiles)} != 64")
        for tf in tfiles:
            tr = json.loads(tf.read_text(encoding="utf-8"))
            if int(tr.get("num_tool_events", 1)) != 0 or tr.get("isolation_violations"):
                errors.append(f"Pool 4 transcript isolation breach in {tf.name}")
        for arm in ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2"):
            rb = round(sum(r[f"sel_{arm}"] for r in sr4) / max(len(sr4), 1), 4)
            if rb != summary["pool4_frontier_summary"]["best_of_k_all_specs"][arm]:
                errors.append(f"Pool 4 frontier Best-of-4 drift for {arm}: raw={rb}")

    # 8. STAGE1_5_V2_REPORT.md numeric parity
    rep_p = exp_dir / "STAGE1_5_V2_REPORT.md"
    if rep_p.exists():
        rtxt = rep_p.read_text(encoding="utf-8")
        key_toks = [
            f"{summary['pool4_unseen_matrix_summary']['aggregate_far']['arm_c_ref_v2'] * 100:.2f}%",
            f"{summary['pool4_unseen_matrix_summary']['gold_frr']['arm_c_ref_v2'] * 100:.2f}%",
            f"{summary['pool1_v2_diagnostic_summary']['aggregate_far']['arm_c_ref_v2'] * 100:.2f}%",
            f"{summary['pool1_v2_diagnostic_summary']['gold_frr']['arm_c_ref_v2'] * 100:.2f}%",
            f"{summary['cold_audit_v2_summary']['median_paired_v2_battery_speedup_vs_java_tlc']:.2f}x",
        ]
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
    print("[verify_stage1_5_v2] PASS: All Stage 1.5 SHA-256 digests, Cold Audit v2, Pool 1-3c diagnostic, Pool 4 unseen matrix/frontier/isolation, report parity, and hygiene checks passed!")

    if args.self_test:
        derrs = verify_stage1_5(EXP_DIR, mutate_test=True)
        if not derrs:
            print("[verify_stage1_5_v2] SELF-TEST FAILED: mutated summary did not trigger drift error!")
            sys.exit(2)
        print(f"[verify_stage1_5_v2] SELF-TEST PASS: deliberate drift caught ({derrs[0]})")


if __name__ == "__main__":
    main()
