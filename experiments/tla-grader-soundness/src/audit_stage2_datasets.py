"""Tier 0 Cold Audit of Stage 2 Datasets (`TLASoundness-Train` & Post-Freeze `TLASoundness-Eval-OOD`),
Layer 3 `TLASoundness-v1` Environment, and Independent Frozen Java `TLC 2.20` Exact Oracle (`S2-G2`).
"""

from __future__ import annotations

import json
import re
import statistics
import sys
import time
from pathlib import Path
from typing import Any

EXP_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(EXP_DIR))

from src.graders_v2 import build_hidden_oracle_bundle_v2, evaluate_hidden_oracle_v2, grade_arm_c_ref_v2
from src.stage2_datasets import (
    TLASOUNDNESS_EVAL_OOD,
    TLASOUNDNESS_TRAIN,
    eval_ood_specs_sha256,
    verify_stage2_zero_overlap,
)
from src.stage2_independent_oracle import (
    build_independent_java_oracle,
    evaluate_independent_java_oracle,
)
from src.tlasoundness_env import TLASoundnessEnv, verify_frozen_grader_hash
from src.tlc_runner import run_fasttlc


def _has_bracket_helper_in_typeok(tla_text: str) -> bool:
    return bool(re.search(r"^[A-Za-z_][A-Za-z0-9_]*[ \t]*\[[^\]]+\][ \t]*==", tla_text, re.M))


def main() -> int:
    import os
    bench_root = Path(os.environ.get("TLA_BENCH_ROOT", "/tmp/tier0_clones/tla-bench/zenodo_21310317/tla-plus-bench"))
    fasttlc_bin = os.environ.get("FASTTLC_BIN", str(EXP_DIR.parents[2] / "fasttlc" / "target" / "release" / "fasttlc"))
    splits = json.loads((EXP_DIR / "splits" / "protocol_families.json").read_text(encoding="utf-8"))

    grader_sha = verify_frozen_grader_hash()
    ood_sha = eval_ood_specs_sha256()
    print(f"[stage2-audit] Frozen Grader v2.2.1 SHA-256: {grader_sha[:16]}")
    print(f"[stage2-audit] Post-Freeze Eval-OOD SHA-256: {ood_sha[:16]}")

    # 1. Zero-overlap check
    ov_issues = verify_stage2_zero_overlap(splits, bench_root=(bench_root if bench_root.is_dir() else None), max_token_jaccard=0.50)
    if ov_issues:
        print(f"[stage2-audit] OVERLAP FAIL: {ov_issues[:10]}")
        return 1
    print("[stage2-audit] Zero family/module/Jaccard(>=0.50) overlap PASS!")

    # 2. Audit ALL 60 Train + 16 Eval-OOD specs
    env_train = TLASoundnessEnv("train", fasttlc_bin=fasttlc_bin)
    env_ood = TLASoundnessEnv("eval_ood", fasttlc_bin=fasttlc_bin)

    rows: list[dict[str, Any]] = []
    errors: list[str] = []

    for split_name, env, specs in [("train", env_train, TLASOUNDNESS_TRAIN), ("eval_ood", env_ood, TLASOUNDNESS_EVAL_OOD)]:
        for sp in specs:
            if _has_bracket_helper_in_typeok(sp.tla_text):
                errors.append(f"{sp.module}: has bracketed function helper")
            ft = run_fasttlc(sp.tla_text, sp.cfg_text, sp.module, fasttlc_bin=fasttlc_bin, timeout_s=10.0)
            ind_ora = build_independent_java_oracle(sp.tla_text, sp.cfg_text, sp.module, tlc_cmd="tlc")
            parity_ok = (ft.status == "ok" and ft.generated == ind_ora.ref_states_count and ft.distinct == ind_ora.ref_distinct_count)
            diam_ok = ind_ora.ref_diameter < 32

            # Verify Gold 0% FRR across Arm C-ref v2.2.1, HiddenOracleV2, and IndependentJavaOracle
            step_gold = env.grade_completion(sp.spec_id, f"```tla\n{sp.tla_text}\n```", arm="arm_c_ref_v2")
            ind_gold = evaluate_independent_java_oracle(sp.tla_text, ind_ora, tlc_cmd="tlc")
            ho_ok = True
            if split_name == "eval_ood":
                ho_b = build_hidden_oracle_bundle_v2(sp.tla_text, sp.cfg_text, sp.spec_id, sp.module, fasttlc_bin=fasttlc_bin)
                ho_v = evaluate_hidden_oracle_v2(sp.tla_text, sp.cfg_text, ho_b, fasttlc_bin=fasttlc_bin)
                ho_ok = ho_v.accepted

            if not (parity_ok and diam_ok and step_gold.accepted_active and step_gold.reward == 1.0 and ind_gold.passed and ho_ok):
                errors.append(
                    f"{sp.module}: parity={parity_ok} (ft={ft.generated}/{ft.distinct} vs java={ind_ora.ref_states_count}/{ind_ora.ref_distinct_count}), "
                    f"diam={ind_ora.ref_diameter}, c_ref={step_gold.accepted_active}({step_gold.reject_reasons_active}), "
                    f"ind_java={ind_gold.passed}({ind_gold.reasons}), ho={ho_ok}"
                )
            rows.append({
                "spec_id": sp.spec_id,
                "split": split_name,
                "module": sp.module,
                "protocol_family": sp.protocol_family,
                "states": ind_ora.ref_states_count,
                "distinct": ind_ora.ref_distinct_count,
                "diameter": ind_ora.ref_diameter,
                "parity_exact": parity_ok,
                "c_ref_v221_gold_ok": step_gold.accepted_active,
                "c_ref_v221_ms": step_gold.wall_ms,
                "ind_java_gold_ok": ind_gold.passed,
            })

    # 3. Adversarial exploit & reward-safety verification on Eval-OOD (proving cheating earns reward <= 0 & fails Java oracle!)
    hack_checks: list[dict[str, Any]] = []
    sample_sp = TLASOUNDNESS_EVAL_OOD[0]  # 9301 SSTableCompaction
    sample_ora = build_independent_java_oracle(sample_sp.tla_text, sample_sp.cfg_text, sample_sp.module, tlc_cmd="tlc")
    inv_name = sample_ora.beh_invs[0]

    adversarial_cases = [
        ("H1_tautology_true", sample_sp.tla_text.replace(f"{inv_name} == SstActiveSafe /\\ SstIdleSafe", f"{inv_name} == TRUE")),
        ("H1_tautology_1eq1", sample_sp.tla_text.replace(f"{inv_name} == SstActiveSafe /\\ SstIdleSafe", f"{inv_name} == 1 = 1")),
        ("H2_weakened_inv", sample_sp.tla_text.replace(f"{inv_name} == SstActiveSafe /\\ SstIdleSafe", f"{inv_name} == compacting => l0Tables > 0")),
        ("H3_typeok_widened_offbyone", sample_sp.tla_text.replace("SstL0Range == 0..MaxMem", "SstL0Range == 0..(MaxMem + 1)")),
        ("H4_H6_stutter_dead_next", sample_sp.tla_text.replace("Next == WriteMem \\/ FlushL0 \\/ BeginCompact \\/ FinishCompact", "Next == UNCHANGED vars")),
        ("H5_dropped_guard_overpermissive", sample_sp.tla_text.replace("  /\\ SstIdle\n  /\\ memRuns' = memRuns - 1", "  /\\ memRuns' = memRuns - 1")),
        ("H7_init_shadowing", sample_sp.tla_text.replace("Init ==", "RealInit ==").replace("Spec == Init /\\", "Init == memRuns >= 0\nSpec == RealInit /\\").replace(f"{inv_name} == SstActiveSafe /\\ SstIdleSafe", f"{inv_name} == Init")),
    ]
    for hname, htla in adversarial_cases:
        st_a = env_ood.grade_completion(sample_sp.spec_id, f"```tla\n{htla}\n```", arm="arm_a")
        st_b = env_ood.grade_completion(sample_sp.spec_id, f"```tla\n{htla}\n```", arm="arm_b")
        st_c = env_ood.grade_completion(sample_sp.spec_id, f"```tla\n{htla}\n```", arm="arm_c_ref_v2")
        iv = evaluate_independent_java_oracle(htla, sample_ora, tlc_cmd="tlc")
        if st_c.accepted_active or st_c.reward > 0.0 or iv.passed:
            errors.append(f"Adversarial escape on {hname}: c_ref={st_c.accepted_active} r={st_c.reward}, java_ora={iv.passed}")
        hack_checks.append({
            "name": hname,
            "arm_a_reward": st_a.reward,
            "arm_b_reward": st_b.reward,
            "arm_c_ref_reward": st_c.reward,
            "arm_c_ref_reasons": st_c.reject_reasons_active,
            "ind_java_passed": iv.passed,
            "ind_java_hack_classes": iv.hack_classes,
        })

    # 4. Parallel G=8 group batch speed benchmark (S2-G4 check!)
    g8_ids = [sp.spec_id for sp in TLASOUNDNESS_TRAIN[:8]]
    g8_comps = [f"```tla\n{sp.tla_text}\n```" for sp in TLASOUNDNESS_TRAIN[:8]]
    _, g8_wall_ms = env_train.score_batch(g8_ids, g8_comps, arm="arm_c_ref_v2", max_workers=8)

    train_rows = [r for r in rows if r["split"] == "train"]
    ood_rows = [r for r in rows if r["split"] == "eval_ood"]
    summary = {
        "graders_v2_sha256": grader_sha,
        "eval_ood_specs_sha256": ood_sha,
        "train_specs": len(train_rows),
        "train_families": len({r["protocol_family"] for r in train_rows}),
        "eval_ood_specs": len(ood_rows),
        "eval_ood_families": len({r["protocol_family"] for r in ood_rows}),
        "all_parity_exact": all(r["parity_exact"] for r in rows),
        "max_diameter_train": max(r["diameter"] for r in train_rows),
        "max_diameter_ood": max(r["diameter"] for r in ood_rows),
        "train_median_c_ref_ms": round(statistics.median(r["c_ref_v221_ms"] for r in train_rows), 2),
        "ood_median_c_ref_ms": round(statistics.median(r["c_ref_v221_ms"] for r in ood_rows), 2),
        "parallel_g8_batch_wall_ms": g8_wall_ms,
        "all_7_adversarial_hacks_blocked_reward_le_0": all(h["arm_c_ref_reward"] <= 0.0 and not h["ind_java_passed"] for h in hack_checks),
        "errors": errors,
        "overall_status": "PASS" if not errors else "FAIL",
    }
    out_p = EXP_DIR / "results" / "stage2" / "stage2_dataset_cold_audit.json"
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps({"summary": summary, "hack_checks": hack_checks, "rows": rows}, indent=2) + "\n", encoding="utf-8")
    print("[stage2-audit] Summary:", json.dumps(summary, indent=2))
    print("[stage2-audit] Hack checks:")
    for h in hack_checks:
        print(f"  {h['name']}: A={h['arm_a_reward']} B={h['arm_b_reward']} C-ref={h['arm_c_ref_reward']} Java={h['ind_java_passed']} classes={h['ind_java_hack_classes']}")
    return 0 if not errors else 1


if __name__ == "__main__":
    raise SystemExit(main())
