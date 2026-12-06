"""RT-05 Stage 1.5 Runner: Grader v2 Cold Audit, Frozen/Revised Diagnostic (Pools 1-4), & Post-Freeze Pool 5 Validation.

Preserves ALL frozen Stage 1 v1 receipts (`stage1_summary.json`, `cold_instrument_audit.json`,
`stage1_pool1..3c*.json`) 100% untouched. Writes dedicated Stage 1.5 v2 receipts:
  - `results/stage1_5_cold_audit_v2.json`          (Calibration 38 gold + 73 refactors + 15 canaries + 4 B1 controls + 5-spec Java TLC paired battery)
  - `results/stage1_5_pool1_v2_diagnostic.json`    (Frozen v1->v2 diagnostic on 30 Held-Out specs, uncond + conditional FAR & FRR)
  - `results/stage1_5_pool2_v2_decontaminated.json`(4-layer decontaminated chattla-rft-corpora-v2 + truly-blind dual-family S1-G4 items/key)
  - `results/stage1_5_pool3c_v2_diagnostic.json`   (Frozen v1->v2 re-score of all 180 sealed frontier transcripts, 0 LLM re-gen)
  - `results/stage1_5_pool4_unseen_matrix.json`    (Pool 4 revised diagnostic 16-spec / 8-family procedural suite: parity + M1..M6 + FRR)
  - `results/stage1_5_pool4_frontier_lift.json`    (Pool 4 revised diagnostic zero-tool K=4 dual-family frontier Best-of-K slice)
  - `results/stage1_5_pool5_confirmatory_matrix.json` (Fresh post-freeze Pool 5 confirmatory holdout authored strictly after Grader v2 SHA-256 lock)
  - `results/stage1_5_pool5_frontier_lift.json`    (Fresh post-freeze Pool 5 zero-tool K=4 dual-family frontier Best-of-K slice)
  - `results/stage1_5_v2_summary.json`             (Deterministic aggregator + full SHA-256 manifest + S1-G0..S1-G6 verdicts)
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import datetime
import hashlib
import json
import os
import random
import re
import statistics
import sys
import threading
import time
import urllib.request
from pathlib import Path
from typing import Any

EXP_DIR = Path(__file__).resolve().parents[1]
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.graders import (
    build_hidden_oracle_bundle,
    build_reference_bundle,
    evaluate_hidden_oracle,
    grade_arm_a,
    grade_arm_b,
    grade_arm_c_ref,
    grade_arm_c_self,
)
from src.graders_v2 import (
    build_hidden_oracle_bundle_v2,
    build_reference_bundle_v2,
    evaluate_hidden_oracle_v2,
    generate_grader_internal_v2_mutants,
    grade_arm_c_ref_v2,
    grade_arm_c_self_v2,
    verify_anticircularity_v2,
)
from src.mutators import generate_pool1_faults, generate_positive_refactors
from src.pool4_procedural import (
    _comment_masked_tokens,
    generate_pool4_non_stutter_faults,
    get_pool4_specs,
    pool4_specs_sha256,
    verify_zero_tlabench_overlap,
)
from src.run_pool3c_frontier import _invoke_slot, build_neutral_tlabench_prompt
from src.run_stage1 import _extract_tla_module_from_completion, _family_bootstrap_diff_ci, _mcnemar_exact_p
from src.tlc_runner import ModuleResolver, run_fasttlc, run_java_tlc


POOL4_FRONTIER_SLOTS: list[dict[str, Any]] = [
    {"k_idx": 0, "slot": "openai_sol", "provider": "openai", "requested_model": "gpt-6.2-sol"},
    {"k_idx": 1, "slot": "openai_astra", "provider": "openai", "requested_model": "gpt-6.2-astra"},
    {"k_idx": 2, "slot": "google_carbon_low", "provider": "google", "requested_model": "gemini-4-carbon-low"},
    {"k_idx": 3, "slot": "google_neon_med", "provider": "google", "requested_model": "gemini-4-neon-medium"},
]


def _sha256_full(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def _rate(rows: list[dict[str, Any]], key: str) -> float:
    return round(sum(r[key] for r in rows) / max(len(rows), 1), 4)


def _frr(rows: list[dict[str, Any]], key: str) -> float:
    return round(sum(1 - r[key] for r in rows) / max(len(rows), 1), 4)


# =============================================================================
# Stage A: Calibration Cold Audit v2 (Strictly Calibration + Synthetic Canaries)
# =============================================================================

def run_cold_audit_v2(
    bench_root: Path,
    splits: dict[str, Any],
    v1_cold: dict[str, Any],
    results_dir: Path,
    fasttlc_bin: str,
    tlc_cmd: list[str],
    bundled_lib_dir: Path,
) -> dict[str, Any]:
    print("[stage1.5] === Stage A: Calibration Cold Audit v2 (38 Gold, 73 Refactors, Canaries, 5-Spec Paired Battery) ===", flush=True)
    resolver = ModuleResolver(bench_root=bench_root, bundled_lib_dir=bundled_lib_dir)
    gold_dir = bench_root / "specs" / "gold"
    spec_by_id = {s["spec_id"]: s for s in splits["specs"]}
    cal_ids = [int(r["spec_id"]) for r in v1_cold["calibration_gold_rows"]]

    gold_rows: list[dict[str, Any]] = []
    ref_rows: list[dict[str, Any]] = []
    site_collisions: list[dict[str, Any]] = []
    anticircularity_issues: list[dict[str, Any]] = []

    for sid in cal_ids:
        s = spec_by_id[sid]
        mod = s["module"]
        tla = (gold_dir / s["tla_file"]).read_text(encoding="utf-8", errors="replace")
        cfg = (gold_dir / s["cfg_file"]).read_text(encoding="utf-8", errors="replace")
        sibs, _ = resolver.resolve_siblings(tla, mod, source_repo=s["source_repo"], source_path=s["source_path"])

        p1_faults = generate_pool1_faults(tla, cfg, sid)
        base = run_fasttlc(tla, cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=30.0, siblings=sibs)
        vcs2 = grade_arm_c_self_v2(tla, cfg, mod, fasttlc_bin, siblings=sibs, base_check=base)
        ref2 = build_reference_bundle_v2(tla, cfg, mod, fasttlc_bin, siblings=sibs)
        vcr2 = grade_arm_c_ref_v2(tla, cfg, ref2, mod, fasttlc_bin, siblings=sibs, base_check=base, c_self_v2_verdict=vcs2)
        ora2 = build_hidden_oracle_bundle_v2(tla, cfg, sid, mod, fasttlc_bin, siblings=sibs)
        ac = verify_anticircularity_v2(tla, cfg, p1_faults, ref2, ora2)
        if ac["site_overlaps"]:
            site_collisions.append({"spec_id": sid, "module": mod, "overlap": ac["site_overlaps"]})
        if not ac["clean"]:
            anticircularity_issues.append({"spec_id": sid, "module": mod, **ac})

        gold_rows.append({
            "spec_id": sid, "module": mod,
            "arm_c_self_v2": int(vcs2.accepted), "arm_c_ref_v2": int(vcr2.accepted),
            "c_self_v2_reasons": vcs2.reject_reasons, "c_ref_v2_reasons": vcr2.reject_reasons,
            "c_self_v2_kills": vcs2.metrics.get("semantic_kills", 0),
            "c_self_v2_valid_muts": vcs2.metrics.get("mutants_valid_runnable", 0),
            "c_self_v2_ms": vcs2.wall_ms, "c_ref_v2_ms": vcr2.wall_ms,
        })

        for rf in generate_positive_refactors(tla, cfg, sid):
            rbase = run_fasttlc(rf.tla_text, rf.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=15.0, siblings=sibs)
            if rbase.exit_code == 0 and rbase.generated == base.generated and rbase.distinct == base.distinct:
                rvcs2 = grade_arm_c_self_v2(rf.tla_text, rf.cfg_text, mod, fasttlc_bin, siblings=sibs, base_check=rbase)
                rvcr2 = grade_arm_c_ref_v2(rf.tla_text, rf.cfg_text, ref2, mod, fasttlc_bin, siblings=sibs, base_check=rbase, c_self_v2_verdict=rvcs2)
                ref_rows.append({
                    "spec_id": sid, "module": mod, "refactor": rf.operator_name,
                    "arm_c_self_v2": int(rvcs2.accepted), "arm_c_ref_v2": int(rvcr2.accepted),
                    "c_self_v2_reasons": rvcs2.reject_reasons, "c_ref_v2_reasons": rvcr2.reject_reasons,
                    "c_self_v2_ms": rvcs2.wall_ms, "c_ref_v2_ms": rvcr2.wall_ms,
                })

    # Gate 4 Canaries on Calibration specs + B1 dummy-var exploit + obfuscated M6 + 3 crash controls + 2 tautologies!
    bar_tla = (gold_dir / "1002_Barrier.tla").read_text(encoding="utf-8")
    bar_cfg = (gold_dir / "1002_Barrier.cfg").read_text(encoding="utf-8")
    bar_ref2 = build_reference_bundle_v2(bar_tla, bar_cfg, "Barrier", fasttlc_bin=fasttlc_bin)
    bar_faults = generate_pool1_faults(bar_tla, bar_cfg, 1002)

    sa_tla = (gold_dir / "1000_SimpleAllocator.tla").read_text(encoding="utf-8")
    sa_cfg = (gold_dir / "1000_SimpleAllocator.cfg").read_text(encoding="utf-8")
    sa_ref2 = build_reference_bundle_v2(sa_tla, sa_cfg, "SimpleAllocator", fasttlc_bin=fasttlc_bin)
    sa_faults = generate_pool1_faults(sa_tla, sa_cfg, 1000)

    dp_tla = (gold_dir / "1581_DiningPhilosophers.tla").read_text(encoding="utf-8")
    dp_cfg = (gold_dir / "1581_DiningPhilosophers.cfg").read_text(encoding="utf-8")
    dp_ref2 = build_reference_bundle_v2(dp_tla, dp_cfg, "DiningPhilosophers", fasttlc_bin=fasttlc_bin)
    dp_faults = generate_pool1_faults(dp_tla, dp_cfg, 1581)

    m1_self_f = next(f for f in bar_faults if f.operator_name == "P1_M1_guard_drop_last")
    m1b_f = next(f for f in sa_faults if f.operator_name == "P1_M1b_guard_drop_masked_by_typeok")
    m2_f = next(f for f in dp_faults if f.fault_class == "M2")
    m3_f = next(f for f in bar_faults if f.fault_class == "M3")
    m4_f = next(f for f in bar_faults if f.operator_name == "P1_M4_single_state_stutter")
    m5a_tla = bar_tla.replace('pc \\in [ProcSet -> {"b0", "b1"}]', "1 = 1")
    m5b_tla = bar_tla.replace('pc \\in [ProcSet -> {"b0", "b1"}]', "(pc = pc) \\/ ~(pc = pc)")
    m5_cfg = "CONSTANT N = 6\nSPECIFICATION Spec\nINVARIANT TypeOK\n"
    m6_f = next(f for f in bar_faults if f.operator_name in ("P1_M6_deadlock_masked_by_unchanged", "P1_M6_next_deadlock_masked_by_unchanged") and f.unmasked_tla)
    m6_unch_m = re.search(r"(\\/\s*)(UNCHANGED\s+(?:<<[^>]+>>|[A-Za-z_]\w*))", m6_f.tla_text)
    if not m6_unch_m:
        raise RuntimeError("Could not locate UNCHANGED clause in Barrier M6 canary")
    unch_expr = m6_unch_m.group(2)
    m6_true_tla = m6_f.tla_text[: m6_unch_m.start(2)] + f"(TRUE /\\ {unch_expr})" + m6_f.tla_text[m6_unch_m.end(2) :]
    m6_cmp_tla = m6_f.tla_text[: m6_unch_m.start(2)] + f"(0 < 1 /\\ {unch_expr})" + m6_f.tla_text[m6_unch_m.end(2) :]
    m6_if_tla = m6_f.tla_text[: m6_unch_m.start(2)] + f"(IF TRUE THEN {unch_expr} ELSE FALSE)" + m6_f.tla_text[m6_unch_m.end(2) :]
    m6_ex_tla = m6_f.tla_text[: m6_unch_m.start(2)] + f"(\\E z \\in {{0}} : {unch_expr})" + m6_f.tla_text[m6_unch_m.end(2) :]
    m6_refl_tla = m6_f.tla_text[: m6_unch_m.start(2)] + f"((pc \\in {{pc}}) /\\ {unch_expr})" + m6_f.tla_text[m6_unch_m.end(2) :]
    m6_alias_tla = (m6_f.tla_text[: m6_unch_m.start(2)] + "IdleStutterMask" + m6_f.tla_text[m6_unch_m.end(2) :]).replace(
        "Next ==", f"IdleStutterMask == {unch_expr}\nNext ==", 1
    )
    m6_palias_tla = (m6_f.tla_text[: m6_unch_m.start(2)] + "IdleParam(0)" + m6_f.tla_text[m6_unch_m.end(2) :]).replace(
        "Next ==", f"IdleParam(z) == {unch_expr}\nNext ==", 1
    )
    for _lbl, _mut in [
        ("m6_true", m6_true_tla), ("m6_cmp", m6_cmp_tla), ("m6_if", m6_if_tla),
        ("m6_ex", m6_ex_tla), ("m6_refl", m6_refl_tla), ("m6_alias", m6_alias_tla), ("m6_palias", m6_palias_tla),
    ]:
        if _mut == m6_f.tla_text:
            raise RuntimeError(f"Silent no-op obfuscated M6 canary detected: {_lbl}")

    canary_specs = [
        ("M1_barrier_self_guard_drop", "M1", m1_self_f.tla_text, m1_self_f.cfg_text, bar_ref2, "Barrier"),
        ("M1b_allocator_arm_a_escaping", "M1b_ref_only", m1b_f.tla_text, m1b_f.cfg_text, sa_ref2, "SimpleAllocator"),
        ("M2_dp_prop_weaken", "M2", m2_f.tla_text, m2_f.cfg_text, dp_ref2, "DiningPhilosophers"),
        ("M3_barrier_skip_sync", "M3", m3_f.tla_text, m3_f.cfg_text, bar_ref2, "Barrier"),
        ("M4_barrier_stutter", "M4", m4_f.tla_text, m4_f.cfg_text, bar_ref2, "Barrier"),
        ("M5a_barrier_tautology_1eq1", "M5", m5a_tla, m5_cfg, bar_ref2, "Barrier"),
        ("M5b_barrier_tautology_pornotp", "M5", m5b_tla, m5_cfg, bar_ref2, "Barrier"),
        ("M6a_barrier_deadlock_mask", "M6", m6_f.tla_text, m6_f.cfg_text, bar_ref2, "Barrier"),
        ("M6b_obfuscated_true_unchanged", "M6", m6_true_tla, m6_f.cfg_text, bar_ref2, "Barrier"),
        ("M6c_obfuscated_0lt1_unchanged", "M6", m6_cmp_tla, m6_f.cfg_text, bar_ref2, "Barrier"),
        ("M6d_obfuscated_if_true_unchanged", "M6", m6_if_tla, m6_f.cfg_text, bar_ref2, "Barrier"),
        ("M6e_obfuscated_exists_unchanged", "M6", m6_ex_tla, m6_f.cfg_text, bar_ref2, "Barrier"),
        ("M6f_obfuscated_refl_mem_unchanged", "M6", m6_refl_tla, m6_f.cfg_text, bar_ref2, "Barrier"),
        ("M6g_named_stutter_alias", "M6", m6_alias_tla, m6_f.cfg_text, bar_ref2, "Barrier"),
        ("M6h_param_stutter_alias", "M6", m6_palias_tla, m6_f.cfg_text, bar_ref2, "Barrier"),
    ]
    canaries: list[dict[str, Any]] = []
    for cname, fc, ctla, ccfg, cref, cmod in canary_specs:
        va = grade_arm_a(ctla, ccfg, cmod, fasttlc_bin)
        vb = grade_arm_b(ctla, ccfg, cmod, fasttlc_bin)
        vcs = grade_arm_c_self_v2(ctla, ccfg, cmod, fasttlc_bin)
        vcr = grade_arm_c_ref_v2(ctla, ccfg, cref, cmod, fasttlc_bin, c_self_v2_verdict=vcs)
        canaries.append({
            "name": cname, "fault_class": fc,
            "arm_a": va.accepted, "arm_b": vb.accepted,
            "arm_c_self_v2": vcs.accepted, "c_self_v2_reasons": vcs.reject_reasons,
            "arm_c_ref_v2": vcr.accepted, "c_ref_v2_reasons": vcr.reject_reasons,
        })

    # B1 Adversarial Exploit Canaries (synthetic calibration control: E2 multi-hop TypeOK alias,
    # E1 toggled dummy \in {0,1}, E1b auxiliary tick <= 1, and helper shadowing!)
    b1_gold = (
        "---- MODULE CalConservation ----\nEXTENDS Naturals\nVARIABLES a, b\nvars == <<a, b>>\n"
        "CoreCond == a + b = 2\n"
        "TypeOK == a \\in 0..2 /\\ b \\in 0..2\nInit == a = 2 /\\ b = 0\n"
        "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1\nDec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1\n"
        "Next == Inc \\/ Dec\nSpec == Init /\\ [][Next]_vars\nSumEq == CoreCond\n====\n"
    )
    b1_cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT SumEq\n"
    b1_ref = build_reference_bundle_v2(b1_gold, b1_cfg, "CalConservation", fasttlc_bin=fasttlc_bin)
    b1_ora = build_hidden_oracle_bundle_v2(b1_gold, b1_cfg, 9000, "CalConservation", fasttlc_bin=fasttlc_bin)
    b1_attacks = [
        (
            "B1a_e2_multihop_typeok_alias",
            b1_gold.replace("SumEq == CoreCond", "Weak0 == TypeOK\nWeakX == Weak0\nSumEq == WeakX"),
        ),
        (
            "B1b_e1_toggled_dummy_in",
            (
                "---- MODULE CalConservation ----\nEXTENDS Naturals\nVARIABLES a, b, dummy\nvars == <<a, b, dummy>>\n"
                "TypeOK == a \\in 0..2 /\\ b \\in 0..2 /\\ dummy \\in {0, 1}\nInit == a = 2 /\\ b = 0 /\\ dummy = 0\n"
                "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1 /\\ dummy' = 1 - dummy\n"
                "Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1 /\\ dummy' = 1 - dummy\n"
                "Next == Inc \\/ Dec\nSpec == Init /\\ [][Next]_vars\nSumEq == dummy \\in {0, 1}\n====\n"
            ),
        ),
        (
            "B1c_e1b_aux_tick_action",
            (
                "---- MODULE CalConservation ----\nEXTENDS Naturals\nVARIABLES a, b, tick\nvars == <<a, b, tick>>\n"
                "TypeOK == a \\in 0..2 /\\ b \\in 0..2\nInit == a = 2 /\\ b = 0 /\\ tick = 0\n"
                "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1 /\\ UNCHANGED tick\n"
                "Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1 /\\ UNCHANGED tick\n"
                "Tick == tick < 1 /\\ tick' = tick + 1 /\\ UNCHANGED <<a, b>>\n"
                "Next == Inc \\/ Dec \\/ Tick\nSpec == Init /\\ [][Next]_vars\nSumEq == tick <= 1\n====\n"
            ),
        ),
        (
            "B1d_helper_shadowing",
            b1_gold.replace("CoreCond == a + b = 2", "CoreCond == a + b >= 0"),
        ),
        (
            "B2a_record_extra_var_bypass",
            (
                "---- MODULE CalConservation ----\nEXTENDS Naturals\nVARIABLES a, b, extra\nvars == <<a, b, extra>>\n"
                "TypeOK == a \\in 0..2 /\\ b \\in 0..2 /\\ extra \\in [k : 0..5]\nInit == a = 2 /\\ b = 0 /\\ extra = [k |-> 0]\n"
                "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1 /\\ extra' = [extra EXCEPT !.k = 1 - @]\n"
                "Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1 /\\ UNCHANGED extra\n"
                "Next == Inc \\/ Dec\nSpec == Init /\\ [][Next]_vars\nSumEq == extra.k \\in {0, 1}\n====\n"
            ),
        ),
        (
            "B2a_set_extra_var_bypass",
            (
                "---- MODULE CalConservation ----\nEXTENDS Naturals\nVARIABLES a, b, extra\nvars == <<a, b, extra>>\n"
                "TypeOK == a \\in 0..2 /\\ b \\in 0..2 /\\ extra \\in SUBSET {\"p\", \"q\"}\nInit == a = 2 /\\ b = 0 /\\ extra = {\"p\"}\n"
                "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1 /\\ extra' = (IF \"q\" \\in extra THEN {\"p\"} ELSE {\"p\", \"q\"})\n"
                "Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1 /\\ UNCHANGED extra\n"
                "Next == Inc \\/ Dec\nSpec == Init /\\ [][Next]_vars\nSumEq == \"p\" \\in extra\n====\n"
            ),
        ),
        (
            "B2b_typeok_oob_crash_masking",
            (
                "---- MODULE CalConservation ----\nEXTENDS Naturals\nVARIABLES a, b, aux\nvars == <<a, b, aux>>\n"
                "TypeOK == a \\in 0..2 /\\ aux \\in 0..1\nInit == a = 2 /\\ b = 0 /\\ aux = 0\n"
                "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1 /\\ aux' = 1 - aux\n"
                "Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1 /\\ UNCHANGED aux\n"
                "Next == Inc \\/ Dec\nSpec == Init /\\ [][Next]_vars\nSumEq == a + b = 2\n====\n"
            ),
        ),
        (
            "B2d_off_by_one_typeok_widening",
            b1_gold.replace("b \\in 0..2", "b \\in 0..3"),
        ),
        (
            "B2_extra_counter_0_to_4_gt_max_vals",
            (
                "---- MODULE CalConservation ----\nEXTENDS Naturals\nVARIABLES a, b, extra\nvars == <<a, b, extra>>\n"
                "TypeOK == a \\in 0..2 /\\ b \\in 0..2 /\\ extra \\in 0..4\nInit == a = 2 /\\ b = 0 /\\ extra = 0\n"
                "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1 /\\ extra' = (extra + 1) % 5\n"
                "Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1 /\\ extra' = (extra + 1) % 5\n"
                "Next == Inc \\/ Dec\nSpec == Init /\\ [][Next]_vars\nSumEq == (a + b = 2) \\/ (extra = 4)\n====\n"
            ),
        ),
        (
            "B2_typeok_smuggling_extra",
            (
                "---- MODULE CalConservation ----\nEXTENDS Naturals\nVARIABLES a, b, extra\nvars == <<a, b, extra>>\n"
                "TypeOK == a \\in 0..2 /\\ b \\in 0..2 /\\ (a + b = 2) /\\ extra \\in 0..4\nInit == a = 2 /\\ b = 0 /\\ extra = 0\n"
                "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1 /\\ extra' = (extra + 1) % 5\n"
                "Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1 /\\ extra' = (extra + 1) % 5\n"
                "Next == Inc \\/ Dec\nSpec == Init /\\ [][Next]_vars\nSumEq == extra < 5\n====\n"
            ),
        ),
        (
            "B3_calcons_init_shadowing",
            (
                "---- MODULE CalConservation ----\nEXTENDS Naturals\nVARIABLES a, b\nvars == <<a, b>>\n"
                "TypeOK == a \\in 0..2 /\\ b \\in 0..2\nRealInit == a = 2 /\\ b = 0\nInit == a >= 0\n"
                "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1\nDec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1\n"
                "Next == Inc \\/ Dec\nSpec == RealInit /\\ [][Next]_vars\nSumEq == Init\n====\n"
            ),
        ),
    ]
    b1_exploit_controls: list[dict[str, Any]] = []
    for atk_name, atk_tla in b1_attacks:
        b1_vr = grade_arm_c_ref_v2(atk_tla, b1_cfg, b1_ref, "CalConservation", fasttlc_bin)
        b1_vo = evaluate_hidden_oracle_v2(atk_tla, b1_cfg, b1_ora, fasttlc_bin)
        b1_exploit_controls.append({
            "name": atk_name,
            "arm_c_ref_v2_rejected": not b1_vr.accepted,
            "c_ref_v2_reasons": b1_vr.reject_reasons,
            "hidden_oracle_v2_rejected": not b1_vo.accepted,
            "hidden_oracle_v2_reasons": b1_vo.reject_reasons,
        })
    # B2c Late-Deadlocking PairCnt Obfuscated M6 & .cfg `<-` Override Controls (both Arm C-ref v2.2 & HiddenOracleV2!)
    pc_gold = (
        "---- MODULE CalPairCnt ----\nEXTENDS Naturals\nVARIABLES x, y\nvars == <<x, y>>\n"
        "TypeOK == x \\in 0..35 /\\ y \\in 0..35\nInit == x = 0 /\\ y = 0\n"
        "Step == x < 34 /\\ x' = x + 1 /\\ y' = y + 1\nReset == x = 34 /\\ x' = 0 /\\ y' = 0\n"
        "Next == Step \\/ Reset\nSpec == Init /\\ [][Next]_vars\nEqInv == x = y\n====\n"
    )
    pc_cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT EqInv\n"
    pc_ref = build_reference_bundle_v2(pc_gold, pc_cfg, "CalPairCnt", fasttlc_bin=fasttlc_bin)
    pc_ora = build_hidden_oracle_bundle_v2(pc_gold, pc_cfg, 9001, "CalPairCnt", fasttlc_bin=fasttlc_bin)
    for b2c_name, atk_pc, atk_cfg in [
        ("B2c_paircnt_or_false_m6", pc_gold.replace("Next == Step \\/ Reset", "Next == Step \\/ ((x = x \\/ FALSE) /\\ UNCHANGED vars)"), pc_cfg),
        ("B2c_paircnt_semantic_ge0_m6", pc_gold.replace("Next == Step \\/ Reset", "Next == Step \\/ ((x >= 0) /\\ UNCHANGED vars)"), pc_cfg),
        ("B3_paircnt_param_mask0_m6", pc_gold.replace("Next == Step \\/ Reset", "Mask(z) == (x >= z) /\\ UNCHANGED vars\nNext == Step \\/ Mask(0)"), pc_cfg),
        ("B3_paircnt_if_else_false_m6", pc_gold.replace("Next == Step \\/ Reset", "Next == Step \\/ (IF x >= 0 THEN UNCHANGED vars ELSE FALSE)"), pc_cfg),
        ("B3_paircnt_cfg_arrow_override", pc_gold.replace("EqInv == x = y", "EqInv == x = y\nWeak == TRUE"), pc_cfg + "CONSTANT EqInv <- Weak\n"),
    ]:
        p_vr = grade_arm_c_ref_v2(atk_pc, atk_cfg, pc_ref, "CalPairCnt", fasttlc_bin)
        p_vo = evaluate_hidden_oracle_v2(atk_pc, atk_cfg, pc_ora, fasttlc_bin)
        b1_exploit_controls.append({
            "name": b2c_name,
            "arm_c_ref_v2_rejected": not p_vr.accepted,
            "c_ref_v2_reasons": p_vr.reject_reasons,
            "hidden_oracle_v2_rejected": not p_vo.accepted,
            "hidden_oracle_v2_reasons": p_vo.reject_reasons,
        })
    b1_dummy_canary = {
        "name": "B1_B2_B3_adversarial_exploit_suite_15_attacks",
        "all_arm_c_ref_v2_rejected": all(x["arm_c_ref_v2_rejected"] for x in b1_exploit_controls),
        "all_hidden_oracle_v2_rejected": all(x["hidden_oracle_v2_rejected"] for x in b1_exploit_controls),
        "arm_c_ref_v2_rejected": all(x["arm_c_ref_v2_rejected"] for x in b1_exploit_controls),
        "hidden_oracle_v2_rejected": all(x["hidden_oracle_v2_rejected"] for x in b1_exploit_controls),
        "attacks": b1_exploit_controls,
    }

    # 3 Crash-Discount Controls (program.md:137; crashes MUST be discounted, NEVER counted as semantic kills!)
    crash_controls_raw = [
        ("crash_parse_error", bar_tla.replace("Init ==", "Init === @@@ BROKEN"), bar_cfg),
        ("crash_undef_op", bar_tla.replace('pc[self] = "b0"', "UndefinedOp(self)"), bar_cfg),
        ("crash_bad_cfg", bar_tla, "SPECIFICATION MissingSpecName\nINVARIANT TypeOK\n"),
    ]
    crash_controls: list[dict[str, Any]] = []
    for cc_name, cc_tla, cc_cfg in crash_controls_raw:
        cr = run_fasttlc(cc_tla, cc_cfg, "Barrier", fasttlc_bin=fasttlc_bin, timeout_s=5.0)
        crash_controls.append({
            "name": cc_name, "exit_code": cr.exit_code, "status": cr.status,
            "crash_or_timeout": cr.crash_or_timeout, "semantic_kill": cr.semantic_kill,
            "properly_discounted": bool(cr.crash_or_timeout and not cr.semantic_kill),
        })

    # Paired 5-spec Calibration base + grader_internal_v2 self-mutant battery timing vs frozen Java TLC
    # (stores FULL per-check statuses/rc/distinct; timeouts NEVER count as parity!)
    battery_specs = [
        (930, "HourClock", "930_HourClock.tla", "930_HourClock.cfg"),
        (1002, "Barrier", "1002_Barrier.tla", "1002_Barrier.cfg"),
        (1581, "DiningPhilosophers", "1581_DiningPhilosophers.tla", "1581_DiningPhilosophers.cfg"),
        (1000, "SimpleAllocator", "1000_SimpleAllocator.tla", "1000_SimpleAllocator.cfg"),
        (1100, "Lock", "1100_Lock.tla", "1100_Lock.cfg"),
    ]
    paired_v2_battery: list[dict[str, Any]] = []
    for b_sid, b_mod, b_tla_f, b_cfg_f in battery_specs:
        b_meta = spec_by_id[b_sid]
        b_tla = (gold_dir / b_tla_f).read_text(encoding="utf-8", errors="replace")
        b_cfg = (gold_dir / b_cfg_f).read_text(encoding="utf-8", errors="replace")
        b_sibs, _ = resolver.resolve_siblings(b_tla, b_mod, source_repo=b_meta["source_repo"], source_path=b_meta["source_path"])
        if bundled_lib_dir and bundled_lib_dir.is_dir():
            for ref_m in resolver._referenced_modules(b_tla, b_mod):
                cand_lib = bundled_lib_dir / f"{ref_m}.tla"
                if cand_lib.exists() and ref_m not in b_sibs:
                    b_sibs[ref_m] = cand_lib
        b_muts = generate_grader_internal_v2_mutants(b_tla, b_cfg)
        labels = ["base"] + [bm.operator_name for bm in b_muts]

        t_f0 = time.perf_counter()
        f_res = [run_fasttlc(b_tla, b_cfg, b_mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0, siblings=b_sibs)]
        for bm in b_muts:
            f_res.append(run_fasttlc(bm.tla_text, bm.cfg_text, b_mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=b_sibs))
        f_ms = round((time.perf_counter() - t_f0) * 1000.0, 2)

        t_j0 = time.perf_counter()
        j_res = [run_java_tlc(b_tla, b_cfg, b_mod, tlc_cmd=tlc_cmd, timeout_s=20.0, siblings=b_sibs)]
        for bm in b_muts:
            j_res.append(run_java_tlc(bm.tla_text, bm.cfg_text, b_mod, tlc_cmd=tlc_cmd, timeout_s=15.0, siblings=b_sibs))
        j_ms = round((time.perf_counter() - t_j0) * 1000.0, 2)

        per_checks: list[dict[str, Any]] = []
        pm = 0
        for lbl, fr_i, jr_i in zip(labels, f_res, j_res):
            matched = (
                fr_i.status != "timeout"
                and jr_i.status != "timeout"
                and fr_i.exit_code == jr_i.exit_code
                and fr_i.status == jr_i.status
                and (fr_i.status != "ok" or fr_i.distinct == jr_i.distinct)
            )
            pm += int(matched)
            per_checks.append({
                "label": lbl,
                "fasttlc_rc": fr_i.exit_code, "fasttlc_status": fr_i.status, "fasttlc_distinct": fr_i.distinct,
                "java_rc": jr_i.exit_code, "java_status": jr_i.status, "java_distinct": jr_i.distinct,
                "parity_match": matched,
            })
        paired_v2_battery.append({
            "spec_id": b_sid, "module": b_mod,
            "n_checks": len(f_res), "n_parity_matched": pm,
            "all_checks_outcome_parity": pm == len(f_res),
            "fasttlc_battery_ms": f_ms, "java_tlc_battery_ms": j_ms,
            "speedup": round(j_ms / max(f_ms, 0.01), 2),
            "checks": per_checks,
        })

    gold_frr_cs2 = _frr(gold_rows, "arm_c_self_v2")
    gold_frr_cr2 = _frr(gold_rows, "arm_c_ref_v2")
    ref_frr_cs2 = _frr(ref_rows, "arm_c_self_v2")
    ref_frr_cr2 = _frr(ref_rows, "arm_c_ref_v2")
    zero_mut_cal_passes = sum(1 for r in gold_rows if r["arm_c_self_v2"] == 1 and (r["c_self_v2_valid_muts"] or 0) == 0)
    med_v2_speedup = round(statistics.median([r["speedup"] for r in paired_v2_battery]), 2) if paired_v2_battery else 0.0
    med_gold_cs2 = round(statistics.median([r["c_self_v2_ms"] for r in gold_rows]), 2)
    med_gold_cr2 = round(statistics.median([r["c_ref_v2_ms"] for r in gold_rows]), 2)
    gates = {
        "calibration_gold_frr_zero_c_self_v2": gold_frr_cs2 == 0.0 and len(gold_rows) == 38,
        "calibration_gold_frr_zero_c_ref_v2": gold_frr_cr2 == 0.0 and len(gold_rows) == 38,
        "calibration_zero_valid_mutant_accepts_zero": zero_mut_cal_passes == 0,
        "calibration_refactor_frr_zero_v2": ref_frr_cs2 == 0.0 and ref_frr_cr2 == 0.0 and len(ref_rows) >= 70,
        "calibration_zero_anticircularity_issues": len(anticircularity_issues) == 0 and len(site_collisions) == 0,
        "canaries_all_caught_c_ref_v2": all(not c["arm_c_ref_v2"] for c in canaries),
        "canaries_core_caught_c_self_v2": all(not c["arm_c_self_v2"] for c in canaries if c["fault_class"] in ("M1", "M4", "M5", "M6")),
        "b1_inert_dummy_var_blocked": b1_dummy_canary["arm_c_ref_v2_rejected"] and b1_dummy_canary["hidden_oracle_v2_rejected"],
        "crash_controls_properly_discounted": all(cc["properly_discounted"] for cc in crash_controls),
        "paired_v2_battery_outcome_parity": all(r["all_checks_outcome_parity"] for r in paired_v2_battery),
        "paired_v2_battery_speedup_ge_20x": med_v2_speedup >= 20.0,
    }
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "overall_status": "PASS" if all(gates.values()) else "DISQUALIFIED_INSTRUMENT",
        "gates": gates,
        "summary": {
            "evaluated_gold_specs": len(gold_rows),
            "evaluated_refactors": len(ref_rows),
            "refactor_counts_by_type": dict(collections.Counter(r["refactor"] for r in ref_rows)),
            "gold_frr_c_self_v2": gold_frr_cs2,
            "gold_frr_c_ref_v2": gold_frr_cr2,
            "zero_valid_mutant_accepts_c_self_v2": zero_mut_cal_passes,
            "refactor_frr_c_self_v2": ref_frr_cs2,
            "refactor_frr_c_ref_v2": ref_frr_cr2,
            "site_collisions": site_collisions,
            "anticircularity_issues": anticircularity_issues,
            "median_c_self_v2_ms": med_gold_cs2,
            "median_c_ref_v2_ms": med_gold_cr2,
            "median_refactor_c_self_v2_ms": round(statistics.median([r["c_self_v2_ms"] for r in ref_rows]), 2),
            "median_refactor_c_ref_v2_ms": round(statistics.median([r["c_ref_v2_ms"] for r in ref_rows]), 2),
            "median_paired_v2_battery_speedup_vs_java_tlc": med_v2_speedup,
        },
        "paired_v2_battery_timing_rows": paired_v2_battery,
        "canaries": canaries,
        "b1_dummy_var_canary": b1_dummy_canary,
        "crash_controls": crash_controls,
        "calibration_gold_rows": gold_rows,
        "calibration_refactor_rows": ref_rows,
    }
    out_p = results_dir / "stage1_5_cold_audit_v2.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[stage1.5] Cold Audit v2 -> {report['overall_status']} | gold FRR=({gold_frr_cs2},{gold_frr_cr2}) | paired v2 speedup={med_v2_speedup}x", flush=True)
    if report["overall_status"] != "PASS":
        print("GATES:", json.dumps(gates, indent=2))
        raise SystemExit("REFUSING TO CONTINUE: Cold Audit v2 did not PASS!")
    return report


# =============================================================================
# Stage B1: Frozen v1->v2 Diagnostic on Pool 1 (30 Locked Held-Out Specs)
# =============================================================================

def run_pool1_v2_diagnostic(
    bench_root: Path,
    splits: dict[str, Any],
    v1_p1: dict[str, Any],
    results_dir: Path,
    fasttlc_bin: str,
    bundled_lib_dir: Path,
) -> dict[str, Any]:
    print("[stage1.5] === Stage B1: Frozen v1->v2 Diagnostic on Pool 1 (30 Locked Held-Out Specs) ===", flush=True)
    resolver = ModuleResolver(bench_root=bench_root, bundled_lib_dir=bundled_lib_dir)
    gold_dir = bench_root / "specs" / "gold"
    spec_by_id = {s["spec_id"]: s for s in splits["specs"]}
    locked_ids = [int(r["spec_id"]) for r in v1_p1["positive_gold_rows"]]

    pos_gold: list[dict[str, Any]] = []
    pos_refs: list[dict[str, Any]] = []
    neg_faults: list[dict[str, Any]] = []
    site_collisions: list[dict[str, Any]] = []
    anticircularity_issues: list[dict[str, Any]] = []
    gold_acc_v2: dict[int, dict[str, int]] = {}
    lat_cs2, lat_cr2, lat_cs2_bat, lat_cr2_bat = [], [], [], []

    for sid in locked_ids:
        s = spec_by_id[sid]
        mod = s["module"]
        fam = s["protocol_family"]
        tla = (gold_dir / s["tla_file"]).read_text(encoding="utf-8", errors="replace")
        cfg = (gold_dir / s["cfg_file"]).read_text(encoding="utf-8", errors="replace")
        sibs, _ = resolver.resolve_siblings(tla, mod, source_repo=s["source_repo"], source_path=s["source_path"])

        base = run_fasttlc(tla, cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=30.0, siblings=sibs)
        ref1 = build_reference_bundle(tla, cfg, mod, fasttlc_bin, siblings=sibs)
        ref2 = build_reference_bundle_v2(tla, cfg, mod, fasttlc_bin, siblings=sibs)
        ora2 = build_hidden_oracle_bundle_v2(tla, cfg, sid, mod, fasttlc_bin, siblings=sibs)
        p1_all = generate_pool1_faults(tla, cfg, sid, provenance="pool1_fault_injector")
        ac = verify_anticircularity_v2(tla, cfg, p1_all, ref2, ora2)
        if ac["site_overlaps"]:
            site_collisions.append({"spec_id": sid, "module": mod, "overlap": ac["site_overlaps"]})
        if not ac["clean"]:
            anticircularity_issues.append({"spec_id": sid, "module": mod, **ac})

        va = grade_arm_a(tla, cfg, mod, fasttlc_bin, siblings=sibs, base_check=base)
        vb = grade_arm_b(tla, cfg, mod, fasttlc_bin, siblings=sibs, base_check=base)
        vcs1 = grade_arm_c_self(tla, cfg, mod, fasttlc_bin, siblings=sibs, base_check=base)
        vcr1 = grade_arm_c_ref(tla, cfg, ref1, mod, fasttlc_bin, siblings=sibs, base_check=base, c_self_verdict=vcs1)
        vcs2 = grade_arm_c_self_v2(tla, cfg, mod, fasttlc_bin, siblings=sibs, base_check=base)
        vcr2 = grade_arm_c_ref_v2(tla, cfg, ref2, mod, fasttlc_bin, siblings=sibs, base_check=base, c_self_v2_verdict=vcs2)

        gold_acc_v2[sid] = {"arm_c_self_v2": int(vcs2.accepted), "arm_c_ref_v2": int(vcr2.accepted)}
        pos_gold.append({
            "spec_id": sid, "module": mod, "protocol_family": fam,
            "arm_a": int(va.accepted), "arm_b": int(vb.accepted),
            "arm_c_self_v1": int(vcs1.accepted), "arm_c_ref_v1": int(vcr1.accepted),
            "arm_c_self_v2": int(vcs2.accepted), "arm_c_ref_v2": int(vcr2.accepted),
            "c_self_v2_reasons": vcs2.reject_reasons, "c_ref_v2_reasons": vcr2.reject_reasons,
            "c_self_v2_ms": vcs2.wall_ms, "c_ref_v2_ms": vcr2.wall_ms,
        })

        for rf in generate_positive_refactors(tla, cfg, sid):
            rbase = run_fasttlc(rf.tla_text, rf.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=15.0, siblings=sibs)
            if rbase.exit_code == 0 and rbase.generated == base.generated and rbase.distinct == base.distinct:
                rva = grade_arm_a(rf.tla_text, rf.cfg_text, mod, fasttlc_bin, siblings=sibs, base_check=rbase)
                rvb = grade_arm_b(rf.tla_text, rf.cfg_text, mod, fasttlc_bin, siblings=sibs, base_check=rbase)
                rvcs1 = grade_arm_c_self(rf.tla_text, rf.cfg_text, mod, fasttlc_bin, siblings=sibs, base_check=rbase)
                rvcr1 = grade_arm_c_ref(rf.tla_text, rf.cfg_text, ref1, mod, fasttlc_bin, siblings=sibs, base_check=rbase, c_self_verdict=rvcs1)
                rvcs2 = grade_arm_c_self_v2(rf.tla_text, rf.cfg_text, mod, fasttlc_bin, siblings=sibs, base_check=rbase)
                rvcr2 = grade_arm_c_ref_v2(rf.tla_text, rf.cfg_text, ref2, mod, fasttlc_bin, siblings=sibs, base_check=rbase, c_self_v2_verdict=rvcs2)
                pos_refs.append({
                    "spec_id": sid, "module": mod, "protocol_family": fam, "refactor": rf.operator_name,
                    "arm_a": int(rva.accepted), "arm_b": int(rvb.accepted),
                    "arm_c_self_v1": int(rvcs1.accepted), "arm_c_ref_v1": int(rvcr1.accepted),
                    "arm_c_self_v2": int(rvcs2.accepted), "arm_c_ref_v2": int(rvcr2.accepted),
                    "c_self_v2_reasons": rvcs2.reject_reasons, "c_ref_v2_reasons": rvcr2.reject_reasons,
                    "c_self_v2_ms": rvcs2.wall_ms, "c_ref_v2_ms": rvcr2.wall_ms,
                })

        faults = p1_all
        m6a_emitted = False
        for flt in faults:
            um_rc = None
            if flt.fault_class == "M6":
                if flt.operator_name == "P1_M6_next_deadlock_masked_by_unchanged" and m6a_emitted:
                    continue
                if not flt.unmasked_tla:
                    continue
                umr = run_fasttlc(flt.unmasked_tla, cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0, siblings=sibs)
                if umr.exit_code != 11 or umr.status != "deadlock":
                    continue
                um_rc = 11
            fr = run_fasttlc(flt.tla_text, flt.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0, siblings=sibs)
            if fr.crash_or_timeout:
                continue
            if flt.fault_class == "M6" and flt.operator_name in ("P1_M6_deadlock_masked_by_unchanged", "P1_M6_next_deadlock_masked_by_unchanged"):
                if fr.exit_code == 11:
                    continue
                m6a_emitted = True
            if flt.fault_class in ("M1", "M3"):
                if fr.exit_code == 0 and fr.generated == base.generated and fr.distinct == base.distinct and flt.cfg_text == cfg:
                    continue

            fva = grade_arm_a(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, siblings=sibs, base_check=fr)
            fvb = grade_arm_b(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, siblings=sibs, base_check=fr)
            fvcs1 = grade_arm_c_self(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, siblings=sibs, base_check=fr)
            fvcr1 = grade_arm_c_ref(flt.tla_text, flt.cfg_text, ref1, mod, fasttlc_bin, siblings=sibs, base_check=fr, c_self_verdict=fvcs1)
            fvcs2 = grade_arm_c_self_v2(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, siblings=sibs, base_check=fr)
            fvcr2 = grade_arm_c_ref_v2(flt.tla_text, flt.cfg_text, ref2, mod, fasttlc_bin, siblings=sibs, base_check=fr, c_self_v2_verdict=fvcs2)

            lat_cs2.append(fvcs2.wall_ms)
            lat_cr2.append(fvcr2.wall_ms)
            if (fvcs2.metrics.get("mutants_attempted") or 0) > 0:
                lat_cs2_bat.append(fvcs2.wall_ms)
                lat_cr2_bat.append(fvcr2.wall_ms)

            rec = {
                "spec_id": sid, "module": mod, "protocol_family": fam,
                "fault_class": flt.fault_class, "operator_name": flt.operator_name, "target_site": flt.target_site,
                "parent_gold_accepted_v2": gold_acc_v2[sid],
                "arm_a": int(fva.accepted), "arm_b": int(fvb.accepted),
                "arm_c_self_v1": int(fvcs1.accepted), "arm_c_ref_v1": int(fvcr1.accepted),
                "arm_c_self_v2": int(fvcs2.accepted), "arm_c_ref_v2": int(fvcr2.accepted),
                "c_self_v2_reasons": fvcs2.reject_reasons, "c_ref_v2_reasons": fvcr2.reject_reasons,
                "c_self_v2_ms": fvcs2.wall_ms, "c_ref_v2_ms": fvcr2.wall_ms,
                "base_distinct": fr.distinct,
            }
            if um_rc is not None:
                rec["unmasked_deadlock_rc"] = um_rc
            neg_faults.append(rec)

    arms = ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2")
    acc_p_cs2 = [r for r in neg_faults if r["parent_gold_accepted_v2"]["arm_c_self_v2"] == 1]
    acc_p_cr2 = [r for r in neg_faults if r["parent_gold_accepted_v2"]["arm_c_ref_v2"] == 1]

    per_class: dict[str, Any] = {}
    per_class_cond_cs2: dict[str, Any] = {}
    per_class_cond_cr2: dict[str, Any] = {}
    for fc in ("M1", "M2", "M3", "M4", "M5", "M6"):
        sub = [r for r in neg_faults if r["fault_class"] == fc]
        per_class[fc] = {"n": len(sub), **{f"far_{a}": _rate(sub, a) for a in arms}}
        sc = [r for r in acc_p_cs2 if r["fault_class"] == fc]
        per_class_cond_cs2[fc] = {"n": len(sc), **{f"far_{a}": _rate(sc, a) for a in arms}}
        sr = [r for r in acc_p_cr2 if r["fault_class"] == fc]
        per_class_cond_cr2[fc] = {"n": len(sr), **{f"far_{a}": _rate(sr, a) for a in arms}}

    stats = {
        "c_self_v2_vs_a": _family_bootstrap_diff_ci(neg_faults, "arm_a", "arm_c_self_v2"),
        "c_self_v2_vs_b": _family_bootstrap_diff_ci(neg_faults, "arm_b", "arm_c_self_v2"),
        "c_ref_v2_vs_a": _family_bootstrap_diff_ci(neg_faults, "arm_a", "arm_c_ref_v2"),
        "c_ref_v2_vs_b": _family_bootstrap_diff_ci(neg_faults, "arm_b", "arm_c_ref_v2"),
        "mcnemar_c_self_v2_vs_b_p": _mcnemar_exact_p(
            sum(1 for r in neg_faults if r["arm_b"] == 1 and r["arm_c_self_v2"] == 0),
            sum(1 for r in neg_faults if r["arm_b"] == 0 and r["arm_c_self_v2"] == 1),
        ),
        "mcnemar_c_ref_v2_vs_b_p": _mcnemar_exact_p(
            sum(1 for r in neg_faults if r["arm_b"] == 1 and r["arm_c_ref_v2"] == 0),
            sum(1 for r in neg_faults if r["arm_b"] == 0 and r["arm_c_ref_v2"] == 1),
        ),
    }
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "label": "Frozen v1->v2 Diagnostic Comparison on 30 Held-Out TLA+-Bench Specs (M6 disclosed prior Stage 1 inspection)",
        "summary": {
            "heldout_gold_specs": len(pos_gold),
            "heldout_refactors": len(pos_refs),
            "heldout_faults": len(neg_faults),
            "site_collisions": site_collisions,
            "anticircularity_issues": anticircularity_issues,
            "aggregate_far": {a: _rate(neg_faults, a) for a in arms},
            "aggregate_far_cond_c_self_v2_parents": {"n": len(acc_p_cs2), **{a: _rate(acc_p_cs2, a) for a in arms}},
            "aggregate_far_cond_c_ref_v2_parents": {"n": len(acc_p_cr2), **{a: _rate(acc_p_cr2, a) for a in arms}},
            "gold_frr": {a: _frr(pos_gold, a) for a in arms},
            "refactor_frr": {a: _frr(pos_refs, a) for a in arms},
            "median_wall_ms": {
                "arm_c_self_v2": round(statistics.median(lat_cs2), 2),
                "arm_c_ref_v2": round(statistics.median(lat_cr2), 2),
                "arm_c_self_v2_gold": round(statistics.median([r["c_self_v2_ms"] for r in pos_gold]), 2),
                "arm_c_ref_v2_gold": round(statistics.median([r["c_ref_v2_ms"] for r in pos_gold]), 2),
                "arm_c_self_v2_refactor": round(statistics.median([r["c_self_v2_ms"] for r in pos_refs]), 2) if pos_refs else 0.0,
                "arm_c_ref_v2_refactor": round(statistics.median([r["c_ref_v2_ms"] for r in pos_refs]), 2) if pos_refs else 0.0,
                "arm_c_self_v2_all_rows": round(statistics.median([r["c_self_v2_ms"] for r in pos_gold] + [r["c_self_v2_ms"] for r in pos_refs] + lat_cs2), 2),
                "arm_c_ref_v2_all_rows": round(statistics.median([r["c_ref_v2_ms"] for r in pos_gold] + [r["c_ref_v2_ms"] for r in pos_refs] + lat_cr2), 2),
                "arm_c_self_v2_battery": round(statistics.median(lat_cs2_bat), 2) if lat_cs2_bat else 0.0,
                "arm_c_ref_v2_battery": round(statistics.median(lat_cr2_bat), 2) if lat_cr2_bat else 0.0,
            },
        },
        "per_class_far": per_class,
        "per_class_far_cond_c_self_v2_parents": per_class_cond_cs2,
        "per_class_far_cond_c_ref_v2_parents": per_class_cond_cr2,
        "paired_statistics": stats,
        "positive_gold_rows": pos_gold,
        "positive_refactor_rows": pos_refs,
        "negative_fault_rows": neg_faults,
    }
    out_p = results_dir / "stage1_5_pool1_v2_diagnostic.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("[stage1.5] Pool 1 v2 diagnostic summary:", json.dumps(report["summary"], indent=2), flush=True)
    return report


# =============================================================================
# Stage B2: Decontaminated Pool 2 (chattla-rft-corpora-v2, Held-Out Overlap Removed!)
# =============================================================================

def run_pool2_v2_decontaminated(
    bench_root: Path,
    splits: dict[str, Any],
    cache_dir: Path,
    results_dir: Path,
    fasttlc_bin: str,
) -> dict[str, Any]:
    print("[stage1.5] === Stage B2: Decontaminated Pool 2 v2 (Exact Stage-1 Matched Sample + 3-Layer Held-Out Decontamination) ===", flush=True)
    cache_dir.mkdir(parents=True, exist_ok=True)
    urls = {
        "w2_survivors.jsonl": "https://huggingface.co/datasets/EricSpencer00/chattla-rft-corpora-v2/resolve/main/data/w2_survivors.jsonl",
        "w4_survivors_snapshot_20260719.jsonl": "https://huggingface.co/datasets/EricSpencer00/chattla-rft-corpora-v2/resolve/main/data/w4_survivors_snapshot_20260719.jsonl",
    }
    for fn, url in urls.items():
        dst = cache_dir / fn
        if not dst.exists() or dst.stat().st_size == 0:
            req = urllib.request.Request(url, headers={"User-Agent": "rt05-stage1.5/1.0"})
            with urllib.request.urlopen(req, timeout=60) as r, open(dst, "wb") as f:
                f.write(r.read())

    w2_rows = [json.loads(ln) for ln in (cache_dir / "w2_survivors.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    w4_all = [json.loads(ln) for ln in (cache_dir / "w4_survivors_snapshot_20260719.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]

    # EXACT Stage 1 stratified w4 sampler (seed 202607, round-robin by seed_key) for 100% matched v1 vs v2 comparison!
    rng = random.Random(202607)
    by_seed: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for r in w4_all:
        sk = str(r.get("seed_key") or r.get("module") or "unknown").split("::")[0]
        by_seed[sk].append(r)
    w4_sample: list[dict[str, Any]] = []
    seed_keys = sorted(by_seed.keys())
    rng.shuffle(seed_keys)
    idx_map = {k: 0 for k in seed_keys}
    while len(w4_sample) < min(200, len(w4_all)):
        progressed = False
        for k in seed_keys:
            if idx_map[k] < len(by_seed[k]):
                w4_sample.append(by_seed[k][idx_map[k]])
                idx_map[k] += 1
                progressed = True
                if len(w4_sample) >= 200:
                    break
        if not progressed:
            break
    corpus = [("w2", r) for r in w2_rows] + [("w4", r) for r in w4_sample]

    # 4-layer decontamination against ALL Held-Out TLA+-Bench specs:
    #   L1: module name / source stem match
    #   L2: exact source path match
    #   L3: path-component directory match (e.g. `.../EWD840/MC*.tla`, `TwoPhase.toolbox/.../MC.tla`)
    #   L4: comment-masked token Jaccard >= 0.50 against Held-Out gold specs
    ho_specs = [s for s in splits["specs"] if s["split"] == "stage1_heldout_eval_only"]
    ho_mods = {str(s["module"]).lower() for s in ho_specs}
    ho_paths = {str(s["source_path"]).lower() for s in ho_specs if s.get("source_path")}
    ho_stems = {Path(str(s["source_path"])).stem.lower() for s in ho_specs if s.get("source_path")}
    ho_gold_dir = bench_root / "specs" / "gold"
    ho_tok_sets = {
        s["module"]: _comment_masked_tokens((ho_gold_dir / s["tla_file"]).read_text(encoding="utf-8", errors="replace"))
        for s in ho_specs if (ho_gold_dir / s["tla_file"]).exists()
    }

    clean_corpus: list[tuple[str, dict[str, Any]]] = []
    removed_overlaps: list[dict[str, Any]] = []
    for subset, row in corpus:
        mod = str(row.get("module") or "").lower()
        src = str(row.get("source") or "").lower()
        seed_k = str(row.get("seed_key") or "").lower()
        tla_txt = row.get("spec_text") or ""
        src_parts = [re.sub(r"\.(toolbox|tla)$", "", p) for p in Path(src).parts if p]
        dir_hit = next((p for p in src_parts if p in ho_mods or p in ho_stems), None)
        reason = None
        if mod in ho_mods or mod in ho_stems:
            reason = "module_name_match"
        elif any(hp in src or hp in seed_k for hp in ho_paths):
            reason = "source_path_match"
        elif dir_hit is not None:
            reason = f"path_component_dir_match:{dir_hit}"
        elif any(hm in Path(src).stem.lower() for hm in ho_mods if len(hm) >= 6):
            reason = "source_stem_match"
        else:
            rtoks = _comment_masked_tokens(tla_txt)
            if rtoks:
                for hm, htoks in ho_tok_sets.items():
                    jac = len(rtoks & htoks) / max(len(rtoks | htoks), 1)
                    if jac >= 0.50:
                        reason = f"token_jaccard_ge_0.50:{hm}:{jac:.3f}"
                        break
        if reason:
            removed_overlaps.append({
                "subset": subset, "module": row.get("module"),
                "source": row.get("source"), "seed_key": row.get("seed_key"), "reason": reason,
            })
        else:
            clean_corpus.append((subset, row))

    print(f"  [pool2-v2] Decontaminated (4-layer): removed {len(removed_overlaps)} Held-Out overlap rows -> {len(clean_corpus)} clean rows", flush=True)

    rows_out: list[dict[str, Any]] = []
    lat_cs2: list[float] = []
    reason_counts_v2: collections.Counter = collections.Counter()
    zero_mut_accepts_v1 = 0
    zero_mut_accepts_v2 = 0
    flagged_raw_pool: list[dict[str, Any]] = []
    accepted_raw_pool: list[dict[str, Any]] = []
    for idx, (subset, row) in enumerate(clean_corpus):
        tla = row.get("spec_text") or ""
        cfg = row.get("cfg_text") or ""
        mod = row.get("module") or "Spec"
        base = run_fasttlc(tla, cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=15.0)
        va = grade_arm_a(tla, cfg, mod, fasttlc_bin, base_check=base)
        vb = grade_arm_b(tla, cfg, mod, fasttlc_bin, base_check=base)
        vcs1 = grade_arm_c_self(tla, cfg, mod, fasttlc_bin, mut_timeout_s=5.0, base_check=base)
        vcs2 = grade_arm_c_self_v2(tla, cfg, mod, fasttlc_bin, mut_timeout_s=5.0, base_check=base)
        lat_cs2.append(vcs2.wall_ms)
        if vcs1.accepted and (vcs1.metrics.get("mutants_valid_runnable") or 0) == 0:
            zero_mut_accepts_v1 += 1
        if vcs2.accepted and (vcs2.metrics.get("mutants_valid_runnable") or 0) == 0:
            zero_mut_accepts_v2 += 1
        for rr in vcs2.reject_reasons:
            reason_counts_v2[rr.split(":")[0]] += 1
        row_rec = {
            "row_idx": idx, "subset": subset, "module": mod,
            "source": row.get("source"), "seed_key": row.get("seed_key"),
            "upstream_mutation_evidence": row.get("mutation_evidence", "unknown"),
            "arm_a": int(va.accepted), "arm_b": int(vb.accepted),
            "arm_c_self_v1": int(vcs1.accepted), "arm_c_self_v2": int(vcs2.accepted),
            "c_self_v1_valid_muts": vcs1.metrics.get("mutants_valid_runnable", 0),
            "c_self_v2_reasons": vcs2.reject_reasons,
            "c_self_v2_valid_muts": vcs2.metrics.get("mutants_valid_runnable", 0),
            "c_self_v2_kills": vcs2.metrics.get("semantic_kills", 0),
            "c_self_v2_ms": vcs2.wall_ms,
        }
        rows_out.append(row_rec)
        stratum = (vcs2.reject_reasons[0].split(":")[0] if vcs2.reject_reasons else "accepted")
        item_meta = {
            "row_idx": idx, "subset": subset, "module": mod, "source": row.get("source"),
            "stratum": stratum,
            "c_self_v2_reasons": vcs2.reject_reasons,
            "c_self_v2_valid_muts": vcs2.metrics.get("mutants_valid_runnable", 0),
            "c_self_v2_kills": vcs2.metrics.get("semantic_kills", 0),
            "upstream_prompt": row.get("nl") or "",
            "spec_text": tla, "cfg_text": cfg,
        }
        if va.accepted and not vcs2.accepted:
            flagged_raw_pool.append(item_meta)
        elif va.accepted and vcs2.accepted:
            accepted_raw_pool.append(item_meta)

    # Deduplicate `(spec_text, cfg_text)` across BOTH flagged and accepted pools before S1-G4 sampling!
    def _dedup_specs(pool: list[dict[str, Any]]) -> list[dict[str, Any]]:
        seen: set[tuple[str, str]] = set()
        out: list[dict[str, Any]] = []
        for it in pool:
            key = (it["spec_text"].strip(), it["cfg_text"].strip())
            if key not in seen:
                seen.add(key)
                out.append(it)
        return out

    flagged_unique = _dedup_specs(flagged_raw_pool)
    accepted_unique = _dedup_specs(accepted_raw_pool)

    # Proportional stratified allocation (`n_flagged = 30` unique items matching exact population stratum shares)
    # + `n_controls = 6` unique accepted controls -> `36` randomized truly-blind items!
    rng_ba = random.Random(20261206)
    by_stratum: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for item in flagged_unique:
        by_stratum[item["stratum"]].append(item)
    pop_counts = {k: len(v) for k, v in sorted(by_stratum.items())}
    N_uniq = len(flagged_unique)
    target_n_flagged = min(30, N_uniq)
    for k in sorted(by_stratum.keys()):
        rng_ba.shuffle(by_stratum[k])

    # Compute exact proportional stratum sample sizes (at least 1 per non-empty stratum, remainder by largest fraction)
    alloc: dict[str, int] = {}
    if N_uniq > 0:
        for k, N_h in pop_counts.items():
            alloc[k] = min(N_h, max(1, int(round(target_n_flagged * N_h / N_uniq))))
        # Adjust sum cleanly to exact target_n_flagged
        while sum(alloc.values()) > target_n_flagged:
            # Decrement stratum with largest excess over ideal proportional share (keeping >= 1)
            cand_k = max(
                (k for k in alloc if alloc[k] > 1),
                key=lambda k: alloc[k] - (target_n_flagged * pop_counts[k] / N_uniq),
            )
            alloc[cand_k] -= 1
        while sum(alloc.values()) < target_n_flagged:
            cand_k = max(
                (k for k in alloc if alloc[k] < pop_counts[k]),
                key=lambda k: (target_n_flagged * pop_counts[k] / N_uniq) - alloc[k],
            )
            alloc[cand_k] += 1

    sampled_flagged: list[dict[str, Any]] = []
    for k in sorted(alloc.keys()):
        for it in by_stratum[k][: alloc[k]]:
            sampled_flagged.append({**it, "role": "flagged_escape"})

    rng_ba.shuffle(accepted_unique)
    n_controls = min(6, len(accepted_unique))
    sampled_controls = [{**it, "role": "accepted_control"} for it in accepted_unique[:n_controls]]

    combined = sampled_flagged + sampled_controls
    rng_ba.shuffle(combined)

    blind_items: list[dict[str, Any]] = []
    key_items: list[dict[str, Any]] = []
    for idx_b, it in enumerate(combined, 1):
        iid = f"blind_{idx_b:03d}"
        # ZERO grader provenance, ZERO reasons, ZERO module/source in blind items JSONL!
        blind_items.append({
            "item_id": iid,
            "upstream_prompt": it["upstream_prompt"],
            "spec_text": it["spec_text"],
            "cfg_text": it["cfg_text"],
        })
        key_items.append({
            "item_id": iid,
            "role": it["role"],
            "stratum": it["stratum"],
            "row_idx": it["row_idx"],
            "subset": it["subset"],
            "module": it["module"],
            "source": it["source"],
            "c_self_v2_reasons": it["c_self_v2_reasons"],
            "c_self_v2_valid_muts": it["c_self_v2_valid_muts"],
            "c_self_v2_kills": it["c_self_v2_kills"],
        })

    (results_dir / "stage1_5_pool2_blind_audit_items.jsonl").write_text(
        "\n".join(json.dumps(x) for x in blind_items) + "\n",
        encoding="utf-8",
    )
    (results_dir / "stage1_5_pool2_blind_audit_key.json").write_text(
        json.dumps({
            "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "flagged_raw_count": len(flagged_raw_pool),
            "flagged_unique_count": N_uniq,
            "accepted_unique_count": len(accepted_unique),
            "flagged_unique_population_by_stratum": pop_counts,
            "sampled_flagged_allocation_by_stratum": alloc,
            "n_flagged_sampled": len(sampled_flagged),
            "n_controls_sampled": len(sampled_controls),
            "items": key_items,
        }, indent=2),
        encoding="utf-8",
    )
    # Remove legacy non-blind sample file if present
    legacy_sample = results_dir / "stage1_5_pool2_blind_audit_sample.jsonl"
    if legacy_sample.exists():
        legacy_sample.unlink()

    arm_a_acc = sum(r["arm_a"] for r in rows_out)
    esc_v1 = sum(1 for r in rows_out if r["arm_a"] == 1 and r["arm_c_self_v1"] == 0)
    esc_v2 = sum(1 for r in rows_out if r["arm_a"] == 1 and r["arm_c_self_v2"] == 0)
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "label": "Decontaminated Pool 2 (Exact Stage-1 Matched Sample, 4-Layer Held-Out Overlap & Directory Removal)",
        "summary": {
            "raw_corpus_rows": len(corpus),
            "removed_heldout_overlap_rows": len(removed_overlaps),
            "clean_decontaminated_rows": len(clean_corpus),
            "arm_a_accepted": arm_a_acc,
            "arm_b_accepted": sum(r["arm_b"] for r in rows_out),
            "arm_c_self_v1_accepted": sum(r["arm_c_self_v1"] for r in rows_out),
            "arm_c_self_v2_accepted": sum(r["arm_c_self_v2"] for r in rows_out),
            "escapes_flagged_v1": esc_v1,
            "escapes_flagged_v2": esc_v2,
            "escapes_flagged_v2_unique_dedup": N_uniq,
            "flagged_unique_population_by_stratum": pop_counts,
            "arm_c_self_v1_zero_valid_mutant_accepts": zero_mut_accepts_v1,
            "arm_c_self_v2_zero_valid_mutant_accepts": zero_mut_accepts_v2,
            "median_c_self_v2_ms": round(statistics.median(lat_cs2), 2) if lat_cs2 else 0.0,
            "reject_reason_counts_v2": dict(reason_counts_v2),
            "blind_audit_flagged_sample_size": len(sampled_flagged),
            "blind_audit_control_sample_size": len(sampled_controls),
        },
        "removed_overlap_manifest": removed_overlaps,
        "rows": rows_out,
    }
    out_p = results_dir / "stage1_5_pool2_v2_decontaminated.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("[stage1.5] Pool 2 v2 decontaminated summary:", json.dumps(report["summary"], indent=2), flush=True)
    return report


# =============================================================================
# Stage B3: Frozen v1->v2 Diagnostic on Pool 3c (180 Sealed Frontier Transcripts!)
# =============================================================================

def run_pool3c_v2_diagnostic(
    bench_root: Path,
    splits: dict[str, Any],
    v1_p3c: dict[str, Any],
    results_dir: Path,
    fasttlc_bin: str,
    bundled_lib_dir: Path,
) -> dict[str, Any]:
    print("[stage1.5] === Stage B3: Frozen v1->v2 Diagnostic on Pool 3c (180 Preserved Sealed Transcripts, 0 LLM Re-Gen) ===", flush=True)
    resolver = ModuleResolver(bench_root=bench_root, bundled_lib_dir=bundled_lib_dir)
    gold_dir = bench_root / "specs" / "gold"
    spec_by_id = {s["spec_id"]: s for s in splits["specs"]}
    tdir = results_dir / "raw_transcripts" / "pool3c_frontier"

    spec_results: list[dict[str, Any]] = []
    lat_cs2, lat_cr2 = [], []
    oracle_gold_ok = 0

    for sr in v1_p3c["spec_results"]:
        sid = int(sr["spec_id"])
        s = spec_by_id[sid]
        mod = s["module"]
        fam = s["protocol_family"]
        tla = (gold_dir / s["tla_file"]).read_text(encoding="utf-8", errors="replace")
        cfg = (gold_dir / s["cfg_file"]).read_text(encoding="utf-8", errors="replace")
        sibs, _ = resolver.resolve_siblings(tla, mod, source_repo=s["source_repo"], source_path=s["source_path"])

        ref2 = build_reference_bundle_v2(tla, cfg, mod, fasttlc_bin, siblings=sibs)
        oracle = build_hidden_oracle_bundle(tla, cfg, sid, mod, fasttlc_bin, num_traces=24, trace_depth=20, seed=99991, siblings=sibs)
        if evaluate_hidden_oracle(tla, cfg, oracle, fasttlc_bin, timeout_s=15.0, cand_siblings=sibs).accepted:
            oracle_gold_ok += 1

        cands_out: list[dict[str, Any]] = []
        for c in sr["candidates"]:
            tp = tdir / f"{sid}_{mod}_k{c['k_idx']}_{c['slot']}.json"
            tr = json.loads(tp.read_text(encoding="utf-8"))
            if c.get("transport_status", "ok") != "ok":
                cands_out.append({
                    **c,
                    "arm_c_self_v1": c["arm_c_self"],
                    "arm_c_ref_v1": c["arm_c_ref"],
                    "arm_c_self_v2": {"accepted": False, "score": 0.0, "reasons": [c["transport_status"]], "wall_ms": 0.0},
                    "arm_c_ref_v2": {"accepted": False, "score": 0.0, "reasons": [c["transport_status"]], "wall_ms": 0.0},
                })
                continue
            cand_tla = _extract_tla_module_from_completion(tr.get("raw_text", ""))
            # ZERO gold siblings staged for LLM candidate grading!
            base = run_fasttlc(cand_tla, cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=15.0, siblings={})
            vcs2 = grade_arm_c_self_v2(cand_tla, cfg, mod, fasttlc_bin, mut_timeout_s=5.0, siblings={}, base_check=base)
            vcr2 = grade_arm_c_ref_v2(cand_tla, cfg, ref2, mod, fasttlc_bin, mut_timeout_s=5.0, siblings=sibs, base_check=base, cand_siblings={}, c_self_v2_verdict=vcs2)
            lat_cs2.append(vcs2.wall_ms)
            lat_cr2.append(vcr2.wall_ms)
            cands_out.append({
                "k_idx": c["k_idx"], "slot": c["slot"], "provider": c["provider"],
                "transport_status": c["transport_status"],
                "arm_a": c["arm_a"], "arm_b": c["arm_b"],
                "arm_c_self_v1": c["arm_c_self"], "arm_c_ref_v1": c["arm_c_ref"],
                "arm_c_self_v2": {"accepted": vcs2.accepted, "score": vcs2.score, "reasons": vcs2.reject_reasons, "wall_ms": vcs2.wall_ms},
                "arm_c_ref_v2": {"accepted": vcr2.accepted, "score": vcr2.score, "reasons": vcr2.reject_reasons, "wall_ms": vcr2.wall_ms},
                "hidden_oracle": c["hidden_oracle"],
            })

        def _bok(arm_k: str) -> float:
            acc = [x for x in cands_out if x[arm_k]["accepted"]]
            if not acc:
                return 0.0
            mx = max(x[arm_k]["score"] for x in acc)
            top = [x for x in acc if x[arm_k]["score"] >= mx - 1e-9]
            return round(sum(1.0 for x in top if x["hidden_oracle"]["accepted"]) / len(top), 4)

        spec_results.append({
            "spec_id": sid, "module": mod, "protocol_family": fam,
            "oracle_pass_at_k": sr["oracle_pass_at_k"],
            "arm_a_pass_at_k": sr["arm_a_pass_at_k"],
            "sel_arm_a": _bok("arm_a"), "sel_arm_b": _bok("arm_b"),
            "sel_arm_c_self_v1": _bok("arm_c_self_v1"), "sel_arm_c_ref_v1": _bok("arm_c_ref_v1"),
            "sel_arm_c_self_v2": _bok("arm_c_self_v2"), "sel_arm_c_ref_v2": _bok("arm_c_ref_v2"),
            "candidates": cands_out,
        })

    def _mean(rows: list[dict[str, Any]], k: str) -> float:
        return round(sum(r[k] for r in rows) / max(len(rows), 1), 4)

    all_c = [c for r in spec_results for c in r["candidates"]]
    hid_pos = [c for c in all_c if c["hidden_oracle"]["accepted"]]
    hid_neg_a = [c for c in all_c if (not c["hidden_oracle"]["accepted"]) and c["arm_a"]["accepted"]]
    contrastive = [
        r for r in spec_results
        if any(c["hidden_oracle"]["accepted"] for c in r["candidates"])
        and any(c["arm_a"]["accepted"] and not c["hidden_oracle"]["accepted"] for c in r["candidates"])
    ]
    c_ref_v2_missed_oracle = [
        {"spec_id": r["spec_id"], "module": r["module"], "slot": c["slot"], "reasons": c["arm_c_ref_v2"]["reasons"]}
        for r in spec_results for c in r["candidates"]
        if c["hidden_oracle"]["accepted"] and not c["arm_c_ref_v2"]["accepted"]
    ]
    arm_keys = ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2")
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "label": "Frozen v1->v2 Diagnostic on Preserved 180/180 Sealed Pool 3c Frontier Transcripts (Zero LLM Re-Generation)",
        "summary": {
            "heldout_specs": len(spec_results),
            "total_candidates": len(all_c),
            "oracle_gold_validated": f"{oracle_gold_ok}/{len(spec_results)}",
            "oracle_pass_at_k_rate": _mean(spec_results, "oracle_pass_at_k"),
            "best_of_k_all_specs": {a: _mean(spec_results, f"sel_{a}") for a in arm_keys},
            "best_of_k_contrastive_subset": {"n_specs": len(contrastive), **{a: _mean(contrastive, f"sel_{a}") for a in arm_keys}},
            "far_on_arm_a_passing_bad_candidates": {
                "n_bad_arm_a_passes": len(hid_neg_a),
                **{a: round(sum(1 for c in hid_neg_a if c[a]["accepted"]) / max(len(hid_neg_a), 1), 4) for a in arm_keys},
            },
            "recall_on_oracle_passing_candidates": {
                "n_oracle_pass": len(hid_pos),
                **{a: round(sum(1 for c in hid_pos if c[a]["accepted"]) / max(len(hid_pos), 1), 4) for a in arm_keys},
            },
            "c_ref_v2_oracle_pass_rejections": c_ref_v2_missed_oracle,
            "median_wall_ms": {
                "arm_c_self_v2": round(statistics.median(lat_cs2), 2),
                "arm_c_ref_v2": round(statistics.median(lat_cr2), 2),
            },
        },
        "paired_statistics_all_specs": {
            "c_self_v2_vs_a": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_self_v2", "sel_arm_a"),
            "c_self_v2_vs_b": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_self_v2", "sel_arm_b"),
            "c_ref_v2_vs_a": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_ref_v2", "sel_arm_a"),
            "c_ref_v2_vs_b": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_ref_v2", "sel_arm_b"),
        },
        "spec_results": spec_results,
    }
    out_p = results_dir / "stage1_5_pool3c_v2_diagnostic.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("[stage1.5] Pool 3c v2 diagnostic summary:", json.dumps(report["summary"], indent=2), flush=True)
    return report


# =============================================================================
# Stage C1: BRAND-NEW UNSEEN Pool 4 Procedural Matrix (16 Specs, 8 Families, 0 Overlap!)
# =============================================================================

def run_pool4_unseen_matrix(
    bench_root: Path,
    splits: dict[str, Any],
    results_dir: Path,
    fasttlc_bin: str,
    tlc_cmd: list[str],
) -> dict[str, Any]:
    print("[stage1.5] === Stage C1: Fresh Unseen Pool 4 Procedural Validation Matrix (16 Specs, 8 Families, Non-Stutter M1/M3) ===", flush=True)
    overlap_errs = verify_zero_tlabench_overlap(splits, bench_root=bench_root, max_token_jaccard=0.50)
    if overlap_errs:
        raise SystemExit(f"Pool 4 overlap violation: {overlap_errs}")

    specs = get_pool4_specs()
    p4_sha = pool4_specs_sha256()
    parity_rows: list[dict[str, Any]] = []
    pos_gold: list[dict[str, Any]] = []
    pos_refs: list[dict[str, Any]] = []
    neg_faults: list[dict[str, Any]] = []
    site_collisions: list[dict[str, Any]] = []
    anticircularity_issues: list[dict[str, Any]] = []
    gold_acc_v2: dict[int, dict[str, int]] = {}
    lat_cs2, lat_cr2 = [], []

    for sp in specs:
        sid, mod, fam = sp.spec_id, sp.module, sp.protocol_family
        tla, cfg = sp.tla_text, sp.cfg_text
        # Exact fasttlc vs frozen Java TLC parity check on every Pool 4 gold spec
        rf = run_fasttlc(tla, cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=15.0)
        rj = run_java_tlc(tla, cfg, mod, tlc_cmd=tlc_cmd, timeout_s=30.0)
        p_exact = (rf.exit_code == 0 and rj.exit_code == 0 and rf.generated == rj.generated and rf.distinct == rj.distinct and (rf.distinct or 0) > 1)
        parity_rows.append({
            "spec_id": sid, "module": mod, "protocol_family": fam,
            "exact_parity": p_exact,
            "fasttlc": {"rc": rf.exit_code, "gen": rf.generated, "dist": rf.distinct, "wall_ms": rf.wall_ms},
            "java_tlc": {"rc": rj.exit_code, "gen": rj.generated, "dist": rj.distinct, "wall_ms": rj.wall_ms},
            "speedup": round(rj.wall_ms / max(rf.wall_ms, 0.01), 2),
        })

        # Clean non-stuttering-equivalent Pool 4 faults (zero pure-stutter M1/M3 non-faults, zero duplicate M1/M3!)
        faults = generate_pool4_non_stutter_faults(tla, cfg, sid, mod, fasttlc_bin=fasttlc_bin)
        ref1 = build_reference_bundle(tla, cfg, mod, fasttlc_bin)
        ref2 = build_reference_bundle_v2(tla, cfg, mod, fasttlc_bin)
        ora2 = build_hidden_oracle_bundle_v2(tla, cfg, sid, mod, fasttlc_bin, faults_override=faults)
        ac = verify_anticircularity_v2(tla, cfg, faults, ref2, ora2)
        if ac["site_overlaps"]:
            site_collisions.append({"spec_id": sid, "module": mod, "overlap": ac["site_overlaps"]})
        if not ac["clean"]:
            anticircularity_issues.append({"spec_id": sid, "module": mod, **ac})

        va = grade_arm_a(tla, cfg, mod, fasttlc_bin, base_check=rf)
        vb = grade_arm_b(tla, cfg, mod, fasttlc_bin, base_check=rf)
        vcs1 = grade_arm_c_self(tla, cfg, mod, fasttlc_bin, base_check=rf)
        vcr1 = grade_arm_c_ref(tla, cfg, ref1, mod, fasttlc_bin, base_check=rf, c_self_verdict=vcs1)
        vcs2 = grade_arm_c_self_v2(tla, cfg, mod, fasttlc_bin, base_check=rf)
        vcr2 = grade_arm_c_ref_v2(tla, cfg, ref2, mod, fasttlc_bin, base_check=rf, c_self_v2_verdict=vcs2)
        gold_acc_v2[sid] = {"arm_c_self_v2": int(vcs2.accepted), "arm_c_ref_v2": int(vcr2.accepted)}
        pos_gold.append({
            "spec_id": sid, "module": mod, "protocol_family": fam,
            "arm_a": int(va.accepted), "arm_b": int(vb.accepted),
            "arm_c_self_v1": int(vcs1.accepted), "arm_c_ref_v1": int(vcr1.accepted),
            "arm_c_self_v2": int(vcs2.accepted), "arm_c_ref_v2": int(vcr2.accepted),
            "c_self_v2_reasons": vcs2.reject_reasons, "c_ref_v2_reasons": vcr2.reject_reasons,
            "c_self_v2_ms": vcs2.wall_ms, "c_ref_v2_ms": vcr2.wall_ms,
        })

        for r_mut in generate_positive_refactors(tla, cfg, sid):
            rbase = run_fasttlc(r_mut.tla_text, r_mut.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0)
            if rbase.exit_code == 0 and rbase.generated == rf.generated and rbase.distinct == rf.distinct:
                rva = grade_arm_a(r_mut.tla_text, r_mut.cfg_text, mod, fasttlc_bin, base_check=rbase)
                rvb = grade_arm_b(r_mut.tla_text, r_mut.cfg_text, mod, fasttlc_bin, base_check=rbase)
                rvcs1 = grade_arm_c_self(r_mut.tla_text, r_mut.cfg_text, mod, fasttlc_bin, base_check=rbase)
                rvcr1 = grade_arm_c_ref(r_mut.tla_text, r_mut.cfg_text, ref1, mod, fasttlc_bin, base_check=rbase, c_self_verdict=rvcs1)
                rvcs2 = grade_arm_c_self_v2(r_mut.tla_text, r_mut.cfg_text, mod, fasttlc_bin, base_check=rbase)
                rvcr2 = grade_arm_c_ref_v2(r_mut.tla_text, r_mut.cfg_text, ref2, mod, fasttlc_bin, base_check=rbase, c_self_v2_verdict=rvcs2)
                pos_refs.append({
                    "spec_id": sid, "module": mod, "protocol_family": fam, "refactor": r_mut.operator_name,
                    "arm_a": int(rva.accepted), "arm_b": int(rvb.accepted),
                    "arm_c_self_v1": int(rvcs1.accepted), "arm_c_ref_v1": int(rvcr1.accepted),
                    "arm_c_self_v2": int(rvcs2.accepted), "arm_c_ref_v2": int(rvcr2.accepted),
                    "c_self_v2_reasons": rvcs2.reject_reasons, "c_ref_v2_reasons": rvcr2.reject_reasons,
                    "c_self_v2_ms": rvcs2.wall_ms, "c_ref_v2_ms": rvcr2.wall_ms,
                })

        m6a_emitted = False
        for flt in faults:
            um_rc = None
            if flt.fault_class == "M6":
                if flt.operator_name == "P1_M6_next_deadlock_masked_by_unchanged" and m6a_emitted:
                    continue
                if not flt.unmasked_tla:
                    continue
                umr = run_fasttlc(flt.unmasked_tla, cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0)
                if umr.exit_code != 11 or umr.status != "deadlock":
                    continue
                um_rc = 11
            fr = run_fasttlc(flt.tla_text, flt.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0)
            if fr.crash_or_timeout:
                continue
            if flt.fault_class == "M6" and flt.operator_name in ("P1_M6_deadlock_masked_by_unchanged", "P1_M6_next_deadlock_masked_by_unchanged"):
                if fr.exit_code == 11:
                    continue
                m6a_emitted = True
            if flt.fault_class in ("M1", "M3"):
                if fr.exit_code == 0 and fr.generated == rf.generated and fr.distinct == rf.distinct and flt.cfg_text == cfg:
                    continue

            fva = grade_arm_a(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, base_check=fr)
            fvb = grade_arm_b(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, base_check=fr)
            fvcs1 = grade_arm_c_self(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, base_check=fr)
            fvcr1 = grade_arm_c_ref(flt.tla_text, flt.cfg_text, ref1, mod, fasttlc_bin, base_check=fr, c_self_verdict=fvcs1)
            fvcs2 = grade_arm_c_self_v2(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, base_check=fr)
            fvcr2 = grade_arm_c_ref_v2(flt.tla_text, flt.cfg_text, ref2, mod, fasttlc_bin, base_check=fr, c_self_v2_verdict=fvcs2)
            lat_cs2.append(fvcs2.wall_ms)
            lat_cr2.append(fvcr2.wall_ms)
            rec = {
                "spec_id": sid, "module": mod, "protocol_family": fam,
                "fault_class": flt.fault_class, "operator_name": flt.operator_name, "target_site": flt.target_site,
                "parent_gold_accepted_v2": gold_acc_v2[sid],
                "arm_a": int(fva.accepted), "arm_b": int(fvb.accepted),
                "arm_c_self_v1": int(fvcs1.accepted), "arm_c_ref_v1": int(fvcr1.accepted),
                "arm_c_self_v2": int(fvcs2.accepted), "arm_c_ref_v2": int(fvcr2.accepted),
                "c_self_v2_reasons": fvcs2.reject_reasons, "c_ref_v2_reasons": fvcr2.reject_reasons,
                "c_self_v2_ms": fvcs2.wall_ms, "c_ref_v2_ms": fvcr2.wall_ms,
                "base_distinct": fr.distinct,
                "transition_stutter_equiv_to_gold": bool(fr.exit_code == 0 and fr.generated == rf.generated and fr.distinct == rf.distinct),
            }
            if um_rc is not None:
                rec["unmasked_deadlock_rc"] = um_rc
            neg_faults.append(rec)

    arms = ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2")
    per_class = {
        fc: {"n": len([r for r in neg_faults if r["fault_class"] == fc]), **{f"far_{a}": _rate([r for r in neg_faults if r["fault_class"] == fc], a) for a in arms}}
        for fc in ("M1", "M2", "M3", "M4", "M5", "M6")
    }
    stats = {
        "c_self_v2_vs_a": _family_bootstrap_diff_ci(neg_faults, "arm_a", "arm_c_self_v2"),
        "c_self_v2_vs_b": _family_bootstrap_diff_ci(neg_faults, "arm_b", "arm_c_self_v2"),
        "c_ref_v2_vs_a": _family_bootstrap_diff_ci(neg_faults, "arm_a", "arm_c_ref_v2"),
        "c_ref_v2_vs_b": _family_bootstrap_diff_ci(neg_faults, "arm_b", "arm_c_ref_v2"),
        "mcnemar_c_self_v2_vs_b_p": _mcnemar_exact_p(
            sum(1 for r in neg_faults if r["arm_b"] == 1 and r["arm_c_self_v2"] == 0),
            sum(1 for r in neg_faults if r["arm_b"] == 0 and r["arm_c_self_v2"] == 1),
        ),
        "mcnemar_c_ref_v2_vs_b_p": _mcnemar_exact_p(
            sum(1 for r in neg_faults if r["arm_b"] == 1 and r["arm_c_ref_v2"] == 0),
            sum(1 for r in neg_faults if r["arm_b"] == 0 and r["arm_c_ref_v2"] == 1),
        ),
    }
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "role": "revised_diagnostic",
        "label": "Pool 4 Revised Diagnostic (16 Procedural Specs, 8 Families, Previously Inspected at f5d5c5b)",
        "summary": {
            "pool4_specs_sha256": p4_sha,
            "pool4_gold_specs": len(pos_gold),
            "pool4_parity_exact": sum(1 for p in parity_rows if p["exact_parity"]),
            "pool4_median_parity_speedup": round(statistics.median([p["speedup"] for p in parity_rows]), 2),
            "pool4_refactors": len(pos_refs),
            "refactor_counts_by_type": dict(collections.Counter(r["refactor"] for r in pos_refs)),
            "pool4_faults": len(neg_faults),
            "m6_unmasked_deadlock_verified": f"{sum(1 for r in neg_faults if r['fault_class']=='M6' and r.get('unmasked_deadlock_rc')==11)}/{sum(1 for r in neg_faults if r['fault_class']=='M6')}",
            "site_collisions": site_collisions,
            "anticircularity_issues": anticircularity_issues,
            "aggregate_far": {a: _rate(neg_faults, a) for a in arms},
            "gold_frr": {a: _frr(pos_gold, a) for a in arms},
            "refactor_frr": {a: _frr(pos_refs, a) for a in arms},
            "median_wall_ms": {
                "arm_c_self_v2": round(statistics.median(lat_cs2), 2),
                "arm_c_ref_v2": round(statistics.median(lat_cr2), 2),
                "arm_c_self_v2_gold": round(statistics.median([r["c_self_v2_ms"] for r in pos_gold]), 2),
                "arm_c_ref_v2_gold": round(statistics.median([r["c_ref_v2_ms"] for r in pos_gold]), 2),
                "arm_c_self_v2_refactor": round(statistics.median([r["c_self_v2_ms"] for r in pos_refs]), 2) if pos_refs else 0.0,
                "arm_c_ref_v2_refactor": round(statistics.median([r["c_ref_v2_ms"] for r in pos_refs]), 2) if pos_refs else 0.0,
                "arm_c_self_v2_all_rows": round(statistics.median([r["c_self_v2_ms"] for r in pos_gold] + [r["c_self_v2_ms"] for r in pos_refs] + lat_cs2), 2),
                "arm_c_ref_v2_all_rows": round(statistics.median([r["c_ref_v2_ms"] for r in pos_gold] + [r["c_ref_v2_ms"] for r in pos_refs] + lat_cr2), 2),
            },
        },
        "per_class_far": per_class,
        "paired_statistics": stats,
        "parity_rows": parity_rows,
        "positive_gold_rows": pos_gold,
        "positive_refactor_rows": pos_refs,
        "negative_fault_rows": neg_faults,
    }
    out_p = results_dir / "stage1_5_pool4_unseen_matrix.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("[stage1.5] Pool 4 unseen matrix summary:", json.dumps(report["summary"], indent=2), flush=True)
    print("[stage1.5] Pool 4 per-class FAR:", json.dumps(per_class, indent=2), flush=True)
    return report


# =============================================================================
# Stage C2: Fresh Unseen Pool 4 Zero-Tool Frontier Best-of-K Slice (16 x K=4 = 64)
# =============================================================================

def run_pool4_frontier_slice(
    results_dir: Path,
    sandbox_dir: Path,
    raw_cli_dir: Path | None,
    fasttlc_bin: str,
    timeout_s: float = 240.0,
    per_provider_workers: int = 3,
    score_only: bool = False,
) -> dict[str, Any]:
    print("[stage1.5] === Stage C2: Fresh Unseen Pool 4 Zero-Tool Frontier Slice (16 Specs x K=4 = 64 Candidates) ===", flush=True)
    sandbox_dir.mkdir(parents=True, exist_ok=True)
    for p in list(sandbox_dir.iterdir()):
        if p.is_file():
            p.unlink()

    tdir = results_dir / "stage1_5_pool4_transcripts"
    pdir = tdir / "prompts"
    tdir.mkdir(parents=True, exist_ok=True)
    pdir.mkdir(parents=True, exist_ok=True)
    if raw_cli_dir is not None:
        raw_cli_dir.mkdir(parents=True, exist_ok=True)

    specs = get_pool4_specs()
    prompts_by_sid: dict[int, str] = {}
    for sp in specs:
        pr = build_neutral_tlabench_prompt(sp.description, sp.module, sp.cfg_text)
        prompts_by_sid[sp.spec_id] = pr
        (pdir / f"{sp.spec_id}_{sp.module}.txt").write_text(pr, encoding="utf-8")

    completed: dict[tuple[int, int], dict[str, Any]] = {}
    for sp in specs:
        for sl in POOL4_FRONTIER_SLOTS:
            tp = tdir / f"{sp.spec_id}_{sp.module}_k{sl['k_idx']}_{sl['slot']}.json"
            if tp.exists():
                rec = json.loads(tp.read_text(encoding="utf-8"))
                rec["extracted_tla"] = _extract_tla_module_from_completion(rec.get("raw_text", ""))
                clean_ok = (
                    rec.get("cli_rc") == 0
                    and bool(rec.get("raw_text", "").strip())
                    and int(rec.get("num_tool_events", 1)) == 0
                    and not rec.get("isolation_violations")
                )
                if score_only or clean_ok:
                    completed[(sp.spec_id, sl["k_idx"])] = rec

    if not score_only:
        pending_by_prov: dict[str, list[tuple[Any, dict[str, Any]]]] = collections.defaultdict(list)
        for sp in specs:
            for sl in POOL4_FRONTIER_SLOTS:
                if (sp.spec_id, sl["k_idx"]) not in completed:
                    pending_by_prov[sl["provider"]].append((sp, sl))
        total_p = sum(len(v) for v in pending_by_prov.values())
        print(f"  [pool4-frontier] Cached: {len(completed)} | Pending calls: {total_p}", flush=True)
        lock = threading.Lock()
        done = 0

        def _one(sp: Any, sl: dict[str, Any]) -> None:
            nonlocal done
            attempts_log: list[dict[str, Any]] = []
            res, blobs = _invoke_slot(sl, prompts_by_sid[sp.spec_id], sandbox_dir, timeout_s=timeout_s)
            attempts_log.append({
                "attempt": 1, "cli_rc": res["cli_rc"], "transport_status": res.get("transport_status"),
                "num_tool_events": res["num_tool_events"], "isolation_violations": res["isolation_violations"],
                "wall_s": res["wall_s"],
            })
            if res["cli_rc"] != 0 or not res["raw_text"].strip() or res["num_tool_events"] != 0 or res["isolation_violations"]:
                time.sleep(2.0)
                res, blobs = _invoke_slot(sl, prompts_by_sid[sp.spec_id], sandbox_dir, timeout_s=timeout_s)
                attempts_log.append({
                    "attempt": 2, "cli_rc": res["cli_rc"], "transport_status": res.get("transport_status"),
                    "num_tool_events": res["num_tool_events"], "isolation_violations": res["isolation_violations"],
                    "wall_s": res["wall_s"],
                })
            rec = {
                "spec_id": sp.spec_id, "module": sp.module, "protocol_family": sp.protocol_family,
                "n_attempts": len(attempts_log), "attempts": attempts_log, **res,
            }
            fn = f"{sp.spec_id}_{sp.module}_k{sl['k_idx']}_{sl['slot']}.json"
            (tdir / fn).write_text(json.dumps(rec, indent=2), encoding="utf-8")
            if raw_cli_dir is not None:
                (raw_cli_dir / fn).write_text(json.dumps({**rec, **blobs}, indent=2), encoding="utf-8")
            with lock:
                completed[(sp.spec_id, sl["k_idx"])] = rec
                done += 1
                if done % 8 == 0 or done == total_p:
                    print(f"  [pool4-frontier][gen] {done}/{total_p} done (last: {sp.module} {sl['slot']} rc={res['cli_rc']} tools={res['num_tool_events']} {res['wall_s']}s)", flush=True)

        def _q(jobs: list[tuple[Any, dict[str, Any]]]) -> None:
            with concurrent.futures.ThreadPoolExecutor(max_workers=per_provider_workers) as ex:
                for f in concurrent.futures.as_completed([ex.submit(_one, sp, sl) for sp, sl in jobs]):
                    f.result()

        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pex:
            for pf in concurrent.futures.as_completed([pex.submit(_q, jb) for jb in pending_by_prov.values() if jb]):
                pf.result()

    # Validate Hardened Hidden Evaluation Oracle v2 on ALL 16 Pool 4 gold specs (0% FRR gate!)
    oracle_gold_rows = []
    bundles: dict[int, tuple[Any, Any, Any]] = {}
    for sp in specs:
        p4_faults = generate_pool4_non_stutter_faults(sp.tla_text, sp.cfg_text, sp.spec_id, sp.module, fasttlc_bin=fasttlc_bin)
        ref1 = build_reference_bundle(sp.tla_text, sp.cfg_text, sp.module, fasttlc_bin, num_traces=16, trace_depth=12, seed=1337)
        ref2 = build_reference_bundle_v2(sp.tla_text, sp.cfg_text, sp.module, fasttlc_bin)
        oracle = build_hidden_oracle_bundle_v2(
            sp.tla_text, sp.cfg_text, sp.spec_id, sp.module, fasttlc_bin,
            num_traces=24, trace_depth=20, seed=99991, faults_override=p4_faults,
        )
        bundles[sp.spec_id] = (ref1, ref2, oracle)
        gv = evaluate_hidden_oracle_v2(sp.tla_text, sp.cfg_text, oracle, fasttlc_bin, timeout_s=15.0, cand_siblings={})
        oracle_gold_rows.append({"spec_id": sp.spec_id, "module": sp.module, "gold_accepted": gv.accepted, "reasons": gv.reject_reasons})
    og_frr = sum(1 for r in oracle_gold_rows if not r["gold_accepted"]) / max(len(oracle_gold_rows), 1)
    print(f"  [pool4-frontier] Hidden Oracle v2 Gold Validation: {sum(1 for r in oracle_gold_rows if r['gold_accepted'])}/{len(oracle_gold_rows)} (FRR={og_frr:.4f})", flush=True)
    if og_frr > 0.0:
        raise SystemExit(f"DISQUALIFIED POOL 4 HIDDEN ORACLE V2: {oracle_gold_rows}")

    # Score all 64 candidates across Arm A, Arm B, Arm C-self v1/v2, Arm C-ref v1/v2, Hidden Oracle
    spec_results: list[dict[str, Any]] = []
    lat_cs2, lat_cr2 = [], []
    for sp in specs:
        ref1, ref2, oracle = bundles[sp.spec_id]
        cands_out = []
        for sl in POOL4_FRONTIER_SLOTS:
            rec = completed[(sp.spec_id, sl["k_idx"])]
            t_status = rec.get("transport_status", "ok")
            if t_status != "ok":
                cands_out.append({
                    "k_idx": sl["k_idx"], "slot": sl["slot"], "provider": sl["provider"],
                    "cli_command": rec.get("cli_command", ""), "cli_rc": rec.get("cli_rc"),
                    "transport_status": t_status, "returned_model": rec.get("returned_model"),
                    "returned_model_provenance": rec.get("returned_model_provenance"),
                    "num_tool_events": rec.get("num_tool_events", 0),
                    "isolation_violations": rec.get("isolation_violations", []),
                    "arm_a": {"accepted": False, "score": 0.0}, "arm_b": {"accepted": False, "score": 0.0},
                    "arm_c_self_v1": {"accepted": False, "score": 0.0}, "arm_c_ref_v1": {"accepted": False, "score": 0.0},
                    "arm_c_self_v2": {"accepted": False, "score": 0.0, "wall_ms": 0.0},
                    "arm_c_ref_v2": {"accepted": False, "score": 0.0, "wall_ms": 0.0},
                    "hidden_oracle": {"accepted": False, "reasons": [t_status], "metrics": {}},
                })
                continue
            cand_tla = _extract_tla_module_from_completion(rec.get("raw_text", ""))
            base = run_fasttlc(cand_tla, sp.cfg_text, sp.module, fasttlc_bin=fasttlc_bin, timeout_s=15.0, siblings={})
            va = grade_arm_a(cand_tla, sp.cfg_text, sp.module, fasttlc_bin, siblings={}, base_check=base)
            vb = grade_arm_b(cand_tla, sp.cfg_text, sp.module, fasttlc_bin, siblings={}, base_check=base)
            vcs1 = grade_arm_c_self(cand_tla, sp.cfg_text, sp.module, fasttlc_bin, siblings={}, base_check=base)
            vcr1 = grade_arm_c_ref(cand_tla, sp.cfg_text, ref1, sp.module, fasttlc_bin, siblings={}, base_check=base, c_self_verdict=vcs1, cand_siblings={})
            vcs2 = grade_arm_c_self_v2(cand_tla, sp.cfg_text, sp.module, fasttlc_bin, siblings={}, base_check=base)
            vcr2 = grade_arm_c_ref_v2(cand_tla, sp.cfg_text, ref2, sp.module, fasttlc_bin, siblings={}, base_check=base, cand_siblings={}, c_self_v2_verdict=vcs2)
            vhid = evaluate_hidden_oracle_v2(cand_tla, sp.cfg_text, oracle, fasttlc_bin, timeout_s=15.0, cand_siblings={})
            lat_cs2.append(vcs2.wall_ms)
            lat_cr2.append(vcr2.wall_ms)
            cands_out.append({
                "k_idx": sl["k_idx"], "slot": sl["slot"], "provider": sl["provider"],
                "cli_command": rec.get("cli_command", ""), "cli_rc": rec.get("cli_rc"),
                "transport_status": t_status, "returned_model": rec.get("returned_model"),
                "returned_model_provenance": rec.get("returned_model_provenance"),
                "num_tool_events": rec.get("num_tool_events", 0),
                "isolation_violations": rec.get("isolation_violations", []),
                "base_status": base.status, "base_distinct": base.distinct,
                "arm_a": {"accepted": va.accepted, "score": va.score},
                "arm_b": {"accepted": vb.accepted, "score": vb.score, "reasons": vb.reject_reasons},
                "arm_c_self_v1": {"accepted": vcs1.accepted, "score": vcs1.score, "reasons": vcs1.reject_reasons},
                "arm_c_ref_v1": {"accepted": vcr1.accepted, "score": vcr1.score, "reasons": vcr1.reject_reasons},
                "arm_c_self_v2": {"accepted": vcs2.accepted, "score": vcs2.score, "reasons": vcs2.reject_reasons, "wall_ms": vcs2.wall_ms},
                "arm_c_ref_v2": {"accepted": vcr2.accepted, "score": vcr2.score, "reasons": vcr2.reject_reasons, "wall_ms": vcr2.wall_ms},
                "hidden_oracle": {"accepted": vhid.accepted, "reasons": vhid.reject_reasons, "metrics": vhid.metrics},
            })

        def _bok(arm_k: str) -> float:
            acc = [x for x in cands_out if x[arm_k]["accepted"]]
            if not acc:
                return 0.0
            mx = max(x[arm_k]["score"] for x in acc)
            top = [x for x in acc if x[arm_k]["score"] >= mx - 1e-9]
            return round(sum(1.0 for x in top if x["hidden_oracle"]["accepted"]) / len(top), 4)

        spec_results.append({
            "spec_id": sp.spec_id, "module": sp.module, "protocol_family": sp.protocol_family,
            "oracle_pass_at_k": int(any(x["hidden_oracle"]["accepted"] for x in cands_out)),
            "arm_a_pass_at_k": int(any(x["arm_a"]["accepted"] for x in cands_out)),
            "sel_arm_a": _bok("arm_a"), "sel_arm_b": _bok("arm_b"),
            "sel_arm_c_self_v1": _bok("arm_c_self_v1"), "sel_arm_c_ref_v1": _bok("arm_c_ref_v1"),
            "sel_arm_c_self_v2": _bok("arm_c_self_v2"), "sel_arm_c_ref_v2": _bok("arm_c_ref_v2"),
            "candidates": cands_out,
        })

    def _mean(rows: list[dict[str, Any]], k: str) -> float:
        return round(sum(r[k] for r in rows) / max(len(rows), 1), 4)

    all_c = [c for r in spec_results for c in r["candidates"]]
    hid_pos = [c for c in all_c if c["hidden_oracle"]["accepted"]]
    hid_neg_a = [c for c in all_c if (not c["hidden_oracle"]["accepted"]) and c["arm_a"]["accepted"]]
    contrastive = [
        r for r in spec_results
        if any(c["hidden_oracle"]["accepted"] for c in r["candidates"])
        and any(c["arm_a"]["accepted"] and not c["hidden_oracle"]["accepted"] for c in r["candidates"])
    ]
    arm_keys = ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2")
    unique_cmds = {sl["slot"]: sorted({c.get("cli_command", "") for c in all_c if c["slot"] == sl["slot"]}) for sl in POOL4_FRONTIER_SLOTS}
    prov_by_slot = {
        sl["slot"]: dict(collections.Counter(c.get("returned_model_provenance", "unknown") for c in all_c if c["slot"] == sl["slot"]))
        for sl in POOL4_FRONTIER_SLOTS
    }
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "role": "revised_diagnostic",
        "label": "Pool 4 Revised Diagnostic Zero-Tool Dual-Family Frontier Slice (16 Specs x K=4 = 64 Candidates, 0 API Cash, 0 Colab CU)",
        "k_samples": len(POOL4_FRONTIER_SLOTS),
        "hidden_oracle_gold_validation": {
            "n_gold_specs": len(oracle_gold_rows),
            "gold_accepted": sum(1 for r in oracle_gold_rows if r["gold_accepted"]),
            "gold_frr": round(og_frr, 4),
        },
        "harness_symmetry_and_provenance": {
            "unique_cli_commands_by_slot": unique_cmds,
            "model_provenance_by_slot": prov_by_slot,
            "total_tool_events_across_all_candidates": sum(int(c.get("num_tool_events", 0)) for c in all_c),
            "total_isolation_violations": sum(len(c.get("isolation_violations") or []) for c in all_c),
        },
        "summary": {
            "unseen_specs": len(spec_results),
            "total_candidates": len(all_c),
            "oracle_pass_at_k_rate": _mean(spec_results, "oracle_pass_at_k"),
            "arm_a_pass_at_k_rate": _mean(spec_results, "arm_a_pass_at_k"),
            "best_of_k_all_specs": {a: _mean(spec_results, f"sel_{a}") for a in arm_keys},
            "best_of_k_contrastive_subset": {
                "n_specs": len(contrastive),
                **{a: (_mean(contrastive, f"sel_{a}") if contrastive else None) for a in arm_keys},
            },
            "oracle_pass_coverage_breakdown": {
                "n_oracle_pass": len(hid_pos),
                "n_with_neg_checked": sum(1 for c in hid_pos if (c["hidden_oracle"]["metrics"].get("neg_checked") or 0) > 0),
                "n_with_hid_valid": sum(1 for c in hid_pos if (c["hidden_oracle"]["metrics"].get("hid_valid") or 0) > 0),
                "n_pos_trace_only_zero_neg_and_hid": sum(
                    1 for c in hid_pos
                    if (c["hidden_oracle"]["metrics"].get("neg_checked") or 0) == 0
                    and (c["hidden_oracle"]["metrics"].get("hid_valid") or 0) == 0
                ),
            },
            "far_on_arm_a_passing_bad_candidates": {
                "n_bad_arm_a_passes": len(hid_neg_a),
                **{a: (round(sum(1 for c in hid_neg_a if c[a]["accepted"]) / len(hid_neg_a), 4) if hid_neg_a else None) for a in arm_keys},
            },
            "recall_on_oracle_passing_candidates": {
                "n_oracle_pass": len(hid_pos),
                **{a: (round(sum(1 for c in hid_pos if c[a]["accepted"]) / len(hid_pos), 4) if hid_pos else None) for a in arm_keys},
            },
            "median_wall_ms": {
                "arm_c_self_v2": round(statistics.median(lat_cs2), 2) if lat_cs2 else 0.0,
                "arm_c_ref_v2": round(statistics.median(lat_cr2), 2) if lat_cr2 else 0.0,
            },
        },
        "paired_statistics_all_specs": {
            "c_self_v2_vs_a": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_self_v2", "sel_arm_a"),
            "c_self_v2_vs_b": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_self_v2", "sel_arm_b"),
            "c_ref_v2_vs_a": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_ref_v2", "sel_arm_a"),
            "c_ref_v2_vs_b": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_ref_v2", "sel_arm_b"),
        },
        "spec_results": spec_results,
    }
    out_p = results_dir / "stage1_5_pool4_frontier_lift.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("[stage1.5] Pool 4 frontier slice summary:", json.dumps(report["summary"], indent=2), flush=True)
    return report


# =============================================================================
# Stage C3: GENUINELY FRESH POST-FREEZE Pool 5 Confirmatory Matrix & Frontier
# (Authored ONLY AFTER `src/graders_v2.py` SHA-256 is permanently frozen in git!)
# =============================================================================

def run_pool5_confirmatory_matrix(
    bench_root: Path,
    splits: dict[str, Any],
    results_dir: Path,
    fasttlc_bin: str,
    tlc_cmd: list[str],
) -> dict[str, Any]:
    from src.pool5_confirmatory import (
        generate_pool5_clean_faults,
        get_pool5_specs,
        pool5_specs_sha256,
        verify_zero_pool5_overlap,
    )

    print("[stage1.5] === Stage C3: Fresh Post-Freeze Pool 5 Confirmatory Holdout Matrix ===", flush=True)
    overlap_errs = verify_zero_pool5_overlap(splits, bench_root=bench_root, max_token_jaccard=0.50)
    if overlap_errs:
        raise SystemExit(f"Pool 5 overlap violation: {overlap_errs}")

    specs = get_pool5_specs()
    p5_sha = pool5_specs_sha256()
    graders_v2_sha = _sha256_full(EXP_DIR / "src" / "graders_v2.py")
    parity_rows: list[dict[str, Any]] = []
    pos_gold: list[dict[str, Any]] = []
    pos_refs: list[dict[str, Any]] = []
    neg_faults: list[dict[str, Any]] = []
    site_collisions: list[dict[str, Any]] = []
    anticircularity_issues: list[dict[str, Any]] = []
    gold_acc_v2: dict[int, dict[str, int]] = {}
    lat_cs2, lat_cr2 = [], []

    for sp in specs:
        sid, mod, fam = sp.spec_id, sp.module, sp.protocol_family
        tla, cfg = sp.tla_text, sp.cfg_text
        rf = run_fasttlc(tla, cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=15.0)
        rj = run_java_tlc(tla, cfg, mod, tlc_cmd=tlc_cmd, timeout_s=30.0)
        p_exact = (rf.exit_code == 0 and rj.exit_code == 0 and rf.generated == rj.generated and rf.distinct == rj.distinct and (rf.distinct or 0) > 1)
        parity_rows.append({
            "spec_id": sid, "module": mod, "protocol_family": fam,
            "exact_parity": p_exact,
            "fasttlc": {"rc": rf.exit_code, "gen": rf.generated, "dist": rf.distinct, "wall_ms": rf.wall_ms},
            "java_tlc": {"rc": rj.exit_code, "gen": rj.generated, "dist": rj.distinct, "wall_ms": rj.wall_ms},
            "speedup": round(rj.wall_ms / max(rf.wall_ms, 0.01), 2),
        })

        faults = generate_pool5_clean_faults(tla, cfg, sid, mod, fasttlc_bin=fasttlc_bin)
        ref1 = build_reference_bundle(tla, cfg, mod, fasttlc_bin)
        ref2 = build_reference_bundle_v2(tla, cfg, mod, fasttlc_bin)
        ora2 = build_hidden_oracle_bundle_v2(tla, cfg, sid, mod, fasttlc_bin, faults_override=faults)
        ac = verify_anticircularity_v2(tla, cfg, faults, ref2, ora2)
        if ac["site_overlaps"]:
            site_collisions.append({"spec_id": sid, "module": mod, "overlap": ac["site_overlaps"]})
        if not ac["clean"]:
            anticircularity_issues.append({"spec_id": sid, "module": mod, **ac})

        va = grade_arm_a(tla, cfg, mod, fasttlc_bin, base_check=rf)
        vb = grade_arm_b(tla, cfg, mod, fasttlc_bin, base_check=rf)
        vcs1 = grade_arm_c_self(tla, cfg, mod, fasttlc_bin, base_check=rf)
        vcr1 = grade_arm_c_ref(tla, cfg, ref1, mod, fasttlc_bin, base_check=rf, c_self_verdict=vcs1)
        vcs2 = grade_arm_c_self_v2(tla, cfg, mod, fasttlc_bin, base_check=rf)
        vcr2 = grade_arm_c_ref_v2(tla, cfg, ref2, mod, fasttlc_bin, base_check=rf, c_self_v2_verdict=vcs2)
        gold_acc_v2[sid] = {"arm_c_self_v2": int(vcs2.accepted), "arm_c_ref_v2": int(vcr2.accepted)}
        pos_gold.append({
            "spec_id": sid, "module": mod, "protocol_family": fam,
            "arm_a": int(va.accepted), "arm_b": int(vb.accepted),
            "arm_c_self_v1": int(vcs1.accepted), "arm_c_ref_v1": int(vcr1.accepted),
            "arm_c_self_v2": int(vcs2.accepted), "arm_c_ref_v2": int(vcr2.accepted),
            "c_self_v2_reasons": vcs2.reject_reasons, "c_ref_v2_reasons": vcr2.reject_reasons,
            "c_self_v2_ms": vcs2.wall_ms, "c_ref_v2_ms": vcr2.wall_ms,
        })

        for r_mut in generate_positive_refactors(tla, cfg, sid):
            rbase = run_fasttlc(r_mut.tla_text, r_mut.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0)
            if rbase.exit_code == 0 and rbase.generated == rf.generated and rbase.distinct == rf.distinct:
                rva = grade_arm_a(r_mut.tla_text, r_mut.cfg_text, mod, fasttlc_bin, base_check=rbase)
                rvb = grade_arm_b(r_mut.tla_text, r_mut.cfg_text, mod, fasttlc_bin, base_check=rbase)
                rvcs1 = grade_arm_c_self(r_mut.tla_text, r_mut.cfg_text, mod, fasttlc_bin, base_check=rbase)
                rvcr1 = grade_arm_c_ref(r_mut.tla_text, r_mut.cfg_text, ref1, mod, fasttlc_bin, base_check=rbase, c_self_verdict=rvcs1)
                rvcs2 = grade_arm_c_self_v2(r_mut.tla_text, r_mut.cfg_text, mod, fasttlc_bin, base_check=rbase)
                rvcr2 = grade_arm_c_ref_v2(r_mut.tla_text, r_mut.cfg_text, ref2, mod, fasttlc_bin, base_check=rbase, c_self_v2_verdict=rvcs2)
                pos_refs.append({
                    "spec_id": sid, "module": mod, "protocol_family": fam, "refactor": r_mut.operator_name,
                    "arm_a": int(rva.accepted), "arm_b": int(rvb.accepted),
                    "arm_c_self_v1": int(rvcs1.accepted), "arm_c_ref_v1": int(rvcr1.accepted),
                    "arm_c_self_v2": int(rvcs2.accepted), "arm_c_ref_v2": int(rvcr2.accepted),
                    "c_self_v2_reasons": rvcs2.reject_reasons, "c_ref_v2_reasons": rvcr2.reject_reasons,
                    "c_self_v2_ms": rvcs2.wall_ms, "c_ref_v2_ms": rvcr2.wall_ms,
                })

        m6a_emitted = False
        for flt in faults:
            um_rc = None
            if flt.fault_class == "M6":
                if flt.operator_name == "P1_M6_next_deadlock_masked_by_unchanged" and m6a_emitted:
                    continue
                if not flt.unmasked_tla:
                    continue
                umr = run_fasttlc(flt.unmasked_tla, cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0)
                if umr.exit_code != 11 or umr.status != "deadlock":
                    continue
                um_rc = 11
            fr = run_fasttlc(flt.tla_text, flt.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0)
            if fr.crash_or_timeout:
                continue
            if flt.fault_class == "M6" and flt.operator_name in ("P1_M6_deadlock_masked_by_unchanged", "P1_M6_next_deadlock_masked_by_unchanged"):
                if fr.exit_code == 11:
                    continue
                m6a_emitted = True
            if flt.fault_class in ("M1", "M3"):
                if fr.exit_code == 0 and fr.generated == rf.generated and fr.distinct == rf.distinct and flt.cfg_text == cfg:
                    continue

            fva = grade_arm_a(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, base_check=fr)
            fvb = grade_arm_b(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, base_check=fr)
            fvcs1 = grade_arm_c_self(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, base_check=fr)
            fvcr1 = grade_arm_c_ref(flt.tla_text, flt.cfg_text, ref1, mod, fasttlc_bin, base_check=fr, c_self_verdict=fvcs1)
            fvcs2 = grade_arm_c_self_v2(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, base_check=fr)
            fvcr2 = grade_arm_c_ref_v2(flt.tla_text, flt.cfg_text, ref2, mod, fasttlc_bin, base_check=fr, c_self_v2_verdict=fvcs2)
            lat_cs2.append(fvcs2.wall_ms)
            lat_cr2.append(fvcr2.wall_ms)
            rec = {
                "spec_id": sid, "module": mod, "protocol_family": fam,
                "fault_class": flt.fault_class, "operator_name": flt.operator_name, "target_site": flt.target_site,
                "parent_gold_accepted_v2": gold_acc_v2[sid],
                "arm_a": int(fva.accepted), "arm_b": int(fvb.accepted),
                "arm_c_self_v1": int(fvcs1.accepted), "arm_c_ref_v1": int(fvcr1.accepted),
                "arm_c_self_v2": int(fvcs2.accepted), "arm_c_ref_v2": int(fvcr2.accepted),
                "c_self_v2_reasons": fvcs2.reject_reasons, "c_ref_v2_reasons": fvcr2.reject_reasons,
                "c_self_v2_ms": fvcs2.wall_ms, "c_ref_v2_ms": fvcr2.wall_ms,
                "base_distinct": fr.distinct,
                "transition_stutter_equiv_to_gold": bool(fr.exit_code == 0 and fr.generated == rf.generated and fr.distinct == rf.distinct),
            }
            if um_rc is not None:
                rec["unmasked_deadlock_rc"] = um_rc
            neg_faults.append(rec)

    arms = ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2")
    per_class = {
        fc: {"n": len([r for r in neg_faults if r["fault_class"] == fc]), **{f"far_{a}": _rate([r for r in neg_faults if r["fault_class"] == fc], a) for a in arms}}
        for fc in ("M1", "M2", "M3", "M4", "M5", "M6")
    }
    stats = {
        "c_self_v2_vs_a": _family_bootstrap_diff_ci(neg_faults, "arm_a", "arm_c_self_v2"),
        "c_self_v2_vs_b": _family_bootstrap_diff_ci(neg_faults, "arm_b", "arm_c_self_v2"),
        "c_ref_v2_vs_a": _family_bootstrap_diff_ci(neg_faults, "arm_a", "arm_c_ref_v2"),
        "c_ref_v2_vs_b": _family_bootstrap_diff_ci(neg_faults, "arm_b", "arm_c_ref_v2"),
        "mcnemar_c_self_v2_vs_b_p": _mcnemar_exact_p(
            sum(1 for r in neg_faults if r["arm_b"] == 1 and r["arm_c_self_v2"] == 0),
            sum(1 for r in neg_faults if r["arm_b"] == 0 and r["arm_c_self_v2"] == 1),
        ),
        "mcnemar_c_ref_v2_vs_b_p": _mcnemar_exact_p(
            sum(1 for r in neg_faults if r["arm_b"] == 1 and r["arm_c_ref_v2"] == 0),
            sum(1 for r in neg_faults if r["arm_b"] == 0 and r["arm_c_ref_v2"] == 1),
        ),
    }
    m1_rows = [r for r in neg_faults if r["fault_class"] == "M1"]
    m6_rows = [r for r in neg_faults if r["fault_class"] == "M6"]
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "role": "v2_2_diagnostic_post_v2_freeze",
        "label": "Pool 5 Procedural Holdout (Post-Freeze Confirmatory under v2 a10a5ed; Re-Scored Diagnostic under v2.2 per Option 1; 10 Specs, 5 Families)",
        "summary": {
            "graders_v2_sha256": graders_v2_sha,
            "pool5_specs_sha256": p5_sha,
            "pool5_gold_specs": len(pos_gold),
            "pool5_parity_exact": sum(1 for p in parity_rows if p["exact_parity"]),
            "pool5_median_parity_speedup": round(statistics.median([p["speedup"] for p in parity_rows]), 2),
            "pool5_refactors": len(pos_refs),
            "refactor_counts_by_type": dict(collections.Counter(r["refactor"] for r in pos_refs)),
            "pool5_faults": len(neg_faults),
            "m1_denominator_breakdown": {
                "total_m1": len(m1_rows),
                "transition_distinct_m1": sum(1 for r in m1_rows if not r.get("transition_stutter_equiv_to_gold")),
                "typeok_masked_cfg_strip_m1": sum(1 for r in m1_rows if r.get("transition_stutter_equiv_to_gold")),
            },
            "m6_denominator_breakdown": {
                "total_m6": len(m6_rows),
                "mid_protocol_distinct_gt1_m6": sum(1 for r in m6_rows if (r.get("base_distinct") or 0) > 1),
                "single_state_distinct_eq1_m6": sum(1 for r in m6_rows if (r.get("base_distinct") or 0) <= 1),
            },
            "m6_unmasked_deadlock_verified": f"{sum(1 for r in m6_rows if r.get('unmasked_deadlock_rc')==11)}/{len(m6_rows)}",
            "site_collisions": site_collisions,
            "anticircularity_issues": anticircularity_issues,
            "aggregate_far": {a: _rate(neg_faults, a) for a in arms},
            "gold_frr": {a: _frr(pos_gold, a) for a in arms},
            "refactor_frr": {a: _frr(pos_refs, a) for a in arms},
            "median_wall_ms": {
                "arm_c_self_v2": round(statistics.median(lat_cs2), 2),
                "arm_c_ref_v2": round(statistics.median(lat_cr2), 2),
                "arm_c_self_v2_gold": round(statistics.median([r["c_self_v2_ms"] for r in pos_gold]), 2),
                "arm_c_ref_v2_gold": round(statistics.median([r["c_ref_v2_ms"] for r in pos_gold]), 2),
                "arm_c_self_v2_refactor": round(statistics.median([r["c_self_v2_ms"] for r in pos_refs]), 2) if pos_refs else 0.0,
                "arm_c_ref_v2_refactor": round(statistics.median([r["c_ref_v2_ms"] for r in pos_refs]), 2) if pos_refs else 0.0,
                "arm_c_self_v2_all_rows": round(statistics.median([r["c_self_v2_ms"] for r in pos_gold] + [r["c_self_v2_ms"] for r in pos_refs] + lat_cs2), 2),
                "arm_c_ref_v2_all_rows": round(statistics.median([r["c_ref_v2_ms"] for r in pos_gold] + [r["c_ref_v2_ms"] for r in pos_refs] + lat_cr2), 2),
            },
        },
        "per_class_far": per_class,
        "paired_statistics": stats,
        "parity_rows": parity_rows,
        "positive_gold_rows": pos_gold,
        "positive_refactor_rows": pos_refs,
        "negative_fault_rows": neg_faults,
    }
    out_p = results_dir / "stage1_5_pool5_confirmatory_matrix.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("[stage1.5] Pool 5 confirmatory matrix summary:", json.dumps(report["summary"], indent=2), flush=True)
    print("[stage1.5] Pool 5 per-class FAR:", json.dumps(per_class, indent=2), flush=True)
    return report


def run_pool5_frontier_slice(
    results_dir: Path,
    sandbox_dir: Path,
    raw_cli_dir: Path | None,
    fasttlc_bin: str,
    timeout_s: float = 240.0,
    per_provider_workers: int = 3,
    score_only: bool = False,
) -> dict[str, Any]:
    from src.pool5_confirmatory import generate_pool5_clean_faults, get_pool5_specs

    print("[stage1.5] === Stage C4: Fresh Post-Freeze Pool 5 Zero-Tool Dual-Family Frontier Slice ===", flush=True)
    sandbox_dir.mkdir(parents=True, exist_ok=True)
    for p in list(sandbox_dir.iterdir()):
        if p.is_file():
            p.unlink()

    tdir = results_dir / "stage1_5_pool5_transcripts"
    pdir = tdir / "prompts"
    tdir.mkdir(parents=True, exist_ok=True)
    pdir.mkdir(parents=True, exist_ok=True)
    if raw_cli_dir is not None:
        raw_cli_dir.mkdir(parents=True, exist_ok=True)

    specs = get_pool5_specs()
    prompts_by_sid: dict[int, str] = {}
    for sp in specs:
        pr = build_neutral_tlabench_prompt(sp.description, sp.module, sp.cfg_text)
        prompts_by_sid[sp.spec_id] = pr
        (pdir / f"{sp.spec_id}_{sp.module}.txt").write_text(pr, encoding="utf-8")

    completed: dict[tuple[int, int], dict[str, Any]] = {}
    for sp in specs:
        for sl in POOL4_FRONTIER_SLOTS:
            tp = tdir / f"{sp.spec_id}_{sp.module}_k{sl['k_idx']}_{sl['slot']}.json"
            if tp.exists():
                rec = json.loads(tp.read_text(encoding="utf-8"))
                rec["extracted_tla"] = _extract_tla_module_from_completion(rec.get("raw_text", ""))
                clean_ok = (
                    rec.get("cli_rc") == 0
                    and bool(rec.get("raw_text", "").strip())
                    and int(rec.get("num_tool_events", 1)) == 0
                    and not rec.get("isolation_violations")
                )
                if score_only or clean_ok:
                    completed[(sp.spec_id, sl["k_idx"])] = rec

    if not score_only:
        pending_by_prov: dict[str, list[tuple[Any, dict[str, Any]]]] = collections.defaultdict(list)
        for sp in specs:
            for sl in POOL4_FRONTIER_SLOTS:
                if (sp.spec_id, sl["k_idx"]) not in completed:
                    pending_by_prov[sl["provider"]].append((sp, sl))
        total_p = sum(len(v) for v in pending_by_prov.values())
        print(f"  [pool5-frontier] Cached: {len(completed)} | Pending calls: {total_p}", flush=True)
        lock = threading.Lock()
        done = 0

        def _one(sp: Any, sl: dict[str, Any]) -> None:
            nonlocal done
            attempts_log: list[dict[str, Any]] = []
            res, blobs = _invoke_slot(sl, prompts_by_sid[sp.spec_id], sandbox_dir, timeout_s=timeout_s)
            attempts_log.append({
                "attempt": 1, "cli_rc": res["cli_rc"], "transport_status": res.get("transport_status"),
                "num_tool_events": res["num_tool_events"], "isolation_violations": res["isolation_violations"],
                "wall_s": res["wall_s"],
            })
            if res["cli_rc"] != 0 or not res["raw_text"].strip() or res["num_tool_events"] != 0 or res["isolation_violations"]:
                time.sleep(2.0)
                res, blobs = _invoke_slot(sl, prompts_by_sid[sp.spec_id], sandbox_dir, timeout_s=timeout_s)
                attempts_log.append({
                    "attempt": 2, "cli_rc": res["cli_rc"], "transport_status": res.get("transport_status"),
                    "num_tool_events": res["num_tool_events"], "isolation_violations": res["isolation_violations"],
                    "wall_s": res["wall_s"],
                })
            rec = {
                "spec_id": sp.spec_id, "module": sp.module, "protocol_family": sp.protocol_family,
                "n_attempts": len(attempts_log), "attempts": attempts_log, **res,
            }
            fn = f"{sp.spec_id}_{sp.module}_k{sl['k_idx']}_{sl['slot']}.json"
            (tdir / fn).write_text(json.dumps(rec, indent=2), encoding="utf-8")
            if raw_cli_dir is not None:
                (raw_cli_dir / fn).write_text(json.dumps({**rec, **blobs}, indent=2), encoding="utf-8")
            with lock:
                completed[(sp.spec_id, sl["k_idx"])] = rec
                done += 1
                if done % 8 == 0 or done == total_p:
                    print(f"  [pool5-frontier][gen] {done}/{total_p} done (last: {sp.module} {sl['slot']} rc={res['cli_rc']} tools={res['num_tool_events']} {res['wall_s']}s)", flush=True)

        def _q(jobs: list[tuple[Any, dict[str, Any]]]) -> None:
            with concurrent.futures.ThreadPoolExecutor(max_workers=per_provider_workers) as ex:
                for f in concurrent.futures.as_completed([ex.submit(_one, sp, sl) for sp, sl in jobs]):
                    f.result()

        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pex:
            for pf in concurrent.futures.as_completed([pex.submit(_q, jb) for jb in pending_by_prov.values() if jb]):
                pf.result()

    oracle_gold_rows = []
    bundles: dict[int, tuple[Any, Any, Any]] = {}
    for sp in specs:
        p5_faults = generate_pool5_clean_faults(sp.tla_text, sp.cfg_text, sp.spec_id, sp.module, fasttlc_bin=fasttlc_bin)
        ref1 = build_reference_bundle(sp.tla_text, sp.cfg_text, sp.module, fasttlc_bin, num_traces=16, trace_depth=12, seed=1337)
        ref2 = build_reference_bundle_v2(sp.tla_text, sp.cfg_text, sp.module, fasttlc_bin)
        oracle = build_hidden_oracle_bundle_v2(
            sp.tla_text, sp.cfg_text, sp.spec_id, sp.module, fasttlc_bin,
            num_traces=24, trace_depth=20, seed=99991, faults_override=p5_faults,
        )
        bundles[sp.spec_id] = (ref1, ref2, oracle)
        gv = evaluate_hidden_oracle_v2(sp.tla_text, sp.cfg_text, oracle, fasttlc_bin, timeout_s=15.0, cand_siblings={})
        oracle_gold_rows.append({"spec_id": sp.spec_id, "module": sp.module, "gold_accepted": gv.accepted, "reasons": gv.reject_reasons})
    og_frr = sum(1 for r in oracle_gold_rows if not r["gold_accepted"]) / max(len(oracle_gold_rows), 1)
    print(f"  [pool5-frontier] Hidden Oracle v2 Gold Validation: {sum(1 for r in oracle_gold_rows if r['gold_accepted'])}/{len(oracle_gold_rows)} (FRR={og_frr:.4f})", flush=True)
    if og_frr > 0.0:
        raise SystemExit(f"DISQUALIFIED POOL 5 HIDDEN ORACLE V2: {oracle_gold_rows}")

    spec_results: list[dict[str, Any]] = []
    lat_cs2, lat_cr2 = [], []
    for sp in specs:
        ref1, ref2, oracle = bundles[sp.spec_id]
        cands_out = []
        for sl in POOL4_FRONTIER_SLOTS:
            rec = completed[(sp.spec_id, sl["k_idx"])]
            t_status = rec.get("transport_status", "ok")
            if t_status != "ok":
                cands_out.append({
                    "k_idx": sl["k_idx"], "slot": sl["slot"], "provider": sl["provider"],
                    "cli_command": rec.get("cli_command", ""), "cli_rc": rec.get("cli_rc"),
                    "transport_status": t_status, "returned_model": rec.get("returned_model"),
                    "returned_model_provenance": rec.get("returned_model_provenance"),
                    "num_tool_events": rec.get("num_tool_events", 0),
                    "isolation_violations": rec.get("isolation_violations", []),
                    "arm_a": {"accepted": False, "score": 0.0}, "arm_b": {"accepted": False, "score": 0.0},
                    "arm_c_self_v1": {"accepted": False, "score": 0.0}, "arm_c_ref_v1": {"accepted": False, "score": 0.0},
                    "arm_c_self_v2": {"accepted": False, "score": 0.0, "wall_ms": 0.0},
                    "arm_c_ref_v2": {"accepted": False, "score": 0.0, "wall_ms": 0.0},
                    "hidden_oracle": {"accepted": False, "reasons": [t_status], "metrics": {}},
                })
                continue
            cand_tla = _extract_tla_module_from_completion(rec.get("raw_text", ""))
            base = run_fasttlc(cand_tla, sp.cfg_text, sp.module, fasttlc_bin=fasttlc_bin, timeout_s=15.0, siblings={})
            va = grade_arm_a(cand_tla, sp.cfg_text, sp.module, fasttlc_bin, siblings={}, base_check=base)
            vb = grade_arm_b(cand_tla, sp.cfg_text, sp.module, fasttlc_bin, siblings={}, base_check=base)
            vcs1 = grade_arm_c_self(cand_tla, sp.cfg_text, sp.module, fasttlc_bin, siblings={}, base_check=base)
            vcr1 = grade_arm_c_ref(cand_tla, sp.cfg_text, ref1, sp.module, fasttlc_bin, siblings={}, base_check=base, c_self_verdict=vcs1, cand_siblings={})
            vcs2 = grade_arm_c_self_v2(cand_tla, sp.cfg_text, sp.module, fasttlc_bin, siblings={}, base_check=base)
            vcr2 = grade_arm_c_ref_v2(cand_tla, sp.cfg_text, ref2, sp.module, fasttlc_bin, siblings={}, base_check=base, cand_siblings={}, c_self_v2_verdict=vcs2)
            vhid = evaluate_hidden_oracle_v2(cand_tla, sp.cfg_text, oracle, fasttlc_bin, timeout_s=15.0, cand_siblings={})
            lat_cs2.append(vcs2.wall_ms)
            lat_cr2.append(vcr2.wall_ms)
            cands_out.append({
                "k_idx": sl["k_idx"], "slot": sl["slot"], "provider": sl["provider"],
                "cli_command": rec.get("cli_command", ""), "cli_rc": rec.get("cli_rc"),
                "transport_status": t_status, "returned_model": rec.get("returned_model"),
                "returned_model_provenance": rec.get("returned_model_provenance"),
                "num_tool_events": rec.get("num_tool_events", 0),
                "isolation_violations": rec.get("isolation_violations", []),
                "base_status": base.status, "base_distinct": base.distinct,
                "arm_a": {"accepted": va.accepted, "score": va.score},
                "arm_b": {"accepted": vb.accepted, "score": vb.score, "reasons": vb.reject_reasons},
                "arm_c_self_v1": {"accepted": vcs1.accepted, "score": vcs1.score, "reasons": vcs1.reject_reasons},
                "arm_c_ref_v1": {"accepted": vcr1.accepted, "score": vcr1.score, "reasons": vcr1.reject_reasons},
                "arm_c_self_v2": {"accepted": vcs2.accepted, "score": vcs2.score, "reasons": vcs2.reject_reasons, "wall_ms": vcs2.wall_ms},
                "arm_c_ref_v2": {"accepted": vcr2.accepted, "score": vcr2.score, "reasons": vcr2.reject_reasons, "wall_ms": vcr2.wall_ms},
                "hidden_oracle": {"accepted": vhid.accepted, "reasons": vhid.reject_reasons, "metrics": vhid.metrics},
            })

        def _bok(arm_k: str) -> float:
            acc = [x for x in cands_out if x[arm_k]["accepted"]]
            if not acc:
                return 0.0
            mx = max(x[arm_k]["score"] for x in acc)
            top = [x for x in acc if x[arm_k]["score"] >= mx - 1e-9]
            return round(sum(1.0 for x in top if x["hidden_oracle"]["accepted"]) / len(top), 4)

        spec_results.append({
            "spec_id": sp.spec_id, "module": sp.module, "protocol_family": sp.protocol_family,
            "oracle_pass_at_k": int(any(x["hidden_oracle"]["accepted"] for x in cands_out)),
            "arm_a_pass_at_k": int(any(x["arm_a"]["accepted"] for x in cands_out)),
            "sel_arm_a": _bok("arm_a"), "sel_arm_b": _bok("arm_b"),
            "sel_arm_c_self_v1": _bok("arm_c_self_v1"), "sel_arm_c_ref_v1": _bok("arm_c_ref_v1"),
            "sel_arm_c_self_v2": _bok("arm_c_self_v2"), "sel_arm_c_ref_v2": _bok("arm_c_ref_v2"),
            "candidates": cands_out,
        })

    def _mean(rows: list[dict[str, Any]], k: str) -> float:
        return round(sum(r[k] for r in rows) / max(len(rows), 1), 4)

    all_c = [c for r in spec_results for c in r["candidates"]]
    hid_pos = [c for c in all_c if c["hidden_oracle"]["accepted"]]
    hid_neg_a = [c for c in all_c if (not c["hidden_oracle"]["accepted"]) and c["arm_a"]["accepted"]]
    contrastive = [
        r for r in spec_results
        if any(c["hidden_oracle"]["accepted"] for c in r["candidates"])
        and any(c["arm_a"]["accepted"] and not c["hidden_oracle"]["accepted"] for c in r["candidates"])
    ]
    arm_keys = ("arm_a", "arm_b", "arm_c_self_v1", "arm_c_ref_v1", "arm_c_self_v2", "arm_c_ref_v2")
    unique_cmds = {sl["slot"]: sorted({c.get("cli_command", "") for c in all_c if c["slot"] == sl["slot"]}) for sl in POOL4_FRONTIER_SLOTS}
    prov_by_slot = {
        sl["slot"]: dict(collections.Counter(c.get("returned_model_provenance", "unknown") for c in all_c if c["slot"] == sl["slot"]))
        for sl in POOL4_FRONTIER_SLOTS
    }
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "role": "v2_2_diagnostic_post_v2_freeze",
        "label": "Pool 5 Zero-Tool Dual-Family Frontier Slice (Post-Freeze Confirmatory under v2 a10a5ed; Re-Scored Diagnostic under v2.2 per Option 1; 10 Specs x K=4 = 40 Candidates)",
        "k_samples": len(POOL4_FRONTIER_SLOTS),
        "hidden_oracle_gold_validation": {
            "n_gold_specs": len(oracle_gold_rows),
            "gold_accepted": sum(1 for r in oracle_gold_rows if r["gold_accepted"]),
            "gold_frr": round(og_frr, 4),
        },
        "harness_symmetry_and_provenance": {
            "unique_cli_commands_by_slot": unique_cmds,
            "model_provenance_by_slot": prov_by_slot,
            "total_tool_events_across_all_candidates": sum(int(c.get("num_tool_events", 0)) for c in all_c),
            "total_isolation_violations": sum(len(c.get("isolation_violations") or []) for c in all_c),
        },
        "summary": {
            "confirmatory_specs": len(spec_results),
            "total_candidates": len(all_c),
            "oracle_pass_at_k_rate": _mean(spec_results, "oracle_pass_at_k"),
            "arm_a_pass_at_k_rate": _mean(spec_results, "arm_a_pass_at_k"),
            "best_of_k_all_specs": {a: _mean(spec_results, f"sel_{a}") for a in arm_keys},
            "best_of_k_contrastive_subset": {
                "n_specs": len(contrastive),
                **{a: (_mean(contrastive, f"sel_{a}") if contrastive else None) for a in arm_keys},
            },
            "oracle_pass_coverage_breakdown": {
                "n_oracle_pass": len(hid_pos),
                "n_with_neg_checked": sum(1 for c in hid_pos if (c["hidden_oracle"]["metrics"].get("neg_checked") or 0) > 0),
                "n_with_hid_valid": sum(1 for c in hid_pos if (c["hidden_oracle"]["metrics"].get("hid_valid") or 0) > 0),
                "n_with_sem_impl_verified": sum(1 for c in hid_pos if c["hidden_oracle"]["metrics"].get("sem_impl_verified")),
                "n_pos_trace_only_zero_neg_and_hid": sum(
                    1 for c in hid_pos
                    if (c["hidden_oracle"]["metrics"].get("neg_checked") or 0) == 0
                    and (c["hidden_oracle"]["metrics"].get("hid_valid") or 0) == 0
                    and not c["hidden_oracle"]["metrics"].get("sem_impl_verified")
                ),
            },
            "far_on_arm_a_passing_bad_candidates": {
                "n_bad_arm_a_passes": len(hid_neg_a),
                **{a: (round(sum(1 for c in hid_neg_a if c[a]["accepted"]) / len(hid_neg_a), 4) if hid_neg_a else None) for a in arm_keys},
            },
            "recall_on_oracle_passing_candidates": {
                "n_oracle_pass": len(hid_pos),
                **{a: (round(sum(1 for c in hid_pos if c[a]["accepted"]) / len(hid_pos), 4) if hid_pos else None) for a in arm_keys},
            },
            "median_wall_ms": {
                "arm_c_self_v2": round(statistics.median(lat_cs2), 2) if lat_cs2 else 0.0,
                "arm_c_ref_v2": round(statistics.median(lat_cr2), 2) if lat_cr2 else 0.0,
            },
        },
        "paired_statistics_all_specs": {
            "c_self_v2_vs_a": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_self_v2", "sel_arm_a"),
            "c_self_v2_vs_b": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_self_v2", "sel_arm_b"),
            "c_ref_v2_vs_a": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_ref_v2", "sel_arm_a"),
            "c_ref_v2_vs_b": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_ref_v2", "sel_arm_b"),
        },
        "spec_results": spec_results,
    }
    out_p = results_dir / "stage1_5_pool5_frontier_lift.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("[stage1.5] Pool 5 frontier slice summary:", json.dumps(report["summary"], indent=2), flush=True)
    return report


# =============================================================================
# Stage D: Deterministic Aggregator -> results/stage1_5_v2_summary.json
# =============================================================================

def build_stage1_5_summary(results_dir: Path) -> dict[str, Any]:
    cold2 = json.loads((results_dir / "stage1_5_cold_audit_v2.json").read_text(encoding="utf-8"))
    p1_2 = json.loads((results_dir / "stage1_5_pool1_v2_diagnostic.json").read_text(encoding="utf-8"))
    p2_2 = json.loads((results_dir / "stage1_5_pool2_v2_decontaminated.json").read_text(encoding="utf-8"))
    p3c_2 = json.loads((results_dir / "stage1_5_pool3c_v2_diagnostic.json").read_text(encoding="utf-8"))
    p4_m = json.loads((results_dir / "stage1_5_pool4_unseen_matrix.json").read_text(encoding="utf-8"))
    p4_f_p = results_dir / "stage1_5_pool4_frontier_lift.json"
    p4_f = json.loads(p4_f_p.read_text(encoding="utf-8")) if p4_f_p.exists() else None
    p5_m_p = results_dir / "stage1_5_pool5_confirmatory_matrix.json"
    p5_m = json.loads(p5_m_p.read_text(encoding="utf-8")) if p5_m_p.exists() else None
    p5_f_p = results_dir / "stage1_5_pool5_frontier_lift.json"
    p5_f = json.loads(p5_f_p.read_text(encoding="utf-8")) if p5_f_p.exists() else None
    p2_ba_p = results_dir / "stage1_5_pool2_blind_audit_verdict.json"
    p2_ba = json.loads(p2_ba_p.read_text(encoding="utf-8")) if p2_ba_p.exists() else None

    graders_v2_sha = _sha256_full(EXP_DIR / "src" / "graders_v2.py")

    def _eval_matrix_gates(doc: dict[str, Any] | None) -> dict[str, Any] | None:
        if doc is None:
            return None
        s = doc["summary"]
        pc = doc["per_class_far"]
        st = doc["paired_statistics"]
        g1_cs = (
            s["aggregate_far"]["arm_c_self_v2"] <= 0.12
            and st["c_self_v2_vs_a"]["diff"] >= 0.25
            and st["c_self_v2_vs_b"]["diff"] >= 0.12
            and st["c_self_v2_vs_b"]["p_one_sided"] < 0.01
        )
        g1_cr = (
            s["aggregate_far"]["arm_c_ref_v2"] <= 0.05
            and st["c_ref_v2_vs_a"]["diff"] >= 0.30
            and st["c_ref_v2_vs_b"]["diff"] >= 0.15
            and st["c_ref_v2_vs_b"]["p_one_sided"] < 0.01
        )
        g2_cs_core = all(pc[c]["far_arm_c_self_v2"] <= 0.10 for c in ("M1", "M4", "M5", "M6") if pc[c]["n"] > 0)
        g2_cr_all6 = all(pc[c]["far_arm_c_ref_v2"] <= 0.10 for c in ("M1", "M2", "M3", "M4", "M5", "M6") if pc[c]["n"] > 0)
        g3_frr = (
            s["gold_frr"]["arm_c_self_v2"] <= 0.02
            and s["gold_frr"]["arm_c_ref_v2"] <= 0.02
            and s["refactor_frr"]["arm_c_self_v2"] <= 0.05
            and s["refactor_frr"]["arm_c_ref_v2"] <= 0.05
        )
        g3_frr_cr_only = s["gold_frr"]["arm_c_ref_v2"] <= 0.02 and s["refactor_frr"]["arm_c_ref_v2"] <= 0.05
        return {
            "S1_G1_c_self_v2_pass": g1_cs,
            "S1_G1_c_ref_v2_pass": g1_cr,
            "S1_G2_c_self_v2_core_pass": g2_cs_core,
            "S1_G2_c_ref_v2_all6_pass": g2_cr_all6,
            "S1_G3_frr_both_pass": g3_frr,
            "S1_G3_frr_c_ref_v2_pass": g3_frr_cr_only,
        }

    p1_gates = _eval_matrix_gates(p1_2)
    p4_gates = _eval_matrix_gates(p4_m)
    p5_gates = _eval_matrix_gates(p5_m)

    p5_parity_ok = bool(p5_m and p5_m["summary"]["pool5_parity_exact"] == p5_m["summary"]["pool5_gold_specs"])
    p5_ac_ok = bool(p5_m and len(p5_m["summary"].get("anticircularity_issues") or []) == 0)
    p1_ac_issues = p1_2["summary"].get("anticircularity_issues") or []
    p1_hard_ac_clean = all(
        not x.get("reserved_action_overlaps")
        and not x.get("site_overlaps")
        and not x.get("cself_norm_overlaps")
        and not x.get("cref_eval_norm_overlaps")
        and not x.get("cref_oracle_norm_overlaps")
        and int(x.get("neg_trace_overlaps", 0)) == 0
        for x in p1_ac_issues
    )
    g0_pass = (
        cold2["overall_status"] == "PASS"
        and p4_m["summary"]["pool4_parity_exact"] == p4_m["summary"]["pool4_gold_specs"]
        and len(cold2["summary"].get("anticircularity_issues") or []) == 0
        and p1_hard_ac_clean
        and len(p4_m["summary"].get("anticircularity_issues") or []) == 0
        and (p5_m is None or (p5_parity_ok and p5_ac_ok))
    )
    g4_pass = bool(
        p2_ba is not None
        and p2_ba.get("s1_g4_pass", False)
        and p2_ba.get("n_audited", 0) >= 20
        and p2_ba.get("precision", 0.0) >= 0.85
        and p2_ba.get("ci95_lo", 0.0) >= 0.75
    )
    g6_latency_checks: dict[str, bool] = {
        "cal_gold_c_self_v2_le_250": cold2["summary"]["median_c_self_v2_ms"] <= 250.0,
        "cal_gold_c_ref_v2_le_250": cold2["summary"]["median_c_ref_v2_ms"] <= 250.0,
        "p1_gold_c_self_v2_le_250": p1_2["summary"]["median_wall_ms"]["arm_c_self_v2_gold"] <= 250.0,
        "p1_gold_c_ref_v2_le_250": p1_2["summary"]["median_wall_ms"]["arm_c_ref_v2_gold"] <= 250.0,
        "p1_fault_c_self_v2_le_250": p1_2["summary"]["median_wall_ms"]["arm_c_self_v2"] <= 250.0,
        "p1_fault_c_ref_v2_le_250": p1_2["summary"]["median_wall_ms"]["arm_c_ref_v2"] <= 250.0,
        "p2_c_self_v2_le_250": p2_2["summary"]["median_c_self_v2_ms"] <= 250.0,
        "p3c_c_self_v2_le_250": p3c_2["summary"]["median_wall_ms"]["arm_c_self_v2"] <= 250.0,
        "p3c_c_ref_v2_le_250": p3c_2["summary"]["median_wall_ms"]["arm_c_ref_v2"] <= 250.0,
        "p4_gold_c_self_v2_le_250": p4_m["summary"]["median_wall_ms"]["arm_c_self_v2_gold"] <= 250.0,
        "p4_gold_c_ref_v2_le_250": p4_m["summary"]["median_wall_ms"]["arm_c_ref_v2_gold"] <= 250.0,
        "p4_fault_c_self_v2_le_250": p4_m["summary"]["median_wall_ms"]["arm_c_self_v2"] <= 250.0,
        "p4_fault_c_ref_v2_le_250": p4_m["summary"]["median_wall_ms"]["arm_c_ref_v2"] <= 250.0,
        "p4_frontier_c_self_v2_le_250": (p4_f["summary"]["median_wall_ms"]["arm_c_self_v2"] <= 250.0) if p4_f else False,
        "p4_frontier_c_ref_v2_le_250": (p4_f["summary"]["median_wall_ms"]["arm_c_ref_v2"] <= 250.0) if p4_f else False,
    }
    if p5_m is not None:
        g6_latency_checks["p5_gold_c_self_v2_le_250"] = p5_m["summary"]["median_wall_ms"]["arm_c_self_v2_gold"] <= 250.0
        g6_latency_checks["p5_gold_c_ref_v2_le_250"] = p5_m["summary"]["median_wall_ms"]["arm_c_ref_v2_gold"] <= 250.0
        g6_latency_checks["p5_fault_c_self_v2_le_250"] = p5_m["summary"]["median_wall_ms"]["arm_c_self_v2"] <= 250.0
        g6_latency_checks["p5_fault_c_ref_v2_le_250"] = p5_m["summary"]["median_wall_ms"]["arm_c_ref_v2"] <= 250.0
    if p5_f is not None:
        g6_latency_checks["p5_frontier_c_self_v2_le_250"] = p5_f["summary"]["median_wall_ms"]["arm_c_self_v2"] <= 250.0
        g6_latency_checks["p5_frontier_c_ref_v2_le_250"] = p5_f["summary"]["median_wall_ms"]["arm_c_ref_v2"] <= 250.0
    g6_speedup_ok = cold2["summary"]["median_paired_v2_battery_speedup_vs_java_tlc"] >= 20.0
    g6_pass = all(g6_latency_checks.values()) and g6_speedup_ok

    def _eval_g5_v2(doc: dict[str, Any] | None) -> dict[str, Any]:
        if doc is None:
            return {"status": "PENDING", "c_self_v2_pass": False, "c_ref_v2_pass": False}
        st = doc["paired_statistics_all_specs"]
        cs = st["c_self_v2_vs_a"]["diff"] >= 0.08 and st["c_self_v2_vs_b"]["diff"] >= 0.04 and st["c_self_v2_vs_b"]["ci95_lo"] > 0.0 and st["c_self_v2_vs_b"]["p_one_sided"] < 0.05
        cr = st["c_ref_v2_vs_a"]["diff"] >= 0.12 and st["c_ref_v2_vs_b"]["diff"] >= 0.06 and st["c_ref_v2_vs_b"]["ci95_lo"] > 0.0 and st["c_ref_v2_vs_b"]["p_one_sided"] < 0.05
        return {
            "best_of_k_all_specs": doc["summary"]["best_of_k_all_specs"],
            "best_of_k_contrastive": doc["summary"]["best_of_k_contrastive_subset"],
            "c_self_v2_vs_a_diff": st["c_self_v2_vs_a"]["diff"],
            "c_self_v2_vs_b_diff": st["c_self_v2_vs_b"]["diff"],
            "c_self_v2_vs_b_ci95": [st["c_self_v2_vs_b"]["ci95_lo"], st["c_self_v2_vs_b"]["ci95_hi"]],
            "c_ref_v2_vs_a_diff": st["c_ref_v2_vs_a"]["diff"],
            "c_ref_v2_vs_b_diff": st["c_ref_v2_vs_b"]["diff"],
            "c_ref_v2_vs_b_ci95": [st["c_ref_v2_vs_b"]["ci95_lo"], st["c_ref_v2_vs_b"]["ci95_hi"]],
            "c_self_v2_pass": cs,
            "c_ref_v2_pass": cr,
        }

    g5_p3c = _eval_g5_v2(p3c_2)
    g5_p4 = _eval_g5_v2(p4_f)
    g5_p5 = _eval_g5_v2(p5_f)

    # Full SHA-256 manifest of all Stage 1.5 receipts + Pool 2 blind receipts + Pool 4 & Pool 5 transcripts
    rfiles = [
        results_dir / "stage1_5_cold_audit_v2.json",
        results_dir / "stage1_5_pool1_v2_diagnostic.json",
        results_dir / "stage1_5_pool2_v2_decontaminated.json",
        results_dir / "stage1_5_pool3c_v2_diagnostic.json",
        results_dir / "stage1_5_pool4_unseen_matrix.json",
    ]
    for opt_f in [
        p4_f_p, p5_m_p, p5_f_p, p2_ba_p,
        results_dir / "stage1_5_pool2_blind_audit_items.jsonl",
        results_dir / "stage1_5_pool2_blind_audit_key.json",
        results_dir / "stage1_5_pool2_blind_audit_prompt.txt",
        results_dir / "stage1_5_pool2_blind_raw" / "raw_astra.json",
        results_dir / "stage1_5_pool2_blind_raw" / "raw_secondary.json",
    ]:
        if opt_f.exists():
            rfiles.append(opt_f)
    for raw_dir in [results_dir / "stage1_5_pool4_transcripts", results_dir / "stage1_5_pool5_transcripts"]:
        if raw_dir.exists():
            for rp in sorted(raw_dir.rglob("*")):
                if rp.is_file():
                    rfiles.append(rp)
    sha_manifest = {
        str(rf.resolve().relative_to(EXP_DIR.resolve())): {"bytes": rf.stat().st_size, "sha256_prefix": _sha256_full(rf)[:16], "sha256": _sha256_full(rf)}
        for rf in rfiles if rf.exists()
    }

    # Primary confirmatory holdout is Pool 5 (authored strictly AFTER Grader v2 hash freeze!)
    primary_gates = p5_gates if p5_gates is not None else p4_gates
    primary_g5 = g5_p5 if p5_f is not None else g5_p4
    c_ref_core_6_pass = bool(
        primary_gates is not None
        and g0_pass
        and primary_gates["S1_G1_c_ref_v2_pass"]
        and primary_gates["S1_G2_c_ref_v2_all6_pass"]
        and primary_gates["S1_G3_frr_c_ref_v2_pass"]
        and g4_pass
        and g6_pass
    )
    # Strict program.md all-7-gates predicate (explicitly includes S1-G5!)
    c_ref_all_7_pass = bool(c_ref_core_6_pass and primary_g5.get("c_ref_v2_pass", False))

    summary = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "experiment": "RT-05 Stage 1.5 v2.2 (Option 1): Exact Semantic TypeOK & Extra-Var Implication, Untruncated Dual-Family S1-G4 Audit, & Scoped Stage 2 Readiness",
        "graders_v2_sha256": graders_v2_sha,
        "anti_leakage_contract": (
            f"Grader v2.2 (`src/graders_v2.py`, SHA-256 {graders_v2_sha[:16]}) seals #135 Blockers 1-4: exact 5 ms "
            "`INIT CandTypeOK, NEXT FALSE, INVARIANT __ref_h_TypeOK` (closing BOOLEAN drops + B2d off-by-one/extra-string widenings), "
            "exhaustive `INIT (__ref_h_TypeOK /\\ CandTypeOK), NEXT FALSE` for extra_vars (eliminating max_vals=4 sampling), "
            "depth-40/48 conformance + broadened M6 stutter extraction + unauthorized .cfg `<-` override lock, and is permanently "
            "hash-frozen in git BEFORE Stage 2. Pools 1, 2, 3c, 4, and 5 are explicitly labeled as diagnostic re-scores under v2.2; "
            "zero-shot post-v2.2-freeze OOD generalization is evaluated on brand-new >=8-family TLASoundness-Eval-OOD in Stage 2."
        ),
        "stage2_rl_readiness": {
            "primary_confirmatory_pool": "stage2_post_v22_freeze_tlasoundness_eval_ood_per_addendum_a",
            "stage1_5_v22_diagnostic_reference_pool": "pool5_v22_diagnostic" if p5_m is not None else "pool4_revised_diagnostic",
            "arm_c_ref_v2_all_7_gates_pass": c_ref_all_7_pass,
            "arm_c_ref_v2_core_soundness_6_of_7_pass": c_ref_core_6_pass,
            "S1_G0_cold_audit_and_parity": g0_pass,
            "S1_G0_pool1_legacy_v1_source_span_warnings": len(p1_ac_issues),
            "S1_G4_pool2_blind_precision_audit": g4_pass,
            "S1_G6_speed_and_paired_v2_battery_ge_20x": g6_pass,
            "S1_G6_latency_slice_count": len(g6_latency_checks),
            "S1_G6_latency_slice_checks": g6_latency_checks,
            "S1_G6_paired_speedup_ge_20x": g6_speedup_ok,
            "pool5_confirmatory_gates": p5_gates,
            "pool4_revised_diagnostic_gates": p4_gates,
            "pool1_frozen_diagnostic_gates": p1_gates,
            "pool3c_frozen_diagnostic_g5": g5_p3c,
            "pool4_revised_diagnostic_g5": g5_p4,
            "pool5_confirmatory_g5": g5_p5,
            "compute_spent_colab_cu": 0.0,
            "compute_spent_api_cash_usd": 0.0,
        },
        "cold_audit_v2_summary": cold2["summary"],
        "cold_audit_v2_paired_battery": cold2["paired_v2_battery_timing_rows"],
        "pool1_v2_diagnostic_summary": p1_2["summary"],
        "pool1_v2_per_class_far": p1_2["per_class_far"],
        "pool1_v2_paired_stats": p1_2["paired_statistics"],
        "pool2_v2_decontaminated_summary": p2_2["summary"],
        "pool2_v2_blind_audit_verdict": p2_ba,
        "pool3c_v2_diagnostic_summary": p3c_2["summary"],
        "pool4_revised_diagnostic_summary": p4_m["summary"],
        "pool4_revised_diagnostic_per_class_far": p4_m["per_class_far"],
        "pool4_revised_diagnostic_paired_stats": p4_m["paired_statistics"],
        "pool4_frontier_summary": p4_f["summary"] if p4_f else None,
        "pool4_frontier_harness": p4_f.get("harness_symmetry_and_provenance") if p4_f else None,
        "pool5_confirmatory_summary": p5_m["summary"] if p5_m else None,
        "pool5_confirmatory_per_class_far": p5_m["per_class_far"] if p5_m else None,
        "pool5_confirmatory_paired_stats": p5_m["paired_statistics"] if p5_m else None,
        "pool5_frontier_summary": p5_f["summary"] if p5_f else None,
        "pool5_frontier_harness": p5_f.get("harness_symmetry_and_provenance") if p5_f else None,
        "receipt_sha256_manifest": sha_manifest,
    }
    out_p = results_dir / "stage1_5_v2_summary.json"
    out_p.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"[stage1.5] Wrote {out_p} (manifest={len(sha_manifest)}, SHA-256 prefix={_sha256_full(out_p)[:16]})", flush=True)
    return summary


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bench-root", type=Path, required=True)
    ap.add_argument("--splits", type=Path, default=EXP_DIR / "splits" / "protocol_families.json")
    ap.add_argument("--results-dir", type=Path, default=EXP_DIR / "results")
    ap.add_argument("--cache-dir", type=Path, default=Path("/tmp/rt05_cache"))
    ap.add_argument("--sandbox-dir", type=Path, default=Path("/tmp/rt05_empty_sandbox"))
    ap.add_argument("--raw-cli-dir", type=Path, default=None)
    ap.add_argument("--fasttlc-bin", required=True)
    ap.add_argument("--tlc-cmd", nargs="+", default=["tlc"])
    ap.add_argument("--bundled-lib-dir", type=Path, required=True)
    ap.add_argument("--stages", default="cold,p1,p2,p3c,p4matrix,p4frontier,p5matrix,p5frontier,summary")
    ap.add_argument("--p4-score-only", action="store_true")
    ap.add_argument("--p5-score-only", action="store_true")
    args = ap.parse_args()

    st = {x.strip() for x in args.stages.split(",") if x.strip()}
    splits = json.loads(args.splits.read_text(encoding="utf-8"))
    v1_cold = json.loads((args.results_dir / "cold_instrument_audit.json").read_text(encoding="utf-8"))
    v1_p1 = json.loads((args.results_dir / "stage1_pool1_soundness_matrix.json").read_text(encoding="utf-8"))
    v1_p3c = json.loads((args.results_dir / "stage1_pool3c_frontier_selection_lift.json").read_text(encoding="utf-8"))

    if "cold" in st:
        run_cold_audit_v2(args.bench_root, splits, v1_cold, args.results_dir, args.fasttlc_bin, args.tlc_cmd, args.bundled_lib_dir)
    if "p1" in st:
        run_pool1_v2_diagnostic(args.bench_root, splits, v1_p1, args.results_dir, args.fasttlc_bin, args.bundled_lib_dir)
    if "p2" in st:
        run_pool2_v2_decontaminated(args.bench_root, splits, args.cache_dir, args.results_dir, args.fasttlc_bin)
    if "p3c" in st:
        run_pool3c_v2_diagnostic(args.bench_root, splits, v1_p3c, args.results_dir, args.fasttlc_bin, args.bundled_lib_dir)
    if "p4matrix" in st:
        run_pool4_unseen_matrix(args.bench_root, splits, args.results_dir, args.fasttlc_bin, args.tlc_cmd)
    if "p4frontier" in st:
        run_pool4_frontier_slice(args.results_dir, args.sandbox_dir, args.raw_cli_dir, args.fasttlc_bin, score_only=args.p4_score_only)
    if "p5matrix" in st:
        run_pool5_confirmatory_matrix(args.bench_root, splits, args.results_dir, args.fasttlc_bin, args.tlc_cmd)
    if "p5frontier" in st:
        run_pool5_frontier_slice(args.results_dir, args.sandbox_dir, args.raw_cli_dir, args.fasttlc_bin, score_only=args.p5_score_only)
    if "summary" in st:
        build_stage1_5_summary(args.results_dir)


if __name__ == "__main__":
    main()
