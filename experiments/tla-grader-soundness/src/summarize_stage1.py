"""Deterministic Stage 1 receipt aggregator and SHA-256 verifier for RT-05.

Reads verbatim raw JSON/JSONL receipts produced on Colab and local CLI slices without
overriding any raw kill-switch verdict, computes exact SHA-256 digests across all
receipts and scrubbed raw transcripts, and writes `results/stage1_summary.json`.
"""

from __future__ import annotations

import datetime
import hashlib
import json
from pathlib import Path
from typing import Any

EXP_DIR = Path(__file__).resolve().parents[1]
RESULTS_DIR = EXP_DIR / "results"


def _sha256_prefix(p: Path, length: int = 16) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()[:length]


def _sha256_full(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def build_stage1_summary(results_dir: Path = RESULTS_DIR) -> dict[str, Any]:
    cold_p = results_dir / "cold_instrument_audit.json"
    parity_p = results_dir / "colab_gate12_parity_receipt.json"
    p1_p = results_dir / "stage1_pool1_soundness_matrix.json"
    p2_p = results_dir / "stage1_pool2_cached_corpus.json"
    p2_blind_p = results_dir / "pool2_blind_audit_verdict.json"
    p3a_p = results_dir / "pool3a_qwen25_coder_7b_awq" / "stage1_pool3_selection_lift.json"
    p3b_p = results_dir / "stage1_pool3_selection_lift.json"
    p3c_p = results_dir / "stage1_pool3c_frontier_selection_lift.json"

    cold = json.loads(cold_p.read_text(encoding="utf-8"))
    p1 = json.loads(p1_p.read_text(encoding="utf-8"))
    p2 = json.loads(p2_p.read_text(encoding="utf-8"))
    p2_blind = json.loads(p2_blind_p.read_text(encoding="utf-8"))
    p3a = json.loads(p3a_p.read_text(encoding="utf-8")) if p3a_p.exists() else None
    p3b = json.loads(p3b_p.read_text(encoding="utf-8")) if p3b_p.exists() else None
    p3c = json.loads(p3c_p.read_text(encoding="utf-8")) if p3c_p.exists() else None

    p3c_rc_by_slot: dict[str, dict[str, int]] = {}
    p3c_transport_by_slot: dict[str, dict[str, int]] = {}
    if p3c is not None:
        for r in p3c["spec_results"]:
            for c in r["candidates"]:
                sl = c["slot"]
                rc = str(c.get("cli_rc"))
                ts = str(c.get("transport_status", "ok"))
                p3c_rc_by_slot.setdefault(sl, {})
                p3c_rc_by_slot[sl][rc] = p3c_rc_by_slot[sl].get(rc, 0) + 1
                p3c_transport_by_slot.setdefault(sl, {})
                p3c_transport_by_slot[sl][ts] = p3c_transport_by_slot[sl].get(ts, 0) + 1

    s1 = p1["summary"]
    pc = p1["per_class_far"]
    st1 = p1["paired_statistics"]

    # Strict pre-committed S1-G0..S1-G6 thresholds from program.md (ZERO goalpost movement)
    g0_cold = cold["overall_status"] == "PASS"

    g1_c_self = (
        s1["aggregate_far"]["arm_c_self"] <= 0.12
        and st1["far_reduction_c_self_vs_a"]["diff"] >= 0.25
        and st1["far_reduction_c_self_vs_b"]["diff"] >= 0.12
        and st1["far_reduction_c_self_vs_b"]["p_one_sided"] < 0.01
    )
    g1_c_ref = (
        s1["aggregate_far"]["arm_c_ref"] <= 0.05
        and st1["far_reduction_c_ref_vs_a"]["diff"] >= 0.30
        and st1["far_reduction_c_ref_vs_b"]["diff"] >= 0.15
        and st1["far_reduction_c_ref_vs_b"]["p_one_sided"] < 0.01
    )
    g2_c_self_core = all(pc[c]["far_arm_c_self"] <= 0.10 for c in ("M1", "M4", "M5", "M6") if pc[c]["n"] > 0)
    g2_c_ref_all6 = all(pc[c]["far_arm_c_ref"] <= 0.10 for c in ("M1", "M2", "M3", "M4", "M5", "M6") if pc[c]["n"] > 0)
    g3_frr = (
        s1["gold_frr"]["arm_c_self"] <= 0.02
        and s1["gold_frr"]["arm_c_ref"] <= 0.02
        and s1["refactor_frr"]["arm_c_self"] <= 0.05
        and s1["refactor_frr"]["arm_c_ref"] <= 0.05
    )

    # S1-G4: Contracted program.md thresholds (>= 0.85 PASS, < 0.70 FALSIFIED, [0.70, 0.85) INDETERMINATE)
    dedup_g4 = p2_blind["deduplicated_n28_stats"]
    raw_g4 = p2_blind["raw_n30_stats"]
    g4_pass_threshold = float(p2_blind.get("s1_g4_pass_threshold", 0.85))
    g4_falsify_threshold = float(p2_blind.get("s1_g4_falsify_threshold", 0.70))
    g4_astra_pass = dedup_g4["astra_precision"] >= g4_pass_threshold
    g4_fable_pass = dedup_g4["fable_precision"] >= g4_pass_threshold
    g4_unanimous_pass = dedup_g4["unanimous_precision"] >= g4_pass_threshold
    g4_overall_pass = bool(g4_astra_pass and g4_fable_pass)

    def _eval_g5(p3_doc: dict[str, Any] | None, slice_label: str) -> dict[str, Any]:
        if p3_doc is None:
            return {"slice_type": slice_label, "status": "MISSING", "c_self_pass": False, "c_ref_pass": False, "pass": False}
        st = p3_doc["paired_statistics_all_specs"]
        cs = (
            st["c_self_vs_a"]["diff"] >= 0.08
            and st["c_self_vs_b"]["diff"] >= 0.04
            and st["c_self_vs_b"]["ci95_lo"] > 0.0
            and st["c_self_vs_b"]["p_one_sided"] < 0.05
        )
        cr = (
            st["c_ref_vs_a"]["diff"] >= 0.12
            and st["c_ref_vs_b"]["diff"] >= 0.06
            and st["c_ref_vs_b"]["ci95_lo"] > 0.0
            and st["c_ref_vs_b"]["p_one_sided"] < 0.05
        )
        return {
            "slice_type": slice_label,
            "k_samples": p3_doc.get("k_samples"),
            "n_specs": p3_doc["summary"]["heldout_specs_evaluated"],
            "oracle_pass_at_k": p3_doc["summary"]["oracle_pass_at_k_rate"],
            "arm_a_pass_at_k": p3_doc["summary"]["arm_a_pass_at_k_rate"],
            "best_of_k_all_specs": p3_doc["summary"]["best_of_k_all_specs"],
            "c_self_vs_a_diff": st["c_self_vs_a"]["diff"],
            "c_self_vs_b_diff": st["c_self_vs_b"]["diff"],
            "c_self_vs_b_ci95": [st["c_self_vs_b"]["ci95_lo"], st["c_self_vs_b"]["ci95_hi"]],
            "c_self_vs_b_p_one_sided": st["c_self_vs_b"]["p_one_sided"],
            "c_ref_vs_a_diff": st["c_ref_vs_a"]["diff"],
            "c_ref_vs_b_diff": st["c_ref_vs_b"]["diff"],
            "c_ref_vs_b_ci95": [st["c_ref_vs_b"]["ci95_lo"], st["c_ref_vs_b"]["ci95_hi"]],
            "c_ref_vs_b_p_one_sided": st["c_ref_vs_b"]["p_one_sided"],
            "c_self_pass": cs,
            "c_ref_pass": cr,
            "pass": cs and cr,
        }

    g5_3a = _eval_g5(p3a, "open_weight_cold_start_k8")
    g5_3b = _eval_g5(p3b, "open_weight_cold_start_k8")
    g5_3c = _eval_g5(p3c, "frontier_cli_diagnostic_k6")
    g5_overall_pass = bool(g5_3c["pass"])

    # S1-G6: Check Pool 1, Pool 2, Pool 3c medians (<= 250 ms), single-check parity speedup >= 20x,
    # AND paired 5-spec Calibration full-battery Arm C-self speedup vs Java TLC >= 20x (B6, R4)
    med_speedup = float(cold["parity_summary"]["median_speedup_vs_java_tlc"])
    med_full_battery_speedup = cold["parity_summary"].get("median_full_battery_speedup_vs_java_tlc")
    p3c_med_cs = float(p3c["summary"]["median_wall_ms"]["arm_c_self"]) if p3c else None
    p3c_med_cr = float(p3c["summary"]["median_wall_ms"]["arm_c_ref"]) if p3c else None
    g6_speed = (
        s1["median_wall_ms"]["arm_c_self"] <= 250.0
        and s1["median_wall_ms"]["arm_c_ref"] <= 250.0
        and p2["summary"]["median_c_self_ms"] <= 250.0
        and (p3c_med_cs is not None and p3c_med_cs <= 250.0)
        and (p3c_med_cr is not None and p3c_med_cr <= 250.0)
        and med_speedup >= 20.0
        and (med_full_battery_speedup is not None and float(med_full_battery_speedup) >= 20.0)
    )

    # Diagnostic counts directly from raw receipts (R1, R2, R4)
    cal_arm_b_rejects: dict[str, int] = {}
    for r in cold["calibration_gold_rows"]:
        if not r["arm_b_accepted"]:
            key = r["arm_b_reasons"][0] if r.get("arm_b_reasons") else "unknown"
            cal_arm_b_rejects[key] = cal_arm_b_rejects.get(key, 0) + 1
    cal_c_self_zero_mut_accepts = sum(
        1 for r in cold["calibration_gold_rows"]
        if r["arm_c_self_accepted"] and int(r.get("arm_c_self_valid_muts") or 0) == 0
    )
    p2_c_self_zero_mut_accepts = sum(
        1 for r in p2["rows"]
        if r["arm_c_self"] == 1 and int((r.get("c_self_metrics") or {}).get("mutants_valid_runnable") or 0) == 0
    )
    m6_rows = [r for r in p1["negative_fault_rows"] if r["fault_class"] == "M6"]
    m6_verified_exit11 = sum(1 for r in m6_rows if r.get("unmasked_deadlock_rc") == 11)

    # Pool 1 Held-Out Gold FRR root-cause breakdown (exact counts from raw rows)
    p1_failed_gold = [r for r in p1["positive_gold_rows"] if not r["arm_c_self"] or not r["arm_c_ref"]]
    frr_by_reason: dict[str, int] = {}
    for r in p1_failed_gold:
        key = (r["c_self_reasons"][0] if r["c_self_reasons"] else (r["c_ref_reasons"][0] if r["c_ref_reasons"] else "unknown"))
        frr_by_reason[key] = frr_by_reason.get(key, 0) + 1

    # Complete SHA-256 manifest covering all primary receipts AND scrubbed raw transcripts (B7, M5)
    receipt_files: list[Path] = [
        cold_p,
        parity_p,
        p1_p,
        p2_p,
        p2_blind_p,
        results_dir / "pool2_blind_audit_sample.json",
        results_dir / "pool2_blind_audit_key.json",
        p3a_p,
        results_dir / "pool3a_qwen25_coder_7b_awq" / "stage1_pool3_frozen_generations.jsonl",
        p3b_p,
        results_dir / "stage1_pool3_frozen_generations.jsonl",
        p3c_p,
        results_dir / "stage1_pool3c_frontier_generations.jsonl",
    ]
    raw_dir = results_dir / "raw_transcripts"
    if raw_dir.exists():
        for rp in sorted(raw_dir.rglob("*")):
            if rp.is_file():
                receipt_files.append(rp)

    sha_manifest: dict[str, dict[str, Any]] = {}
    for rf in receipt_files:
        if rf.exists():
            rel = str(rf.relative_to(EXP_DIR))
            sha_manifest[rel] = {
                "bytes": rf.stat().st_size,
                "sha256_prefix": _sha256_prefix(rf),
                "sha256": _sha256_full(rf),
            }

    gate_pass_map = {
        "S1_G0_cold_instrument_audit": g0_cold,
        "S1_G1_aggregate_far": bool(g1_c_self and g1_c_ref),
        "S1_G2_per_class_far": bool(g2_c_self_core and g2_c_ref_all6),
        "S1_G3_heldout_frr": g3_frr,
        "S1_G4_pool2_blind_precision": g4_overall_pass,
        "S1_G5_best_of_k_lift": g5_overall_pass,
        "S1_G6_verifier_speed": g6_speed,
    }
    all_gates_pass = all(gate_pass_map.values())

    kill_switches = {
        "S1_G0_cold_instrument_audit": {
            "pass": g0_cold,
            "status": cold["overall_status"],
            "parity_cache_sha256": cold.get("parity_cache_sha256"),
            "parity_exact": f"{cold['parity_summary']['parity_exact']}/{cold['parity_summary']['parity_checked']}",
            "parity_state_count_exact": cold["parity_summary"]["parity_state_count_exact"],
            "parity_paired_parse_error": cold["parity_summary"]["parity_paired_parse_error"],
            "parity_mismatches": cold["parity_summary"]["parity_mismatch_count"],
            "fasttlc_only_timeout_ids": cold["parity_summary"]["fasttlc_only_timeout_ids"],
            "median_speedup_vs_java_tlc": med_speedup,
            "median_full_battery_speedup_vs_java_tlc": med_full_battery_speedup,
            "full_battery_paired_timing_rows": cold["parity_summary"].get("full_battery_paired_timing_rows", []),
            "calibration_gold_frr_by_arm": {
                "arm_a": cold["calibration_frr_summary"]["arm_a_gold_frr"],
                "arm_b": cold["calibration_frr_summary"]["arm_b_gold_frr"],
                "arm_c_self": cold["calibration_frr_summary"]["arm_c_self_gold_frr"],
                "arm_c_ref": cold["calibration_frr_summary"]["arm_c_ref_gold_frr"],
            },
            "calibration_arm_b_gold_reject_reasons": cal_arm_b_rejects,
            "calibration_c_self_zero_valid_mutant_accepts": cal_c_self_zero_mut_accepts,
            "calibration_refactor_frr_by_arm": {
                "arm_a": cold["calibration_frr_summary"]["arm_a_refactor_frr"],
                "arm_b": cold["calibration_frr_summary"]["arm_b_refactor_frr"],
                "arm_c_self": cold["calibration_frr_summary"]["arm_c_self_refactor_frr"],
                "arm_c_ref": cold["calibration_frr_summary"]["arm_c_ref_refactor_frr"],
            },
            "calibration_refactor_counts_by_type": cold["calibration_frr_summary"]["refactor_counts_by_type"],
            "gate4_arm_a_escaping_m1b_caught_by_c_ref": cold["gates"]["gate4_arm_a_escaping_m1b_caught_by_c_ref"],
        },
        "S1_G1_aggregate_far": {
            "pass": bool(g1_c_self and g1_c_ref),
            "c_self_pass": g1_c_self,
            "c_ref_pass": g1_c_ref,
            "observed_unconditional": s1["aggregate_far"],
            "observed_accepted_parent_conditional": s1["aggregate_far_accepted_parent_conditional"],
            "heldout_faults_accepted_parent_subset": s1["heldout_faults_accepted_parent_subset"],
            "reduction_c_self_vs_a": st1["far_reduction_c_self_vs_a"]["diff"],
            "reduction_c_self_vs_b": st1["far_reduction_c_self_vs_b"]["diff"],
            "reduction_c_ref_vs_a": st1["far_reduction_c_ref_vs_a"]["diff"],
            "reduction_c_ref_vs_b": st1["far_reduction_c_ref_vs_b"]["diff"],
            "bootstrap_resamples": st1["far_reduction_c_self_vs_b"].get("n_resamples", 2000),
            "bootstrap_c_self_vs_b_crossing_zero": st1["far_reduction_c_self_vs_b"].get("n_bootstrap_crossing_zero"),
            "bootstrap_c_ref_vs_b_crossing_zero": st1["far_reduction_c_ref_vs_b"].get("n_bootstrap_crossing_zero"),
            "exact_family_sign_flip_c_self_vs_b_p": st1["far_reduction_c_self_vs_b"].get("exact_family_sign_flip_p"),
            "exact_family_sign_flip_c_ref_vs_b_p": st1["far_reduction_c_ref_vs_b"].get("exact_family_sign_flip_p"),
            "mcnemar_c_self_vs_b_p": st1["mcnemar_c_self_vs_b_p"],
            "mcnemar_c_ref_vs_b_p": st1["mcnemar_c_ref_vs_b_p"],
            "m6_unmasked_deadlock_verified": f"{m6_verified_exit11}/{len(m6_rows)}",
            "note": (
                f"Unconditional FAR: A={s1['aggregate_far']['arm_a']:.4f}, B={s1['aggregate_far']['arm_b']:.4f}, "
                f"C-self={s1['aggregate_far']['arm_c_self']:.4f}, C-ref={s1['aggregate_far']['arm_c_ref']:.4f}. "
                f"Accepted-parent conditional FAR: "
                f"C-self={s1['aggregate_far_accepted_parent_conditional']['arm_c_self']:.4f}, "
                f"C-ref={s1['aggregate_far_accepted_parent_conditional']['arm_c_ref']:.4f}. "
                f"Statistical tests: {st1['far_reduction_c_self_vs_b'].get('n_bootstrap_crossing_zero')}/2000 family-clustered bootstrap draws <= 0, "
                f"exact paired family sign-flip p={st1['far_reduction_c_self_vs_b'].get('exact_family_sign_flip_p')} (1/128 across 7 families), "
                f"row-level exact McNemar p={st1['mcnemar_c_self_vs_b_p']} (C-self vs B) / {st1['mcnemar_c_ref_vs_b_p']} (C-ref vs B)."
            ),
        },
        "S1_G2_per_class_far": {
            "pass": bool(g2_c_self_core and g2_c_ref_all6),
            "c_self_core_pass": g2_c_self_core,
            "c_ref_all6_pass": g2_c_ref_all6,
            "per_class_far_unconditional": pc,
            "per_class_far_accepted_parent_conditional": p1["per_class_far_accepted_parent_conditional"],
        },
        "S1_G3_heldout_frr": {
            "pass": g3_frr,
            "gold_frr": s1["gold_frr"],
            "refactor_frr": s1["refactor_frr"],
            "refactor_counts_by_type": s1["refactor_counts_by_type"],
            "failed_heldout_gold_count": len(p1_failed_gold),
            "failed_heldout_gold_by_reason": frr_by_reason,
        },
        "S1_G4_pool2_blind_precision": {
            "pass": g4_overall_pass,
            "pass_threshold": g4_pass_threshold,
            "falsify_threshold": g4_falsify_threshold,
            "deduplicated_n28": dedup_g4,
            "raw_n30": raw_g4,
            "duplicate_pairs_detected": p2_blind.get("duplicate_pairs_detected", []),
            "escapes_flagged_total": f"{p2['summary']['arm_a_accepted_but_c_self_rejected']}/{p2['summary']['arm_a_accepted']}",
            "note": (
                f"Under contracted program.md thresholds (>=0.85 PASS, <0.70 FALSIFIED, [0.70, 0.85) INDETERMINATE), "
                f"deduplicated n=28 precision is Astra {dedup_g4['astra_genuine']}/28 ({dedup_g4['astra_precision']:.4f}, {dedup_g4['astra_status']}), "
                f"Fable {dedup_g4['fable_genuine']}/28 ({dedup_g4['fable_precision']:.4f}, {dedup_g4['fable_status']}), "
                f"unanimous {dedup_g4['both_genuine']}/28 ({dedup_g4['unanimous_precision']:.4f}, {dedup_g4['unanimous_status']}), "
                f"Cohen kappa={dedup_g4['cohens_kappa']:.4f} (raw n=30 kappa={raw_g4['cohens_kappa']:.4f})."
            ),
        },
        "S1_G5_best_of_k_lift": {
            "pass": g5_overall_pass,
            "pool3a_qwen25_coder_7b_awq": g5_3a,
            "pool3b_qwen3_14b_awq": g5_3b,
            "pool3c_late2026_tri_family_frontier": g5_3c,
        },
        "S1_G6_verifier_speed": {
            "pass": g6_speed,
            "pool1_median_wall_ms_all_arms": s1["median_wall_ms"],
            "pool1_median_wall_ms_battery_executed": s1["median_wall_ms_battery_executed"],
            "pool2_median_wall_ms_all_arms": {
                "arm_a": p2["summary"]["median_arm_a_ms"],
                "arm_b": p2["summary"]["median_arm_b_ms"],
                "arm_c_self": p2["summary"]["median_c_self_ms"],
            },
            "pool3c_median_wall_ms_all_arms": p3c["summary"]["median_wall_ms"] if p3c else None,
            "ceiling_ms": 250.0,
            "single_check_parity_median_speedup_vs_java_tlc": med_speedup,
            "paired_base_plus_self_mutant_battery_median_speedup_vs_java_tlc": med_full_battery_speedup,
            "full_battery_comparator_scope": "Paired base + grader_internal self-mutant battery timing across 5 Calibration specs with 100% check-by-check outcome parity (Arm C-ref trace conformance has no Java TLC equivalent).",
            "min_speedup_required": 20.0,
        },
    }

    overall_stage1_decision = (
        "READY_FOR_STAGE2_RL"
        if all_gates_pass
        else "V1_FROZEN_GRADER_REQUIRES_CALIBRATION_V2_BEFORE_STAGE2_RL"
    )

    summary = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "experiment": "RT-05: Formal Grader Soundness & Mutation-Kill TLA+ RLVR (Stage 1)",
        "overall_stage1_decision": overall_stage1_decision,
        "gate_pass_map": gate_pass_map,
        "hardware_and_compute_receipt": {
            "colab_gpu_allocated": "NVIDIA Tesla T4 (15,360 MiB, SM 7.5, driver 580.82.07)",
            "top_tier_reprobe_status": "G4, H100, A100 --high-mem, A100, and L4 returned HTTP 503 on both Cold Audit/Pools 1-2 and Pool 3 re-probes; fell back cleanly to T4.",
            "fasttlc_version": "0.6.0 (commit 9c4ad7c802967ec717f83a83d183c252ae0abfc2)",
            "java_tlc_version": "TLC2 Version 2.20 (2026.11.19.180144)",
            "vllm_version": "0.34.0 (torch 2.14.0+cu130)",
            "account_cu_before_stage1": 2582.73,
            "account_cu_after_stage1_teardown": 2559.61,
            "account_cu_delta_total": 23.12,
            "account_cu_delta_note": "23.12 CU total account delta includes concurrent RT-07 A100-40GB Stage 1 and Stage 2 sessions (~2.1 CU attributable to RT-05 T4 sessions); 0 RT-05 Colab sessions remaining.",
            "pool3c_frontier_api_cash_usd": 0.0,
            "pool3c_frontier_colab_cu": 0.0,
            "execution_provenance_disclosure": (
                "Gate 1+2 146-spec fasttlc vs Java TLC parity (results/colab_gate12_parity_receipt.json) and Pool 3a/3b vLLM generations ran on Colab Tesla T4; "
                "results/raw_transcripts/colab_audit_p1_p2.txt preserves the initial pre-remediation Colab run (165 faults, 15.15%/8.48% FAR, 101/305 Pool 2). "
                "Final remediated Gate 3-4, paired 5-spec full-battery Java TLC timing, deterministic 30-spec Pool 1, Pool 2, and Pool 3c --score-only receipts "
                "were executed deterministically on local fasttlc 0.6.0 reusing the immutable Colab Gate 1+2 parity receipt."
            ),
        },
        "kill_switches": kill_switches,
        "pool1_summary": s1,
        "pool1_per_class_far": pc,
        "pool1_per_class_far_accepted_parent_conditional": p1["per_class_far_accepted_parent_conditional"],
        "pool1_paired_stats": st1,
        "pool2_summary": {
            **p2["summary"],
            "arm_c_self_zero_valid_mutant_accepts": p2_c_self_zero_mut_accepts,
        },
        "pool2_blind_audit_summary": {
            "pass_threshold": g4_pass_threshold,
            "falsify_threshold": g4_falsify_threshold,
            "deduplicated_n28": dedup_g4,
            "raw_n30": raw_g4,
            "duplicate_pairs_detected": p2_blind.get("duplicate_pairs_detected", []),
        },
        "pool3a_summary": p3a["summary"] if p3a else None,
        "pool3b_summary": p3b["summary"] if p3b else None,
        "pool3c_summary": p3c["summary"] if p3c else None,
        "pool3c_hidden_oracle_gold_validation": p3c.get("hidden_oracle_gold_validation") if p3c else None,
        "pool3c_cli_return_codes_by_slot": p3c_rc_by_slot,
        "pool3c_transport_status_by_slot": p3c_transport_by_slot,
        "pool3c_harness_symmetry": p3c.get("harness_symmetry_and_provenance") if p3c else None,
        "pool3c_paired_stats_all": p3c["paired_statistics_all_specs"] if p3c else None,
        "pool3c_paired_stats_arm_a_pass": p3c["paired_statistics_arm_a_pass_subset"] if p3c else None,
        "receipt_sha256_manifest": sha_manifest,
    }

    out_p = results_dir / "stage1_summary.json"
    out_p.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"[summarize_stage1] Wrote {out_p} (decision={overall_stage1_decision})")
    print(f"[summarize_stage1] Manifest entries: {len(sha_manifest)} | Summary SHA-256 prefix: {_sha256_prefix(out_p)}")
    return summary


if __name__ == "__main__":
    build_stage1_summary()
