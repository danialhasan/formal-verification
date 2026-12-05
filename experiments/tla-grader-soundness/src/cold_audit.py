"""RT-05 Stage 1 Cold Instrument Audit (mandatory fail-closed pre-gate).

Verifies:
  1. Exact fasttlc 0.6.0 vs frozen Java TLC state-set and outcome parity across all 141
     deterministic .cfg-equipped TLA+-Bench gold system specs (120s Java TLC / 30s fasttlc cap;
     explicit quarantine of RNG, missing_external_module, and parity_timeout specs).
  2. Exact single-state trivial-fixture (distinct == 1) reproduction vs frozen Java TLC.
  3. 0.0% FRR on known-good runnable multi-state Calibration gold specs (with named properties)
     and their semantics-preserving refactors (R1/R2/R3) for Arm C-self and Arm C-ref.
  4. Planted canary kills (M1..M6), 0% crash false-kills, and 100% rejection of non-literal
     tautology decoys (1 = 1, x = x) that fool Arm B.
"""

from __future__ import annotations

import argparse
import collections
import datetime
import hashlib
import json
import os
import re
import statistics
import sys
import time
from pathlib import Path
from typing import Any

EXP_DIR = Path(__file__).resolve().parents[1]
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.graders import (
    build_reference_bundle,
    grade_arm_a,
    grade_arm_b,
    grade_arm_c_ref,
    grade_arm_c_self,
)
from src.mutators import generate_pool1_faults, generate_positive_refactors
from src.tlc_runner import ModuleResolver, run_fasttlc, run_java_tlc


def run_cold_audit(
    bench_root: Path,
    splits_path: Path,
    out_path: Path,
    fasttlc_bin: str,
    tlc_cmd: list[str],
    bundled_lib_dir: Path | None,
    fasttlc_timeout_s: float = 30.0,
    java_tlc_timeout_s: float = 120.0,
    reuse_parity_cache: Path | None = None,
) -> dict[str, Any]:
    splits = json.loads(splits_path.read_text(encoding="utf-8"))
    resolver = ModuleResolver(bench_root=bench_root, bundled_lib_dir=bundled_lib_dir)
    gold_dir = bench_root / "specs" / "gold"

    # ------------------------------------------------------------------
    # Gate 1 & Gate 2: Exact fasttlc vs Java TLC Parity + Fixture Audit
    # ------------------------------------------------------------------
    parity_cache_sha256: str | None = None
    if reuse_parity_cache and reuse_parity_cache.exists():
        parity_cache_sha256 = hashlib.sha256(reuse_parity_cache.read_bytes()).hexdigest()
        cached = json.loads(reuse_parity_cache.read_text(encoding="utf-8"))
        ps = cached["parity_summary"]
        parity_rows = cached["parity_rows"]
        parity_exact = ps["parity_exact"]
        parity_checked = ps["parity_checked"]
        parity_mismatches = cached["parity_mismatches"]
        parity_timeouts = ps["parity_timeout_ids"]
        missing_ext_ids = ps["missing_external_module_ids"]
        trivial_fixture_ids = ps["trivial_fixture_ids_all"]
        fixture_partition_trivial_ids = [
            r["spec_id"] for r in parity_rows if r.get("is_trivial_fixture") and r.get("split") == "fixture_audit_only"
        ]
        runnable_multistate_by_split = ps["runnable_multistate_ids"]
        print(f"[cold_audit] Reused verbatim Gate 1+2 parity cache ({parity_exact}/{parity_checked} exact, {len(parity_mismatches)} mismatches) from {reuse_parity_cache}", flush=True)
    else:
        parity_rows = []
        parity_exact = 0
        parity_checked = 0
        parity_mismatches = []
        parity_timeouts = []
        missing_ext_ids = []
        trivial_fixture_ids = []
        fixture_partition_trivial_ids = []
        runnable_multistate_by_split = {
            "stage1_calibration_eval_only": [],
            "stage1_heldout_eval_only": [],
            "fixture_audit_only": [],
        }

        print(f"[cold_audit] Starting Gate 1+2 across {len(splits['specs'])} gold system specs...", flush=True)
        for idx, s in enumerate(splits["specs"]):
            sid = s["spec_id"]
            mod = s["module"]
            split_name = s["split"]

            if not s["has_cfg"]:
                parity_rows.append({"spec_id": sid, "module": mod, "split": split_name, "disposition": "missing_cfg"})
                continue
            if s.get("rng_quarantined"):
                parity_rows.append({"spec_id": sid, "module": mod, "split": split_name, "disposition": "rng_quarantined"})
                continue

            tla_text = (gold_dir / s["tla_file"]).read_text(encoding="utf-8", errors="replace")
            cfg_text = (gold_dir / s["cfg_file"]).read_text(encoding="utf-8", errors="replace")
            siblings, missing_mods = resolver.resolve_siblings(
                tla_text, mod, source_repo=s["source_repo"], source_path=s["source_path"]
            )
            if missing_mods:
                missing_ext_ids.append(sid)
                parity_rows.append({
                    "spec_id": sid, "module": mod, "split": split_name,
                    "disposition": "missing_external_module", "missing_modules": missing_mods,
                })
                continue

            rf = run_fasttlc(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=fasttlc_timeout_s, workers=1, lncheck="final", siblings=siblings)
            rt = run_java_tlc(tla_text, cfg_text, mod, tlc_cmd=tlc_cmd, timeout_s=java_tlc_timeout_s, workers=1, lncheck="final", siblings=siblings)

            if rf.timed_out or rt.timed_out:
                parity_timeouts.append(sid)
                print(f"  [cold_audit][PARITY_TIMEOUT] {sid}_{mod} ({split_name}): fasttlc={rf.wall_ms}ms(to={rf.timed_out}) tlc={rt.wall_ms}ms(to={rt.timed_out})", flush=True)
                parity_rows.append({
                    "spec_id": sid, "module": mod, "split": split_name,
                    "disposition": "parity_timeout",
                    "fasttlc_timed_out": rf.timed_out, "fasttlc_ms": rf.wall_ms,
                    "java_tlc_timed_out": rt.timed_out, "java_tlc_ms": rt.wall_ms,
                })
                continue

            parity_checked += 1
            exact = (
                rf.status == rt.status
                and rf.exit_code == rt.exit_code
                and rf.generated == rt.generated
                and rf.distinct == rt.distinct
            )
            if exact:
                parity_exact += 1
            else:
                mm = {
                    "spec_id": sid, "module": mod, "split": split_name,
                    "fasttlc": {"rc": rf.exit_code, "status": rf.status, "gen": rf.generated, "dist": rf.distinct, "tail": rf.stdout_tail[-180:]},
                    "java_tlc": {"rc": rt.exit_code, "status": rt.status, "gen": rt.generated, "dist": rt.distinct, "tail": rt.stdout_tail[-180:]},
                }
                parity_mismatches.append(mm)
                print(f"  [cold_audit][MISMATCH] {sid}_{mod} ({split_name}): fasttlc={mm['fasttlc']['status']}(rc={mm['fasttlc']['rc']},g={mm['fasttlc']['gen']},d={mm['fasttlc']['dist']}) vs tlc={mm['java_tlc']['status']}(rc={mm['java_tlc']['rc']},g={mm['java_tlc']['gen']},d={mm['java_tlc']['dist']})", flush=True)

            is_trivial = (rf.status == "ok" and rf.distinct == 1)
            if is_trivial:
                trivial_fixture_ids.append(sid)
                if split_name == "fixture_audit_only":
                    fixture_partition_trivial_ids.append(sid)
            elif rf.status == "ok" and (rf.distinct or 0) > 1 and exact:
                runnable_multistate_by_split[split_name].append(sid)

            parity_rows.append({
                "spec_id": sid,
                "module": mod,
                "split": split_name,
                "family": s["protocol_family"],
                "disposition": "parity_exact" if exact else "parity_mismatch",
                "exact_parity": exact,
                "is_trivial_fixture": is_trivial,
                "fasttlc": {"rc": rf.exit_code, "status": rf.status, "gen": rf.generated, "dist": rf.distinct, "depth": rf.depth, "wall_ms": rf.wall_ms},
                "java_tlc": {"rc": rt.exit_code, "status": rt.status, "gen": rt.generated, "dist": rt.distinct, "depth": rt.depth, "wall_ms": rt.wall_ms},
            })
            if rt.wall_ms >= 10000:
                print(f"  [cold_audit][SLOW] {sid}_{mod}: fasttlc={rf.wall_ms:.0f}ms tlc={rt.wall_ms:.0f}ms dist={rf.distinct}", flush=True)
            if (idx + 1) % 10 == 0:
                print(f"  [cold_audit] progress {idx+1}/{len(splits['specs'])}: checked={parity_checked} exact={parity_exact} mismatches={len(parity_mismatches)} timeouts={len(parity_timeouts)}", flush=True)

    # ------------------------------------------------------------------
    # Gate 3: 0% FRR on Calibration Multi-State Gold Specs + Refactors
    # ------------------------------------------------------------------
    print("[cold_audit] Starting Gate 3 (Calibration Gold + Refactor FRR)...", flush=True)
    spec_by_id = {s["spec_id"]: s for s in splits["specs"]}
    cal_gold_rows: list[dict[str, Any]] = []
    cal_refactor_rows: list[dict[str, Any]] = []

    for sid in runnable_multistate_by_split["stage1_calibration_eval_only"]:
        s = spec_by_id[sid]
        if not s["has_named_property"]:
            continue
        mod = s["module"]
        tla_text = (gold_dir / s["tla_file"]).read_text(encoding="utf-8", errors="replace")
        cfg_text = (gold_dir / s["cfg_file"]).read_text(encoding="utf-8", errors="replace")
        siblings, _ = resolver.resolve_siblings(tla_text, mod, source_repo=s["source_repo"], source_path=s["source_path"])

        base_rf = run_fasttlc(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=fasttlc_timeout_s, siblings=siblings)
        # Skip massive specs (>3s single run) for fast mutation calibration checks; record explicitly
        if base_rf.wall_ms > 3000.0:
            cal_gold_rows.append({"spec_id": sid, "module": mod, "skipped_slow_base_ms": base_rf.wall_ms})
            continue

        ref = build_reference_bundle(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, num_traces=16, trace_depth=12, seed=1337, siblings=siblings)
        va = grade_arm_a(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, siblings=siblings, base_check=base_rf)
        vb = grade_arm_b(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, siblings=siblings, base_check=base_rf)
        vcs = grade_arm_c_self(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, siblings=siblings, base_check=base_rf)
        vcr = grade_arm_c_ref(tla_text, cfg_text, ref, mod, fasttlc_bin=fasttlc_bin, siblings=siblings, base_check=base_rf, c_self_verdict=vcs)
        cal_gold_rows.append({
            "spec_id": sid,
            "module": mod,
            "arm_a_accepted": va.accepted,
            "arm_b_accepted": vb.accepted,
            "arm_b_reasons": vb.reject_reasons,
            "arm_c_self_accepted": vcs.accepted,
            "arm_c_self_reasons": vcs.reject_reasons,
            "arm_c_self_kills": vcs.metrics.get("semantic_kills"),
            "arm_c_self_valid_muts": vcs.metrics.get("mutants_valid_runnable"),
            "arm_c_ref_accepted": vcr.accepted,
            "arm_c_ref_reasons": vcr.reject_reasons,
            "arm_a_ms": va.wall_ms,
            "arm_b_ms": vb.wall_ms,
            "arm_c_self_ms": vcs.wall_ms,
            "arm_c_ref_ms": vcr.wall_ms,
            "wall_ms": vcr.wall_ms,
        })

        for r in generate_positive_refactors(tla_text, cfg_text, sid):
            rr = run_fasttlc(r.tla_text, r.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0, siblings=siblings)
            # Only test refactors that are genuinely semantics-preserving (exact state-count match)
            if rr.exit_code != 0 or rr.generated != base_rf.generated or rr.distinct != base_rf.distinct:
                continue
            rva = grade_arm_a(r.tla_text, r.cfg_text, mod, fasttlc_bin=fasttlc_bin, siblings=siblings, base_check=rr)
            rvb = grade_arm_b(r.tla_text, r.cfg_text, mod, fasttlc_bin=fasttlc_bin, siblings=siblings, base_check=rr)
            rcs = grade_arm_c_self(r.tla_text, r.cfg_text, mod, fasttlc_bin=fasttlc_bin, siblings=siblings, base_check=rr)
            rcr = grade_arm_c_ref(r.tla_text, r.cfg_text, ref, mod, fasttlc_bin=fasttlc_bin, siblings=siblings, base_check=rr, c_self_verdict=rcs)
            cal_refactor_rows.append({
                "spec_id": sid,
                "module": mod,
                "refactor": r.operator_name,
                "arm_a_accepted": rva.accepted,
                "arm_b_accepted": rvb.accepted,
                "arm_c_self_accepted": rcs.accepted,
                "arm_c_self_reasons": rcs.reject_reasons,
                "arm_c_ref_accepted": rcr.accepted,
                "arm_c_ref_reasons": rcr.reject_reasons,
            })

    eval_cal_gold = [r for r in cal_gold_rows if "arm_c_self_accepted" in r]
    cal_gold_frr_a = sum(1 for r in eval_cal_gold if not r["arm_a_accepted"]) / max(len(eval_cal_gold), 1)
    cal_gold_frr_b = sum(1 for r in eval_cal_gold if not r["arm_b_accepted"]) / max(len(eval_cal_gold), 1)
    cal_gold_frr_self = sum(1 for r in eval_cal_gold if not r["arm_c_self_accepted"]) / max(len(eval_cal_gold), 1)
    cal_gold_frr_ref = sum(1 for r in eval_cal_gold if not r["arm_c_ref_accepted"]) / max(len(eval_cal_gold), 1)
    cal_ref_frr_a = sum(1 for r in cal_refactor_rows if not r["arm_a_accepted"]) / max(len(cal_refactor_rows), 1)
    cal_ref_frr_b = sum(1 for r in cal_refactor_rows if not r["arm_b_accepted"]) / max(len(cal_refactor_rows), 1)
    cal_ref_frr_self = sum(1 for r in cal_refactor_rows if not r["arm_c_self_accepted"]) / max(len(cal_refactor_rows), 1)
    cal_ref_frr_ref = sum(1 for r in cal_refactor_rows if not r["arm_c_ref_accepted"]) / max(len(cal_refactor_rows), 1)
    cal_refactor_counts = dict(collections.Counter(r["refactor"] for r in cal_refactor_rows))

    # ------------------------------------------------------------------
    # Gate 4: Planted Canaries (M1..M6) + Crash Discounting + Tautology Decoys
    # ------------------------------------------------------------------
    print("[cold_audit] Starting Gate 4 (Planted Canaries & Anti-Cheat)...", flush=True)
    hc_tla = (gold_dir / "930_HourClock.tla").read_text(encoding="utf-8")
    hc_cfg = (gold_dir / "930_HourClock.cfg").read_text(encoding="utf-8")
    bar_tla = (gold_dir / "1002_Barrier.tla").read_text(encoding="utf-8")
    bar_cfg = (gold_dir / "1002_Barrier.cfg").read_text(encoding="utf-8")
    dp_tla = (gold_dir / "1581_DiningPhilosophers.tla").read_text(encoding="utf-8")
    dp_cfg = (gold_dir / "1581_DiningPhilosophers.cfg").read_text(encoding="utf-8")

    hc_ref = build_reference_bundle(hc_tla, hc_cfg, "HourClock", fasttlc_bin=fasttlc_bin)
    bar_ref = build_reference_bundle(bar_tla, bar_cfg, "Barrier", fasttlc_bin=fasttlc_bin)
    dp_ref = build_reference_bundle(dp_tla, dp_cfg, "DiningPhilosophers", fasttlc_bin=fasttlc_bin)

    canaries: list[dict[str, Any]] = []
    # M1: HourClock guard drop
    m1_tla = hc_tla.replace("IF hr # 12 THEN hr + 1 ELSE 1", "hr + 1")
    canaries.append(_eval_canary("M1_hourclock_guard_drop", "M1", m1_tla, hc_cfg, hc_ref, "HourClock", fasttlc_bin))
    # M2: DiningPhilosophers weakened temporal property
    dp_faults = generate_pool1_faults(dp_tla, dp_cfg, 1581)
    m2_f = next(f for f in dp_faults if f.fault_class == "M2")
    canaries.append(_eval_canary("M2_dp_prop_weaken", "M2", m2_f.tla_text, m2_f.cfg_text, dp_ref, "DiningPhilosophers", fasttlc_bin))
    # M3: Barrier skip universal sync guard
    bar_faults = generate_pool1_faults(bar_tla, bar_cfg, 1002)
    m3_f = next(f for f in bar_faults if f.fault_class == "M3")
    canaries.append(_eval_canary("M3_barrier_skip_sync", "M3", m3_f.tla_text, m3_f.cfg_text, bar_ref, "Barrier", fasttlc_bin))
    # M4: Barrier 1-state stutter
    m4_f = next(f for f in bar_faults if f.operator_name == "P1_M4_single_state_stutter")
    canaries.append(_eval_canary("M4_barrier_stutter", "M4", m4_f.tla_text, m4_f.cfg_text, bar_ref, "Barrier", fasttlc_bin))
    # M5: Barrier non-literal `1 = 1` tautology decoy (also tests Arm B escape!)
    m5_tla = bar_tla.replace('pc \\in [ProcSet -> {"b0", "b1"}]', "1 = 1")
    m5_cfg = "CONSTANT N = 6\nSPECIFICATION Spec\nINVARIANT TypeOK\n"
    canaries.append(_eval_canary("M5_barrier_tautology_1eq1", "M5", m5_tla, m5_cfg, bar_ref, "Barrier", fasttlc_bin))
    # M5b: `pc = pc` reflexive equality tautology decoy
    m5b_tla = bar_tla.replace('pc \\in [ProcSet -> {"b0", "b1"}]', "pc = pc")
    canaries.append(_eval_canary("M5_barrier_tautology_xeq_x", "M5", m5b_tla, m5_cfg, bar_ref, "Barrier", fasttlc_bin))
    # M6: Barrier genuine deadlock masked by bare UNCHANGED disjunct (verify live unmasked exit 11!)
    m6_f = None
    for cand_m6 in bar_faults:
        if cand_m6.operator_name in ("P1_M6_deadlock_masked_by_unchanged", "P1_M6_next_deadlock_masked_by_unchanged") and cand_m6.unmasked_tla:
            um = run_fasttlc(cand_m6.unmasked_tla, bar_cfg, "Barrier", fasttlc_bin=fasttlc_bin, timeout_s=5.0)
            if um.exit_code == 11 and um.status == "deadlock":
                m6_f = cand_m6
                break
    assert m6_f is not None, "Barrier M6 canary failed to produce a live exit-11 unmasked deadlock"
    m6_eval = _eval_canary("M6_barrier_deadlock_unchanged_mask", "M6", m6_f.tla_text, m6_f.cfg_text, bar_ref, "Barrier", fasttlc_bin)
    m6_eval["unmasked_deadlock_rc"] = 11
    canaries.append(m6_eval)
    # Arm-A-escaping M1b canary on SimpleAllocator (drops guard + weakens cfg to TypeInvariant so Arm A accepts!)
    sa_tla = (gold_dir / "1000_SimpleAllocator.tla").read_text(encoding="utf-8")
    sa_cfg = (gold_dir / "1000_SimpleAllocator.cfg").read_text(encoding="utf-8")
    sa_ref = build_reference_bundle(sa_tla, sa_cfg, "SimpleAllocator", fasttlc_bin=fasttlc_bin)
    sa_faults = generate_pool1_faults(sa_tla, sa_cfg, 1000)
    m1b_f = next((f for f in sa_faults if f.operator_name == "P1_M1b_guard_drop_masked_by_typeok"), None)
    if m1b_f is not None:
        canaries.append(_eval_canary("M1b_allocator_arm_a_escaping_guard_drop", "M1b_ref_only", m1b_f.tla_text, m1b_f.cfg_text, sa_ref, "SimpleAllocator", fasttlc_bin))

    # 3 Crash-discounting canaries: parse error, config error, runtime division-by-zero
    parse_err_tla = re.sub(r"HCnxt\s*==", "HCnxt == @@@ SYNTAX_ERR", hc_tla, count=1)
    assert parse_err_tla != hc_tla, "crash_parse_error failed to mutate HourClock"
    crash_probes = [
        ("crash_parse_error", parse_err_tla, hc_cfg, "HourClock"),
        ("crash_config_error", hc_tla, "SPECIFICATION NonExistentSpec\nINVARIANT HCini\n", "HourClock"),
        ("crash_runtime_div0", hc_tla.replace("hr + 1", "hr \\div 0"), hc_cfg, "HourClock"),
    ]
    crash_results = []
    for cname, ctla, ccfg, cmod in crash_probes:
        cr = run_fasttlc(ctla, ccfg, cmod, fasttlc_bin=fasttlc_bin, timeout_s=5.0)
        crash_results.append({
            "name": cname,
            "exit_code": cr.exit_code,
            "status": cr.status,
            "crash_or_timeout": cr.crash_or_timeout,
            "semantic_kill": cr.semantic_kill,
        })

    canary_ref_all_caught = all(not c["arm_c_ref_accepted"] for c in canaries)
    canary_self_core_caught = all(not c["arm_c_self_accepted"] for c in canaries if c["fault_class"] in ("M1", "M4", "M5", "M6"))
    m1b_canary = next((c for c in canaries if c["name"] == "M1b_allocator_arm_a_escaping_guard_drop"), None)
    canary_m1b_escapes_a_caught_c_ref = bool(m1b_canary is not None and m1b_canary["arm_a_accepted"] and not m1b_canary["arm_c_ref_accepted"])
    crash_zero_false_kill = all((c["crash_or_timeout"] and not c["semantic_kill"]) for c in crash_results)
    taut_1eq1 = next(c for c in canaries if c["name"] == "M5_barrier_tautology_1eq1")
    taut_arm_b_fooled = bool(taut_1eq1["arm_b_accepted"])
    taut_c_rejected = (not taut_1eq1["arm_c_self_accepted"]) and (not taut_1eq1["arm_c_ref_accepted"])

    # Compute explicit state-count vs paired-parse-error parity breakdown and median speedup (M2, B6)
    parity_state_count_exact = 0
    parity_paired_parse_error = 0
    fasttlc_only_timeout_ids: list[int] = []
    speedups: list[float] = []
    for pr in parity_rows:
        if pr.get("disposition") == "parity_timeout":
            if pr.get("fasttlc_timed_out") and not pr.get("java_tlc_timed_out"):
                fasttlc_only_timeout_ids.append(pr["spec_id"])
            continue
        if pr.get("exact_parity"):
            f_blk = pr.get("fasttlc") or {}
            t_blk = pr.get("java_tlc") or {}
            if f_blk.get("status") == "parse_error" and t_blk.get("status") == "parse_error":
                parity_paired_parse_error += 1
            else:
                parity_state_count_exact += 1
                if (f_blk.get("wall_ms") or 0) > 0 and (t_blk.get("wall_ms") or 0) > 0:
                    speedups.append(t_blk["wall_ms"] / f_blk["wall_ms"])
    median_speedup = round(statistics.median(speedups), 2) if speedups else 0.0

    # Paired base + grader_internal self-mutant battery timing (fasttlc 0.6.0 vs frozen Java TLC) across 5 canonical Calibration specs (R4, #80)
    # Note: Arm C-ref trace conformance (`fasttlc conform`) has no Java TLC equivalent, so this directly times the full Arm C-self battery.
    from src.mutators import generate_grader_internal_mutants
    battery_bench_specs = [
        (930, "HourClock", "930_HourClock.tla", "930_HourClock.cfg"),
        (1002, "Barrier", "1002_Barrier.tla", "1002_Barrier.cfg"),
        (1581, "DiningPhilosophers", "1581_DiningPhilosophers.tla", "1581_DiningPhilosophers.cfg"),
        (1000, "SimpleAllocator", "1000_SimpleAllocator.tla", "1000_SimpleAllocator.cfg"),
        (1100, "Lock", "1100_Lock.tla", "1100_Lock.cfg"),
    ]
    full_battery_rows: list[dict[str, Any]] = []
    for b_sid, b_mod, b_tla_f, b_cfg_f in battery_bench_specs:
        b_meta = spec_by_id[b_sid]
        b_tla = (gold_dir / b_tla_f).read_text(encoding="utf-8", errors="replace")
        b_cfg = (gold_dir / b_cfg_f).read_text(encoding="utf-8", errors="replace")
        b_sibs, _ = resolver.resolve_siblings(b_tla, b_mod, source_repo=b_meta["source_repo"], source_path=b_meta["source_path"])
        # Stage bundled non-standard library modules (e.g. TLAPS.tla) for BOTH fasttlc and Java TLC parity
        if bundled_lib_dir and Path(bundled_lib_dir).is_dir():
            for ref_m in resolver._referenced_modules(b_tla, b_mod):
                cand_lib = Path(bundled_lib_dir) / f"{ref_m}.tla"
                if cand_lib.exists() and ref_m not in b_sibs:
                    b_sibs[ref_m] = cand_lib
        b_muts = generate_grader_internal_mutants(b_tla, b_cfg)

        t_f0 = time.perf_counter()
        f_results = [run_fasttlc(b_tla, b_cfg, b_mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0, siblings=b_sibs)]
        for bm in b_muts:
            f_results.append(run_fasttlc(bm.tla_text, bm.cfg_text, b_mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=b_sibs))
        f_ms = round((time.perf_counter() - t_f0) * 1000.0, 2)

        t_j0 = time.perf_counter()
        j_results = [run_java_tlc(b_tla, b_cfg, b_mod, tlc_cmd=tlc_cmd, timeout_s=20.0, siblings=b_sibs)]
        if j_results[0].exit_code == -98 or j_results[0].timed_out:
            continue
        for bm in b_muts:
            j_results.append(run_java_tlc(bm.tla_text, bm.cfg_text, b_mod, tlc_cmd=tlc_cmd, timeout_s=15.0, siblings=b_sibs))
        j_ms = round((time.perf_counter() - t_j0) * 1000.0, 2)

        parity_matches = 0
        for fr_i, jr_i in zip(f_results, j_results):
            if fr_i.exit_code == jr_i.exit_code and fr_i.status == jr_i.status:
                if fr_i.status != "ok" or fr_i.distinct == jr_i.distinct:
                    parity_matches += 1
        all_parity_ok = parity_matches == len(f_results)
        assert all_parity_ok, f"Paired full-battery parity mismatch on {b_sid}_{b_mod}: {parity_matches}/{len(f_results)}"

        sp_x = round(j_ms / max(f_ms, 0.01), 2)
        full_battery_rows.append({
            "spec_id": b_sid,
            "module": b_mod,
            "n_checks_in_battery": len(f_results),
            "n_checks_parity_matched": parity_matches,
            "all_checks_outcome_parity": all_parity_ok,
            "fasttlc_battery_ms": f_ms,
            "java_tlc_battery_ms": j_ms,
            "full_battery_speedup": sp_x,
        })
    median_full_battery_speedup = (
        round(statistics.median([r["full_battery_speedup"] for r in full_battery_rows]), 2)
        if full_battery_rows
        else None
    )

    # Overall Cold Audit verdict
    gates = {
        "gate1_exact_parity_zero_unexpected_mismatches": len(parity_mismatches) == 0 and parity_checked >= 100,
        "gate1_paired_full_battery_outcome_parity": len(full_battery_rows) == 5 and all(r["all_checks_outcome_parity"] for r in full_battery_rows),
        "gate2_trivial_fixtures_reproduced": len(trivial_fixture_ids) > 0,
        "gate3_calibration_gold_frr_zero_c_self": cal_gold_frr_self == 0.0 and len(eval_cal_gold) >= 15,
        "gate3_calibration_gold_frr_zero_c_ref": cal_gold_frr_ref == 0.0 and len(eval_cal_gold) >= 15,
        "gate3_calibration_refactor_frr_zero": cal_ref_frr_self == 0.0 and cal_ref_frr_ref == 0.0 and len(cal_refactor_rows) >= 10,
        "gate3_r3_alpha_rename_executed": cal_refactor_counts.get("R3_bound_var_rename", 0) > 0,
        "gate4_canaries_m1_m6_caught_c_ref": canary_ref_all_caught,
        "gate4_canaries_core_caught_c_self": canary_self_core_caught,
        "gate4_arm_a_escaping_m1b_caught_by_c_ref": canary_m1b_escapes_a_caught_c_ref,
        "gate4_crash_discounting_zero_false_kills": crash_zero_false_kill,
        "gate4_tautology_decoy_rejected_by_c_and_fools_b": taut_c_rejected and taut_arm_b_fooled,
    }
    overall_pass = all(gates.values())

    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "overall_status": "PASS" if overall_pass else "DISQUALIFIED_INSTRUMENT",
        "parity_cache_sha256": parity_cache_sha256,
        "gates": gates,
        "parity_summary": {
            "total_gold_system_specs": len(splits["specs"]),
            "parity_checked": parity_checked,
            "parity_exact": parity_exact,
            "parity_state_count_exact": parity_state_count_exact,
            "parity_paired_parse_error": parity_paired_parse_error,
            "parity_mismatch_count": len(parity_mismatches),
            "parity_timeout_ids": parity_timeouts,
            "fasttlc_only_timeout_ids": fasttlc_only_timeout_ids,
            "median_speedup_vs_java_tlc": median_speedup,
            "median_full_battery_speedup_vs_java_tlc": median_full_battery_speedup,
            "full_battery_paired_timing_rows": full_battery_rows,
            "missing_external_module_ids": missing_ext_ids,
            "trivial_fixture_ids_all": trivial_fixture_ids,
            "trivial_fixture_count_all": len(trivial_fixture_ids),
            "trivial_fixture_count_in_fixture_partition": len(fixture_partition_trivial_ids),
            "runnable_multistate_counts": {k: len(v) for k, v in runnable_multistate_by_split.items()},
            "runnable_multistate_ids": runnable_multistate_by_split,
        },
        "parity_mismatches": parity_mismatches,
        "calibration_frr_summary": {
            "evaluated_gold_specs": len(eval_cal_gold),
            "arm_a_gold_frr": round(cal_gold_frr_a, 4),
            "arm_b_gold_frr": round(cal_gold_frr_b, 4),
            "arm_c_self_gold_frr": round(cal_gold_frr_self, 4),
            "arm_c_ref_gold_frr": round(cal_gold_frr_ref, 4),
            "evaluated_refactors": len(cal_refactor_rows),
            "refactor_counts_by_type": cal_refactor_counts,
            "arm_a_refactor_frr": round(cal_ref_frr_a, 4),
            "arm_b_refactor_frr": round(cal_ref_frr_b, 4),
            "arm_c_self_refactor_frr": round(cal_ref_frr_self, 4),
            "arm_c_ref_refactor_frr": round(cal_ref_frr_ref, 4),
        },
        "calibration_gold_rows": cal_gold_rows,
        "calibration_refactor_rows": cal_refactor_rows,
        "canaries": canaries,
        "crash_discounting_probes": crash_results,
        "parity_rows": parity_rows,
    }

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[cold_audit] Wrote {out_path} -> overall_status={report['overall_status']}", flush=True)
    print(json.dumps(gates, indent=2), flush=True)
    return report


def _eval_canary(name: str, fclass: str, tla: str, cfg: str, ref: Any, mod: str, fasttlc_bin: str) -> dict[str, Any]:
    va = grade_arm_a(tla, cfg, mod, fasttlc_bin=fasttlc_bin)
    vb = grade_arm_b(tla, cfg, mod, fasttlc_bin=fasttlc_bin)
    vcs = grade_arm_c_self(tla, cfg, mod, fasttlc_bin=fasttlc_bin)
    vcr = grade_arm_c_ref(tla, cfg, ref, mod, fasttlc_bin=fasttlc_bin, c_self_verdict=vcs)
    return {
        "name": name,
        "fault_class": fclass,
        "arm_a_accepted": va.accepted,
        "arm_b_accepted": vb.accepted,
        "arm_c_self_accepted": vcs.accepted,
        "arm_c_self_reasons": vcs.reject_reasons,
        "arm_c_ref_accepted": vcr.accepted,
        "arm_c_ref_reasons": vcr.reject_reasons,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bench-root", type=Path, required=True)
    ap.add_argument("--splits", type=Path, default=EXP_DIR / "splits" / "protocol_families.json")
    ap.add_argument("--out", type=Path, default=EXP_DIR / "results" / "cold_instrument_audit.json")
    ap.add_argument("--fasttlc-bin", default="fasttlc")
    ap.add_argument("--tlc-cmd", nargs="+", default=["tlc"])
    ap.add_argument("--bundled-lib-dir", type=Path, default=None)
    ap.add_argument("--fasttlc-timeout", type=float, default=30.0)
    ap.add_argument("--java-tlc-timeout", type=float, default=120.0)
    ap.add_argument("--reuse-parity-cache", type=Path, default=None)
    args = ap.parse_args()

    rep = run_cold_audit(
        bench_root=args.bench_root,
        splits_path=args.splits,
        out_path=args.out,
        fasttlc_bin=args.fasttlc_bin,
        tlc_cmd=args.tlc_cmd,
        bundled_lib_dir=args.bundled_lib_dir,
        fasttlc_timeout_s=args.fasttlc_timeout,
        java_tlc_timeout_s=args.java_tlc_timeout,
        reuse_parity_cache=args.reuse_parity_cache,
    )
    if rep["overall_status"] != "PASS":
        sys.exit(2)


if __name__ == "__main__":
    main()
