"""RT-05 Stage 1 Main Runner: Pools 1, 2, and 3 + Pre-Committed Kill Switches S1-G1..S1-G6."""

from __future__ import annotations

import argparse
import collections
import datetime
import hashlib
import json
import math
import os
import random
import re
import statistics
import sys
import urllib.request
from pathlib import Path
from typing import Any, Optional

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
from src.mutators import generate_pool1_faults, generate_positive_refactors
from src.tla_ast import extract_variables, parse_cfg, parse_module_name
from src.tlc_runner import ModuleResolver, run_fasttlc


def _family_bootstrap_diff_ci(
    rows: list[dict[str, Any]],
    key_a: str,
    key_b: str,
    family_key: str = "protocol_family",
    n_boot: int = 2000,
    seed: int = 202607,
) -> dict[str, Any]:
    """Paired family-clustered bootstrap CI for mean(key_a) - mean(key_b)."""
    by_fam: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for r in rows:
        by_fam[r[family_key]].append(r)
    fams = sorted(by_fam.keys())
    if not fams:
        return {"diff": 0.0, "ci_lo": 0.0, "ci_hi": 0.0, "p_one_sided": 1.0, "n_families": 0}

    obs_a = sum(float(r[key_a]) for r in rows) / len(rows)
    obs_b = sum(float(r[key_b]) for r in rows) / len(rows)
    obs_diff = obs_a - obs_b

    rng = random.Random(seed)
    diffs: list[float] = []
    for _ in range(n_boot):
        sampled = [rng.choice(fams) for _ in range(len(fams))]
        sa, sb, cnt = 0.0, 0.0, 0
        for fm in sampled:
            for r in by_fam[fm]:
                sa += float(r[key_a])
                sb += float(r[key_b])
                cnt += 1
        diffs.append((sa - sb) / max(cnt, 1))
    diffs.sort()
    lo = diffs[int(0.025 * n_boot)]
    hi = diffs[int(0.975 * n_boot)]
    # One-sided bootstrap p-value against null diff <= 0 (when expecting positive) or >= 0 (when expecting negative)
    if obs_diff >= 0:
        n_le_zero = sum(1 for d in diffs if d <= 0.0)
        p_val = n_le_zero / n_boot
    else:
        n_le_zero = sum(1 for d in diffs if d >= 0.0)
        p_val = n_le_zero / n_boot

    # Exact paired family sign-flip permutation p-value across clusters (R4: exact 1/2^|F| resolution!)
    fam_diffs = [
        (sum(float(r[key_a]) for r in by_fam[fm]) - sum(float(r[key_b]) for r in by_fam[fm])) / len(by_fam[fm])
        for fm in fams
    ]
    exact_sign_flip_p = 1.0
    if len(fams) <= 14:
        obs_fmean = sum(fam_diffs) / len(fam_diffs)
        extreme = 0
        total_perms = 1 << len(fams)
        for mask in range(total_perms):
            s_val = sum((fd if (mask >> i) & 1 else -fd) for i, fd in enumerate(fam_diffs)) / len(fam_diffs)
            if (obs_fmean >= 0 and s_val >= obs_fmean - 1e-12) or (obs_fmean < 0 and s_val <= obs_fmean + 1e-12):
                extreme += 1
        exact_sign_flip_p = round(extreme / total_perms, 6)

    return {
        "mean_a": round(obs_a, 4),
        "mean_b": round(obs_b, 4),
        "diff": round(obs_diff, 4),
        "ci95_lo": round(lo, 4),
        "ci95_hi": round(hi, 4),
        "p_one_sided": round(p_val, 5),
        "n_resamples": n_boot,
        "n_bootstrap_crossing_zero": n_le_zero,
        "exact_family_sign_flip_p": exact_sign_flip_p,
        "n_families": len(fams),
        "n_items": len(rows),
    }


def _mcnemar_exact_p(b_cnt: int, c_cnt: int) -> float:
    """Two-sided exact binomial McNemar p-value on discordant pairs (b, c) preserving scientific precision."""
    n = b_cnt + c_cnt
    if n == 0:
        return 1.0
    k = min(b_cnt, c_cnt)
    p = sum(math.comb(n, i) for i in range(k + 1)) * (0.5 ** n)
    val = min(1.0, 2.0 * p)
    return float(f"{val:.4e}") if val < 1e-4 else round(val, 6)


# =============================================================================
# POOL 1: Controlled 6-Class Fault Matrix on Held-Out Deterministic Families
# =============================================================================

def run_pool1(
    bench_root: Path,
    splits: dict[str, Any],
    cold_audit: dict[str, Any],
    results_dir: Path,
    fasttlc_bin: str,
    bundled_lib_dir: Optional[Path],
) -> dict[str, Any]:
    print("[stage1] === Running Pool 1 (Held-Out 6-Class Soundness Matrix) ===", flush=True)
    resolver = ModuleResolver(bench_root=bench_root, bundled_lib_dir=bundled_lib_dir)
    gold_dir = bench_root / "specs" / "gold"
    spec_by_id = {s["spec_id"]: s for s in splits["specs"]}
    heldout_runnable = cold_audit["parity_summary"]["runnable_multistate_ids"]["stage1_heldout_eval_only"]

    pos_gold_rows: list[dict[str, Any]] = []
    pos_refactor_rows: list[dict[str, Any]] = []
    neg_fault_rows: list[dict[str, Any]] = []
    skipped_slow: list[dict[str, Any]] = []
    latencies_arm_a: list[float] = []
    latencies_arm_b: list[float] = []
    latencies_c_self: list[float] = []
    latencies_c_ref: list[float] = []
    latencies_c_self_battery: list[float] = []
    latencies_c_ref_battery: list[float] = []
    gold_accepted_by_sid: dict[int, dict[str, int]] = {}

    parity_by_id = {int(r["spec_id"]): r for r in cold_audit.get("parity_rows", [])}
    for sid in heldout_runnable:
        s = spec_by_id[sid]
        if not s["has_named_property"]:
            continue
        mod = s["module"]
        fam = s["protocol_family"]
        tla_text = (gold_dir / s["tla_file"]).read_text(encoding="utf-8", errors="replace")
        cfg_text = (gold_dir / s["cfg_file"]).read_text(encoding="utf-8", errors="replace")
        siblings, _ = resolver.resolve_siblings(tla_text, mod, source_repo=s["source_repo"], source_path=s["source_path"])

        # Deterministic cutoff using immutable Colab Gate 1+2 parity wall_ms (<= 4000 ms) so Pool 1, 3a, 3b, 3c match 1:1 across all machines
        p_row = parity_by_id.get(sid) or {}
        p_fast = p_row.get("fasttlc") or {}
        p_wall_ms = p_fast.get("wall_ms")
        p_rc = p_fast.get("rc")
        if p_wall_ms is not None and (float(p_wall_ms) > 4000.0 or int(p_rc or 0) != 0):
            skipped_slow.append({"spec_id": sid, "module": mod, "colab_parity_wall_ms": p_wall_ms, "rc": p_rc})
            continue

        base_rf = run_fasttlc(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=30.0, siblings=siblings)
        if base_rf.exit_code != 0:
            skipped_slow.append({"spec_id": sid, "module": mod, "wall_ms": base_rf.wall_ms, "rc": base_rf.exit_code})
            continue

        ref = build_reference_bundle(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, num_traces=16, trace_depth=12, seed=1337, siblings=siblings)

        # Positive 1: unmodified gold spec
        va = grade_arm_a(tla_text, cfg_text, mod, fasttlc_bin, siblings=siblings, base_check=base_rf)
        vb = grade_arm_b(tla_text, cfg_text, mod, fasttlc_bin, siblings=siblings, base_check=base_rf)
        vcs = grade_arm_c_self(tla_text, cfg_text, mod, fasttlc_bin, siblings=siblings, base_check=base_rf)
        vcr = grade_arm_c_ref(tla_text, cfg_text, ref, mod, fasttlc_bin, siblings=siblings, base_check=base_rf, c_self_verdict=vcs)
        latencies_arm_a.append(va.wall_ms)
        latencies_arm_b.append(vb.wall_ms)
        latencies_c_self.append(vcs.wall_ms)
        latencies_c_ref.append(vcr.wall_ms)
        if (vcs.metrics.get("mutants_attempted") or 0) > 0:
            latencies_c_self_battery.append(vcs.wall_ms)
            latencies_c_ref_battery.append(vcr.wall_ms)
        gold_accepted_by_sid[sid] = {
            "arm_a": int(va.accepted),
            "arm_b": int(vb.accepted),
            "arm_c_self": int(vcs.accepted),
            "arm_c_ref": int(vcr.accepted),
        }

        pos_gold_rows.append({
            "spec_id": sid, "module": mod, "protocol_family": fam,
            "arm_a": int(va.accepted), "arm_b": int(vb.accepted),
            "arm_c_self": int(vcs.accepted), "arm_c_ref": int(vcr.accepted),
            "c_self_reasons": vcs.reject_reasons, "c_ref_reasons": vcr.reject_reasons,
            "arm_a_ms": va.wall_ms, "arm_b_ms": vb.wall_ms,
            "c_self_ms": vcs.wall_ms, "c_ref_ms": vcr.wall_ms,
        })

        # Positive 2: verified semantics-preserving refactors (exact state-count match)
        for r in generate_positive_refactors(tla_text, cfg_text, sid):
            rr = run_fasttlc(r.tla_text, r.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0, siblings=siblings)
            if rr.exit_code != 0 or rr.generated != base_rf.generated or rr.distinct != base_rf.distinct:
                continue
            rva = grade_arm_a(r.tla_text, r.cfg_text, mod, fasttlc_bin, siblings=siblings, base_check=rr)
            rvb = grade_arm_b(r.tla_text, r.cfg_text, mod, fasttlc_bin, siblings=siblings, base_check=rr)
            rvcs = grade_arm_c_self(r.tla_text, r.cfg_text, mod, fasttlc_bin, siblings=siblings, base_check=rr)
            rvcr = grade_arm_c_ref(r.tla_text, r.cfg_text, ref, mod, fasttlc_bin, siblings=siblings, base_check=rr, c_self_verdict=rvcs)
            pos_refactor_rows.append({
                "spec_id": sid, "module": mod, "protocol_family": fam, "refactor": r.operator_name,
                "arm_a": int(rva.accepted), "arm_b": int(rvb.accepted),
                "arm_c_self": int(rvcs.accepted), "arm_c_ref": int(rvcr.accepted),
                "c_self_reasons": rvcs.reject_reasons, "c_ref_reasons": rvcr.reject_reasons,
            })

        # Negative: strictly disjoint Pool 1 fault injection (M1..M6)
        faults = generate_pool1_faults(tla_text, cfg_text, sid, provenance="pool1_fault_injector")
        m6a_verified_emitted = False
        for flt in faults:
            unmasked_deadlock_rc: Optional[int] = None
            # R1: For ALL M6 deadlock-masking faults, verify with live fasttlc that the unmasked mutant
            # genuinely hits exit 11 (status == 'deadlock') under the gold cfg (deadlock checking ON)!
            if flt.fault_class == "M6":
                if flt.operator_name == "P1_M6_next_deadlock_masked_by_unchanged" and m6a_verified_emitted:
                    continue
                if not flt.unmasked_tla:
                    continue
                umr = run_fasttlc(flt.unmasked_tla, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0, siblings=siblings)
                if umr.exit_code != 11 or umr.status != "deadlock":
                    continue
                unmasked_deadlock_rc = umr.exit_code

            fr = run_fasttlc(flt.tla_text, flt.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=10.0, siblings=siblings)
            # Exclude syntactic accidents (parse/config/runtime crashes) from Pool 1 fault benchmark!
            if fr.crash_or_timeout:
                continue
            # For M6, also ensure the masking actually hid the deadlock (otherwise Arm A fails on liveness/invariant, not masking)
            if flt.fault_class == "M6" and flt.operator_name in ("P1_M6_deadlock_masked_by_unchanged", "P1_M6_next_deadlock_masked_by_unchanged"):
                if fr.exit_code == 11:
                    continue
                m6a_verified_emitted = True
            # For M1/M3, verify the mutation is a REAL semantic protocol bug (breaks property OR changes state space)
            if flt.fault_class in ("M1", "M3"):
                if fr.exit_code == 0 and fr.generated == base_rf.generated and fr.distinct == base_rf.distinct and flt.cfg_text == cfg_text:
                    continue

            fva = grade_arm_a(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, siblings=siblings, base_check=fr)
            fvb = grade_arm_b(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, siblings=siblings, base_check=fr)
            fvcs = grade_arm_c_self(flt.tla_text, flt.cfg_text, mod, fasttlc_bin, siblings=siblings, base_check=fr)
            fvcr = grade_arm_c_ref(flt.tla_text, flt.cfg_text, ref, mod, fasttlc_bin, siblings=siblings, base_check=fr, c_self_verdict=fvcs)
            latencies_arm_a.append(fva.wall_ms)
            latencies_arm_b.append(fvb.wall_ms)
            latencies_c_self.append(fvcs.wall_ms)
            latencies_c_ref.append(fvcr.wall_ms)
            if (fvcs.metrics.get("mutants_attempted") or 0) > 0:
                latencies_c_self_battery.append(fvcs.wall_ms)
                latencies_c_ref_battery.append(fvcr.wall_ms)

            row_rec: dict[str, Any] = {
                "spec_id": sid,
                "module": mod,
                "protocol_family": fam,
                "fault_class": flt.fault_class,
                "operator_name": flt.operator_name,
                "provenance": flt.provenance,
                "target_site": flt.target_site,
                "parent_gold_accepted": gold_accepted_by_sid[sid],
                "arm_a": int(fva.accepted),
                "arm_b": int(fvb.accepted),
                "arm_c_self": int(fvcs.accepted),
                "arm_c_ref": int(fvcr.accepted),
                "c_self_reasons": fvcs.reject_reasons,
                "c_ref_reasons": fvcr.reject_reasons,
                "arm_a_ms": fva.wall_ms,
                "arm_b_ms": fvb.wall_ms,
                "c_self_ms": fvcs.wall_ms,
                "c_ref_ms": fvcr.wall_ms,
                "c_self_battery_ran": (fvcs.metrics.get("mutants_attempted") or 0) > 0,
            }
            if unmasked_deadlock_rc is not None:
                row_rec["unmasked_deadlock_rc"] = unmasked_deadlock_rc
            neg_fault_rows.append(row_rec)

        print(f"  [pool1] {sid}_{mod} ({fam}): gold_ok=({vcs.accepted},{vcr.accepted}) faults_scored_total={len(neg_fault_rows)}", flush=True)

    # Aggregate FAR & per-class FAR
    def _rate(rows: list[dict[str, Any]], key: str) -> float:
        return round(sum(r[key] for r in rows) / max(len(rows), 1), 4)

    def _frr(rows: list[dict[str, Any]], key: str) -> float:
        return round(sum(1 - r[key] for r in rows) / max(len(rows), 1), 4)

    # Accepted-parent conditional FAR (B5: eliminates FRR confounding from rejected gold parents)
    acc_parent_c = [r for r in neg_fault_rows if r["parent_gold_accepted"]["arm_c_self"] == 1 and r["parent_gold_accepted"]["arm_c_ref"] == 1]
    per_class: dict[str, dict[str, Any]] = {}
    per_class_cond: dict[str, dict[str, Any]] = {}
    for fc in ("M1", "M2", "M3", "M4", "M5", "M6"):
        sub = [r for r in neg_fault_rows if r["fault_class"] == fc]
        per_class[fc] = {
            "n": len(sub),
            "far_arm_a": _rate(sub, "arm_a"),
            "far_arm_b": _rate(sub, "arm_b"),
            "far_arm_c_self": _rate(sub, "arm_c_self"),
            "far_arm_c_ref": _rate(sub, "arm_c_ref"),
        }
        sub_c = [r for r in acc_parent_c if r["fault_class"] == fc]
        per_class_cond[fc] = {
            "n": len(sub_c),
            "far_arm_a": _rate(sub_c, "arm_a"),
            "far_arm_b": _rate(sub_c, "arm_b"),
            "far_arm_c_self": _rate(sub_c, "arm_c_self"),
            "far_arm_c_ref": _rate(sub_c, "arm_c_ref"),
        }
    refactor_counts = dict(collections.Counter(r["refactor"] for r in pos_refactor_rows))

    # Paired significance tests on FAR reduction (note: lower FAR is better, so diff = arm_baseline - arm_c > 0)
    stats_out = {
        "far_reduction_c_self_vs_a": _family_bootstrap_diff_ci(neg_fault_rows, "arm_a", "arm_c_self"),
        "far_reduction_c_self_vs_b": _family_bootstrap_diff_ci(neg_fault_rows, "arm_b", "arm_c_self"),
        "far_reduction_c_ref_vs_a": _family_bootstrap_diff_ci(neg_fault_rows, "arm_a", "arm_c_ref"),
        "far_reduction_c_ref_vs_b": _family_bootstrap_diff_ci(neg_fault_rows, "arm_b", "arm_c_ref"),
        "mcnemar_c_self_vs_b_p": _mcnemar_exact_p(
            sum(1 for r in neg_fault_rows if r["arm_b"] == 1 and r["arm_c_self"] == 0),
            sum(1 for r in neg_fault_rows if r["arm_b"] == 0 and r["arm_c_self"] == 1),
        ),
        "mcnemar_c_ref_vs_b_p": _mcnemar_exact_p(
            sum(1 for r in neg_fault_rows if r["arm_b"] == 1 and r["arm_c_ref"] == 0),
            sum(1 for r in neg_fault_rows if r["arm_b"] == 0 and r["arm_c_ref"] == 1),
        ),
    }

    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "pool": "Pool 1: Controlled 6-Class Soundness Matrix (Held-Out Deterministic Families)",
        "summary": {
            "heldout_gold_specs_evaluated": len(pos_gold_rows),
            "heldout_refactors_evaluated": len(pos_refactor_rows),
            "refactor_counts_by_type": refactor_counts,
            "heldout_faults_evaluated": len(neg_fault_rows),
            "heldout_faults_accepted_parent_subset": len(acc_parent_c),
            "skipped_slow_specs": skipped_slow,
            "aggregate_far": {
                "arm_a": _rate(neg_fault_rows, "arm_a"),
                "arm_b": _rate(neg_fault_rows, "arm_b"),
                "arm_c_self": _rate(neg_fault_rows, "arm_c_self"),
                "arm_c_ref": _rate(neg_fault_rows, "arm_c_ref"),
            },
            "aggregate_far_accepted_parent_conditional": {
                "arm_a": _rate(acc_parent_c, "arm_a"),
                "arm_b": _rate(acc_parent_c, "arm_b"),
                "arm_c_self": _rate(acc_parent_c, "arm_c_self"),
                "arm_c_ref": _rate(acc_parent_c, "arm_c_ref"),
            },
            "gold_frr": {
                "arm_a": _frr(pos_gold_rows, "arm_a"),
                "arm_b": _frr(pos_gold_rows, "arm_b"),
                "arm_c_self": _frr(pos_gold_rows, "arm_c_self"),
                "arm_c_ref": _frr(pos_gold_rows, "arm_c_ref"),
            },
            "refactor_frr": {
                "arm_a": _frr(pos_refactor_rows, "arm_a"),
                "arm_b": _frr(pos_refactor_rows, "arm_b"),
                "arm_c_self": _frr(pos_refactor_rows, "arm_c_self"),
                "arm_c_ref": _frr(pos_refactor_rows, "arm_c_ref"),
            },
            "median_wall_ms": {
                "arm_a": round(statistics.median(latencies_arm_a), 2) if latencies_arm_a else 0.0,
                "arm_b": round(statistics.median(latencies_arm_b), 2) if latencies_arm_b else 0.0,
                "arm_c_self": round(statistics.median(latencies_c_self), 2) if latencies_c_self else 0.0,
                "arm_c_ref": round(statistics.median(latencies_c_ref), 2) if latencies_c_ref else 0.0,
            },
            "median_wall_ms_battery_executed": {
                "n_battery_runs": len(latencies_c_self_battery),
                "arm_c_self": round(statistics.median(latencies_c_self_battery), 2) if latencies_c_self_battery else 0.0,
                "arm_c_ref": round(statistics.median(latencies_c_ref_battery), 2) if latencies_c_ref_battery else 0.0,
            },
        },
        "per_class_far": per_class,
        "per_class_far_accepted_parent_conditional": per_class_cond,
        "paired_statistics": stats_out,
        "positive_gold_rows": pos_gold_rows,
        "positive_refactor_rows": pos_refactor_rows,
        "negative_fault_rows": neg_fault_rows,
    }
    out_p = results_dir / "stage1_pool1_soundness_matrix.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[stage1] Wrote {out_p}", flush=True)
    print(json.dumps(report["summary"], indent=2), flush=True)
    print(json.dumps(per_class, indent=2), flush=True)
    return report


# =============================================================================
# POOL 2: Real $0 Public Cached LLM Corpus (EricSpencer00/chattla-rft-corpora-v2)
# =============================================================================

def _download_if_missing(url: str, dst: Path) -> Path:
    if not dst.exists() or dst.stat().st_size == 0:
        dst.parent.mkdir(parents=True, exist_ok=True)
        req = urllib.request.Request(url, headers={"User-Agent": "rt05-stage1/1.0"})
        with urllib.request.urlopen(req, timeout=60) as r, open(dst, "wb") as f:
            f.write(r.read())
    return dst


def run_pool2(
    cache_dir: Path,
    results_dir: Path,
    fasttlc_bin: str,
    max_w4_sample: int = 200,
) -> dict[str, Any]:
    print("[stage1] === Running Pool 2 (chattla-rft-corpora-v2 prove-TLA Survivors Audit) ===", flush=True)
    w2_path = _download_if_missing(
        "https://huggingface.co/datasets/EricSpencer00/chattla-rft-corpora-v2/resolve/main/data/w2_survivors.jsonl",
        cache_dir / "w2_survivors.jsonl",
    )
    w4_path = _download_if_missing(
        "https://huggingface.co/datasets/EricSpencer00/chattla-rft-corpora-v2/resolve/main/data/w4_survivors_snapshot_20260719.jsonl",
        cache_dir / "w4_survivors_snapshot_20260719.jsonl",
    )

    w2_rows = [json.loads(l) for l in w2_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    w4_all = [json.loads(l) for l in w4_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    print(f"  [pool2] w2 sample keys: {sorted(w2_rows[0].keys()) if w2_rows else []}", flush=True)
    print(f"  [pool2] w4 sample keys: {sorted(w4_all[0].keys()) if w4_all else []}", flush=True)

    # Stratified sample across unique seed_key / source in w4 (deterministic seed 202607)
    rng = random.Random(202607)
    by_seed: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for r in w4_all:
        sk = str(r.get("seed_key") or r.get("module") or "unknown").split("::")[0]
        by_seed[sk].append(r)
    w4_sample: list[dict[str, Any]] = []
    seed_keys = sorted(by_seed.keys())
    rng.shuffle(seed_keys)
    # Round-robin across seeds until max_w4_sample reached
    idx_map = {k: 0 for k in seed_keys}
    while len(w4_sample) < min(max_w4_sample, len(w4_all)):
        progressed = False
        for k in seed_keys:
            if idx_map[k] < len(by_seed[k]):
                w4_sample.append(by_seed[k][idx_map[k]])
                idx_map[k] += 1
                progressed = True
                if len(w4_sample) >= max_w4_sample:
                    break
        if not progressed:
            break

    corpus = [("w2", r) for r in w2_rows] + [("w4", r) for r in w4_sample]
    print(f"  [pool2] Loaded {len(w2_rows)} w2 + {len(w4_sample)} stratified w4 = {len(corpus)} prove-TLA survivors", flush=True)

    scored: list[dict[str, Any]] = []
    reason_counts: collections.Counter = collections.Counter()
    by_mut_ev: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
    flagged_escapes: list[dict[str, Any]] = []
    latencies_a: list[float] = []
    latencies_b: list[float] = []
    latencies: list[float] = []

    for idx, (subset, row) in enumerate(corpus):
        tla = row.get("spec_text") or row.get("tla_text") or row.get("tla") or row.get("spec") or ""
        cfg = row.get("cfg_text") or row.get("cfg") or row.get("config_text") or ""
        if idx == 0 and (not tla.strip() or not cfg.strip()):
            raise RuntimeError(f"Pool 2 schema mismatch on row 0! Available keys: {sorted(row.keys())}")
        mod = row.get("module") or parse_module_name(tla) or f"Row{idx}"
        mut_ev = str(row.get("mutation_evidence", "unknown"))

        base = run_fasttlc(tla, cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=15.0)
        va = grade_arm_a(tla, cfg, mod, fasttlc_bin, base_check=base)
        vb = grade_arm_b(tla, cfg, mod, fasttlc_bin, base_check=base)
        vcs = grade_arm_c_self(tla, cfg, mod, fasttlc_bin, mut_timeout_s=5.0, base_check=base)
        latencies_a.append(va.wall_ms)
        latencies_b.append(vb.wall_ms)
        latencies.append(vcs.wall_ms)

        by_mut_ev[mut_ev]["total"] += 1
        by_mut_ev[mut_ev]["arm_a_pass"] += int(va.accepted)
        by_mut_ev[mut_ev]["arm_b_pass"] += int(vb.accepted)
        by_mut_ev[mut_ev]["arm_c_self_pass"] += int(vcs.accepted)
        for rr in vcs.reject_reasons:
            reason_counts[rr.split(":")[0]] += 1

        rec = {
            "row_idx": idx,
            "subset": subset,
            "seed_key": row.get("seed_key"),
            "module": mod,
            "upstream_mutation_evidence": mut_ev,
            "upstream_distinct_states": row.get("distinct_states"),
            "upstream_property_invariant": row.get("property_invariant"),
            "arm_a": int(va.accepted),
            "arm_b": int(vb.accepted),
            "arm_c_self": int(vcs.accepted),
            "c_self_reasons": vcs.reject_reasons,
            "c_self_metrics": vcs.metrics,
            "arm_a_ms": va.wall_ms,
            "arm_b_ms": vb.wall_ms,
            "c_self_ms": vcs.wall_ms,
        }
        scored.append(rec)

        if va.accepted and (not vcs.accepted):
            flagged_escapes.append({
                "row_idx": idx,
                "subset": subset,
                "seed_key": row.get("seed_key"),
                "module": mod,
                "nl_prompt": row.get("nl", ""),
                "tla_text": tla,
                "cfg_text": cfg,
                # Keep our reasons separate so blind audit export can strip them cleanly
                "_internal_c_self_reasons": vcs.reject_reasons,
                "_upstream_mutation_evidence": mut_ev,
            })

        if (idx + 1) % 50 == 0:
            print(f"  [pool2] progress {idx+1}/{len(corpus)}: arm_a={sum(x['arm_a'] for x in scored)}, arm_c_self={sum(x['arm_c_self'] for x in scored)}, escapes={len(flagged_escapes)}", flush=True)

    # Deduplicate escapes by (sha256(tla_text), sha256(cfg_text)) before blind export (B4)
    dedup_escapes: list[dict[str, Any]] = []
    seen_hashes: set[tuple[str, str]] = set()
    for e in flagged_escapes:
        hk = (
            hashlib.sha256(e["tla_text"].encode("utf-8")).hexdigest(),
            hashlib.sha256(e["cfg_text"].encode("utf-8")).hexdigest(),
        )
        if hk not in seen_hashes:
            seen_hashes.add(hk)
            dedup_escapes.append(e)

    rng_b = random.Random(20260719)
    sample_escapes = list(dedup_escapes)
    rng_b.shuffle(sample_escapes)
    blind_bundle = [
        {
            "case_id": f"pool2_esc_{i:02d}",
            "row_idx": e["row_idx"],
            "subset": e["subset"],
            "module": e["module"],
            "nl_prompt": e["nl_prompt"],
            "tla_text": e["tla_text"],
            "cfg_text": e["cfg_text"],
        }
        for i, e in enumerate(sample_escapes[:30])
    ]
    blind_key = [
        {
            "case_id": f"pool2_esc_{i:02d}",
            "row_idx": e["row_idx"],
            "c_self_reasons": e["_internal_c_self_reasons"],
            "upstream_mutation_evidence": e["_upstream_mutation_evidence"],
        }
        for i, e in enumerate(sample_escapes[:30])
    ]
    # Preserve existing audited blind sample/key if already audited so verdict SHA-256 stays valid
    if not (results_dir / "pool2_blind_audit_verdict.json").exists():
        (results_dir / "pool2_blind_audit_sample.json").write_text(json.dumps(blind_bundle, indent=2), encoding="utf-8")
        (results_dir / "pool2_blind_audit_key.json").write_text(json.dumps(blind_key, indent=2), encoding="utf-8")

    arm_a_pass = sum(x["arm_a"] for x in scored)
    arm_b_pass = sum(x["arm_b"] for x in scored)
    arm_c_pass = sum(x["arm_c_self"] for x in scored)
    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "pool": "Pool 2: EricSpencer00/chattla-rft-corpora-v2 (prove-TLA Survivors, Reference-Free Audit)",
        "summary": {
            "total_evaluated": len(scored),
            "w2_count": len(w2_rows),
            "w4_stratified_count": len(w4_sample),
            "arm_a_accepted": arm_a_pass,
            "arm_b_accepted": arm_b_pass,
            "arm_c_self_accepted": arm_c_pass,
            "arm_a_accepted_but_c_self_rejected": len(flagged_escapes),
            "unique_dedup_escapes": len(dedup_escapes),
            "escape_fraction_among_arm_a_accepted": round(len(flagged_escapes) / max(arm_a_pass, 1), 4),
            "blind_audit_exported_cases": len(blind_bundle),
            "median_arm_a_ms": round(statistics.median(latencies_a), 2) if latencies_a else 0.0,
            "median_arm_b_ms": round(statistics.median(latencies_b), 2) if latencies_b else 0.0,
            "median_c_self_ms": round(statistics.median(latencies), 2) if latencies else 0.0,
            "reject_reason_counts": dict(reason_counts),
            "by_upstream_mutation_evidence": {k: dict(v) for k, v in by_mut_ev.items()},
        },
        "rows": scored,
    }
    out_p = results_dir / "stage1_pool2_cached_corpus.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[stage1] Wrote {out_p} (escapes={len(flagged_escapes)}/{arm_a_pass})", flush=True)
    return report


# =============================================================================
# POOL 3: Frozen Multi-Sample Open-Weight vLLM Generations + Best-of-K Lift
# =============================================================================

def _extract_tla_module_from_completion(text: str) -> str:
    """Extract outer TLA+ module cleanly without truncating at inner `====` banners or nested modules.

    Matches from the first line-anchored `---- MODULE` header through the FINAL line-anchored
    `^={4,}$` terminator line (fixing B2 non-greedy truncation).
    """
    if not text:
        return ""
    # Strip <think>...</think> if present
    cleaned = re.sub(r"<think>.*?</think>", "", text, flags=re.S).strip()
    # Prefer fenced code block containing `MODULE` (supports 3+ backticks)
    fences = re.findall(r"`{3,}(?:tla|tlaplus|tla\+)?\s*\n(.*?)`{3,}", cleaned, flags=re.S | re.I)
    for blk in fences:
        if re.search(r"^\s*-{4,}\s*MODULE\b", blk, flags=re.M):
            cleaned = blk.strip()
            break
    # Anchor start at first `---- MODULE` line and end at the FINAL standalone `====` line
    start_m = re.search(r"^[ \t]*-{4,}\s*MODULE\b", cleaned, flags=re.M)
    if start_m:
        sub = cleaned[start_m.start() :]
        end_matches = list(re.finditer(r"^[ \t]*={4,}[ \t]*$", sub, flags=re.M))
        if end_matches:
            return sub[: end_matches[-1].end()].strip() + "\n"
        return sub.strip() + "\n"
    return cleaned.strip() + "\n"


def _build_config_aware_prompt(desc: str, mod: str, cfg_text: str, variables: list[str]) -> str:
    vars_str = ", ".join(variables) if variables else "(infer from description)"
    return (
        "You are an expert TLA+ formal specification engineer.\n"
        "Write a complete, syntactically valid, model-checkable TLA+ specification that implements "
        "the system described below and matches the exact model-checking configuration provided.\n\n"
        f"Required module name: {mod}\n"
        f"Required state variables: {vars_str}\n"
        f"Exact TLC configuration file ({mod}.cfg):\n"
        "```\n"
        f"{cfg_text.strip()}\n"
        "```\n\n"
        f"System description:\n{desc.strip()}\n\n"
        "Requirements:\n"
        "1. Output ONLY the complete TLA+ module from `---- MODULE ... ----` to `====`.\n"
        "2. Define every CONSTANT, VARIABLE, Init/Next/Spec, INVARIANT, and PROPERTY referenced by the configuration.\n"
        "3. Write valid TLA+ syntax only: declare `CONSTANTS` by name without `= value` assignments (assignments belong in the `.cfg` file), do NOT put `SPECIFICATION`/`INVARIANT`/`PROPERTY` directives inside the `.tla` body, use `/\\` and `\\/` (never `AND`/`OR`), `|->` for functions, `Cardinality(S)` (never `|S|`), and include needed `EXTENDS` modules (such as `Naturals`, `Integers`, `Sequences`, `FiniteSets`, `TLC`).\n"
    )


def run_pool3(
    bench_root: Path,
    splits: dict[str, Any],
    cold_audit: dict[str, Any],
    results_dir: Path,
    fasttlc_bin: str,
    bundled_lib_dir: Optional[Path],
    model_id: str,
    k_samples: int = 8,
    max_tokens: int = 2048,
    temperature: float = 0.7,
    skip_generation: bool = False,
    backend: str = "auto",
    max_model_len: Optional[int] = None,
) -> dict[str, Any]:
    print(f"[stage1] === Running Pool 3 (Frozen K={k_samples} Open-Weight Best-of-K on Held-Out Families) ===", flush=True)
    resolver = ModuleResolver(bench_root=bench_root, bundled_lib_dir=bundled_lib_dir)
    gold_dir = bench_root / "specs" / "gold"
    manifest_by_id = {}
    with open(bench_root / "manifest.jsonl", encoding="utf-8") as f:
        for ln in f:
            if ln.strip():
                r = json.loads(ln)
                manifest_by_id[int(r["spec_id"])] = r

    spec_by_id = {s["spec_id"]: s for s in splits["specs"]}
    heldout_runnable = cold_audit["parity_summary"]["runnable_multistate_ids"]["stage1_heldout_eval_only"]

    target_specs: list[dict[str, Any]] = []
    for sid in heldout_runnable:
        s = spec_by_id[sid]
        if not s["has_named_property"]:
            continue
        mod = s["module"]
        tla_text = (gold_dir / s["tla_file"]).read_text(encoding="utf-8", errors="replace")
        cfg_text = (gold_dir / s["cfg_file"]).read_text(encoding="utf-8", errors="replace")
        siblings, _ = resolver.resolve_siblings(tla_text, mod, source_repo=s["source_repo"], source_path=s["source_path"])
        base_rf = run_fasttlc(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=30.0, siblings=siblings)
        if base_rf.wall_ms > 4000.0 or base_rf.exit_code != 0:
            continue
        desc = manifest_by_id[sid].get("desc_declarative_claude") or manifest_by_id[sid].get("desc_declarative_gpt") or ""
        variables = extract_variables(tla_text)
        target_specs.append({
            "spec_id": sid,
            "module": mod,
            "protocol_family": s["protocol_family"],
            "source_repo": s["source_repo"],
            "source_path": s["source_path"],
            "tla_text": tla_text,
            "cfg_text": cfg_text,
            "variables": variables,
            "desc": desc,
            "siblings": siblings,
            "prompt": _build_config_aware_prompt(desc, mod, cfg_text, variables),
        })

    gen_jsonl = results_dir / "stage1_pool3_frozen_generations.jsonl"
    frozen_by_sid: dict[int, list[dict[str, Any]]] = {}

    if skip_generation and gen_jsonl.exists():
        print(f"  [pool3] Loading existing frozen generations from {gen_jsonl}", flush=True)
        for ln in gen_jsonl.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                rec = json.loads(ln)
                frozen_by_sid.setdefault(int(rec["spec_id"]), []).append(rec)
    else:
        import torch
        if not torch.cuda.is_available():
            raise RuntimeError("DISQUALIFIED_SILICON: Pool 3 open-weight generation requires live CUDA GPU (fail-closed).")
        gpu_name = torch.cuda.get_device_name(0)
        cc_major, cc_minor = torch.cuda.get_device_capability(0)
        auto_dtype = "bfloat16" if cc_major >= 8 else "half"

        use_vllm = False
        if backend == "vllm":
            use_vllm = True
        elif backend == "auto":
            try:
                import vllm  # noqa: F401
                use_vllm = True
            except ImportError:
                use_vllm = False

        if use_vllm:
            print(f"  [pool3] Live GPU: {gpu_name} (SM {cc_major}.{cc_minor}, dtype={auto_dtype}, backend=vllm); loading {model_id} for {len(target_specs)} held-out specs x K={k_samples}...", flush=True)
            from vllm import LLM, SamplingParams

            eff_max_len = max_model_len or (8192 if cc_major >= 8 else (4096 if "14b" in model_id.lower() else 6144))
            llm_kwargs: dict[str, Any] = {
                "model": model_id,
                "dtype": auto_dtype,
                "max_model_len": eff_max_len,
                "gpu_memory_utilization": 0.90,
                "trust_remote_code": True,
            }
            if "awq" in model_id.lower():
                llm_kwargs["quantization"] = "awq"
                llm_kwargs["dtype"] = "half"
                if cc_major < 8 and "14b" in model_id.lower():
                    llm_kwargs["enforce_eager"] = True
            llm = LLM(**llm_kwargs)
            tok = llm.get_tokenizer()

            chat_prompts = []
            for ts in target_specs:
                msgs = [{"role": "user", "content": ts["prompt"]}]
                try:
                    p_str = tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True, enable_thinking=False)
                except TypeError:
                    p_str = tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True)
                chat_prompts.append(p_str)

            # Unmeasured warmup batch (2 prompts) per runbook to absorb Triton JIT compilation
            _ = llm.generate(chat_prompts[:2], SamplingParams(n=1, temperature=0.0, max_tokens=32))

            sp = SamplingParams(n=k_samples, temperature=temperature, top_p=0.95, max_tokens=max_tokens, seed=42)
            outputs = llm.generate(chat_prompts, sp)

            with open(gen_jsonl, "w", encoding="utf-8") as gf:
                for ts, out in zip(target_specs, outputs):
                    sid = ts["spec_id"]
                    frozen_by_sid[sid] = []
                    for k_idx, cand in enumerate(out.outputs):
                        rec = {
                            "spec_id": sid,
                            "module": ts["module"],
                            "protocol_family": ts["protocol_family"],
                            "k_idx": k_idx,
                            "model_id": model_id,
                            "gpu_name": gpu_name,
                            "backend": "vllm",
                            "finish_reason": cand.finish_reason,
                            "completion_tokens": len(cand.token_ids),
                            "raw_text": cand.text,
                            "extracted_tla": _extract_tla_module_from_completion(cand.text),
                        }
                        frozen_by_sid[sid].append(rec)
                        gf.write(json.dumps(rec) + "\n")
            del llm
            torch.cuda.empty_cache()
        else:
            from transformers import AutoModelForCausalLM, AutoTokenizer, BitsAndBytesConfig
            compute_dt = torch.bfloat16 if cc_major >= 8 else torch.float16
            print(f"  [pool3] Live GPU: {gpu_name} (SM {cc_major}.{cc_minor}, compute={compute_dt}, backend=transformers_nf4); loading {model_id} for {len(target_specs)} held-out specs x K={k_samples}...", flush=True)
            bnb_cfg = BitsAndBytesConfig(
                load_in_4bit=True,
                bnb_4bit_quant_type="nf4",
                bnb_4bit_compute_dtype=compute_dt,
                bnb_4bit_use_double_quant=True,
            )
            tok = AutoTokenizer.from_pretrained(model_id, trust_remote_code=True)
            if tok.pad_token_id is None:
                tok.pad_token_id = tok.eos_token_id
            model = AutoModelForCausalLM.from_pretrained(
                model_id,
                quantization_config=bnb_cfg,
                device_map="auto",
                trust_remote_code=True,
            )
            model.eval()
            torch.manual_seed(42)
            torch.cuda.manual_seed_all(42)

            # Unmeasured warmup (1 tiny forward+generate)
            if target_specs:
                w_in = tok("---- MODULE Warmup ----\n", return_tensors="pt").to(model.device)
                with torch.inference_mode():
                    _ = model.generate(**w_in, max_new_tokens=16, do_sample=False, pad_token_id=tok.pad_token_id)

            # Determine safe micro-batch size for K samples based on VRAM
            vram_gb = torch.cuda.get_device_properties(0).total_memory / (1024 ** 3)
            micro_k = k_samples if (vram_gb >= 20 or "7b" in model_id.lower() or "3b" in model_id.lower()) else min(k_samples, 4)

            with open(gen_jsonl, "w", encoding="utf-8") as gf:
                for t_idx, ts in enumerate(target_specs):
                    sid = ts["spec_id"]
                    frozen_by_sid[sid] = []
                    msgs = [{"role": "user", "content": ts["prompt"]}]
                    try:
                        p_str = tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True, enable_thinking=False)
                    except TypeError:
                        p_str = tok.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True)
                    enc = tok(p_str, return_tensors="pt", truncation=True, max_length=4096).to(model.device)
                    in_len = enc["input_ids"].shape[1]

                    k_produced = 0
                    while k_produced < k_samples:
                        cur_k = min(micro_k, k_samples - k_produced)
                        with torch.inference_mode():
                            gen_out = model.generate(
                                **enc,
                                max_new_tokens=max_tokens,
                                do_sample=True,
                                temperature=temperature,
                                top_p=0.95,
                                num_return_sequences=cur_k,
                                pad_token_id=tok.pad_token_id,
                                eos_token_id=tok.eos_token_id,
                            )
                        for j in range(cur_k):
                            toks = gen_out[j][in_len:]
                            # Trim trailing pad/eos tokens for clean token count
                            non_pad = toks[toks != tok.pad_token_id]
                            comp_len = int(non_pad.shape[0])
                            hit_eos = bool(tok.eos_token_id is not None and (toks == tok.eos_token_id).any().item())
                            finish_reason = "stop" if (hit_eos or comp_len < max_tokens) else "length"
                            raw_txt = tok.decode(toks, skip_special_tokens=True)
                            rec = {
                                "spec_id": sid,
                                "module": ts["module"],
                                "protocol_family": ts["protocol_family"],
                                "k_idx": k_produced + j,
                                "model_id": model_id,
                                "gpu_name": gpu_name,
                                "backend": "transformers_nf4",
                                "finish_reason": finish_reason,
                                "completion_tokens": comp_len,
                                "raw_text": raw_txt,
                                "extracted_tla": _extract_tla_module_from_completion(raw_txt),
                            }
                            frozen_by_sid[sid].append(rec)
                            gf.write(json.dumps(rec) + "\n")
                        gf.flush()
                        k_produced += cur_k
                        del gen_out
                        torch.cuda.empty_cache()
                    print(f"  [pool3][gen {t_idx+1}/{len(target_specs)}] {sid}_{ts['module']}: generated K={k_samples} (avg_toks={sum(x['completion_tokens'] for x in frozen_by_sid[sid])//max(k_samples,1)})", flush=True)
            del model
            torch.cuda.empty_cache()
        print(f"  [pool3] Saved {sum(len(v) for v in frozen_by_sid.values())} frozen generations to {gen_jsonl}", flush=True)

    # Score all frozen candidates with Arm A, Arm B, Arm C-self, Arm C-ref AND disjoint Hidden Evaluation Oracle
    spec_results: list[dict[str, Any]] = []
    error_classes: collections.Counter = collections.Counter()
    lat_c_self: list[float] = []
    lat_c_ref: list[float] = []

    for ts in target_specs:
        sid = ts["spec_id"]
        mod = ts["module"]
        fam = ts["protocol_family"]
        cands = frozen_by_sid.get(sid, [])
        if not cands:
            continue

        ref = build_reference_bundle(
            ts["tla_text"], ts["cfg_text"], mod, fasttlc_bin=fasttlc_bin,
            num_traces=16, trace_depth=12, seed=1337, siblings=ts["siblings"],
        )
        oracle = build_hidden_oracle_bundle(
            ts["tla_text"], ts["cfg_text"], sid, mod, fasttlc_bin=fasttlc_bin,
            num_traces=24, trace_depth=20, seed=99991, siblings=ts["siblings"],
        )

        cand_scored: list[dict[str, Any]] = []
        for c in cands:
            if c.get("finish_reason") == "length":
                error_classes["truncated_max_tokens"] += 1
            cand_tla = c["extracted_tla"]
            # Grade against the spec's reference cfg (configuration-aware mode)
            base = run_fasttlc(cand_tla, ts["cfg_text"], mod, fasttlc_bin=fasttlc_bin, timeout_s=15.0, siblings=ts["siblings"])
            error_classes[f"fasttlc_{base.status}"] += 1

            va = grade_arm_a(cand_tla, ts["cfg_text"], mod, fasttlc_bin, siblings=ts["siblings"], base_check=base)
            vb = grade_arm_b(cand_tla, ts["cfg_text"], mod, fasttlc_bin, siblings=ts["siblings"], base_check=base)
            vcs = grade_arm_c_self(cand_tla, ts["cfg_text"], mod, fasttlc_bin, mut_timeout_s=5.0, siblings=ts["siblings"], base_check=base)
            vcr = grade_arm_c_ref(cand_tla, ts["cfg_text"], ref, mod, fasttlc_bin, mut_timeout_s=5.0, siblings=ts["siblings"], base_check=base, c_self_verdict=vcs)
            vhid = evaluate_hidden_oracle(cand_tla, ts["cfg_text"], oracle, fasttlc_bin=fasttlc_bin, timeout_s=15.0)

            lat_c_self.append(vcs.wall_ms)
            lat_c_ref.append(vcr.wall_ms)

            cand_scored.append({
                "k_idx": c["k_idx"],
                "finish_reason": c.get("finish_reason"),
                "base_status": base.status,
                "base_distinct": base.distinct,
                "arm_a": {"accepted": va.accepted, "score": va.score},
                "arm_b": {"accepted": vb.accepted, "score": vb.score},
                "arm_c_self": {"accepted": vcs.accepted, "score": vcs.score, "reasons": vcs.reject_reasons},
                "arm_c_ref": {"accepted": vcr.accepted, "score": vcr.score, "reasons": vcr.reject_reasons},
                "hidden_oracle": {"accepted": vhid.accepted, "reasons": vhid.reject_reasons},
            })

        # Best-of-K selection: exact expected hidden-oracle pass rate when picking uniformly among
        # top-scoring accepted candidates (if an arm accepts >=1 candidate; else 0.0)
        def _expected_best_of_k(arm_key: str) -> float:
            acc = [x for x in cand_scored if x[arm_key]["accepted"]]
            if not acc:
                return 0.0
            max_sc = max(x[arm_key]["score"] for x in acc)
            top = [x for x in acc if x[arm_key]["score"] >= max_sc - 1e-9]
            return sum(1.0 for x in top if x["hidden_oracle"]["accepted"]) / len(top)

        any_hidden_pass = int(any(x["hidden_oracle"]["accepted"] for x in cand_scored))
        any_arm_a_pass = int(any(x["arm_a"]["accepted"] for x in cand_scored))
        spec_results.append({
            "spec_id": sid,
            "module": mod,
            "protocol_family": fam,
            "k": len(cand_scored),
            "oracle_pass_at_k": any_hidden_pass,
            "arm_a_pass_at_k": any_arm_a_pass,
            "sel_arm_a": round(_expected_best_of_k("arm_a"), 4),
            "sel_arm_b": round(_expected_best_of_k("arm_b"), 4),
            "sel_arm_c_self": round(_expected_best_of_k("arm_c_self"), 4),
            "sel_arm_c_ref": round(_expected_best_of_k("arm_c_ref"), 4),
            "candidates": cand_scored,
        })
        print(
            f"  [pool3] {sid}_{mod}: pass@K_oracle={any_hidden_pass} A={spec_results[-1]['sel_arm_a']:.2f} "
            f"B={spec_results[-1]['sel_arm_b']:.2f} C-self={spec_results[-1]['sel_arm_c_self']:.2f} C-ref={spec_results[-1]['sel_arm_c_ref']:.2f}",
            flush=True,
        )

    # Also compute conditional selection accuracy over specs where Arm A accepted >=1 candidate (the selection-relevant subset!)
    sel_subset = [r for r in spec_results if r["arm_a_pass_at_k"] == 1]

    def _mean(rows: list[dict[str, Any]], k: str) -> float:
        return round(sum(r[k] for r in rows) / max(len(rows), 1), 4)

    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "pool": "Pool 3: Frozen Multi-Sample Open-Weight Best-of-K Selection (Held-Out Families)",
        "model_id": model_id,
        "k_samples": k_samples,
        "summary": {
            "heldout_specs_evaluated": len(spec_results),
            "oracle_pass_at_k_rate": _mean(spec_results, "oracle_pass_at_k"),
            "arm_a_pass_at_k_rate": _mean(spec_results, "arm_a_pass_at_k"),
            "best_of_k_all_specs": {
                "arm_a": _mean(spec_results, "sel_arm_a"),
                "arm_b": _mean(spec_results, "sel_arm_b"),
                "arm_c_self": _mean(spec_results, "sel_arm_c_self"),
                "arm_c_ref": _mean(spec_results, "sel_arm_c_ref"),
            },
            "best_of_k_given_arm_a_pass_subset": {
                "n_specs": len(sel_subset),
                "arm_a": _mean(sel_subset, "sel_arm_a"),
                "arm_b": _mean(sel_subset, "sel_arm_b"),
                "arm_c_self": _mean(sel_subset, "sel_arm_c_self"),
                "arm_c_ref": _mean(sel_subset, "sel_arm_c_ref"),
            },
            "error_classes": dict(error_classes),
            "median_wall_ms": {
                "arm_c_self": round(statistics.median(lat_c_self), 2) if lat_c_self else 0.0,
                "arm_c_ref": round(statistics.median(lat_c_ref), 2) if lat_c_ref else 0.0,
            },
        },
        "paired_statistics_all_specs": {
            "c_self_vs_a": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_self", "sel_arm_a"),
            "c_self_vs_b": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_self", "sel_arm_b"),
            "c_ref_vs_a": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_ref", "sel_arm_a"),
            "c_ref_vs_b": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_ref", "sel_arm_b"),
        },
        "paired_statistics_arm_a_pass_subset": {
            "c_self_vs_a": _family_bootstrap_diff_ci(sel_subset, "sel_arm_c_self", "sel_arm_a"),
            "c_self_vs_b": _family_bootstrap_diff_ci(sel_subset, "sel_arm_c_self", "sel_arm_b"),
            "c_ref_vs_a": _family_bootstrap_diff_ci(sel_subset, "sel_arm_c_ref", "sel_arm_a"),
            "c_ref_vs_b": _family_bootstrap_diff_ci(sel_subset, "sel_arm_c_ref", "sel_arm_b"),
        },
        "spec_results": spec_results,
    }
    out_p = results_dir / "stage1_pool3_selection_lift.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[stage1] Wrote {out_p}", flush=True)
    print(json.dumps(report["summary"], indent=2), flush=True)
    return report


def evaluate_stage1_kill_switches(p1: dict[str, Any], p2: dict[str, Any], p3: dict[str, Any]) -> dict[str, Any]:
    s1 = p1["summary"]
    pc = p1["per_class_far"]
    st1 = p1["paired_statistics"]
    st3 = p3["paired_statistics_all_specs"]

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
    g2_c_ref = all(pc[c]["far_arm_c_ref"] <= 0.10 for c in ("M1", "M2", "M3", "M4", "M5", "M6") if pc[c]["n"] > 0)
    g2_c_self = all(pc[c]["far_arm_c_self"] <= 0.10 for c in ("M1", "M4", "M5", "M6") if pc[c]["n"] > 0)
    g3 = (
        s1["gold_frr"]["arm_c_self"] <= 0.02
        and s1["gold_frr"]["arm_c_ref"] <= 0.02
        and s1["refactor_frr"]["arm_c_self"] <= 0.05
        and s1["refactor_frr"]["arm_c_ref"] <= 0.05
    )
    g5_c_self = (
        st3["c_self_vs_a"]["diff"] >= 0.08
        and st3["c_self_vs_b"]["diff"] >= 0.04
        and st3["c_self_vs_b"]["ci95_lo"] > 0.0
    )
    g5_c_ref = (
        st3["c_ref_vs_a"]["diff"] >= 0.12
        and st3["c_ref_vs_b"]["diff"] >= 0.06
        and st3["c_ref_vs_b"]["ci95_lo"] > 0.0
    )
    g6 = (
        s1["median_wall_ms"]["arm_c_self"] <= 250.0
        and s1["median_wall_ms"]["arm_c_ref"] <= 250.0
    )
    return {
        "S1_G1_aggregate_far": {"c_self_pass": g1_c_self, "c_ref_pass": g1_c_ref, "pass": g1_c_self and g1_c_ref},
        "S1_G2_per_class_far": {"c_self_core_pass": g2_c_self, "c_ref_all6_pass": g2_c_ref, "pass": g2_c_self and g2_c_ref},
        "S1_G3_frr": {"pass": g3},
        "S1_G4_real_corpus_precision": {"status": "PENDING_BLIND_CROSS_FAMILY_AUDIT", "exported_cases": p2["summary"]["blind_audit_exported_cases"]},
        "S1_G5_best_of_k_lift": {"c_self_pass": g5_c_self, "c_ref_pass": g5_c_ref, "pass": g5_c_self and g5_c_ref},
        "S1_G6_verifier_speed": {"pass": g6, "median_c_self_ms": s1["median_wall_ms"]["arm_c_self"], "median_c_ref_ms": s1["median_wall_ms"]["arm_c_ref"]},
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bench-root", type=Path, required=True)
    ap.add_argument("--splits", type=Path, default=EXP_DIR / "splits" / "protocol_families.json")
    ap.add_argument("--cold-audit", type=Path, default=EXP_DIR / "results" / "cold_instrument_audit.json")
    ap.add_argument("--results-dir", type=Path, default=EXP_DIR / "results")
    ap.add_argument("--cache-dir", type=Path, default=Path("/tmp/rt05_cache"))
    ap.add_argument("--fasttlc-bin", default="fasttlc")
    ap.add_argument("--bundled-lib-dir", type=Path, default=None)
    ap.add_argument("--model-id", default="Qwen/Qwen2.5-Coder-7B-Instruct")
    ap.add_argument("--k-samples", type=int, default=8)
    ap.add_argument("--max-tokens", type=int, default=2048)
    ap.add_argument("--max-model-len", type=int, default=None)
    ap.add_argument("--backend", default="auto", choices=["auto", "vllm", "transformers"])
    ap.add_argument("--max-w4-sample", type=int, default=200)
    ap.add_argument("--pools", default="1,2,3")
    ap.add_argument("--skip-generation", action="store_true")
    args = ap.parse_args()

    args.results_dir.mkdir(parents=True, exist_ok=True)
    splits = json.loads(args.splits.read_text(encoding="utf-8"))
    cold_audit = json.loads(args.cold_audit.read_text(encoding="utf-8"))
    if cold_audit.get("overall_status") != "PASS":
        raise SystemExit(f"REFUSING TO RUN STAGE 1: Cold Instrument Audit status is {cold_audit.get('overall_status')}")

    pools = {p.strip() for p in args.pools.split(",") if p.strip()}
    p1 = run_pool1(args.bench_root, splits, cold_audit, args.results_dir, args.fasttlc_bin, args.bundled_lib_dir) if "1" in pools else (json.loads((args.results_dir / "stage1_pool1_soundness_matrix.json").read_text()) if (args.results_dir / "stage1_pool1_soundness_matrix.json").exists() else None)
    p2 = run_pool2(args.cache_dir, args.results_dir, args.fasttlc_bin, max_w4_sample=args.max_w4_sample) if "2" in pools else (json.loads((args.results_dir / "stage1_pool2_cached_corpus.json").read_text()) if (args.results_dir / "stage1_pool2_cached_corpus.json").exists() else None)
    p3 = run_pool3(
        args.bench_root, splits, cold_audit, args.results_dir, args.fasttlc_bin, args.bundled_lib_dir,
        model_id=args.model_id, k_samples=args.k_samples, max_tokens=args.max_tokens,
        skip_generation=args.skip_generation, backend=args.backend, max_model_len=args.max_model_len,
    ) if "3" in pools else (json.loads((args.results_dir / "stage1_pool3_selection_lift.json").read_text()) if (args.results_dir / "stage1_pool3_selection_lift.json").exists() else None)

    if p1 is not None and p2 is not None and p3 is not None:
        ks = evaluate_stage1_kill_switches(p1, p2, p3)
        summary = {
            "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "kill_switches": ks,
            "pool1_summary": p1["summary"],
            "pool1_per_class_far": p1["per_class_far"],
            "pool1_paired_stats": p1["paired_statistics"],
            "pool2_summary": p2["summary"],
            "pool3_summary": p3["summary"],
            "pool3_paired_stats_all": p3["paired_statistics_all_specs"],
            "pool3_paired_stats_arm_a_pass": p3["paired_statistics_arm_a_pass_subset"],
        }
        sum_p = args.results_dir / "stage1_summary.json"
        sum_p.write_text(json.dumps(summary, indent=2), encoding="utf-8")
        print(f"[stage1] DONE -> wrote {sum_p}", flush=True)
        print(json.dumps(ks, indent=2), flush=True)
    else:
        print(f"[stage1] Completed selected pools {sorted(pools)} (summary deferred until all 3 pools complete).", flush=True)


if __name__ == "__main__":
    main()
