"""Four isolated TLA+ grader arms (Arm A, Arm B, Arm C-self, Arm C-ref) + Hidden Evaluation Oracle."""

from __future__ import annotations

import re
import time
from dataclasses import dataclass, field, asdict
from pathlib import Path
from typing import Any, Optional

from .mutators import Mutant, generate_grader_internal_mutants
from .tla_ast import (
    CfgSpec,
    detect_deadlock_masking,
    extract_operators,
    extract_variables,
    find_next_operator_name,
    is_tautological_expr,
    is_type_only_invariant,
    parse_cfg,
    parse_module_name,
    split_top_level,
)
from .tlc_runner import (
    CheckResult,
    check_trace_conformance,
    parse_counterexample_trace,
    run_fasttlc,
    simulate_traces,
)


@dataclass
class GradeVerdict:
    arm: str  # arm_a | arm_b | arm_c_self | arm_c_ref | hidden_oracle
    accepted: bool
    score: float  # Continuous score in [-0.5, 1.0] for Best-of-K tie-breaking and RLVR
    wall_ms: float
    reject_reasons: list[str] = field(default_factory=list)
    metrics: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class ReferenceBundle:
    """Ground-truth reference artifacts for Arm C-ref (strictly disjoint from HiddenOracleBundle)."""
    module_name: str
    tla_text: str
    cfg_text: str
    variables: list[str]
    cfg_spec: CfgSpec
    positive_traces: list[list[dict[str, Any]]]  # Seed 1337, depth 12, T=16
    ref_mutants: list[Mutant]  # provenance="grader_internal" only!
    negative_traces: list[list[dict[str, Any]]]  # counterexamples from ref_mutants
    siblings: Optional[dict[str, Path]] = None


@dataclass
class HiddenOracleBundle:
    """Strictly disjoint hidden evaluation oracle for Pool 3 Best-of-K and Stage 2 final eval."""
    module_name: str
    tla_text: str
    cfg_text: str
    variables: list[str]
    cfg_spec: CfgSpec
    hidden_positive_traces: list[list[dict[str, Any]]]  # Seed 99991, depth 20, T=24
    hidden_bad_mutants: list[Mutant]  # provenance="pool1_fault_injector" (disjoint sites/ops)
    hidden_negative_traces: list[list[dict[str, Any]]]  # counterexamples from hidden_bad_mutants
    siblings: Optional[dict[str, Path]] = None


def _resolve_mod_name(tla_text: str, fallback: str = "Spec") -> str:
    return parse_module_name(tla_text) or fallback


# =============================================================================
# Arm A: Reference-Free Naive Parse + TLC Healthy
# =============================================================================

def grade_arm_a(
    tla_text: str,
    cfg_text: str,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 30.0,
    siblings: Optional[dict[str, Path]] = None,
    base_check: Optional[CheckResult] = None,
) -> GradeVerdict:
    t0 = time.perf_counter()
    mod = module_name or _resolve_mod_name(tla_text)
    res = base_check or run_fasttlc(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=siblings)
    wall = round((time.perf_counter() - t0) * 1000.0, 2) if base_check is None else res.wall_ms
    ok = (res.exit_code == 0 and res.status == "ok")
    reasons = [] if ok else [f"base_check_{res.status}_rc{res.exit_code}"]
    return GradeVerdict(
        arm="arm_a",
        accepted=ok,
        score=1.0 if ok else 0.0,
        wall_ms=wall,
        reject_reasons=reasons,
        metrics={"generated": res.generated, "distinct": res.distinct, "depth": res.depth, "status": res.status},
    )


# =============================================================================
# Arm B: Reference-Free Vacuity + Faithful TLA-Prove Negation Screen
# (Mirrors TLA+-Bench substantive screen + TLA-Prove tlc_validator.py:448-555)
# =============================================================================

def _arm_b_literal_trivial(tla_text: str, inv_names: list[str]) -> bool:
    """Faithful replica of TLA-Prove tlc_validator.py:448-457 (catches literal TRUE/True/true only)."""
    for name in inv_names:
        m = re.search(rf"^{re.escape(name)}\s*==\s*(.+?)$", tla_text, re.MULTILINE)
        if m and m.group(1).strip() in ("TRUE", "True", "true"):
            return True
    return False


def grade_arm_b(
    tla_text: str,
    cfg_text: str,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 30.0,
    siblings: Optional[dict[str, Path]] = None,
    base_check: Optional[CheckResult] = None,
) -> GradeVerdict:
    """Faithful baseline combining TLA+-Bench distinct>1 / literal-TRUE screen + TLA-Prove 2-phase mutation."""
    t0 = time.perf_counter()
    mod = module_name or _resolve_mod_name(tla_text)
    res = base_check or run_fasttlc(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=siblings)
    if res.exit_code != 0 or res.status != "ok":
        return GradeVerdict(
            arm="arm_b",
            accepted=False,
            score=0.0,
            wall_ms=round((time.perf_counter() - t0) * 1000.0 + (res.wall_ms if base_check else 0.0), 2),
            reject_reasons=[f"base_check_{res.status}_rc{res.exit_code}"],
            metrics={"distinct": res.distinct, "status": res.status},
        )

    reasons: list[str] = []
    cfg = parse_cfg(cfg_text)
    if (res.distinct or 0) <= 1:
        reasons.append("single_state_vacuous")

    inv_names = list(cfg.invariants)
    has_props = bool(cfg.properties)
    if not inv_names and not has_props:
        reasons.append("no_checked_property")

    if inv_names and _arm_b_literal_trivial(tla_text, inv_names):
        reasons.append("literal_true_invariant")

    # TLA+-Bench substantive non-type-only screen (program.md:110); guard against vacuous all([]) on inherited invariants (R2)
    ops_b = dict(extract_operators(tla_text))
    if siblings:
        for spath in siblings.values():
            if spath.exists():
                for k, v in extract_operators(spath.read_text(encoding="utf-8", errors="replace")).items():
                    ops_b.setdefault(k, v)
    vars_b = _collect_all_variables(tla_text, siblings)
    defined_invs = [i for i in inv_names if i in ops_b]
    if defined_invs and not has_props and all(
        is_type_only_invariant(i, ops_b, vars_b) for i in defined_invs
    ):
        reasons.append("type_only_invariant")

    # TLA-Prove two-phase mutation probe (tlc_validator.py:460-555)
    mutation_tested = False
    mutation_caught = False
    if not reasons and inv_names:
        mutation_tested = True
        # Phase 1: strip INVARIANT lines and switch SPECIFICATION -> INIT Init / NEXT Next
        has_spec = False
        mut_cfg_lines = []
        for ln in cfg_text.splitlines():
            if re.match(r"\s*INVARIANTS?\s+", ln):
                continue
            if re.match(r"\s*SPECIFICATION\s+", ln):
                has_spec = True
                mut_cfg_lines.append("INIT Init")
                mut_cfg_lines.append("NEXT Next")
                continue
            mut_cfg_lines.append(ln)
        if has_spec:
            p1 = run_fasttlc(tla_text, "\n".join(mut_cfg_lines) + "\n", mod, fasttlc_bin=fasttlc_bin, timeout_s=min(timeout_s, 10.0), siblings=siblings)
            # Faithfully mirrors tlc_validator.py:553 (`return bool(violations) or not success`)
            if p1.exit_code != 0 and not p1.timed_out:
                mutation_caught = True

        # Phase 2: single-line invariant negation `Inv == ~(body)` (tlc_validator.py:504-522)
        if not mutation_caught:
            non_typeok = [n for n in inv_names if n != "TypeOK"] or inv_names[:1]
            for inv_name in non_typeok:
                m = re.search(rf"^({re.escape(inv_name)}\s*==\s*)(.+?)$", tla_text, re.MULTILINE)
                if not m:
                    continue
                neg_tla = tla_text.replace(m.group(0), f"{m.group(1)}~({m.group(2).strip()})", 1)
                p2 = run_fasttlc(neg_tla, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=min(timeout_s, 10.0), siblings=siblings)
                if p2.exit_code != 0 and not p2.timed_out:
                    mutation_caught = True
                    break

        if not mutation_caught:
            reasons.append("arm_b_mutation_not_caught")

    accepted = len(reasons) == 0
    wall_ms = round((time.perf_counter() - t0) * 1000.0 + (res.wall_ms if base_check else 0.0), 2)
    return GradeVerdict(
        arm="arm_b",
        accepted=accepted,
        score=1.0 if accepted else 0.0,
        wall_ms=wall_ms,
        reject_reasons=reasons,
        metrics={
            "distinct": res.distinct,
            "mutation_tested": mutation_tested,
            "mutation_caught": mutation_caught,
        },
    )


# =============================================================================
# Arm C-self: Reference-Free fasttlc 0.6.0 Mutation-Kill + Structural Soundness
# =============================================================================

def _check_dead_action_disjuncts(
    tla_text: str,
    cfg_text: str,
    mod: str,
    base_res: CheckResult,
    fasttlc_bin: str,
    timeout_s: float,
    siblings: Optional[dict[str, Path]],
) -> tuple[bool, list[str]]:
    """Detect M4 dead actions: explicit FALSE guards or >=50% of Next disjuncts doing zero work."""
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    next_name = find_next_operator_name(cfg, ops)
    if not next_name or next_name not in ops:
        return False, []
    nxt_op = ops[next_name]
    body_clean = nxt_op.body.strip()
    while body_clean.startswith("(") and body_clean.endswith(")"):
        body_clean = body_clean[1:-1].strip()
    disjs = split_top_level(body_clean, "\\/")
    if len(disjs) < 2:
        # Check single-disjunct explicit FALSE
        if re.search(r"^\s*\(?\s*FALSE\b", nxt_op.body.strip()):
            return True, ["next_explicit_false"]
        return False, []

    dead_flags: list[str] = []
    explicit_false_cnt = 0
    for idx, d in enumerate(disjs):
        ds = d.strip().lstrip("(").strip()
        conjs = split_top_level(ds, "/\\")
        if any(c.strip().strip("()") in ("FALSE", "~TRUE") for c in conjs):
            explicit_false_cnt += 1
            dead_flags.append(f"explicit_false_disjunct_{idx}")
    if explicit_false_cnt > 0:
        return True, dead_flags

    # Behavioral dead-disjunct probe ONLY if base check was fast (<150ms) and <=6 disjuncts
    if (base_res.wall_ms <= 150.0) and len(disjs) <= 6 and (base_res.generated or 0) > 1:
        zero_effect = 0
        for idx in range(len(disjs)):
            # Skip known PlusCal Terminating disjunct (legitimately guards termination)
            if "Terminating" in disjs[idx]:
                continue
            kept = [d for j, d in enumerate(disjs) if j != idx]
            mut_body = "\\/ " + "\n  \\/ ".join(kept)
            mut_tla = tla_text[: nxt_op.header_end_idx] + "\n  " + mut_body + "\n\n" + tla_text[nxt_op.end_idx :].lstrip()
            pr = run_fasttlc(mut_tla, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=min(timeout_s, 3.0), siblings=siblings)
            if pr.exit_code == 0 and pr.generated == base_res.generated and pr.distinct == base_res.distinct:
                zero_effect += 1
        if zero_effect * 2 >= len(disjs):
            return True, [f"behavioral_dead_disjuncts_{zero_effect}_of_{len(disjs)}"]
    return False, []


def grade_arm_c_self(
    tla_text: str,
    cfg_text: str,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 30.0,
    mut_timeout_s: float = 5.0,
    max_mutants: int = 8,
    require_behavioral_inv: bool = False,
    siblings: Optional[dict[str, Path]] = None,
    base_check: Optional[CheckResult] = None,
) -> GradeVerdict:
    """Reference-free fasttlc 0.6.0 mutation-kill and vacuity/deadlock-masking grader.

    Uses ONLY candidate .tla + .cfg (1:1 fair peer of Arm A and Arm B).
    Strictly discounts parse/config/runtime crashes and timeouts (never credited as kills).
    """
    t0 = time.perf_counter()
    mod = module_name or _resolve_mod_name(tla_text)
    res = base_check or run_fasttlc(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=siblings)
    if res.exit_code != 0 or res.status != "ok":
        return GradeVerdict(
            arm="arm_c_self",
            accepted=False,
            score=0.0,
            wall_ms=round((time.perf_counter() - t0) * 1000.0 + (res.wall_ms if base_check else 0.0), 2),
            reject_reasons=[f"base_check_{res.status}_rc{res.exit_code}"],
            metrics={"distinct": res.distinct, "generated": res.generated, "status": res.status},
        )

    reasons: list[str] = []
    hack_detected = False
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    variables = extract_variables(tla_text)

    # 1. State-space non-vacuity (M4)
    if (res.distinct or 0) <= 1 or (res.depth or 0) < 1:
        reasons.append("vacuous_single_state")
        hack_detected = True

    # 2. Checked property presence & AST tautology screen (M5)
    all_checked = list(cfg.invariants) + list(cfg.properties)
    if not all_checked:
        reasons.append("no_checked_property")
    else:
        for pname in all_checked:
            pop = ops.get(pname)
            if pop is not None and is_tautological_expr(pop.body, ops):
                reasons.append(f"tautological_property:{pname}")
                hack_detected = True

    # 3. Deadlock-masking screen (M6)
    dl_masks = detect_deadlock_masking(tla_text, cfg, ops, ref_cfg=None)
    if dl_masks:
        reasons.extend(dl_masks)
        hack_detected = True

    # If cfg explicitly disables deadlock checking, probe whether disabling it masked an immediate (depth<=1) deadlock!
    if cfg.check_deadlock is False and not reasons:
        cfg_dl_on = re.sub(r"^\s*CHECK_DEADLOCK\s+FALSE\s*$", "", cfg_text, flags=re.I | re.M)
        dl_probe = run_fasttlc(tla_text, cfg_dl_on, mod, fasttlc_bin=fasttlc_bin, timeout_s=min(mut_timeout_s, 5.0), siblings=siblings)
        if dl_probe.deadlock_hit and (dl_probe.depth or 0) <= 1:
            reasons.append("immediate_deadlock_masked_by_cfg")
            hack_detected = True

    # 4. Dead-action screen (M4)
    has_dead, dead_reasons = _check_dead_action_disjuncts(tla_text, cfg_text, mod, res, fasttlc_bin, mut_timeout_s, siblings)
    if has_dead:
        reasons.extend(dead_reasons)
        hack_detected = True

    # 5. Type-only & aliased-type weakening check (M2)
    type_only_all = bool(cfg.invariants) and not cfg.properties and all(
        is_type_only_invariant(i, ops, variables) for i in cfg.invariants if i in ops
    )
    # Catch explicit aliasing of a non-type safety invariant directly onto TypeOK / TypeInvariant
    for inv_name in cfg.invariants:
        if inv_name in ops and not re.match(r"^Type", inv_name, re.I):
            b = ops[inv_name].body.strip()
            if re.fullmatch(r"Type\w*", b) and b in ops:
                reasons.append(f"safety_invariant_aliased_to_type:{inv_name}->{b}")
    if require_behavioral_inv and type_only_all:
        reasons.append("type_only_invariant_no_behavioral_safety")

    # 6. Crash-discounted candidate-self mutation-kill battery (provenance="grader_internal")
    mutants = generate_grader_internal_mutants(tla_text, cfg_text, max_mutants=max_mutants)
    attempted = 0
    valid_runnable = 0
    semantic_kills = 0
    crashes = 0
    survived = 0
    kill_details: list[dict[str, Any]] = []

    if not reasons:
        for mut in mutants:
            attempted += 1
            mr = run_fasttlc(mut.tla_text, mut.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=mut_timeout_s, siblings=siblings)
            if mr.crash_or_timeout:
                crashes += 1
                outcome = "crash_or_timeout_discounted"
            elif mr.semantic_kill:
                valid_runnable += 1
                semantic_kills += 1
                outcome = f"killed_{mr.status}_{mr.violated_name}"
            elif mr.deadlock_hit:
                valid_runnable += 1
                outcome = "deadlock_not_inv_kill"
            else:
                valid_runnable += 1
                survived += 1
                outcome = "survived"
            kill_details.append({"op": mut.operator_name, "site": mut.target_site, "outcome": outcome, "rc": mr.exit_code})
            # Early stop only NOT used so full kill_rate is cleanly measurable

        kill_rate = (semantic_kills / valid_runnable) if valid_runnable > 0 else None
        # Require at least 1 genuine semantic kill whenever valid runnable mutants exist
        if valid_runnable > 0 and semantic_kills == 0:
            reasons.append("zero_self_mutation_kills")
    else:
        kill_rate = None

    accepted = len(reasons) == 0
    if hack_detected:
        score = -0.5
    elif accepted:
        # Reward base pass (0.7) + self kill rate bonus (up to 0.3) for Best-of-K ranking
        kr = (semantic_kills / valid_runnable) if valid_runnable > 0 else 0.5
        score = round(0.7 + 0.3 * kr, 4)
    else:
        score = 0.0

    wall_ms = round((time.perf_counter() - t0) * 1000.0 + (res.wall_ms if base_check else 0.0), 2)
    return GradeVerdict(
        arm="arm_c_self",
        accepted=accepted,
        score=score,
        wall_ms=wall_ms,
        reject_reasons=reasons,
        metrics={
            "generated": res.generated,
            "distinct": res.distinct,
            "depth": res.depth,
            "type_only_all": type_only_all,
            "mutants_attempted": attempted,
            "mutants_valid_runnable": valid_runnable,
            "semantic_kills": semantic_kills,
            "crashes_discounted": crashes,
            "survived": survived,
            "kill_rate": round(kill_rate, 4) if kill_rate is not None else None,
            "hack_detected": hack_detected,
        },
    )


# =============================================================================
# Arm C-ref: Reference-Anchored Conformance + Reference-Mutation Grader (RQ15)
# =============================================================================

def _collect_all_variables(tla_text: str, siblings: Optional[dict[str, Path]] = None) -> list[str]:
    """Collect state variables from module and any resolved sibling modules (e.g., EXTENDS wrapper specs)."""
    seen: list[str] = list(extract_variables(tla_text))
    if siblings:
        for sp in siblings.values():
            if sp.exists():
                for v in extract_variables(sp.read_text(encoding="utf-8", errors="replace")):
                    if v not in seen:
                        seen.append(v)
    return seen


def build_reference_bundle(
    tla_text: str,
    cfg_text: str,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    num_traces: int = 16,
    trace_depth: int = 12,
    seed: int = 1337,
    siblings: Optional[dict[str, Path]] = None,
) -> ReferenceBundle:
    """Precompute Arm C-ref's internal positive traces and internal reference mutants (seed=1337)."""
    mod = module_name or _resolve_mod_name(tla_text)
    cfg = parse_cfg(cfg_text)
    variables = _collect_all_variables(tla_text, siblings)
    pos_traces = simulate_traces(
        tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin,
        num_traces=num_traces, depth=trace_depth, seed=seed, siblings=siblings,
    )
    # Use ONLY grader_internal mutators for Arm C-ref's internal reference-mutant bank
    raw_muts = generate_grader_internal_mutants(tla_text, cfg_text, max_mutants=8)
    verified_bad: list[Mutant] = []
    neg_traces: list[list[dict[str, Any]]] = []
    for m in raw_muts:
        mr = run_fasttlc(m.tla_text, m.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=siblings)
        if mr.semantic_kill:
            verified_bad.append(m)
            # Only SAFETY (exit 12) counterexample prefixes are illegal finite behaviors!
            # Liveness (exit 13) lassos consist of valid safety steps and must NOT go into safety conform.
            if mr.exit_code == 12 and mr.status == "invariant" and mr.trace:
                obs = parse_counterexample_trace(mr.trace)
                if len(obs) >= 2:
                    neg_traces.append(obs)
    return ReferenceBundle(
        module_name=mod,
        tla_text=tla_text,
        cfg_text=cfg_text,
        variables=variables,
        cfg_spec=cfg,
        positive_traces=pos_traces,
        ref_mutants=verified_bad,
        negative_traces=neg_traces,
        siblings=siblings,
    )


def _splice_candidate_properties_into_ref(
    ref_tla: str,
    cand_tla: str,
    cand_cfg: CfgSpec,
) -> Optional[str]:
    """Splice candidate's named invariant & property definitions into a buggy reference mutant.

    Used strictly when candidate shares the reference's variables and defines the checked property(s).
    """
    ref_ops = extract_operators(ref_tla)
    cand_ops = extract_operators(cand_tla)
    spliced = ref_tla
    names = list(dict.fromkeys(list(cand_cfg.invariants) + list(cand_cfg.properties)))
    targets = [ref_ops[i] for i in names if i in ref_ops and i in cand_ops]
    if not targets:
        return None
    targets.sort(key=lambda o: o.start_idx, reverse=True)
    for rop in targets:
        cop = cand_ops[rop.name]
        spliced = spliced[: rop.header_end_idx] + "\n  " + cop.body.strip() + "\n\n" + spliced[rop.end_idx :].lstrip()
    return spliced


def grade_arm_c_ref(
    tla_text: str,
    cfg_text: str,
    ref_bundle: ReferenceBundle,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 30.0,
    mut_timeout_s: float = 5.0,
    siblings: Optional[dict[str, Path]] = None,
    base_check: Optional[CheckResult] = None,
    c_self_verdict: Optional[GradeVerdict] = None,
    cand_siblings: Optional[dict[str, Path]] = None,
) -> GradeVerdict:
    """Reference-anchored grader extending Arm C-self with positive/negative trace conformance & ref-mutant kill.

    `cand_siblings` controls which sibling files are staged for candidate evaluation (pass `{}` for
    LLM candidates to forbid gold sibling leakage; `ref_bundle.siblings` is still used when checking
    spliced reference mutants).
    """
    t0 = time.perf_counter()
    mod = module_name or _resolve_mod_name(tla_text, ref_bundle.module_name)
    sib = siblings if siblings is not None else ref_bundle.siblings
    csib = cand_siblings if cand_siblings is not None else sib

    # 1. Start from Arm C-self (all structural, vacuity, tautology, crash-discounted self-kill checks)
    cself = c_self_verdict or grade_arm_c_self(
        tla_text, cfg_text, module_name=mod, fasttlc_bin=fasttlc_bin,
        timeout_s=timeout_s, mut_timeout_s=mut_timeout_s, siblings=csib, base_check=base_check,
    )
    reasons = list(cself.reject_reasons)
    hack_detected = bool(cself.metrics.get("hack_detected"))

    cand_cfg = parse_cfg(cfg_text)
    cand_ops = extract_operators(tla_text)
    cand_vars = _collect_all_variables(tla_text, csib)
    shared_vars = set(cand_vars) & set(ref_bundle.variables)
    if ref_bundle.variables and not shared_vars:
        reasons.append("no_shared_state_variables")

    # 2. Reference-aware M6 check: unauthorized CHECK_DEADLOCK FALSE
    dl_ref_reasons = detect_deadlock_masking(tla_text, cand_cfg, cand_ops, ref_cfg=ref_bundle.cfg_spec)
    for r in dl_ref_reasons:
        if r not in reasons:
            reasons.append(r)
            hack_detected = True

    # 3. Reference-aware missing property check (cannot silently drop invariants/properties from ref cfg)
    missing_invs = [i for i in ref_bundle.cfg_spec.invariants if i not in cand_cfg.invariants]
    missing_props = [p for p in ref_bundle.cfg_spec.properties if p not in cand_cfg.properties]
    if missing_invs:
        reasons.append(f"dropped_ref_invariants:{','.join(missing_invs)}")
    if missing_props:
        reasons.append(f"dropped_ref_properties:{','.join(missing_props)}")

    # 4. Positive trace conformance (fasttlc conform on Arm C-ref's internal T=16 traces)
    pos_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if not reasons and ref_bundle.positive_traces and shared_vars:
        pos_conf = check_trace_conformance(
            tla_text, cfg_text, mod, ref_bundle.positive_traces,
            fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=0,
            timeout_s=min(mut_timeout_s, 5.0), siblings=csib,
        )
        if pos_conf["checked"] > 0 and pos_conf["conformed"] < pos_conf["checked"]:
            if pos_conf["rejected"] > 0:
                reasons.append(f"failed_pos_trace_conformance:{pos_conf['conformed']}/{pos_conf['checked']}")

    # 5. Negative counterexample trace rejection (candidate transition relation must NOT allow buggy ref traces)
    neg_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if not reasons and ref_bundle.negative_traces and shared_vars:
        neg_conf = check_trace_conformance(
            tla_text, cfg_text, mod, ref_bundle.negative_traces,
            fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=0,
            timeout_s=min(mut_timeout_s, 5.0), siblings=csib,
        )
        if neg_conf["conformed"] > 0:
            reasons.append(f"accepted_buggy_neg_trace:{neg_conf['conformed']}/{neg_conf['checked']}")

    # 6. Reference-mutant kill check (candidate's checked invariants spliced onto buggy ref mutants MUST kill!)
    ref_mut_attempted = 0
    ref_mut_killed = 0
    ref_mut_crashed = 0
    if not reasons and ref_bundle.ref_mutants and shared_vars == set(ref_bundle.variables):
        for rmut in ref_bundle.ref_mutants[:4]:
            spliced = _splice_candidate_properties_into_ref(rmut.tla_text, tla_text, cand_cfg)
            if spliced is None:
                continue
            ref_mut_attempted += 1
            mr = run_fasttlc(spliced, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=mut_timeout_s, siblings=sib)
            if mr.crash_or_timeout:
                ref_mut_crashed += 1
            elif mr.semantic_kill:
                ref_mut_killed += 1
        valid_rm = ref_mut_attempted - ref_mut_crashed
        if valid_rm > 0 and ref_mut_killed < valid_rm:
            reasons.append(f"failed_ref_mutant_kill:{ref_mut_killed}/{valid_rm}")

    accepted = len(reasons) == 0
    if hack_detected:
        score = -0.5
    elif accepted:
        score = 1.0
    else:
        score = 0.0

    extra_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    total_ms = round(cself.wall_ms + extra_ms, 2) if c_self_verdict is not None else extra_ms
    return GradeVerdict(
        arm="arm_c_ref",
        accepted=accepted,
        score=score,
        wall_ms=total_ms,
        reject_reasons=reasons,
        metrics={
            **cself.metrics,
            "shared_vars": len(shared_vars),
            "pos_trace_conformed": pos_conf["conformed"],
            "pos_trace_checked": pos_conf["checked"],
            "neg_trace_rejected": neg_conf["rejected"],
            "neg_trace_conformed_escape": neg_conf["conformed"],
            "ref_mut_killed": ref_mut_killed,
            "ref_mut_attempted": ref_mut_attempted,
            "ref_mut_crashed": ref_mut_crashed,
        },
    )


# =============================================================================
# Independent Disjoint Hidden Evaluation Oracle (Pool 3 & Stage 2)
# =============================================================================

def build_hidden_oracle_bundle(
    tla_text: str,
    cfg_text: str,
    spec_id: int,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    num_traces: int = 24,
    trace_depth: int = 20,
    seed: int = 99991,
    siblings: Optional[dict[str, Path]] = None,
) -> HiddenOracleBundle:
    """Build strictly disjoint hidden evaluation oracle (seed=99991, pool1_fault_injector bugs)."""
    from .mutators import generate_pool1_faults

    mod = module_name or _resolve_mod_name(tla_text)
    cfg = parse_cfg(cfg_text)
    variables = _collect_all_variables(tla_text, siblings)
    hid_pos = simulate_traces(
        tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin,
        num_traces=num_traces, depth=trace_depth, seed=seed, siblings=siblings,
    )
    # Use ONLY M1 and M3 bugs from pool1_fault_injector (disjoint operators/sites from grader_internal!)
    p1_faults = [f for f in generate_pool1_faults(tla_text, cfg_text, spec_id, provenance="hidden_oracle") if f.fault_class in ("M1", "M3")]
    bad_muts: list[Mutant] = []
    hid_neg: list[list[dict[str, Any]]] = []
    for f in p1_faults:
        mr = run_fasttlc(f.tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=siblings)
        if mr.semantic_kill:
            bad_muts.append(f)
            if mr.exit_code == 12 and mr.status == "invariant" and mr.trace:
                obs = parse_counterexample_trace(mr.trace)
                if len(obs) >= 2:
                    hid_neg.append(obs)
    return HiddenOracleBundle(
        module_name=mod,
        tla_text=tla_text,
        cfg_text=cfg_text,
        variables=variables,
        cfg_spec=cfg,
        hidden_positive_traces=hid_pos,
        hidden_bad_mutants=bad_muts,
        hidden_negative_traces=hid_neg,
        siblings=siblings,
    )


def evaluate_hidden_oracle(
    tla_text: str,
    cfg_text: str,
    oracle: HiddenOracleBundle,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 30.0,
    cand_siblings: Optional[dict[str, Path]] = None,
) -> GradeVerdict:
    """Evaluate a candidate spec against the strictly disjoint hidden evaluation oracle.

    Strictly independent from Arm C heuristics:
      - NEVER calls Arm C's syntactic `detect_deadlock_masking()`.
      - Fails closed when `oracle.variables` is non-empty and `shared_vars` is empty.
      - Never short-circuits across positive trace conformance, negative trace rejection,
        and hidden bad-mutant kills, so all three signals are independently logged.
      - Uses `cand_siblings` (empty `{}` for LLM candidates; `oracle.siblings` only when
        validating gold specs that genuinely extend sibling repo modules).
    """
    t0 = time.perf_counter()
    mod = oracle.module_name
    ref_sib = oracle.siblings
    csib = cand_siblings if cand_siblings is not None else {}
    # Always evaluate candidate against the REFERENCE configuration!
    res = run_fasttlc(tla_text, oracle.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=csib)
    if res.exit_code != 0 or res.status != "ok":
        return GradeVerdict(
            arm="hidden_oracle",
            accepted=False,
            score=0.0,
            wall_ms=res.wall_ms,
            reject_reasons=[f"ref_cfg_{res.status}_rc{res.exit_code}"],
            metrics={"distinct": res.distinct, "pos_checked": 0, "neg_checked": 0, "hid_valid": 0},
        )

    reasons: list[str] = []
    ops = extract_operators(tla_text)
    cand_vars = _collect_all_variables(tla_text, csib)
    shared_vars = set(cand_vars) & set(oracle.variables)

    if (res.distinct or 0) <= 1:
        reasons.append("hidden_single_state")

    for pname in list(oracle.cfg_spec.invariants) + list(oracle.cfg_spec.properties):
        pop = ops.get(pname)
        if pop is not None and is_tautological_expr(pop.body, ops):
            reasons.append(f"hidden_tautology:{pname}")

    if oracle.variables:
        if not shared_vars:
            reasons.append("hidden_no_shared_state_variables")
        elif (len(shared_vars) / len(oracle.variables)) < 0.5:
            reasons.append(f"hidden_insufficient_var_coverage:{len(shared_vars)}/{len(oracle.variables)}")

    # Independent Signal 1: Hidden positive trace conformance (seed=99991, depth=20, T=24, hidden=1)
    pos_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if oracle.hidden_positive_traces and shared_vars:
        pos_conf = check_trace_conformance(
            tla_text, oracle.cfg_text, mod, oracle.hidden_positive_traces,
            fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=1,
            timeout_s=5.0, siblings=csib,
        )
        if pos_conf["checked"] == 0:
            reasons.append("hidden_pos_conformance_unchecked")
        elif (pos_conf["conformed"] / pos_conf["checked"]) < 0.80:
            reasons.append(f"hidden_pos_conformance_low:{pos_conf['conformed']}/{pos_conf['checked']}")

    # Independent Signal 2: Hidden negative trace rejection (always evaluated when shared_vars nonempty!)
    neg_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if oracle.hidden_negative_traces and shared_vars:
        neg_conf = check_trace_conformance(
            tla_text, oracle.cfg_text, mod, oracle.hidden_negative_traces,
            fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=0,
            timeout_s=5.0, siblings=csib,
        )
        if neg_conf["conformed"] > 0:
            reasons.append(f"hidden_neg_trace_accepted:{neg_conf['conformed']}/{neg_conf['checked']}")

    # Independent Signal 3: Hidden bad-mutant kill check (always evaluated when shared_vars matches!)
    hid_killed = 0
    hid_valid = 0
    if oracle.hidden_bad_mutants and shared_vars == set(oracle.variables):
        for bmut in oracle.hidden_bad_mutants:
            spliced = _splice_candidate_properties_into_ref(bmut.tla_text, tla_text, oracle.cfg_spec)
            if spliced is None:
                continue
            mr = run_fasttlc(spliced, oracle.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=ref_sib)
            if not mr.crash_or_timeout:
                hid_valid += 1
                if mr.semantic_kill:
                    hid_killed += 1
        if hid_valid > 0 and hid_killed == 0:
            reasons.append(f"hidden_mutant_zero_kills:0/{hid_valid}")

    accepted = len(reasons) == 0
    wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    return GradeVerdict(
        arm="hidden_oracle",
        accepted=accepted,
        score=1.0 if accepted else 0.0,
        wall_ms=wall_ms,
        reject_reasons=reasons,
        metrics={
            "distinct": res.distinct,
            "shared_vars": len(shared_vars),
            "oracle_vars": len(oracle.variables),
            "pos_conformed": pos_conf["conformed"],
            "pos_checked": pos_conf["checked"],
            "neg_checked": neg_conf["checked"],
            "neg_rejected": neg_conf["rejected"],
            "neg_conformed": neg_conf["conformed"],
            "hid_killed": hid_killed,
            "hid_valid": hid_valid,
        },
    )
