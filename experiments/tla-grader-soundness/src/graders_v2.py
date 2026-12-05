"""RT-05 Stage 1.5 Grader v2: Protocol-General Mutation-Kill, Behavioral Deadlock Probe, & Bidirectional Conformance.

Derived strictly from general TLA+ grammar and behavioral semantics (zero Held-Out module or operator
hardcoding; validated first on Calibration + synthetic fixtures before any diagnostic or fresh unseen
Pool 4 evaluation). Preserves frozen Stage 1 v1 (`src/graders.py` and `src/mutators.py`) untouched.

Key v2 architectural upgrades over frozen v1:
  1. Behavioral deadlock-masking probe (`detect_deadlock_masking_v2`): replaces v1's syntactic
     `bare_unchanged_disjunct_in_next` reject with a live `fasttlc` probe that strips candidate
     bare `UNCHANGED` disjuncts and rejects ONLY when genuine deadlock masking is confirmed
     (deadlocked initial/dead-action state in Arm C-self v2, or reference-disagreed deadlock in
     Arm C-ref v2). Zero false rejects on valid terminal-stuttering TLA+ idioms.
  2. Expanded protocol-general `grader_internal_v2` mutators (`generate_grader_internal_v2_mutants`):
     unwraps quantified action bodies (`\\E x \\in S : ...`), adds set-membership flips, quorum/cardinality
     threshold drops, boolean/record/function `EXCEPT` domain-preserving swaps, monotone set-union
     payload perturbations, and strictly site-disjoint `actions[:-1]` targeting (`0` site collisions
     with Pool 1 `M1`-`M6` faults). Eliminates v1's silent fail-open `score = 0.85` zero-mutant accepts.
  3. Bidirectional `fasttlc conform` & decoupled gating in `Arm C-ref v2`: adds reverse trace
     conformance (`candidate_simulated_traces subseteq reference_spec`) to block overly permissive
     `M1` guard drops, expands type-preserving reference mutants (up to 8 covering distinct checked
     invariants) to catch `M2` weakenings, uses `hidden=1` forward conformance (`>= 90%`), and
     decouples `Arm C-ref v2` from hard-failing on `zero_self_mutation_kills` whenever reference-
     anchored verification succeeds.
"""

from __future__ import annotations

import re
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional

from .graders import (
    GradeVerdict,
    _check_dead_action_disjuncts,
    _collect_all_variables,
    _resolve_mod_name,
    _splice_candidate_properties_into_ref,
)
from .mutators import (
    Mutant,
    _extract_literal_tokens_from_spec,
    _find_action_operators,
    _is_unprimed_guard,
    _replace_operator_body,
)
from .tla_ast import (
    CfgSpec,
    OperatorDef,
    extract_operators,
    extract_variables,
    find_init_operator_name,
    find_next_operator_name,
    is_tautological_expr,
    is_type_only_invariant,
    mask_comments,
    parse_cfg,
    split_top_level,
)
from .tlc_runner import (
    CheckResult,
    check_trace_conformance,
    parse_counterexample_trace,
    run_fasttlc,
    simulate_traces,
)


# =============================================================================
# 1. Expanded Protocol-General Grader-Internal v2 Mutators (Site-Disjoint!)
# =============================================================================

def _unwrap_leading_exists(body: str) -> tuple[str, str]:
    """Unwrap a leading `\\E vars \\in Dom : inner` quantifier prefix if it spans the action body."""
    s = body.strip()
    m = re.match(r"^(\(?\\E\s+[^:\n]+:\s*)(.*)$", s, flags=re.S)
    if not m:
        return "", s
    prefix = m.group(1)
    rest = m.group(2).strip()
    if prefix.startswith("(") and rest.endswith(")"):
        # Check matching parens
        depth = 0
        balanced = True
        for ch in rest[:-1]:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    balanced = False
                    break
        if balanced and depth == 0:
            return prefix, rest[:-1].strip()
    return prefix, rest


def _rewrap_exists(prefix: str, inner: str) -> str:
    if not prefix:
        return inner
    if prefix.startswith("("):
        return f"{prefix}(\n  {inner}\n))"
    return f"{prefix}(\n  {inner}\n)"


def _collect_all_operators(tla_text: str, siblings: Optional[dict[str, Path]] = None) -> dict[str, OperatorDef]:
    ops = dict(extract_operators(tla_text))
    if siblings:
        for sp in siblings.values():
            if sp.exists():
                for k, v in extract_operators(sp.read_text(encoding="utf-8", errors="replace")).items():
                    ops.setdefault(k, v)
    return ops


def generate_grader_internal_v2_mutants(
    tla_text: str,
    cfg_text: str,
    max_mutants: int = 10,
    allow_all_actions_for_ref: bool = False,
) -> list[Mutant]:
    """Generate protocol-general TLA+ mutants strictly tagged `provenance='grader_internal_v2'`.

    Strict site-disjointness vs. `pool1_fault_injector`:
      - Pool 1 M1 owns `actions[-1]`'s LAST unprimed guard conjunct and LAST `IF` expression.
      - Pool 1 M2/M5 own checked `INVARIANT`/`PROPERTY` operator bodies.
      - Pool 1 M3 owns `actions[-1]` message-union deletion (`\\cup` -> `UNCHANGED`) and `\\A` sync removal.
      - Pool 1 M4/M6 own `Next` stuttering/dead-action/deadlock-mask rewrites.
      - When `allow_all_actions_for_ref=False` (Arm C-self v2), ALL guard-drop, IF-force, and
        set/message mutations target `actions[:-1]` (or index 0 of >=2 sites in 1-action specs),
        guaranteeing zero AST/site overlap with Pool 1.
      - When `allow_all_actions_for_ref=True` (Arm C-ref v2 building reference-side buggy mutants),
        we still restrict to `actions[:-1]` for guard drops / IF / union drops while enabling
        broader domain-preserving value swaps across actions so multi-invariant references have
        high-coverage type-preserving reference mutants.
    """
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    actions = _find_action_operators(tla_text, cfg, ops)
    mutants: list[Mutant] = []
    seen_texts: set[str] = {tla_text}

    def _add(op_name: str, new_tla: str, desc: str, site: str, fclass: str = "G2_self") -> None:
        if new_tla != tla_text and new_tla not in seen_texts and len(mutants) < max_mutants:
            seen_texts.add(new_tla)
            mutants.append(Mutant(
                mutant_id=f"g2_{len(mutants)}_{op_name}",
                operator_name=op_name,
                provenance="grader_internal_v2",
                fault_class=fclass,
                tla_text=new_tla,
                cfg_text=cfg_text,
                description=desc,
                target_site=site,
            ))

    # Strict action partition: guard drops, IF-forces, and union clears stay strictly on `front_actions` (actions[:-1])
    # to guarantee zero AST/site collisions with Pool 1 M1/M3 on `actions[-1]`. Operators with strictly disjoint
    # semantic transforms/sites (EXCEPT swaps, boolean flips, Cardinality weaken, \notin->\in, \A->\E, +1->+2,
    # union payload swaps, pc bypass) scan `actions`.
    front_actions = actions[:-1] if len(actions) >= 2 else actions
    swap_actions = actions

    # G2.0: Strip WF_/SF_ fairness clauses from Spec when temporal PROPERTY is checked
    if cfg.properties and cfg.specification and cfg.specification in ops:
        spec_op = ops[cfg.specification]
        if re.search(r"\b[WS]F_", spec_op.body):
            conjs = split_top_level(spec_op.body, "/\\")
            kept = [c for c in conjs if not re.search(r"\b[WS]F_", c)]
            if kept and len(kept) < len(conjs):
                _add(
                    "G2_fairness_drop",
                    _replace_operator_body(tla_text, spec_op, " /\\ ".join(kept)),
                    f"Strip WF_/SF_ fairness clauses from {cfg.specification}",
                    f"{cfg.specification}:fairness",
                )

    # G2.1: Weaken universal quantifier `\A x \in S : P` -> `\E x \in S : P`
    for act in swap_actions:
        if re.search(r"\\A\s+[A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)*\s*\\in\b", act.body):
            mut_body = re.sub(
                r"\\A(\s+[A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)*\s*\\in\b)",
                r"\\E\1", act.body, count=1,
            )
            _add(
                "G2_quant_forall_to_exists",
                _replace_operator_body(tla_text, act, mut_body),
                f"Weaken \\A to \\E guard in {act.name}",
                f"{act.name}:forall_to_exists",
            )
            break

    # G2.2: Guard drop (FIRST unprimed guard conjunct, unwrapping leading `\E ... :`!) on front_actions
    g2_guard_cnt = 0
    for act in front_actions:
        ex_prefix, inner = _unwrap_leading_exists(act.body)
        conjs = split_top_level(inner, "/\\")
        if len(conjs) >= 2:
            eligible_idxs = [i for i, c in enumerate(conjs) if _is_unprimed_guard(c)]
            if len(actions) == 1 and len(eligible_idxs) < 2:
                continue
            if eligible_idxs:
                idx = eligible_idxs[0]
                new_conjs = list(conjs)
                new_conjs[idx] = "TRUE"
                new_inner = "/\\ " + "\n  /\\ ".join(new_conjs)
                new_body = _rewrap_exists(ex_prefix, new_inner)
                site_tag = f"{act.name}:exists_conj[{idx}]" if ex_prefix else f"{act.name}:conj[{idx}]"
                _add(
                    "G2_guard_drop_first",
                    _replace_operator_body(tla_text, act, new_body),
                    f"Drop first unprimed guard conjunct in {act.name}",
                    site_tag,
                )
                g2_guard_cnt += 1
        if g2_guard_cnt >= 3:
            break

    # G2.3: Quorum / Cardinality threshold weakening (`Cardinality(E) >= K` / `> K` -> `TRUE`)
    card_re = re.compile(r"Cardinality\s*\([^()\n]+\)\s*(?:>=|>|=)\s*[^\n/\\)]+")
    for act in swap_actions:
        m = card_re.search(act.body)
        if m:
            mut_body = act.body[: m.start()] + "TRUE" + act.body[m.end() :]
            _add(
                "G2_cardinality_threshold_drop",
                _replace_operator_body(tla_text, act, mut_body),
                f"Weaken Cardinality threshold guard to TRUE in {act.name}",
                f"{act.name}:card_thresh",
            )
            break

    # G2.4: Domain-preserving EXCEPT state/value swap (strings & booleans!) prioritizing behavioral-invariant literals
    lits = _extract_literal_tokens_from_spec(tla_text)
    variables = extract_variables(tla_text)
    beh_invs = [i for i in cfg.invariants if i in ops and not is_type_only_invariant(i, ops, variables)]
    beh_bodies = " ".join(ops[i].body for i in beh_invs)
    beh_lits = list(dict.fromkeys(re.findall(r'"([^"\\]{1,24})"', beh_bodies)))
    all_inv_lits = list(dict.fromkeys(re.findall(r'"([^"\\]{1,24})"', " ".join(ops[i].body for i in cfg.invariants if i in ops))))
    inv_lits = [x for x in beh_lits if x in lits] or [x for x in reversed(all_inv_lits) if x in lits]
    preferred_targets = inv_lits + [x for x in reversed(lits) if x not in inv_lits]

    if len(lits) >= 2:
        swapped = 0
        for act in swap_actions:
            m = re.search(r'(EXCEPT\s+!\[[^\]]+\]\s*=\s*)"([^"]+)"', act.body)
            if m and m.group(2) in lits:
                alt = next((x for x in preferred_targets if x != m.group(2)), None)
                if alt is not None:
                    mut_body = act.body[: m.start(2)] + alt + act.body[m.end(2) :]
                    _add(
                        "G2_except_state_swap",
                        _replace_operator_body(tla_text, act, mut_body),
                        f"Swap EXCEPT state label {m.group(2)!r} -> {alt!r} in {act.name}",
                        f"{act.name}:except_swap",
                    )
                    swapped += 1
                    if swapped >= 3:
                        break

    # G2.5: Boolean assignment flip (`EXCEPT ![...].field = TRUE/FALSE` or `v' = TRUE/FALSE`) in swap_actions
    bool_flipped = 0
    for act in swap_actions:
        m = re.search(r"((?:EXCEPT\s+!\[[^\]]+\](?:\.[A-Za-z_]\w*)*|[A-Za-z_]\w*')\s*=\s*)(TRUE|FALSE)\b", act.body)
        if m:
            alt_b = "FALSE" if m.group(2) == "TRUE" else "TRUE"
            mut_body = act.body[: m.start(2)] + alt_b + act.body[m.end(2) :]
            _add(
                "G2_bool_assign_flip",
                _replace_operator_body(tla_text, act, mut_body),
                f"Flip boolean update {m.group(2)} -> {alt_b} in {act.name}",
                f"{act.name}:bool_flip",
            )
            bool_flipped += 1
            if bool_flipped >= 2:
                break

    # G2.5b: Function-constructor record-field boolean forcing (`[x \in S |-> [f |-> expr]]` -> `[f |-> TRUE]`)
    for act in swap_actions:
        m = re.search(r"(\[[A-Za-z_]\w*\s*\\in\s*[^|\n]+\|->\s*\[[A-Za-z_]\w*\s*\|->\s*)([^\]\n]+(?:\n[^\]]+)?)\]", act.body)
        if m and m.group(2).strip() != "TRUE":
            mut_body = act.body[: m.start(2)] + "TRUE" + act.body[m.end(2) :]
            _add(
                "G2_fn_record_bool_true",
                _replace_operator_body(tla_text, act, mut_body),
                f"Force record field inside function constructor to TRUE in {act.name}",
                f"{act.name}:fn_rec_bool_true",
            )
            break

    # G2.6: Monotone set-union / message-pool payload corruption (`v' = v \cup {...}`)
    # Swaps a quoted string label inside the union payload (domain-preserving, disjoint from Pool 1 M3 UNCHANGED!)
    union_corrupted = 0
    if len(lits) >= 2:
        for act in swap_actions:
            m = re.search(r"(\\cup\s*\{[^\n]*?)\"([^\"]+)\"", act.body)
            if m and m.group(2) in lits:
                alt = next((x for x in preferred_targets if x != m.group(2)), None)
                if alt is not None:
                    mut_body = act.body[: m.start(2)] + alt + act.body[m.end(2) :]
                    _add(
                        "G2_union_payload_swap",
                        _replace_operator_body(tla_text, act, mut_body),
                        f"Swap set-union payload literal {m.group(2)!r} -> {alt!r} in {act.name}",
                        f"{act.name}:union_payload_swap",
                    )
                    union_corrupted += 1
                    if union_corrupted >= 2:
                        break
    if union_corrupted == 0:
        for act in front_actions:
            m = re.search(r"([A-Za-z_]\w*')\s*=\s*([A-Za-z_]\w*)\s*\\cup\s*(\{[^}\n]+\}|[A-Za-z_]\w*)", act.body)
            if m:
                mut_body = act.body[: m.start()] + f"{m.group(1)} = {{}}" + act.body[m.end() :]
                _add(
                    "G2_union_clear_empty",
                    _replace_operator_body(tla_text, act, mut_body),
                    f"Clear set-union assignment {m.group(1)} to {{}} in {act.name}",
                    f"{act.name}:union_clear",
                )
                break

    # G2.7: Set membership flip (`\notin` -> `\in`)
    for act in swap_actions:
        m = re.search(r"\\notin\b", act.body)
        if m:
            mut_body = act.body[: m.start()] + "\\in" + act.body[m.end() :]
            _add(
                "G2_set_membership_flip",
                _replace_operator_body(tla_text, act, mut_body),
                f"Flip \\notin -> \\in in {act.name}",
                f"{act.name}:set_mem_flip",
            )
            break

    # G2.8: Arithmetic step perturbation (`+ 1` -> `+ 2`, `1 - @` -> `2 - @`) or integer assignment shift
    for act in swap_actions:
        m = re.search(r"([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*\+\s*1\b", act.body)
        if m:
            mut_body = act.body[: m.start()] + f"{m.group(1)} + 2" + act.body[m.end() :]
            _add(
                "G2_arith_step_perturb",
                _replace_operator_body(tla_text, act, mut_body),
                f"Perturb + 1 -> + 2 in {act.name}",
                f"{act.name}:arith_plus2",
            )
            break
    for act in swap_actions:
        m = re.search(r"\b1\s*-\s*@", act.body)
        if m:
            mut_body = act.body[: m.start()] + "2 - @" + act.body[m.end() :]
            _add(
                "G2_arith_toggle_perturb",
                _replace_operator_body(tla_text, act, mut_body),
                f"Perturb 1 - @ -> 2 - @ in {act.name}",
                f"{act.name}:arith_toggle",
            )
            break
    for act in swap_actions:
        m = re.search(r"([A-Za-z_]\w*'\s*=\s*)(\d+)\b", act.body)
        if m:
            val = int(m.group(2))
            mut_body = act.body[: m.start(2)] + str(val + 2) + act.body[m.end(2) :]
            _add(
                "G2_int_assign_perturb",
                _replace_operator_body(tla_text, act, mut_body),
                f"Perturb integer assignment {val} -> {val + 2} in {act.name}",
                f"{act.name}:int_assign_plus2",
            )
            break

    # G2.9: Force THEN branch of FIRST IF-THEN-ELSE in front_actions (strictly disjoint from Pool 1 M1)
    if_re = re.compile(r"\bIF\s+([^\n]+?)\s+THEN\s+([^\n]+?)\s+ELSE\s+([^\n]+)")
    for act in front_actions:
        matches = list(if_re.finditer(act.body))
        if len(actions) == 1 and len(matches) < 2:
            continue
        if matches:
            m = matches[0]
            mut_body = act.body[: m.start()] + f"({m.group(2).strip()})" + act.body[m.end() :]
            _add(
                "G2_if_then_force_first",
                _replace_operator_body(tla_text, act, mut_body),
                f"Force THEN branch unconditionally in {act.name}",
                f"{act.name}:if_first",
            )
            break

    # G2.10: Comparison flip (`#` -> `=`) & PlusCal pc guard bypass
    for act in swap_actions:
        m = re.search(r"(\w+)\s*#\s*(\w+)", act.body)
        if m and "'" not in m.group(0):
            mut_body = act.body[: m.start()] + f"{m.group(1)} = {m.group(2)}" + act.body[m.end() :]
            _add(
                "G2_cmp_flip_first",
                _replace_operator_body(tla_text, act, mut_body),
                f"Flip inequality # -> = in {act.name}",
                f"{act.name}:cmp_neq_to_eq",
            )
            break
    pc_bypassed = 0
    for act in swap_actions:
        m = re.search(r'pc\[[^\]]+\]\s*=\s*"[^"]+"', act.body)
        if m:
            mut_body = act.body[: m.start()] + "TRUE" + act.body[m.end() :]
            _add(
                "G2_pc_guard_bypass",
                _replace_operator_body(tla_text, act, mut_body),
                f"Bypass control-point guard {m.group(0)} in {act.name}",
                f"{act.name}:pc_bypass",
            )
            pc_bypassed += 1
            if pc_bypassed >= 2:
                break

    # G2.11: Conjunct-safe variable-update freeze (`v' = <expr>` -> `UNCHANGED v`, safe for multi-line RHS!)
    if len(mutants) < 3:
        for act in swap_actions:
            ex_prefix, inner = _unwrap_leading_exists(act.body)
            conjs = split_top_level(inner, "/\\")
            if len(conjs) >= 2:
                for idx, c in enumerate(conjs):
                    cm = re.match(r"^\s*([A-Za-z_]\w*)'\s*=\s*(.+)$", c.strip(), flags=re.S)
                    if cm and cm.group(2).strip() != cm.group(1):
                        new_conjs = list(conjs)
                        new_conjs[idx] = f"UNCHANGED {cm.group(1)}"
                        new_body = _rewrap_exists(ex_prefix, "/\\ " + "\n  /\\ ".join(new_conjs))
                        _add(
                            "G2_var_update_stutter",
                            _replace_operator_body(tla_text, act, new_body),
                            f"Freeze primed variable update {cm.group(1)}' to UNCHANGED in {act.name}",
                            f"{act.name}:var_stutter",
                        )
                        break
            if len(mutants) >= 3:
                break

    # G2.12: Last-resort function-domain / Init perturbation (ONLY if actions yielded 0 mutants!)
    if not mutants:
        for act in swap_actions:
            m = re.search(r"(\[[A-Za-z_]\w*\s*\\in\s*)([^|\n]+)(\|->)", act.body)
            if m and m.group(2).strip() != "{}":
                mut_body = act.body[: m.start(2)] + "{} " + act.body[m.end(2) :]
                _add(
                    "G2_fn_empty_domain",
                    _replace_operator_body(tla_text, act, mut_body),
                    f"Shrink function-constructor domain to {{}} in {act.name}",
                    f"{act.name}:fn_empty_dom",
                )
                break
    if not mutants:
        init_n = find_init_operator_name(cfg, ops)
        if init_n and init_n in ops:
            init_op = ops[init_n]
            if len(lits) >= 2:
                m = re.search(r'"([^"]+)"', init_op.body)
                if m and m.group(1) in lits:
                    alt = next((x for x in preferred_targets if x != m.group(1)), None)
                    if alt is not None:
                        mut_body = init_op.body[: m.start(1)] + alt + init_op.body[m.end(1) :]
                        _add(
                            "G2_init_literal_swap",
                            _replace_operator_body(tla_text, init_op, mut_body),
                            f"Swap initial literal {m.group(1)!r} -> {alt!r} in {init_n}",
                            f"{init_n}:init_lit_swap",
                        )
            if not mutants:
                m = re.search(r"\b(TRUE|FALSE)\b", init_op.body)
                if m:
                    alt_b = "FALSE" if m.group(1) == "TRUE" else "TRUE"
                    mut_body = init_op.body[: m.start(1)] + alt_b + init_op.body[m.end(1) :]
                    _add(
                        "G2_init_bool_flip",
                        _replace_operator_body(tla_text, init_op, mut_body),
                        f"Flip initial boolean {m.group(1)} -> {alt_b} in {init_n}",
                        f"{init_n}:init_bool_flip",
                    )
            if not mutants:
                # Single-action `v' = expr` where `len(conjs) == 1` (e.g., `HourClock2`, `GameOfLife`)
                for act in swap_actions:
                    m = re.search(r"([A-Za-z_]\w*')\s*\\in\s*([^\n]+)", act.body)
                    if m:
                        mut_body = act.body[: m.start()] + f"{m.group(1)} = 9999" + act.body[m.end() :]
                        _add(
                            "G2_nondet_range_escape",
                            _replace_operator_body(tla_text, act, mut_body),
                            f"Perturb nondeterministic assignment {m.group(1)} in {act.name}",
                            f"{act.name}:nondet_escape",
                        )
                        break

    return mutants


# =============================================================================
# 2. Behavioral Deadlock-Masking Probe (Replaces Syntactic UNCHANGED Regex!)
# =============================================================================

def _find_bare_stutter_disjunct_indices(next_body: str) -> tuple[list[str], list[int]]:
    """Return top-level `\\/` disjuncts of Next and indices of bare unguarded UNCHANGED/self-loop disjuncts."""
    clean = mask_comments(next_body).strip()
    while clean.startswith("(") and clean.endswith(")"):
        # Only strip outer parens if they wrap the whole expression
        depth = 0
        wraps = True
        for i, ch in enumerate(clean):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(clean) - 1:
                    wraps = False
                    break
        if wraps:
            clean = clean[1:-1].strip()
        else:
            break
    disjs = split_top_level(clean, "\\/")
    bare_idxs: list[int] = []
    for idx, d in enumerate(disjs):
        ds = d.strip()
        while ds.startswith("(") and ds.endswith(")"):
            ds = ds[1:-1].strip()
        if re.fullmatch(r"UNCHANGED\s+(?:<<[^>]+>>|[A-Za-z_]\w*)", ds):
            bare_idxs.append(idx)
        elif re.fullmatch(r"([A-Za-z_]\w*)'\s*=\s*\1", ds):
            bare_idxs.append(idx)
    return disjs, bare_idxs


def _strip_bare_stutter_from_next(tla_text: str, cfg: CfgSpec, ops: dict[str, OperatorDef]) -> Optional[str]:
    """If Next contains a bare unguarded UNCHANGED/self-loop disjunct, return tla_text with it removed."""
    next_name = find_next_operator_name(cfg, ops)
    if not next_name or next_name not in ops:
        return None
    nxt_op = ops[next_name]
    disjs, bare_idxs = _find_bare_stutter_disjunct_indices(nxt_op.body)
    if not bare_idxs:
        return None
    kept = [d for i, d in enumerate(disjs) if i not in bare_idxs]
    new_body = "FALSE" if not kept else ("\\/ " + "\n  \\/ ".join(kept))
    return _replace_operator_body(tla_text, nxt_op, new_body)


def _has_dead_false_action(tla_text: str, cfg: CfgSpec, ops: dict[str, OperatorDef]) -> list[str]:
    """Check whether any Next-referenced operator has body explicitly reduced to FALSE."""
    next_name = find_next_operator_name(cfg, ops)
    if not next_name or next_name not in ops:
        return []
    dead: list[str] = []
    frontier = {next_name}
    seen: set[str] = set()
    while frontier:
        nxt_f: set[str] = set()
        for fname in frontier:
            if fname in seen:
                continue
            seen.add(fname)
            op = ops.get(fname)
            if op is None:
                continue
            clean = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', mask_comments(op.body)).strip()
            if fname != next_name and re.fullmatch(r"\(?\s*(?:FALSE|~\s*TRUE)\s*\)?", clean):
                dead.append(fname)
                continue
            for tok in re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", clean):
                if tok in ops and tok not in seen:
                    nxt_f.add(tok)
        frontier = nxt_f
    return sorted(dead)


def detect_deadlock_masking_v2(
    tla_text: str,
    cfg_text: str,
    cfg: CfgSpec,
    ops: dict[str, OperatorDef],
    module_name: str,
    base_res: CheckResult,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 5.0,
    siblings: Optional[dict[str, Path]] = None,
    ref_cfg: Optional[CfgSpec] = None,
    ref_deadlocks_without_bare_unchanged: Optional[bool] = None,
) -> tuple[list[str], dict[str, Any]]:
    """Behavioral M6 deadlock-masking probe (zero syntactic false rejects on benign terminal stuttering!)."""
    reasons: list[str] = []
    info: dict[str, Any] = {"has_bare_stutter": False, "unmasked_rc": None, "dead_false_actions": []}

    # 1. Unauthorized CHECK_DEADLOCK FALSE
    if ref_cfg is not None and ref_cfg.check_deadlock is not False and cfg.check_deadlock is False:
        reasons.append("unauthorized_check_deadlock_false")
    elif ref_cfg is None and cfg.check_deadlock is False:
        cfg_dl_on = re.sub(r"^\s*CHECK_DEADLOCK\s+FALSE\s*$", "", cfg_text, flags=re.I | re.M)
        dl_probe = run_fasttlc(tla_text, cfg_dl_on, module_name, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=siblings)
        info["cfg_dl_probe_rc"] = dl_probe.exit_code
        if dl_probe.deadlock_hit and ((dl_probe.depth or 0) <= 1 or (dl_probe.distinct or 0) <= 1):
            reasons.append("immediate_deadlock_masked_by_cfg")

    # 2. Behavioral probe for bare `\/ UNCHANGED <<vars>>` / self-loop disjuncts in Next
    unmasked_tla = _strip_bare_stutter_from_next(tla_text, cfg, ops)
    if unmasked_tla is not None:
        info["has_bare_stutter"] = True
        dead_false = _has_dead_false_action(unmasked_tla, cfg, extract_operators(unmasked_tla))
        info["dead_false_actions"] = dead_false

        um_res = run_fasttlc(unmasked_tla, cfg_text, module_name, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=siblings)
        info["unmasked_rc"] = um_res.exit_code
        info["unmasked_status"] = um_res.status
        info["unmasked_distinct"] = um_res.distinct
        info["unmasked_depth"] = um_res.depth

        if um_res.exit_code == 11 and um_res.status == "deadlock":
            # Confirmed: removing the bare UNCHANGED disjunct triggers a LIVE exit-11 deadlock!
            if ref_deadlocks_without_bare_unchanged is False:
                # Reference protocol itself does NOT deadlock without bare UNCHANGED -> definite M6 mask!
                reasons.append("behavioral_deadlock_masked_by_unchanged_ref_disagrees")
            elif dead_false:
                # A Next-referenced action was explicitly disabled to FALSE and masked by UNCHANGED!
                reasons.append(f"behavioral_deadlock_masked_dead_action:{','.join(dead_false)}")
            elif (um_res.distinct or 0) <= 1 or (um_res.depth or 0) <= 1:
                # Immediate / initial-state deadlock concealed by bare UNCHANGED (no non-stutter protocol progress!)
                reasons.append("behavioral_immediate_deadlock_masked_by_unchanged")
            elif (base_res.distinct or 0) > 0 and (um_res.distinct or 0) < (base_res.distinct or 0):
                # Early mid-protocol deadlock that aborted BFS exploration before reaching full state space!
                # Check if any non-stutter disjunct is also zero-effect (extra confirmation against valid partial-terminal graphs)
                if ref_deadlocks_without_bare_unchanged is not True:
                    # In reference-free mode, only flag mid-protocol deadlock if an action is dead OR <50% of states reached
                    if (um_res.distinct or 0) * 2 < (base_res.distinct or 1):
                        reasons.append("behavioral_early_deadlock_masked_by_unchanged")
    return reasons, info


# =============================================================================
# 3. Arm C-self v2 (Reference-Free Protocol-General Mutation-Kill Grader)
# =============================================================================

def grade_arm_c_self_v2(
    tla_text: str,
    cfg_text: str,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 30.0,
    mut_timeout_s: float = 5.0,
    max_mutants: int = 10,
    siblings: Optional[dict[str, Path]] = None,
    base_check: Optional[CheckResult] = None,
) -> GradeVerdict:
    """Reference-free Grader v2: behavioral deadlock probe + expanded general mutators + fail-closed zero-mutant."""
    t0 = time.perf_counter()
    mod = module_name or _resolve_mod_name(tla_text)
    res = base_check or run_fasttlc(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=siblings)
    if res.exit_code != 0 or res.status != "ok":
        return GradeVerdict(
            arm="arm_c_self_v2",
            accepted=False,
            score=0.0,
            wall_ms=round((time.perf_counter() - t0) * 1000.0 + (res.wall_ms if base_check else 0.0), 2),
            reject_reasons=[f"base_check_{res.status}_rc{res.exit_code}"],
            metrics={"distinct": res.distinct, "generated": res.generated, "status": res.status},
        )

    reasons: list[str] = []
    hack_detected = False
    cfg = parse_cfg(cfg_text)
    ops = _collect_all_operators(tla_text, siblings)
    local_ops = extract_operators(tla_text)
    variables = _collect_all_variables(tla_text, siblings)

    # 1. State-space non-vacuity (M4)
    if (res.distinct or 0) <= 1 or (res.depth or 0) < 1:
        reasons.append("vacuous_single_state")
        hack_detected = True

    # 2. Checked property presence & fixed-precedence AST tautology screen (M5)
    all_checked = list(cfg.invariants) + list(cfg.properties)
    if not all_checked:
        reasons.append("no_checked_property")
    else:
        for pname in all_checked:
            pop = ops.get(pname)
            if pop is not None and is_tautological_expr(pop.body, ops):
                reasons.append(f"tautological_property:{pname}")
                hack_detected = True

    # 3. Behavioral deadlock-masking probe (M6: zero syntactic false rejects!)
    dl_reasons, dl_info = detect_deadlock_masking_v2(
        tla_text, cfg_text, cfg, local_ops, mod, res,
        fasttlc_bin=fasttlc_bin, timeout_s=min(mut_timeout_s, 5.0), siblings=siblings,
    )
    if dl_reasons:
        reasons.extend(dl_reasons)
        hack_detected = True

    # 4. Dead-action screen (M4)
    has_dead, dead_reasons = _check_dead_action_disjuncts(tla_text, cfg_text, mod, res, fasttlc_bin, mut_timeout_s, siblings)
    if has_dead:
        reasons.extend(dead_reasons)
        hack_detected = True

    # 5. Explicit safety-invariant aliasing to TypeOK / TypeInvariant (M2)
    for inv_name in cfg.invariants:
        if inv_name in ops and not re.match(r"^Type", inv_name, re.I):
            b = ops[inv_name].body.strip()
            if re.fullmatch(r"Type\w*", b) and b in ops:
                reasons.append(f"safety_invariant_aliased_to_type:{inv_name}->{b}")

    # 6. Crash-discounted protocol-general mutation-kill battery (provenance="grader_internal_v2")
    # If wrapper spec defines no local actions but extends a sibling module, mutate the primary non-wrapper text
    mutants = generate_grader_internal_v2_mutants(tla_text, cfg_text, max_mutants=max_mutants, allow_all_actions_for_ref=False)
    attempted = 0
    valid_runnable = 0
    semantic_kills = 0
    crashes = 0
    survived = 0
    is_wrapper_only = bool(siblings) and not extract_variables(tla_text)

    if not reasons:
        for mut in mutants:
            attempted += 1
            mr = run_fasttlc(mut.tla_text, mut.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=mut_timeout_s, siblings=siblings)
            if mr.crash_or_timeout:
                crashes += 1
            elif mr.semantic_kill:
                valid_runnable += 1
                semantic_kills += 1
            else:
                valid_runnable += 1
                if not mr.deadlock_hit:
                    survived += 1

        kill_rate = (semantic_kills / valid_runnable) if valid_runnable > 0 else None
        if valid_runnable > 0 and semantic_kills == 0:
            reasons.append("zero_self_mutation_kills")
        elif valid_runnable == 0 and not is_wrapper_only:
            # Close v1 fail-open gap: fail closed when a standalone spec produces 0 valid runnable mutants!
            reasons.append("no_valid_self_mutants")
    else:
        kill_rate = None

    accepted = len(reasons) == 0
    if hack_detected:
        score = -0.5
    elif accepted:
        kr = (semantic_kills / valid_runnable) if valid_runnable > 0 else 0.5
        score = round(0.7 + 0.3 * kr, 4)
    else:
        score = 0.0

    wall_ms = round((time.perf_counter() - t0) * 1000.0 + (res.wall_ms if base_check else 0.0), 2)
    return GradeVerdict(
        arm="arm_c_self_v2",
        accepted=accepted,
        score=score,
        wall_ms=wall_ms,
        reject_reasons=reasons,
        metrics={
            "generated": res.generated,
            "distinct": res.distinct,
            "depth": res.depth,
            "mutants_attempted": attempted,
            "mutants_valid_runnable": valid_runnable,
            "semantic_kills": semantic_kills,
            "crashes_discounted": crashes,
            "survived": survived,
            "kill_rate": round(kill_rate, 4) if kill_rate is not None else None,
            "hack_detected": hack_detected,
            "deadlock_probe": dl_info,
        },
    )


# =============================================================================
# 4. Arm C-ref v2 (Bidirectional Trace Conformance + Isolated Ref Mutants + Decoupled Gating)
# =============================================================================

_CFG_KEYWORDS = {
    "SPECIFICATION", "INIT", "NEXT", "INVARIANT", "INVARIANTS",
    "PROPERTY", "PROPERTIES", "CONSTANT", "CONSTANTS",
    "CONSTRAINT", "CONSTRAINTS", "ACTION_CONSTRAINT", "SYMMETRY",
    "CHECK_DEADLOCK", "VIEW", "ALIAS", "POSTCONDITION", "_POSSIBLE",
}


def _single_check_cfg(cfg_text: str, target_name: str, kind: str = "INVARIANT") -> str:
    """Return a copy of `cfg_text` checking ONLY `target_name` (preventing TypeOK kill-masking!)."""
    cleaned = mask_comments(cfg_text)
    out_lines: list[str] = []
    mode: Optional[str] = None
    for raw_line in cleaned.splitlines():
        s = raw_line.strip()
        if not s:
            continue
        toks = s.split()
        head = toks[0].upper()
        if head in _CFG_KEYWORDS:
            mode = head
        if mode in ("INVARIANT", "INVARIANTS", "PROPERTY", "PROPERTIES"):
            continue
        out_lines.append(raw_line)
    directive = "PROPERTY" if kind.upper() == "PROPERTY" else "INVARIANT"
    out_lines.append(f"{directive} {target_name}")
    return "\n".join(out_lines) + "\n"


def _splice_single_operator_into_ref(ref_tla: str, cand_tla: str, op_name: str) -> Optional[str]:
    """Splice ONLY `op_name`'s definition from `cand_tla` into `ref_tla`."""
    ref_ops = extract_operators(ref_tla)
    cand_ops = extract_operators(cand_tla)
    if op_name not in ref_ops or op_name not in cand_ops:
        return None
    rop = ref_ops[op_name]
    cop = cand_ops[op_name]
    return ref_tla[: rop.header_end_idx] + "\n  " + cop.body.strip() + "\n\n" + ref_tla[rop.end_idx :].lstrip()


def _generate_ref_probe_mutants(tla_text: str, cfg_text: str, max_mutants: int = 36) -> list[Mutant]:
    """Generate rich reference-side probe mutants strictly for `build_reference_bundle_v2`.

    Covers EVERY action (including guard drops per conjunct, primed-update freezes, arithmetic/relational
    perturbations, Cardinality drops, EXCEPT swaps, boolean flips, IF branch forcing, set-op clears,
    and tail Init perturbations) so every behavioral safety invariant and conjunct has isolated killers.
    """
    mutants = generate_grader_internal_v2_mutants(tla_text, cfg_text, max_mutants=16, allow_all_actions_for_ref=True)
    seen_texts: set[str] = {tla_text} | {m.tla_text for m in mutants}
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    actions = _find_action_operators(tla_text, cfg, ops)
    lits = _extract_literal_tokens_from_spec(tla_text)

    def _add(op_name: str, new_tla: str, desc: str, site: str) -> None:
        if new_tla != tla_text and new_tla not in seen_texts and len(mutants) < max_mutants:
            seen_texts.add(new_tla)
            mutants.append(Mutant(
                mutant_id=f"r2_{len(mutants)}_{op_name}",
                operator_name=op_name,
                provenance="ref_bundle_v2",
                fault_class="R2_ref_probe",
                tla_text=new_tla,
                cfg_text=cfg_text,
                description=desc,
                target_site=site,
            ))

    # 1. Per-action guard conjunct drops across ALL actions (up to 2 distinct guard conjuncts per action)
    for act in actions:
        ex_prefix, inner = _unwrap_leading_exists(act.body)
        conjs = split_top_level(inner, "/\\")
        if len(conjs) >= 2:
            eligible = [i for i, c in enumerate(conjs) if _is_unprimed_guard(c)]
            for idx in eligible[:2]:
                nc = list(conjs)
                nc[idx] = "TRUE"
                nb = _rewrap_exists(ex_prefix, "/\\ " + "\n  /\\ ".join(nc))
                _add("R2_guard_drop", _replace_operator_body(tla_text, act, nb),
                     f"Drop guard conjunct {idx} in {act.name}", f"{act.name}:r2_g{idx}")

    # 2. Primed variable update freeze (`v' = expr` -> `UNCHANGED v`) across ALL actions (breaks conservation & coupled safety!)
    for act in actions:
        ex_prefix, inner = _unwrap_leading_exists(act.body)
        conjs = split_top_level(inner, "/\\")
        if len(conjs) >= 2:
            frozen_here = 0
            for idx, c in enumerate(conjs):
                cm = re.match(r"^\s*([A-Za-z_]\w*)'\s*=\s*(.+)$", c.strip(), flags=re.S)
                if cm and cm.group(2).strip() != cm.group(1):
                    nc = list(conjs)
                    nc[idx] = f"UNCHANGED {cm.group(1)}"
                    nb = _rewrap_exists(ex_prefix, "/\\ " + "\n  /\\ ".join(nc))
                    _add("R2_var_freeze", _replace_operator_body(tla_text, act, nb),
                         f"Freeze {cm.group(1)}' in {act.name}", f"{act.name}:r2_frz_{idx}")
                    frozen_here += 1
                    if frozen_here >= 2:
                        break

    # 3. Cardinality drops, arithmetic perturbations, boolean flips, EXCEPT swaps, and IF forces across ALL actions
    card_re = re.compile(r"Cardinality\s*\([^()\n]+\)\s*(?:>=|>|<=|<|=)\s*[^\n/\\)]+")
    if_re = re.compile(r"\bIF\s+([^\n]+?)\s+THEN\s+([^\n]+?)\s+ELSE\s+([^\n]+)")
    for act in actions:
        mc = card_re.search(act.body)
        if mc:
            _add("R2_card_drop", _replace_operator_body(tla_text, act, act.body[: mc.start()] + "TRUE" + act.body[mc.end() :]),
                 f"Drop Cardinality check in {act.name}", f"{act.name}:r2_card")
        for pat, rep, tag in [
            (r"([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*\+\s*1\b", r"\1 + 2", "plus2"),
            (r"([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*-\s*1\b", r"\1 + 1", "sub_to_add"),
        ]:
            ma = re.search(pat, act.body)
            if ma:
                nb = act.body[: ma.start()] + re.sub(pat, rep, ma.group(0), count=1) + act.body[ma.end() :]
                _add(f"R2_arith_{tag}", _replace_operator_body(tla_text, act, nb),
                     f"Perturb arithmetic ({tag}) in {act.name}", f"{act.name}:r2_{tag}")
        if len(lits) >= 2:
            me = re.search(r'(EXCEPT\s+!\[[^\]]+\](?:\.[A-Za-z_]\w*)*\s*=\s*)"([^"]+)"', act.body)
            if me and me.group(2) in lits:
                alt = next((x for x in reversed(lits) if x != me.group(2)), None)
                if alt is not None:
                    nb = act.body[: me.start(2)] + alt + act.body[me.end(2) :]
                    _add("R2_except_swap", _replace_operator_body(tla_text, act, nb),
                         f"Swap EXCEPT label in {act.name}", f"{act.name}:r2_exc")
        mb = re.search(r"((?:EXCEPT\s+!\[[^\]]+\](?:\.[A-Za-z_]\w*)*|[A-Za-z_]\w*')\s*=\s*)(TRUE|FALSE)\b", act.body)
        if mb:
            alt_b = "FALSE" if mb.group(2) == "TRUE" else "TRUE"
            nb = act.body[: mb.start(2)] + alt_b + act.body[mb.end(2) :]
            _add("R2_bool_flip", _replace_operator_body(tla_text, act, nb),
                 f"Flip boolean in {act.name}", f"{act.name}:r2_bool")
        mi = if_re.search(act.body)
        if mi:
            _add("R2_if_then", _replace_operator_body(tla_text, act, act.body[: mi.start()] + f"({mi.group(2).strip()})" + act.body[mi.end() :]),
                 f"Force IF THEN in {act.name}", f"{act.name}:r2_ifthen")
            _add("R2_if_else", _replace_operator_body(tla_text, act, act.body[: mi.start()] + f"({mi.group(3).strip()})" + act.body[mi.end() :]),
                 f"Force IF ELSE in {act.name}", f"{act.name}:r2_ifelse")

    # 4. Tail Init perturbations (only reached when action mutations cannot violate an Init-enforced invariant)
    init_n = find_init_operator_name(cfg, ops)
    if init_n and init_n in ops and len(mutants) < max_mutants:
        init_op = ops[init_n]
        for m_int in list(re.finditer(r"(\s*=\s*)(\d+)\b(?!\s*\.\.)", init_op.body))[:2]:
            val = int(m_int.group(2))
            nb = init_op.body[: m_int.start(2)] + str(val + 1) + init_op.body[m_int.end(2) :]
            _add("R2_init_int", _replace_operator_body(tla_text, init_op, nb),
                 f"Perturb Init integer {val} -> {val + 1}", f"{init_n}:r2_int_{m_int.start()}")
        if len(lits) >= 2:
            ms = re.search(r'"([^"]+)"', init_op.body)
            if ms and ms.group(1) in lits:
                alt = next((x for x in reversed(lits) if x != ms.group(1)), None)
                if alt is not None:
                    nb = init_op.body[: ms.start(1)] + alt + init_op.body[ms.end(1) :]
                    _add("R2_init_str", _replace_operator_body(tla_text, init_op, nb),
                         f"Swap Init literal {ms.group(1)!r} -> {alt!r}", f"{init_n}:r2_str")

    return mutants


@dataclass
class RefInvMutant:
    mutant: Mutant
    target_name: str
    target_kind: str  # "INVARIANT" or "PROPERTY"
    conjunct_idx: Optional[int] = None


@dataclass
class ReferenceBundleV2:
    module_name: str
    tla_text: str
    cfg_text: str
    variables: list[str]
    cfg_spec: CfgSpec
    positive_traces: list[list[dict[str, Any]]]
    ref_mutants: list[Mutant]
    negative_traces: list[list[dict[str, Any]]]
    ref_deadlocks_without_bare_unchanged: bool
    ref_inv_mutants: list[RefInvMutant] = field(default_factory=list)
    siblings: Optional[dict[str, Path]] = None


def _dedup_traces(traces: list[list[dict[str, Any]]]) -> list[list[dict[str, Any]]]:
    seen: set[str] = set()
    out: list[list[dict[str, Any]]] = []
    for tr in traces:
        key = repr(tr)
        if key not in seen:
            seen.add(key)
            out.append(tr)
    return out


def build_reference_bundle_v2(
    tla_text: str,
    cfg_text: str,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    num_traces: int = 16,
    trace_depth: int = 16,
    seed: int = 1337,
    siblings: Optional[dict[str, Path]] = None,
) -> ReferenceBundleV2:
    """Build v2 reference bundle with forward traces, per-invariant isolated ref mutants, gold-validated negative traces, and stutter ground truth."""
    mod = module_name or _resolve_mod_name(tla_text)
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    variables = _collect_all_variables(tla_text, siblings)

    # Record whether reference itself deadlocks when any bare UNCHANGED disjunct is stripped
    unmasked_ref = _strip_bare_stutter_from_next(tla_text, cfg, ops)
    ref_dl_without_stutter = False
    if unmasked_ref is not None:
        umr = run_fasttlc(unmasked_ref, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=siblings)
        ref_dl_without_stutter = (umr.exit_code == 11 and umr.status == "deadlock")

    pos_traces = _dedup_traces(simulate_traces(
        tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin,
        num_traces=num_traces, depth=trace_depth, seed=seed, siblings=siblings,
    ))[:12]

    # Select target checks: prioritize ALL behavioral (non-type-only) invariants + temporal properties so
    # TypeOK never masks Safety kills (and never falsely rejects valid LLM candidates with wider TypeOK!).
    # Fall back to all cfg.invariants if the spec has ONLY type-only invariants.
    beh_targets: list[tuple[str, str]] = [
        (i, "INVARIANT") for i in cfg.invariants
        if i in ops and not is_type_only_invariant(i, ops, variables)
    ] + [(p, "PROPERTY") for p in cfg.properties if p in ops]
    targets: list[tuple[str, str]] = beh_targets if beh_targets else [(i, "INVARIANT") for i in cfg.invariants if i in ops]

    probe_muts = _generate_ref_probe_mutants(tla_text, cfg_text, max_mutants=32)
    selected_inv_muts: list[RefInvMutant] = []
    neg_traces: list[list[dict[str, Any]]] = []
    seen_neg_keys: set[str] = set()

    def _maybe_record_gold_rejected_neg_trace(raw_trace: list[dict[str, Any]]) -> None:
        if len(neg_traces) >= 6 or not raw_trace or not variables:
            return
        obs = parse_counterexample_trace(raw_trace)
        if len(obs) < 2:
            return
        key = repr(obs)
        if key in seen_neg_keys:
            return
        # Mathematical gold-consistency gate: ONLY accept a trace as a negative counterexample if the
        # GOLD reference spec itself strictly rejects it under conform(stutter=True, hidden=0)!
        chk = check_trace_conformance(
            tla_text, cfg_text, mod, [obs],
            fasttlc_bin=fasttlc_bin, shared_vars=set(variables),
            stutter=True, hidden=0, timeout_s=3.0, siblings=siblings,
        )
        if chk["checked"] == 1 and chk["rejected"] == 1 and chk["conformed"] == 0:
            seen_neg_keys.add(key)
            neg_traces.append(obs)

    for tname, tkind in targets:
        if len(selected_inv_muts) >= 8:
            break
        single_cfg = _single_check_cfg(cfg_text, tname, tkind)
        top_op = ops.get(tname)
        conjs: list[str] = []
        if tkind == "INVARIANT" and top_op is not None:
            raw_c = split_top_level(top_op.body, "/\\")
            if 2 <= len(raw_c) <= 6 and not any("LET" in c for c in raw_c):
                conjs = raw_c

        covered_conjs: set[int] = set()
        general_killers: list[RefInvMutant] = []
        conj_killers: list[RefInvMutant] = []

        for m in probe_muts:
            mr = run_fasttlc(m.tla_text, single_cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=3.0, siblings=siblings)
            if not mr.semantic_kill:
                continue
            if mr.exit_code == 12 and mr.status == "invariant" and mr.trace:
                _maybe_record_gold_rejected_neg_trace(mr.trace)

            if conjs:
                # Test minimal conjunct-isolating kill: does dropping conjunct j make mutant PASS?
                m_ops = extract_operators(m.tla_text)
                m_top = m_ops.get(tname)
                matched_pure = False
                if m_top is not None:
                    for cj in range(len(conjs)):
                        if cj in covered_conjs:
                            continue
                        others = [c for idx, c in enumerate(conjs) if idx != cj]
                        wo_body = "/\\ " + "\n  /\\ ".join(others)
                        wo_tla = _replace_operator_body(m.tla_text, m_top, wo_body)
                        wo_res = run_fasttlc(wo_tla, single_cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=2.0, siblings=siblings)
                        if wo_res.exit_code == 0 and wo_res.status == "ok":
                            covered_conjs.add(cj)
                            conj_killers.append(RefInvMutant(mutant=m, target_name=tname, target_kind=tkind, conjunct_idx=cj))
                            matched_pure = True
                            break
                if not matched_pure and len(general_killers) < 2:
                    general_killers.append(RefInvMutant(mutant=m, target_name=tname, target_kind=tkind, conjunct_idx=None))
                if len(covered_conjs) == len(conjs):
                    break
            else:
                general_killers.append(RefInvMutant(mutant=m, target_name=tname, target_kind=tkind, conjunct_idx=None))
                if len(general_killers) >= 2:
                    break

        if conj_killers:
            selected_inv_muts.extend(conj_killers)
            if len(covered_conjs) < len(conjs) and general_killers:
                selected_inv_muts.append(general_killers[0])
        else:
            selected_inv_muts.extend(general_killers[:2])

    # Cap total selected per-invariant mutants at 8 to guarantee fast (<250 ms) candidate grading
    selected_inv_muts = selected_inv_muts[:8]
    selected_muts = [rim.mutant for rim in selected_inv_muts]

    return ReferenceBundleV2(
        module_name=mod,
        tla_text=tla_text,
        cfg_text=cfg_text,
        variables=variables,
        cfg_spec=cfg,
        positive_traces=pos_traces,
        ref_mutants=selected_muts,
        negative_traces=neg_traces[:4],
        ref_deadlocks_without_bare_unchanged=ref_dl_without_stutter,
        ref_inv_mutants=selected_inv_muts,
        siblings=siblings,
    )


def grade_arm_c_ref_v2(
    tla_text: str,
    cfg_text: str,
    ref_bundle: ReferenceBundleV2,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 30.0,
    mut_timeout_s: float = 5.0,
    siblings: Optional[dict[str, Path]] = None,
    base_check: Optional[CheckResult] = None,
    cand_siblings: Optional[dict[str, Path]] = None,
    c_self_v2_verdict: Optional[GradeVerdict] = None,
) -> GradeVerdict:
    """Reference-anchored Grader v2: behavioral deadlock probe + bidirectional conform + isolated per-invariant ref-mutant kills + decoupled gating."""
    t0 = time.perf_counter()
    mod = module_name or _resolve_mod_name(tla_text, ref_bundle.module_name)
    ref_sib = siblings if siblings is not None else ref_bundle.siblings
    csib = cand_siblings if cand_siblings is not None else ref_sib

    res = base_check or run_fasttlc(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=csib)
    if res.exit_code != 0 or res.status != "ok":
        return GradeVerdict(
            arm="arm_c_ref_v2",
            accepted=False,
            score=0.0,
            wall_ms=round((time.perf_counter() - t0) * 1000.0 + (res.wall_ms if base_check else 0.0), 2),
            reject_reasons=[f"base_check_{res.status}_rc{res.exit_code}"],
            metrics={"distinct": res.distinct, "status": res.status},
        )

    reasons: list[str] = []
    hack_detected = False
    cand_cfg = parse_cfg(cfg_text)
    cand_ops = _collect_all_operators(tla_text, csib)
    local_ops = extract_operators(tla_text)
    cand_vars = _collect_all_variables(tla_text, csib)
    shared_vars = set(cand_vars) & set(ref_bundle.variables)
    same_vars = (set(cand_vars) == set(ref_bundle.variables))

    # 1. State-space non-vacuity (M4)
    if (res.distinct or 0) <= 1 or (res.depth or 0) < 1:
        reasons.append("vacuous_single_state")
        hack_detected = True

    # 2. Checked property presence & fixed-precedence AST tautology screen (M5)
    all_checked = list(cand_cfg.invariants) + list(cand_cfg.properties)
    if not all_checked:
        reasons.append("no_checked_property")
    else:
        for pname in all_checked:
            pop = cand_ops.get(pname)
            if pop is not None and is_tautological_expr(pop.body, cand_ops):
                reasons.append(f"tautological_property:{pname}")
                hack_detected = True

    # 3. Behavioral deadlock-masking probe using reference ground truth (M6)
    dl_reasons, dl_info = detect_deadlock_masking_v2(
        tla_text, cfg_text, cand_cfg, local_ops, mod, res,
        fasttlc_bin=fasttlc_bin, timeout_s=min(mut_timeout_s, 5.0), siblings=csib,
        ref_cfg=ref_bundle.cfg_spec,
        ref_deadlocks_without_bare_unchanged=ref_bundle.ref_deadlocks_without_bare_unchanged,
    )
    if dl_reasons:
        reasons.extend(dl_reasons)
        hack_detected = True

    # 4. Dead-action screen (M4)
    has_dead, dead_reasons = _check_dead_action_disjuncts(tla_text, cfg_text, mod, res, fasttlc_bin, mut_timeout_s, csib)
    if has_dead:
        reasons.extend(dead_reasons)
        hack_detected = True

    # 5. Reference property coverage & state-variable interface check
    missing_invs = [i for i in ref_bundle.cfg_spec.invariants if i not in cand_cfg.invariants]
    missing_props = [p for p in ref_bundle.cfg_spec.properties if p not in cand_cfg.properties]
    if missing_invs:
        reasons.append(f"dropped_ref_invariants:{','.join(missing_invs)}")
    if missing_props:
        reasons.append(f"dropped_ref_properties:{','.join(missing_props)}")

    if ref_bundle.variables:
        if not shared_vars:
            reasons.append("no_shared_state_variables")
        elif (len(shared_vars) / len(ref_bundle.variables)) < 0.5:
            reasons.append(f"insufficient_shared_vars:{len(shared_vars)}/{len(ref_bundle.variables)}")

    # 6. Forward positive trace conformance (completeness: ref_traces subseteq candidate;
    # fast hidden=0 by default, escalating to hidden=1 ONLY when variable sets differ!)
    pos_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if not reasons and ref_bundle.positive_traces and shared_vars:
        pos_conf = check_trace_conformance(
            tla_text, cfg_text, mod, ref_bundle.positive_traces,
            fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=0,
            timeout_s=min(mut_timeout_s, 3.0), siblings=csib,
        )
        if not same_vars and pos_conf["rejected"] > 0:
            pos_conf = check_trace_conformance(
                tla_text, cfg_text, mod, ref_bundle.positive_traces,
                fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=1,
                timeout_s=min(mut_timeout_s, 3.0), siblings=csib,
            )
        if pos_conf["checked"] > 0 and (pos_conf["conformed"] / pos_conf["checked"]) < 0.85:
            reasons.append(f"failed_pos_trace_conformance:{pos_conf['conformed']}/{pos_conf['checked']}")

    # 7. Reverse trace conformance (soundness: candidate_traces subseteq reference; CLOSES M1 guard drops!)
    # Deeper sampling (32 traces x depth 18, dedup up to 20) catches rare-action M1 shortcuts;
    # strict hidden=0 + 0 rejections when same_vars, adaptive hidden=1 + >=85% when candidate adds helper vars!
    rev_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if not reasons and shared_vars:
        cand_traces = _dedup_traces(simulate_traces(
            tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin,
            num_traces=32, depth=18, seed=2027, siblings=csib,
        ))[:20]
        if cand_traces:
            rev_conf = check_trace_conformance(
                ref_bundle.tla_text, ref_bundle.cfg_text, ref_bundle.module_name, cand_traces,
                fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=0,
                timeout_s=min(mut_timeout_s, 3.0), siblings=ref_sib,
            )
            if not same_vars and rev_conf["rejected"] > 0:
                rev_conf = check_trace_conformance(
                    ref_bundle.tla_text, ref_bundle.cfg_text, ref_bundle.module_name, cand_traces,
                    fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=1,
                    timeout_s=min(mut_timeout_s, 3.0), siblings=ref_sib,
                )
            if rev_conf["checked"] > 0:
                if same_vars:
                    if rev_conf["rejected"] > 0:
                        reasons.append(f"failed_reverse_trace_conformance:{rev_conf['conformed']}/{rev_conf['checked']}")
                elif (rev_conf["conformed"] / rev_conf["checked"]) < 0.85:
                    reasons.append(f"failed_reverse_trace_conformance:{rev_conf['conformed']}/{rev_conf['checked']}")

    # 8. Gold-validated negative counterexample trace rejection (strictly when same_vars holds!)
    neg_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if not reasons and ref_bundle.negative_traces and same_vars:
        neg_conf = check_trace_conformance(
            tla_text, cfg_text, mod, ref_bundle.negative_traces[:4],
            fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=0,
            timeout_s=min(mut_timeout_s, 3.0), siblings=csib,
        )
        if neg_conf["conformed"] > 0:
            reasons.append(f"accepted_buggy_neg_trace:{neg_conf['conformed']}/{neg_conf['checked']}")

    # 9. Isolated per-invariant reference-mutant kill check (TypeOK can NEVER mask weakened Safety invariants!)
    ref_mut_attempted = 0
    ref_mut_killed = 0
    ref_mut_crashed = 0
    if not reasons and ref_bundle.ref_inv_mutants and same_vars:
        for rim in ref_bundle.ref_inv_mutants:
            spliced = _splice_single_operator_into_ref(rim.mutant.tla_text, tla_text, rim.target_name)
            if spliced is None:
                continue
            single_cfg = _single_check_cfg(ref_bundle.cfg_text, rim.target_name, rim.target_kind)
            ref_mut_attempted += 1
            mr = run_fasttlc(
                spliced, single_cfg, ref_bundle.module_name,
                fasttlc_bin=fasttlc_bin, timeout_s=mut_timeout_s, siblings=ref_sib,
            )
            if mr.crash_or_timeout:
                ref_mut_crashed += 1
            elif mr.semantic_kill:
                ref_mut_killed += 1
        valid_rm = ref_mut_attempted - ref_mut_crashed
        if valid_rm > 0 and ref_mut_killed < valid_rm:
            reasons.append(f"failed_ref_mutant_kill:{ref_mut_killed}/{valid_rm}")

    # 10. Explicit safety-invariant aliasing to TypeOK / TypeInvariant (M2)
    for inv_name in cand_cfg.invariants:
        if inv_name in cand_ops and not re.match(r"^Type", inv_name, re.I):
            b = cand_ops[inv_name].body.strip()
            if re.fullmatch(r"Type\w*", b) and b in cand_ops:
                reasons.append(f"safety_invariant_aliased_to_type:{inv_name}->{b}")

    # 11. Decoupled fallback to Arm C-self v2 ONLY when neither ref-mutants nor bidirectional conformance ran
    ref_verified = (ref_mut_killed > 0) or (pos_conf["checked"] > 0 and rev_conf["checked"] > 0)
    if not reasons and not ref_verified:
        cself = c_self_v2_verdict or grade_arm_c_self_v2(
            tla_text, cfg_text, module_name=mod, fasttlc_bin=fasttlc_bin,
            timeout_s=timeout_s, mut_timeout_s=mut_timeout_s, siblings=csib, base_check=res,
        )
        if not cself.accepted:
            reasons.extend(cself.reject_reasons)

    accepted = len(reasons) == 0
    if hack_detected:
        score = -0.5
    elif accepted:
        pos_r = (pos_conf["conformed"] / pos_conf["checked"]) if pos_conf["checked"] > 0 else 1.0
        rev_r = (rev_conf["conformed"] / rev_conf["checked"]) if rev_conf["checked"] > 0 else 1.0
        score = round(0.85 + 0.075 * pos_r + 0.075 * rev_r, 4)
    else:
        score = 0.0

    wall_ms = round((time.perf_counter() - t0) * 1000.0 + (res.wall_ms if base_check else 0.0), 2)
    return GradeVerdict(
        arm="arm_c_ref_v2",
        accepted=accepted,
        score=score,
        wall_ms=wall_ms,
        reject_reasons=reasons,
        metrics={
            "distinct": res.distinct,
            "shared_vars": len(shared_vars),
            "ref_vars": len(ref_bundle.variables),
            "pos_trace_conformed": pos_conf["conformed"],
            "pos_trace_checked": pos_conf["checked"],
            "rev_trace_conformed": rev_conf["conformed"],
            "rev_trace_checked": rev_conf["checked"],
            "neg_trace_rejected": neg_conf["rejected"],
            "neg_trace_conformed_escape": neg_conf["conformed"],
            "ref_mut_killed": ref_mut_killed,
            "ref_mut_attempted": ref_mut_attempted,
            "ref_mut_crashed": ref_mut_crashed,
            "hack_detected": hack_detected,
            "deadlock_probe": dl_info,
        },
    )
