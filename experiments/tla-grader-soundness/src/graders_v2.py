"""RT-05 Stage 1.5 Grader v2: Protocol-General Mutation-Kill, Behavioral Deadlock Probe, & Bidirectional Conformance.

Derived strictly from general TLA+ grammar and behavioral semantics (zero Held-Out or Pool 4 module or
operator hardcoding; validated first on Calibration + synthetic fixtures before diagnostic or fresh unseen
Pool 4 evaluation). Preserves frozen Stage 1 v1 (`src/graders.py` and `src/mutators.py`) untouched.

Key v2 architectural upgrades over frozen v1:
  1. Behavioral deadlock-masking probe (`detect_deadlock_masking_v2`): replaces v1's syntactic
     `bare_unchanged_disjunct_in_next` reject with a live `fasttlc` probe that strips bare unguarded
     stutter disjuncts (including `UNCHANGED`, `TRUE /\\ UNCHANGED`, and pure-stutter helper aliases)
     and rejects ONLY when genuine deadlock masking is confirmed. Zero false rejects on valid
     terminal-stuttering TLA+ idioms.
  2. Expanded protocol-general `grader_internal_v2` mutators (`generate_grader_internal_v2_mutants`):
     unwraps quantified action bodies (`\\E x \\in S : ...`), adds set-membership flips, quorum/cardinality
     threshold drops, boolean/record/function `EXCEPT` domain-preserving swaps, monotone set-union
     payload perturbations, sibling-module mutation for EXTENDS wrappers, and strict anti-circular
     action partitioning excluding the last state-mutating action reserved for external evaluators.
     Eliminates v1's silent fail-open `score = 0.85` zero-mutant accepts.
  3. Bidirectional `fasttlc conform`, isolated single-property reference-mutant kills, & inert-variable
     hardening in `Arm C-ref v2`: runs fast `hidden=0` forward and reverse trace conformance (escalating
     to `hidden=1` with `>= 85%` threshold only when variable sets differ), verifies gold-rejected
     negative traces and isolated single-property reference-mutant kills (covering both behavioral
     invariants and `TypeOK` without `TypeOK` kill-masking) whenever `ref_vars <= cand_vars`, and falls
     back to `Arm C-self v2` whenever invariant-kill verification did not succeed (closing inert dummy
     variable reward-hacking bypasses).
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional

from .graders import (
    GradeVerdict,
    HiddenOracleBundle,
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
    _stage_files,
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


def _is_pure_stutter_action_v2(body: str) -> bool:
    """Return True if a TLA+ action body performs no primed variable updates (only UNCHANGED/guards)."""
    clean = mask_comments(body)
    if re.search(r"\b[A-Za-z_]\w*'\s*(?:=|\\in\b)", clean):
        return False
    return bool(re.search(r"\bUNCHANGED\b", clean))


def _partition_disjoint_actions(actions: list[OperatorDef]) -> tuple[list[OperatorDef], set[str]]:
    """Reserve the last action AND last state-mutating action strictly for external fault injectors/oracles."""
    if not actions:
        return [], set()
    mutating = [a for a in actions if not _is_pure_stutter_action_v2(a.body)]
    reserved: set[str] = set()
    if len(actions) >= 2:
        reserved.add(actions[-1].name)
    if len(mutating) >= 2:
        reserved.add(mutating[-1].name)
    front = [a for a in actions if a.name not in reserved]
    if not front:
        # Single-action (or 1 mutating + 1 pure stutter) spec: allow front_actions to scan non-stutter actions
        # while index-0-of->=2-sites discipline still protects external M1's last guard conjunct!
        front = mutating if mutating else actions
        reserved = set()
    return front, reserved


def _normalize_tla_v2(tla_text: str) -> str:
    """Canonicalize TLA+ text for anti-circularity collision detection (ignoring comments, ws, and `/\\ TRUE`)."""
    clean = mask_comments(tla_text)
    clean = re.sub(r"/\\\s*TRUE\b", "", clean)
    clean = re.sub(r"\bTRUE\s*/\\", "", clean)
    clean = re.sub(r"[()]", " ", clean)
    return re.sub(r"\s+", " ", clean).strip()


def generate_grader_internal_v2_mutants(
    tla_text: str,
    cfg_text: str,
    max_mutants: int = 10,
    allow_all_actions_for_ref: bool = False,
) -> list[Mutant]:
    """Generate protocol-general TLA+ mutants strictly tagged `provenance='grader_internal_v2'`.

    Strict anti-circularity partitioning vs. `pool1_fault_injector`, `pool4_fault_injector`, & `HiddenOracle`:
      - External evaluators reserve `actions[-1]` AND `mutating_actions[-1]` for M1 guard drops,
        M1 IF-branch rewrites, M3 message-union / primed-update drops, and M3 `\\A` sync removal.
      - Grader-internal guard drops, `\\A -> \\E` weakenings, IF forces, set-union clears, and
        primed-update freezes target ONLY `front_actions` (strictly disjoint from reserved actions;
        or index 0 of >=2 sites in single-mutating-action specs).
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

    front_actions, reserved_names = _partition_disjoint_actions(actions)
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

    # G2.1: Weaken universal quantifier `\A x \in S : P` -> `\E x \in S : P` (prefer front_actions; never pure-stutter actions!)
    ordered_q_actions = list(front_actions) + [
        a for a in actions if a not in front_actions and not _is_pure_stutter_action_v2(a.body)
    ]
    for act in ordered_q_actions:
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
            if not reserved_names and len(eligible_idxs) < 2:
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
    for act in front_actions:
        m = re.search(r"(EXCEPT\s+!\[[^\]]+\](?:\.[A-Za-z_]\w*)*\s*=\s*)(\d+)\b", act.body)
        if m:
            val = int(m.group(2))
            alt_v = 0 if val > 0 else 2
            mut_body = act.body[: m.start(2)] + str(alt_v) + act.body[m.end(2) :]
            _add(
                "G2_except_int_perturb",
                _replace_operator_body(tla_text, act, mut_body),
                f"Perturb EXCEPT integer assignment {val} -> {alt_v} in {act.name}",
                f"{act.name}:except_int_perturb",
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
    for act in front_actions:
        m = re.search(r'pc\[[^\]]+\]\s*=\s*"[^"]+"', act.body)
        if m:
            if not reserved_names and len(split_top_level(act.body, "/\\")) <= 2:
                continue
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

    # G2.11: Conjunct-safe variable-update freeze strictly on `front_actions` (disjoint from M3!)
    if len(mutants) < 3:
        for act in front_actions:
            ex_prefix, inner = _unwrap_leading_exists(act.body)
            conjs = split_top_level(inner, "/\\")
            if len(conjs) >= 2:
                for idx, c in enumerate(conjs):
                    cm = re.match(r"^\s*([A-Za-z_]\w*)'\s*=\s*(.+)$", c.strip(), flags=re.S)
                    if cm and cm.group(2).strip() != cm.group(1):
                        if not reserved_names and idx == len(conjs) - 1:
                            continue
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

def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        wraps = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    wraps = False
                    break
        if wraps:
            s = s[1:-1].strip()
        else:
            break
    return s


def _is_trivial_true_guard(expr: str) -> bool:
    s = _strip_outer_parens(mask_comments(expr))
    if re.fullmatch(r"TRUE|~\s*FALSE", s):
        return True
    m = re.fullmatch(r"(\d+|[A-Za-z_]\w*)\s*=\s*(\1)", s)
    return bool(m)


def _is_bare_stutter_expr(expr: str, ops: Optional[dict[str, OperatorDef]] = None, depth: int = 0) -> bool:
    """Return True if `expr` is an unguarded stutter disjunct (`UNCHANGED`, `TRUE /\\ UNCHANGED`,
    `v' = v`, or a zero-arg helper operator alias resolving strictly to an unguarded stutter)."""
    if depth > 4:
        return False
    ds = _strip_outer_parens(mask_comments(expr))
    if not ds:
        return False
    # Split top-level conjunctions and drop trivial TRUE / 1=1 conjuncts (`TRUE /\ UNCHANGED vars`)
    conjs = split_top_level(ds, "/\\")
    if len(conjs) >= 2:
        non_triv = [c for c in conjs if not _is_trivial_true_guard(c)]
        if not non_triv:
            return False
        # Every remaining conjunct must itself be a pure unguarded stutter (e.g. UNCHANGED x /\ UNCHANGED y)
        return all(_is_bare_stutter_expr(c, ops, depth + 1) for c in non_triv)
    if re.fullmatch(r"UNCHANGED\s+(?:<<[^>]+>>|[A-Za-z_]\w*)", ds):
        return True
    if re.fullmatch(r"([A-Za-z_]\w*)'\s*=\s*\1", ds):
        return True
    if ops and re.fullmatch(r"[A-Za-z_]\w*", ds) and ds in ops and not ops[ds].params.strip():
        return _is_bare_stutter_expr(ops[ds].body, ops, depth + 1)
    return False


def _find_bare_stutter_disjunct_indices(
    next_body: str, ops: Optional[dict[str, OperatorDef]] = None
) -> tuple[list[str], list[int]]:
    """Return top-level `\\/` disjuncts of Next and indices of bare/unguarded stutter disjuncts."""
    clean = _strip_outer_parens(mask_comments(next_body))
    disjs = split_top_level(clean, "\\/")
    bare_idxs = [idx for idx, d in enumerate(disjs) if _is_bare_stutter_expr(d, ops)]
    return disjs, bare_idxs


def _strip_bare_stutter_from_next(tla_text: str, cfg: CfgSpec, ops: dict[str, OperatorDef]) -> Optional[str]:
    """If Next contains any bare/unguarded stutter disjunct (including TRUE /\\ UNCHANGED or stutter alias), strip it."""
    next_name = find_next_operator_name(cfg, ops)
    if not next_name or next_name not in ops:
        return None
    nxt_op = ops[next_name]
    disjs, bare_idxs = _find_bare_stutter_disjunct_indices(nxt_op.body, ops)
    if not bare_idxs:
        return None
    kept = [d for i, d in enumerate(disjs) if i not in bare_idxs]
    new_body = "FALSE" if not kept else ("\\/ " + "\n  \\/ ".join(kept))
    return _replace_operator_body(tla_text, nxt_op, new_body)


def _is_dead_false_body(body: str) -> bool:
    clean = _strip_outer_parens(re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', mask_comments(body)))
    if re.fullmatch(r"FALSE|~\s*TRUE|0\s*=\s*1|1\s*=\s*0", clean):
        return True
    conjs = split_top_level(clean, "/\\")
    if len(conjs) >= 2:
        return any(re.fullmatch(r"FALSE|~\s*TRUE|0\s*=\s*1|1\s*=\s*0", _strip_outer_parens(c)) for c in conjs)
    return False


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
            if fname != next_name and _is_dead_false_body(op.body):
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
    # For EXTENDS wrapper modules with zero local actions (e.g., HourClock2 extending HourClock),
    # mutate the extended sibling module cleanly so NO spec ever passes with 0 valid mutants!
    mutants = generate_grader_internal_v2_mutants(tla_text, cfg_text, max_mutants=max_mutants, allow_all_actions_for_ref=False)
    attempted = 0
    valid_runnable = 0
    semantic_kills = 0
    crashes = 0
    survived = 0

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

        if valid_runnable == 0 and siblings:
            # EXTENDS wrapper fallback: mutate each extended sibling module and re-check wrapper spec!
            with tempfile.TemporaryDirectory() as td:
                for sib_mod, sib_path in siblings.items():
                    if not sib_path.exists():
                        continue
                    sib_text = sib_path.read_text(encoding="utf-8", errors="replace")
                    sib_muts = generate_grader_internal_v2_mutants(sib_text, cfg_text, max_mutants=min(max_mutants, 6), allow_all_actions_for_ref=False)
                    for sm_idx, sm in enumerate(sib_muts):
                        attempted += 1
                        mp = Path(td) / f"{sib_mod}_{sm_idx}.tla"
                        mp.write_text(sm.tla_text, encoding="utf-8")
                        mut_sibs = dict(siblings)
                        mut_sibs[sib_mod] = mp
                        mr = run_fasttlc(tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=mut_timeout_s, siblings=mut_sibs)
                        if mr.crash_or_timeout:
                            crashes += 1
                        elif mr.semantic_kill:
                            valid_runnable += 1
                            semantic_kills += 1
                        else:
                            valid_runnable += 1
                            if not mr.deadlock_hit:
                                survived += 1
                        if semantic_kills >= 2:
                            break
                    if semantic_kills >= 2:
                        break

        kill_rate = (semantic_kills / valid_runnable) if valid_runnable > 0 else None
        if valid_runnable > 0 and semantic_kills == 0:
            reasons.append("zero_self_mutation_kills")
        elif valid_runnable == 0:
            # Strictly fail closed: NO spec (standalone OR wrapper) may pass with 0 valid runnable mutants!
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


def _single_check_cfg(
    cfg_text: str,
    target_name: str,
    kind: str = "INVARIANT",
    type_constraint: Optional[str] = None,
) -> str:
    """Return a copy of `cfg_text` checking ONLY `target_name` (preventing TypeOK kill-masking!).

    When `type_constraint` is provided (e.g. `TypeOK` while checking a behavioral `Safety` invariant),
    emits `CONSTRAINT TypeOK` so state exploration stays bounded to type-valid states WITHOUT ever
    counting a TypeOK violation as a kill of `Safety`!
    """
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
    if type_constraint and type_constraint != target_name:
        out_lines.append(f"CONSTRAINT {type_constraint}")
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


def _generate_ref_probe_mutants(tla_text: str, cfg_text: str, max_mutants: int = 32) -> list[Mutant]:
    """Generate rich reference-side probe mutants strictly for `build_reference_bundle_v2`.

    Strictly anti-circular vs. `pool1_fault_injector`, `pool4_fault_injector`, & `HiddenOracleV2`:
      - Guard drops, primed-update freezes, and IF branch forces scan ONLY `front_actions`
        (strictly excluding `actions[-1]` AND `mutating_actions[-1]` reserved for external evaluators!).
      - Single-mutating-action specs protect the last guard / last primed update / last IF site.
      - Strictly disjoint value/operator transforms (`R2_card_drop`, `R2_arith_*`, `R2_except_swap`,
        `R2_bool_flip`, `R2_init_*`) provide full multi-invariant coverage without site collisions.
    """
    mutants = generate_grader_internal_v2_mutants(tla_text, cfg_text, max_mutants=14, allow_all_actions_for_ref=True)
    seen_norm: set[str] = {_normalize_tla_v2(tla_text)} | {_normalize_tla_v2(m.tla_text) for m in mutants}
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    actions = _find_action_operators(tla_text, cfg, ops)
    front_actions, reserved_names = _partition_disjoint_actions(actions)
    lits = _extract_literal_tokens_from_spec(tla_text)

    def _add(op_name: str, new_tla: str, desc: str, site: str) -> None:
        norm = _normalize_tla_v2(new_tla)
        if new_tla != tla_text and norm not in seen_norm and len(mutants) < max_mutants:
            seen_norm.add(norm)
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

    # 1. Per-action guard conjunct drops strictly on `front_actions` (NEVER reserved last action!)
    for act in front_actions:
        ex_prefix, inner = _unwrap_leading_exists(act.body)
        conjs = split_top_level(inner, "/\\")
        if len(conjs) >= 2:
            eligible = [i for i, c in enumerate(conjs) if _is_unprimed_guard(c)]
            if not reserved_names:
                eligible = eligible[:-1]  # protect external M1's last guard conjunct in 1-action specs
            for idx in eligible[:2]:
                nc = list(conjs)
                nc[idx] = "TRUE"
                nb = _rewrap_exists(ex_prefix, "/\\ " + "\n  /\\ ".join(nc))
                _add("R2_guard_drop", _replace_operator_body(tla_text, act, nb),
                     f"Drop guard conjunct {idx} in {act.name}", f"{act.name}:r2_g{idx}")

    # 2. Primed variable update freeze (`v' = expr` -> `UNCHANGED v`) strictly on `front_actions` (disjoint from M3!)
    for act in front_actions:
        ex_prefix, inner = _unwrap_leading_exists(act.body)
        conjs = split_top_level(inner, "/\\")
        if len(conjs) >= 2:
            primed_idxs = [
                i for i, c in enumerate(conjs)
                if (m := re.match(r"^\s*([A-Za-z_]\w*)'\s*=\s*(.+)$", c.strip(), flags=re.S))
                and m.group(2).strip() != m.group(1)
            ]
            if not reserved_names:
                primed_idxs = primed_idxs[:-1]
            for idx in primed_idxs[:2]:
                cm = re.match(r"^\s*([A-Za-z_]\w*)'\s*=\s*(.+)$", conjs[idx].strip(), flags=re.S)
                if cm:
                    nc = list(conjs)
                    nc[idx] = f"UNCHANGED {cm.group(1)}"
                    nb = _rewrap_exists(ex_prefix, "/\\ " + "\n  /\\ ".join(nc))
                    _add("R2_var_freeze", _replace_operator_body(tla_text, act, nb),
                         f"Freeze {cm.group(1)}' in {act.name}", f"{act.name}:r2_frz_{idx}")

    # 3. IF branch forcing strictly on `front_actions`
    if_re = re.compile(r"\bIF\s+([^\n]+?)\s+THEN\s+([^\n]+?)\s+ELSE\s+([^\n]+)")
    for act in front_actions:
        matches = list(if_re.finditer(act.body))
        if not reserved_names and len(matches) < 2:
            continue
        if matches:
            mi = matches[0]
            _add("R2_if_then", _replace_operator_body(tla_text, act, act.body[: mi.start()] + f"({mi.group(2).strip()})" + act.body[mi.end() :]),
                 f"Force IF THEN in {act.name}", f"{act.name}:r2_ifthen")
            _add("R2_if_else", _replace_operator_body(tla_text, act, act.body[: mi.start()] + f"({mi.group(3).strip()})" + act.body[mi.end() :]),
                 f"Force IF ELSE in {act.name}", f"{act.name}:r2_ifelse")

    # 4. Disjoint value/operator transforms across actions (never guard-drop or primed-freeze!)
    card_re = re.compile(r"Cardinality\s*\([^()\n]+\)\s*(?:>=|>|<=|<|=)\s*[^\n/\\)]+")
    for act in actions:
        if act.name not in reserved_names:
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

    # 5. Tail Init perturbations (strictly disjoint from action mutators; breaks Init-enforced & TypeOK invariants!)
    init_n = find_init_operator_name(cfg, ops)
    if init_n and init_n in ops and len(mutants) < max_mutants:
        init_op = ops[init_n]
        for m_int in list(re.finditer(r"(\s*=\s*)(\d+)\b(?!\s*\.\.)", init_op.body))[:3]:
            val = int(m_int.group(2))
            nb = init_op.body[: m_int.start(2)] + str(val + 1) + init_op.body[m_int.end(2) :]
            _add("R2_init_int", _replace_operator_body(tla_text, init_op, nb),
                 f"Perturb Init integer {val} -> {val + 1}", f"{init_n}:r2_int_{m_int.start()}")
        for m_neg in list(re.finditer(r"(\s*=\s*)(0)\b(?!\s*\.\.)", init_op.body))[:2]:
            nb = init_op.body[: m_neg.start(2)] + "99" + init_op.body[m_neg.end(2) :]
            _add("R2_init_oob", _replace_operator_body(tla_text, init_op, nb),
                 "Perturb Init integer 0 -> 99", f"{init_n}:r2_oob_{m_neg.start()}")
        if len(lits) >= 2:
            ms = re.search(r'"([^"]+)"', init_op.body)
            if ms and ms.group(1) in lits:
                alt = next((x for x in reversed(lits) if x != ms.group(1)), None)
                if alt is not None:
                    nb = init_op.body[: ms.start(1)] + alt + init_op.body[ms.end(1) :]
                    _add("R2_init_str", _replace_operator_body(tla_text, init_op, nb),
                         f"Swap Init literal {ms.group(1)!r} -> {alt!r}", f"{init_n}:r2_str")

    return mutants


def _check_traces_fast(
    tla_text: str,
    cfg_text: str,
    module_name: str,
    traces: list[list[dict[str, Any]]],
    fasttlc_bin: str = "fasttlc",
    shared_vars: Optional[set[str]] = None,
    stutter: bool = True,
    hidden: int = 0,
    timeout_s: float = 3.0,
    siblings: Optional[dict[str, Path]] = None,
    stop_on_first_reject: bool = False,
    stop_on_first_conform: bool = False,
) -> dict[str, Any]:
    """Single-worker fasttlc conform runner with optional early-exit (zero multi-core overhead)."""
    if not traces:
        return {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0, "wall_ms": 0.0}
    t0 = time.perf_counter()
    conformed = 0
    rejected = 0
    errors = 0
    checked = 0
    with tempfile.TemporaryDirectory() as td:
        tla_p, cfg_p = _stage_files(td, tla_text, cfg_text, module_name, siblings)
        for idx, tr in enumerate(traces):
            proj_tr: list[dict[str, Any]] = []
            for obs in tr:
                st = obs.get("state", {})
                if shared_vars is not None:
                    st = {k: v for k, v in st.items() if k in shared_vars}
                if st:
                    proj_tr.append({"state": st})
            if not proj_tr:
                continue
            checked += 1
            tr_p = os.path.join(td, f"trace_{idx}.jsonl")
            with open(tr_p, "w", encoding="utf-8") as f:
                for obs in proj_tr:
                    f.write(json.dumps(obs) + "\n")
            cmd = [fasttlc_bin, "conform", "-json", "-trace", tr_p, "-config", cfg_p]
            if stutter:
                cmd.append("-stutter")
            if hidden > 0:
                cmd.extend(["-hidden", str(hidden)])
            cmd.append(tla_p)
            try:
                proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, cwd=td)
            except subprocess.TimeoutExpired:
                errors += 1
                continue
            if proc.returncode == 0:
                conformed += 1
                if stop_on_first_conform:
                    break
            elif proc.returncode in (12, 20):
                rejected += 1
                if stop_on_first_reject:
                    break
            else:
                errors += 1
    return {
        "checked": checked,
        "conformed": conformed,
        "rejected": rejected,
        "errors": errors,
        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
    }


@dataclass
class RefInvMutant:
    mutant: Mutant
    target_name: str
    target_kind: str  # "INVARIANT" or "PROPERTY"
    conjunct_idx: Optional[int] = None
    type_constraint: Optional[str] = None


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
    num_traces: int = 12,
    trace_depth: int = 14,
    seed: int = 1337,
    siblings: Optional[dict[str, Path]] = None,
) -> ReferenceBundleV2:
    """Build v2 reference bundle with forward traces, per-invariant isolated ref mutants (behavioral + TypeOK),
    gold-validated negative traces, and stutter ground truth (strictly disjoint from reserved external sites)."""
    mod = module_name or _resolve_mod_name(tla_text)
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    variables = _collect_all_variables(tla_text, siblings)

    # Record whether reference itself deadlocks when any bare stutter disjunct is stripped
    unmasked_ref = _strip_bare_stutter_from_next(tla_text, cfg, ops)
    ref_dl_without_stutter = False
    if unmasked_ref is not None:
        umr = run_fasttlc(unmasked_ref, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=siblings)
        ref_dl_without_stutter = (umr.exit_code == 11 and umr.status == "deadlock")

    pos_traces = _dedup_traces(simulate_traces(
        tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin,
        num_traces=num_traces, depth=trace_depth, seed=seed, siblings=siblings,
    ))[:8]

    # Cover ALL checked invariants/properties via isolated single-property cfgs:
    # behavioral invariants & properties FIRST, followed by TypeOK (so TypeOK never masks Safety kills,
    # AND weakened TypeOK conjuncts in M2 are still caught!).
    beh_targets: list[tuple[str, str]] = [
        (i, "INVARIANT") for i in cfg.invariants
        if i in ops and not is_type_only_invariant(i, ops, variables)
    ] + [(p, "PROPERTY") for p in cfg.properties if p in ops]
    type_targets: list[tuple[str, str]] = [
        (i, "INVARIANT") for i in cfg.invariants
        if i in ops and (i, "INVARIANT") not in beh_targets
    ]
    targets: list[tuple[str, str]] = beh_targets + type_targets

    actions_all = _find_action_operators(tla_text, cfg, ops)
    _, reserved_names = _partition_disjoint_actions(actions_all)
    probe_muts = _generate_ref_probe_mutants(tla_text, cfg_text, max_mutants=32)
    # Prioritize front_actions mutants strictly before any reserved_names mutant for anti-circularity!
    probe_muts.sort(key=lambda m: 1 if m.target_site.split(":")[0] in reserved_names else 0)
    selected_inv_muts: list[RefInvMutant] = []
    neg_traces: list[list[dict[str, Any]]] = []
    seen_neg_keys: set[str] = set()

    def _maybe_record_gold_rejected_neg_trace(raw_trace: list[dict[str, Any]]) -> None:
        if len(neg_traces) >= 1 or not raw_trace or not variables:
            return
        obs = parse_counterexample_trace(raw_trace)
        if len(obs) < 2:
            return
        key = repr(obs)
        if key in seen_neg_keys:
            return
        # Mathematical gold-consistency gate: ONLY accept a trace as a negative counterexample if the
        # GOLD reference spec itself strictly rejects it under conform(stutter=True, hidden=0)!
        chk = _check_traces_fast(
            tla_text, cfg_text, mod, [obs],
            fasttlc_bin=fasttlc_bin, shared_vars=set(variables),
            stutter=True, hidden=0, timeout_s=3.0, siblings=siblings,
        )
        if chk["checked"] == 1 and chk["rejected"] == 1 and chk["conformed"] == 0:
            seen_neg_keys.add(key)
            neg_traces.append(obs)

    first_type_inv = type_targets[0][0] if type_targets else None
    for tname, tkind in targets:
        if len(selected_inv_muts) >= 6:
            break
        is_type_t = (tname, tkind) in type_targets and bool(beh_targets)
        max_for_target = 1 if is_type_t else 3
        use_tc = first_type_inv if (tkind == "INVARIANT" and not is_type_t and first_type_inv and first_type_inv != tname) else None
        single_cfg = _single_check_cfg(cfg_text, tname, tkind, type_constraint=use_tc)
        top_op = ops.get(tname)
        conjs: list[str] = []
        if tkind == "INVARIANT" and top_op is not None and not is_type_t:
            raw_c = split_top_level(top_op.body, "/\\")
            if 2 <= len(raw_c) <= 6 and not any("LET" in c for c in raw_c):
                conjs = raw_c

        covered_conjs: set[int] = set()
        general_killers: list[RefInvMutant] = []
        conj_killers: list[RefInvMutant] = []

        for tc_try in ([use_tc, None] if use_tc else [None]):
            single_cfg = _single_check_cfg(cfg_text, tname, tkind, type_constraint=tc_try)
            for m in probe_muts:
                mr = run_fasttlc(m.tla_text, single_cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=2.5, siblings=siblings)
                if not mr.semantic_kill:
                    continue
                if (
                    mr.exit_code == 12
                    and mr.status == "invariant"
                    and mr.trace
                    and not m.operator_name.startswith("R2_init_")
                    and m.target_site.split(":")[0] not in reserved_names
                ):
                    _maybe_record_gold_rejected_neg_trace(mr.trace)

                if conjs:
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
                                conj_killers.append(RefInvMutant(mutant=m, target_name=tname, target_kind=tkind, conjunct_idx=cj, type_constraint=tc_try))
                                matched_pure = True
                                break
                    if not matched_pure and len(general_killers) < 2:
                        general_killers.append(RefInvMutant(mutant=m, target_name=tname, target_kind=tkind, conjunct_idx=None, type_constraint=tc_try))
                    if len(covered_conjs) == len(conjs) or len(conj_killers) >= max_for_target:
                        break
                else:
                    general_killers.append(RefInvMutant(mutant=m, target_name=tname, target_kind=tkind, conjunct_idx=None, type_constraint=tc_try))
                    if len(general_killers) >= max_for_target:
                        break
            if conj_killers or general_killers:
                break

        if conj_killers:
            selected_inv_muts.extend(conj_killers[:max_for_target])
            if len(covered_conjs) < len(conjs) and general_killers and len(conj_killers) < max_for_target:
                selected_inv_muts.append(general_killers[0])
        else:
            selected_inv_muts.extend(general_killers[:max_for_target])

    selected_inv_muts = selected_inv_muts[:6]
    selected_muts = [rim.mutant for rim in selected_inv_muts]

    return ReferenceBundleV2(
        module_name=mod,
        tla_text=tla_text,
        cfg_text=cfg_text,
        variables=variables,
        cfg_spec=cfg,
        positive_traces=pos_traces,
        ref_mutants=selected_muts,
        negative_traces=neg_traces[:2],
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
    """Reference-anchored Grader v2: behavioral deadlock probe + bidirectional conform + isolated per-invariant
    ref-mutant kills + inert-variable-hardened gating (closes dummy-variable bypasses)."""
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
    ref_var_set = set(ref_bundle.variables)
    cand_var_set = set(cand_vars)
    shared_vars = cand_var_set & ref_var_set
    same_vars = (cand_var_set == ref_var_set)
    covers_all_ref_vars = bool(ref_var_set) and ref_var_set.issubset(cand_var_set)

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

    # 6. Forward positive trace conformance (ref_traces subseteq candidate; fast hidden=0, hidden=1 if vars differ)
    pos_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if not reasons and ref_bundle.positive_traces and shared_vars:
        pos_conf = _check_traces_fast(
            tla_text, cfg_text, mod, ref_bundle.positive_traces,
            fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=0,
            timeout_s=min(mut_timeout_s, 3.0), siblings=csib,
        )
        if not same_vars and pos_conf["rejected"] > 0:
            pos_conf = _check_traces_fast(
                tla_text, cfg_text, mod, ref_bundle.positive_traces,
                fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=1,
                timeout_s=min(mut_timeout_s, 3.0), siblings=csib,
            )
        if pos_conf["checked"] > 0 and (pos_conf["conformed"] == 0 or (pos_conf["conformed"] / pos_conf["checked"]) < 0.85):
            reasons.append(f"failed_pos_trace_conformance:{pos_conf['conformed']}/{pos_conf['checked']}")

    # 7. Reverse trace conformance (candidate_traces subseteq reference; early-exits on first reject if same_vars)
    rev_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if not reasons and shared_vars:
        cand_traces = _dedup_traces(simulate_traces(
            tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin,
            num_traces=20, depth=16, seed=2027, siblings=csib,
        ))[:12]
        if cand_traces:
            rev_conf = _check_traces_fast(
                ref_bundle.tla_text, ref_bundle.cfg_text, ref_bundle.module_name, cand_traces,
                fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=0,
                timeout_s=min(mut_timeout_s, 3.0), siblings=ref_sib,
                stop_on_first_reject=same_vars,
            )
            if not same_vars and rev_conf["rejected"] > 0:
                rev_conf = _check_traces_fast(
                    ref_bundle.tla_text, ref_bundle.cfg_text, ref_bundle.module_name, cand_traces,
                    fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=1,
                    timeout_s=min(mut_timeout_s, 3.0), siblings=ref_sib,
                )
            if rev_conf["checked"] > 0:
                if rev_conf["conformed"] == 0 and rev_conf["errors"] == rev_conf["checked"]:
                    reasons.append(f"failed_reverse_trace_conformance:0/{rev_conf['checked']}")
                elif same_vars:
                    if rev_conf["rejected"] > 0:
                        reasons.append(f"failed_reverse_trace_conformance:{rev_conf['conformed']}/{rev_conf['checked']}")
                elif (rev_conf["conformed"] / rev_conf["checked"]) < 0.85:
                    reasons.append(f"failed_reverse_trace_conformance:{rev_conf['conformed']}/{rev_conf['checked']}")

    # 8. Gold-validated negative counterexample trace rejection (runs whenever ref_vars <= cand_vars; closes dummy var bypass!)
    neg_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if not reasons and ref_bundle.negative_traces and covers_all_ref_vars:
        neg_conf = _check_traces_fast(
            tla_text, cfg_text, mod, ref_bundle.negative_traces[:2],
            fasttlc_bin=fasttlc_bin, shared_vars=ref_var_set, stutter=True, hidden=0,
            timeout_s=min(mut_timeout_s, 3.0), siblings=csib,
            stop_on_first_conform=True,
        )
        if neg_conf["conformed"] > 0:
            reasons.append(f"accepted_buggy_neg_trace:{neg_conf['conformed']}/{neg_conf['checked']}")

    # 9. Isolated per-invariant reference-mutant kill check (runs whenever ref_vars <= cand_vars; closes dummy var bypass!)
    ref_mut_attempted = 0
    ref_mut_killed = 0
    ref_mut_crashed = 0
    if not reasons and ref_bundle.ref_inv_mutants and covers_all_ref_vars:
        for rim in ref_bundle.ref_inv_mutants:
            spliced = _splice_single_operator_into_ref(rim.mutant.tla_text, tla_text, rim.target_name)
            if spliced is None:
                continue
            single_cfg = _single_check_cfg(
                ref_bundle.cfg_text, rim.target_name, rim.target_kind,
                type_constraint=rim.type_constraint,
            )
            ref_mut_attempted += 1
            mr = run_fasttlc(
                spliced, single_cfg, ref_bundle.module_name,
                fasttlc_bin=fasttlc_bin, timeout_s=mut_timeout_s, siblings=ref_sib,
            )
            if mr.crash_or_timeout:
                ref_mut_crashed += 1
            elif mr.semantic_kill:
                ref_mut_killed += 1
            else:
                # Early exit on first surviving valid ref mutant!
                valid_so_far = ref_mut_attempted - ref_mut_crashed
                reasons.append(f"failed_ref_mutant_kill:{ref_mut_killed}/{valid_so_far}")
                break

    # 10. Explicit safety-invariant aliasing to TypeOK / TypeInvariant (M2)
    for inv_name in cand_cfg.invariants:
        if inv_name in cand_ops and not re.match(r"^Type", inv_name, re.I):
            b = cand_ops[inv_name].body.strip()
            if re.fullmatch(r"Type\w*", b) and b in cand_ops:
                reasons.append(f"safety_invariant_aliased_to_type:{inv_name}->{b}")

    # 11. Inert-variable-hardened gating (B1 close!):
    # Require BOTH positive+reverse trace conformance (conformed > 0, NOT merely checked > 0!) AND
    # invariant-strength verification (`ref_mut_killed > 0` whenever ref_inv_mutants exist). If a candidate
    # bypassed Step 9 (e.g. via an inert dummy variable referenced in Safety or omitted ref vars), verify
    # EVERY behavioral invariant via isolated single-property `Arm C-self v2` so `TypeOK` can NEVER mask
    # a gutted safety invariant!
    trace_verified = (pos_conf["conformed"] > 0 and rev_conf["conformed"] > 0)
    inv_verified = (ref_mut_killed > 0) or (not ref_bundle.ref_inv_mutants)
    if not reasons and not (trace_verified and inv_verified):
        beh_invs = [
            i for i in cand_cfg.invariants
            if i in cand_ops and not is_type_only_invariant(i, cand_ops, cand_vars)
        ]
        if beh_invs and not inv_verified:
            cand_type_inv = next(
                (i for i in cand_cfg.invariants if i in cand_ops and is_type_only_invariant(i, cand_ops, cand_vars)),
                None,
            )
            for b_inv in beh_invs:
                scfg = _single_check_cfg(cfg_text, b_inv, "INVARIANT", type_constraint=cand_type_inv)
                cself_iso = grade_arm_c_self_v2(
                    tla_text, scfg, module_name=mod, fasttlc_bin=fasttlc_bin,
                    timeout_s=min(timeout_s, 10.0), mut_timeout_s=min(mut_timeout_s, 2.0), siblings=csib,
                )
                if not cself_iso.accepted:
                    reasons.append(f"isolated_inv_unverified:{b_inv}:{','.join(cself_iso.reject_reasons)}")
                    break
        else:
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


# =============================================================================
# 5. Hardened Hidden Evaluation Oracle v2 (Deduplicated + Dummy-Var Hardened)
# =============================================================================

def build_hidden_oracle_bundle_v2(
    tla_text: str,
    cfg_text: str,
    spec_id: int,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    num_traces: int = 24,
    trace_depth: int = 20,
    seed: int = 99991,
    siblings: Optional[dict[str, Path]] = None,
    faults_override: Optional[list[Mutant]] = None,
) -> HiddenOracleBundle:
    """Build strictly disjoint, deduplicated, gold-validated Hidden Oracle v2 for Pool 4 / Stage 2."""
    from .mutators import generate_pool1_faults

    mod = module_name or _resolve_mod_name(tla_text)
    cfg = parse_cfg(cfg_text)
    variables = _collect_all_variables(tla_text, siblings)
    hid_pos = _dedup_traces(simulate_traces(
        tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin,
        num_traces=num_traces, depth=trace_depth, seed=seed, siblings=siblings,
    ))
    raw_faults = faults_override if faults_override is not None else generate_pool1_faults(
        tla_text, cfg_text, spec_id, provenance="hidden_oracle_v2"
    )
    bad_muts: list[Mutant] = []
    seen_mut_norm: set[str] = set()
    hid_neg: list[list[dict[str, Any]]] = []
    seen_neg: set[str] = set()

    for f in raw_faults:
        if f.fault_class not in ("M1", "M3"):
            continue
        # Deduplicate M1 == M1b under the gold cfg (B2 fix!)
        nt = _normalize_tla_v2(f.tla_text)
        if nt in seen_mut_norm:
            continue
        mr = run_fasttlc(f.tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=siblings)
        if mr.semantic_kill:
            seen_mut_norm.add(nt)
            bad_muts.append(f)
            if mr.exit_code == 12 and mr.status == "invariant" and mr.trace and variables:
                obs = parse_counterexample_trace(mr.trace)
                ok_key = repr(obs)
                if len(obs) >= 2 and ok_key not in seen_neg:
                    chk = _check_traces_fast(
                        tla_text, cfg_text, mod, [obs],
                        fasttlc_bin=fasttlc_bin, shared_vars=set(variables),
                        stutter=True, hidden=0, timeout_s=3.0, siblings=siblings,
                    )
                    if chk["checked"] == 1 and chk["rejected"] == 1 and chk["conformed"] == 0:
                        seen_neg.add(ok_key)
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


def evaluate_hidden_oracle_v2(
    tla_text: str,
    cfg_text: str,
    oracle: HiddenOracleBundle,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 30.0,
    cand_siblings: Optional[dict[str, Path]] = None,
) -> GradeVerdict:
    """Hardened Hidden Evaluation Oracle v2 closing inert dummy-variable invariant-gutting bypasses."""
    t0 = time.perf_counter()
    mod = oracle.module_name
    ref_sib = oracle.siblings
    csib = cand_siblings if cand_siblings is not None else {}

    res = run_fasttlc(tla_text, oracle.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=csib)
    if res.exit_code != 0 or res.status != "ok":
        return GradeVerdict(
            arm="hidden_oracle_v2",
            accepted=False,
            score=0.0,
            wall_ms=res.wall_ms,
            reject_reasons=[f"ref_cfg_{res.status}_rc{res.exit_code}"],
            metrics={"distinct": res.distinct, "pos_checked": 0, "neg_checked": 0, "hid_valid": 0},
        )

    reasons: list[str] = []
    ops = extract_operators(tla_text)
    cand_vars = _collect_all_variables(tla_text, csib)
    ref_var_set = set(oracle.variables)
    cand_var_set = set(cand_vars)
    shared_vars = cand_var_set & ref_var_set
    covers_all_ref_vars = bool(ref_var_set) and ref_var_set.issubset(cand_var_set)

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
        pos_conf = _check_traces_fast(
            tla_text, oracle.cfg_text, mod, oracle.hidden_positive_traces,
            fasttlc_bin=fasttlc_bin, shared_vars=shared_vars, stutter=True, hidden=1,
            timeout_s=5.0, siblings=csib,
        )
        if pos_conf["checked"] == 0 or pos_conf["conformed"] == 0:
            reasons.append("hidden_pos_conformance_unchecked")
        elif (pos_conf["conformed"] / pos_conf["checked"]) < 0.80:
            reasons.append(f"hidden_pos_conformance_low:{pos_conf['conformed']}/{pos_conf['checked']}")

    # Independent Signal 2: Hidden negative trace rejection (runs whenever ref_vars <= cand_vars!)
    neg_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if oracle.hidden_negative_traces and covers_all_ref_vars:
        neg_conf = _check_traces_fast(
            tla_text, oracle.cfg_text, mod, oracle.hidden_negative_traces,
            fasttlc_bin=fasttlc_bin, shared_vars=ref_var_set, stutter=True, hidden=0,
            timeout_s=5.0, siblings=csib,
        )
        if neg_conf["conformed"] > 0:
            reasons.append(f"hidden_neg_trace_accepted:{neg_conf['conformed']}/{neg_conf['checked']}")

    # Independent Signal 3: Isolated hidden bad-mutant kill check (runs whenever ref_vars <= cand_vars!)
    hid_killed = 0
    hid_valid = 0
    if oracle.hidden_bad_mutants and covers_all_ref_vars:
        beh_invs = [
            i for i in oracle.cfg_spec.invariants
            if i in ops and not is_type_only_invariant(i, extract_operators(oracle.tla_text), oracle.variables)
        ]
        target_invs = beh_invs if beh_invs else list(oracle.cfg_spec.invariants)
        for bmut in oracle.hidden_bad_mutants:
            # Test spliced candidate invariants isolated from TypeOK whenever a behavioral invariant exists!
            if beh_invs:
                for t_inv in target_invs:
                    # Only test if gold's t_inv alone kills bmut
                    scfg = _single_check_cfg(oracle.cfg_text, t_inv, "INVARIANT")
                    g_chk = run_fasttlc(bmut.tla_text, scfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=3.0, siblings=ref_sib)
                    if not g_chk.semantic_kill:
                        continue
                    spliced = _splice_single_operator_into_ref(bmut.tla_text, tla_text, t_inv)
                    if spliced is None:
                        continue
                    mr = run_fasttlc(spliced, scfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=ref_sib)
                    if not mr.crash_or_timeout:
                        hid_valid += 1
                        if mr.semantic_kill:
                            hid_killed += 1
            else:
                spliced = _splice_candidate_properties_into_ref(bmut.tla_text, tla_text, oracle.cfg_spec)
                if spliced is None:
                    continue
                mr = run_fasttlc(spliced, oracle.cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=ref_sib)
                if not mr.crash_or_timeout:
                    hid_valid += 1
                    if mr.semantic_kill:
                        hid_killed += 1
        if hid_valid > 0 and hid_killed < hid_valid:
            reasons.append(f"hidden_mutant_missed_kill:{hid_killed}/{hid_valid}")
        elif hid_valid == 0:
            # Candidate's behavioral invariant wasn't tested by oracle bad mutants (e.g., extra dummy variable
            # or bmut only broke TypeOK): verify EACH behavioral invariant via isolated single-property self-mutants!
            if beh_invs:
                ora_type_inv = next(
                    (i for i in oracle.cfg_spec.invariants if i in ops and is_type_only_invariant(i, ops, cand_vars)),
                    None,
                )
                for b_inv in beh_invs:
                    scfg = _single_check_cfg(oracle.cfg_text, b_inv, "INVARIANT", type_constraint=ora_type_inv)
                    cs_iso = grade_arm_c_self_v2(
                        tla_text, scfg, module_name=mod, fasttlc_bin=fasttlc_bin,
                        timeout_s=min(timeout_s, 10.0), mut_timeout_s=2.0, siblings=csib,
                    )
                    if not cs_iso.accepted:
                        reasons.append(f"hidden_isolated_inv_unverified:{b_inv}:{','.join(cs_iso.reject_reasons)}")
                        break
            else:
                cs_chk = grade_arm_c_self_v2(
                    tla_text, oracle.cfg_text, module_name=mod, fasttlc_bin=fasttlc_bin,
                    timeout_s=timeout_s, mut_timeout_s=5.0, siblings=csib, base_check=res,
                )
                if not cs_chk.accepted:
                    reasons.append(f"hidden_extra_var_inv_unverified:{','.join(cs_chk.reject_reasons)}")

    accepted = len(reasons) == 0
    wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    return GradeVerdict(
        arm="hidden_oracle_v2",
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


def verify_anticircularity_v2(
    tla_text: str,
    cfg_text: str,
    eval_faults: list[Mutant],
    ref_bundle: Optional[ReferenceBundleV2] = None,
    oracle_bundle: Optional[HiddenOracleBundle] = None,
) -> dict[str, Any]:
    """Comprehensive anti-circularity audit: normalized AST/text collisions + site collisions + negative-trace overlap."""
    g_muts = generate_grader_internal_v2_mutants(tla_text, cfg_text)
    r_muts = list(ref_bundle.ref_mutants) if ref_bundle is not None else []
    o_muts = list(oracle_bundle.hidden_bad_mutants) if oracle_bundle is not None else []

    eval_norms = {_normalize_tla_v2(f.tla_text): f.operator_name for f in eval_faults if f.fault_class in ("M1", "M3")}
    eval_sites = {f.target_site for f in eval_faults}
    oracle_norms = {_normalize_tla_v2(m.tla_text): m.operator_name for m in o_muts}

    site_overlaps = sorted({m.target_site for m in g_muts} & eval_sites)
    cself_norm_overlaps = sorted(
        f"{m.operator_name}=={eval_norms[_normalize_tla_v2(m.tla_text)]}"
        for m in g_muts if _normalize_tla_v2(m.tla_text) in eval_norms
    )
    cref_eval_norm_overlaps = sorted(
        f"{m.operator_name}=={eval_norms[_normalize_tla_v2(m.tla_text)]}"
        for m in r_muts if _normalize_tla_v2(m.tla_text) in eval_norms
    )
    cref_oracle_norm_overlaps = sorted(
        f"{m.operator_name}=={oracle_norms[_normalize_tla_v2(m.tla_text)]}"
        for m in r_muts if _normalize_tla_v2(m.tla_text) in oracle_norms
    )
    neg_trace_overlaps = 0
    if ref_bundle is not None and oracle_bundle is not None:
        ref_neg_keys = {repr(tr) for tr in ref_bundle.negative_traces}
        ora_neg_keys = {repr(tr) for tr in oracle_bundle.hidden_negative_traces}
        neg_trace_overlaps = len(ref_neg_keys & ora_neg_keys)

    return {
        "site_overlaps": site_overlaps,
        "cself_norm_overlaps": cself_norm_overlaps,
        "cref_eval_norm_overlaps": cref_eval_norm_overlaps,
        "cref_oracle_norm_overlaps": cref_oracle_norm_overlaps,
        "neg_trace_overlaps": neg_trace_overlaps,
        "clean": (
            not site_overlaps
            and not cself_norm_overlaps
            and not cref_eval_norm_overlaps
            and not cref_oracle_norm_overlaps
            and neg_trace_overlaps == 0
        ),
    }
