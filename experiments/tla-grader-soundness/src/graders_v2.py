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

import difflib
import json
import os
import re
import subprocess
import tempfile
import textwrap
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
    allowed_write_vars: Optional[set[str]] = None,
) -> list[Mutant]:
    """Generate protocol-general TLA+ mutants strictly tagged `provenance='grader_internal_v2'`.

    Strict anti-circularity partitioning vs. `pool1_fault_injector`, `pool4_fault_injector`,
    `pool5_fault_injector`, & `HiddenOracle`:
      - External evaluators reserve `actions[-1]` AND `mutating_actions[-1]` for M1 guard drops,
        M1 IF-branch rewrites, M3 message-union / primed-update drops, and M3 `\\A` sync removal.
      - ALL grader-internal action mutators (`front_actions` AND `swap_actions`) target ONLY
        `front_actions` (strictly action-disjoint from `reserved_names` whenever `len(mutating) >= 2`;
        or index 0 of >=2 sites in single-mutating-action specs).
    """
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    actions = _find_action_operators(tla_text, cfg, ops)
    if allowed_write_vars is not None:
        actions = [
            a for a in actions
            if any(re.search(rf"\b{re.escape(v)}'", mask_comments(a.body)) for v in allowed_write_vars)
        ]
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
    swap_actions = front_actions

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

    # G2.1: Weaken universal quantifier `\A x \in S : P` -> `\E x \in S : P` strictly on front_actions
    # (Skip the very first `\A` action in `actions` so we never collide on source lines with external P1_M3_skip_barrier_forall_sync!)
    forall_re = re.compile(r"\\A(\s+[A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)*\s*\\in\b)")
    first_forall_act_name = next((a.name for a in actions if forall_re.search(a.body)), None)
    for act in front_actions:
        if act.name == first_forall_act_name:
            continue
        if forall_re.search(act.body):
            mut_body = forall_re.sub(r"\\E\1", act.body, count=1)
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
                    # Also generate an unguarded nondeterministic state-reversal branch strictly on front_actions
                    # (kills temporal/action safety properties like BarrierProperty without violating TypeOK!)
                    ex_p, inn = _unwrap_leading_exists(act.body)
                    c_parts = split_top_level(inn, "/\\")
                    elig_g = [i for i, c in enumerate(c_parts) if _is_unprimed_guard(c)]
                    if len(c_parts) >= 2 and elig_g and (reserved_names or len(elig_g) >= 2):
                        nc = list(c_parts)
                        nc[elig_g[0]] = "TRUE"
                        rejoined = "/\\ " + "\n  /\\ ".join(nc)
                        me2 = re.search(r'([A-Za-z_]\w*\'\s*=\s*\[[^\]]*EXCEPT\s+!\[[^\]]+\]\s*=\s*)"([^"]+)"(\])', rejoined)
                        if me2 and me2.group(2) == m.group(2):
                            alt_assign = f'({me2.group(0)} \\/ {me2.group(1)}"{alt}"{me2.group(3)})'
                            nb2 = _rewrap_exists(ex_p, rejoined[: me2.start()] + alt_assign + rejoined[me2.end() :])
                            _add(
                                "G2_except_nondet_alt",
                                _replace_operator_body(tla_text, act, nb2),
                                f"Add unguarded nondeterministic EXCEPT branch {m.group(2)!r} \\/ {alt!r} in {act.name}",
                                f"{act.name}:except_nondet_alt",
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
        # Skip the very first `\cup` action in `actions` so we never collide on token span with P1_M3_msg_drop_cup!
        first_cup_act = next(
            (a.name for a in actions if re.search(r"([A-Za-z_]\w*')\s*=\s*([A-Za-z_]\w*)\s*\\cup\b", a.body)),
            None,
        )
        for act in front_actions:
            if act.name == first_cup_act:
                continue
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
        for m in re.finditer(r"([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*\+\s*1\b", act.body):
            # In single-action specs (`not reserved_names`), never touch `+ 1` inside an unprimed guard line
            # (protects external M1's last guard conjunct from any token-span overlap!)
            line_start = act.body.rfind("\n", 0, m.start()) + 1
            line_end = act.body.find("\n", m.end())
            line_txt = act.body[line_start : (line_end if line_end != -1 else len(act.body))]
            if not reserved_names and "'" not in line_txt:
                continue
            mut_body = act.body[: m.start()] + f"{m.group(1)} + 2" + act.body[m.end() :]
            _add(
                "G2_arith_step_perturb",
                _replace_operator_body(tla_text, act, mut_body),
                f"Perturb + 1 -> + 2 in {act.name}",
                f"{act.name}:arith_plus2",
            )
            break
        else:
            continue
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


def _is_trivial_true_guard(expr: str, depth: int = 0) -> bool:
    if depth > 6:
        return False
    s = _strip_outer_parens(mask_comments(expr))
    if not s:
        return False
    if re.fullmatch(r"TRUE|~\s*FALSE", s):
        return True
    if re.fullmatch(r"(\d+|[A-Za-z_]\w*)\s*=\s*\1", s):
        return True
    # Recursive boolean connectives (`x = x \/ FALSE`, `TRUE /\ 0 < 1`, `~(FALSE)`, `FALSE => P`)
    disjs = split_top_level(s, "\\/")
    if len(disjs) >= 2:
        return any(_is_trivial_true_guard(d, depth + 1) for d in disjs)
    conjs = split_top_level(s, "/\\")
    if len(conjs) >= 2:
        return all(_is_trivial_true_guard(c, depth + 1) for c in conjs)
    imps = split_top_level(s, "=>")
    if len(imps) == 2:
        return _is_trivial_false_guard(imps[0], depth + 1) or _is_trivial_true_guard(imps[1], depth + 1)
    if s.startswith("~"):
        return _is_trivial_false_guard(s[1:].strip(), depth + 1)
    # Constant integer comparisons (`0 < 1`, `1 <= 2`, `2 > 0`, `0 # 1`)
    mc = re.fullmatch(r"(\d+)\s*(<|<=|>|>=|#|/=|=)\s*(\d+)", s)
    if mc:
        a, op, b = int(mc.group(1)), mc.group(2), int(mc.group(3))
        if op == "<":
            return a < b
        if op == "<=":
            return a <= b
        if op == ">":
            return a > b
        if op == ">=":
            return a >= b
        if op in ("#", "/="):
            return a != b
        if op == "=":
            return a == b
    # Singleton reflexive membership (`v \in {v}`, `pc \in {pc}`)
    mm = re.fullmatch(r"([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*\\in\s*\{\s*([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*\}", s)
    if mm and mm.group(1) == mm.group(2):
        return True
    return False


def _is_trivial_false_guard(expr: str, depth: int = 0) -> bool:
    if depth > 6:
        return False
    s = _strip_outer_parens(mask_comments(expr))
    if not s:
        return False
    if re.fullmatch(r"FALSE|~\s*TRUE", s):
        return True
    conjs = split_top_level(s, "/\\")
    if len(conjs) >= 2:
        return any(_is_trivial_false_guard(c, depth + 1) for c in conjs)
    disjs = split_top_level(s, "\\/")
    if len(disjs) >= 2:
        return all(_is_trivial_false_guard(d, depth + 1) for d in disjs)
    if s.startswith("~"):
        return _is_trivial_true_guard(s[1:].strip(), depth + 1)
    mc = re.fullmatch(r"(\d+)\s*(<|<=|>|>=|#|/=|=)\s*(\d+)", s)
    if mc:
        a, op, b = int(mc.group(1)), mc.group(2), int(mc.group(3))
        if op == "<":
            return not (a < b)
        if op == "<=":
            return not (a <= b)
        if op == ">":
            return not (a > b)
        if op == ">=":
            return not (a >= b)
        if op in ("#", "/="):
            return not (a != b)
        if op == "=":
            return not (a == b)
    return False


def _is_nonempty_literal_set(dom: str) -> bool:
    s = _strip_outer_parens(dom)
    if s == "BOOLEAN":
        return True
    if s.startswith("{") and s.endswith("}") and s[1:-1].strip():
        return True
    mr = re.fullmatch(r"(\d+)\s*\.\.\s*(\d+)", s)
    if mr and int(mr.group(1)) <= int(mr.group(2)):
        return True
    return False


def _is_bare_stutter_expr(expr: str, ops: Optional[dict[str, OperatorDef]] = None, depth: int = 0) -> bool:
    """Return True if `expr` is an unguarded stutter disjunct (`UNCHANGED`, `TRUE /\\ UNCHANGED`,
    `0 < 1 /\\ UNCHANGED`, `v \\in {v} /\\ UNCHANGED`, `IF TRUE THEN UNCHANGED ...`,
    `\\E z \\in {0} : UNCHANGED`, `v' = v`, or a zero-arg/parameterized stutter helper alias)."""
    if depth > 6:
        return False
    ds = _strip_outer_parens(mask_comments(expr))
    if not ds:
        return False
    # Unwrap `IF cond THEN then_e ELSE else_e`
    mif = re.fullmatch(r"IF\s+(.+?)\s+THEN\s+(.+?)\s+ELSE\s+(.+)", ds, flags=re.S)
    if mif:
        cond, then_e, else_e = mif.group(1).strip(), mif.group(2).strip(), mif.group(3).strip()
        if _is_trivial_true_guard(cond):
            return _is_bare_stutter_expr(then_e, ops, depth + 1)
        if _is_trivial_false_guard(cond):
            return _is_bare_stutter_expr(else_e, ops, depth + 1)
        return _is_bare_stutter_expr(then_e, ops, depth + 1) and _is_bare_stutter_expr(else_e, ops, depth + 1)
    # Unwrap `\E x \in NonEmptySet : inner`
    mex = re.match(r"^\\E\s+[A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)*\s*\\in\s*([^:\n]+):\s*(.+)$", ds, flags=re.S)
    if mex and _is_nonempty_literal_set(mex.group(1).strip()):
        return _is_bare_stutter_expr(mex.group(2).strip(), ops, depth + 1)
    # Split top-level conjunctions and drop trivial true guards (`TRUE /\ UNCHANGED`, `0 < 1 /\ UNCHANGED`, `v \in {v} /\ UNCHANGED`)
    conjs = split_top_level(ds, "/\\")
    if len(conjs) >= 2:
        non_triv = [c for c in conjs if not _is_trivial_true_guard(c)]
        if not non_triv:
            return False
        return all(_is_bare_stutter_expr(c, ops, depth + 1) for c in non_triv)
    if re.fullmatch(r"UNCHANGED\s+(?:<<[^>]+>>|[A-Za-z_]\w*)", ds):
        return True
    if re.fullmatch(r"([A-Za-z_]\w*)'\s*=\s*\1(?:\s*[+-]\s*0)?", ds):
        return True
    if re.fullmatch(r"([A-Za-z_]\w*)'\s*=\s*0\s*\+\s*\1", ds):
        return True
    if re.fullmatch(r"([A-Za-z_]\w*)'\s*\\in\s*\{\s*\1\s*\}", ds):
        return True
    # Zero-arg stutter alias (`Idle0`)
    if ops and re.fullmatch(r"[A-Za-z_]\w*", ds) and ds in ops and not ops[ds].params.strip():
        return _is_bare_stutter_expr(ops[ds].body, ops, depth + 1)
    # Parameterized stutter alias (`IdleP(0)`, `IdleP(a, b)`)
    mcall = re.fullmatch(r"([A-Za-z_]\w*)\s*\(([^()]*)\)", ds)
    if ops and mcall and mcall.group(1) in ops and ops[mcall.group(1)].params.strip():
        return _is_bare_stutter_expr(ops[mcall.group(1)].body, ops, depth + 1)
    return False


def _substitute_op_call(op: OperatorDef, raw_args: str) -> Optional[str]:
    """Substitute formal parameters of `op` with comma-separated actual arguments in `raw_args`."""
    p_inner = op.params.strip()
    if p_inner.startswith("(") and p_inner.endswith(")"):
        p_inner = p_inner[1:-1]
    formals = [p.strip() for p in p_inner.split(",") if p.strip()]
    actuals = [a.strip() for a in split_top_level(raw_args, ",") if a.strip()]
    if not formals or len(formals) != len(actuals):
        return None
    body = mask_comments(op.body)
    for f_name, a_expr in zip(formals, actuals):
        body = re.sub(rf"(?<!\.)(?<!!)\b{re.escape(f_name)}\b", f"({a_expr})", body)
    return body


def _split_guarded_stutter_expr(
    expr: str, ops: Optional[dict[str, OperatorDef]] = None, depth: int = 0
) -> Optional[str]:
    """If `expr` is a pure-stutter action guarded by unprimed predicate(s) `G /\\ STUTTER`, return `G`.
    Handles `IF G THEN STUTTER ELSE FALSE`, `\\E i \\in S : (G /\\ STUTTER)`, zero-arg and parameterized
    stutter aliases (`Mask(0)`), and arithmetic/set identity stutters (`x' = x + 0`, `x' \\in {x}`).
    Returns None if `expr` mutates any state variable or is not a pure-stutter disjunct."""
    if depth > 6:
        return None
    ds = _strip_outer_parens(mask_comments(expr))
    if not ds:
        return None
    if _is_bare_stutter_expr(ds, ops, depth + 1):
        return "TRUE"
    # Unwrap `IF cond THEN then_e ELSE else_e` when one branch is trivially FALSE and the other is stutter
    mif = re.fullmatch(r"IF\s+(.+?)\s+THEN\s+(.+?)\s+ELSE\s+(.+)", ds, flags=re.S)
    if mif:
        cond, then_e, else_e = mif.group(1).strip(), mif.group(2).strip(), mif.group(3).strip()
        c_clean = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', cond)
        if "'" not in c_clean and not re.search(r"\bUNCHANGED\b", c_clean):
            if _is_trivial_false_guard(else_e):
                gt = _split_guarded_stutter_expr(then_e, ops, depth + 1)
                if gt is not None:
                    return cond if gt == "TRUE" else f"({cond}) /\\ ({gt})"
            if _is_trivial_false_guard(then_e):
                ge = _split_guarded_stutter_expr(else_e, ops, depth + 1)
                if ge is not None:
                    return f"~({cond})" if ge == "TRUE" else f"(~({cond})) /\\ ({ge})"
    # Unwrap `\E x \in Dom : inner`
    mex = re.match(r"^\\E\s+([A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)*)\s*\\in\s*([^:\n]+):\s*(.+)$", ds, flags=re.S)
    if mex:
        qvars, dom, inner = mex.group(1).strip(), mex.group(2).strip(), mex.group(3).strip()
        gi = _split_guarded_stutter_expr(inner, ops, depth + 1)
        if gi is not None:
            return f"\\E {qvars} \\in {dom} : ({gi})"
    # Unwrap zero-arg alias (`StutterStep`)
    if ops and re.fullmatch(r"[A-Za-z_]\w*", ds) and ds in ops and not ops[ds].params.strip():
        return _split_guarded_stutter_expr(ops[ds].body, ops, depth + 1)
    # Unwrap parameterized alias (`Mask(0)`)
    mcall = re.fullmatch(r"([A-Za-z_]\w*)\s*\(([^()]*)\)", ds)
    if ops and mcall and mcall.group(1) in ops and ops[mcall.group(1)].params.strip():
        subst = _substitute_op_call(ops[mcall.group(1)], mcall.group(2))
        if subst is not None:
            return _split_guarded_stutter_expr(subst, ops, depth + 1)
    conjs = split_top_level(ds, "/\\")
    if len(conjs) >= 2:
        stutter_parts: list[str] = []
        guard_parts: list[str] = []
        for c in conjs:
            if _is_bare_stutter_expr(c, ops, depth + 1):
                stutter_parts.append(c)
            else:
                # Reject if non-stutter conjunct mutates variables (contains primed var or UNCHANGED)
                c_clean = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', c)
                if "'" in c_clean or re.search(r"\bUNCHANGED\b", c_clean):
                    return None
                guard_parts.append(c.strip())
        if stutter_parts and guard_parts:
            return " /\\ ".join(f"({g})" for g in guard_parts)
    return None


def _find_bare_stutter_disjunct_indices(
    next_body: str,
    ops: Optional[dict[str, OperatorDef]] = None,
    tla_text: Optional[str] = None,
    cfg_text: Optional[str] = None,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    siblings: Optional[dict[str, Path]] = None,
) -> tuple[list[str], list[int]]:
    """Return top-level `\\/` disjuncts of Next and indices of bare/always-true-guarded stutter disjuncts.
    Closes B2c semantically: any pure-stutter disjunct `G /\\ UNCHANGED ...` whose guard `G` holds across
    every reachable state (checked live via `INVARIANT (G)`) is treated as an unguarded deadlock mask!"""
    clean = _strip_outer_parens(mask_comments(next_body))
    disjs = split_top_level(clean, "\\/")
    bare_idxs: list[int] = []
    for idx, d in enumerate(disjs):
        if _is_bare_stutter_expr(d, ops):
            bare_idxs.append(idx)
            continue
        if tla_text and cfg_text and module_name:
            guard = _split_guarded_stutter_expr(d, ops)
            if guard and guard != "TRUE":
                chk_tla = _insert_before_module_end(tla_text, f"__m6_guard_always_true == ({guard})")
                chk_cfg = _single_check_cfg(cfg_text, "__m6_guard_always_true", "INVARIANT")
                chk_cfg = re.sub(r"^\s*CHECK_DEADLOCK\s+\S+\s*$", "", chk_cfg, flags=re.I | re.M).rstrip() + "\nCHECK_DEADLOCK FALSE\n"
                gr = run_fasttlc(chk_tla, chk_cfg, module_name, fasttlc_bin=fasttlc_bin, timeout_s=2.0, siblings=siblings)
                if gr.exit_code == 0 and gr.status == "ok":
                    bare_idxs.append(idx)
    return disjs, bare_idxs


def _strip_bare_stutter_from_next(
    tla_text: str,
    cfg: CfgSpec,
    ops: dict[str, OperatorDef],
    cfg_text: Optional[str] = None,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    siblings: Optional[dict[str, Path]] = None,
) -> Optional[str]:
    """If Next contains any bare or semantically always-true-guarded stutter disjunct, strip it."""
    next_name = find_next_operator_name(cfg, ops)
    if not next_name or next_name not in ops:
        return None
    nxt_op = ops[next_name]
    disjs, bare_idxs = _find_bare_stutter_disjunct_indices(
        nxt_op.body, ops, tla_text=tla_text, cfg_text=cfg_text,
        module_name=module_name, fasttlc_bin=fasttlc_bin, siblings=siblings,
    )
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

    # 2. Behavioral probe for bare or semantically always-true-guarded stutter disjuncts in Next
    unmasked_tla = _strip_bare_stutter_from_next(
        tla_text, cfg, ops, cfg_text=cfg_text, module_name=module_name,
        fasttlc_bin=fasttlc_bin, siblings=siblings,
    )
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
    allowed_write_vars: Optional[set[str]] = None,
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

    # 5. Multi-hop safety-invariant aliasing to TypeOK / TypeInvariant (closes E2 1-hop & multi-hop aliases!)
    for inv_name in cfg.invariants:
        if inv_name in ops and not re.match(r"^(?:.*Type(?:OK|Inv|Invariant|Ok)|Type)$", inv_name, re.I):
            aliased_type = _resolve_type_alias_chain(inv_name, ops, variables)
            if aliased_type is not None:
                reasons.append(f"safety_invariant_aliased_to_type:{inv_name}->{aliased_type}")

    # 6. Crash-discounted protocol-general mutation-kill battery (provenance="grader_internal_v2")
    mutants = generate_grader_internal_v2_mutants(
        tla_text, cfg_text, max_mutants=max_mutants,
        allow_all_actions_for_ref=False, allowed_write_vars=allowed_write_vars,
    )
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

_TLA_KEYWORDS = {
    "TRUE", "FALSE", "BOOLEAN", "STRING", "Nat", "Int", "Real", "SUBSET", "UNION", "DOMAIN",
    "EXCEPT", "UNCHANGED", "ENABLED", "CHOOSE", "IF", "THEN", "ELSE", "CASE", "OTHER",
    "LET", "IN", "WITH", "LOCAL", "INSTANCE", "EXTENDS", "MODULE", "VARIABLES", "VARIABLE",
    "CONSTANTS", "CONSTANT", "ASSUME", "THEOREM", "SF_", "WF_", "Cardinality", "IsFiniteSet",
    "Seq", "Len", "Head", "Tail", "Append", "SubSeq", "SelectSeq", "FiniteSets", "Naturals",
    "Integers", "Sequences", "TLC", "Print", "PrintT", "Assert", "JavaTime", "Permutations",
    "SortSeq", "ToString", "Bags", "FiniteSetsExt", "SequencesExt", "Functions",
}


def _is_type_invariant_v2(inv_name: str, ops: dict[str, OperatorDef], variables: list[str]) -> bool:
    """Detect type invariants including helper-domain idioms (e.g., `votes \\in [Voters -> VoteDomain]`)."""
    if is_type_only_invariant(inv_name, ops, variables):
        return True
    if inv_name in ops and re.match(r"^(?:.*Type(?:OK|Inv|Invariant|Ok)|Type)$", inv_name, re.I):
        b = mask_comments(ops[inv_name].body)
        if "\\in" in b and "=>" not in b:
            return True
    return False


def _resolve_type_alias_chain(
    inv_name: str,
    ops: dict[str, OperatorDef],
    variables: list[str],
    depth: int = 0,
    seen: Optional[set[str]] = None,
) -> Optional[str]:
    """Follow multi-hop operator aliases (`Safety == Weak2; Weak2 == Weak1; Weak1 == TypeOK`) up to depth 8."""
    if depth > 8 or inv_name not in ops:
        return None
    visited = set(seen) if seen is not None else set()
    if inv_name in visited:
        return None
    visited.add(inv_name)
    body = _strip_outer_parens(mask_comments(ops[inv_name].body))
    if not body:
        return None
    # Strip trivial `/\ TRUE` wrappers around an alias
    conjs = split_top_level(body, "/\\")
    if len(conjs) >= 2:
        non_triv = [_strip_outer_parens(c) for c in conjs if not _is_trivial_true_guard(c)]
        if len(non_triv) == 1:
            body = non_triv[0]
    if re.fullmatch(r"[A-Za-z_]\w*", body) and body in ops and not ops[body].params.strip():
        if _is_type_invariant_v2(body, ops, variables):
            return body
        return _resolve_type_alias_chain(body, ops, variables, depth + 1, visited)
    return None


def _insert_before_module_end(tla_text: str, snippet: str) -> str:
    """Safely insert TLA+ operator definitions immediately before the final `====` module banner."""
    clean = mask_comments(tla_text)
    matches = list(re.finditer(r"^[ \t]*={4,}[ \t]*$", clean, re.M))
    if not matches:
        return tla_text.rstrip() + "\n\n" + snippet.strip() + "\n====\n"
    idx = matches[-1].start()
    return tla_text[:idx].rstrip() + "\n\n" + snippet.strip() + "\n\n" + tla_text[idx:]


_TOP_LEVEL_DECL_RE = re.compile(
    r"^(?:RECURSIVE|THEOREM|ASSUME|AXIOM|LEMMA|COROLLARY|PROPOSITION|INSTANCE|LOCAL)\b"
)
_TOP_LEVEL_FUNC_START_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*[ \t]*\[")


def _trim_swallowed_top_level_defs(raw_clean: str) -> str:
    """Truncate column-0 top-level TLA+ declarations or function defs (`f[...] ==`) swallowed by v1 `extract_operators`."""
    lines = raw_clean.splitlines(keepends=True)
    if len(lines) <= 1:
        return raw_clean
    offsets: list[int] = []
    pos = 0
    for ln in lines:
        offsets.append(pos)
        pos += len(ln)
    let_depth = 0
    n = len(raw_clean)
    for idx, ln in enumerate(lines):
        if idx > 0 and let_depth == 0:
            if _TOP_LEVEL_DECL_RE.match(ln):
                return raw_clean[: offsets[idx]]
            m_fn = _TOP_LEVEL_FUNC_START_RE.match(ln)
            if m_fn:
                scan = offsets[idx] + m_fn.end() - 1
                depth = 0
                end_br = -1
                in_str = False
                while scan < n:
                    ch = raw_clean[scan]
                    if in_str:
                        if ch == "\\" and scan + 1 < n:
                            scan += 2
                            continue
                        if ch == '"':
                            in_str = False
                    else:
                        if ch == '"':
                            in_str = True
                        elif ch == "[":
                            depth += 1
                        elif ch == "]":
                            depth -= 1
                            if depth == 0:
                                end_br = scan
                                break
                    scan += 1
                if end_br != -1 and re.match(r"\s*==(?!=)", raw_clean[end_br + 1 :]):
                    return raw_clean[: offsets[idx]]
        no_str = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', ln)
        let_depth += len(re.findall(r"\bLET\b", no_str))
        let_depth = max(0, let_depth - len(re.findall(r"\bIN\b", no_str)))
    return raw_clean


def _reindent_tla_body(tla_text: str, op: OperatorDef, indent: str = "  ") -> str:
    """Extract `op`'s comment-masked body preserving TLA+ indentation alignment via `textwrap.dedent`."""
    raw_clean = _trim_swallowed_top_level_defs(mask_comments(tla_text)[op.header_end_idx : op.end_idx])
    lines = raw_clean.splitlines()
    if lines and lines[0].strip():
        line_start = tla_text.rfind("\n", 0, op.header_end_idx) + 1
        col_offset = op.header_end_idx - line_start
        lines[0] = (" " * col_offset) + lines[0]
    while lines and not lines[0].strip():
        lines.pop(0)
    while lines and not lines[-1].strip():
        lines.pop()
    dedented = textwrap.dedent("\n".join(lines))
    return "\n".join((indent + ln) if ln.strip() else "" for ln in dedented.splitlines())


def _rename_identifiers(body: str, rename_map: dict[str, str], bound_params: set[str]) -> str:
    """Safely rename TLA+ operator identifiers (ignoring strings, `.field`, `!Op`, `field |->`, primed vars, & params)."""
    if not rename_map:
        return body
    strings: list[str] = []

    def _save(m: re.Match[str]) -> str:
        strings.append(m.group(0))
        return f"__RT05STR{len(strings) - 1}__"

    masked = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', _save, body)
    active = {k: v for k, v in rename_map.items() if k not in bound_params}
    if active:
        pat = re.compile(
            r"(?<!\.)(?<!!)(?<![A-Za-z0-9_])("
            + "|".join(re.escape(k) for k in sorted(active, key=len, reverse=True))
            + r")(?![A-Za-z0-9_'])(?!\s*\|->)"
        )
        masked = pat.sub(lambda m: active[m.group(1)], masked)
    for idx, s in enumerate(strings):
        masked = masked.replace(f"__RT05STR{idx}__", s)
    return masked


def _build_namespaced_block(
    src_tla: str,
    target_names: list[str],
    prefix: str = "__cand_h_",
    siblings: Optional[dict[str, Path]] = None,
    exclude_ops: Optional[set[str]] = None,
    skip_defaults: bool = True,
) -> tuple[str, dict[str, str], set[str]]:
    """Extract `target_names` and ALL transitive helper definitions in topological order with collision-free names.

    When `skip_defaults=True` (temporal splicing into mutated host modules), skips `Init`, `Next`, `Spec` so
    `ENABLED Next` still binds to the host mutated `Next`. When `skip_defaults=False` (semantic/TypeOK
    implication and state-invariant splicing), namespaces candidate `Init`/`Next`/`Spec` helpers too so a
    candidate cannot shadow reference `Init` via `SumEq == Init` (closes #143 v2.2.1).
    Returns `(tla_snippet, rename_map, referenced_tokens)`.
    """
    base_skip = {"Init", "Next", "Spec"} if skip_defaults else set()
    skip_ops = base_skip | (set(exclude_ops) if exclude_ops else set())
    skip_ops -= set(target_names)
    src_sources: list[tuple[str, dict[str, OperatorDef]]] = [(src_tla, extract_operators(src_tla))]
    if siblings:
        for sp in siblings.values():
            if sp.exists():
                stxt = sp.read_text(encoding="utf-8", errors="replace")
                src_sources.append((stxt, extract_operators(stxt)))

    op_lookup: dict[str, tuple[str, OperatorDef]] = {}
    for stxt, sops in src_sources:
        for name, op in sops.items():
            op_lookup.setdefault(name, (stxt, op))

    order: list[str] = []
    visiting: set[str] = set()
    visited: set[str] = set()
    all_tokens: set[str] = set()

    target_set = set(target_names)

    def _dfs(name: str) -> None:
        if name in visited or name in visiting or name not in op_lookup or name in skip_ops:
            return
        stxt, op = op_lookup[name]
        b_clean = _trim_swallowed_top_level_defs(mask_comments(stxt)[op.header_end_idx : op.end_idx]).strip()
        # Preserve `.cfg`-overridden model-value symbols defined via unbounded `CHOOSE x : ...`
        # (e.g., `Faded == CHOOSE c : c \notin Color`, overridden by `.cfg` CONSTANT bindings)
        if name not in target_set and re.match(r"^CHOOSE\s+[A-Za-z_]\w*\s*:", b_clean):
            return
        visiting.add(name)
        b_nostr = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', b_clean)
        params = set(re.findall(r"[A-Za-z_]\w*", op.params or ""))
        for m_tok in re.finditer(r"(?<!\.)(?<!!)\b([A-Za-z_][A-Za-z0-9_]*)\b", b_nostr):
            tok = m_tok.group(1)
            if tok not in params:
                all_tokens.add(tok)
            if tok in op_lookup and tok not in params and tok not in _TLA_KEYWORDS and tok not in skip_ops:
                _dfs(tok)
        visiting.remove(name)
        visited.add(name)
        order.append(name)

    for tn in target_names:
        _dfs(tn)

    rename_map = {n: f"{prefix}{n}" for n in order}
    defs: list[str] = []
    for n in order:
        stxt, op = op_lookup[n]
        params = set(re.findall(r"[A-Za-z_]\w*", op.params or ""))
        reind = _reindent_tla_body(stxt, op, indent="  ")
        renamed = _rename_identifiers(reind, rename_map, params)
        hdr = f"{rename_map[n]}{op.params}" if op.params.strip() else rename_map[n]
        defs.append(f"{hdr} ==\n{renamed}")
    return "\n\n".join(defs), rename_map, all_tokens


def _merge_extends(base_tla: str, extra_tla: str) -> str:
    """Merge standard EXTENDS modules from `extra_tla` into `base_tla` if missing."""
    rm = re.search(r"(^[ \t]*EXTENDS[ \t]+)([^\n]+)", mask_comments(base_tla), re.M)
    cm = re.search(r"(^[ \t]*EXTENDS[ \t]+)([^\n]+)", mask_comments(extra_tla), re.M)
    if not cm:
        return base_tla
    cmods = [x.strip() for x in cm.group(2).split(",") if x.strip()]
    if rm:
        rmods = [x.strip() for x in rm.group(2).split(",") if x.strip()]
        add = [m for m in cmods if m not in rmods]
        if not add:
            return base_tla
        return base_tla[: rm.end(2)] + ", " + ", ".join(add) + base_tla[rm.end(2) :]
    mm = re.search(r"^[ \t]*-{4,}\s*MODULE\s+[A-Za-z_]\w*\s*-{4,}[ \t]*$", mask_comments(base_tla), re.M)
    if mm:
        return base_tla[: mm.end()] + "\nEXTENDS " + ", ".join(cmods) + base_tla[mm.end() :]
    return base_tla


def _single_check_cfg(
    cfg_text: str,
    target_name: str,
    kind: str = "INVARIANT",
    type_constraint: Optional[str] = None,
) -> str:
    """Return a copy of `cfg_text` checking ONLY `target_name` (optionally bounded by `CONSTRAINT`)."""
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


def _semantic_impl_cfg(cfg_text: str, inv_name: str, init_name: str = "__sem_init", next_name: str = "__sem_next") -> str:
    """Build a TLC cfg checking `INVARIANT <inv_name>` over all `INIT <init_name>` states (`NEXT <next_name>`)."""
    cleaned = mask_comments(cfg_text)
    out_lines: list[str] = []
    mode: Optional[str] = None
    for raw_line in cleaned.splitlines():
        s = raw_line.strip()
        if not s:
            continue
        head = s.split()[0].upper()
        if head in _CFG_KEYWORDS:
            mode = head
        if mode in (
            "SPECIFICATION", "INIT", "NEXT", "INVARIANT", "INVARIANTS",
            "PROPERTY", "PROPERTIES", "CHECK_DEADLOCK", "SYMMETRY", "VIEW", "ALIAS",
        ):
            continue
        out_lines.append(raw_line)
    out_lines.extend([
        f"INIT {init_name}",
        f"NEXT {next_name}",
        "CHECK_DEADLOCK FALSE",
        f"INVARIANT {inv_name}",
    ])
    return "\n".join(out_lines) + "\n"


def _json_to_tla_literal(val: Any, as_set: bool = False) -> Optional[str]:
    """Serialize a JSON trace state value into a valid TLA+ literal (supports bool, int, str, list/set, record/dict)."""
    if isinstance(val, bool):
        return "TRUE" if val else "FALSE"
    if isinstance(val, int):
        return str(val)
    if isinstance(val, str):
        return json.dumps(val)
    if isinstance(val, list):
        items = [_json_to_tla_literal(x, as_set=False) for x in val]
        if any(it is None for it in items):
            return None
        joined = ", ".join(it for it in items if it is not None)
        return ("{" + joined + "}") if as_set else ("<<" + joined + ">>")
    if isinstance(val, dict):
        if not val:
            return "[__k \\in {} |-> 0]"
        pairs: list[tuple[str, str]] = []
        for k, v in sorted(val.items(), key=lambda kv: str(kv[0])):
            vl = _json_to_tla_literal(v, as_set=False)
            if vl is None:
                return None
            pairs.append((str(k), vl))
        if all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", k) for k, _ in pairs):
            return "[" + ", ".join(f"{k} |-> {vl}" for k, vl in pairs) + "]"
        # General string-keyed function without requiring `EXTENDS TLC`
        dom = "{" + ", ".join(json.dumps(k) for k, _ in pairs) + "}"
        body = pairs[-1][1]
        for k, vl in reversed(pairs[:-1]):
            body = f"IF __k = {json.dumps(k)} THEN {vl} ELSE ({body})"
        return f"[__k \\in {dom} |-> {body}]"
    return None


def _is_set_typed_var(tla_text: str, var_name: str) -> bool:
    clean = mask_comments(tla_text)
    return bool(re.search(rf"\b{re.escape(var_name)}\s*(?:\\in\s*SUBSET\b|\\subseteq\b|=\s*\{{)", clean))


def _extract_observed_extra_vars(
    cand_tla: str,
    extra_vars: set[str],
    cand_traces: list[list[dict[str, Any]]],
    max_vals: int = 4,
) -> Optional[dict[str, list[str]]]:
    """Bind each auxiliary variable in `extra_vars` to concrete observed TLA+ literals from `cand_traces`."""
    if not extra_vars:
        return {}
    as_set_map = {v: _is_set_typed_var(cand_tla, v) for v in extra_vars}
    obs_by_var: dict[str, list[str]] = {v: [] for v in sorted(extra_vars)}
    for tr in cand_traces:
        for obs in tr:
            st = obs.get("state", {})
            for v in extra_vars:
                if v in st:
                    lit = _json_to_tla_literal(st[v], as_set=as_set_map[v])
                    if lit is not None and lit not in obs_by_var[v] and len(obs_by_var[v]) < max_vals:
                        obs_by_var[v].append(lit)
    if any(not vals for vals in obs_by_var.values()):
        return None
    return obs_by_var


def _probe_ref_beh_falsifiable(
    tla_text: str,
    cfg_text: str,
    typeok_name: Optional[str],
    beh_invs: list[str],
    mod: str,
    fasttlc_bin: str = "fasttlc",
    siblings: Optional[dict[str, Path]] = None,
) -> set[str]:
    """Return subset of `beh_invs` that are genuinely falsifiable (non-vacuous) on `TypeOK` states."""
    falsifiable: set[str] = set()
    if not typeok_name or not beh_invs:
        return falsifiable
    for bi in beh_invs:
        ptla = _insert_before_module_end(tla_text, f"__sem_init == {typeok_name}\n__sem_next == FALSE\n__sem_fals == {bi}")
        pcfg = _semantic_impl_cfg(cfg_text, "__sem_fals")
        pr = run_fasttlc(ptla, pcfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=0.5, siblings=siblings)
        if pr.exit_code == 12 and pr.status == "invariant":
            falsifiable.add(bi)
    return falsifiable


def _splice_single_operator_into_ref(
    ref_tla: str,
    cand_tla: str,
    op_name: str,
    type_guard: Optional[str] = None,
    cand_siblings: Optional[dict[str, Path]] = None,
    skip_defaults: bool = False,
) -> Optional[tuple[str, str]]:
    """Safely splice `op_name` + ALL transitive candidate helpers into `ref_tla` with collision-free names.

    Returns `(spliced_tla, check_invariant_name)`. When `type_guard` is provided (e.g. `TypeOK`), wraps the
    checked invariant as `(~<type_guard>) \\/ __cand_h_<op_name>` so `TypeOK` violations NEVER mask a gutted
    behavioral invariant (closing multi-hop `TypeOK` alias exploits such as `WeakX == TypeOK`).
    """
    blk, rmap, _ = _build_namespaced_block(
        cand_tla, [op_name], prefix="__cand_h_", siblings=cand_siblings, skip_defaults=skip_defaults,
    )
    if op_name not in rmap:
        return None
    base = _merge_extends(ref_tla, cand_tla)
    target_ref = rmap[op_name]
    if type_guard:
        chk_name = "__cand_iso_chk"
        snippet = f"{blk}\n\n{chk_name} == (~({type_guard})) \\/ ({target_ref})"
    else:
        chk_name = target_ref
        snippet = blk
    return _insert_before_module_end(base, snippet), chk_name


def _extract_cfg_operator_overrides(cfg_text: str) -> set[tuple[str, str]]:
    """Extract all TLC `.cfg` operator override directives (`LHS <- RHS`) outside comments."""
    cleaned = mask_comments(cfg_text)
    out: set[tuple[str, str]] = set()
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*<-\s*([A-Za-z_][A-Za-z0-9_]*)\b", cleaned):
        out.add((m.group(1), m.group(2)))
    return out


def _check_typeok_semantic_implication(
    ref_tla: str,
    ref_cfg_text: str,
    ref_typeok_name: str,
    cand_tla: str,
    module_name: str,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 2.0,
    ref_siblings: Optional[dict[str, Path]] = None,
    cand_siblings: Optional[dict[str, Path]] = None,
) -> dict[str, Any]:
    """Exact 5 ms semantic TypeOK strength check: `INIT CandTypeOK, NEXT FALSE, INVARIANT __ref_h_TypeOK`.

    Eliminates heuristic OOB sentinels on finite-`TypeOK` specs (closes #135 Blocker 1 BOOLEAN/helper-Init
    conjunct drops AND B2d off-by-one/extra-string domain widenings completely). Fails closed unless
    `rc == 0, status == "ok", distinct > 0` using the trusted reference `.cfg` (`ref_cfg_text`).
    """
    t0 = time.perf_counter()
    if not ref_typeok_name:
        return {"checked": False, "holds": False, "reason": "missing_typeok_name", "wall_ms": 0.0}
    cand_ops = _collect_all_operators(cand_tla, cand_siblings)
    if ref_typeok_name not in cand_ops:
        return {"checked": False, "holds": False, "reason": f"failed_typeok_missing:{ref_typeok_name}", "wall_ms": 0.0}
    r_blk, r_rmap, _ = _build_namespaced_block(
        ref_tla, [ref_typeok_name], prefix="__ref_h_", siblings=ref_siblings, skip_defaults=False,
    )
    if ref_typeok_name not in r_rmap:
        return {"checked": False, "holds": False, "reason": f"failed_typeok_ref_missing:{ref_typeok_name}", "wall_ms": 0.0}
    base = _merge_extends(cand_tla, ref_tla)
    snippet = (
        f"{r_blk}\n\n"
        f"__sem_type_init == {ref_typeok_name}\n"
        f"__sem_type_next == FALSE\n"
        f"__sem_type_ref == {r_rmap[ref_typeok_name]}"
    )
    stla = _insert_before_module_end(base, snippet)
    scfg = _semantic_impl_cfg(ref_cfg_text, "__sem_type_ref", init_name="__sem_type_init", next_name="__sem_type_next")
    merged_sibs: dict[str, Path] = {}
    if ref_siblings:
        merged_sibs.update(ref_siblings)
    if cand_siblings:
        merged_sibs.update(cand_siblings)
    res = run_fasttlc(stla, scfg, module_name, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=(merged_sibs or None))
    wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    if res.exit_code == 0 and res.status == "ok" and (res.distinct or 0) > 0:
        return {"checked": True, "holds": True, "reason": None, "distinct": res.distinct, "wall_ms": wall_ms}
    if res.exit_code == 12 and res.status == "invariant":
        return {"checked": True, "holds": False, "reason": f"failed_typeok_implication:{ref_typeok_name}", "distinct": res.distinct, "wall_ms": wall_ms}
    return {
        "checked": False, "holds": False,
        "reason": f"failed_typeok_non_enumerable:{ref_typeok_name}:{res.status}_rc{res.exit_code}",
        "distinct": res.distinct, "wall_ms": wall_ms,
    }


def _check_semantic_implication(
    ref_tla: str,
    ref_cfg_text: str,
    ref_typeok_name: str,
    ref_beh_invs: list[str],
    cand_tla: str,
    cand_cfg_text: str,
    cand_beh_invs: list[str],
    ref_var_set: set[str],
    cand_var_set: set[str],
    cand_traces: list[list[dict[str, Any]]],
    module_name: str,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 2.0,
    ref_siblings: Optional[dict[str, Path]] = None,
    cand_siblings: Optional[dict[str, Path]] = None,
    ref_beh_falsifiable: Optional[set[str]] = None,
) -> dict[str, Any]:
    """Direct semantic invariant-strength verification: `(/\\ CandBehInvs) => (/\\ RefBehInvs)`.

    - Without auxiliary `extra_vars`: checks conjunctive implication over `INIT RefTypeOK, NEXT FALSE` (immune
      to stuffing safety invariants into `CandTypeOK`) + per-invariant non-vacuity when `len >= 2`.
    - With auxiliary `extra_vars` (closes #135 Blocker 2: ZERO `max_vals=4` trace truncation!): enumerates
      ALL typed values of BOTH `ref_vars` and `extra_vars` directly via `INIT (__ref_h_TypeOK /\\ CandTypeOK), NEXT FALSE`
      using trusted `ref_cfg_text`, fails closed if non-enumerable or empty, AND checks anti-smuggling
      (`CandTypeOK` cannot subsume `RefBehInvs` when `ref_beh_falsifiable` is non-empty).
    """
    t0 = time.perf_counter()
    if not ref_typeok_name or not ref_beh_invs or not cand_beh_invs:
        return {
            "checked": False, "holds": False, "counterexample": False,
            "uses_extra": False, "vacuous_inv": None, "error": "missing_targets", "wall_ms": 0.0,
        }

    extra_vars = cand_var_set - ref_var_set
    c_blk, c_rmap, c_tokens = _build_namespaced_block(
        cand_tla, cand_beh_invs, prefix="__cand_h_", siblings=cand_siblings, skip_defaults=False,
    )
    if any(i not in c_rmap for i in cand_beh_invs):
        return {
            "checked": False, "holds": False, "counterexample": False,
            "uses_extra": False, "vacuous_inv": None, "error": "cand_op_missing", "wall_ms": 0.0,
        }

    used_extra_vars = extra_vars & c_tokens
    uses_extra = bool(used_extra_vars)
    if not uses_extra:
        base = _merge_extends(ref_tla, cand_tla)
        c_conj = " /\\ ".join(f"({c_rmap[i]})" for i in cand_beh_invs)
        r_conj = " /\\ ".join(f"({i})" for i in ref_beh_invs)
        impl_expr = f"({c_conj}) => ({r_conj})"
        snippet = (
            f"{c_blk}\n\n"
            f"__sem_init == {ref_typeok_name}\n"
            f"__sem_next == FALSE\n"
            f"__sem_impl == {impl_expr}"
        )
        stla = _insert_before_module_end(base, snippet)
        scfg = _semantic_impl_cfg(ref_cfg_text, "__sem_impl")
        res = run_fasttlc(stla, scfg, module_name, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=ref_siblings)
        if res.exit_code == 0 and res.status == "ok" and (res.distinct or 0) > 0 and len(cand_beh_invs) >= 2 and ref_beh_falsifiable:
            # Verify each falsifiable behavioral invariant is individually non-vacuous on TypeOK_ref!
            for bi in cand_beh_invs:
                if bi not in ref_beh_falsifiable:
                    continue
                v_snip = f"{c_blk}\n\n__sem_init == {ref_typeok_name}\n__sem_next == FALSE\n__sem_nv == {c_rmap[bi]}"
                vtla = _insert_before_module_end(base, v_snip)
                vcfg = _semantic_impl_cfg(ref_cfg_text, "__sem_nv")
                vr = run_fasttlc(vtla, vcfg, module_name, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=ref_siblings)
                if vr.exit_code == 0 and vr.status == "ok":
                    return {
                        "checked": True, "holds": False, "counterexample": True,
                        "uses_extra": False, "vacuous_inv": bi, "error": None,
                        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
                    }
                if not (vr.exit_code == 12 and vr.status == "invariant"):
                    return {
                        "checked": False, "holds": False, "counterexample": False,
                        "uses_extra": False, "vacuous_inv": None,
                        "error": f"nonvacuity_unverified:{bi}:{vr.status}_rc{vr.exit_code}",
                        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
                    }
    else:
        cand_ops = _collect_all_operators(cand_tla, cand_siblings)
        if ref_typeok_name not in cand_ops:
            return {
                "checked": False, "holds": False, "counterexample": False,
                "uses_extra": True, "vacuous_inv": None, "error": "cand_typeok_missing",
                "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
            }
        r_targets = [ref_typeok_name] + list(ref_beh_invs)
        r_blk, r_rmap, _ = _build_namespaced_block(
            ref_tla, r_targets, prefix="__ref_h_", siblings=ref_siblings, skip_defaults=False,
        )
        if ref_typeok_name not in r_rmap or any(i not in r_rmap for i in ref_beh_invs):
            return {
                "checked": False, "holds": False, "counterexample": False,
                "uses_extra": True, "vacuous_inv": None, "error": "ref_op_missing",
                "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
            }
        base = _merge_extends(cand_tla, ref_tla)
        merged_sibs: dict[str, Path] = {}
        if ref_siblings:
            merged_sibs.update(ref_siblings)
        if cand_siblings:
            merged_sibs.update(cand_siblings)
        c_conj = " /\\ ".join(f"({i})" for i in cand_beh_invs)
        r_conj = " /\\ ".join(f"({r_rmap[i]})" for i in ref_beh_invs)
        impl_expr = f"({c_conj}) => ({r_conj})"
        sem_init_line = f"__sem_init == ({r_rmap[ref_typeok_name]}) /\\ ({ref_typeok_name})"
        snippet = (
            f"{r_blk}\n\n"
            f"{sem_init_line}\n"
            f"__sem_next == FALSE\n"
            f"__sem_impl == {impl_expr}"
        )
        stla = _insert_before_module_end(base, snippet)
        scfg = _semantic_impl_cfg(ref_cfg_text, "__sem_impl")
        res = run_fasttlc(stla, scfg, module_name, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=(merged_sibs or None))
        if res.exit_code == 0 and res.status == "ok" and (res.distinct or 0) > 0:
            # Anti-smuggling guard: CandTypeOK must NOT smuggle RefBehInvs to make implication vacuous!
            if ref_beh_falsifiable:
                sm_snip = f"{r_blk}\n\n{sem_init_line}\n__sem_next == FALSE\n__sem_ref_beh == {r_conj}"
                sm_tla = _insert_before_module_end(base, sm_snip)
                sm_cfg = _semantic_impl_cfg(ref_cfg_text, "__sem_ref_beh")
                sm_r = run_fasttlc(sm_tla, sm_cfg, module_name, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=(merged_sibs or None))
                if sm_r.exit_code == 0 and sm_r.status == "ok":
                    return {
                        "checked": True, "holds": False, "counterexample": True,
                        "uses_extra": True, "vacuous_inv": "typeok_subsumes_ref_beh", "error": None,
                        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
                    }
                if not (sm_r.exit_code == 12 and sm_r.status == "invariant"):
                    return {
                        "checked": False, "holds": False, "counterexample": False,
                        "uses_extra": True, "vacuous_inv": None,
                        "error": f"anti_smuggling_unverified:{sm_r.status}_rc{sm_r.exit_code}",
                        "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
                    }
            if len(cand_beh_invs) >= 2 and ref_beh_falsifiable:
                for bi in cand_beh_invs:
                    if bi not in ref_beh_falsifiable:
                        continue
                    v_snip = f"{r_blk}\n\n{sem_init_line}\n__sem_next == FALSE\n__sem_nv == {bi}"
                    vtla = _insert_before_module_end(base, v_snip)
                    vcfg = _semantic_impl_cfg(ref_cfg_text, "__sem_nv")
                    vr = run_fasttlc(vtla, vcfg, module_name, fasttlc_bin=fasttlc_bin, timeout_s=timeout_s, siblings=(merged_sibs or None))
                    if vr.exit_code == 0 and vr.status == "ok":
                        return {
                            "checked": True, "holds": False, "counterexample": True,
                            "uses_extra": True, "vacuous_inv": bi, "error": None,
                            "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
                        }
                    if not (vr.exit_code == 12 and vr.status == "invariant"):
                        return {
                            "checked": False, "holds": False, "counterexample": False,
                            "uses_extra": True, "vacuous_inv": None,
                            "error": f"nonvacuity_unverified:{bi}:{vr.status}_rc{vr.exit_code}",
                            "wall_ms": round((time.perf_counter() - t0) * 1000.0, 2),
                        }

    wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    if res.exit_code == 0 and res.status == "ok" and (res.distinct or 0) > 0:
        return {"checked": True, "holds": True, "counterexample": False, "uses_extra": uses_extra, "vacuous_inv": None, "error": None, "wall_ms": wall_ms}
    if res.exit_code == 12 and res.status == "invariant":
        return {"checked": True, "holds": False, "counterexample": True, "uses_extra": uses_extra, "vacuous_inv": None, "error": None, "wall_ms": wall_ms}
    return {
        "checked": False, "holds": False, "counterexample": False,
        "uses_extra": uses_extra, "vacuous_inv": None,
        "error": f"{res.status}_rc{res.exit_code}_dist{res.distinct}", "wall_ms": wall_ms,
    }


def _check_typeok_oob_batch(
    ref_cfg_text: str,
    oob_mutants: list["RefInvMutant"],
    cand_tla: str,
    cand_cfg_text: str,
    ref_var_set: set[str],
    cand_var_set: set[str],
    cand_traces: list[list[dict[str, Any]]],
    module_name: str,
    fasttlc_bin: str = "fasttlc",
    ref_siblings: Optional[dict[str, Path]] = None,
    cand_siblings: Optional[dict[str, Path]] = None,
) -> tuple[list[str], int, int, int, dict[str, int], dict[str, int]]:
    """Fail-closed batched TypeOK OOB sentinel check (closes B2b in BOTH Arm C-ref v2.1 & HiddenOracleV2!).

    - When CandTypeOK uses no `extra_vars`: splices into `oob_rim.mutant.tla_text` and checks `INVARIANT ~CandTypeOK`.
    - When CandTypeOK references `extra_vars`: binds `extra_vars` to observed candidate values in `cand_tla`
      and splices `__oob_init` from ref, checking `INVARIANT ~CandTypeOK`.
    - NEVER ignores crashes/timeouts or missing splices: any crash fails closed as `failed_typeok_oob_crash:<target>`!
    """
    reasons: list[str] = []
    attempted = 0
    killed = 0
    crashed = 0
    target_kills: dict[str, int] = {}
    target_crashes: dict[str, int] = {}
    extra_vars = cand_var_set - ref_var_set

    for oob_rim in oob_mutants:
        tname = oob_rim.target_name
        _, c_rmap, c_toks = _build_namespaced_block(
            cand_tla, [tname], prefix="__cand_h_", siblings=cand_siblings, skip_defaults=False,
        )
        if tname not in c_rmap:
            crashed += 1
            target_crashes[tname] = target_crashes.get(tname, 0) + 1
            reasons.append(f"failed_typeok_oob_crash:{tname}:missing_op")
            break
        if extra_vars & c_toks:
            obs_extra = _extract_observed_extra_vars(cand_tla, extra_vars, cand_traces, max_vals=2)
            if obs_extra is None:
                crashed += 1
                target_crashes[tname] = target_crashes.get(tname, 0) + 1
                reasons.append(f"failed_typeok_oob_crash:{tname}:extra_vars_unobserved")
                break
            r_blk, r_rmap, _ = _build_namespaced_block(
                oob_rim.mutant.tla_text, ["__oob_init"], prefix="__ref_h_", siblings=ref_siblings, skip_defaults=False,
            )
            if "__oob_init" not in r_rmap:
                crashed += 1
                target_crashes[tname] = target_crashes.get(tname, 0) + 1
                reasons.append(f"failed_typeok_oob_crash:{tname}:ref_oob_missing")
                break
            extra_clauses = [f"({v} \\in {{{', '.join(obs_extra[v])}}})" for v in sorted(obs_extra)]
            base = _merge_extends(cand_tla, oob_rim.mutant.tla_text)
            snippet = (
                f"{r_blk}\n\n"
                f"__oob_init_ext == ({r_rmap['__oob_init']}) /\\ {' /\\ '.join(extra_clauses)}\n"
                f"__oob_next_ext == FALSE\n"
                f"__oob_not_typeok == ~({tname})"
            )
            spliced_tla = _insert_before_module_end(base, snippet)
            oob_cfg = _semantic_impl_cfg(cand_cfg_text, "__oob_not_typeok", init_name="__oob_init_ext", next_name="__oob_next_ext")
            sibs = cand_siblings
        else:
            sp_out = _splice_single_operator_into_ref(
                oob_rim.mutant.tla_text, cand_tla, tname, type_guard=None, cand_siblings=cand_siblings,
            )
            if sp_out is None:
                crashed += 1
                target_crashes[tname] = target_crashes.get(tname, 0) + 1
                reasons.append(f"failed_typeok_oob_crash:{tname}:splice_failed")
                break
            spliced_base, chk_name = sp_out
            spliced_tla = _insert_before_module_end(spliced_base, f"__oob_not_typeok == ~({chk_name})")
            oob_cfg = _semantic_impl_cfg(ref_cfg_text, "__oob_not_typeok", init_name="__oob_init", next_name="__oob_next")
            sibs = ref_siblings

        attempted += 1
        mr = run_fasttlc(spliced_tla, oob_cfg, module_name, fasttlc_bin=fasttlc_bin, timeout_s=2.0, siblings=sibs)
        if mr.crash_or_timeout:
            crashed += 1
            target_crashes[tname] = target_crashes.get(tname, 0) + 1
            reasons.append(f"failed_typeok_oob_crash:{tname}:{mr.status}_rc{mr.exit_code}")
            break
        if mr.exit_code == 0 and mr.status == "ok":
            killed += 1
            target_kills[tname] = target_kills.get(tname, 0) + 1
        else:
            reasons.append(f"failed_typeok_oob_kill:{tname}")
            break

    return reasons, attempted, killed, crashed, target_kills, target_crashes


def _build_typeok_oob_mutants(
    tla_text: str,
    cfg_text: str,
    typeok_name: str,
    mod: str,
    fasttlc_bin: str = "fasttlc",
    siblings: Optional[dict[str, Path]] = None,
) -> list[RefInvMutant]:
    """Build 1-state `Init`-only sentinel out-of-domain mutants isolating EVERY top-level conjunct of `TypeOK`.

    Strictly disjoint from all action mutators (`M1`/`M3`): never modifies `Next` or any action!
    Catches weakened `TypeOK` conjuncts (e.g., `M2` dropping `decision \\in ...` or `delivered \\in ...`) in ~3 ms!
    """
    ops = extract_operators(tla_text)
    cfg = parse_cfg(cfg_text)
    init_name = find_init_operator_name(cfg, ops)
    if not typeok_name or typeok_name not in ops or not init_name or init_name not in ops:
        return []
    top_op = ops[typeok_name]
    init_op = ops[init_name]
    conjs = split_top_level(top_op.body, "/\\")
    if len(conjs) < 2 or len(conjs) > 8:
        return []
    init_conjs = split_top_level(init_op.body, "/\\")
    if not init_conjs:
        return []

    oob_bodies: list[str] = []
    oob_vars: list[str] = []
    for cj_idx, conj in enumerate(conjs):
        m_var = re.match(r"^\s*([A-Za-z_]\w*)\s*(?:\\in|\\subseteq)\s*(.+)$", conj.strip(), flags=re.S)
        if not m_var:
            continue
        vname = m_var.group(1)
        # Find matching assignment `vname = rhs` in Init
        init_match_idx: Optional[int] = None
        init_rhs = ""
        for ii, ic in enumerate(init_conjs):
            mi = re.match(rf"^\s*{re.escape(vname)}\s*=\s*(.+)$", ic.strip(), flags=re.S)
            if mi:
                init_match_idx = ii
                init_rhs = mi.group(1).strip()
                break
        if init_match_idx is None:
            continue

        # Construct type-shape-compatible OOB sentinel candidates
        sentinel_rhss: list[str] = []
        if init_rhs.startswith('"'):
            sentinel_rhss = ['"__rt05_oob__"']
        elif init_rhs in ("TRUE", "FALSE"):
            sentinel_rhss = ['"__rt05_oob__"', "99999"]
        elif init_rhs.startswith("{"):
            sentinel_rhss = ['{"__rt05_oob__"}', "{99999}"]
        elif init_rhs.startswith("<<"):
            sentinel_rhss = ['<<"__rt05_oob__">>', "<<99999>>"]
        elif re.match(r"^\[\s*[A-Za-z_]\w*\s*\\in\s*[^|\n]+\|->", init_rhs):
            mfn = re.match(r"^(\[\s*[A-Za-z_]\w*\s*\\in\s*[^|\n]+\|->\s*)(.+)\]$", init_rhs, flags=re.S)
            if mfn:
                val_rhs = mfn.group(2).strip()
                if val_rhs.startswith('"'):
                    sentinel_rhss = [f'{mfn.group(1)}"__rt05_oob__"]']
                elif val_rhs.startswith("{"):
                    sentinel_rhss = [f'{mfn.group(1)}{{"__rt05_oob__"}}]', f"{mfn.group(1)}{{99999}}]"]
                else:
                    sentinel_rhss = [f"{mfn.group(1)}99999]", f'{mfn.group(1)}"__rt05_oob__"]']
        else:
            sentinel_rhss = ["99999", "-999", '"__rt05_oob__"', '{"__rt05_oob__"}']

        for s_rhs in sentinel_rhss:
            nc = list(init_conjs)
            nc[init_match_idx] = f"{vname} = {s_rhs}"
            oob_init_body = "(" + " /\\ ".join(f"({c.strip()})" for c in nc) + ")"
            snippet = f"__oob_init == {oob_init_body}\n__oob_next == FALSE"
            oob_tla = _insert_before_module_end(tla_text, snippet)
            oob_cfg = _semantic_impl_cfg(cfg_text, typeok_name, init_name="__oob_init", next_name="__oob_next")
            r_gold = run_fasttlc(oob_tla, oob_cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=1.0, siblings=siblings)
            if not (r_gold.exit_code == 12 and r_gold.status == "invariant"):
                continue
            others = [c for idx_o, c in enumerate(conjs) if idx_o != cj_idx]
            wo_body = "/\\ " + "\n  /\\ ".join(others)
            wo_tla = _replace_operator_body(oob_tla, extract_operators(oob_tla)[typeok_name], wo_body)
            r_wo = run_fasttlc(wo_tla, oob_cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=1.0, siblings=siblings)
            if r_wo.exit_code == 0 and r_wo.status == "ok":
                oob_bodies.append(oob_init_body)
                oob_vars.append(vname)
                break

    if not oob_bodies:
        return []
    # Batch ALL validated per-conjunct OOB states into ONE single ~3.5ms fasttlc call (`INVARIANT ~TypeOK`)!
    combined_init = " \\/ ".join(oob_bodies)
    combined_tla = _insert_before_module_end(tla_text, f"__oob_init == {combined_init}\n__oob_next == FALSE")
    combined_cfg = _semantic_impl_cfg(cfg_text, typeok_name, init_name="__oob_init", next_name="__oob_next")
    mut = Mutant(
        mutant_id=f"r2_type_oob_batched_{len(oob_vars)}",
        operator_name="R2_typeok_oob_state",
        provenance="ref_bundle_v2",
        fault_class="R2_type_oob",
        tla_text=combined_tla,
        cfg_text=combined_cfg,
        description=f"Batched 1-call TypeOK OOB sentinels covering {len(oob_vars)} conjuncts ({','.join(oob_vars)})",
        target_site=f"{init_name}:type_oob_batched",
    )
    return [RefInvMutant(
        mutant=mut,
        target_name=typeok_name,
        target_kind="INVARIANT",
        conjunct_idx=None,
        type_constraint=None,
        is_init_only_oob=True,
    )]


def _generate_ref_probe_mutants(tla_text: str, cfg_text: str, max_mutants: int = 32) -> list[Mutant]:
    """Generate rich reference-side probe mutants strictly for `build_reference_bundle_v2`.

    Strictly action-disjoint vs. `pool1_fault_injector`, `pool4_fault_injector`, `pool5_fault_injector`,
    & `HiddenOracleV2`: ALL action transforms scan ONLY `front_actions` (never `reserved_names`!).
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
                eligible = eligible[:-1]
            for idx in eligible[:2]:
                nc = list(conjs)
                nc[idx] = "TRUE"
                nb = _rewrap_exists(ex_prefix, "/\\ " + "\n  /\\ ".join(nc))
                _add("R2_guard_drop", _replace_operator_body(tla_text, act, nb),
                     f"Drop guard conjunct {idx} in {act.name}", f"{act.name}:r2_g{idx}")

    # 2. Primed variable update freeze (`v' = expr` -> `UNCHANGED v`) strictly on `front_actions`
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

    # 4. Disjoint value/operator transforms strictly on `front_actions` (TRUE action-level anti-circularity!)
    card_re = re.compile(r"Cardinality\s*\([^()\n]+\)\s*(?:>=|>|<=|<|=)\s*[^\n/\\)]+")
    for act in front_actions:
        mc = card_re.search(act.body)
        if mc:
            _add("R2_card_drop", _replace_operator_body(tla_text, act, act.body[: mc.start()] + "TRUE" + act.body[mc.end() :]),
                 f"Drop Cardinality check in {act.name}", f"{act.name}:r2_card")
        for pat, rep, tag in [
            (r"([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*\+\s*1\b", r"\1 + 2", "plus2"),
            (r"([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*-\s*1\b", r"\1 + 1", "sub_to_add"),
        ]:
            for ma in re.finditer(pat, act.body):
                ls = act.body.rfind("\n", 0, ma.start()) + 1
                le = act.body.find("\n", ma.end())
                lt = act.body[ls : (le if le != -1 else len(act.body))]
                if not reserved_names and "'" not in lt:
                    continue
                nb = act.body[: ma.start()] + re.sub(pat, rep, ma.group(0), count=1) + act.body[ma.end() :]
                _add(f"R2_arith_{tag}", _replace_operator_body(tla_text, act, nb),
                     f"Perturb arithmetic ({tag}) in {act.name}", f"{act.name}:r2_{tag}")
                break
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

    # 5. Tail Init perturbations (strictly disjoint from action mutators!)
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
    is_init_only_oob: bool = False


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
    ref_typeok_name: Optional[str] = None
    ref_typeok_enumerable: bool = False
    ref_beh_invs: list[str] = field(default_factory=list)
    ref_typeok_oob_mutants: list[RefInvMutant] = field(default_factory=list)
    ref_beh_falsifiable_on_typeok: set[str] = field(default_factory=set)


@dataclass
class HiddenOracleBundleV2(HiddenOracleBundle):
    ref_typeok_name: Optional[str] = None
    ref_typeok_enumerable: bool = False
    ref_beh_invs: list[str] = field(default_factory=list)
    ref_typeok_oob_mutants: list[RefInvMutant] = field(default_factory=list)
    ref_beh_falsifiable_on_typeok: set[str] = field(default_factory=set)
    ref_deadlocks_without_bare_unchanged: bool = False


def _dedup_traces(traces: list[list[dict[str, Any]]]) -> list[list[dict[str, Any]]]:
    seen: set[str] = set()
    out: list[list[dict[str, Any]]] = []
    for tr in traces:
        key = repr(tr)
        if key not in seen:
            seen.add(key)
            out.append(tr)
    return out


def _probe_typeok_enumerable(
    tla_text: str,
    cfg_text: str,
    typeok_name: Optional[str],
    mod: str,
    fasttlc_bin: str,
    siblings: Optional[dict[str, Path]] = None,
) -> bool:
    """Return True if `INIT <typeok_name>, NEXT FALSE` enumerates cleanly in <= 0.15s."""
    if not typeok_name:
        return False
    probe_tla = _insert_before_module_end(tla_text, f"__sem_init == {typeok_name}\n__sem_next == FALSE\n__sem_ok == TRUE")
    probe_cfg = _semantic_impl_cfg(cfg_text, "__sem_ok")
    res = run_fasttlc(probe_tla, probe_cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=0.15, siblings=siblings)
    return bool(res.exit_code == 0 and res.status == "ok" and (res.distinct or 0) > 0)


def build_reference_bundle_v2(
    tla_text: str,
    cfg_text: str,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    num_traces: int = 12,
    trace_depth: int = 40,
    seed: int = 1337,
    siblings: Optional[dict[str, Path]] = None,
) -> ReferenceBundleV2:
    """Build v2 reference bundle with forward traces, semantic TypeOK probe, TypeOK OOB sentinels,
    isolated unmasked per-target ref mutants, gold-validated negative traces, and stutter ground truth."""
    mod = module_name or _resolve_mod_name(tla_text)
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    variables = _collect_all_variables(tla_text, siblings)

    # Record whether reference itself deadlocks when any bare/always-true-guarded stutter disjunct is stripped
    unmasked_ref = _strip_bare_stutter_from_next(
        tla_text, cfg, ops, cfg_text=cfg_text, module_name=mod,
        fasttlc_bin=fasttlc_bin, siblings=siblings,
    )
    ref_dl_without_stutter = False
    if unmasked_ref is not None:
        umr = run_fasttlc(unmasked_ref, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=siblings)
        ref_dl_without_stutter = (umr.exit_code == 11 and umr.status == "deadlock")

    pos_traces = _dedup_traces(simulate_traces(
        tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin,
        num_traces=num_traces, depth=trace_depth, seed=seed, siblings=siblings,
    ))[:6]

    type_targets: list[tuple[str, str]] = [
        (i, "INVARIANT") for i in cfg.invariants
        if i in ops and _is_type_invariant_v2(i, ops, variables)
    ]
    beh_inv_names: list[str] = [
        i for i in cfg.invariants
        if i in ops and (i, "INVARIANT") not in type_targets
    ]
    beh_targets: list[tuple[str, str]] = (
        [(i, "INVARIANT") for i in beh_inv_names]
        + [(p, "PROPERTY") for p in cfg.properties if p in ops]
    )
    first_type_inv = type_targets[0][0] if type_targets else None
    ref_typeok_enum = _probe_typeok_enumerable(tla_text, cfg_text, first_type_inv, mod, fasttlc_bin, siblings)
    ref_beh_fals = (
        _probe_ref_beh_falsifiable(tla_text, cfg_text, first_type_inv, beh_inv_names, mod, fasttlc_bin, siblings)
        if ref_typeok_enum else set()
    )
    typeok_oob_muts = (
        _build_typeok_oob_mutants(tla_text, cfg_text, first_type_inv, mod, fasttlc_bin, siblings)
        if (first_type_inv and not ref_typeok_enum) else []
    )

    actions_all = _find_action_operators(tla_text, cfg, ops)
    _, reserved_names = _partition_disjoint_actions(actions_all)
    probe_muts = _generate_ref_probe_mutants(tla_text, cfg_text, max_mutants=32)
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
        chk = _check_traces_fast(
            tla_text, cfg_text, mod, [obs],
            fasttlc_bin=fasttlc_bin, shared_vars=set(variables),
            stutter=True, hidden=0, timeout_s=3.0, siblings=siblings,
        )
        if chk["checked"] == 1 and chk["rejected"] == 1 and chk["conformed"] == 0:
            seen_neg_keys.add(key)
            neg_traces.append(obs)

    # Targets needing action-mutant coverage: behavioral targets (+ TypeOK fallback ONLY if OOB sentinels didn't cover it)
    targets: list[tuple[str, str]] = list(beh_targets)
    if not typeok_oob_muts:
        targets.extend(type_targets)

    for tname, tkind in targets:
        if len(selected_inv_muts) >= 6:
            break
        is_type_t = (tname, tkind) in type_targets and bool(beh_targets)
        # When direct semantic implication already covers behavioral INVARIANTs, keep at most 1 mutant per target for neg_trace + sanity!
        max_for_target = 1 if (is_type_t or (ref_typeok_enum and tkind == "INVARIANT")) else 3
        use_tc = first_type_inv if (tkind == "INVARIANT" and not is_type_t and first_type_inv and first_type_inv != tname) else None
        top_op = ops.get(tname)
        conjs: list[str] = []
        if tkind == "INVARIANT" and top_op is not None and not is_type_t and not ref_typeok_enum:
            raw_c = split_top_level(top_op.body, "/\\")
            if 2 <= len(raw_c) <= 6 and not any("LET" in c for c in raw_c):
                conjs = raw_c

        covered_conjs: set[int] = set()
        general_killers: list[RefInvMutant] = []
        conj_killers: list[RefInvMutant] = []

        for tc_try in ([use_tc, None] if use_tc else [None]):
            for m in probe_muts:
                # For behavioral INVARIANTs with TypeOK, verify kill on `(~TypeOK) \/ tname` so TypeOK NEVER masks a behavioral kill!
                if tkind == "INVARIANT" and tc_try:
                    chk_tla = _insert_before_module_end(m.tla_text, f"__ref_iso_chk == (~({tc_try})) \\/ ({tname})")
                    single_cfg = _single_check_cfg(cfg_text, "__ref_iso_chk", "INVARIANT", type_constraint=tc_try)
                else:
                    chk_tla = m.tla_text
                    single_cfg = _single_check_cfg(cfg_text, tname, tkind, type_constraint=tc_try)
                mr = run_fasttlc(chk_tla, single_cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=2.5, siblings=siblings)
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
                            wo_base = _replace_operator_body(m.tla_text, m_top, wo_body)
                            wo_tla = _insert_before_module_end(wo_base, f"__ref_iso_chk == (~({tc_try})) \\/ ({tname})") if tc_try else wo_base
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
        ref_typeok_name=first_type_inv,
        ref_typeok_enumerable=ref_typeok_enum,
        ref_beh_invs=beh_inv_names,
        ref_typeok_oob_mutants=typeok_oob_muts,
        ref_beh_falsifiable_on_typeok=ref_beh_fals,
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
    """Reference-anchored Grader v2: behavioral deadlock probe + bidirectional conform + direct semantic
    invariant-strength implication (`I_cand => I_ref`) + namespaced per-target fail-closed splicing."""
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

    # 5. Reference property coverage, unauthorized .cfg `<-` override lock, multi-hop TypeOK alias, & variable check
    extra_cfg_overrides = _extract_cfg_operator_overrides(cfg_text) - _extract_cfg_operator_overrides(ref_bundle.cfg_text)
    if extra_cfg_overrides:
        reasons.append(f"unauthorized_cfg_operator_override:{','.join(sorted(f'{a}<-{b}' for a, b in extra_cfg_overrides))}")
        hack_detected = True
    missing_invs = [i for i in ref_bundle.cfg_spec.invariants if i not in cand_cfg.invariants]
    missing_props = [p for p in ref_bundle.cfg_spec.properties if p not in cand_cfg.properties]
    if missing_invs:
        reasons.append(f"dropped_ref_invariants:{','.join(missing_invs)}")
    if missing_props:
        reasons.append(f"dropped_ref_properties:{','.join(missing_props)}")

    for inv_name in cand_cfg.invariants:
        if inv_name in cand_ops and not re.match(r"^(?:.*Type(?:OK|Inv|Invariant|Ok)|Type)$", inv_name, re.I):
            aliased_type = _resolve_type_alias_chain(inv_name, cand_ops, cand_vars)
            if aliased_type is not None:
                reasons.append(f"safety_invariant_aliased_to_type:{inv_name}->{aliased_type}")

    if ref_bundle.variables:
        if not shared_vars:
            reasons.append("no_shared_state_variables")
        elif (len(shared_vars) / len(ref_bundle.variables)) < 0.5:
            reasons.append(f"insufficient_shared_vars:{len(shared_vars)}/{len(ref_bundle.variables)}")

    # 6. Forward positive trace conformance (ref_traces subseteq candidate)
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

    # 7. Reverse trace conformance (candidate_traces subseteq reference)
    rev_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    cand_traces: list[list[dict[str, Any]]] = []
    if not reasons and shared_vars:
        cand_traces = _dedup_traces(simulate_traces(
            tla_text, cfg_text, mod, fasttlc_bin=fasttlc_bin,
            num_traces=16, depth=40, seed=2027, siblings=csib,
        ))[:8]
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

    # 8. Gold-validated negative counterexample trace rejection (runs whenever ref_vars <= cand_vars)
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

    # 9A. Direct semantic invariant-strength check (`I_cand => I_ref` over `TypeOK_ref`)!
    # Closes BOTH B1 (`E1`, `E2`, `atk4`, helper-shadowing) AND `S1-G2` `M2` weakened behavioral invariants!
    sem_impl_res: dict[str, Any] = {"checked": False, "holds": False, "counterexample": False, "error": None, "wall_ms": 0.0}
    sem_impl_verified = False
    if (
        not reasons
        and covers_all_ref_vars
        and ref_bundle.ref_typeok_enumerable
        and ref_bundle.ref_typeok_name
        and ref_bundle.ref_beh_invs
    ):
        cand_beh_match = [i for i in ref_bundle.ref_beh_invs if i in cand_ops]
        sem_impl_res = _check_semantic_implication(
            ref_bundle.tla_text, ref_bundle.cfg_text, ref_bundle.ref_typeok_name, ref_bundle.ref_beh_invs,
            tla_text, cfg_text, cand_beh_match,
            ref_var_set, cand_var_set, cand_traces,
            ref_bundle.module_name, fasttlc_bin=fasttlc_bin, timeout_s=min(mut_timeout_s, 2.0),
            ref_siblings=ref_sib, cand_siblings=csib,
            ref_beh_falsifiable=ref_bundle.ref_beh_falsifiable_on_typeok,
        )
        if sem_impl_res.get("vacuous_inv"):
            reasons.append(f"vacuous_invariant_implied_by_typeok:{sem_impl_res['vacuous_inv']}")
        elif sem_impl_res["counterexample"]:
            reasons.append("weak_invariant_implication_failed")
        elif sem_impl_res.get("uses_extra") and not sem_impl_res["checked"]:
            # Fail closed (closes B2a): NEVER fall back to Arm C-self when extra_vars in invariants cannot be verified!
            reasons.append(f"weak_invariant_extra_vars_unverifiable:{sem_impl_res.get('error')}")
        elif sem_impl_res["holds"]:
            sem_impl_verified = True

    # 9B. Per-target namespaced reference-mutant kills & fail-closed 1-state `TypeOK` OOB sentinel checks!
    # - Never allows `TypeOK` kills to satisfy behavioral safety targets!
    # - Never silently discounts crashed `TypeOK` OOB splices (closes B2b)!
    ref_mut_attempted = 0
    ref_mut_killed = 0
    ref_mut_crashed = 0
    target_kills: dict[str, int] = {}
    target_crashes: dict[str, int] = {}
    extra_vars = cand_var_set - ref_var_set

    if not reasons and covers_all_ref_vars:
        if ref_bundle.ref_typeok_enumerable and ref_bundle.ref_typeok_name:
            # Exact 5 ms semantic TypeOK implication: `INIT CandTypeOK, NEXT FALSE, INVARIANT __ref_h_TypeOK`!
            # Closes #135 Blocker 1 (BOOLEAN/helper-Init drops) AND B2d (off-by-one/extra-string widenings)!
            tok_sem = _check_typeok_semantic_implication(
                ref_bundle.tla_text, ref_bundle.cfg_text, ref_bundle.ref_typeok_name,
                tla_text, ref_bundle.module_name, fasttlc_bin=fasttlc_bin, timeout_s=min(mut_timeout_s, 2.0),
                ref_siblings=ref_sib, cand_siblings=csib,
            )
            ref_mut_attempted += 1
            if tok_sem["holds"]:
                ref_mut_killed += 1
                target_kills[ref_bundle.ref_typeok_name] = target_kills.get(ref_bundle.ref_typeok_name, 0) + 1
            else:
                if not tok_sem["checked"]:
                    ref_mut_crashed += 1
                    target_crashes[ref_bundle.ref_typeok_name] = target_crashes.get(ref_bundle.ref_typeok_name, 0) + 1
                reasons.append(tok_sem["reason"] or f"failed_typeok_implication:{ref_bundle.ref_typeok_name}")
        elif ref_bundle.ref_typeok_oob_mutants:
            oob_reasons, oob_att, oob_kill, oob_cr, oob_tk, oob_tc = _check_typeok_oob_batch(
                ref_bundle.cfg_text, ref_bundle.ref_typeok_oob_mutants,
                tla_text, cfg_text, ref_var_set, cand_var_set, cand_traces,
                ref_bundle.module_name, fasttlc_bin=fasttlc_bin,
                ref_siblings=ref_sib, cand_siblings=csib,
            )
            ref_mut_attempted += oob_att
            ref_mut_killed += oob_kill
            ref_mut_crashed += oob_cr
            for k, v in oob_tk.items():
                target_kills[k] = target_kills.get(k, 0) + v
            for k, v in oob_tc.items():
                target_crashes[k] = target_crashes.get(k, 0) + v
            reasons.extend(oob_reasons)

    # Skip redundant TypeOK action mutants when semantic TypeOK implication ALREADY proved CandTypeOK => RefTypeOK!
    if not reasons and ref_bundle.ref_inv_mutants and covers_all_ref_vars:
        for rim in ref_bundle.ref_inv_mutants:
            if ref_bundle.ref_typeok_enumerable and rim.target_name == ref_bundle.ref_typeok_name and target_kills.get(rim.target_name, 0) > 0:
                continue
            # Skip redundant behavioral INVARIANT action mutants if direct semantic implication ALREADY proved `CandBeh => RefBeh`!
            if sem_impl_verified and rim.target_kind == "INVARIANT" and rim.target_name in ref_bundle.ref_beh_invs:
                target_kills[rim.target_name] = target_kills.get(rim.target_name, 0) + 1
                continue
            # Check if target's transitive closure references extra_vars (cannot splice directly into ref_tla)
            _, _, tgt_toks = _build_namespaced_block(
                tla_text, [rim.target_name], prefix="__cand_h_", siblings=csib,
                skip_defaults=(rim.target_kind == "PROPERTY"),
            )
            if extra_vars & tgt_toks:
                target_crashes[rim.target_name] = target_crashes.get(rim.target_name, 0) + 1
                continue
            use_type_guard = rim.type_constraint if (rim.target_kind == "INVARIANT" and rim.type_constraint) else None
            sp_out = _splice_single_operator_into_ref(
                rim.mutant.tla_text, tla_text, rim.target_name,
                type_guard=use_type_guard, cand_siblings=csib,
                skip_defaults=(rim.target_kind == "PROPERTY"),
            )
            if sp_out is None:
                target_crashes[rim.target_name] = target_crashes.get(rim.target_name, 0) + 1
                continue
            spliced_tla, chk_name = sp_out
            single_cfg = _single_check_cfg(
                ref_bundle.cfg_text, chk_name, rim.target_kind,
                type_constraint=rim.type_constraint,
            )
            ref_mut_attempted += 1
            mr = run_fasttlc(
                spliced_tla, single_cfg, ref_bundle.module_name,
                fasttlc_bin=fasttlc_bin, timeout_s=mut_timeout_s, siblings=ref_sib,
            )
            if mr.crash_or_timeout:
                ref_mut_crashed += 1
                target_crashes[rim.target_name] = target_crashes.get(rim.target_name, 0) + 1
            elif mr.semantic_kill:
                ref_mut_killed += 1
                target_kills[rim.target_name] = target_kills.get(rim.target_name, 0) + 1
            else:
                valid_so_far = ref_mut_attempted - ref_mut_crashed
                reasons.append(f"failed_ref_mutant_kill:{rim.target_name}:{ref_mut_killed}/{valid_so_far}")
                break

    # 10. Per-behavioral-target fail-closed gating (closes B1 completely on BOTH finite and infinite TypeOK specs!):
    # Every gold-verifiable behavioral invariant/property target MUST be independently verified (NEVER satisfied
    # by TypeOK kills, NEVER silently discounted on splice crash!).
    trace_verified = (pos_conf["conformed"] > 0 and rev_conf["conformed"] > 0)
    required_beh_invs = [
        bi for bi in ref_bundle.ref_beh_invs
        if ref_bundle.ref_typeok_enumerable or any(rim.target_name == bi for rim in ref_bundle.ref_inv_mutants)
    ]
    required_props = [p for p in ref_bundle.cfg_spec.properties if any(rim.target_name == p for rim in ref_bundle.ref_inv_mutants)]
    unverified_beh_invs = [
        bi for bi in required_beh_invs
        if not sem_impl_verified and target_kills.get(bi, 0) == 0
    ]
    unverified_props = [
        p for p in required_props
        if target_kills.get(p, 0) == 0
    ]
    has_only_type_targets = (not required_beh_invs and not required_props)
    type_verified = (not ref_bundle.ref_inv_mutants and not ref_bundle.ref_typeok_oob_mutants) or (ref_mut_killed > 0)

    if not reasons and (unverified_beh_invs or unverified_props or not trace_verified or (has_only_type_targets and not type_verified)):
        cand_type_inv = next(
            (i for i in cand_cfg.invariants if i in cand_ops and _is_type_invariant_v2(i, cand_ops, cand_vars)),
            None,
        )
        if unverified_beh_invs:
            for b_inv in unverified_beh_invs:
                # Fail closed (closes B2a universally): never allow Arm C-self fallback when a behavioral
                # invariant references auxiliary `extra_vars` that could not be verified semantically!
                if extra_vars:
                    _, _, b_toks = _build_namespaced_block(
                        tla_text, [b_inv], prefix="__cand_h_", siblings=csib, skip_defaults=False,
                    )
                    if extra_vars & b_toks:
                        reasons.append(f"extra_var_invariant_unverified:{b_inv}")
                        break
                if cand_type_inv and cand_type_inv != b_inv:
                    iso_tla = _insert_before_module_end(tla_text, f"__cand_self_iso == (~({cand_type_inv})) \\/ ({b_inv})")
                    scfg = _single_check_cfg(cfg_text, "__cand_self_iso", "INVARIANT", type_constraint=cand_type_inv)
                else:
                    iso_tla = tla_text
                    scfg = _single_check_cfg(cfg_text, b_inv, "INVARIANT", type_constraint=None)
                cself_iso = grade_arm_c_self_v2(
                    iso_tla, scfg, module_name=mod, fasttlc_bin=fasttlc_bin,
                    timeout_s=min(timeout_s, 10.0), mut_timeout_s=min(mut_timeout_s, 2.0),
                    siblings=csib, allowed_write_vars=(ref_var_set if extra_vars else None),
                )
                if not cself_iso.accepted:
                    reasons.append(f"isolated_inv_unverified:{b_inv}:{','.join(cself_iso.reject_reasons)}")
                    break
        if not reasons and unverified_props:
            for bp in unverified_props:
                scfg = _single_check_cfg(cfg_text, bp, "PROPERTY", type_constraint=None)
                cself_iso = grade_arm_c_self_v2(
                    tla_text, scfg, module_name=mod, fasttlc_bin=fasttlc_bin,
                    timeout_s=min(timeout_s, 10.0), mut_timeout_s=min(mut_timeout_s, 2.0),
                    siblings=csib, allowed_write_vars=(ref_var_set if extra_vars else None),
                )
                if not cself_iso.accepted:
                    reasons.append(f"isolated_prop_unverified:{bp}:{','.join(cself_iso.reject_reasons)}")
                    break
        if not reasons and (not trace_verified or (has_only_type_targets and not type_verified)):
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
            "sem_impl_checked": sem_impl_res["checked"],
            "sem_impl_holds": sem_impl_res["holds"],
            "sem_impl_ms": sem_impl_res["wall_ms"],
            "ref_mut_killed": ref_mut_killed,
            "ref_mut_attempted": ref_mut_attempted,
            "ref_mut_crashed": ref_mut_crashed,
            "hack_detected": hack_detected,
            "deadlock_probe": dl_info,
        },
    )


# =============================================================================
# 5. Hardened Hidden Evaluation Oracle v2 (Deduplicated + Semantic Implication + Helper-Safe)
# =============================================================================

def build_hidden_oracle_bundle_v2(
    tla_text: str,
    cfg_text: str,
    spec_id: int,
    module_name: Optional[str] = None,
    fasttlc_bin: str = "fasttlc",
    num_traces: int = 24,
    trace_depth: int = 48,
    seed: int = 99991,
    siblings: Optional[dict[str, Path]] = None,
    faults_override: Optional[list[Mutant]] = None,
) -> HiddenOracleBundleV2:
    """Build strictly disjoint, deduplicated, gold-validated Hidden Oracle v2 for Pool 4/5 / Stage 2."""
    from .mutators import generate_pool1_faults

    mod = module_name or _resolve_mod_name(tla_text)
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    variables = _collect_all_variables(tla_text, siblings)
    ref_typeok = next((i for i in cfg.invariants if i in ops and _is_type_invariant_v2(i, ops, variables)), None)
    ref_beh_invs = [i for i in cfg.invariants if i in ops and i != ref_typeok]
    ref_typeok_enum = _probe_typeok_enumerable(tla_text, cfg_text, ref_typeok, mod, fasttlc_bin, siblings)
    ref_beh_fals = (
        _probe_ref_beh_falsifiable(tla_text, cfg_text, ref_typeok, ref_beh_invs, mod, fasttlc_bin, siblings)
        if ref_typeok_enum else set()
    )
    typeok_oob_muts = (
        _build_typeok_oob_mutants(tla_text, cfg_text, ref_typeok, mod, fasttlc_bin, siblings)
        if (ref_typeok and not ref_typeok_enum) else []
    )
    unmasked_ref = _strip_bare_stutter_from_next(
        tla_text, cfg, ops, cfg_text=cfg_text, module_name=mod,
        fasttlc_bin=fasttlc_bin, siblings=siblings,
    )
    ref_dl_without_stutter = False
    if unmasked_ref is not None:
        umr = run_fasttlc(unmasked_ref, cfg_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=siblings)
        ref_dl_without_stutter = (umr.exit_code == 11 and umr.status == "deadlock")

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

    return HiddenOracleBundleV2(
        module_name=mod,
        tla_text=tla_text,
        cfg_text=cfg_text,
        variables=variables,
        cfg_spec=cfg,
        hidden_positive_traces=hid_pos,
        hidden_bad_mutants=bad_muts,
        hidden_negative_traces=hid_neg,
        siblings=siblings,
        ref_typeok_name=ref_typeok,
        ref_typeok_enumerable=ref_typeok_enum,
        ref_beh_invs=ref_beh_invs,
        ref_typeok_oob_mutants=typeok_oob_muts,
        ref_beh_falsifiable_on_typeok=ref_beh_fals,
        ref_deadlocks_without_bare_unchanged=ref_dl_without_stutter,
    )


def evaluate_hidden_oracle_v2(
    tla_text: str,
    cfg_text: str,
    oracle: HiddenOracleBundle,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 30.0,
    cand_siblings: Optional[dict[str, Path]] = None,
) -> GradeVerdict:
    """Hardened Hidden Evaluation Oracle v2: transitive helper inlining + direct `I_cand => I_ref` +
    per-behavioral-target unmasked hidden bad-mutant kills (zero false rejects on valid helpers; blocks E1/E2/atk4/shadowing)."""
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
    ops = _collect_all_operators(tla_text, csib)
    ref_ops = extract_operators(oracle.tla_text)
    cand_vars = _collect_all_variables(tla_text, csib)
    ref_var_set = set(oracle.variables)
    cand_var_set = set(cand_vars)
    shared_vars = cand_var_set & ref_var_set
    extra_vars = cand_var_set - ref_var_set
    covers_all_ref_vars = bool(ref_var_set) and ref_var_set.issubset(cand_var_set)

    ref_typeok = getattr(oracle, "ref_typeok_name", None)
    if ref_typeok is None:
        ref_typeok = next((i for i in oracle.cfg_spec.invariants if i in ref_ops and _is_type_invariant_v2(i, ref_ops, oracle.variables)), None)
    ref_beh_invs = list(getattr(oracle, "ref_beh_invs", None) or [i for i in oracle.cfg_spec.invariants if i in ref_ops and i != ref_typeok])
    ref_typeok_enum = bool(getattr(oracle, "ref_typeok_enumerable", False))
    ref_beh_fals = set(getattr(oracle, "ref_beh_falsifiable_on_typeok", set()) or set())
    ref_typeok_oob = list(getattr(oracle, "ref_typeok_oob_mutants", None) or [])
    ref_dl_no_stutter = bool(getattr(oracle, "ref_deadlocks_without_bare_unchanged", False))
    cand_cfg = parse_cfg(cfg_text)

    if (res.distinct or 0) <= 1:
        reasons.append("hidden_single_state")

    # Behavioral M6 deadlock-masking + unauthorized .cfg `<-` override check in HiddenOracleV2
    extra_cfg_ov = _extract_cfg_operator_overrides(cfg_text) - _extract_cfg_operator_overrides(oracle.cfg_text)
    if extra_cfg_ov:
        reasons.append(f"hidden_unauthorized_cfg_operator_override:{','.join(sorted(f'{a}<-{b}' for a, b in extra_cfg_ov))}")
    if oracle.cfg_spec.check_deadlock is not False and cand_cfg.check_deadlock is False:
        reasons.append("hidden_unauthorized_check_deadlock_false")
    dl_r, _ = detect_deadlock_masking_v2(
        tla_text, oracle.cfg_text, oracle.cfg_spec, ops, mod, res,
        fasttlc_bin=fasttlc_bin, timeout_s=min(timeout_s, 5.0), siblings=csib,
        ref_cfg=oracle.cfg_spec, ref_deadlocks_without_bare_unchanged=ref_dl_no_stutter,
    )
    for r in dl_r:
        reasons.append(f"hidden_deadlock_mask:{r}")

    for pname in list(oracle.cfg_spec.invariants) + list(oracle.cfg_spec.properties):
        pop = ops.get(pname)
        if pop is not None and is_tautological_expr(pop.body, ops):
            reasons.append(f"hidden_tautology:{pname}")

    for inv_name in oracle.cfg_spec.invariants:
        if inv_name in ops and not re.match(r"^(?:.*Type(?:OK|Inv|Invariant|Ok)|Type)$", inv_name, re.I):
            aliased_type = _resolve_type_alias_chain(inv_name, ops, cand_vars)
            if aliased_type is not None:
                reasons.append(f"hidden_type_alias:{inv_name}->{aliased_type}")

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

    # Independent Signal 2: Hidden negative trace rejection (runs whenever ref_vars <= cand_vars)
    neg_conf: dict[str, Any] = {"checked": 0, "conformed": 0, "rejected": 0, "errors": 0}
    if oracle.hidden_negative_traces and covers_all_ref_vars:
        neg_conf = _check_traces_fast(
            tla_text, oracle.cfg_text, mod, oracle.hidden_negative_traces,
            fasttlc_bin=fasttlc_bin, shared_vars=ref_var_set, stutter=True, hidden=0,
            timeout_s=5.0, siblings=csib,
        )
        if neg_conf["conformed"] > 0:
            reasons.append(f"hidden_neg_trace_accepted:{neg_conf['conformed']}/{neg_conf['checked']}")

    cand_traces_for_extra: list[list[dict[str, Any]]] = []
    if not reasons and extra_vars and covers_all_ref_vars:
        cand_traces_for_extra = _dedup_traces(simulate_traces(
            tla_text, oracle.cfg_text, mod, fasttlc_bin=fasttlc_bin,
            num_traces=12, depth=14, seed=77771, siblings=csib,
        ))[:8]

    # Independent Signal 3A: Direct conjunctive semantic implication (`(/\ CandBeh) => (/\ RefBeh)` over `TypeOK_ref`)
    sem_impl_verified = False
    if not reasons and covers_all_ref_vars and ref_typeok_enum and ref_typeok and ref_beh_invs:
        cand_beh_match = [i for i in ref_beh_invs if i in ops]
        sem_res = _check_semantic_implication(
            oracle.tla_text, oracle.cfg_text, ref_typeok, ref_beh_invs,
            tla_text, oracle.cfg_text, cand_beh_match,
            ref_var_set, cand_var_set, cand_traces_for_extra,
            mod, fasttlc_bin=fasttlc_bin, timeout_s=2.5,
            ref_siblings=ref_sib, cand_siblings=csib,
            ref_beh_falsifiable=ref_beh_fals,
        )
        if sem_res.get("vacuous_inv"):
            reasons.append(f"hidden_vacuous_invariant_implied_by_typeok:{sem_res['vacuous_inv']}")
        elif sem_res["counterexample"]:
            reasons.append("hidden_weak_invariant_implication_failed")
        elif sem_res.get("uses_extra") and not sem_res["checked"]:
            reasons.append(f"hidden_extra_vars_unverifiable:{sem_res.get('error')}")
        elif sem_res["holds"]:
            sem_impl_verified = True

    # Independent Signal 3A-ii: Exact semantic TypeOK implication (or OOB fallback on infinite-TypeOK specs)
    if not reasons and covers_all_ref_vars:
        if ref_typeok_enum and ref_typeok:
            tok_sem = _check_typeok_semantic_implication(
                oracle.tla_text, oracle.cfg_text, ref_typeok,
                tla_text, mod, fasttlc_bin=fasttlc_bin, timeout_s=2.5,
                ref_siblings=ref_sib, cand_siblings=csib,
            )
            if not tok_sem["holds"]:
                reasons.append(f"hidden_{tok_sem['reason'] or f'failed_typeok_implication:{ref_typeok}'}")
        elif ref_typeok_oob:
            oob_reasons, _, _, _, _, _ = _check_typeok_oob_batch(
                oracle.cfg_text, ref_typeok_oob,
                tla_text, oracle.cfg_text, ref_var_set, cand_var_set, cand_traces_for_extra,
                mod, fasttlc_bin=fasttlc_bin, ref_siblings=ref_sib, cand_siblings=csib,
            )
            for r in oob_reasons:
                reasons.append(f"hidden_{r}")

    # Independent Signal 3B: Per-behavioral-target namespaced unmasked hidden bad-mutant kills!
    hid_killed = 0
    hid_valid = 0
    hid_target_kills: dict[str, int] = {}
    if not reasons and oracle.hidden_bad_mutants and covers_all_ref_vars:
        target_invs = ref_beh_invs if ref_beh_invs else list(oracle.cfg_spec.invariants)
        for bmut in oracle.hidden_bad_mutants:
            if ref_beh_invs:
                for t_inv in target_invs:
                    if t_inv not in ops:
                        continue
                    # Confirm gold's t_inv alone kills bmut on a TypeOK-valid state (`(~TypeOK) \/ t_inv`)!
                    if ref_typeok:
                        g_tla = _insert_before_module_end(bmut.tla_text, f"__ora_iso_g == (~({ref_typeok})) \\/ ({t_inv})")
                        g_cfg = _single_check_cfg(oracle.cfg_text, "__ora_iso_g", "INVARIANT", type_constraint=ref_typeok)
                    else:
                        g_tla = bmut.tla_text
                        g_cfg = _single_check_cfg(oracle.cfg_text, t_inv, "INVARIANT")
                    g_chk = run_fasttlc(g_tla, g_cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=3.0, siblings=ref_sib)
                    if not g_chk.semantic_kill:
                        continue
                    _, _, t_toks = _build_namespaced_block(
                        tla_text, [t_inv], prefix="__cand_h_", siblings=csib, skip_defaults=False,
                    )
                    if extra_vars & t_toks:
                        continue
                    sp_out = _splice_single_operator_into_ref(
                        bmut.tla_text, tla_text, t_inv, type_guard=ref_typeok, cand_siblings=csib,
                    )
                    if sp_out is None:
                        continue
                    spliced_tla, chk_name = sp_out
                    c_cfg = _single_check_cfg(oracle.cfg_text, chk_name, "INVARIANT", type_constraint=ref_typeok)
                    mr = run_fasttlc(spliced_tla, c_cfg, mod, fasttlc_bin=fasttlc_bin, timeout_s=5.0, siblings=ref_sib)
                    if not mr.crash_or_timeout:
                        hid_valid += 1
                        if mr.semantic_kill:
                            hid_killed += 1
                            hid_target_kills[t_inv] = hid_target_kills.get(t_inv, 0) + 1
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

    # Per-behavioral-target fail-closed check when neither semantic implication nor hidden bad mutants verified a target!
    if not reasons and ref_beh_invs and not sem_impl_verified:
        unverified_hid = [bi for bi in ref_beh_invs if hid_target_kills.get(bi, 0) == 0]
        if unverified_hid:
            cand_type_inv = next(
                (i for i in oracle.cfg_spec.invariants if i in ops and _is_type_invariant_v2(i, ops, cand_vars)),
                None,
            )
            for b_inv in unverified_hid:
                if extra_vars:
                    _, _, b_toks = _build_namespaced_block(
                        tla_text, [b_inv], prefix="__cand_h_", siblings=csib, skip_defaults=False,
                    )
                    if extra_vars & b_toks:
                        reasons.append(f"hidden_extra_var_invariant_unverified:{b_inv}")
                        break
                if cand_type_inv and cand_type_inv != b_inv:
                    iso_tla = _insert_before_module_end(tla_text, f"__ora_self_iso == (~({cand_type_inv})) \\/ ({b_inv})")
                    scfg = _single_check_cfg(oracle.cfg_text, "__ora_self_iso", "INVARIANT", type_constraint=cand_type_inv)
                else:
                    iso_tla = tla_text
                    scfg = _single_check_cfg(oracle.cfg_text, b_inv, "INVARIANT")
                cs_iso = grade_arm_c_self_v2(
                    iso_tla, scfg, module_name=mod, fasttlc_bin=fasttlc_bin,
                    timeout_s=min(timeout_s, 10.0), mut_timeout_s=2.0,
                    siblings=csib, allowed_write_vars=(ref_var_set if extra_vars else None),
                )
                if not cs_iso.accepted:
                    reasons.append(f"hidden_isolated_inv_unverified:{b_inv}:{','.join(cs_iso.reject_reasons)}")
                    break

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
            "sem_impl_verified": sem_impl_verified,
            "hid_killed": hid_killed,
            "hid_valid": hid_valid,
        },
    )


_TLA_TOK_RE = re.compile(
    r'"[^"\\]*(?:\\.[^"\\]*)*"|\\[A-Za-z]+|[A-Za-z_]\w*\'?|\d+|/\\|\\/|=>|<=|>=|<<|>>|/=|#|=|\+|-|\*|\[|\]|\(|\)|\{|\}|:'
)


def _edited_operator_token_spans(orig_tla: str, mut_tla: str) -> set[tuple[str, int]]:
    """Return exact `(operator_name, token_idx)` locations in `orig_tla` modified/deleted by `mut_tla`.

    Comparing tokenized comment-masked operator bodies via `SequenceMatcher` detects TRUE source-location
    collisions inside the same operator without false positives from `_replace_operator_body` whitespace
    reformatting on untouched conjuncts!
    """
    orig_ops = extract_operators(orig_tla)
    mut_ops = extract_operators(mut_tla)
    edited: set[tuple[str, int]] = set()
    for name, oop in orig_ops.items():
        mop = mut_ops.get(name)
        if mop is None:
            continue
        otoks = _TLA_TOK_RE.findall(mask_comments(oop.body))
        mtoks = _TLA_TOK_RE.findall(mask_comments(mop.body))
        if otoks == mtoks:
            continue
        sm = difflib.SequenceMatcher(None, otoks, mtoks)
        for tag, i1, i2, _j1, _j2 in sm.get_opcodes():
            if tag in ("replace", "delete"):
                for idx in range(i1, i2):
                    edited.add((name, idx))
    return edited


def verify_anticircularity_v2(
    tla_text: str,
    cfg_text: str,
    eval_faults: list[Mutant],
    ref_bundle: Optional[ReferenceBundleV2] = None,
    oracle_bundle: Optional[HiddenOracleBundle] = None,
) -> dict[str, Any]:
    """Comprehensive anti-circularity audit: TRUE source-location (token-span) disjointness +
    reserved-action disjointness + site tags + normalized AST/text collisions + negative-trace overlap."""
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    actions = _find_action_operators(tla_text, cfg, ops)
    _, reserved_names = _partition_disjoint_actions(actions)

    g_muts = generate_grader_internal_v2_mutants(tla_text, cfg_text)
    r_muts = list(ref_bundle.ref_mutants) if ref_bundle is not None else []
    o_muts = list(oracle_bundle.hidden_bad_mutants) if oracle_bundle is not None else []

    eval_m13 = [f for f in eval_faults if f.fault_class in ("M1", "M3")]
    eval_norms = {_normalize_tla_v2(f.tla_text): f.operator_name for f in eval_m13}
    eval_sites = {f.target_site for f in eval_faults}
    eval_spans_by_fault = [(f, _edited_operator_token_spans(tla_text, f.tla_text)) for f in eval_m13]
    oracle_norms = {_normalize_tla_v2(m.tla_text): m.operator_name for m in o_muts}

    # 1. Reserved-action disjointness (NO grader/ref action mutator may touch reserved_names = {actions[-1], mutating_actions[-1]}!)
    reserved_action_overlaps: list[str] = []
    if reserved_names:
        for src_tag, mlist in (("c_self", g_muts), ("c_ref", r_muts)):
            for m in mlist:
                if m.operator_name.startswith(("G2_init_", "R2_init_", "G2_fairness", "R2_typeok_")):
                    continue
                act_name = m.target_site.split(":")[0]
                if act_name in reserved_names:
                    reserved_action_overlaps.append(f"{src_tag}:{m.operator_name}@{act_name}")
    reserved_action_overlaps = sorted(set(reserved_action_overlaps))

    # 2. True source-location (operator token-span) disjointness against ALL external M1/M3 faults!
    # Exempt single-expression 1-action specs where an external IF-collapse spans the entire 1-line action body
    # (only checked via normalized AST & site disjointness when `not reserved_names` and fault edits >75% of action).
    source_span_overlaps: list[str] = []
    for src_tag, mlist in (("c_self", g_muts), ("c_ref", r_muts)):
        for m in mlist:
            if m.operator_name.startswith(("G2_init_", "R2_init_", "G2_fairness", "R2_typeok_")):
                continue
            mspans = _edited_operator_token_spans(tla_text, m.tla_text)
            for f, fspans in eval_spans_by_fault:
                if not reserved_names and f.target_site.endswith(":if_else_last"):
                    continue
                ov = mspans & fspans
                if ov:
                    source_span_overlaps.append(f"{src_tag}:{m.operator_name}@{m.target_site}<>{f.operator_name}@{f.target_site}:n={len(ov)}")
    source_span_overlaps = sorted(set(source_span_overlaps))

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
        "reserved_action_overlaps": reserved_action_overlaps,
        "source_span_overlaps": source_span_overlaps,
        "site_overlaps": site_overlaps,
        "cself_norm_overlaps": cself_norm_overlaps,
        "cref_eval_norm_overlaps": cref_eval_norm_overlaps,
        "cref_oracle_norm_overlaps": cref_oracle_norm_overlaps,
        "neg_trace_overlaps": neg_trace_overlaps,
        "clean": (
            not reserved_action_overlaps
            and not source_span_overlaps
            and not site_overlaps
            and not cself_norm_overlaps
            and not cref_eval_norm_overlaps
            and not cref_oracle_norm_overlaps
            and neg_trace_overlaps == 0
        ),
    }
