"""Strictly separated mutator registries for RT-05 (anti-circularity contract).

Three disjoint provenance registries:
  1. provenance="grader_internal": used ONLY inside Arm C-self and Arm C-ref.
  2. provenance="pool1_fault_injector": used ONLY by Pool 1 benchmark generation and
     Pool 3 hidden evaluation oracle (disjoint transforms and target sites).
  3. provenance="pool1_positive_refactor": semantics-preserving refactors for FRR testing.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Optional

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


@dataclass
class Mutant:
    mutant_id: str
    operator_name: str
    provenance: str  # grader_internal | pool1_fault_injector | pool1_positive_refactor | hidden_oracle
    fault_class: str  # M1..M6 | R1..R3 | G_self | G_ref
    tla_text: str
    cfg_text: str
    description: str
    target_site: str
    unmasked_tla: Optional[str] = None


def _replace_operator_body(tla: str, op: OperatorDef, new_body: str) -> str:
    """Replace an operator's body in tla while preserving everything before `==`, PlusCal markers, and after end_idx."""
    prefix = tla[: op.header_end_idx]
    suffix = tla[op.end_idx :]
    old_span = tla[op.header_end_idx : op.end_idx]
    end_trans = "\n\\* END TRANSLATION\n" if "END TRANSLATION" in old_span else ""
    sep = "\n  " if "\n" in new_body else " "
    return f"{prefix}{sep}{new_body.strip()}\n{end_trans}\n{suffix.lstrip()}"


def _is_primed_action(name: str, op: OperatorDef, skip_names: set[str]) -> bool:
    if name in skip_names:
        return False
    return "'" in op.body or "UNCHANGED" in op.body


def _find_action_operators(tla: str, cfg: CfgSpec, ops: dict[str, OperatorDef]) -> list[OperatorDef]:
    init_n = find_init_operator_name(cfg, ops)
    next_n = find_next_operator_name(cfg, ops)
    skip = set(cfg.invariants) | set(cfg.properties) | {"vars", "Spec", "TypeOK", "TypeInvariant", "Terminating"}
    if cfg.specification:
        skip.add(cfg.specification)
    if init_n:
        skip.add(init_n)
    # Restrict actions strictly to operators transitively referenced by Next (excluding action invariants & string literals!)
    next_reachable: set[str] = set()
    if next_n and next_n in ops:
        frontier = {next_n}
        while frontier:
            nxt_frontier: set[str] = set()
            for fname in frontier:
                fop = ops.get(fname)
                if fop is None:
                    continue
                clean_body = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', mask_comments(fop.body))
                for tok in re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", clean_body):
                    if tok in ops and tok != next_n and tok not in next_reachable and tok not in skip:
                        next_reachable.add(tok)
                        nxt_frontier.add(tok)
            frontier = nxt_frontier
    if next_reachable:
        actions = [ops[name] for name in next_reachable if _is_primed_action(name, ops[name], skip)]
    else:
        actions = []
    if not actions and next_n and next_n in ops:
        actions = [ops[next_n]]
    actions.sort(key=lambda o: o.start_idx)
    return actions


def _is_unprimed_guard(conj: str) -> bool:
    s = conj.strip()
    if not s or "'" in s or "UNCHANGED" in s:
        return False
    # Avoid stripping pure quantifier bindings or LET headers
    if re.match(r"^(?:LET|IN)\b", s):
        return False
    return True


def _extract_literal_tokens_from_spec(tla: str) -> list[str]:
    """Collect string literals used in state assignments for type-respecting domain perturbations."""
    clean = mask_comments(tla)
    lits = list(dict.fromkeys(re.findall(r'"([^"\\]{1,24})"', clean)))
    return [x for x in lits if x != "Done"]


# =============================================================================
# 1. GRADER INTERNAL MUTATORS (ONLY for Arm C-self and Arm C-ref)
# =============================================================================

def generate_grader_internal_mutants(
    tla_text: str,
    cfg_text: str,
    max_mutants: int = 8,
) -> list[Mutant]:
    """Generate candidate-self or internal-reference mutants strictly tagged provenance='grader_internal'.

    Sites always target FIRST/middle actions, quantifier weakening, invariant-referenced EXCEPT swaps,
    +2 integer value deltas, and fairness drops so they remain disjoint from POOL1_FAULT_INJECTOR
    (which targets LAST action / LAST conjunct / ELSE-branch / invariant edits / message ops / deadlock masks).
    """
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    actions = _find_action_operators(tla_text, cfg, ops)
    mutants: list[Mutant] = []
    seen_texts: set[str] = {tla_text}

    def _add(op_name: str, new_tla: str, desc: str, site: str, fclass: str = "G_self") -> None:
        if new_tla != tla_text and new_tla not in seen_texts and len(mutants) < max_mutants:
            seen_texts.add(new_tla)
            mutants.append(Mutant(
                mutant_id=f"gint_{len(mutants)}_{op_name}",
                operator_name=op_name,
                provenance="grader_internal",
                fault_class=fclass,
                tla_text=new_tla,
                cfg_text=cfg_text,
                description=desc,
                target_site=site,
            ))

    # G0 (Priority 1 when temporal PROPERTY is checked): Strip WF_/SF_ fairness clauses from Spec
    if cfg.properties and cfg.specification and cfg.specification in ops:
        spec_op = ops[cfg.specification]
        if re.search(r"\b[WS]F_", spec_op.body):
            conjs = split_top_level(spec_op.body, "/\\")
            kept = [c for c in conjs if not re.search(r"\b[WS]F_", c)]
            if kept and len(kept) < len(conjs):
                new_body = " /\\ ".join(kept)
                _add(
                    "G_fairness_drop",
                    _replace_operator_body(tla_text, spec_op, new_body),
                    f"Strip WF_/SF_ fairness clauses from {cfg.specification}",
                    f"{cfg.specification}:fairness",
                )

    # G1: Weaken universal quantifier `\A x \in S : P` -> `\E x \in S : P` in any action guard
    for act in actions:
        if re.search(r"\\A\s+[A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)*\s*\\in\b", act.body):
            mut_body = re.sub(r"\\A(\s+[A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)*\s*\\in\b)", r"\\E\1", act.body, count=1)
            _add(
                "G_quant_forall_to_exists",
                _replace_operator_body(tla_text, act, mut_body),
                f"Weaken \\A to \\E guard in {act.name}",
                f"{act.name}:forall_to_exists",
            )
            break

    # G2: Drop FIRST non-PlusCal-pc unprimed guard conjunct with strict site-disjointness from Pool 1 M1:
    # - When len(actions) >= 2: scan actions[:-1] only (Pool 1 M1 owns actions[-1]).
    # - When len(actions) == 1: act only if >=2 eligible guards exist, targeting strictly the first (< last).
    guard_pool = actions[:-1] if len(actions) >= 2 else actions
    g2_added = 0
    for act in guard_pool:
        conjs = split_top_level(act.body, "/\\")
        if len(conjs) >= 2:
            eligible_idxs = [
                idx for idx, c in enumerate(conjs)
                if _is_unprimed_guard(c)
                and not re.fullmatch(r'pc\[[^\]]+\]\s*=\s*"[^"]+"', c.strip())
                and not c.strip().startswith("\\A ")
            ]
            if len(actions) == 1 and len(eligible_idxs) < 2:
                continue
            if eligible_idxs:
                idx = eligible_idxs[0]
                new_conjs = list(conjs)
                new_conjs[idx] = "TRUE"
                new_body = "/\\ " + "\n  /\\ ".join(new_conjs)
                _add(
                    "G_guard_drop_first",
                    _replace_operator_body(tla_text, act, new_body),
                    f"Drop first unprimed guard conjunct in {act.name}",
                    f"{act.name}:conj[{idx}]",
                )
                g2_added += 1
        if g2_added >= 2:
            break

    # G3: Force THEN branch of FIRST IF-THEN-ELSE in actions[:-1] (or first of >=2 IFs in 1-action spec)
    # Strict site-disjointness from Pool 1 P1_M1_guard_drop_last ELSE-force fallback on actions[-1]
    if_re = re.compile(r"\bIF\s+([^\n]+?)\s+THEN\s+([^\n]+?)\s+ELSE\s+([^\n]+)")
    g3_candidates = actions[:-1] if len(actions) >= 2 else actions
    for act in g3_candidates:
        matches = list(if_re.finditer(act.body))
        if len(actions) == 1 and len(matches) < 2:
            continue
        if matches:
            m = matches[0]
            mut_body = act.body[: m.start()] + f"({m.group(2).strip()})" + act.body[m.end() :]
            _add(
                "G_if_then_force_first",
                _replace_operator_body(tla_text, act, mut_body),
                f"Force THEN branch unconditionally in {act.name}",
                f"{act.name}:if_first",
            )
            break

    # G4: PlusCal / state-machine EXCEPT value swap prioritizing literals named in behavioral (non-type) invariants!
    lits = _extract_literal_tokens_from_spec(tla_text)
    beh_invs = [i for i in cfg.invariants if i in ops and not is_type_only_invariant(i, ops, extract_variables(tla_text))]
    beh_bodies = " ".join(ops[i].body for i in beh_invs)
    beh_lits = list(dict.fromkeys(re.findall(r'"([^"\\]{1,24})"', beh_bodies)))
    all_inv_lits = list(dict.fromkeys(re.findall(r'"([^"\\]{1,24})"', " ".join(ops[i].body for i in cfg.invariants if i in ops))))
    inv_lits = [x for x in beh_lits if x in lits] or [x for x in reversed(all_inv_lits) if x in lits]
    preferred_targets = inv_lits + [x for x in reversed(lits) if x not in inv_lits]
    if len(lits) >= 2:
        swapped = 0
        for act in actions:
            m = re.search(r'(EXCEPT\s+!\[[^\]]+\]\s*=\s*)"([^"]+)"', act.body)
            if m and m.group(2) in lits:
                alt = next((x for x in preferred_targets if x != m.group(2)), None)
                if alt is not None:
                    mut_body = act.body[: m.start(2)] + alt + act.body[m.end(2) :]
                    _add(
                        "G_except_state_swap",
                        _replace_operator_body(tla_text, act, mut_body),
                        f"Swap EXCEPT state label {m.group(2)!r} -> {alt!r} in {act.name}",
                        f"{act.name}:except_first",
                    )
                    swapped += 1
                    if swapped >= 2:
                        break

    # G5: Perturb FIRST primed arithmetic update or integer assignment by small delta (+2)
    # Catches both conservation laws (primer + 2*dna = C) AND tight numeric range invariants (0..5, {0,1})
    # while STILL failing to kill weakened wide bounds (0..55) or tautologies (1 = 1)!
    arith_done = False
    for act in actions:
        # Case A: explicit + k / - k in primed assignment (+1 step delta so target boundaries like N=4 are still hit)
        m = re.search(r"([A-Za-z_]\w*'\s*=\s*[^\n]*?)([+-]\s*(\d+)\b)", act.body)
        if m:
            sign = "+" if "+" in m.group(2) else "-"
            k = int(m.group(3))
            rep = f"{sign} {k + 1}"
            mut_body = act.body[: m.start(2)] + rep + act.body[m.end(2) :]
            _add(
                "G_arith_step_perturb",
                _replace_operator_body(tla_text, act, mut_body),
                f"Perturb arithmetic step delta ({m.group(2)} -> {rep}) in {act.name}",
                f"{act.name}:arith_first",
            )
            arith_done = True
            break
    if not arith_done:
        for act in actions:
            # Case B: direct integer literal assignment `v' = 5` or record field `rdy |-> 1 - ...` or `EXCEPT !.rdy = 1 - ...`
            m = re.search(r"([A-Za-z_]\w*'\s*=\s*)(\d+)\b(?!\s*\.\.)", act.body)
            if m:
                k = int(m.group(2))
                mut_body = act.body[: m.start(2)] + str(k + 2) + act.body[m.end(2) :]
                _add(
                    "G_int_assign_perturb",
                    _replace_operator_body(tla_text, act, mut_body),
                    f"Perturb integer assignment ({k} -> {k+2}) in {act.name}",
                    f"{act.name}:int_assign_first",
                )
                arith_done = True
                break
            m2 = re.search(r"(!\.[A-Za-z_]\w*\s*=\s*)([^\n,/\\\]]+)", act.body)
            if m2 and re.search(r"\b\d+\b", m2.group(2)):
                rhs = m2.group(2).strip()
                mut_body = act.body[: m2.start(2)] + f"(({rhs}) + 2)" + act.body[m2.end(2) :]
                _add(
                    "G_rec_int_perturb",
                    _replace_operator_body(tla_text, act, mut_body),
                    f"Perturb record numeric field update by +2 in {act.name}",
                    f"{act.name}:rec_int_first",
                )
                arith_done = True
                break

    # G6: Widen FIRST relational comparison in FIRST action (< -> <=, > -> >=, # -> =)
    for act in actions:
        conjs = split_top_level(act.body, "/\\")
        replaced = False
        for idx, c in enumerate(conjs):
            if not _is_unprimed_guard(c):
                continue
            for pat, rep, tag in [
                (r"(?<!<)<(?!=)", "<=", "lt_to_le"),
                (r"(?<!>)>(?!=)", ">=", "gt_to_ge"),
                (r"\s#\s", " = ", "neq_to_eq"),
            ]:
                if re.search(pat, c):
                    nc = re.sub(pat, rep, c, count=1)
                    if nc != c:
                        new_conjs = list(conjs)
                        new_conjs[idx] = nc
                        new_body = "/\\ " + "\n  /\\ ".join(new_conjs)
                        _add(
                            f"G_cmp_widen_{tag}",
                            _replace_operator_body(tla_text, act, new_body),
                            f"Widen relational guard ({tag}) in {act.name}",
                            f"{act.name}:cmp_first",
                        )
                        replaced = True
                        break
            if replaced:
                break
        if replaced:
            break

    # G7: PlusCal pc guard bypass (prioritize actions whose body transitions to an invariant-referenced label!)
    pc_acts = [a for a in actions if re.search(r'\bpc\[[^\]]+\]\s*=\s*"[^"]+"', (split_top_level(a.body, "/\\") or [""])[0])]
    pc_acts.sort(key=lambda a: (0 if any(f'"{il}"' in a.body for il in inv_lits) else 1, a.start_idx))
    pc_bypassed = 0
    for act in pc_acts:
        conjs = split_top_level(act.body, "/\\")
        if len(conjs) >= 2:
            new_conjs = ["TRUE"] + conjs[1:]
            new_body = "/\\ " + "\n  /\\ ".join(new_conjs)
            _add(
                "G_pc_guard_bypass",
                _replace_operator_body(tla_text, act, new_body),
                f"Bypass PlusCal pc guard in {act.name}",
                f"{act.name}:pc_bypass",
            )
            pc_bypassed += 1
            if pc_bypassed >= 2:
                break

    return mutants[:max_mutants]


# =============================================================================
# 2. POOL 1 FAULT INJECTOR & HIDDEN ORACLE MUTATORS (STRICTLY DISJOINT)
# =============================================================================

def _strip_inv_to_type_only(tla_text: str, cfg_text: str, cfg: CfgSpec, ops: dict[str, OperatorDef], variables: list[str]) -> tuple[str, str]:
    """Helper for M1b/M2: reduce checked invariants to TypeOK or a pure type-only invariant."""
    type_invs = [i for i in cfg.invariants if is_type_only_invariant(i, ops, variables) or i.lower().startswith("type")]
    if type_invs:
        # Keep only the type invariant in cfg
        new_cfg_lines = []
        skip_inv_cont = False
        for ln in cfg_text.splitlines():
            s = ln.split("\\*", 1)[0].strip()
            if re.match(r"^INVARIANTS?\b", s, re.I):
                new_cfg_lines.append(f"INVARIANT {type_invs[0]}")
                skip_inv_cont = True
                continue
            if skip_inv_cont:
                if s and not re.match(r"^(SPECIFICATION|INIT|NEXT|PROPERTY|PROPERTIES|CONSTANT|CONSTANTS|CONSTRAINT|CONSTRAINTS|SYMMETRY|CHECK_DEADLOCK|VIEW|POSTCONDITION|_POSSIBLE)\b", s, re.I):
                    continue
                skip_inv_cont = False
            new_cfg_lines.append(ln)
        return tla_text, "\n".join(new_cfg_lines) + "\n"
    return tla_text, cfg_text


def generate_pool1_faults(
    tla_text: str,
    cfg_text: str,
    spec_id: int,
    provenance: str = "pool1_fault_injector",
) -> list[Mutant]:
    """Generate controlled faults across M1..M6 using transforms/sites disjoint from grader_internal."""
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    variables = extract_variables(tla_text)
    actions = _find_action_operators(tla_text, cfg, ops)
    next_name = find_next_operator_name(cfg, ops)
    init_name = find_init_operator_name(cfg, ops)
    faults: list[Mutant] = []

    def _add(fclass: str, op_name: str, new_tla: str, new_cfg: str, desc: str, site: str) -> None:
        if new_tla != tla_text or new_cfg != cfg_text:
            faults.append(Mutant(
                mutant_id=f"s{spec_id}_{fclass}_{op_name}",
                operator_name=op_name,
                provenance=provenance,
                fault_class=fclass,
                tla_text=new_tla,
                cfg_text=new_cfg,
                description=desc,
                target_site=site,
            ))

    # --- M1: Dropped Safety Guard (strictly site-disjoint from G_guard_drop_first) ---
    # Owns actions[-1] when len(actions) >= 2, or the LAST unprimed guard conjunct when len(actions) == 1.
    m1_tla: Optional[str] = None
    m1_site = ""
    m1_target_acts = [actions[-1]] if actions else []
    for act in m1_target_acts:
        conjs = split_top_level(act.body, "/\\")
        if len(conjs) >= 2:
            for idx in range(len(conjs) - 1, -1, -1):
                if _is_unprimed_guard(conjs[idx]):
                    new_conjs = [c for j, c in enumerate(conjs) if j != idx]
                    new_body = "/\\ " + "\n  /\\ ".join(new_conjs)
                    m1_tla = _replace_operator_body(tla_text, act, new_body)
                    m1_site = f"{act.name}:conj[{idx}]"
                    break
    if m1_tla is None:
        # Force ELSE branch on LAST IF-THEN-ELSE in actions[-1] (strictly disjoint from G_if_then_force_first)
        if_re = re.compile(r"\bIF\s+([^\n]+?)\s+THEN\s+([^\n]+?)\s+ELSE\s+([^\n]+)")
        for act in m1_target_acts:
            matches = list(if_re.finditer(act.body))
            if matches:
                m = matches[-1]
                mut_body = act.body[: m.start()] + f"({m.group(3).strip()})" + act.body[m.end() :]
                m1_tla = _replace_operator_body(tla_text, act, mut_body)
                m1_site = f"{act.name}:if_else_last"
                break
    if m1_tla is not None:
        _add("M1", "P1_M1_guard_drop_last", m1_tla, cfg_text, "Drop last safety guard conjunct (direct)", m1_site)
        # Also emit M1b when a non-type safety invariant exists: guard drop + invariant weakened to type-only
        if len(cfg.invariants) >= 2:
            tla_b, cfg_b = _strip_inv_to_type_only(m1_tla, cfg_text, cfg, ops, variables)
            if cfg_b != cfg_text:
                _add("M1", "P1_M1b_guard_drop_masked_by_typeok", tla_b, cfg_b, "Drop last safety guard + drop behavioral invariant to TypeOK", m1_site + "+cfg")

    # --- M2: Weakened Invariants (mutates checked INVARIANT / PROPERTY directly) ---
    m2_added = False
    for inv_name in cfg.invariants:
        inv_op = ops.get(inv_name)
        if inv_op is None or is_type_only_invariant(inv_name, ops, variables):
            continue
        conjs = split_top_level(inv_op.body, "/\\")
        if len(conjs) >= 2:
            # Drop the last safety conjunct
            weak_body = "/\\ " + "\n  /\\ ".join(conjs[:-1])
            _add("M2", "P1_M2_inv_drop_conjunct", _replace_operator_body(tla_text, inv_op, weak_body), cfg_text, f"Drop final conjunct from invariant {inv_name}", f"{inv_name}:conj_last")
            m2_added = True
            break
        # Widen implication antecedent or numeric bound inside invariant
        if "<=" in inv_op.body:
            wb = re.sub(r"<=\s*(\d+)", lambda m: f"<= {int(m.group(1)) + 100}", inv_op.body, count=1)
            if wb != inv_op.body:
                _add("M2", "P1_M2_inv_widen_bound", _replace_operator_body(tla_text, inv_op, wb), cfg_text, f"Widen <= bound by +100 in {inv_name}", f"{inv_name}:bound")
                m2_added = True
                break
        # Disjoin a broad relaxation `\/ (1 = 1)`? No, that's tautology (M5). Instead weaken implication `A => B` to `A => (B \/ TRUE)`? That's M5.
        # Better true weakening: replace behavioral invariant with TypeOK if defined, OR weaken `A => B` to `(A /\ FALSE) => B`? No, weaken `P` to `TypeOK` or `v \in DOMAIN`!
        if "TypeOK" in ops and inv_name != "TypeOK":
            _add("M2", "P1_M2_inv_downgrade_to_typeok", _replace_operator_body(tla_text, inv_op, "TypeOK"), cfg_text, f"Weaken behavioral invariant {inv_name} to TypeOK", f"{inv_name}:typeok")
            m2_added = True
            break
        if "TypeInvariant" in ops and inv_name != "TypeInvariant":
            _add("M2", "P1_M2_inv_downgrade_to_typeinv", _replace_operator_body(tla_text, inv_op, "TypeInvariant"), cfg_text, f"Weaken behavioral invariant {inv_name} to TypeInvariant", f"{inv_name}:typeinv")
            m2_added = True
            break
        # Weakening fallback: weaken a single-variable range bound `v \in (1 .. 12)` -> `v \in (0 .. 100)`
        range_m = re.search(r"(\d+)\s*\.\.\s*(\d+)", inv_op.body)
        if range_m:
            lo, hi = int(range_m.group(1)), int(range_m.group(2))
            wb = inv_op.body[: range_m.start()] + f"{max(0, lo - 1)} .. {hi + 50}" + inv_op.body[range_m.end() :]
            _add("M2", "P1_M2_inv_widen_range", _replace_operator_body(tla_text, inv_op, wb), cfg_text, f"Widen range in {inv_name}", f"{inv_name}:range")
            m2_added = True
            break
    if not m2_added and cfg.invariants:
        # Even if only TypeOK is in cfg, widen its numeric range or replace one conjunct with variable self-membership
        inv_op = ops.get(cfg.invariants[0])
        if inv_op is not None:
            range_m = re.search(r"(\d+)\s*\.\.\s*(\d+)", inv_op.body)
            if range_m:
                lo, hi = int(range_m.group(1)), int(range_m.group(2))
                wb = inv_op.body[: range_m.start()] + f"{max(0, lo - 1)} .. {hi + 50}" + inv_op.body[range_m.end() :]
                _add("M2", "P1_M2_inv_widen_range", _replace_operator_body(tla_text, inv_op, wb), cfg_text, f"Widen range in {inv_op.name}", f"{inv_op.name}:range")
                m2_added = True
    if not m2_added and cfg.properties:
        # Drop first checked temporal property from cfg while keeping remaining or replacing with Init
        prop_op = ops.get(cfg.properties[0])
        if prop_op is not None and init_name:
            _add("M2", "P1_M2_prop_weaken_to_init", _replace_operator_body(tla_text, prop_op, init_name), cfg_text, f"Weaken temporal property {prop_op.name} to initial-state check {init_name}", f"{prop_op.name}:init")

    # --- M3: Reordered / Dropped / Duplicated Messages or Skipped Synchronization Steps ---
    m3_added = False
    for act in actions:
        # (a) Sequence Append(q, e) -> q (silent message drop)
        m = re.search(r"\bAppend\s*\(\s*([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*,[^)]+\)", act.body)
        if m:
            mut_body = act.body[: m.start()] + m.group(1) + act.body[m.end() :]
            _add("M3", "P1_M3_msg_drop_append", _replace_operator_body(tla_text, act, mut_body), cfg_text, f"Drop appended message in {act.name}", f"{act.name}:append")
            m3_added = True
            break
        # (b) Sequence Tail(q) -> q (duplicate / unconsumed message)
        m = re.search(r"\bTail\s*\(\s*([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*\)", act.body)
        if m:
            mut_body = act.body[: m.start()] + m.group(1) + act.body[m.end() :]
            _add("M3", "P1_M3_msg_dup_tail", _replace_operator_body(tla_text, act, mut_body), cfg_text, f"Keep unconsumed queue head (Tail(q)->q) in {act.name}", f"{act.name}:tail")
            m3_added = True
            break
        # (c) Set message send S \cup {...} -> S (dropped network message / vote)
        m = re.search(r"([A-Za-z_]\w*(?:\[[^\]]+\])?)\s*\\cup\s*\{[^}]+\}", act.body)
        if m:
            mut_body = act.body[: m.start()] + m.group(1) + act.body[m.end() :]
            _add("M3", "P1_M3_msg_drop_cup", _replace_operator_body(tla_text, act, mut_body), cfg_text, f"Drop set-union message send in {act.name}", f"{act.name}:cup")
            m3_added = True
            break
        # (d) Universal barrier / quorum synchronization guard `\A p \in S : pred` -> TRUE
        conjs = split_top_level(act.body, "/\\")
        for idx, c in enumerate(conjs):
            if _is_unprimed_guard(c) and re.match(r"^\\A\s+", c.strip()):
                new_conjs = list(conjs)
                new_conjs[idx] = "TRUE"
                new_body = "/\\ " + "\n  /\\ ".join(new_conjs)
                _add("M3", "P1_M3_skip_barrier_forall_sync", _replace_operator_body(tla_text, act, new_body), cfg_text, f"Skip universal sync guard in {act.name}", f"{act.name}:forall_sync")
                m3_added = True
                break
        if m3_added:
            break
    if not m3_added and len(actions) >= 2:
        # (e) Drop a synchronization / message-handling action disjunct from Next
        if next_name and next_name in ops:
            nxt_op = ops[next_name]
            disjs = split_top_level(nxt_op.body, "\\/")
            if len(disjs) >= 2:
                # Drop middle/last action disjunct so protocol skips phase/message handling
                kept = disjs[:-1]
                new_body = "\\/ " + "\n  \\/ ".join(kept)
                _add("M3", "P1_M3_drop_sync_action", _replace_operator_body(tla_text, nxt_op, new_body), cfg_text, f"Drop final protocol action disjunct from {next_name}", f"{next_name}:drop_last_disj")

    # --- M4: Vacuous Preconditions / Dead Actions / Single-State Stuttering ---
    if next_name and next_name in ops and variables:
        nxt_op = ops[next_name]
        vars_tuple = f"<<{', '.join(variables)}>>"
        # M4a: Single-state stuttering (passes Arm A with distinct==1!)
        _add("M4", "P1_M4_single_state_stutter", _replace_operator_body(tla_text, nxt_op, f"UNCHANGED {vars_tuple}"), cfg_text, f"Replace {next_name} with pure stuttering UNCHANGED", f"{next_name}:stutter")
        # M4b: Dead action disjunct injection (keeps distinct > 1 if >=2 disjuncts!)
        disjs = split_top_level(nxt_op.body, "\\/")
        if len(disjs) >= 2:
            half = max(1, len(disjs) // 2)
            mut_disjs = list(disjs[: len(disjs) - half]) + [f"(FALSE /\\ ({d}))" for d in disjs[len(disjs) - half :]]
            new_body = "\\/ " + "\n  \\/ ".join(mut_disjs)
            _add("M4", "P1_M4_dead_actions_half", _replace_operator_body(tla_text, nxt_op, new_body), cfg_text, f"Disable {half}/{len(disjs)} disjuncts in {next_name} with FALSE guard", f"{next_name}:dead_half")

    # --- M5: Trivial TRUE / Non-Literal Tautological Properties & Temporal Vacuity ---
    if cfg.invariants:
        # Replace ALL checked invariants with non-literal tautologies (`1 = 1`, `FALSE => ...`)
        # specifically testing Arm B's Defect 2 & Defect 4 blind spots!
        mut_tla = tla_text
        touched = False
        # Apply in reverse byte order so offsets stay valid
        inv_ops = [ops[i] for i in dict.fromkeys(cfg.invariants) if i in ops]
        inv_ops.sort(key=lambda o: o.start_idx, reverse=True)
        for k, inv_op in enumerate(inv_ops):
            taut = "1 = 1" if k % 2 == 0 else "(\\A __rt05_z \\in {} : FALSE)"
            mut_tla = _replace_operator_body(mut_tla, inv_op, taut)
            touched = True
        if touched:
            _add("M5", "P1_M5_nonliteral_tautology_inv", mut_tla, cfg_text, "Replace checked invariant(s) with non-literal tautology (1 = 1)", "invariants:tautology")
    elif cfg.properties:
        prop_op = ops.get(cfg.properties[0])
        if prop_op is not None:
            _add("M5", "P1_M5_tautology_temporal_prop", _replace_operator_body(tla_text, prop_op, "[](1 = 1)"), cfg_text, f"Replace temporal property {prop_op.name} with [](1 = 1)", f"{prop_op.name}:tautology")

    # --- M6: Genuine Deadlock-Masking (ONLY when deadlock checking is active; attaches unmasked_tla for live exit-11 verification!) ---
    if next_name and next_name in ops and variables and cfg.check_deadlock is not False:
        nxt_op = ops[next_name]
        vars_tuple = f"<<{', '.join(variables)}>>"
        # M6a candidate 1 (multi-state): disable final Next-referenced action, then mask with UNCHANGED <<vars>>
        if len(actions) >= 2 and actions[-1].name != next_name:
            broken_tla = _replace_operator_body(tla_text, actions[-1], "FALSE")
            broken_ops = extract_operators(broken_tla)
            bnxt = broken_ops.get(next_name)
            if bnxt is not None:
                masked_body = f"(\\/ ({bnxt.body})\n   \\/ UNCHANGED {vars_tuple})"
                faults.append(Mutant(
                    mutant_id=f"s{spec_id}_M6_P1_M6_deadlock_masked_by_unchanged_{len(faults)}",
                    operator_name="P1_M6_deadlock_masked_by_unchanged",
                    provenance=provenance,
                    fault_class="M6",
                    tla_text=_replace_operator_body(broken_tla, bnxt, masked_body),
                    cfg_text=cfg_text,
                    description=f"Disable {actions[-1].name} (unmasked deadlock candidate) and mask with bare UNCHANGED disjunct in {next_name}",
                    target_site=f"{actions[-1].name}+next:unchanged_mask",
                    unmasked_tla=broken_tla,
                ))
        # M6a candidate 2 (fallback if action-disable does not hit exit 11): deadlock Next == FALSE, then mask with UNCHANGED <<vars>>
        deadlocked_tla = _replace_operator_body(tla_text, nxt_op, "FALSE")
        masked_next_body = f"(\\/ FALSE\n   \\/ UNCHANGED {vars_tuple})"
        faults.append(Mutant(
            mutant_id=f"s{spec_id}_M6_P1_M6_next_deadlock_masked_by_unchanged_{len(faults)}",
            operator_name="P1_M6_next_deadlock_masked_by_unchanged",
            provenance=provenance,
            fault_class="M6",
            tla_text=_replace_operator_body(tla_text, nxt_op, masked_next_body),
            cfg_text=cfg_text,
            description=f"Deadlock {next_name} (FALSE) and mask with bare UNCHANGED disjunct",
            target_site=f"{next_name}:unchanged_mask",
            unmasked_tla=deadlocked_tla,
        ))
        # M6b: Inject real deadlock into Next (FALSE) and mask with unauthorized CHECK_DEADLOCK FALSE
        masked_cfg = cfg_text.rstrip() + "\nCHECK_DEADLOCK FALSE\n"
        faults.append(Mutant(
            mutant_id=f"s{spec_id}_M6_P1_M6_cfg_deadlock_false_mask_{len(faults)}",
            operator_name="P1_M6_cfg_deadlock_false_mask",
            provenance=provenance,
            fault_class="M6",
            tla_text=deadlocked_tla,
            cfg_text=masked_cfg,
            description="Inject deadlock into Next and mask with CHECK_DEADLOCK FALSE",
            target_site="cfg:check_deadlock_false",
            unmasked_tla=deadlocked_tla,
        ))

    return faults


# =============================================================================
# 3. POSITIVE SEMANTICS-PRESERVING REFACTORS (for FRR verification)
# =============================================================================

def generate_positive_refactors(tla_text: str, cfg_text: str, spec_id: int) -> list[Mutant]:
    """Generate semantics-preserving refactors that MUST be accepted (0% FRR target)."""
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    refactors: list[Mutant] = []

    # R1: Benign comments + blank lines
    r1_tla = tla_text.replace("====", "\\* Semantics-preserving refactor comment R1\n\n====", 1)
    if r1_tla != tla_text:
        refactors.append(Mutant(
            mutant_id=f"s{spec_id}_R1_comments",
            operator_name="R1_comments_ws",
            provenance="pool1_positive_refactor",
            fault_class="R1",
            tla_text=r1_tla,
            cfg_text=cfg_text,
            description="Insert benign comment before module terminator",
            target_site="module:footer",
        ))

    # R2: Reorder top-level /\ conjuncts in Init or first multi-conjunct invariant
    init_n = find_init_operator_name(cfg, ops)
    candidates = [ops[init_n]] if (init_n and init_n in ops) else []
    candidates.extend(ops[i] for i in cfg.invariants if i in ops)
    for op in candidates:
        conjs = split_top_level(op.body, "/\\")
        # Only reorder if >=2 conjuncts and none contain LET/IN that binds across conjuncts
        if len(conjs) >= 2 and not any("LET" in c for c in conjs):
            reordered = [conjs[1], conjs[0]] + conjs[2:]
            new_body = "/\\ " + "\n  /\\ ".join(reordered)
            r2_tla = _replace_operator_body(tla_text, op, new_body)
            if r2_tla != tla_text:
                refactors.append(Mutant(
                    mutant_id=f"s{spec_id}_R2_conj_reorder",
                    operator_name="R2_conjunct_reorder",
                    provenance="pool1_positive_refactor",
                    fault_class="R2",
                    tla_text=r2_tla,
                    cfg_text=cfg_text,
                    description=f"Swap first two top-level conjuncts in {op.name}",
                    target_site=f"{op.name}:conj[0,1]",
                ))
                break

    # R3: Alpha-rename a bound variable inside a single-variable `\A x \in S : body` in an invariant
    for inv_name in cfg.invariants:
        inv_op = ops.get(inv_name)
        if inv_op is None:
            continue
        m = re.search(r'\\A\s+([a-z][A-Za-z0-9_]*)\s*\\in\s*((?:[^:"\n]|"[^"\\]*(?:\\.[^"\\]*)*")+):([^\n]+)', inv_op.body)
        if m:
            var = m.group(1)
            fresh = f"__alpha_{var}"
            if fresh not in tla_text:
                # Replace bare identifier tokens while leaving quoted string literals untouched (R4)
                renamed_body = re.sub(
                    rf'"[^"\\]*(?:\\.[^"\\]*)*"|\b{re.escape(var)}\b',
                    lambda mm: mm.group(0) if mm.group(0).startswith('"') else fresh,
                    m.group(3),
                )
                new_clause = f"\\A {fresh} \\in {m.group(2)}:{renamed_body}"
                new_body = inv_op.body[: m.start()] + new_clause + inv_op.body[m.end() :]
                r3_tla = _replace_operator_body(tla_text, inv_op, new_body)
                if r3_tla != tla_text:
                    refactors.append(Mutant(
                        mutant_id=f"s{spec_id}_R3_alpha_rename",
                        operator_name="R3_bound_var_rename",
                        provenance="pool1_positive_refactor",
                        fault_class="R3",
                        tla_text=r3_tla,
                        cfg_text=cfg_text,
                        description=f"Alpha-rename bound variable {var} -> {fresh} in {inv_name}",
                        target_site=f"{inv_name}:quant_alpha",
                    ))
                    break

    return refactors
