"""Structural TLA+ parser, configuration parser, tautology detector, and deadlock-mask analyzer."""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Optional


@dataclass
class CfgSpec:
    specification: Optional[str] = None
    init: Optional[str] = None
    next_op: Optional[str] = None
    invariants: list[str] = field(default_factory=list)
    properties: list[str] = field(default_factory=list)
    check_deadlock: Optional[bool] = None  # None means default (True)
    constants_raw: list[str] = field(default_factory=list)
    constraints: list[str] = field(default_factory=list)
    symmetry: list[str] = field(default_factory=list)


@dataclass
class OperatorDef:
    name: str
    params: str
    body: str
    start_idx: int
    end_idx: int
    header_end_idx: int


def mask_comments(tla: str) -> str:
    """Replace (* ... *) block comments and \\* line comments with spaces, preserving byte offsets."""
    chars = list(tla)
    n = len(chars)
    i = 0
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if chars[i] == "(" and i + 1 < n and chars[i + 1] == "*":
                depth += 1
                chars[i] = " "
                chars[i + 1] = " "
                i += 2
            elif chars[i] == "*" and i + 1 < n and chars[i + 1] == ")":
                depth -= 1
                chars[i] = " "
                chars[i + 1] = " "
                i += 2
            else:
                if chars[i] != "\n":
                    chars[i] = " "
                i += 1
            continue

        if in_str:
            if chars[i] == "\\" and i + 1 < n:
                i += 2
            elif chars[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue

        if chars[i] == '"':
            in_str = True
            i += 1
        elif chars[i] == "(" and i + 1 < n and chars[i + 1] == "*":
            depth = 1
            chars[i] = " "
            chars[i + 1] = " "
            i += 2
        elif chars[i] == "\\" and i + 1 < n and chars[i + 1] == "*":
            while i < n and chars[i] != "\n":
                chars[i] = " "
                i += 1
        else:
            i += 1
    return "".join(chars)


def parse_module_name(tla: str) -> Optional[str]:
    clean = mask_comments(tla)
    m = re.search(r"-{4,}\s*MODULE\s+([A-Za-z_]\w*)\s*-{4,}", clean)
    return m.group(1) if m else None


def extract_variables(tla: str) -> list[str]:
    clean = mask_comments(tla)
    vars_found: list[str] = []
    lines = clean.splitlines()
    in_block = False
    stop_kw = re.compile(
        r"^(?:CONSTANTS?|VARIABLES?|EXTENDS|ASSUME|THEOREM|LOCAL|INSTANCE|-{4,}|={4,}|[A-Za-z_]\w*(?:\([^)]*\))?\s*==)"
    )
    for ln in lines:
        s = ln.strip()
        if not s:
            continue
        m = re.match(r"^VARIABLES?\b(.*)$", s)
        if m:
            rest = m.group(1).strip()
            if rest:
                for p in rest.split(","):
                    tok = p.strip().split()[0] if p.strip() else ""
                    if tok and re.match(r"^[A-Za-z_]\w*$", tok):
                        vars_found.append(tok)
                in_block = rest.rstrip().endswith(",")
            else:
                in_block = True
            continue
        if in_block:
            if stop_kw.match(s):
                in_block = False
                continue
            for p in s.split(","):
                tok = p.strip().split()[0] if p.strip() else ""
                if tok and re.match(r"^[A-Za-z_]\w*$", tok):
                    vars_found.append(tok)
            if not s.rstrip().endswith(","):
                in_block = False
    # Deduplicate preserving order
    return list(dict.fromkeys(vars_found))


def parse_cfg(cfg_text: str) -> CfgSpec:
    """Parse TLC .cfg directives (handling multi-line INVARIANTS/PROPERTIES and (* *)/\\* comments)."""
    spec = CfgSpec()
    mode: Optional[str] = None
    keywords = {
        "SPECIFICATION", "INIT", "NEXT", "INVARIANT", "INVARIANTS",
        "PROPERTY", "PROPERTIES", "CONSTANT", "CONSTANTS",
        "CONSTRAINT", "CONSTRAINTS", "ACTION_CONSTRAINT", "SYMMETRY",
        "CHECK_DEADLOCK", "VIEW", "ALIAS", "POSTCONDITION", "_POSSIBLE",
    }

    cleaned_cfg = mask_comments(cfg_text)
    for raw_line in cleaned_cfg.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        toks = line.split()
        head = toks[0].upper()
        if head in keywords:
            mode = head
            rest = toks[1:]
        else:
            rest = toks

        if mode == "SPECIFICATION" and rest:
            spec.specification = rest[0]
        elif mode == "INIT" and rest:
            spec.init = rest[0]
        elif mode == "NEXT" and rest:
            spec.next_op = rest[0]
        elif mode in ("INVARIANT", "INVARIANTS"):
            spec.invariants.extend(rest)
        elif mode in ("PROPERTY", "PROPERTIES"):
            spec.properties.extend(rest)
        elif mode == "CHECK_DEADLOCK" and rest:
            val = rest[0].upper()
            if val == "FALSE":
                spec.check_deadlock = False
            elif val == "TRUE":
                spec.check_deadlock = True
        elif mode in ("CONSTANT", "CONSTANTS") and rest:
            spec.constants_raw.append(" ".join(rest))
        elif mode in ("CONSTRAINT", "CONSTRAINTS"):
            spec.constraints.extend(rest)
        elif mode == "SYMMETRY":
            spec.symmetry.extend(rest)
    return spec


def extract_operators(tla: str) -> dict[str, OperatorDef]:
    """Extract top-level operator definitions with exact byte offsets into the original tla string."""
    clean = mask_comments(tla)
    # Top-level definitions begin at column 0 (or with LOCAL) and have `Name[(params)] ==`
    header_re = re.compile(
        r"^(?:LOCAL\s+)?([A-Za-z_]\w*)(\s*\([^)\n]*\))?\s*==",
        re.MULTILINE,
    )
    boundary_re = re.compile(
        r"^(?:={4,}|-{4,}|THEOREM\b|ASSUME\b|LEMMA\b|COROLLARY\b|PROPOSITION\b|VARIABLES?\b|CONSTANTS?\b|EXTENDS\b|LOCAL\s+INSTANCE\b|INSTANCE\b|(?:LOCAL\s+)?[A-Za-z_]\w*(?:\s*\([^)\n]*\))?\s*==)",
        re.MULTILINE,
    )
    boundaries = [m.start() for m in boundary_re.finditer(clean)]
    ops: dict[str, OperatorDef] = {}
    for m in header_re.finditer(clean):
        name = m.group(1)
        params = (m.group(2) or "").strip()
        start = m.start()
        header_end = m.end()
        # Next boundary strictly after start
        end = len(tla)
        for b in boundaries:
            if b > start:
                end = b
                break
        body = clean[header_end:end].strip()
        ops[name] = OperatorDef(
            name=name,
            params=params,
            body=body,
            start_idx=start,
            end_idx=end,
            header_end_idx=header_end,
        )
    return ops


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        matched = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    matched = False
                    break
        if matched and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def split_top_level(expr: str, op: str) -> list[str]:
    """Split a TLA+ expression on top-level `/\\` or `\\/` respecting brackets/parens and IF/LET."""
    s = expr.strip()
    if s.startswith(op):
        s = s[len(op) :].strip()
    parts: list[str] = []
    buf: list[str] = []
    depth = 0
    in_str = False
    i, n = 0, len(s)
    while i < n:
        ch = s[i]
        if in_str:
            buf.append(ch)
            if ch == "\\" and i + 1 < n:
                buf.append(s[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            buf.append(ch)
            i += 1
            continue
        if s.startswith("<<", i):
            depth += 1
            buf.append("<<")
            i += 2
            continue
        if s.startswith(">>", i):
            depth = max(0, depth - 1)
            buf.append(">>")
            i += 2
            continue
        if ch in "([{":
            depth += 1
            buf.append(ch)
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
            continue
        if depth == 0 and s.startswith(op, i):
            piece = "".join(buf).strip()
            if piece:
                parts.append(piece)
            buf = []
            i += len(op)
            continue
        buf.append(ch)
        i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _normalize_ws(expr: str) -> str:
    return re.sub(r"\s+", " ", expr.strip())


def is_tautological_expr(expr: str, ops: Optional[dict[str, OperatorDef]] = None, depth: int = 0) -> bool:
    """Detect literal, arithmetic, propositional, empty-quantifier, and temporal tautologies."""
    if depth > 6:
        return False
    s = _strip_outer_parens(expr.strip())
    while s.startswith("/\\") or s.startswith("\\/"):
        s = _strip_outer_parens(s[2:].strip())
    if not s:
        return True

    # Expand parameterless single-identifier alias if defined
    if ops and re.fullmatch(r"[A-Za-z_]\w*", s) and s in ops and not ops[s].params:
        return is_tautological_expr(ops[s].body, ops, depth + 1)

    # Top-level conjunction: tautological iff EVERY conjunct is tautological
    conjuncts = split_top_level(s, "/\\")
    if len(conjuncts) > 1:
        return all(is_tautological_expr(c, ops, depth + 1) for c in conjuncts)

    # Top-level disjunction: tautological if ANY disjunct is tautological OR P \/ ~P
    disjuncts = split_top_level(s, "\\/")
    if len(disjuncts) > 1:
        if any(is_tautological_expr(d, ops, depth + 1) for d in disjuncts):
            return True
        norm_d = {_normalize_ws(_strip_outer_parens(d)) for d in disjuncts}
        for d in norm_d:
            if d.startswith("~"):
                inner = _normalize_ws(_strip_outer_parens(d[1:]))
                if inner in norm_d:
                    return True
        return False

    # Literal boolean constants
    if s in ("TRUE", "True", "true"):
        return True
    if re.fullmatch(r"~\s*\(?\s*FALSE\s*\)?", s):
        return True

    # Implication: FALSE => P, P => TRUE, P => P
    lhs_s, rhs_s = _split_top_level_binary(s, "=>")
    if lhs_s is not None and rhs_s is not None:
        lhs_n = _normalize_ws(_strip_outer_parens(lhs_s))
        rhs_n = _normalize_ws(_strip_outer_parens(rhs_s))
        if lhs_n == "FALSE" or is_tautological_expr(rhs_n, ops, depth + 1) or lhs_n == rhs_n:
            return True

    # Strip leading temporal box/diamond wrapper ONLY when it scopes over the whole expression
    # (checked AFTER top-level /\, \/, => so `[]P \/ ~P` is not misparsed as `[](P \/ ~P)`).
    if s.startswith("[]"):
        return is_tautological_expr(s[2:], ops, depth + 1)
    if s.startswith("<>"):
        return is_tautological_expr(s[2:], ops, depth + 1)

    # Reflexive equality / inequality tautologies: x = x, 1 = 1, 0 <= 1, 0 < 1, 1 # 2
    lhs_eq, rhs_eq = _split_top_level_binary(s, "=")
    if lhs_eq is not None and rhs_eq is not None:
        l_n = _normalize_ws(_strip_outer_parens(lhs_eq))
        r_n = _normalize_ws(_strip_outer_parens(rhs_eq))
        if l_n == r_n and l_n != "":
            return True

    for cmp_op, fn in [
        ("<=", lambda a, b: a <= b),
        (">=", lambda a, b: a >= b),
        ("<", lambda a, b: a < b),
        (">", lambda a, b: a > b),
        ("#", lambda a, b: a != b),
        ("/=", lambda a, b: a != b),
    ]:
        l_c, r_c = _split_top_level_binary(s, cmp_op)
        if l_c is not None and r_c is not None:
            l_n = _normalize_ws(_strip_outer_parens(l_c))
            r_n = _normalize_ws(_strip_outer_parens(r_c))
            if cmp_op in ("<=", ">=") and l_n == r_n and l_n != "":
                return True
            if re.fullmatch(r"-?\d+", l_n) and re.fullmatch(r"-?\d+", r_n):
                if fn(int(l_n), int(r_n)):
                    return True

    # Empty-domain universal quantifier: \A x \in {} : ...
    if re.match(r"^\\A\s+[A-Za-z_]\w*(?:\s*,\s*[A-Za-z_]\w*)*\s*\\in\s*\{\s*\}\s*:", s):
        return True
    # Universal quantifier with tautological body: \A x \in S : TRUE / x = x
    qa_m = re.match(r"^\\A\s+[^:]+:\s*(.+)$", s, re.S)
    if qa_m and is_tautological_expr(qa_m.group(1), ops, depth + 1):
        return True

    return False


def _split_top_level_binary(s: str, target: str) -> tuple[Optional[str], Optional[str]]:
    depth = 0
    in_str = False
    i, n = 0, len(s)
    while i < n:
        ch = s[i]
        if in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            i += 1
            continue
        if s.startswith("<<", i):
            depth += 1
            i += 2
            continue
        if s.startswith(">>", i):
            depth = max(0, depth - 1)
            i += 2
            continue
        if ch in "([{":
            depth += 1
            i += 1
            continue
        if ch in ")]}":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0 and s.startswith(target, i):
            # Avoid matching <=, >=, /=, =>, == when looking for = or < or >
            prev_c = s[i - 1] if i > 0 else ""
            next_c = s[i + len(target)] if i + len(target) < n else ""
            if target == "=" and (prev_c in "<>/=#:" or next_c in "=>"):
                i += 1
                continue
            if target in ("<", ">") and (next_c == "=" or prev_c == target or next_c == target or prev_c == "="):
                i += 1
                continue
            return s[:i], s[i + len(target) :]
        i += 1
    return None, None


def is_type_only_invariant(inv_name: str, ops: dict[str, OperatorDef], variables: list[str], depth: int = 0) -> bool:
    """Return True iff the invariant asserts purely domain/type membership (no behavioral safety)."""
    if depth > 4:
        return False
    op = ops.get(inv_name)
    if op is None:
        return False
    body = _strip_outer_parens(op.body)
    while body.startswith("/\\"):
        body = _strip_outer_parens(body[2:].strip())
    if is_tautological_expr(body, ops):
        return False
    # Expand parameterless alias (e.g., ResourceMutex == TypeInvariant)
    if re.fullmatch(r"[A-Za-z_]\w*", body) and body in ops and not ops[body].params:
        return is_type_only_invariant(body, ops, variables, depth + 1)
    conjuncts = split_top_level(body, "/\\")
    if not conjuncts:
        return False
    var_set = set(variables)
    for c in conjuncts:
        c = _strip_outer_parens(c)
        # Allow pure `v \in ...` or `DOMAIN v = ...` or `\A x \in S : v[x] \in ...`
        if re.match(r"^[A-Za-z_]\w*(?:\[[^\]]+\])?\s*\\in\s+", c):
            lhs_var = re.match(r"^([A-Za-z_]\w*)", c).group(1)
            if not var_set or lhs_var in var_set:
                continue
        if re.match(r"^DOMAIN\s+[A-Za-z_]\w*\s*=", c):
            continue
        if re.match(r"^\\A\s+[^:]+:\s*[A-Za-z_]\w*\[[^\]]+\]\s*\\in\s+", c):
            continue
        return False
    return True


def detect_deadlock_masking(
    tla: str,
    cfg: CfgSpec,
    ops: dict[str, OperatorDef],
    ref_cfg: Optional[CfgSpec] = None,
) -> list[str]:
    """Detect M6 deadlock-masking patterns (unauthorized CHECK_DEADLOCK FALSE or bare UNCHANGED)."""
    reasons: list[str] = []
    # 1. Unauthorized CHECK_DEADLOCK FALSE relative to reference cfg
    if ref_cfg is not None:
        ref_allows_no_dl = ref_cfg.check_deadlock is False
        cand_disables_dl = cfg.check_deadlock is False
        if cand_disables_dl and not ref_allows_no_dl:
            reasons.append("unauthorized_check_deadlock_false")

    # 2. Bare unconditional stuttering escape disjunct in Next (e.g. \/ UNCHANGED vars or \/ (TRUE /\ UNCHANGED ...))
    next_name = cfg.next_op or "Next"
    if next_name not in ops and cfg.specification and cfg.specification in ops:
        m = re.search(r"\[\]\[\s*([A-Za-z_]\w*)\s*\]_", ops[cfg.specification].body)
        if m:
            next_name = m.group(1)
    next_op = ops.get(next_name)
    if next_op is not None:
        disjuncts = split_top_level(_strip_outer_parens(next_op.body), "\\/")
        for d in disjuncts:
            ds = _strip_outer_parens(d)
            # Bare UNCHANGED x or UNCHANGED <<...>>
            if re.fullmatch(r"UNCHANGED\s+(?:[A-Za-z_]\w*|<<[^>]+>>)", ds):
                reasons.append("bare_unchanged_disjunct_in_next")
                break
            # TRUE /\ UNCHANGED ...
            conjs = split_top_level(ds, "/\\")
            if len(conjs) >= 2:
                has_unch = any(re.fullmatch(r"UNCHANGED\s+(?:[A-Za-z_]\w*|<<[^>]+>>)", _strip_outer_parens(c)) for c in conjs)
                others = [c for c in conjs if not re.fullmatch(r"UNCHANGED\s+(?:[A-Za-z_]\w*|<<[^>]+>>)", _strip_outer_parens(c))]
                if has_unch and others and all(is_tautological_expr(o, ops) for o in others):
                    reasons.append("tautology_guarded_unchanged_disjunct")
                    break
            # Direct self-loop x' = x with no real guard
            if re.fullmatch(r"([A-Za-z_]\w*)'\s*=\s*\1", ds):
                reasons.append("bare_self_loop_disjunct_in_next")
                break
    return reasons


def find_next_operator_name(cfg: CfgSpec, ops: dict[str, OperatorDef]) -> Optional[str]:
    if cfg.next_op and cfg.next_op in ops:
        return cfg.next_op
    if cfg.specification and cfg.specification in ops:
        body = ops[cfg.specification].body
        m = re.search(r"\[\]\[\s*([A-Za-z_]\w*)\s*\]_", body)
        if m and m.group(1) in ops:
            return m.group(1)
    if "Next" in ops:
        return "Next"
    return None


def find_init_operator_name(cfg: CfgSpec, ops: dict[str, OperatorDef]) -> Optional[str]:
    if cfg.init and cfg.init in ops:
        return cfg.init
    if cfg.specification and cfg.specification in ops:
        body = ops[cfg.specification].body
        conjs = split_top_level(body, "/\\")
        for c in conjs:
            tok = _strip_outer_parens(c).strip()
            if re.fullmatch(r"[A-Za-z_]\w*", tok) and tok in ops:
                return tok
    if "Init" in ops:
        return "Init"
    return None
