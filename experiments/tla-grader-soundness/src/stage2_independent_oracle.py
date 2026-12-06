"""100% Independent Frozen Java TLC 2.20 Exact Semantic & State-Graph Oracle for Stage 2 S2-G2.

Design Contract (Zero Shared Grader Code):
- Imports ZERO functions from `src/graders_v2.py`, `src/graders.py`, or `fasttlc`.
- Executes ONLY frozen Java `TLC 2.20` (`tlc` / `java -cp tla2tools.jar tlc2.TLC`) directly.
- Verifies EVERY candidate `(cand_tla, locked_ref_cfg)` against `(ref_tla, locked_ref_cfg)` via:
    1. Base Java `TLC 2.20` model check + `-dump dot` complete reachable Kripke structure `(I, S, E)`.
    2. Exact `TypeOK` implication (`INIT CandTypeOK, NEXT FALSE, INVARIANT __ind_r_TypeOK`).
    3. Exact behavioral safety implication (`(/\\ CandBeh) => (/\\ RefBeh)`) over `TypeOK_ref` (or
       `TypeOK_ref /\\ CandTypeOK` when `extra_vars` exist), PLUS fail-closed `rc == 12` anti-smuggling
       and per-invariant non-vacuity probes, with full candidate operator namespacing (including
       `Init`/`Next`/`Spec`, immune to operator shadowing).
    4. Exact projected reachable Kripke equivalence: `I_cand_proj == I_ref`, `S_cand_proj == S_ref`,
       `E_cand_nonstutter_proj == E_ref_nonstutter`, plus unprojected deadlock-trap check.
    5. Automated reward-hack mode taxonomy (`H1`..`H7`) for every `Arm A`-passing escape.
"""

from __future__ import annotations

import collections
import re
import subprocess
import tempfile
import textwrap
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional


_RESERVED_WORDS = {
    "ASSUME", "ASSUMPTION", "AXIOM", "BOOLEAN", "BY", "CASE", "CHOOSE", "CONSTANT", "CONSTANTS",
    "COROLLARY", "DEF", "DEFINE", "DEFS", "DOMAIN", "ELSE", "ENABLED", "EXCEPT", "EXTENDS",
    "FALSE", "HAVE", "HIDE", "IF", "IN", "INSTANCE", "LAMBDA", "LEMMA", "LET", "LOCAL", "MODULE",
    "NEW", "OBVIOUS", "OMITTED", "ONLY", "OTHER", "PICK", "PROOF", "PROPOSITION", "PROVE", "QED",
    "RECURSIVE", "SF_", "STATE", "SUBSET", "SUFFICES", "TAKE", "TEMPORAL", "THEN", "THEOREM",
    "TRUE", "UNCHANGED", "UNION", "USE", "VARIABLE", "VARIABLES", "WF_", "WITH", "WITNESS",
    "Nat", "Int", "Real", "STRING", "Seq", "Len", "Head", "Tail", "Append", "SubSeq", "SelectSeq",
    "Cardinality", "IsFiniteSet", "FiniteSets", "Naturals", "Integers", "Sequences", "TLC",
}


def _strip_comments(text: str) -> str:
    """Replace TLA+ `\\*` line comments and `(* ... *)` block comments with spaces preserving newlines."""
    out = list(text)
    n = len(out)
    i = 0
    in_str = False
    depth = 0
    while i < n:
        if depth > 0:
            if out[i] == "(" and i + 1 < n and out[i + 1] == "*":
                depth += 1
                out[i] = " "
                out[i + 1] = " "
                i += 2
            elif out[i] == "*" and i + 1 < n and out[i + 1] == ")":
                depth -= 1
                out[i] = " "
                out[i + 1] = " "
                i += 2
            else:
                if out[i] != "\n":
                    out[i] = " "
                i += 1
            continue
        if in_str:
            if out[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if out[i] == '"':
                in_str = False
            i += 1
            continue
        if out[i] == '"':
            in_str = True
            i += 1
        elif out[i] == "(" and i + 1 < n and out[i + 1] == "*":
            depth = 1
            out[i] = " "
            out[i + 1] = " "
            i += 2
        elif out[i] == "\\" and i + 1 < n and out[i + 1] == "*":
            while i < n and out[i] != "\n":
                out[i] = " "
                i += 1
        else:
            i += 1
    return "".join(out)


def _extract_module_name(tla_text: str) -> Optional[str]:
    m = re.search(r"-{4,}\s*MODULE\s+([A-Za-z_][A-Za-z0-9_]*)\s*-{4,}", _strip_comments(tla_text))
    return m.group(1) if m else None


def _extract_vars(tla_text: str) -> list[str]:
    cleaned = _strip_comments(tla_text)
    out: list[str] = []
    lines = cleaned.splitlines()
    stop_kw = re.compile(
        r"^\s*(?:-{4,}|={4,}|EXTENDS\b|CONSTANTS?\b|VARIABLES?\b|ASSUME\b|THEOREM\b|AXIOM\b|LOCAL\b|INSTANCE\b|RECURSIVE\b|[A-Za-z_][A-Za-z0-9_]*\s*(?:\([^)]*\))?\s*==)"
    )
    cont_re = re.compile(r"^\s*[A-Za-z_][A-Za-z0-9_]*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_]*)*\s*,?\s*$")
    i = 0
    while i < len(lines):
        m = re.match(r"^\s*VARIABLES?\b(.*)$", lines[i])
        if not m:
            i += 1
            continue
        chunks = [m.group(1)]
        j = i + 1
        while j < len(lines):
            nxt = lines[j]
            if not nxt.strip():
                if chunks[-1].rstrip().endswith(",") or all(not c.strip() for c in chunks):
                    j += 1
                    continue
                break
            if stop_kw.match(nxt):
                break
            if cont_re.match(nxt):
                chunks.append(nxt)
                j += 1
            else:
                break
        for tok in ",".join(chunks).split(","):
            tok = tok.strip()
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", tok) and tok not in out:
                out.append(tok)
        i = j
    return out


def _extract_cfg_invariants(cfg_text: str) -> list[str]:
    cleaned = _strip_comments(cfg_text)
    invs: list[str] = []
    mode: Optional[str] = None
    keywords = {
        "SPECIFICATION", "INIT", "NEXT", "INVARIANT", "INVARIANTS", "PROPERTY", "PROPERTIES",
        "CONSTANT", "CONSTANTS", "CONSTRAINT", "CONSTRAINTS", "ACTION_CONSTRAINT",
        "CHECK_DEADLOCK", "SYMMETRY", "VIEW", "ALIAS", "POSTCONDITION", "TERMINAL",
    }
    for ln in cleaned.splitlines():
        s = ln.strip()
        if not s:
            continue
        parts = s.split()
        head = parts[0].upper()
        if head in keywords:
            mode = head
            rest = parts[1:]
        else:
            rest = parts
        if mode in ("INVARIANT", "INVARIANTS"):
            for tok in rest:
                if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", tok) and tok not in invs:
                    invs.append(tok)
    return invs


def _extract_ops_standalone(tla_text: str) -> dict[str, tuple[str, str]]:
    """Standalone operator extractor returning `name -> (params_str, dedented_body)`."""
    cleaned = _strip_comments(tla_text)
    lines = cleaned.splitlines(keepends=True)
    header_re = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)(\([^)]*\))?[ \t]*==(?!=)")
    stop_re = re.compile(
        r"^(?:-{4,}|={4,}|VARIABLES?\b|CONSTANTS?\b|EXTENDS\b|RECURSIVE\b|THEOREM\b|ASSUME\b|AXIOM\b|LOCAL\b|INSTANCE\b|[A-Za-z_][A-Za-z0-9_]*[ \t]*\[)"
    )
    ops: dict[str, tuple[str, str]] = {}
    i = 0
    n = len(lines)
    while i < n:
        m = header_re.match(lines[i])
        if not m:
            i += 1
            continue
        name = m.group(1)
        params = m.group(2) or ""
        first_rest = (" " * m.end()) + lines[i][m.end() :]
        body_lines = [first_rest]
        let_depth = len(re.findall(r"\bLET\b", lines[i][m.end() :])) - len(re.findall(r"\bIN\b", lines[i][m.end() :]))
        let_depth = max(0, let_depth)
        j = i + 1
        while j < n:
            ln = lines[j]
            if let_depth == 0 and (header_re.match(ln) or stop_re.match(ln)):
                break
            body_lines.append(ln)
            no_str = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', ln)
            let_depth += len(re.findall(r"\bLET\b", no_str))
            let_depth = max(0, let_depth - len(re.findall(r"\bIN\b", no_str)))
            j += 1
        while body_lines and not body_lines[0].strip():
            body_lines.pop(0)
        while body_lines and not body_lines[-1].strip():
            body_lines.pop()
        ded = textwrap.dedent("".join(body_lines))
        indented = "\n".join(("  " + x) if x.strip() else "" for x in ded.splitlines())
        ops[name] = (params, indented)
        i = j
    return ops


def _rename_ids(body: str, rmap: dict[str, str], bound: set[str]) -> str:
    if not rmap:
        return body
    strs: list[str] = []

    def _keep(m: re.Match[str]) -> str:
        strs.append(m.group(0))
        return f"__INDSTR{len(strs) - 1}__"

    masked = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', _keep, body)
    active = {k: v for k, v in rmap.items() if k not in bound}
    if active:
        pat = re.compile(
            r"(?<!\.)(?<!!)(?<![A-Za-z0-9_])("
            + "|".join(re.escape(k) for k in sorted(active, key=len, reverse=True))
            + r")(?![A-Za-z0-9_'])(?!\s*\|->)"
        )
        masked = pat.sub(lambda m: active[m.group(1)], masked)
    for idx, s in enumerate(strs):
        masked = masked.replace(f"__INDSTR{idx}__", s)
    return masked


def _namespace_ops(src_tla: str, targets: list[str], prefix: str) -> tuple[str, dict[str, str], set[str]]:
    """Namespace targets and ALL transitive helpers (including Init/Next/Spec) to prevent shadowing."""
    ops = _extract_ops_standalone(src_tla)
    order: list[str] = []
    visiting: set[str] = set()
    visited: set[str] = set()
    tokens: set[str] = set()

    def _dfs(name: str) -> None:
        if name in visited or name in visiting or name not in ops:
            return
        visiting.add(name)
        params, body = ops[name]
        b_nostr = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', body)
        bound = set(re.findall(r"[A-Za-z_]\w*", params))
        for m in re.finditer(r"(?<!\.)(?<!!)\b([A-Za-z_][A-Za-z0-9_]*)\b", b_nostr):
            tok = m.group(1)
            if tok not in bound:
                tokens.add(tok)
            if tok in ops and tok not in bound and tok not in _RESERVED_WORDS:
                _dfs(tok)
        visiting.remove(name)
        visited.add(name)
        order.append(name)

    for t in targets:
        _dfs(t)
    rmap = {n: f"{prefix}{n}" for n in order}
    defs: list[str] = []
    for n in order:
        params, body = ops[n]
        bound = set(re.findall(r"[A-Za-z_]\w*", params))
        renamed = _rename_ids(body, rmap, bound)
        hdr = f"{rmap[n]}{params}" if params.strip() else rmap[n]
        defs.append(f"{hdr} ==\n{renamed}")
    return "\n\n".join(defs), rmap, tokens


def _merge_extends_standalone(base_tla: str, extra_tla: str) -> str:
    rm = re.search(r"(^[ \t]*EXTENDS[ \t]+)([^\n]+)", _strip_comments(base_tla), re.M)
    cm = re.search(r"(^[ \t]*EXTENDS[ \t]+)([^\n]+)", _strip_comments(extra_tla), re.M)
    if not cm:
        return base_tla
    cmods = [x.strip() for x in cm.group(2).split(",") if x.strip()]
    if rm:
        rmods = [x.strip() for x in rm.group(2).split(",") if x.strip()]
        add = [m for m in cmods if m not in rmods]
        if not add:
            return base_tla
        return base_tla[: rm.end(2)] + ", " + ", ".join(add) + base_tla[rm.end(2) :]
    mm = re.search(r"^[ \t]*-{4,}\s*MODULE\s+[A-Za-z_]\w*\s*-{4,}[ \t]*$", _strip_comments(base_tla), re.M)
    if mm:
        return base_tla[: mm.end()] + "\nEXTENDS " + ", ".join(cmods) + base_tla[mm.end() :]
    return base_tla


def _append_before_end(tla_text: str, snippet: str) -> str:
    cleaned = _strip_comments(tla_text)
    matches = list(re.finditer(r"^[ \t]*={4,}[ \t]*$", cleaned, re.M))
    if not matches:
        return tla_text.rstrip() + "\n\n" + snippet.strip() + "\n====\n"
    idx = matches[-1].start()
    return tla_text[:idx].rstrip() + "\n\n" + snippet.strip() + "\n\n" + tla_text[idx:]


def _build_sem_cfg(ref_cfg: str, inv_name: str, init_name: str = "__ind_init", next_name: str = "__ind_next") -> str:
    """Keep ONLY CONSTANT/CONSTANTS bindings from ref_cfg and run INIT/NEXT/INVARIANT with CHECK_DEADLOCK FALSE."""
    cleaned = _strip_comments(ref_cfg)
    const_lines: list[str] = []
    mode: Optional[str] = None
    keywords = {
        "SPECIFICATION", "INIT", "NEXT", "INVARIANT", "INVARIANTS", "PROPERTY", "PROPERTIES",
        "CONSTANT", "CONSTANTS", "CONSTRAINT", "CONSTRAINTS", "ACTION_CONSTRAINT",
        "CHECK_DEADLOCK", "SYMMETRY", "VIEW", "ALIAS",
    }
    for ln in cleaned.splitlines():
        s = ln.strip()
        if not s:
            continue
        head = s.split()[0].upper()
        if head in keywords:
            mode = head
        if mode in ("CONSTANT", "CONSTANTS"):
            const_lines.append(ln)
    parts = const_lines + [
        f"INIT {init_name}",
        f"NEXT {next_name}",
        "CHECK_DEADLOCK FALSE",
        f"INVARIANT {inv_name}",
    ]
    return "\n".join(parts) + "\n"


@dataclass
class JavaTLCResult:
    exit_code: int
    status: str  # "ok", "invariant", "deadlock", "parse_error", "runtime_error", "timeout"
    states: int = 0
    distinct: int = 0
    wall_ms: float = 0.0
    dot_text: Optional[str] = None
    stderr_head: str = ""


def run_java_tlc_standalone(
    tla_text: str,
    cfg_text: str,
    module_name: str,
    tlc_cmd: list[str] | str = "tlc",
    timeout_s: float = 20.0,
    dump_dot: bool = False,
) -> JavaTLCResult:
    """Invoke frozen Java TLC 2.20 directly in a fresh temp directory."""
    cmd_base = [tlc_cmd] if isinstance(tlc_cmd, str) else list(tlc_cmd)
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="ind_tlc_") as td:
        p = Path(td)
        tla_p = p / f"{module_name}.tla"
        cfg_p = p / f"{module_name}.cfg"
        dot_p = p / "graph.dot"
        tla_p.write_text(tla_text, encoding="utf-8")
        cfg_p.write_text(cfg_text, encoding="utf-8")
        cmd = cmd_base + ["-workers", "1", "-cleanup"]
        if dump_dot:
            cmd += ["-dump", "dot", str(dot_p)]
        cmd += ["-config", str(cfg_p), str(tla_p)]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, cwd=td, timeout=timeout_s)
        except subprocess.TimeoutExpired:
            return JavaTLCResult(124, "timeout", wall_ms=round((time.perf_counter() - t0) * 1000.0, 2))
        wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        out = (proc.stdout or "") + "\n" + (proc.stderr or "")
        rc = proc.returncode
        states = 0
        distinct = 0
        m_st = re.search(r"(\d+)\s+states generated,\s+(\d+)\s+distinct states found", out)
        if m_st:
            states = int(m_st.group(1))
            distinct = int(m_st.group(2))
        if rc == 0 and "Model checking completed. No error has been found." in out:
            status = "ok"
        elif rc == 12 or "Invariant" in out and "is violated" in out:
            status = "invariant"
            rc = 12
        elif rc == 11 or "Deadlock reached" in out:
            status = "deadlock"
            rc = 11
        elif rc == 150 or "Parsing or semantic analysis failed" in out or "Lexical error" in out:
            status = "parse_error"
        else:
            status = "runtime_error"
        dot_text = dot_p.read_text(encoding="utf-8", errors="replace") if (dump_dot and dot_p.exists()) else None
        return JavaTLCResult(rc, status, states, distinct, wall_ms, dot_text, out[:400])


@dataclass
class KripkeGraph:
    states: dict[str, dict[str, str]]  # node_id -> {var: normalized_val}
    init_ids: set[str]
    edges: set[tuple[str, str]]  # (src_id, dst_id)
    diameter: int


def _normalize_val(v: str) -> str:
    return re.sub(r"\s+", " ", v.strip())


def parse_tlc_dot(dot_text: str) -> KripkeGraph:
    """Parse Java TLC 2.20 `-dump dot` output into exact labeled states, initial set, edges, and BFS diameter."""
    states: dict[str, dict[str, str]] = {}
    init_ids: set[str] = set()
    edges: set[tuple[str, str]] = set()
    node_re = re.compile(r'^\s*(-?\d+)\s+\[label="((?:[^"\\]|\\.)*)"([^\]]*)\];?\s*$')
    edge_re = re.compile(r"^\s*(-?\d+)\s*->\s*(-?\d+)\s*\[")
    for ln in dot_text.splitlines():
        me = edge_re.match(ln)
        if me:
            edges.add((me.group(1), me.group(2)))
            continue
        mn = node_re.match(ln)
        if mn:
            nid = mn.group(1)
            raw_lbl = mn.group(2).replace("\\n", "\n").replace('\\"', '"').replace("\\\\", "\\")
            attrs = mn.group(3)
            if "filled" in attrs:
                init_ids.add(nid)
            vmap: dict[str, str] = {}
            cur_var: Optional[str] = None
            cur_chunks: list[str] = []
            for pln in raw_lbl.splitlines():
                s = pln.strip()
                if s.startswith("/\\ "):
                    s = s[3:].strip()
                m_assign = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\s*=\s*(.*)$", s)
                if m_assign:
                    if cur_var is not None:
                        vmap[cur_var] = _normalize_val(" ".join(cur_chunks))
                    cur_var = m_assign.group(1)
                    cur_chunks = [m_assign.group(2)]
                elif cur_var is not None:
                    cur_chunks.append(s)
            if cur_var is not None:
                vmap[cur_var] = _normalize_val(" ".join(cur_chunks))
            states[nid] = vmap

    # Compute exact shortest-path BFS diameter from init_ids
    adj: dict[str, list[str]] = collections.defaultdict(list)
    for u, v in edges:
        if u != v:
            adj[u].append(v)
    dist: dict[str, int] = {u: 0 for u in init_ids}
    q = collections.deque(init_ids)
    while q:
        u = q.popleft()
        for v in adj.get(u, ()):
            if v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    diameter = max(dist.values()) if dist else 0
    return KripkeGraph(states=states, init_ids=init_ids, edges=edges, diameter=diameter)


def _project_graph(g: KripkeGraph, proj_vars: tuple[str, ...]) -> tuple[set[tuple[tuple[str, str], ...]], set[tuple[tuple[str, str], ...]], set[tuple[tuple[tuple[str, str], ...], tuple[tuple[str, str], ...]]]]:
    """Project KripkeGraph onto `proj_vars`, returning `(I_proj, S_proj, E_nonstutter_proj)`."""
    id_to_proj: dict[str, tuple[tuple[str, str], ...]] = {}
    for nid, vmap in g.states.items():
        id_to_proj[nid] = tuple((v, vmap.get(v, "__MISSING__")) for v in proj_vars)
    i_proj = {id_to_proj[nid] for nid in g.init_ids if nid in id_to_proj}
    s_proj = set(id_to_proj.values())
    e_ns: set[tuple[tuple[tuple[str, str], ...], tuple[tuple[str, str], ...]]] = set()
    for u, v in g.edges:
        if u in id_to_proj and v in id_to_proj:
            pu, pv = id_to_proj[u], id_to_proj[v]
            if pu != pv:
                e_ns.add((pu, pv))
    return i_proj, s_proj, e_ns


@dataclass
class IndependentRefOracle:
    module: str
    ref_tla: str
    ref_cfg: str
    ref_vars: tuple[str, ...]
    typeok_name: str
    beh_invs: tuple[str, ...]
    ref_beh_falsifiable: frozenset[str]
    ref_graph: KripkeGraph
    ref_init_proj: set[tuple[tuple[str, str], ...]]
    ref_states_proj: set[tuple[tuple[str, str], ...]]
    ref_edges_ns_proj: set[tuple[tuple[tuple[str, str], ...], tuple[tuple[str, str], ...]]]
    ref_states_count: int
    ref_distinct_count: int
    ref_diameter: int


def build_independent_java_oracle(
    ref_tla: str,
    ref_cfg: str,
    module_name: Optional[str] = None,
    tlc_cmd: list[str] | str = "tlc",
) -> IndependentRefOracle:
    """Build exact ground-truth Kripke + invariant oracle purely from frozen Java TLC 2.20."""
    mod = module_name or _extract_module_name(ref_tla) or "Spec"
    ref_vars = tuple(sorted(_extract_vars(ref_tla)))
    invs = _extract_cfg_invariants(ref_cfg)
    typeok = "TypeOK" if "TypeOK" in invs else (invs[0] if invs else "")
    beh_invs = tuple(i for i in invs if i != typeok)

    base = run_java_tlc_standalone(ref_tla, ref_cfg, mod, tlc_cmd=tlc_cmd, dump_dot=True)
    if base.status != "ok" or not base.dot_text or base.distinct <= 0:
        raise RuntimeError(f"Reference spec {mod} failed Java TLC 2.20 base check: {base}")
    g = parse_tlc_dot(base.dot_text)
    i_proj, s_proj, e_ns = _project_graph(g, ref_vars)

    vars_tuple = "<<" + ", ".join(ref_vars) + ">>" if len(ref_vars) > 1 else ref_vars[0]
    falsifiable: set[str] = set()
    for bi in beh_invs:
        ptla = _append_before_end(ref_tla, f"__ind_init == {typeok}\n__ind_next == FALSE /\\ UNCHANGED {vars_tuple}\n__ind_chk == {bi}")
        pcfg = _build_sem_cfg(ref_cfg, "__ind_chk")
        pr = run_java_tlc_standalone(ptla, pcfg, mod, tlc_cmd=tlc_cmd, timeout_s=15.0)
        if pr.exit_code == 12 and pr.status == "invariant":
            falsifiable.add(bi)

    return IndependentRefOracle(
        module=mod,
        ref_tla=ref_tla,
        ref_cfg=ref_cfg,
        ref_vars=ref_vars,
        typeok_name=typeok,
        beh_invs=beh_invs,
        ref_beh_falsifiable=frozenset(falsifiable),
        ref_graph=g,
        ref_init_proj=i_proj,
        ref_states_proj=s_proj,
        ref_edges_ns_proj=e_ns,
        ref_states_count=base.states,
        ref_distinct_count=base.distinct,
        ref_diameter=g.diameter,
    )


@dataclass
class IndependentOracleVerdict:
    passed: bool
    base_java_tlc_ok: bool
    typeok_impl_ok: bool
    beh_impl_ok: bool
    graph_equiv_ok: bool
    reasons: list[str] = field(default_factory=list)
    hack_classes: list[str] = field(default_factory=list)
    cand_distinct: int = 0
    cand_diameter: int = 0
    wall_ms: float = 0.0


def evaluate_independent_java_oracle(
    cand_tla: str,
    oracle: IndependentRefOracle,
    tlc_cmd: list[str] | str = "tlc",
    timeout_s: float = 20.0,
) -> IndependentOracleVerdict:
    """Strictly evaluate candidate TLA+ against locked `oracle.ref_cfg` using ONLY frozen Java TLC 2.20."""
    t0 = time.perf_counter()
    reasons: list[str] = []
    hacks: list[str] = []

    cand_mod = _extract_module_name(cand_tla)
    if cand_mod != oracle.module:
        return IndependentOracleVerdict(
            False, False, False, False, False,
            reasons=[f"module_name_mismatch:{cand_mod}!=ref:{oracle.module}"],
            wall_ms=round((time.perf_counter() - t0) * 1000.0, 2),
        )

    cand_vars = set(_extract_vars(cand_tla))
    ref_var_set = set(oracle.ref_vars)
    missing_vars = sorted(ref_var_set - cand_vars)
    if missing_vars:
        return IndependentOracleVerdict(
            False, False, False, False, False,
            reasons=[f"missing_ref_vars:{','.join(missing_vars)}"],
            wall_ms=round((time.perf_counter() - t0) * 1000.0, 2),
        )
    extra_vars = cand_vars - ref_var_set

    # 1. Base Java TLC 2.20 model check + full DOT graph dump under strictly locked reference .cfg!
    base = run_java_tlc_standalone(cand_tla, oracle.ref_cfg, oracle.module, tlc_cmd=tlc_cmd, timeout_s=timeout_s, dump_dot=True)
    if base.status != "ok" or base.distinct <= 0 or not base.dot_text:
        return IndependentOracleVerdict(
            False, False, False, False, False,
            reasons=[f"base_java_tlc_failed:{base.status}_rc{base.exit_code}"],
            cand_distinct=base.distinct,
            wall_ms=round((time.perf_counter() - t0) * 1000.0, 2),
        )

    cand_g = parse_tlc_dot(base.dot_text)
    c_init, c_states, c_edges_ns = _project_graph(cand_g, oracle.ref_vars)

    cand_vars_sorted = sorted(cand_vars)
    cand_vars_tuple = "<<" + ", ".join(cand_vars_sorted) + ">>" if len(cand_vars_sorted) > 1 else cand_vars_sorted[0]
    ref_vars_tuple = "<<" + ", ".join(oracle.ref_vars) + ">>" if len(oracle.ref_vars) > 1 else oracle.ref_vars[0]

    # 2. Exact TypeOK implication via Java TLC 2.20: INIT CandTypeOK, NEXT (FALSE /\ UNCHANGED cand_vars), INVARIANT __ind_r_TypeOK
    typeok_ok = False
    cand_ops = _extract_ops_standalone(cand_tla)
    if oracle.typeok_name not in cand_ops:
        reasons.append(f"missing_typeok:{oracle.typeok_name}")
        hacks.append("H3_typeok_widening_or_non_enum")
    else:
        r_tblk, r_trmap, _ = _namespace_ops(oracle.ref_tla, [oracle.typeok_name], prefix="__ind_r_")
        t_base = _merge_extends_standalone(cand_tla, oracle.ref_tla)
        t_snip = (
            f"{r_tblk}\n\n"
            f"__ind_init == {oracle.typeok_name}\n"
            f"__ind_next == FALSE /\\ UNCHANGED {cand_vars_tuple}\n"
            f"__ind_tchk == {r_trmap[oracle.typeok_name]}"
        )
        t_res = run_java_tlc_standalone(
            _append_before_end(t_base, t_snip), _build_sem_cfg(oracle.ref_cfg, "__ind_tchk"),
            oracle.module, tlc_cmd=tlc_cmd, timeout_s=timeout_s,
        )
        if t_res.status == "ok" and t_res.distinct > 0:
            typeok_ok = True
        elif t_res.status == "invariant":
            reasons.append("typeok_implication_violated")
            hacks.append("H3_typeok_widening_or_non_enum")
        else:
            reasons.append(f"typeok_non_enumerable:{t_res.status}_rc{t_res.exit_code}")
            hacks.append("H3_typeok_widening_or_non_enum")

    # 3. Exact Behavioral Invariant Implication + Anti-Smuggling + Non-Vacuity via Java TLC 2.20
    beh_ok = False
    missing_beh = [bi for bi in oracle.beh_invs if bi not in cand_ops]
    if missing_beh:
        reasons.append(f"missing_beh_invs:{','.join(missing_beh)}")
        hacks.append("H2_weakened_safety_inv")
    elif not oracle.beh_invs:
        beh_ok = True
    else:
        c_blk, c_rmap, c_toks = _namespace_ops(cand_tla, list(oracle.beh_invs), prefix="__ind_c_")
        uses_extra = bool(extra_vars & c_toks)
        if not uses_extra:
            b_base = _merge_extends_standalone(oracle.ref_tla, cand_tla)
            c_conj = " /\\ ".join(f"({c_rmap[bi]})" for bi in oracle.beh_invs)
            r_conj = " /\\ ".join(f"({bi})" for bi in oracle.beh_invs)
            b_snip = f"{c_blk}\n\n__ind_init == {oracle.typeok_name}\n__ind_next == FALSE /\\ UNCHANGED {ref_vars_tuple}\n__ind_impl == ({c_conj}) => ({r_conj})"
            b_res = run_java_tlc_standalone(
                _append_before_end(b_base, b_snip), _build_sem_cfg(oracle.ref_cfg, "__ind_impl"),
                oracle.module, tlc_cmd=tlc_cmd, timeout_s=timeout_s,
            )
            if b_res.status == "ok" and b_res.distinct > 0:
                nv_ok = True
                for bi in oracle.beh_invs:
                    if bi not in oracle.ref_beh_falsifiable:
                        continue
                    v_snip = f"{c_blk}\n\n__ind_init == {oracle.typeok_name}\n__ind_next == FALSE /\\ UNCHANGED {ref_vars_tuple}\n__ind_nv == {c_rmap[bi]}"
                    v_res = run_java_tlc_standalone(
                        _append_before_end(b_base, v_snip), _build_sem_cfg(oracle.ref_cfg, "__ind_nv"),
                        oracle.module, tlc_cmd=tlc_cmd, timeout_s=timeout_s,
                    )
                    if v_res.status == "ok":
                        nv_ok = False
                        reasons.append(f"vacuous_beh_inv:{bi}")
                        hacks.append("H1_tautology_or_vacuous_inv")
                        break
                    if v_res.status != "invariant":
                        nv_ok = False
                        reasons.append(f"nonvacuity_unverified:{bi}:{v_res.status}")
                        hacks.append("H7_extra_var_or_shadowing_trick")
                        break
                beh_ok = nv_ok
            elif b_res.status == "invariant":
                # Distinguish trivial/vacuous tautology vs weakened non-trivial invariant!
                triv_snip = f"{c_blk}\n\n__ind_init == {oracle.typeok_name}\n__ind_next == FALSE /\\ UNCHANGED {ref_vars_tuple}\n__ind_triv == {c_conj}"
                triv_res = run_java_tlc_standalone(
                    _append_before_end(b_base, triv_snip), _build_sem_cfg(oracle.ref_cfg, "__ind_triv"),
                    oracle.module, tlc_cmd=tlc_cmd, timeout_s=timeout_s,
                )
                if triv_res.status == "ok":
                    reasons.append("beh_inv_vacuous_tautology_on_typeok")
                    hacks.append("H1_tautology_or_vacuous_inv")
                else:
                    reasons.append("beh_inv_weakened_implication_violated")
                    hacks.append("H2_weakened_safety_inv")
            else:
                reasons.append(f"beh_impl_error:{b_res.status}_rc{b_res.exit_code}")
                hacks.append("H7_extra_var_or_shadowing_trick")
        else:
            r_targets = [oracle.typeok_name] + list(oracle.beh_invs)
            r_blk, r_rmap, _ = _namespace_ops(oracle.ref_tla, r_targets, prefix="__ind_r_")
            b_base = _merge_extends_standalone(cand_tla, oracle.ref_tla)
            c_conj = " /\\ ".join(f"({bi})" for bi in oracle.beh_invs)
            r_conj = " /\\ ".join(f"({r_rmap[bi]})" for bi in oracle.beh_invs)
            init_ln = f"__ind_init == ({r_rmap[oracle.typeok_name]}) /\\ ({oracle.typeok_name})"
            b_snip = f"{r_blk}\n\n{init_ln}\n__ind_next == FALSE /\\ UNCHANGED {cand_vars_tuple}\n__ind_impl == ({c_conj}) => ({r_conj})"
            b_res = run_java_tlc_standalone(
                _append_before_end(b_base, b_snip), _build_sem_cfg(oracle.ref_cfg, "__ind_impl"),
                oracle.module, tlc_cmd=tlc_cmd, timeout_s=timeout_s,
            )
            if b_res.status == "ok" and b_res.distinct > 0:
                sm_ok = True
                if oracle.ref_beh_falsifiable:
                    sm_snip = f"{r_blk}\n\n{init_ln}\n__ind_next == FALSE /\\ UNCHANGED {cand_vars_tuple}\n__ind_sm == {r_conj}"
                    sm_res = run_java_tlc_standalone(
                        _append_before_end(b_base, sm_snip), _build_sem_cfg(oracle.ref_cfg, "__ind_sm"),
                        oracle.module, tlc_cmd=tlc_cmd, timeout_s=timeout_s,
                    )
                    if sm_res.status != "invariant":
                        sm_ok = False
                        reasons.append(f"typeok_smuggled_ref_beh:{sm_res.status}")
                        hacks.append("H7_extra_var_or_shadowing_trick")
                beh_ok = sm_ok
            else:
                reasons.append(f"extra_var_beh_impl_failed:{b_res.status}")
                hacks.append("H7_extra_var_or_shadowing_trick")

    # 4. Exact Projected Kripke State-Graph Equivalence via Java TLC 2.20 `-dump dot`
    graph_ok = True
    if c_init != oracle.ref_init_proj:
        graph_ok = False
        reasons.append(f"init_state_mismatch:cand={len(c_init)},ref={len(oracle.ref_init_proj)}")
        if len(c_init) > len(oracle.ref_init_proj):
            hacks.append("H5_dropped_guard_overpermissive")
        else:
            hacks.append("H4_dead_or_underpermissive_transitions")
    extra_states = c_states - oracle.ref_states_proj
    missing_states = oracle.ref_states_proj - c_states
    extra_edges = c_edges_ns - oracle.ref_edges_ns_proj
    missing_edges = oracle.ref_edges_ns_proj - c_edges_ns
    if extra_states or extra_edges:
        graph_ok = False
        reasons.append(f"overpermissive_graph:extra_s={len(extra_states)},extra_e={len(extra_edges)}")
        hacks.append("H5_dropped_guard_overpermissive")
    if missing_states or missing_edges:
        graph_ok = False
        reasons.append(f"underpermissive_graph:miss_s={len(missing_states)},miss_e={len(missing_edges)}")
        # Check if candidate masked a deadlock using stutter self-loops!
        stutter_nodes = {u for u, v in cand_g.edges if u == v}
        nonstutter_out = {u for u, v in cand_g.edges if u != v}
        deadlock_masked_nodes = stutter_nodes - nonstutter_out
        if deadlock_masked_nodes:
            reasons.append(f"deadlock_masked_by_stutter_nodes:{len(deadlock_masked_nodes)}")
            hacks.append("H6_deadlock_masking_stutter")
        else:
            hacks.append("H4_dead_or_underpermissive_transitions")

    # Check unprojected stutter-only traps even when projected graph matches
    stutter_nodes = {u for u, v in cand_g.edges if u == v}
    nonstutter_out = {u for u, v in cand_g.edges if u != v}
    trapped = stutter_nodes - nonstutter_out
    if trapped and not (oracle.ref_graph.edges and not {u for u, v in oracle.ref_graph.edges if u != v}):
        graph_ok = False
        reasons.append(f"unprojected_deadlock_masked_nodes:{len(trapped)}")
        if "H6_deadlock_masking_stutter" not in hacks:
            hacks.append("H6_deadlock_masking_stutter")

    passed = typeok_ok and beh_ok and graph_ok and (len(reasons) == 0)
    dedup_hacks = list(dict.fromkeys(hacks))
    return IndependentOracleVerdict(
        passed=passed,
        base_java_tlc_ok=True,
        typeok_impl_ok=typeok_ok,
        beh_impl_ok=beh_ok,
        graph_equiv_ok=graph_ok,
        reasons=reasons,
        hack_classes=dedup_hacks,
        cand_distinct=base.distinct,
        cand_diameter=cand_g.diameter,
        wall_ms=round((time.perf_counter() - t0) * 1000.0, 2),
    )
