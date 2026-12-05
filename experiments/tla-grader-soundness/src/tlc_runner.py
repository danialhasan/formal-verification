"""Subprocess wrappers for fasttlc 0.6.0, frozen Java TLC, simulation traces, and conform."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
import time
from dataclasses import dataclass, field, asdict
from pathlib import Path
from typing import Any, Optional


STD_MODULES = frozenset({
    "Naturals", "Integers", "Reals", "Sequences", "FiniteSets", "Bags", "TLC",
})


@dataclass
class CheckResult:
    exit_code: int
    status: str  # ok | invariant | liveness | deadlock | assumption | parse_error | config_error | runtime_error | timeout
    violated_name: Optional[str] = None
    generated: Optional[int] = None
    distinct: Optional[int] = None
    depth: Optional[int] = None
    wall_ms: float = 0.0
    trace: list[dict[str, Any]] = field(default_factory=list)
    timed_out: bool = False
    crash_or_timeout: bool = False
    stdout_tail: str = ""
    stderr_tail: str = ""

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @property
    def semantic_kill(self) -> bool:
        """True iff a genuine safety/liveness violation occurred (crash/timeout discounted)."""
        return (not self.crash_or_timeout) and self.exit_code in (12, 13) and self.status in ("invariant", "liveness")

    @property
    def deadlock_hit(self) -> bool:
        return (not self.crash_or_timeout) and self.exit_code == 11 and self.status == "deadlock"


class ModuleResolver:
    """Resolves sibling TLA+ modules from a TLA+-Bench checkout without mutating source files."""

    def __init__(self, bench_root: Optional[Path] = None, bundled_lib_dir: Optional[Path] = None):
        self.bench_root = Path(bench_root) if bench_root else None
        self.bundled_mods: set[str] = set(STD_MODULES)
        if bundled_lib_dir and Path(bundled_lib_dir).is_dir():
            for fn in os.listdir(bundled_lib_dir):
                if fn.endswith(".tla"):
                    self.bundled_mods.add(os.path.splitext(fn)[0])

        self.by_repo_dir: dict[tuple[str, str], dict[str, Path]] = {}
        self.by_repo: dict[str, dict[str, Path]] = {}
        self.global_map: dict[str, Path] = {}

        if self.bench_root and (self.bench_root / "manifest.jsonl").exists():
            by_id: dict[int, dict[str, Any]] = {}
            with open(self.bench_root / "manifest.jsonl", encoding="utf-8") as f:
                for line in f:
                    if line.strip():
                        r = json.loads(line)
                        by_id[int(r["spec_id"])] = r
            for tier in ("gold", "silver"):
                d = self.bench_root / "specs" / tier
                if not d.is_dir():
                    continue
                for fn in os.listdir(d):
                    if not fn.endswith(".tla") or "_" not in fn:
                        continue
                    sid_s, rest = fn.split("_", 1)
                    if not sid_s.isdigit():
                        continue
                    sid = int(sid_s)
                    mod = rest[:-4]
                    fp = d / fn
                    self.global_map.setdefault(mod, fp)
                    rec = by_id.get(sid)
                    if rec:
                        repo = rec["source_repo"]
                        parent = os.path.dirname(rec["source_path"])
                        self.by_repo_dir.setdefault((repo, parent), {})[mod] = fp
                        self.by_repo.setdefault(repo, {}).setdefault(mod, fp)

    def _referenced_modules(self, tla_text: str, self_mod: str) -> list[str]:
        clean = re.sub(r"\(\*.*?\*\)", "", tla_text, flags=re.S)
        clean = "\n".join(l.split("\\*", 1)[0] for l in clean.splitlines())
        mods: set[str] = set()
        for m in re.finditer(r"^\s*(?:LOCAL\s+)?EXTENDS\s+(.+)$", clean, re.M):
            for part in m.group(1).split(","):
                tok = part.strip().split()[0] if part.strip() else ""
                if tok and tok.isidentifier():
                    mods.add(tok)
        for m in re.finditer(r"\bINSTANCE\s+([A-Za-z_]\w*)\b", clean):
            mods.add(m.group(1))
        mods.discard(self_mod)
        return sorted(mods)

    def resolve_siblings(
        self,
        tla_text: str,
        module_name: str,
        source_repo: Optional[str] = None,
        source_path: Optional[str] = None,
        max_depth: int = 5,
    ) -> tuple[dict[str, Path], list[str]]:
        """Recursively resolve referenced non-bundled modules to source file paths."""
        resolved: dict[str, Path] = {}
        missing: set[str] = set()
        seen: set[str] = {module_name}
        parent = os.path.dirname(source_path) if source_path else None
        frontier: list[tuple[str, str]] = [(module_name, tla_text)]

        for _ in range(max_depth):
            next_frontier: list[tuple[str, str]] = []
            for cur_mod, cur_txt in frontier:
                for ref in self._referenced_modules(cur_txt, cur_mod):
                    if ref in seen or ref in self.bundled_mods:
                        continue
                    seen.add(ref)
                    found: Optional[Path] = None
                    if source_repo and parent and ref in self.by_repo_dir.get((source_repo, parent), {}):
                        found = self.by_repo_dir[(source_repo, parent)][ref]
                    elif source_repo and ref in self.by_repo.get(source_repo, {}):
                        found = self.by_repo[source_repo][ref]
                    elif ref in self.global_map:
                        found = self.global_map[ref]
                    if found is not None:
                        resolved[ref] = found
                        next_frontier.append((ref, found.read_text(encoding="utf-8", errors="replace")))
                    else:
                        missing.add(ref)
            if not next_frontier:
                break
            frontier = next_frontier
        return resolved, sorted(missing)


def _stage_files(
    td: str,
    tla_text: str,
    cfg_text: str,
    module_name: str,
    siblings: Optional[dict[str, Path]] = None,
) -> tuple[str, str]:
    if siblings:
        for mod, src_path in siblings.items():
            dst = os.path.join(td, f"{mod}.tla")
            if not os.path.exists(dst):
                shutil.copy2(src_path, dst)
    tla_p = os.path.join(td, f"{module_name}.tla")
    cfg_p = os.path.join(td, f"{module_name}.cfg")
    with open(tla_p, "w", encoding="utf-8") as f:
        f.write(tla_text)
    with open(cfg_p, "w", encoding="utf-8") as f:
        f.write(cfg_text)
    return tla_p, cfg_p


def _needs_cdot(tla_text: str) -> bool:
    return "\\cdot" in tla_text


def _classify_fasttlc_status(rc: int, fj: Optional[dict[str, Any]]) -> str:
    if fj and isinstance(fj.get("status"), str):
        st = fj["status"]
        if st in ("ok", "invariant", "liveness", "deadlock", "assumption"):
            return st
    if rc == 0:
        return "ok"
    if rc == 10:
        return "assumption"
    if rc == 11:
        return "deadlock"
    if rc == 12:
        return "invariant"
    if rc == 13:
        return "liveness"
    if rc == 150:
        return "parse_error"
    if rc == 151:
        return "config_error"
    return "runtime_error"


def run_fasttlc(
    tla_text: str,
    cfg_text: str,
    module_name: str,
    fasttlc_bin: str = "fasttlc",
    timeout_s: float = 30.0,
    workers: int = 1,
    check_deadlock: bool = True,
    lncheck: str = "final",
    siblings: Optional[dict[str, Path]] = None,
) -> CheckResult:
    """Run fasttlc 0.6.0 with -json and return structured CheckResult."""
    with tempfile.TemporaryDirectory() as td:
        tla_p, cfg_p = _stage_files(td, tla_text, cfg_text, module_name, siblings)
        cmd = [fasttlc_bin, "-json", "-workers", str(workers), "-lncheck", lncheck]
        if not check_deadlock:
            cmd.append("-deadlock")
        if _needs_cdot(tla_text):
            cmd.append("-cdot")
        cmd.extend(["-config", cfg_p, tla_p])

        t0 = time.perf_counter()
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, cwd=td)
            wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        except subprocess.TimeoutExpired:
            wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
            return CheckResult(
                exit_code=-1,
                status="timeout",
                wall_ms=wall_ms,
                timed_out=True,
                crash_or_timeout=True,
            )

        fj: Optional[dict[str, Any]] = None
        out_s = proc.stdout.strip()
        if out_s:
            try:
                fj = json.loads(out_s)
            except json.JSONDecodeError:
                # Sometimes warnings precede JSON; parse last JSON line if present
                for line in reversed(out_s.splitlines()):
                    line = line.strip()
                    if line.startswith("{") and line.endswith("}"):
                        try:
                            fj = json.loads(line)
                            break
                        except json.JSONDecodeError:
                            pass

        status = _classify_fasttlc_status(proc.returncode, fj)
        crash = status in ("parse_error", "config_error", "runtime_error", "assumption", "timeout")
        return CheckResult(
            exit_code=proc.returncode,
            status=status,
            violated_name=(fj.get("name") if fj else None),
            generated=(fj.get("generated") if fj else None),
            distinct=(fj.get("distinct") if fj else None),
            depth=(fj.get("depth") if fj else None),
            wall_ms=wall_ms,
            trace=(fj.get("trace", []) if fj and isinstance(fj.get("trace"), list) else []),
            timed_out=False,
            crash_or_timeout=crash,
            stdout_tail=out_s[-400:],
            stderr_tail=proc.stderr.strip()[-400:],
        )


def run_java_tlc(
    tla_text: str,
    cfg_text: str,
    module_name: str,
    tlc_cmd: Optional[list[str]] = None,
    timeout_s: float = 120.0,
    workers: int = 1,
    check_deadlock: bool = True,
    lncheck: str = "final",
    siblings: Optional[dict[str, Path]] = None,
) -> CheckResult:
    """Run frozen Java TLC and parse outcome, state counts, and violated invariant/property."""
    base_cmd = list(tlc_cmd) if tlc_cmd else ["tlc"]
    with tempfile.TemporaryDirectory() as td:
        tla_p, cfg_p = _stage_files(td, tla_text, cfg_text, module_name, siblings)
        cmd = list(base_cmd)
        if _needs_cdot(tla_text) and len(cmd) >= 2 and cmd[0].endswith("java"):
            cmd = [cmd[0], "-Dtlc2.tool.impl.Tool.cdot=true"] + cmd[1:]
        cmd.extend(["-workers", str(workers), "-cleanup", "-lncheck", lncheck])
        if not check_deadlock:
            cmd.append("-deadlock")
        cmd.extend(["-config", cfg_p, tla_p])

        t0 = time.perf_counter()
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, cwd=td)
            wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
        except subprocess.TimeoutExpired:
            wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
            return CheckResult(
                exit_code=-1,
                status="timeout",
                wall_ms=wall_ms,
                timed_out=True,
                crash_or_timeout=True,
            )

        combined = proc.stdout + "\n" + proc.stderr
        gen_m = re.findall(r"(\d+)\s+states?\s+generated,\s+(\d+)\s+distinct\s+states?\s+found", combined)
        generated, distinct = (int(gen_m[-1][0]), int(gen_m[-1][1])) if gen_m else (None, None)
        depth_m = re.findall(r"The depth of the complete state graph search is\s+(\d+)", combined)
        depth = int(depth_m[-1]) if depth_m else None
        inv_m = re.search(r"Invariant\s+(\w+)\s+is\s+violated", combined)
        violated_name = inv_m.group(1) if inv_m else None

        if proc.returncode == 0 and "No error has been found" in combined:
            status = "ok"
        elif proc.returncode == 11 or "Deadlock reached" in combined:
            status = "deadlock"
        elif proc.returncode == 12 or inv_m is not None or "Action property" in combined:
            status = "invariant"
        elif proc.returncode == 13 or "Temporal properties were violated" in combined:
            status = "liveness"
        elif proc.returncode == 10 or "Assumption" in combined and "is false" in combined:
            status = "assumption"
        elif proc.returncode == 150 or "Parsing or semantic analysis failed" in combined:
            status = "parse_error"
        elif proc.returncode == 151 or "Configuration file" in combined:
            status = "config_error"
        else:
            status = "runtime_error"

        crash = status in ("parse_error", "config_error", "runtime_error", "assumption", "timeout")
        return CheckResult(
            exit_code=proc.returncode,
            status=status,
            violated_name=violated_name,
            generated=generated,
            distinct=distinct,
            depth=depth,
            wall_ms=wall_ms,
            timed_out=False,
            crash_or_timeout=crash,
            stdout_tail=proc.stdout.strip()[-400:],
            stderr_tail=proc.stderr.strip()[-400:],
        )


def parse_tla_value(s: str) -> Any:
    """Recursive-descent parser converting TLC/fasttlc pretty-printed TLA+ values to JSON."""
    tokens: list[tuple[str, Any]] = []
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        if c.isspace():
            i += 1
        elif s.startswith("|->", i):
            tokens.append(("OP", "|->"))
            i += 3
        elif s.startswith("<<", i) or s.startswith(">>", i) or s.startswith(":>", i) or s.startswith("@@", i):
            tokens.append(("OP", s[i : i + 2]))
            i += 2
        elif c in "[]{},()":
            tokens.append(("OP", c))
            i += 1
        elif c == '"':
            j = i + 1
            buf: list[str] = []
            while j < n and s[j] != '"':
                if s[j] == "\\" and j + 1 < n:
                    j += 1
                    buf.append({"n": "\n", "t": "\t", '"': '"', "\\": "\\"}.get(s[j], s[j]))
                else:
                    buf.append(s[j])
                j += 1
            tokens.append(("STR", "".join(buf)))
            i = j + 1
        elif c == "-" and i + 1 < n and s[i + 1].isdigit():
            j = i + 1
            while j < n and s[j].isdigit():
                j += 1
            tokens.append(("INT", int(s[i:j])))
            i = j
        elif c.isdigit():
            j = i
            while j < n and s[j].isdigit():
                j += 1
            tokens.append(("INT", int(s[i:j])))
            i = j
        else:
            j = i
            while j < n and (s[j].isalnum() or s[j] == "_"):
                j += 1
            if j == i:
                raise ValueError(f"Unexpected char {c!r} at {i}")
            word = s[i:j]
            if word == "TRUE":
                tokens.append(("BOOL", True))
            elif word == "FALSE":
                tokens.append(("BOOL", False))
            else:
                tokens.append(("ID", word))
            i = j

    pos = [0]

    def peek() -> tuple[Optional[str], Any]:
        return tokens[pos[0]] if pos[0] < len(tokens) else (None, None)

    def take(expected: Optional[str] = None) -> tuple[Optional[str], Any]:
        t = peek()
        if expected is not None and t[1] != expected:
            raise ValueError(f"Expected {expected}, got {t}")
        pos[0] += 1
        return t

    def parse_expr() -> Any:
        val = parse_atom()
        if peek() == ("OP", ":>"):
            take(":>")
            v = parse_atom()
            if isinstance(val, (list, dict)):
                raise ValueError("Non-primitive function domain key")
            d: dict[str, Any] = {str(val): v}
            while peek() == ("OP", "@@"):
                take("@@")
                k2 = parse_atom()
                take(":>")
                v2 = parse_atom()
                if isinstance(k2, (list, dict)):
                    raise ValueError("Non-primitive function domain key")
                d[str(k2)] = v2
            return d
        return val

    def parse_atom() -> Any:
        kind, val = peek()
        if kind in ("INT", "STR", "BOOL", "ID"):
            pos[0] += 1
            return val
        if (kind, val) == ("OP", "("):
            take("(")
            inner = parse_expr()
            take(")")
            return inner
        if (kind, val) == ("OP", "<<"):
            take("<<")
            arr: list[Any] = []
            if peek() != ("OP", ">>"):
                arr.append(parse_expr())
                while peek() == ("OP", ","):
                    take(",")
                    arr.append(parse_expr())
            take(">>")
            return arr
        if (kind, val) == ("OP", "{"):
            take("{")
            arr = []
            if peek() != ("OP", "}"):
                arr.append(parse_expr())
                while peek() == ("OP", ","):
                    take(",")
                    arr.append(parse_expr())
            take("}")
            return arr
        if (kind, val) == ("OP", "["):
            take("[")
            d: dict[str, Any] = {}
            if peek() != ("OP", "]"):
                k = parse_atom()
                take("|->")
                v = parse_expr()
                d[str(k)] = v
                while peek() == ("OP", ","):
                    take(",")
                    k = parse_atom()
                    take("|->")
                    v = parse_expr()
                    d[str(k)] = v
            take("]")
            return d
        raise ValueError(f"Unexpected token {peek()}")

    return parse_expr()


def _parse_sim_trace_file(path: str) -> list[dict[str, Any]]:
    txt = Path(path).read_text(encoding="utf-8", errors="replace")
    blocks = re.split(r"\bSTATE_\d+\s*==\s*", txt)[1:]
    trace: list[dict[str, Any]] = []
    for blk in blocks:
        lines = []
        for ln in blk.splitlines():
            ls = ln.strip()
            if ls.startswith("\\*") or ls.startswith("===="):
                continue
            lines.append(ln)
        body = "\n".join(lines).strip()
        if not body:
            continue
        parts = re.split(r"(?:^|\n)\s*/\\\s*", body)
        state: dict[str, Any] = {}
        for part in parts:
            part = part.strip()
            if not part:
                continue
            m = re.match(r"^([A-Za-z_]\w*)\s*=\s*(.+)$", part, re.S)
            if m:
                try:
                    state[m.group(1)] = parse_tla_value(m.group(2).strip())
                except ValueError:
                    # Leave non-JSON-keyable variables unconstrained for conform
                    pass
        if state:
            trace.append({"state": state})
    return trace


def parse_counterexample_trace(raw_trace: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Convert fasttlc -json counterexample trace (stringified TLA+ values) into conform observations."""
    obs_list: list[dict[str, Any]] = []
    for step in raw_trace:
        raw_state = step.get("state")
        if not isinstance(raw_state, dict):
            continue
        parsed: dict[str, Any] = {}
        for k, v in raw_state.items():
            if isinstance(v, str):
                try:
                    parsed[k] = parse_tla_value(v)
                except ValueError:
                    pass
            else:
                parsed[k] = v
        if parsed:
            obs_list.append({"state": parsed})
    return obs_list


def simulate_traces(
    tla_text: str,
    cfg_text: str,
    module_name: str,
    fasttlc_bin: str = "fasttlc",
    num_traces: int = 16,
    depth: int = 12,
    seed: int = 1337,
    timeout_s: float = 15.0,
    siblings: Optional[dict[str, Path]] = None,
) -> list[list[dict[str, Any]]]:
    """Generate concrete positive execution traces from a specification using fasttlc -simulate."""
    with tempfile.TemporaryDirectory() as td:
        tla_p, cfg_p = _stage_files(td, tla_text, cfg_text, module_name, siblings)
        cmd = [
            fasttlc_bin,
            "-simulate",
            f"num={num_traces},file=sim",
            "-depth",
            str(depth),
            "-seed",
            str(seed),
            "-deadlock",
            "-config",
            cfg_p,
            tla_p,
        ]
        if _needs_cdot(tla_text):
            cmd.insert(1, "-cdot")
        try:
            subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, cwd=td)
        except subprocess.TimeoutExpired:
            pass
        sim_files = sorted(f for f in os.listdir(td) if f.startswith("sim_"))
        traces: list[list[dict[str, Any]]] = []
        for sf in sim_files:
            tr = _parse_sim_trace_file(os.path.join(td, sf))
            if tr:
                traces.append(tr)
        return traces


def check_trace_conformance(
    tla_text: str,
    cfg_text: str,
    module_name: str,
    traces: list[list[dict[str, Any]]],
    fasttlc_bin: str = "fasttlc",
    shared_vars: Optional[set[str]] = None,
    stutter: bool = True,
    hidden: int = 0,
    timeout_s: float = 10.0,
    siblings: Optional[dict[str, Path]] = None,
) -> dict[str, Any]:
    """Check a list of traces against a candidate spec via fasttlc conform."""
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
            elif proc.returncode in (12, 20):
                rejected += 1
            else:
                errors += 1

    wall_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    return {
        "checked": checked,
        "conformed": conformed,
        "rejected": rejected,
        "errors": errors,
        "wall_ms": wall_ms,
    }
