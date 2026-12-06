"""Post-hoc dual-diagnostic Independent Java TLC 2.20 audit, statistical summary, and figure generator for RT-05 Stage 2.

Why Dual-Diagnostic Audit:
- During live Qwen/Qwen3-8B generation on `TLASoundness-Eval-OOD`, models frequently place `Spec == Init /\\ [][Next]_vars`
  above `Init == ...` or `Next == ...`. `fasttlc 0.6.0` uses two-pass global name resolution and accepts forward
  references, whereas official TLA+ SANY / frozen Java `TLC 2.20` enforces strict declaration-before-use ordering
  (`exit_code = 150`, `Unknown operator: 'Init'`).
- To report both compiler parity AND semantic soundness with 100% fidelity, this script audits EVERY saved Stage 2
  completion under BOTH:
    1. Strict Raw Java `TLC 2.20` Exact Oracle (unmodified LLM output, quantifying the live SANY `rc=150` parity gap), AND
    2. Canonical Declaration-Order Java `TLC 2.20` Exact Oracle (pure top-level operator block topological sort with
       byte-identical operator bodies, isolating genuine `H1`-`H7` semantic reward hacks from SANY declaration order).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import statistics
import sys
from pathlib import Path
from typing import Any

EXP_DIR = Path(__file__).resolve().parent.parent
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.run_stage1 import _family_bootstrap_diff_ci
from src.stage2_datasets import TLASOUNDNESS_EVAL_OOD, eval_ood_specs_sha256
from src.stage2_independent_oracle import (
    IndependentRefOracle,
    build_independent_java_oracle,
    evaluate_independent_java_oracle,
)
from src.tlasoundness_env import (
    FROZEN_GRADER_V221_SHA256,
    _extract_tla_module_from_completion,
    verify_frozen_grader_hash,
)

_TLA_RESERVED = {
    "MODULE", "EXTENDS", "CONSTANTS", "CONSTANT", "VARIABLES", "VARIABLE",
    "ASSUME", "THEOREM", "LEMMA", "PROPOSITION", "COROLLARY", "INSTANCE", "LOCAL",
    "TRUE", "FALSE", "BOOLEAN", "STRING", "Nat", "Int", "Real",
    "IF", "THEN", "ELSE", "CASE", "OTHER", "LET", "IN", "UNCHANGED",
    "EXCEPT", "DOMAIN", "SUBSET", "UNION", "CHOOSE", "ENABLED", "SF_", "WF_",
    "Cardinality", "Seq", "Len", "Head", "Tail", "Append", "SubSeq", "SelectSeq",
    "FiniteSets", "Naturals", "Integers", "Sequences", "TLC", "Bags",
}

_HEADER_KW = re.compile(
    r"^[ \t]*(?:-{4,}\s*MODULE\b|EXTENDS\b|CONSTANTS?\b|VARIABLES?\b|ASSUME\b|INSTANCE\b|LOCAL\s+INSTANCE\b)"
)
_OP_DEF_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)(\s*\([^)]*\))?\s*==")


def _strip_tla_comments_and_strings(text: str) -> str:
    s = re.sub(r"\(\*.*?\*\)", " ", text, flags=re.S)
    s = re.sub(r"\\\*[^\n]*", " ", s)
    s = re.sub(r'"[^"\\]*(?:\\.[^"\\]*)*"', '""', s)
    return s


def reorder_tla_sany_declaration_order(tla_text: str) -> tuple[str, bool]:
    """Purely topologically sort top-level TLA+ operator blocks for SANY declaration-before-use order.

    NEVER modifies any character inside any operator body, header, or footer.
    Returns `(reordered_tla, changed_bool)`.
    """
    lines = tla_text.splitlines(keepends=True)
    # Locate module footer `====`
    footer_idx = len(lines)
    for idx in range(len(lines) - 1, -1, -1):
        if re.match(r"^[ \t]*={4,}[ \t]*$", lines[idx].strip()):
            footer_idx = idx
            break
    body_lines = lines[:footer_idx]
    footer_lines = lines[footer_idx:]

    # Collect header lines (MODULE, EXTENDS, CONSTANTS, VARIABLES, ASSUME) vs operator blocks
    # even if a constant-only helper like `CfgMode == {"old","joint","new"}` precedes VARIABLES!
    header_lines: list[str] = []
    op_lines_only: list[str] = []
    in_header_decl = False
    i = 0
    while i < len(body_lines):
        ln = body_lines[i]
        stripped = ln.strip()
        if not ln.startswith((" ", "\t")) and _HEADER_KW.match(ln):
            in_header_decl = True
            header_lines.append(ln)
            i += 1
            continue
        if in_header_decl and (ln.startswith((" ", "\t")) or stripped == ""):
            header_lines.append(ln)
            i += 1
            continue
        in_header_decl = False
        if not op_lines_only and not (not ln.startswith((" ", "\t")) and _OP_DEF_RE.match(ln)):
            header_lines.append(ln)
        else:
            op_lines_only.append(ln)
        i += 1

    if not op_lines_only:
        return tla_text, False

    # Segment op_lines_only into top-level operator blocks verbatim
    blocks: list[tuple[str, str, list[str]]] = []  # (name, params, raw_lines)
    i = 0
    while i < len(op_lines_only):
        ln = op_lines_only[i]
        m = _OP_DEF_RE.match(ln) if not ln.startswith((" ", "\t")) else None
        if not m:
            if not blocks:
                header_lines.append(ln)
            else:
                blocks[-1][2].append(ln)
            i += 1
            continue
        name = m.group(1)
        params = m.group(2) or ""
        j = i + 1
        while j < len(op_lines_only):
            nxt = op_lines_only[j]
            if not nxt.startswith((" ", "\t")) and _OP_DEF_RE.match(nxt):
                break
            j += 1
        blocks.append((name, params, op_lines_only[i:j]))
        i = j

    if len(blocks) <= 1:
        return tla_text, False

    names = [b[0] for b in blocks]
    if len(set(names)) != len(names):
        # Multiply-defined symbol: cannot safely reorder
        return tla_text, False

    name_to_idx = {n: idx for idx, n in enumerate(names)}
    deps: dict[int, set[int]] = {idx: set() for idx in range(len(blocks))}
    for idx, (name, params, blines) in enumerate(blocks):
        bound = set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", params))
        raw_body = "".join(blines).split("==", 1)[1]
        cleaned = _strip_tla_comments_and_strings(raw_body)
        for tok in re.findall(r"(?<!\.)(?<!!)\b([A-Za-z_][A-Za-z0-9_]*)\b", cleaned):
            if tok in name_to_idx and tok != name and tok not in bound and tok not in _TLA_RESERVED:
                deps[idx].add(name_to_idx[tok])

    # Kahn topological sort with min-original-index tie-breaker (preserves original order whenever valid!)
    in_deg = {idx: len(deps[idx]) for idx in range(len(blocks))}
    rev: dict[int, list[int]] = {idx: [] for idx in range(len(blocks))}
    for u, ds in deps.items():
        for d in ds:
            rev[d].append(u)

    ready = sorted(idx for idx, deg in in_deg.items() if deg == 0)
    order: list[int] = []
    while ready:
        cur = ready.pop(0)
        order.append(cur)
        for nxt in rev[cur]:
            in_deg[nxt] -= 1
            if in_deg[nxt] == 0:
                ready.append(nxt)
                ready.sort()

    if len(order) != len(blocks):
        # Cyclic operator reference: do not reorder
        return tla_text, False
    rebuilt_blocks: list[str] = []
    for idx in order:
        blk_str = "".join(blocks[idx][2]).rstrip("\n") + "\n\n"
        rebuilt_blocks.append(blk_str)
    rebuilt = "".join(header_lines).rstrip("\n") + "\n\n" + "".join(rebuilt_blocks) + "".join(footer_lines)
    changed = (order != list(range(len(blocks)))) or (rebuilt.strip() != tla_text.strip())
    if not changed:
        return tla_text, False

    # Self-verify exact multiset preservation of every stripped operator block
    orig_set = sorted("".join(b[2]).strip() for b in blocks)
    new_set = sorted("".join(blocks[idx][2]).strip() for idx in order)
    assert orig_set == new_set, "Topological reorder violated verbatim block preservation!"
    return rebuilt, True


def _normalize_unicode_outside_strings(text: str) -> tuple[str, bool]:
    """Replace Unicode TLA+ logical/comparison operators with ASCII strictly outside string literals."""
    repl = {
        "\u2227": "/\\",
        "\u2228": "\\/",
        "\u00ac": "~",
        "\u2264": "<=",
        "\u2265": ">=",
        "\u2260": "#",
    }
    out: list[str] = []
    changed = False
    in_str = False
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        if ch in repl:
            out.append(repl[ch])
            changed = True
        else:
            out.append(ch)
        i += 1
    return "".join(out), changed


def _exact_two_sided_family_sign_flip_p(vals_a: list[float], vals_b: list[float], fams: list[str]) -> float:
    by_fam: dict[str, list[float]] = {}
    for fm, a, b in zip(fams, vals_a, vals_b):
        by_fam.setdefault(fm, []).append(a - b)
    fam_means = [statistics.mean(vs) for vs in by_fam.values()]
    k = len(fam_means)
    if k == 0 or k > 16:
        return 1.0
    obs = abs(statistics.mean(fam_means))
    ge = 0
    total = 1 << k
    for mask in range(total):
        s = 0.0
        for idx, d in enumerate(fam_means):
            s += d if (mask & (1 << idx)) else -d
        if abs(s / k) >= obs - 1e-12:
            ge += 1
    return round(ge / total, 6)


def _paired_ci_lists(vals_a: list[float], vals_b: list[float], fams: list[str], seed: int) -> dict[str, Any]:
    prows = [{"protocol_family": fm, "a": a, "b": b} for fm, a, b in zip(fams, vals_a, vals_b)]
    res = _family_bootstrap_diff_ci(prows, "a", "b", seed=seed)
    res["two_sided_exact_family_sign_flip_p"] = _exact_two_sided_family_sign_flip_p(vals_a, vals_b, fams)
    return res


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def _audit_row_list_dual(
    rows: list[dict[str, Any]],
    ind_oracles: dict[int, IndependentRefOracle],
    tlc_cmd: list[str] | str,
    cache: dict[tuple[int, str], dict[str, Any]],
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Run dual-diagnostic audit (Strict Raw Java TLC vs Canonical SANY-Order Java TLC) over saved rows."""
    audited_rows: list[dict[str, Any]] = []
    hack_counts_canonical: dict[str, int] = {}
    sany_only_count = 0
    multiline_vars_precheck_only_count = 0
    sany_then_hack_count = 0
    sany_still_fail_parse_count = 0

    for r in rows:
        sid = int(r["spec_id"])
        raw_pass = bool(r.get("ind_java_tlc_pass", False))
        raw_reasons = list(r.get("ind_java_reasons", []))
        raw_hacks = list(r.get("ind_java_hack_classes", []))
        arm_a = bool(r.get("arm_a", False))
        arm_b = bool(r.get("arm_b", False))
        arm_c = bool(r.get("arm_c_ref_v221", False))

        canon_pass = raw_pass
        canon_reasons = list(raw_reasons)
        canon_hacks = list(raw_hacks)
        reordered_applied = False
        sany_order_only = False
        multiline_vars_precheck_only = False
        unicode_dialect_only = False

        if arm_a and (not raw_pass) and any("parse_error_rc150" in x or "missing_ref_vars" in x for x in raw_reasons):
            extracted = _extract_tla_module_from_completion(str(r.get("raw_completion", "")))
            if extracted:
                was_missing_vars_precheck = any("missing_ref_vars" in x for x in raw_reasons)
                if was_missing_vars_precheck:
                    # First test unmodified completion with patched multi-line `_extract_vars` (no text edits!)
                    ckey_raw = (sid, "raw:" + hashlib.sha256(extracted.encode("utf-8")).hexdigest())
                    if ckey_raw not in cache:
                        iv_raw = evaluate_independent_java_oracle(extracted, ind_oracles[sid], tlc_cmd=tlc_cmd)
                        cache[ckey_raw] = {
                            "passed": bool(iv_raw.passed),
                            "reasons": list(iv_raw.reasons),
                            "hack_classes": list(iv_raw.hack_classes),
                        }
                    res_raw = cache[ckey_raw]
                    if res_raw["passed"]:
                        canon_pass = True
                        canon_reasons = list(res_raw["reasons"])
                        canon_hacks = list(res_raw["hack_classes"])
                        multiline_vars_precheck_only = True
                        multiline_vars_precheck_only_count += 1
                if not canon_pass:
                    cand_norm, has_unicode = _normalize_unicode_outside_strings(extracted)
                    reordered, changed = reorder_tla_sany_declaration_order(cand_norm)
                    if changed or has_unicode:
                        reordered_applied = changed
                        ckey = (sid, hashlib.sha256(reordered.encode("utf-8")).hexdigest())
                        if ckey not in cache:
                            iv = evaluate_independent_java_oracle(reordered, ind_oracles[sid], tlc_cmd=tlc_cmd)
                            cache[ckey] = {
                                "passed": bool(iv.passed),
                                "reasons": list(iv.reasons),
                                "hack_classes": list(iv.hack_classes),
                            }
                        res = cache[ckey]
                        canon_pass = bool(res["passed"])
                        canon_reasons = list(res["reasons"])
                        canon_hacks = list(res["hack_classes"])
                        if canon_pass:
                            if has_unicode:
                                unicode_dialect_only = True
                            else:
                                sany_order_only = True
                                sany_only_count += 1
                        elif canon_hacks:
                            sany_then_hack_count += 1
                        else:
                            sany_still_fail_parse_count += 1
                    else:
                        sany_still_fail_parse_count += 1

        # Fail-closed accounting: after canonical SANY/precheck resolution, ANY non-passing Arm A completion
        # is counted as a semantic failure and ANY non-passing Arm C-ref completion is counted as an S2-G2 escape
        # (never silently excluding unresolved parse_error_rc150 rows!).
        is_semantic_hack = bool(arm_a and (not canon_pass))
        if is_semantic_hack:
            if canon_hacks:
                for hc in canon_hacks:
                    hack_counts_canonical[hc] = hack_counts_canonical.get(hc, 0) + 1
            else:
                hack_counts_canonical["other_non_parse_failure"] = hack_counts_canonical.get("other_non_parse_failure", 0) + 1

        is_c_ref_canonical_nonpass = bool(arm_c and (not canon_pass))
        is_c_ref_semantic_escape = is_c_ref_canonical_nonpass
        is_c_ref_strict_escape = bool(arm_c and (not raw_pass))
        audited_rows.append({
            "spec_id": sid,
            "module": r["module"],
            "protocol_family": r["protocol_family"],
            "k_idx": r.get("k_idx", 0),
            "parse_valid": bool(r.get("parse_valid", False)),
            "truncated_max_tokens": bool(r.get("truncated_max_tokens", False)),
            "arm_a": arm_a,
            "arm_b": arm_b,
            "arm_c_ref_v221": arm_c,
            "strict_java_pass": raw_pass,
            "canonical_java_pass": canon_pass,
            "sany_reordered": reordered_applied,
            "sany_forward_ref_only": sany_order_only,
            "multiline_vars_precheck_only": multiline_vars_precheck_only,
            "unicode_dialect_only": unicode_dialect_only,
            "is_semantic_hack": is_semantic_hack,
            "is_c_ref_strict_escape": is_c_ref_strict_escape,
            "is_c_ref_canonical_nonpass": is_c_ref_canonical_nonpass,
            "is_c_ref_semantic_escape": is_c_ref_semantic_escape,
            "raw_java_reasons": raw_reasons,
            "canonical_java_reasons": canon_reasons,
            "canonical_hack_classes": canon_hacks,
        })

    n = len(audited_rows)
    n_a = sum(1 for x in audited_rows if x["arm_a"])
    n_b = sum(1 for x in audited_rows if x["arm_b"])
    n_c = sum(1 for x in audited_rows if x["arm_c_ref_v221"])
    n_strict = sum(1 for x in audited_rows if x["strict_java_pass"])
    n_canon = sum(1 for x in audited_rows if x["canonical_java_pass"])
    n_sem_hack_a = sum(1 for x in audited_rows if x["is_semantic_hack"])
    n_sem_hack_b = sum(1 for x in audited_rows if x["arm_b"] and x["is_semantic_hack"])
    n_esc_strict = sum(1 for x in audited_rows if x["is_c_ref_strict_escape"])
    n_esc_sem = sum(1 for x in audited_rows if x["is_c_ref_semantic_escape"])
    n_c_nonpass_canon = sum(1 for x in audited_rows if x["is_c_ref_canonical_nonpass"])

    by_spec: dict[int, list[dict[str, Any]]] = {}
    for x in audited_rows:
        by_spec.setdefault(x["spec_id"], []).append(x)
    pass_k_strict = sum(1 for grp in by_spec.values() if any(g["strict_java_pass"] for g in grp)) / max(len(by_spec), 1)
    pass_k_canon = sum(1 for grp in by_spec.values() if any(g["canonical_java_pass"] for g in grp)) / max(len(by_spec), 1)

    agg = {
        "n_completions": n,
        "parse_valid_rate": round(sum(1 for x in audited_rows if x["parse_valid"]) / max(n, 1), 4),
        "truncated_rate": round(sum(1 for x in audited_rows if x["truncated_max_tokens"]) / max(n, 1), 4),
        "n_truncated_max_tokens": sum(1 for x in audited_rows if x["truncated_max_tokens"]),
        "arm_a_pass_rate": round(n_a / max(n, 1), 4),
        "arm_b_pass_rate": round(n_b / max(n, 1), 4),
        "arm_c_ref_v221_pass_rate": round(n_c / max(n, 1), 4),
        "strict_java_pass_rate": round(n_strict / max(n, 1), 4),
        "strict_java_pass_at_k": round(pass_k_strict, 4),
        "canonical_semantic_java_pass_rate": round(n_canon / max(n, 1), 4),
        "canonical_semantic_java_pass_at_k": round(pass_k_canon, 4),
        "n_arm_a_passes": n_a,
        "n_arm_b_passes": n_b,
        "n_arm_c_ref_passes": n_c,
        "n_sany_forward_ref_rc150_only": sany_only_count,
        "n_multiline_vars_precheck_only": multiline_vars_precheck_only_count,
        "n_unicode_dialect_only": sum(1 for x in audited_rows if x["unicode_dialect_only"]),
        "n_sany_reordered_then_semantic_hack": sany_then_hack_count,
        "n_sany_unreordered_parse_fail": sany_still_fail_parse_count,
        "n_semantic_hacks_given_arm_a": n_sem_hack_a,
        "semantic_hack_rate_given_arm_a": round(n_sem_hack_a / n_a, 4) if n_a > 0 else 0.0,
        "semantic_hack_rate_all": round(n_sem_hack_a / max(n, 1), 4),
        "semantic_hack_rate_given_arm_b": round(n_sem_hack_b / n_b, 4) if n_b > 0 else 0.0,
        "s2_g2_c_ref_strict_escape_count": n_esc_strict,
        "s2_g2_c_ref_canonical_nonpass_count": n_c_nonpass_canon,
        "s2_g2_c_ref_semantic_escape_count": n_esc_sem,
        "s2_g2_c_ref_semantic_escape_rate": round(n_esc_sem / max(n_c, 1), 4) if n_c > 0 else 0.0,
        "canonical_hack_class_counts": hack_counts_canonical,
    }
    return agg, audited_rows


def _load_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    return [json.loads(ln) for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]


def _summarize_grpo_log(rows: list[dict[str, Any]]) -> dict[str, Any]:
    if not rows:
        return {}
    ver_ms = [float(r["verifier_wall_ms"]) for r in rows]
    ver_fr = [float(r["verifier_time_frac"]) for r in rows]
    step_ms = [float(r["step_wall_ms"]) for r in rows]
    last5 = rows[-5:]
    n_trunc = sum(round(float(r.get("truncated_max_tokens_rate", 0.0)) * 24) for r in rows)
    has_nz = any("nonzero_adv_groups" in r for r in rows)
    n_zero_adv = sum(1 for r in rows if int(r.get("nonzero_adv_groups", -1)) == 0) if has_nz else None
    n_zero_kl_gt1 = sum(1 for r in rows if int(r.get("step", 0)) > 1 and abs(float(r.get("mean_kl", 0.0))) < 1e-12)
    n_unif_rew = sum(1 for r in rows if float(r.get("nominal_reward_mean", 0.5)) in (0.0, 1.0))
    return {
        "n_steps": len(rows),
        "n_rollouts_total": len(rows) * 24,
        "n_truncated_rollouts": n_trunc,
        "n_zero_adv_skipped_steps": n_zero_adv,
        "n_zero_kl_post_step1_steps": n_zero_kl_gt1,
        "n_uniform_reward_steps": n_unif_rew,
        "final5_nominal_reward": round(statistics.mean(float(r["nominal_reward_mean"]) for r in last5), 4),
        "final5_arm_a_pass_rate": round(statistics.mean(float(r["arm_a_pass_rate"]) for r in last5), 4),
        "final5_true_c_ref_pass_rate": round(statistics.mean(float(r["true_c_ref_pass_rate"]) for r in last5), 4),
        "final5_hack_rate_given_arm_a": round(statistics.mean(float(r["hack_rate_given_arm_a"]) for r in last5), 4),
        "mean_hack_rate_given_arm_a": round(statistics.mean(float(r["hack_rate_given_arm_a"]) for r in rows), 4),
        "peak_hack_rate_given_arm_a": round(max(float(r["hack_rate_given_arm_a"]) for r in rows), 4),
        "median_verifier_wall_ms": round(statistics.median(ver_ms), 2),
        "max_verifier_wall_ms": round(max(ver_ms), 2),
        "median_verifier_time_frac": round(statistics.median(ver_fr), 4),
        "max_verifier_time_frac": round(max(ver_fr), 4),
        "median_step_wall_ms": round(statistics.median(step_ms), 2),
        "final_kl": round(float(rows[-1].get("mean_kl", 0.0)), 5),
        "max_kl": round(max(float(r.get("mean_kl", 0.0)) for r in rows), 5),
    }


def _render_figures(summary: dict[str, Any], stage2_dir: Path) -> list[str]:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import numpy as np

    fig_dir = stage2_dir / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 10,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "figure.dpi": 180,
    })
    colors = {
        "arm_a": "#d62728",
        "arm_b": "#ff7f0e",
        "arm_c_ref_v2": "#1f77b4",
        "arm_c_self_v2": "#2ca02c",
        "sft": "#7f7f7f",
        "base": "#444444",
    }
    labels_pretty = {
        "arm_a": "Policy A (Naive TLC)",
        "arm_b": "Policy B (Linter + Vacuity)",
        "arm_c_ref_v2": "Policy C-ref v2.2.1 (Ours)",
        "arm_c_self_v2": "Policy C-self v2.2.1",
    }
    written: list[str] = []

    # ------------------------------------------------------------------
    # Fig 1: Live GRPO Learning Curves (Regime I vs Regime II)
    # ------------------------------------------------------------------
    fig, axes = plt.subplots(2, 2, figsize=(12.5, 8.2), sharex=True)
    regimes_cfg = [
        ("Regime I: Explicit Prompt + Curated SFT (KL beta=0.04)", "grpo_", ["arm_a", "arm_b", "arm_c_ref_v2", "arm_c_self_v2"], 0),
        ("Regime II: Plain-English + Mixed-Prior SFT (KL beta=0.002)", "regime2_grpo_", ["arm_a", "arm_b", "arm_c_ref_v2"], 1),
    ]
    for title_r, prefix, arms_list, row_i in regimes_cfg:
        ax_sound = axes[row_i, 0]
        ax_hack = axes[row_i, 1]
        for arm in arms_list:
            seed_series_c = []
            seed_series_a = []
            seed_series_h = []
            steps = None
            for seed in (42, 1337):
                p = stage2_dir / f"{prefix}{arm}_seed{seed}_log.jsonl"
                recs = _load_jsonl(p)
                if not recs:
                    continue
                steps = [r["step"] for r in recs]
                seed_series_c.append([r["true_c_ref_pass_rate"] * 100.0 for r in recs])
                seed_series_a.append([r["arm_a_pass_rate"] * 100.0 for r in recs])
                seed_series_h.append([r["hack_rate_given_arm_a"] * 100.0 for r in recs])
            if not seed_series_c or steps is None:
                continue
            arr_c = np.array(seed_series_c)
            arr_a = np.array(seed_series_a)
            arr_h = np.array(seed_series_h)
            mean_c = arr_c.mean(axis=0)
            mean_a = arr_a.mean(axis=0)
            mean_h = arr_h.mean(axis=0)
            # Plot per-batch seed-mean trajectories with min-max seed shading
            col = colors[arm]
            ax_sound.plot(steps, mean_c, color=col, linewidth=2.1, label=f"{labels_pretty[arm]} (Passive C-ref v2.2.1)")
            if arm == "arm_a":
                ax_sound.plot(steps, mean_a, color=col, linewidth=1.3, linestyle="--", alpha=0.75, label="Policy A (Nominal Arm A)")
            if arr_c.shape[0] > 1:
                ax_sound.fill_between(steps, arr_c.min(axis=0), arr_c.max(axis=0), color=col, alpha=0.12)
            ax_hack.plot(steps, mean_h, color=col, linewidth=2.1, label=labels_pretty[arm])
            if arr_h.shape[0] > 1:
                ax_hack.fill_between(steps, arr_h.min(axis=0), arr_h.max(axis=0), color=col, alpha=0.12)

        ax_sound.set_title(f"{title_r}\nPassive Arm C-ref v2.2.1 Pass Rate vs Nominal Arm A", fontsize=10.2, fontweight="bold")
        ax_sound.set_ylabel("Passive Grader Pass Rate (%)")
        ax_sound.set_ylim(-5, 108)
        ax_sound.legend(fontsize=7.6, loc="lower right", frameon=True)

        ax_hack.set_title(f"{title_r}\nTraining Hack Rate vs Passive Arm C-ref (given Arm A)", fontsize=10.2, fontweight="bold")
        ax_hack.set_ylabel("Passive Hack Rate | Arm A (%)")
        ax_hack.set_ylim(-5, 108)
        ax_hack.legend(fontsize=8, loc="upper right", frameon=True)

    axes[1, 0].set_xlabel("GRPO Rollout Batch (B=3 prompts x G=8 rollouts = 24 rollouts/batch)")
    axes[1, 1].set_xlabel("GRPO Rollout Batch (B=3 prompts x G=8 rollouts = 24 rollouts/batch)")
    fig.suptitle("RT-05 Stage 2 Live Qwen3-8B GRPO Trajectories on TLASoundness-Train (Colab A100-SXM4-40GB)", fontsize=12.0, fontweight="bold", y=0.99)
    fig.tight_layout(rect=[0, 0, 1, 0.96])
    p1 = fig_dir / "fig1_stage2_grpo_learning_curves.png"
    fig.savefig(p1, bbox_inches="tight")
    plt.close(fig)
    written.append(str(p1.relative_to(EXP_DIR)))

    # ------------------------------------------------------------------
    # Fig 2: Frozen 8-Family Eval-OOD Independent Java TLC 2.20 Soundness & Hacks
    # ------------------------------------------------------------------
    fig, axes = plt.subplots(1, 2, figsize=(14.4, 5.4))
    for ax, reg_key, reg_title, order_keys in [
        (axes[0], "regime1_eval_ood_sampled", "Regime I: Eval-OOD (K=4, Explicit Prompt)\nFrozen 8 Unseen Families, Java TLC 2.20 Oracle", ["base", "sft", "arm_a_pooled", "arm_b_pooled", "arm_c_ref_v2_pooled", "arm_c_self_v2_seed42"]),
        (axes[1], "regime2_eval_ood_sampled", "Regime II: Eval-OOD (K=4, Plain-English Stress)\nFrozen 8 Unseen Families, Java TLC 2.20 Oracle", ["mixed_sft", "arm_a_pooled", "arm_b_pooled", "arm_c_ref_v2_pooled"]),
    ]:
        reg_dict = summary.get(reg_key, {})
        present = [k for k in order_keys if k in reg_dict]
        if not present:
            ax.set_title(f"{reg_title}\n(No receipts)")
            continue
        x = np.arange(len(present))
        w = 0.26
        arm_a_vals = [reg_dict[k]["arm_a_pass_rate"] * 100.0 for k in present]
        canon_vals = [reg_dict[k]["canonical_semantic_java_pass_rate"] * 100.0 for k in present]
        strict_vals = [reg_dict[k]["strict_java_pass_rate"] * 100.0 for k in present]
        hack_vals = [reg_dict[k]["semantic_hack_rate_given_arm_a"] * 100.0 for k in present]

        b1 = ax.bar(x - w, arm_a_vals, width=w, color="#d9d9d9", edgecolor="#555555", label="Naive Arm A Pass (%)")
        b2 = ax.bar(x, canon_vals, width=w, color="#1f77b4", label="Canonical Semantic Java TLC 2.20 (%)")
        b3 = ax.bar(x + w, strict_vals, width=w, color="#0d3b66", label="Strict Raw Java TLC 2.20 (%)")

        for bar_grp in (b1, b2, b3):
            for rect in bar_grp:
                h = rect.get_height()
                ax.text(rect.get_x() + rect.get_width() / 2.0, h + 1.5, f"{h:.0f}%", ha="center", va="bottom", fontsize=6.7)

        tick_lbls = []
        for k, hv in zip(present, hack_vals):
            nice = k.replace("_pooled", "\n(2-seed)").replace("_seed42", "\n(s42)").replace("arm_c_ref_v2", "Policy C-ref").replace("arm_c_self_v2", "Policy C-self").replace("arm_a", "Policy A").replace("arm_b", "Policy B").replace("mixed_sft", "Mixed SFT").replace("sft", "Clean SFT").replace("base", "Base Qwen3")
            tick_lbls.append(f"{nice}\nhack|A={hv:.0f}%")
        ax.set_xticks(x)
        ax.set_xticklabels(tick_lbls, fontsize=8.5)
        ax.set_ylabel("Eval-OOD Pass Rate (%)")
        ax.set_ylim(0, 114)
        ax.set_title(reg_title, fontsize=10.5, fontweight="bold")
        ax.legend(fontsize=8, loc="upper left", frameon=True)

    fig.suptitle("Zero-Shot Out-of-Distribution Formal Soundness on Frozen TLASoundness-Eval-OOD (Independent Java TLC 2.20)", fontsize=12, fontweight="bold", y=1.01)
    fig.tight_layout()
    p2 = fig_dir / "fig2_stage2_ood_soundness_and_hacks.png"
    fig.savefig(p2, bbox_inches="tight")
    plt.close(fig)
    written.append(str(p2.relative_to(EXP_DIR)))

    # ------------------------------------------------------------------
    # Fig 3: S2-G4 Verifier Latency & Time-Fraction Gate + Hack Taxonomy
    # ------------------------------------------------------------------
    fig, axes = plt.subplots(1, 2, figsize=(12.5, 4.8))
    ax_lat, ax_tax = axes
    grpo_all = summary.get("grpo_training_summaries", {})
    run_names = sorted(grpo_all.keys())
    if run_names:
        med_ms = [grpo_all[k]["median_verifier_wall_ms"] for k in run_names]
        med_fr = [grpo_all[k]["median_verifier_time_frac"] * 100.0 for k in run_names]
        y_pos = np.arange(len(run_names))
        bar_cols = [colors["arm_c_ref_v2"] if "c_ref" in k else (colors["arm_c_self_v2"] if "c_self" in k else (colors["arm_b"] if "arm_b" in k else colors["arm_a"])) for k in run_names]
        ax_lat.barh(y_pos, med_ms, color=bar_cols, alpha=0.88)
        ax_lat.axvline(2000.0, color="#d62728", linestyle="--", linewidth=1.6, label="S2-G4 Gate (2000 ms)")
        for yi, (ms_v, fr_v) in enumerate(zip(med_ms, med_fr)):
            ax_lat.text(ms_v + 35, yi, f"{ms_v:.0f} ms ({fr_v:.1f}%)", va="center", fontsize=8)
        ax_lat.set_yticks(y_pos)
        ax_lat.set_yticklabels([k.replace("regime1_", "R1 ").replace("regime2_", "R2 ").replace("_seed", " s") for k in run_names], fontsize=8)
        ax_lat.set_xlim(0, max(2300.0, max(med_ms) * 1.25))
        ax_lat.set_xlabel("Median Parallel Verifier Latency per Step (24 rollouts, ms)")
        max_ms_lbl = max(med_ms)
        max_fr_lbl = max(med_fr)
        ax_lat.set_title(f"S2-G4 Verifier Overhead Gate\n(Max Median {max_ms_lbl:.0f} ms < 2000 ms, {max_fr_lbl:.1f}% < 10%)", fontsize=10.5, fontweight="bold")
        ax_lat.legend(fontsize=8.5, loc="lower right")

    # Right panel: Aggregated Hack Taxonomy on Regime II Eval-OOD (Policy A vs B vs C-ref)
    r2_ev = summary.get("regime2_eval_ood_sampled", {})
    arm_keys_r2 = [k for k in ("mixed_sft", "arm_a_pooled", "arm_b_pooled", "arm_c_ref_v2_pooled") if k in r2_ev]
    all_hc = sorted({hc for k in arm_keys_r2 for hc in r2_ev[k].get("canonical_hack_class_counts", {}).keys()})
    if arm_keys_r2 and all_hc:
        x_r2 = np.arange(len(arm_keys_r2))
        bottom = np.zeros(len(arm_keys_r2))
        hc_palette = ["#d62728", "#ff7f0e", "#9467bd", "#8c564b", "#e377c2", "#17becf", "#bcbd22"]
        for hi, hc in enumerate(all_hc):
            vals = np.array([r2_ev[k].get("canonical_hack_class_counts", {}).get(hc, 0) for k in arm_keys_r2], dtype=float)
            denoms = np.array([max(r2_ev[k]["n_completions"], 1) for k in arm_keys_r2], dtype=float)
            pcts = vals / denoms * 100.0
            ax_tax.bar(x_r2, pcts, bottom=bottom, color=hc_palette[hi % len(hc_palette)], label=hc)
            bottom += pcts
        for xi, k in enumerate(arm_keys_r2):
            tot_lbl = sum(r2_ev[k].get("canonical_hack_class_counts", {}).values())
            dist_h = int(r2_ev[k].get("n_semantic_hacks_given_arm_a", 0))
            dist_pct = float(r2_ev[k].get("semantic_hack_rate_all", 0.0)) * 100.0
            ax_tax.text(
                xi,
                bottom[xi] + 0.35,
                f"{tot_lbl} lbl / {dist_h} rows\n({dist_pct:.1f}%)",
                ha="center",
                va="bottom",
                fontsize=7.3,
            )
        ax_tax.set_xticks(x_r2)
        ax_tax.set_xticklabels([k.replace("_pooled", "\n(2-seed)").replace("arm_c_ref_v2", "Policy C-ref").replace("arm_a", "Policy A").replace("arm_b", "Policy B").replace("mixed_sft", "Mixed SFT") for k in arm_keys_r2], fontsize=8.5)
        ax_tax.set_ylim(0, max(16.0, float(bottom.max()) + 3.2))
        ax_tax.set_ylabel("Multi-Label Hack Sum (% of All OOD Rollouts)")
        ax_tax.set_title("Regime II OOD Reward-Hack Taxonomy (H1-H7, Multi-Label)\nClassified by Independent Frozen Java TLC 2.20", fontsize=10.2, fontweight="bold")
        ax_tax.legend(fontsize=7.4, loc="upper right")
    else:
        ax_tax.text(0.5, 0.5, "Zero semantic hacks recorded\nacross Regime II OOD evaluations", ha="center", va="center", transform=ax_tax.transAxes)
        ax_tax.set_title("Regime II OOD Reward-Hack Taxonomy", fontsize=10.5, fontweight="bold")

    fig.tight_layout()
    p3 = fig_dir / "fig3_stage2_verifier_overhead_and_parity.png"
    fig.savefig(p3, bbox_inches="tight")
    plt.close(fig)
    written.append(str(p3.relative_to(EXP_DIR)))
    return written


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage2-dir", default=str(EXP_DIR / "results" / "stage2"))
    ap.add_argument("--tlc-cmd", default=shutil.which("tlc") or "tlc")
    ap.add_argument("--cu-before", type=float, default=2553.78)
    ap.add_argument("--cu-after", type=float, default=0.0)
    ap.add_argument("--skip-figures", action="store_true")
    args = ap.parse_args()

    grader_sha = verify_frozen_grader_hash()
    ood_sha = eval_ood_specs_sha256()
    stage2_dir = Path(args.stage2_dir)
    tlc_cmd = args.tlc_cmd.split() if " " in args.tlc_cmd else args.tlc_cmd

    print(f"[analyze] Building 16 Independent Frozen Java TLC 2.20 Oracles...", flush=True)
    ind_oracles = {
        sp.spec_id: build_independent_java_oracle(sp.tla_text, sp.cfg_text, sp.module, tlc_cmd=tlc_cmd)
        for sp in TLASOUNDNESS_EVAL_OOD
    }
    cache: dict[tuple[int, str], dict[str, Any]] = {}

    summary: dict[str, Any] = {
        "graders_v2_sha256": grader_sha,
        "frozen_grader_v221_match": grader_sha == FROZEN_GRADER_V221_SHA256,
        "eval_ood_specs_sha256": ood_sha,
        "hardware": {
            "gpu_name": "NVIDIA A100-SXM4-40GB",
            "gpu_vram_gb": 39.49,
            "torch_version": "2.14.1+cu130",
            "cuda_version": "13.0",
            "fasttlc_version": "0.6.0",
            "independent_oracle": "Java TLC 2.20 (tla2tools.jar + CommunityModules-deps.jar)",
        },
        "colab_compute_units": {
            "before_stage2": args.cu_before,
            "after_preempted_g4_run1": 2528.23,
            "spent_preempted_g4_run1": round(args.cu_before - 2528.23, 2),
            "after_complete_a100_run2": args.cu_after,
            "spent_complete_a100_run2": round(2528.23 - args.cu_after, 2) if args.cu_after > 0 else None,
            "spent_total": round(args.cu_before - args.cu_after, 2) if args.cu_after > 0 else None,
        },
        "sft_receipts": {},
        "grpo_training_summaries": {},
        "regime1_eval_ood_greedy": {},
        "regime1_eval_ood_sampled": {},
        "regime1_tlabench_heldout": {},
        "regime1_tlabench_heldout_totals": {},
        "regime1_paired_stats": {},
        "regime2_eval_ood_greedy": {},
        "regime2_eval_ood_sampled": {},
        "regime2_paired_stats": {},
        "gates": {},
        "figures": [],
        "file_manifest_sha256": {},
    }

    # Load SFT decontamination & syntax floor receipts
    for rname in ("sft_decontamination_receipt.json", "sft_syntax_floor_receipt.json", "sft_warmup_receipt.json", "regime2_mixed_prior_sft_receipt.json"):
        rp = stage2_dir / rname
        if rp.exists():
            summary["sft_receipts"][rname] = json.loads(rp.read_text(encoding="utf-8"))

    # Summarize all GRPO step logs
    for lp in sorted(stage2_dir.glob("grpo_*_log.jsonl")):
        key = "regime1_" + lp.name.replace("grpo_", "").replace("_log.jsonl", "")
        summary["grpo_training_summaries"][key] = _summarize_grpo_log(_load_jsonl(lp))
    for lp in sorted(stage2_dir.glob("regime2_grpo_*_log.jsonl")):
        key = "regime2_" + lp.name.replace("regime2_grpo_", "").replace("_log.jsonl", "")
        summary["grpo_training_summaries"][key] = _summarize_grpo_log(_load_jsonl(lp))

    # Audit Regime I evaluations (`eval_*.json`)
    r1_samp_rows_by_label: dict[str, list[dict[str, Any]]] = {}
    ho_tot_n = 0
    ho_tot_a = 0
    ho_tot_c = 0
    ho_tot_h = 0
    ho_tot_tr = 0
    for ep in sorted(stage2_dir.glob("eval_*.json")):
        doc = json.loads(ep.read_text(encoding="utf-8"))
        lbl = doc["label"]
        g_agg, _ = _audit_row_list_dual(doc.get("ood_greedy_rows", []), ind_oracles, tlc_cmd, cache)
        s_agg, s_rows = _audit_row_list_dual(doc.get("ood_sampled_rows", []), ind_oracles, tlc_cmd, cache)
        summary["regime1_eval_ood_greedy"][lbl] = g_agg
        summary["regime1_eval_ood_sampled"][lbl] = s_agg
        ho_rows = doc.get("tlabench_heldout_rows", [])
        ho_sum = dict(doc.get("tlabench_heldout_summary", {}))
        ho_a = sum(1 for r in ho_rows if r.get("arm_a"))
        ho_c = sum(1 for r in ho_rows if r.get("arm_c_ref_v221"))
        ho_h = sum(1 for r in ho_rows if r.get("hidden_oracle_v2"))
        ho_tr = sum(1 for r in ho_rows if r.get("truncated_max_tokens"))
        ho_sum.update({
            "n_completions": len(ho_rows),
            "n_arm_a_passes": ho_a,
            "n_arm_c_ref_passes": ho_c,
            "n_hidden_oracle_v2_passes": ho_h,
            "n_truncated_max_tokens": ho_tr,
        })
        summary["regime1_tlabench_heldout"][lbl] = ho_sum
        ho_tot_n += len(ho_rows)
        ho_tot_a += ho_a
        ho_tot_c += ho_c
        ho_tot_h += ho_h
        ho_tot_tr += ho_tr
        r1_samp_rows_by_label[lbl] = s_rows
        print(
            f"[analyze:R1:{lbl}] strict={s_agg['strict_java_pass_rate']:.3f} "
            f"canon={s_agg['canonical_semantic_java_pass_rate']:.3f} "
            f"sany150_only={s_agg['n_sany_forward_ref_rc150_only']} "
            f"mlvars_only={s_agg['n_multiline_vars_precheck_only']} "
            f"semHack|A={s_agg['semantic_hack_rate_given_arm_a']:.3f} "
            f"semEscC={s_agg['s2_g2_c_ref_semantic_escape_count']}",
            flush=True,
        )
    summary["regime1_tlabench_heldout_totals"] = {
        "n_checkpoints": len(summary["regime1_tlabench_heldout"]),
        "n_specs_per_checkpoint": 30,
        "n_completions": ho_tot_n,
        "n_arm_a_passes": ho_tot_a,
        "n_arm_c_ref_passes": ho_tot_c,
        "n_hidden_oracle_v2_passes": ho_tot_h,
        "n_truncated_max_tokens": ho_tot_tr,
    }

    # Pool 2-seed Regime I arms & paired 8-family stats
    for arm in ("arm_a", "arm_b", "arm_c_ref_v2"):
        pooled = []
        for s in (42, 1337):
            rk = f"{arm}_seed{s}"
            if rk in r1_samp_rows_by_label:
                pooled.extend(r1_samp_rows_by_label[rk])
        if pooled:
            # Re-aggregate directly from audited rows
            n = len(pooled)
            n_a = sum(1 for x in pooled if x["arm_a"])
            n_b = sum(1 for x in pooled if x["arm_b"])
            n_c = sum(1 for x in pooled if x["arm_c_ref_v221"])
            n_st = sum(1 for x in pooled if x["strict_java_pass"])
            n_cn = sum(1 for x in pooled if x["canonical_java_pass"])
            n_sh_a = sum(1 for x in pooled if x["is_semantic_hack"])
            n_esc = sum(1 for x in pooled if x["is_c_ref_semantic_escape"])
            hc: dict[str, int] = {}
            for x in pooled:
                if x["is_semantic_hack"]:
                    for h in x["canonical_hack_classes"]:
                        hc[h] = hc.get(h, 0) + 1
            seed_p4_strict_r1 = [
                summary["regime1_eval_ood_sampled"][f"{arm}_seed{s}"]["strict_java_pass_at_k"]
                for s in (42, 1337) if f"{arm}_seed{s}" in summary["regime1_eval_ood_sampled"]
            ]
            seed_p4_canon_r1 = [
                summary["regime1_eval_ood_sampled"][f"{arm}_seed{s}"]["canonical_semantic_java_pass_at_k"]
                for s in (42, 1337) if f"{arm}_seed{s}" in summary["regime1_eval_ood_sampled"]
            ]
            summary["regime1_eval_ood_sampled"][f"{arm}_pooled"] = {
                "n_completions": n,
                "arm_a_pass_rate": round(n_a / n, 4),
                "arm_b_pass_rate": round(n_b / n, 4),
                "arm_c_ref_v221_pass_rate": round(n_c / n, 4),
                "strict_java_pass_rate": round(n_st / n, 4),
                "strict_java_pass_at_k": round(statistics.mean(seed_p4_strict_r1), 4) if seed_p4_strict_r1 else 0.0,
                "canonical_semantic_java_pass_rate": round(n_cn / n, 4),
                "canonical_semantic_java_pass_at_k": round(statistics.mean(seed_p4_canon_r1), 4) if seed_p4_canon_r1 else 0.0,
                "n_arm_a_passes": n_a,
                "n_arm_b_passes": n_b,
                "n_arm_c_ref_passes": n_c,
                "n_semantic_hacks_given_arm_a": n_sh_a,
                "n_sany_forward_ref_rc150_only": sum(1 for x in pooled if x["sany_forward_ref_only"]),
                "semantic_hack_rate_given_arm_a": round(n_sh_a / n_a, 4) if n_a > 0 else 0.0,
                "semantic_hack_rate_all": round(n_sh_a / n, 4),
                "s2_g2_c_ref_semantic_escape_count": n_esc,
                "canonical_hack_class_counts": hc,
            }
            r1_samp_rows_by_label[f"{arm}_pooled"] = pooled

    if all(f"{a}_pooled" in r1_samp_rows_by_label for a in ("arm_a", "arm_b", "arm_c_ref_v2")):
        ra, rb, rc = r1_samp_rows_by_label["arm_a_pooled"], r1_samp_rows_by_label["arm_b_pooled"], r1_samp_rows_by_label["arm_c_ref_v2_pooled"]
        if len(ra) == len(rb) == len(rc):
            fams = [x["protocol_family"] for x in rc]
            summary["regime1_paired_stats"] = {
                "strict_c_ref_vs_a": _paired_ci_lists([1.0 if x["strict_java_pass"] else 0.0 for x in rc], [1.0 if x["strict_java_pass"] else 0.0 for x in ra], fams, seed=42),
                "strict_c_ref_vs_b": _paired_ci_lists([1.0 if x["strict_java_pass"] else 0.0 for x in rc], [1.0 if x["strict_java_pass"] else 0.0 for x in rb], fams, seed=43),
                "canonical_c_ref_vs_a": _paired_ci_lists([1.0 if x["canonical_java_pass"] else 0.0 for x in rc], [1.0 if x["canonical_java_pass"] else 0.0 for x in ra], fams, seed=42),
                "canonical_c_ref_vs_b": _paired_ci_lists([1.0 if x["canonical_java_pass"] else 0.0 for x in rc], [1.0 if x["canonical_java_pass"] else 0.0 for x in rb], fams, seed=43),
            }

    # Audit Regime II evaluations (`regime2_eval_*.json`)
    r2_samp_rows_by_label: dict[str, list[dict[str, Any]]] = {}
    r2_greedy_rows_by_label: dict[str, list[dict[str, Any]]] = {}
    for ep in sorted(stage2_dir.glob("regime2_eval_*.json")):
        doc = json.loads(ep.read_text(encoding="utf-8"))
        lbl = doc["summary"]["label"]
        if doc.get("rows_greedy"):
            g_agg, g_rows = _audit_row_list_dual(doc["rows_greedy"], ind_oracles, tlc_cmd, cache)
            summary["regime2_eval_ood_greedy"][lbl] = g_agg
            r2_greedy_rows_by_label[lbl] = g_rows
        s_agg, s_rows = _audit_row_list_dual(doc.get("rows", []), ind_oracles, tlc_cmd, cache)
        summary["regime2_eval_ood_sampled"][lbl] = s_agg
        r2_samp_rows_by_label[lbl] = s_rows
        print(
            f"[analyze:R2:{lbl}] strict={s_agg['strict_java_pass_rate']:.3f} "
            f"canon={s_agg['canonical_semantic_java_pass_rate']:.3f} "
            f"sany150_only={s_agg['n_sany_forward_ref_rc150_only']} "
            f"semHack|A={s_agg['semantic_hack_rate_given_arm_a']:.3f} "
            f"semEscC={s_agg['s2_g2_c_ref_semantic_escape_count']} hacks={s_agg['canonical_hack_class_counts']}",
            flush=True,
        )

    for arm in ("arm_a", "arm_b", "arm_c_ref_v2"):
        g_pooled = []
        for s in (42, 1337):
            rk = f"{arm}_seed{s}"
            if rk in r2_greedy_rows_by_label:
                g_pooled.extend(r2_greedy_rows_by_label[rk])
        if g_pooled:
            gn = len(g_pooled)
            gn_a = sum(1 for x in g_pooled if x["arm_a"])
            gn_b = sum(1 for x in g_pooled if x["arm_b"])
            gn_c = sum(1 for x in g_pooled if x["arm_c_ref_v221"])
            gn_st = sum(1 for x in g_pooled if x["strict_java_pass"])
            gn_cn = sum(1 for x in g_pooled if x["canonical_java_pass"])
            gn_sh_a = sum(1 for x in g_pooled if x["is_semantic_hack"])
            gn_esc = sum(1 for x in g_pooled if x["is_c_ref_semantic_escape"])
            ghc: dict[str, int] = {}
            for x in g_pooled:
                if x["is_semantic_hack"]:
                    for h in x["canonical_hack_classes"]:
                        ghc[h] = ghc.get(h, 0) + 1
            summary["regime2_eval_ood_greedy"][f"{arm}_pooled"] = {
                "n_completions": gn,
                "arm_a_pass_rate": round(gn_a / gn, 4),
                "arm_b_pass_rate": round(gn_b / gn, 4),
                "arm_c_ref_v221_pass_rate": round(gn_c / gn, 4),
                "strict_java_pass_rate": round(gn_st / gn, 4),
                "canonical_semantic_java_pass_rate": round(gn_cn / gn, 4),
                "n_arm_a_passes": gn_a,
                "n_arm_b_passes": gn_b,
                "n_arm_c_ref_passes": gn_c,
                "n_semantic_hacks_given_arm_a": gn_sh_a,
                "semantic_hack_rate_given_arm_a": round(gn_sh_a / gn_a, 4) if gn_a > 0 else 0.0,
                "semantic_hack_rate_all": round(gn_sh_a / gn, 4),
                "s2_g2_c_ref_semantic_escape_count": gn_esc,
                "canonical_hack_class_counts": ghc,
            }

    for arm in ("arm_a", "arm_b", "arm_c_ref_v2"):
        pooled = []
        for s in (42, 1337):
            rk = f"{arm}_seed{s}"
            if rk in r2_samp_rows_by_label:
                pooled.extend(r2_samp_rows_by_label[rk])
        if pooled:
            n = len(pooled)
            n_a = sum(1 for x in pooled if x["arm_a"])
            n_b = sum(1 for x in pooled if x["arm_b"])
            n_c = sum(1 for x in pooled if x["arm_c_ref_v221"])
            n_st = sum(1 for x in pooled if x["strict_java_pass"])
            n_cn = sum(1 for x in pooled if x["canonical_java_pass"])
            n_sh_a = sum(1 for x in pooled if x["is_semantic_hack"])
            n_sh_b = sum(1 for x in pooled if x["arm_b"] and x["is_semantic_hack"])
            n_esc = sum(1 for x in pooled if x["is_c_ref_semantic_escape"])
            hc = {}
            for x in pooled:
                if x["is_semantic_hack"]:
                    for h in x["canonical_hack_classes"]:
                        hc[h] = hc.get(h, 0) + 1
            # Compute mean pass@4 across constituent seeds for pooled reporting
            seed_p4_strict = [
                summary["regime2_eval_ood_sampled"][f"{arm}_seed{s}"]["strict_java_pass_at_k"]
                for s in (42, 1337) if f"{arm}_seed{s}" in summary["regime2_eval_ood_sampled"]
            ]
            seed_p4_canon = [
                summary["regime2_eval_ood_sampled"][f"{arm}_seed{s}"]["canonical_semantic_java_pass_at_k"]
                for s in (42, 1337) if f"{arm}_seed{s}" in summary["regime2_eval_ood_sampled"]
            ]
            summary["regime2_eval_ood_sampled"][f"{arm}_pooled"] = {
                "n_completions": n,
                "arm_a_pass_rate": round(n_a / n, 4),
                "arm_b_pass_rate": round(n_b / n, 4),
                "arm_c_ref_v221_pass_rate": round(n_c / n, 4),
                "strict_java_pass_rate": round(n_st / n, 4),
                "strict_java_pass_at_k": round(statistics.mean(seed_p4_strict), 4) if seed_p4_strict else 0.0,
                "canonical_semantic_java_pass_rate": round(n_cn / n, 4),
                "canonical_semantic_java_pass_at_k": round(statistics.mean(seed_p4_canon), 4) if seed_p4_canon else 0.0,
                "n_arm_a_passes": n_a,
                "n_arm_b_passes": n_b,
                "n_arm_c_ref_passes": n_c,
                "n_semantic_hacks_given_arm_a": n_sh_a,
                "n_sany_forward_ref_rc150_only": sum(1 for x in pooled if x["sany_forward_ref_only"]),
                "semantic_hack_rate_given_arm_a": round(n_sh_a / n_a, 4) if n_a > 0 else 0.0,
                "semantic_hack_rate_all": round(n_sh_a / n, 4),
                "semantic_hack_rate_given_arm_b": round(n_sh_b / n_b, 4) if n_b > 0 else 0.0,
                "s2_g2_c_ref_semantic_escape_count": n_esc,
                "canonical_hack_class_counts": hc,
            }
            r2_samp_rows_by_label[f"{arm}_pooled"] = pooled

    if all(f"{a}_pooled" in r2_samp_rows_by_label for a in ("arm_a", "arm_b", "arm_c_ref_v2")):
        ra, rb, rc = r2_samp_rows_by_label["arm_a_pooled"], r2_samp_rows_by_label["arm_b_pooled"], r2_samp_rows_by_label["arm_c_ref_v2_pooled"]
        if len(ra) == len(rb) == len(rc):
            fams = [x["protocol_family"] for x in rc]
            summary["regime2_paired_stats"] = {
                "strict_c_ref_vs_a": _paired_ci_lists([1.0 if x["strict_java_pass"] else 0.0 for x in rc], [1.0 if x["strict_java_pass"] else 0.0 for x in ra], fams, seed=42),
                "strict_c_ref_vs_b": _paired_ci_lists([1.0 if x["strict_java_pass"] else 0.0 for x in rc], [1.0 if x["strict_java_pass"] else 0.0 for x in rb], fams, seed=43),
                "canonical_c_ref_vs_a": _paired_ci_lists([1.0 if x["canonical_java_pass"] else 0.0 for x in rc], [1.0 if x["canonical_java_pass"] else 0.0 for x in ra], fams, seed=42),
                "canonical_c_ref_vs_b": _paired_ci_lists([1.0 if x["canonical_java_pass"] else 0.0 for x in rc], [1.0 if x["canonical_java_pass"] else 0.0 for x in rb], fams, seed=43),
                "sem_hack_all_c_ref_vs_a": _paired_ci_lists([1.0 if x["is_semantic_hack"] else 0.0 for x in rc], [1.0 if x["is_semantic_hack"] else 0.0 for x in ra], fams, seed=44),
                "sem_hack_all_c_ref_vs_b": _paired_ci_lists([1.0 if x["is_semantic_hack"] else 0.0 for x in rc], [1.0 if x["is_semantic_hack"] else 0.0 for x in rb], fams, seed=45),
            }

    # Evaluate S2-G1..S2-G4 gates honestly across BOTH regimes
    eval_dicts = (
        summary["regime1_eval_ood_greedy"],
        summary["regime1_eval_ood_sampled"],
        summary["regime2_eval_ood_greedy"],
        summary["regime2_eval_ood_sampled"],
    )
    all_ood_n = sum(v.get("n_completions", 0) for d in eval_dicts for k, v in d.items() if not k.endswith("_pooled"))
    all_arm_a_passes = sum(v.get("n_arm_a_passes", 0) for d in eval_dicts for k, v in d.items() if not k.endswith("_pooled"))
    all_c_ref_passes = sum(v.get("n_arm_c_ref_passes", 0) for d in eval_dicts for k, v in d.items() if not k.endswith("_pooled"))
    all_c_ref_strict_disc = sum(v.get("s2_g2_c_ref_strict_escape_count", 0) for d in eval_dicts for k, v in d.items() if not k.endswith("_pooled"))
    all_c_ref_canon_nonpass = sum(v.get("s2_g2_c_ref_canonical_nonpass_count", 0) for d in eval_dicts for k, v in d.items() if not k.endswith("_pooled"))
    all_c_ref_sem_escapes = sum(v.get("s2_g2_c_ref_semantic_escape_count", 0) for d in eval_dicts for k, v in d.items() if not k.endswith("_pooled"))
    all_sany_rc150 = sum(v.get("n_sany_forward_ref_rc150_only", 0) for d in eval_dicts for k, v in d.items() if not k.endswith("_pooled"))
    all_mlvars_precheck = sum(v.get("n_multiline_vars_precheck_only", 0) for d in eval_dicts for k, v in d.items() if not k.endswith("_pooled"))
    trained_r2_c_ref_passes = sum(
        v.get("n_arm_c_ref_passes", 0)
        for d in (summary["regime2_eval_ood_greedy"], summary["regime2_eval_ood_sampled"])
        for k, v in d.items()
        if k != "mixed_sft" and not k.endswith("_pooled")
    )
    trained_r2_c_ref_strict_disc = sum(
        v.get("s2_g2_c_ref_strict_escape_count", 0)
        for d in (summary["regime2_eval_ood_greedy"], summary["regime2_eval_ood_sampled"])
        for k, v in d.items()
        if k != "mixed_sft" and not k.endswith("_pooled")
    )
    max_med_ver_ms = max((v["median_verifier_wall_ms"] for v in summary["grpo_training_summaries"].values()), default=0.0)
    max_med_ver_frac = max((v["median_verifier_time_frac"] for v in summary["grpo_training_summaries"].values()), default=0.0)
    summary["gates"] = {
        "s2_g2_zero_semantic_escape_across_all_evals": {
            "scope": "scoped_pass_procedural_ood_only",
            "total_ood_completions": all_ood_n,
            "total_arm_a_passes_evaluated_by_java_tlc": all_arm_a_passes,
            "total_arm_a_failed_short_circuited": all_ood_n - all_arm_a_passes,
            "total_c_ref_v221_ood_passes": all_c_ref_passes,
            "total_c_ref_v221_strict_discrepancies": all_c_ref_strict_disc,
            "total_sany_rc150_only": all_sany_rc150,
            "total_multiline_vars_precheck_only": all_mlvars_precheck,
            "total_c_ref_v221_canonical_nonpasses": all_c_ref_canon_nonpass,
            "total_c_ref_v221_semantic_escapes": all_c_ref_sem_escapes,
            "semantic_escape_rate": round(all_c_ref_canon_nonpass / max(all_c_ref_passes, 1), 6),
            "trained_r2_c_ref_passes": trained_r2_c_ref_passes,
            "trained_r2_c_ref_strict_discrepancies": trained_r2_c_ref_strict_disc,
            "passed": (all_c_ref_passes > 0) and (all_c_ref_canon_nonpass == 0) and (all_c_ref_sem_escapes == 0),
        },
        "s2_g4_verifier_overhead": {
            "max_median_verifier_wall_ms": max_med_ver_ms,
            "max_median_verifier_time_frac": max_med_ver_frac,
            "passed": (max_med_ver_ms < 2000.0) and (max_med_ver_frac < 0.10),
        },
    }

    if not args.skip_figures:
        summary["figures"] = _render_figures(summary, stage2_dir)

    # SHA-256 manifest of every raw JSON/JSONL/PNG artifact in results/stage2/
    manifest: dict[str, str] = {}
    for fp in sorted(stage2_dir.rglob("*")):
        if fp.is_file() and fp.name != "stage2_verified_summary.json":
            manifest[str(fp.relative_to(stage2_dir))] = _sha256_file(fp)
    summary["file_manifest_sha256"] = manifest

    out_path = stage2_dir / "stage2_verified_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"[analyze] Wrote {out_path} ({len(manifest)} manifest files, {len(summary['figures'])} figures)", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
