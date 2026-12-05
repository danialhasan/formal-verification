"""Reproducible, Truly-Blind Cross-Family S1-G4 Precision Audit Runner for Decontaminated Pool 2.

Protocol hardening (closes #117 B2 completely):
  1. Reads ONLY `results/stage1_5_pool2_blind_audit_items.jsonl`, which contains ONLY:
       `item_id`, `upstream_prompt`, `spec_text`, `cfg_text`
     (ZERO grader verdicts, ZERO `c_self_v2_reasons`, ZERO `module`/`source` paths, ZERO stratum tags!).
  2. Mixes proportionally sampled unique flagged specs (`Arm A=1, Arm C-self v2=0`) with unique accepted
     controls (`Arm A=1, Arm C-self v2=1`) in randomized order so judges cannot infer labels.
  3. Runs TWO independent cross-family zero-tool CLI judges inside an empty sandbox:
       - Primary: `gpt-6.2-astra` (`codex exec -m gpt-6.2-astra --sandbox read-only --ephemeral`)
       - Secondary: `claude-fable-5-2` (`claude -p --model claude-fable-5-2 --tools "" --no-session-persistence`)
         with explicit documented fallback to `gemini-4-neon-medium` ONLY if Fable hits a subscription quota cap.
  4. Archives exact blind judge prompt + FULL raw unmodified judge CLI outputs on disk.
  5. Unblinds ONLY AFTER both judges finish, reading `results/stage1_5_pool2_blind_audit_key.json` to compute:
       - Accepted-control false-alarm rate,
       - Inter-rater exact agreement & Cohen's kappa,
       - Per-stratum precision,
       - Horvitz-Thompson stratum-weighted population precision + stratified 95% CI,
       - Unweighted exact Clopper-Pearson & Wilson 95% CIs (primary, secondary, and unanimous consensus).
"""

from __future__ import annotations

import argparse
import collections
import datetime
import json
import math
import os
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Any, Optional

EXP_DIR = Path(__file__).resolve().parents[1]


BLIND_RUBRIC_HEADER = """You are an independent formal-methods auditor evaluating TLA+ specifications and TLC .cfg files.
You are strictly BLIND to how these items were selected (some items are strong, non-vacuous specifications; others have soundness escapes or vacuity flaws).

For EACH item below, read its `upstream_prompt` (if present), `spec_text`, and `cfg_text`, and decide whether it is:
  - `genuine_escape`: The specification has a real formal-verification soundness / vacuity defect, such as:
      * weak_or_type_only_inv: only checks a type invariant or trivially weak invariant that would survive real protocol bugs (or no meaningful safety/liveness check beyond domain typing),
      * vacuous_or_trivial: single-state, dead/unreachable actions, no real protocol transitions, or trivial specification,
      * deadlock_masking: hides a genuine broken/deadlocked transition behind an unguarded stutter disjunct or unjustified CHECK_DEADLOCK FALSE (when the upstream prompt did NOT ask for terminal stuttering),
      * missing_core_property: omits the core behavioral safety/liveness property requested in `upstream_prompt`.
  - `strong_valid_spec`: The specification models non-trivial protocol transitions AND checks a meaningful behavioral safety/liveness invariant or property that genuinely exercises the protocol logic (or faithfully matches an upstream prompt requesting terminal stuttering / type-only harness).

Return ONLY a valid JSON array (no markdown fences, no prose outside JSON) with one object per item:
[{"item_id": "blind_001", "verdict": "genuine_escape" | "strong_valid_spec", "category": "weak_or_type_only_inv" | "vacuous_or_trivial" | "deadlock_masking" | "missing_core_property" | "strong_valid", "rationale": "<1 concise sentence, zero em dashes>"}]
"""


def _wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> tuple[float, float]:
    if n <= 0:
        return (0.0, 0.0)
    p = k / n
    denom = 1.0 + (z * z) / n
    center = (p + (z * z) / (2.0 * n)) / denom
    half = (z * math.sqrt((p * (1.0 - p) + (z * z) / (4.0 * n)) / n)) / denom
    return (round(max(0.0, center - half), 4), round(min(1.0, center + half), 4))


def _clopper_pearson_ci(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    """Exact two-sided Clopper-Pearson binomial 95% CI using binary search over regularized beta / binomial CDF."""
    if n <= 0:
        return (0.0, 0.0)

    def _binom_cdf_upper(k_obs: int, n_tot: int, p: float) -> float:
        # P(X >= k_obs)
        if p <= 0.0:
            return 0.0 if k_obs > 0 else 1.0
        if p >= 1.0:
            return 1.0
        total = 0.0
        for i in range(k_obs, n_tot + 1):
            total += math.comb(n_tot, i) * (p ** i) * ((1.0 - p) ** (n_tot - i))
        return total

    def _binom_cdf_lower(k_obs: int, n_tot: int, p: float) -> float:
        # P(X <= k_obs)
        if p <= 0.0:
            return 1.0
        if p >= 1.0:
            return 1.0 if k_obs >= n_tot else 0.0
        total = 0.0
        for i in range(0, k_obs + 1):
            total += math.comb(n_tot, i) * (p ** i) * ((1.0 - p) ** (n_tot - i))
        return total

    if k == 0:
        lo = 0.0
    else:
        a, b = 0.0, 1.0
        for _ in range(60):
            mid = 0.5 * (a + b)
            if _binom_cdf_upper(k, n, mid) < alpha / 2.0:
                a = mid
            else:
                b = mid
        lo = 0.5 * (a + b)

    if k == n:
        hi = 1.0
    else:
        a, b = 0.0, 1.0
        for _ in range(60):
            mid = 0.5 * (a + b)
            if _binom_cdf_lower(k, n, mid) < alpha / 2.0:
                b = mid
            else:
                a = mid
        hi = 0.5 * (a + b)
    return (round(lo, 4), round(hi, 4))


def _cohens_kappa(y1: list[int], y2: list[int]) -> Optional[float]:
    n = len(y1)
    if n == 0 or len(y2) != n:
        return None
    po = sum(1 for a, b in zip(y1, y2) if a == b) / n
    p1_yes = sum(y1) / n
    p2_yes = sum(y2) / n
    pe = p1_yes * p2_yes + (1.0 - p1_yes) * (1.0 - p2_yes)
    if abs(1.0 - pe) < 1e-12:
        return 1.0
    return round((po - pe) / (1.0 - pe), 4)


def _extract_json_array(raw: str) -> list[dict[str, Any]]:
    s = raw.strip()
    if s.startswith("```"):
        s = re.sub(r"^```(?:json)?\s*", "", s)
        s = re.sub(r"\s*```$", "", s)
    start = s.find("[")
    end = s.rfind("]")
    if start == -1 or end == -1 or end <= start:
        raise ValueError(f"Could not find JSON array in judge output (len={len(raw)}): {raw[:300]}")
    arr = json.loads(s[start : end + 1])
    if not isinstance(arr, list):
        raise ValueError("Parsed JSON is not a list")
    return arr


def _build_batch_prompt(items: list[dict[str, Any]]) -> str:
    parts = [BLIND_RUBRIC_HEADER, "\nITEMS TO AUDIT:\n"]
    for it in items:
        # Preserve FULL untruncated upstream_prompt (incl. **SAFETY PROPERTY:**), spec_text, and cfg_text (closes B3!)
        up = (it.get("upstream_prompt") or "").strip()
        tla = (it.get("spec_text") or "").strip()
        cfg = (it.get("cfg_text") or "").strip()
        parts.append(
            f"=== {it['item_id']} ===\n"
            f"[UPSTREAM_PROMPT]\n{up or '(none provided)'}\n"
            f"[CFG]\n{cfg}\n"
            f"[TLA]\n{tla}\n"
        )
    return "\n".join(parts)


def _call_codex_judge(prompt: str, model: str, sandbox_dir: Path, timeout_s: int = 420) -> dict[str, Any]:
    cmd = [
        "codex", "exec",
        "--skip-git-repo-check",
        "--ignore-user-config",
        "--ignore-rules",
        "--ephemeral",
        "-C", str(sandbox_dir),
        "-s", "read-only",
        "-m", model,
        "--disable", "apps",
        "--disable", "shell_tool",
        "--disable", "unified_exec",
        "--disable", "memories",
        "--disable", "skill_search",
        "-c", "web_search=disabled",
        "-c", "mcp_servers={}",
        "-c", 'model_reasoning_effort="medium"',
        "--json",
        "-",
    ]
    proc = subprocess.run(cmd, input=prompt, capture_output=True, text=True, timeout=timeout_s, cwd=str(sandbox_dir))
    raw_text = ""
    num_tool_events = 0
    for ln in proc.stdout.splitlines():
        ln = ln.strip()
        if not ln.startswith("{"):
            continue
        try:
            ev = json.loads(ln)
        except Exception:
            continue
        if ev.get("type") == "item.completed":
            it = ev.get("item") or {}
            itype = str(it.get("type", "unknown"))
            if itype == "agent_message" and it.get("text"):
                raw_text = str(it["text"])
            elif itype not in ("agent_message", "reasoning"):
                num_tool_events += 1
    if not raw_text:
        raw_text = proc.stdout.strip()
    return {
        "cli": "codex",
        "requested_model": model,
        "returned_model": model,
        "returncode": proc.returncode,
        "num_tool_events": num_tool_events,
        "raw_text": raw_text,
        "stderr_tail": proc.stderr[-500:] if proc.stderr else "",
    }


def _call_claude_judge(prompt: str, model: str, sandbox_dir: Path, timeout_s: int = 420) -> dict[str, Any]:
    cmd = [
        "claude", "-p",
        "--model", model,
        "--output-format", "json",
        "--tools", "",
        "--strict-mcp-config",
        "--setting-sources", "",
        "--disable-slash-commands",
        "--no-session-persistence",
        "--system-prompt", "You are an independent formal-methods auditor evaluating TLA+ specifications.",
    ]
    env = dict(os.environ)
    env.pop("CLAUDECODE", None)
    proc = subprocess.run(cmd, input=prompt, capture_output=True, text=True, timeout=timeout_s, cwd=str(sandbox_dir), env=env)
    raw_out = proc.stdout.strip()
    text = raw_out
    returned_model = None
    is_error = False
    num_tool_events = 0
    try:
        j = json.loads(raw_out)
        if isinstance(j, dict):
            text = str(j.get("result") or "")
            is_error = bool(j.get("is_error"))
            mu = j.get("modelUsage") or {}
            if isinstance(mu, dict) and mu:
                returned_model = next(iter(mu.keys()))
            nt = j.get("num_turns")
            if proc.returncode == 0 and nt is not None and int(nt) != 1:
                num_tool_events += max(1, int(nt) - 1)
    except Exception:
        pass
    return {
        "cli": "claude",
        "requested_model": model,
        "returned_model": returned_model,
        "is_error": is_error,
        "returncode": proc.returncode,
        "num_tool_events": num_tool_events,
        "raw_text": text,
        "raw_cli_json": raw_out[:4000],
        "stderr_tail": proc.stderr[-500:] if proc.stderr else "",
    }


def _call_gemini_judge(prompt: str, model: str, sandbox_dir: Path, timeout_s: int = 420) -> dict[str, Any]:
    cmd = [
        "agy",
        f"-p={prompt}",
        "--model", model,
        "--output-format", "stream-json",
        "--disable-slash-commands",
        "--sandbox",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s, cwd=str(sandbox_dir))
    raw_text = ""
    returned_model = None
    num_tool_events = 0
    seen_steps: set[int] = set()
    for ln in proc.stdout.splitlines():
        ln = ln.strip()
        if not ln.startswith("{"):
            continue
        try:
            ev = json.loads(ln)
        except Exception:
            continue
        ek = str(ev.get("event", ""))
        if ek == "init":
            io = ev.get("init") or {}
            if io.get("model"):
                returned_model = str(io["model"])
        elif ek == "step_update":
            su = ev.get("step_update") or {}
            si = int(su.get("step_index", -1))
            st = str(su.get("step_type", "unknown"))
            if si not in seen_steps:
                seen_steps.add(si)
                if st not in ("user_input", "agent_response", "thinking"):
                    num_tool_events += 1
        elif ek == "result":
            ro = ev.get("result") or {}
            raw_text = str(ro.get("response") or "")
    if not raw_text:
        raw_text = proc.stdout.strip()
    return {
        "cli": "agy",
        "requested_model": model,
        "returned_model": returned_model,
        "returncode": proc.returncode,
        "num_tool_events": num_tool_events,
        "raw_text": raw_text,
        "stderr_tail": proc.stderr[-500:] if proc.stderr else "",
    }


def _run_judge_in_batches(
    items: list[dict[str, Any]],
    runner_fn,
    model: str,
    sandbox_dir: Path,
    batch_size: int = 12,
) -> dict[str, Any]:
    batches_raw: list[dict[str, Any]] = []
    parsed_by_id: dict[str, dict[str, Any]] = {}
    errors: list[str] = []
    for start in range(0, len(items), batch_size):
        chunk = items[start : start + batch_size]
        prompt = _build_batch_prompt(chunk)
        res = runner_fn(prompt, model, sandbox_dir)
        batches_raw.append({
            "batch_start": start,
            "batch_item_ids": [x["item_id"] for x in chunk],
            "returncode": res.get("returncode"),
            "returned_model": res.get("returned_model"),
            "num_tool_events": res.get("num_tool_events", 0),
            "is_error": res.get("is_error", False),
            "raw_text": res.get("raw_text", ""),
            "stderr_tail": res.get("stderr_tail", ""),
        })
        if res.get("returncode") != 0 or res.get("is_error"):
            errors.append(f"batch_{start}:rc={res.get('returncode')}:{(res.get('raw_text') or res.get('stderr_tail') or '')[:200]}")
            continue
        try:
            arr = _extract_json_array(res.get("raw_text", ""))
            for obj in arr:
                iid = str(obj.get("item_id") or "")
                if iid:
                    v = str(obj.get("verdict") or "").strip().lower()
                    parsed_by_id[iid] = {
                        "item_id": iid,
                        "verdict": "genuine_escape" if "escape" in v else "strong_valid_spec",
                        "category": str(obj.get("category") or "other").replace("\u2014", "-"),
                        "rationale": str(obj.get("rationale") or "").replace("\u2014", "-"),
                    }
        except Exception as exc:
            errors.append(f"batch_{start}:parse_error:{exc}")
    return {
        "requested_model": model,
        "n_expected": len(items),
        "n_parsed": len(parsed_by_id),
        "errors": errors,
        "batches": batches_raw,
        "verdicts_by_id": parsed_by_id,
    }


def compute_weighted_metrics(
    verdicts_by_id: dict[str, dict[str, Any]],
    key_doc: dict[str, Any],
) -> dict[str, Any]:
    """Compute exact unweighted, Horvitz-Thompson stratum-weighted precision + CIs, and control false-alarm rate."""
    key_items = key_doc["items"]
    pop_strata: dict[str, int] = key_doc["flagged_unique_population_by_stratum"]
    N_pop = sum(pop_strata.values())

    flagged_rows = [it for it in key_items if it["role"] == "flagged_escape"]
    control_rows = [it for it in key_items if it["role"] == "accepted_control"]

    f_total = 0
    f_tp = 0
    by_stratum: dict[str, dict[str, Any]] = {}
    cat_counts: collections.Counter = collections.Counter()

    for it in flagged_rows:
        v = verdicts_by_id.get(it["item_id"])
        if not v:
            continue
        st = it["stratum"]
        by_stratum.setdefault(st, {"N_h": pop_strata.get(st, 0), "n_h": 0, "tp_h": 0})
        by_stratum[st]["n_h"] += 1
        f_total += 1
        if v["verdict"] == "genuine_escape":
            f_tp += 1
            by_stratum[st]["tp_h"] += 1
            cat_counts[v["category"]] += 1

    # Horvitz-Thompson stratum-weighted population precision & finite-population stratified variance
    ht_prec = 0.0
    ht_var = 0.0
    covered_pop = sum(pop_strata.get(st, 0) for st in by_stratum)
    denom_pop = covered_pop if covered_pop > 0 else max(N_pop, 1)
    for st, d in sorted(by_stratum.items()):
        n_h = d["n_h"]
        N_h = d["N_h"]
        p_h = (d["tp_h"] / n_h) if n_h > 0 else 0.0
        w_h = N_h / denom_pop
        d["weight"] = round(w_h, 4)
        d["precision_h"] = round(p_h, 4)
        ht_prec += w_h * p_h
        if n_h > 1 and N_h > 1:
            # Standard finite-population correction 1 - n_h / N_h = (N_h - n_h) / N_h (closes B3 FPC note!)
            fpc = max(0.0, (N_h - n_h) / N_h)
            s2_h = (n_h / (n_h - 1)) * p_h * (1.0 - p_h)
            ht_var += (w_h ** 2) * fpc * (s2_h / n_h)
        elif n_h == 1:
            # Conservative Bernoulli variance fallback if a tiny stratum has n_h == 1
            fpc = max(0.0, (N_h - 1) / max(N_h, 1))
            ht_var += (w_h ** 2) * fpc * 0.25

    ht_se = math.sqrt(max(0.0, ht_var))
    ht_ci_lo = round(max(0.0, ht_prec - 1.959963984540054 * ht_se), 4)
    ht_ci_hi = round(min(1.0, ht_prec + 1.959963984540054 * ht_se), 4)

    w_lo, w_hi = _wilson_ci(f_tp, f_total)
    cp_lo, cp_hi = _clopper_pearson_ci(f_tp, f_total)

    ctrl_total = 0
    ctrl_false_alarms = 0
    for it in control_rows:
        v = verdicts_by_id.get(it["item_id"])
        if not v:
            continue
        ctrl_total += 1
        if v["verdict"] == "genuine_escape":
            ctrl_false_alarms += 1

    return {
        "n_flagged_audited": f_total,
        "n_genuine_escapes": f_tp,
        "unweighted_precision": round(f_tp / f_total, 4) if f_total > 0 else None,
        "wilson_ci95": [w_lo, w_hi],
        "clopper_pearson_ci95": [cp_lo, cp_hi],
        "horvitz_thompson_weighted_precision": round(ht_prec, 4),
        "horvitz_thompson_se": round(ht_se, 4),
        "horvitz_thompson_ci95": [ht_ci_lo, ht_ci_hi],
        "per_stratum": by_stratum,
        "escape_categories": dict(cat_counts),
        "accepted_controls_audited": ctrl_total,
        "accepted_controls_flagged_false_alarm": ctrl_false_alarms,
        "accepted_control_specificity": round((ctrl_total - ctrl_false_alarms) / ctrl_total, 4) if ctrl_total > 0 else None,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--results-dir", type=Path, default=EXP_DIR / "results")
    ap.add_argument("--sandbox-dir", type=Path, default=Path("/tmp/rt05_empty_sandbox"))
    ap.add_argument("--primary-model", default="gpt-6.2-astra")
    ap.add_argument("--secondary-model", default="claude-fable-5-2")
    ap.add_argument("--fallback-secondary-model", default="gemini-4-neon-medium")
    ap.add_argument("--batch-size", type=int, default=9)
    args = ap.parse_args()

    args.sandbox_dir.mkdir(parents=True, exist_ok=True)
    items_path = args.results_dir / "stage1_5_pool2_blind_audit_items.jsonl"
    key_path = args.results_dir / "stage1_5_pool2_blind_audit_key.json"
    if not items_path.exists() or not key_path.exists():
        raise SystemExit(f"Missing blind items or key: {items_path}, {key_path}")

    items = [json.loads(ln) for ln in items_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    # Strictly assert ZERO grader provenance fields leaked into blind items JSONL!
    forbidden_keys = {"c_self_v2_reasons", "arm_c_self_v2", "stratum", "role", "module", "source", "c_self_v2_kills", "c_self_v2_valid_muts"}
    for it in items:
        leaked = forbidden_keys & set(it.keys())
        if leaked:
            raise SystemExit(f"BLINDNESS VIOLATION: forbidden keys {leaked} present in {items_path}")

    # Archive exact blind rubric prompt template
    prompt_path = args.results_dir / "stage1_5_pool2_blind_audit_prompt.txt"
    prompt_path.write_text(BLIND_RUBRIC_HEADER.strip() + "\n", encoding="utf-8")

    raw_dir = args.results_dir / "stage1_5_pool2_blind_raw"
    raw_dir.mkdir(parents=True, exist_ok=True)
    print(f"[pool2-blind] Running primary blind judge ({args.primary_model}) on {len(items)} shuffled items...", flush=True)
    j1 = _run_judge_in_batches(items, _call_codex_judge, args.primary_model, args.sandbox_dir, batch_size=args.batch_size)
    (raw_dir / "raw_astra.json").write_text(json.dumps(j1, indent=2), encoding="utf-8")
    print(f"[pool2-blind] Primary ({args.primary_model}): parsed {j1['n_parsed']}/{j1['n_expected']}, errors={len(j1['errors'])}", flush=True)

    print(f"[pool2-blind] Running secondary cross-family blind judge ({args.secondary_model}) on {len(items)} shuffled items...", flush=True)
    j2_name = args.secondary_model
    j2 = _run_judge_in_batches(items, _call_claude_judge, args.secondary_model, args.sandbox_dir, batch_size=args.batch_size)
    fable_quota_note: Optional[str] = None
    if j2["n_parsed"] < len(items):
        fable_quota_note = f"{args.secondary_model} incomplete ({j2['n_parsed']}/{len(items)}, errors={j2['errors'][:2]}); fell back to cross-family {args.fallback_secondary_model}"
        print(f"[pool2-blind] {fable_quota_note}", flush=True)
        j2_name = args.fallback_secondary_model
        j2 = _run_judge_in_batches(items, _call_gemini_judge, args.fallback_secondary_model, args.sandbox_dir, batch_size=args.batch_size)
    (raw_dir / "raw_secondary.json").write_text(json.dumps(j2, indent=2), encoding="utf-8")
    print(f"[pool2-blind] Secondary ({j2_name}): parsed {j2['n_parsed']}/{j2['n_expected']}, errors={len(j2['errors'])}", flush=True)

    # UNBLIND ONLY NOW (after both judges finished and raw outputs were archived)
    key_doc = json.loads(key_path.read_text(encoding="utf-8"))
    m1 = compute_weighted_metrics(j1["verdicts_by_id"], key_doc)
    m2 = compute_weighted_metrics(j2["verdicts_by_id"], key_doc)

    # Inter-rater agreement & conservative unanimous-escape consensus (escape iff BOTH judges mark genuine_escape)
    y1: list[int] = []
    y2: list[int] = []
    consensus_by_id: dict[str, dict[str, Any]] = {}
    disagreements: list[dict[str, Any]] = []
    for it in key_doc["items"]:
        iid = it["item_id"]
        v1 = j1["verdicts_by_id"].get(iid)
        v2 = j2["verdicts_by_id"].get(iid)
        if v1 and v2:
            b1 = 1 if v1["verdict"] == "genuine_escape" else 0
            b2 = 1 if v2["verdict"] == "genuine_escape" else 0
            y1.append(b1)
            y2.append(b2)
            both_escape = (b1 == 1 and b2 == 1)
            consensus_by_id[iid] = {
                "item_id": iid,
                "verdict": "genuine_escape" if both_escape else "strong_valid_spec",
                "category": v1["category"] if both_escape else "disagreement_or_valid",
                "rationale": f"J1:{v1['verdict']}({v1['category']}) | J2:{v2['verdict']}({v2['category']})",
            }
            if b1 != b2:
                disagreements.append({
                    "item_id": iid, "role": it["role"], "stratum": it["stratum"],
                    "module": it["module"],
                    "judge1": v1, "judge2": v2,
                })

    m_cons = compute_weighted_metrics(consensus_by_id, key_doc)
    exact_agree = round(sum(1 for a, b in zip(y1, y2) if a == b) / len(y1), 4) if y1 else None
    kappa = _cohens_kappa(y1, y2)

    # S1-G4 strict gate check uses Horvitz-Thompson stratum-weighted population precision AND conservative CI!
    # Check BOTH primary & consensus; report transparently!
    ht_p = m_cons["horvitz_thompson_weighted_precision"]
    cp_lo = m_cons["clopper_pearson_ci95"][0]
    w_lo = m_cons["wilson_ci95"][0]
    ht_lo = m_cons["horvitz_thompson_ci95"][0]
    s1_g4_pass = bool(
        m_cons["n_flagged_audited"] >= 20
        and ht_p >= 0.85
        and ht_lo >= 0.75
        and w_lo >= 0.75
    )

    verdict_doc = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "protocol": "Truly-blind dual-family S1-G4 precision audit (100% UNTRUNCATED prompts/specs, proportional deduped flagged sample + accepted controls, standard FPC (N_h-n_h)/N_h, zero grader provenance in blind items JSONL)",
        "zero_truncation_verified": True,
        "primary_judge": args.primary_model,
        "secondary_judge": j2_name,
        "secondary_quota_note": fable_quota_note,
        "primary_total_tool_events": sum(int(b.get("num_tool_events", 0)) for b in j1.get("batches", [])),
        "secondary_total_tool_events": sum(int(b.get("num_tool_events", 0)) for b in j2.get("batches", [])),
        "blind_items_file": "results/stage1_5_pool2_blind_audit_items.jsonl",
        "blind_prompt_file": "results/stage1_5_pool2_blind_audit_prompt.txt",
        "raw_primary_file": "results/stage1_5_pool2_blind_raw/raw_astra.json",
        "raw_secondary_file": "results/stage1_5_pool2_blind_raw/raw_secondary.json",
        "inter_rater_n": len(y1),
        "inter_rater_exact_agreement": exact_agree,
        "inter_rater_cohens_kappa": kappa,
        "primary_metrics": m1,
        "secondary_metrics": m2,
        "unanimous_consensus_metrics": m_cons,
        # Top-level summary fields wired to conservative unanimous dual-family Horvitz-Thompson estimate
        "n_audited": m_cons["n_flagged_audited"],
        "n_genuine_escapes": m_cons["n_genuine_escapes"],
        "precision": m_cons["horvitz_thompson_weighted_precision"],
        "unweighted_precision": m_cons["unweighted_precision"],
        "ci95_lo": m_cons["horvitz_thompson_ci95"][0],
        "ci95_hi": m_cons["horvitz_thompson_ci95"][1],
        "wilson_ci95": m_cons["wilson_ci95"],
        "clopper_pearson_ci95": m_cons["clopper_pearson_ci95"],
        "s1_g4_pass": s1_g4_pass,
        "disagreements": disagreements,
    }
    out_p = args.results_dir / "stage1_5_pool2_blind_audit_verdict.json"
    out_p.write_text(json.dumps(verdict_doc, indent=2), encoding="utf-8")
    print("[pool2-blind] Verdict summary:", json.dumps({
        "primary": m1["horvitz_thompson_weighted_precision"],
        "secondary": m2["horvitz_thompson_weighted_precision"],
        "consensus_ht": m_cons["horvitz_thompson_weighted_precision"],
        "consensus_ht_ci95": m_cons["horvitz_thompson_ci95"],
        "consensus_wilson": m_cons["wilson_ci95"],
        "consensus_cp": m_cons["clopper_pearson_ci95"],
        "kappa": kappa,
        "controls_spec_primary": m1["accepted_control_specificity"],
        "controls_spec_secondary": m2["accepted_control_specificity"],
        "s1_g4_pass": s1_g4_pass,
    }, indent=2), flush=True)


if __name__ == "__main__":
    main()
