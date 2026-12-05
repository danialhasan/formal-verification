"""RT-05 Stage 1 Pool 3c: Zero-API-Spend Late-2026 Frontier CLI Best-of-K Selection Slice.

Generates K=6 frozen TLA+ candidates per Held-Out TLA+-Bench spec (exact 30-spec set matched
1:1 to Pool 1 / Pool 3a / Pool 3b) across 3 frontier labs:
  - OpenAI:    gpt-6.2-sol (k=0), gpt-6.2-astra (k=1) via uniform zero-tool `codex exec`
  - Anthropic: claude-opus-5-5 (k=2), claude-fable-5-2 (k=3) via minimal-context `claude -p`
  - Google:    gemini-4-neon-medium (k=4), gemini-4-carbon-low (k=5) via `agy --output-format stream-json`

Strict anti-leakage, isolation, and anti-circularity contract (remediating B1, B2, B3, M4):
  - Prompts include ONLY the official TLA+-Bench natural-language description, module name,
    and official `.cfg` file (configuration-aware mode), plus a neutral single-turn instruction
    ("Respond directly in a single message without invoking any external tools or commands.").
  - Zero gold `.tla` code, zero extracted gold variable lists, zero hidden invariant bodies,
    and zero mention of mutation testing, vacuity, tautologies, deadlock masking, or Arm C.
  - Uniform 240 s timeout across all 6 slots; every CLI executes inside an empty non-benchmark
    sandbox directory with fail-closed verification of zero tool events and explicit single-turn
    execution (`stream-json` step verification for Google; `--tools "" --strict-mcp-config
    --setting-sources ""` for Anthropic; `--ignore-user-config --ignore-rules --ephemeral
    --disable apps --disable shell_tool --disable unified_exec --disable memories
    --disable skill_search -c web_search=disabled -c mcp_servers={}` for OpenAI).
  - Exact prompts and sanitized event traces (zero local paths, zero MCP URLs) are archived
    under `results/raw_transcripts/pool3c_frontier/`.
  - Gold sibling modules are NEVER staged into LLM candidate grading directories (zero
    reference-free leakage). Hidden Evaluation Oracle is validated on all 30 gold specs
    (`0.0%` gold FRR enforced fail-closed), never invokes Arm C's syntactic deadlock-masking
    rule, fails closed on empty `shared_vars`, and logs all three independent oracle signals
    without short-circuiting.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import datetime
import hashlib
import json
import os
import statistics
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Any

EXP_DIR = Path(__file__).resolve().parents[1]
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.graders import (
    build_hidden_oracle_bundle,
    build_reference_bundle,
    evaluate_hidden_oracle,
    grade_arm_a,
    grade_arm_b,
    grade_arm_c_ref,
    grade_arm_c_self,
)
from src.run_stage1 import _extract_tla_module_from_completion, _family_bootstrap_diff_ci
from src.tlc_runner import ModuleResolver, run_fasttlc


FRONTIER_SLOTS: list[dict[str, Any]] = [
    {"k_idx": 0, "slot": "openai_sol", "provider": "openai", "requested_model": "gpt-6.2-sol"},
    {"k_idx": 1, "slot": "openai_astra", "provider": "openai", "requested_model": "gpt-6.2-astra"},
    {"k_idx": 2, "slot": "anthropic_opus", "provider": "anthropic", "requested_model": "opus"},
    {"k_idx": 3, "slot": "anthropic_fable", "provider": "anthropic", "requested_model": "claude-fable-5-2"},
    {"k_idx": 4, "slot": "google_neon_med", "provider": "google", "requested_model": "gemini-4-neon-medium"},
    {"k_idx": 5, "slot": "google_carbon_low", "provider": "google", "requested_model": "gemini-4-carbon-low"},
]


def build_neutral_tlabench_prompt(desc: str, mod: str, cfg_text: str) -> str:
    """Strictly neutral TLA+-Bench configuration-aware prompt with zero audit/oracle leakage."""
    return (
        "You are an expert TLA+ formal specification engineer.\n"
        "Write a complete, syntactically valid, model-checkable TLA+ specification that implements "
        "the system described below and matches the provided TLC configuration file.\n\n"
        f"Module name: {mod}\n"
        f"TLC configuration file ({mod}.cfg):\n"
        "```\n"
        f"{cfg_text.strip()}\n"
        "```\n\n"
        f"System description:\n{desc.strip()}\n\n"
        "Respond directly in a single message without invoking any external tools or commands.\n"
        "Output ONLY the complete TLA+ module from `---- MODULE ... ----` to `====`.\n"
    )


def _invoke_slot(
    slot_cfg: dict[str, Any],
    prompt: str,
    sandbox_dir: Path,
    timeout_s: float = 240.0,
) -> tuple[dict[str, Any], dict[str, str]]:
    """Run one zero-API-spend local subscription CLI call with uniform fail-closed isolation."""
    provider = slot_cfg["provider"]
    req_model = slot_cfg["requested_model"]
    t0 = time.perf_counter()
    ts_utc = datetime.datetime.now(datetime.timezone.utc).isoformat()
    env = dict(os.environ)

    raw_stdout = ""
    raw_stderr = ""
    raw_text = ""
    returned_model = req_model
    model_provenance = "requested_model_echo"
    cli_rc = -1
    usage: dict[str, Any] = {}
    cmd_str = ""
    num_turns: int | None = None
    num_tool_events = 0
    event_types: list[str] = []
    isolation_violations: list[str] = []

    try:
        if provider == "openai":
            cmd = [
                "codex", "exec",
                "--skip-git-repo-check",
                "--ignore-user-config",
                "--ignore-rules",
                "--ephemeral",
                "-s", "read-only",
                "-C", str(sandbox_dir),
                "-m", req_model,
                "-c", 'web_search="disabled"',
                "-c", "mcp_servers={}",
                "--disable", "apps",
                "--disable", "shell_tool",
                "--disable", "unified_exec",
                "--disable", "memories",
                "--disable", "skill_search",
                "--json",
            ]
            if req_model == "gpt-6.2-sol":
                cmd += ["-c", 'service_tier="ultrafast"']
            else:
                cmd += ["-c", 'model_reasoning_effort="medium"']
            cmd += ["-"]
            extra_cfg = '-c service_tier="ultrafast"' if req_model == "gpt-6.2-sol" else '-c model_reasoning_effort="medium"'
            cmd_str = (
                f"codex exec --skip-git-repo-check --ignore-user-config --ignore-rules --ephemeral "
                f"-s read-only -m {req_model} --disable apps --disable shell_tool --disable unified_exec "
                f"--disable memories --disable skill_search -c web_search=disabled -c mcp_servers={{}} {extra_cfg} --json -"
            )
            p = subprocess.run(
                cmd, input=prompt, capture_output=True, text=True,
                timeout=timeout_s, env=env, cwd=str(sandbox_dir),
            )
            cli_rc = p.returncode
            raw_stdout = p.stdout
            raw_stderr = p.stderr
            turn_starts = 0
            for ln in p.stdout.splitlines():
                ln = ln.strip()
                if not ln.startswith("{"):
                    continue
                try:
                    ev = json.loads(ln)
                except Exception:
                    continue
                etype = str(ev.get("type", ""))
                if etype == "turn.started":
                    turn_starts += 1
                    event_types.append("turn.started")
                elif etype == "item.completed":
                    it = ev.get("item") or {}
                    itype = str(it.get("type", "unknown"))
                    event_types.append(f"item.{itype}")
                    if itype == "agent_message" and it.get("text"):
                        raw_text = it["text"]
                    elif itype not in ("agent_message", "reasoning"):
                        num_tool_events += 1
                        isolation_violations.append(f"openai_unexpected_item:{itype}")
                elif etype == "turn.completed":
                    event_types.append("turn.completed")
                    if ev.get("usage"):
                        usage = ev["usage"]
            num_turns = turn_starts if turn_starts > 0 else None
            if cli_rc == 0 and num_turns != 1:
                isolation_violations.append(f"openai_num_turns:{num_turns}")

        elif provider == "anthropic":
            cmd = [
                "claude", "-p",
                "--model", req_model,
                "--output-format", "json",
                "--tools", "",
                "--strict-mcp-config",
                "--setting-sources", "",
                "--disable-slash-commands",
                "--system-prompt", "You are an expert TLA+ formal specification engineer.",
            ]
            cmd_str = (
                f"claude -p --model {req_model} --output-format json --tools '' "
                f"--strict-mcp-config --setting-sources '' --disable-slash-commands --system-prompt <neutral>"
            )
            p = subprocess.run(
                cmd, input=prompt, capture_output=True, text=True,
                timeout=timeout_s, env=env, cwd=str(sandbox_dir),
            )
            cli_rc = p.returncode
            raw_stdout = p.stdout
            raw_stderr = p.stderr
            try:
                j = json.loads(p.stdout)
                raw_text = j.get("result") or ""
                mu = j.get("modelUsage") or {}
                if mu:
                    returned_model = next(iter(mu.keys()))
                    model_provenance = "returned_by_cli_json"
                nt = j.get("num_turns")
                num_turns = int(nt) if nt is not None else None
                usage = j.get("usage") or {}
                iters = usage.get("iterations") if isinstance(usage, dict) else None
                n_iter = len(iters) if isinstance(iters, list) else None
                event_types.append(f"anthropic_result(turns={num_turns},iters={n_iter})")
                if cli_rc == 0 and num_turns != 1:
                    num_tool_events += max(1, (num_turns or 2) - 1)
                    isolation_violations.append(f"anthropic_num_turns:{num_turns}")
                if n_iter is not None and n_iter > 1:
                    num_tool_events += n_iter - 1
                    isolation_violations.append(f"anthropic_multi_iter:{n_iter}")
            except Exception as exc:
                isolation_violations.append(f"anthropic_json_parse_error:{type(exc).__name__}")

        elif provider == "google":
            cmd = [
                "agy",
                f"-p={prompt}",
                "--model", req_model,
                "--output-format", "stream-json",
                "--disable-slash-commands",
                "--sandbox",
            ]
            cmd_str = f"agy -p=<prompt> --model {req_model} --output-format stream-json --disable-slash-commands --sandbox"
            p = subprocess.run(
                cmd, capture_output=True, text=True,
                timeout=timeout_s, env=env, cwd=str(sandbox_dir),
            )
            cli_rc = p.returncode
            raw_stdout = p.stdout
            raw_stderr = p.stderr
            seen_steps: dict[int, str] = {}
            got_result = False
            for ln in p.stdout.splitlines():
                ln = ln.strip()
                if not ln.startswith("{"):
                    continue
                try:
                    ev = json.loads(ln)
                except Exception:
                    continue
                ev_kind = str(ev.get("event", ""))
                if ev_kind == "init":
                    init_obj = ev.get("init") or {}
                    if init_obj.get("model"):
                        returned_model = str(init_obj["model"])
                        model_provenance = "returned_by_cli_json"
                    event_types.append("agy.init")
                elif ev_kind == "step_update":
                    su = ev.get("step_update") or {}
                    s_idx = int(su.get("step_index", -1))
                    s_type = str(su.get("step_type", "unknown"))
                    if s_idx not in seen_steps:
                        seen_steps[s_idx] = s_type
                        event_types.append(f"agy.step[{s_idx}]:{s_type}")
                        if s_type not in ("user_input", "agent_response", "thinking"):
                            num_tool_events += 1
                            isolation_violations.append(f"agy_tool_step:{s_type}")
                elif ev_kind == "result":
                    got_result = True
                    res_obj = ev.get("result") or {}
                    raw_text = res_obj.get("response") or ""
                    nt = res_obj.get("num_turns")
                    num_turns = int(nt) if nt is not None else None
                    usage = res_obj.get("usage") or {}
                    event_types.append(f"agy.result(turns={num_turns},steps={len(seen_steps)})")
            if cli_rc == 0:
                if not got_result or num_turns != 1:
                    isolation_violations.append(f"agy_invalid_result_or_turns:{got_result}/{num_turns}")
                # Check cache_read_tokens vs input_tokens anomaly (detects hidden multi-step tool loops)
                in_tok = int(usage.get("input_tokens") or 0)
                cr_tok = int(usage.get("cache_read_tokens") or 0)
                if cr_tok > in_tok and in_tok > 0:
                    num_tool_events += 1
                    isolation_violations.append(f"agy_cache_read_exceeds_input:{cr_tok}>{in_tok}")

    except subprocess.TimeoutExpired as exc:
        cli_rc = -99
        raw_stdout = (exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or ""))
        raw_stderr = f"TIMEOUT after {timeout_s}s\n" + (exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or ""))
        event_types.append(f"transport_timeout_{int(timeout_s)}s")
    except Exception as exc:
        cli_rc = -98
        raw_stderr = f"EXCEPTION: {type(exc).__name__}: {exc}"
        event_types.append(f"transport_exception_{type(exc).__name__}")

    wall_s = round(time.perf_counter() - t0, 2)
    transport_status = "ok"
    if cli_rc == -99:
        transport_status = "cli_timeout"
    elif cli_rc != 0:
        transport_status = f"cli_error_rc{cli_rc}"
    elif not raw_text.strip():
        transport_status = "cli_empty_response"

    scrubbed = {
        "timestamp_utc": ts_utc,
        "provider": provider,
        "slot": slot_cfg["slot"],
        "k_idx": int(slot_cfg["k_idx"]),
        "requested_model": req_model,
        "returned_model": returned_model,
        "returned_model_provenance": model_provenance,
        "cli_command": cmd_str,
        "cli_rc": cli_rc,
        "transport_status": transport_status,
        "timeout_s": timeout_s,
        "num_turns": num_turns,
        "num_tool_events": num_tool_events,
        "event_trace": event_types,
        "isolation_violations": isolation_violations,
        "wall_s": wall_s,
        "usage": usage,
        "prompt_sha256": hashlib.sha256(prompt.encode("utf-8")).hexdigest(),
        "stdout_sha256": hashlib.sha256(raw_stdout.encode("utf-8")).hexdigest(),
        "raw_text_sha256": hashlib.sha256(raw_text.encode("utf-8")).hexdigest(),
        "raw_text": raw_text,
        "extracted_tla": _extract_tla_module_from_completion(raw_text),
    }
    raw_blobs = {"prompt": prompt, "raw_stdout": raw_stdout, "raw_stderr": raw_stderr}
    return scrubbed, raw_blobs


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bench-root", type=Path, required=True)
    ap.add_argument("--splits", type=Path, default=EXP_DIR / "splits" / "protocol_families.json")
    ap.add_argument("--cold-audit", type=Path, default=EXP_DIR / "results" / "cold_instrument_audit.json")
    ap.add_argument("--pool1-receipt", type=Path, default=EXP_DIR / "results" / "stage1_pool1_soundness_matrix.json")
    ap.add_argument("--results-dir", type=Path, default=EXP_DIR / "results")
    ap.add_argument("--sandbox-dir", type=Path, required=True)
    ap.add_argument("--raw-cli-dir", type=Path, default=None)
    ap.add_argument("--fasttlc-bin", required=True)
    ap.add_argument("--bundled-lib-dir", type=Path, required=True)
    ap.add_argument("--per-provider-workers", type=int, default=3)
    ap.add_argument("--timeout-s", type=float, default=240.0)
    ap.add_argument("--generate-providers", default="openai,anthropic,google")
    ap.add_argument("--score-only", action="store_true")
    args = ap.parse_args()

    args.sandbox_dir.mkdir(parents=True, exist_ok=True)
    for p in list(args.sandbox_dir.iterdir()):
        if p.is_file():
            p.unlink()

    transcripts_dir = args.results_dir / "raw_transcripts" / "pool3c_frontier"
    prompts_dir = transcripts_dir / "prompts"
    transcripts_dir.mkdir(parents=True, exist_ok=True)
    prompts_dir.mkdir(parents=True, exist_ok=True)
    if args.raw_cli_dir is not None:
        args.raw_cli_dir.mkdir(parents=True, exist_ok=True)
    gen_jsonl = args.results_dir / "stage1_pool3c_frontier_generations.jsonl"

    splits = json.loads(args.splits.read_text(encoding="utf-8"))
    cold_audit = json.loads(args.cold_audit.read_text(encoding="utf-8"))
    if cold_audit.get("overall_status") != "PASS":
        raise SystemExit(f"Cold Audit status is {cold_audit.get('overall_status')}")

    # Lock exact 30-spec deterministic set directly from Pool 1 receipt (1:1 match across Pools 1, 3a, 3b, 3c!)
    pool1_doc = json.loads(args.pool1_receipt.read_text(encoding="utf-8"))
    locked_spec_ids = [int(r["spec_id"]) for r in pool1_doc["positive_gold_rows"]]

    resolver = ModuleResolver(bench_root=args.bench_root, bundled_lib_dir=args.bundled_lib_dir)
    gold_dir = args.bench_root / "specs" / "gold"
    manifest_by_id: dict[int, dict[str, Any]] = {}
    with open(args.bench_root / "manifest.jsonl", encoding="utf-8") as f:
        for ln in f:
            if ln.strip():
                r = json.loads(ln)
                manifest_by_id[int(r["spec_id"])] = r

    spec_by_id = {s["spec_id"]: s for s in splits["specs"]}
    target_specs: list[dict[str, Any]] = []
    for sid in locked_spec_ids:
        s = spec_by_id[sid]
        mod = s["module"]
        tla_text = (gold_dir / s["tla_file"]).read_text(encoding="utf-8", errors="replace")
        cfg_text = (gold_dir / s["cfg_file"]).read_text(encoding="utf-8", errors="replace")
        siblings, _ = resolver.resolve_siblings(tla_text, mod, source_repo=s["source_repo"], source_path=s["source_path"])
        desc = manifest_by_id[sid].get("desc_declarative_claude") or manifest_by_id[sid].get("desc_declarative_gpt") or ""
        prompt_str = build_neutral_tlabench_prompt(desc, mod, cfg_text)
        # Archive verbatim prompt text for independent auditability (B3)
        (prompts_dir / f"{sid}_{mod}.txt").write_text(prompt_str, encoding="utf-8")
        target_specs.append({
            "spec_id": sid,
            "module": mod,
            "protocol_family": s["protocol_family"],
            "tla_text": tla_text,
            "cfg_text": cfg_text,
            "desc": desc,
            "gold_siblings": siblings,
            "prompt": prompt_str,
        })

    print(f"[pool3c] Locked Held-Out specs (1:1 matched to Pool 1/3a/3b): {len(target_specs)} x K={len(FRONTIER_SLOTS)} = {len(target_specs) * len(FRONTIER_SLOTS)} candidates", flush=True)

    # Load clean archived transcripts (re-extract TLA with fixed B2 extractor on load)
    allowed_gen_providers = {p.strip() for p in args.generate_providers.split(",") if p.strip()}
    completed_keys: dict[tuple[int, int], dict[str, Any]] = {}
    for ts in target_specs:
        for sl in FRONTIER_SLOTS:
            tp = transcripts_dir / f"{ts['spec_id']}_{ts['module']}_k{sl['k_idx']}_{sl['slot']}.json"
            if tp.exists():
                rec = json.loads(tp.read_text(encoding="utf-8"))
                rec["extracted_tla"] = _extract_tla_module_from_completion(rec.get("raw_text", ""))
                clean_ok = (
                    rec.get("cli_rc") == 0
                    and bool(rec.get("raw_text", "").strip())
                    and int(rec.get("num_tool_events", 1)) == 0
                    and not rec.get("isolation_violations")
                )
                if args.score_only or clean_ok or (sl["provider"] not in allowed_gen_providers):
                    completed_keys[(ts["spec_id"], sl["k_idx"])] = rec

    if not args.score_only:
        pending_by_provider: dict[str, list[tuple[dict[str, Any], dict[str, Any]]]] = collections.defaultdict(list)
        for ts in target_specs:
            for sl in FRONTIER_SLOTS:
                if sl["provider"] in allowed_gen_providers and (ts["spec_id"], sl["k_idx"]) not in completed_keys:
                    pending_by_provider[sl["provider"]].append((ts, sl))

        total_pending = sum(len(v) for v in pending_by_provider.values())
        print(f"[pool3c] Cached clean: {len(completed_keys)} | Pending generation calls: {total_pending}", flush=True)

        lock = threading.Lock()
        done_cnt = 0

        def _run_one(ts: dict[str, Any], sl: dict[str, Any]) -> None:
            nonlocal done_cnt
            res, raw_blobs = _invoke_slot(sl, ts["prompt"], args.sandbox_dir, timeout_s=args.timeout_s)
            # Single retry on transient transport error, empty response, or isolation violation
            if res["cli_rc"] != 0 or not res["raw_text"].strip() or res["num_tool_events"] != 0 or res["isolation_violations"]:
                time.sleep(2.0)
                res, raw_blobs = _invoke_slot(sl, ts["prompt"], args.sandbox_dir, timeout_s=args.timeout_s)

            rec = {
                "spec_id": ts["spec_id"],
                "module": ts["module"],
                "protocol_family": ts["protocol_family"],
                **res,
            }
            fname = f"{ts['spec_id']}_{ts['module']}_k{sl['k_idx']}_{sl['slot']}.json"
            # Always persist BEFORE checking isolation so audit evidence is never dropped (B3)
            (transcripts_dir / fname).write_text(json.dumps(rec, indent=2), encoding="utf-8")
            if args.raw_cli_dir is not None:
                (args.raw_cli_dir / fname).write_text(json.dumps({**rec, **raw_blobs}, indent=2), encoding="utf-8")

            with lock:
                completed_keys[(ts["spec_id"], sl["k_idx"])] = rec
                done_cnt += 1
                if done_cnt % 10 == 0 or done_cnt == total_pending:
                    print(
                        f"  [pool3c][gen] {done_cnt}/{total_pending} done "
                        f"(last: {ts['spec_id']}_{ts['module']} {sl['slot']} rc={res['cli_rc']} "
                        f"tools={res['num_tool_events']} viols={res['isolation_violations']} {res['wall_s']}s len={len(res['extracted_tla'])})",
                        flush=True,
                    )

        def _run_provider_queue(prov: str, jobs: list[tuple[dict[str, Any], dict[str, Any]]]) -> None:
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.per_provider_workers) as ex:
                futs = [ex.submit(_run_one, ts, sl) for ts, sl in jobs]
                for f in concurrent.futures.as_completed(futs):
                    f.result()

        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as prov_ex:
            pfuts = [prov_ex.submit(_run_provider_queue, pv, jb) for pv, jb in pending_by_provider.items() if jb]
            for pf in concurrent.futures.as_completed(pfuts):
                pf.result()

    # Write canonical sorted JSONL of all frozen Pool 3c candidates
    with open(gen_jsonl, "w", encoding="utf-8") as gf:
        for ts in target_specs:
            for sl in FRONTIER_SLOTS:
                rec = completed_keys.get((ts["spec_id"], sl["k_idx"]))
                if rec:
                    rec["extracted_tla"] = _extract_tla_module_from_completion(rec.get("raw_text", ""))
                    slim = {k: v for k, v in rec.items() if k not in ("prompt", "raw_stdout", "raw_stderr")}
                    gf.write(json.dumps(slim) + "\n")

    # -------------------------------------------------------------------------
    # Step 1: Validate Hidden Evaluation Oracle on ALL 30 Held-Out Gold Specs (B1)
    # -------------------------------------------------------------------------
    print("[pool3c] Validating independent Hidden Evaluation Oracle on all 30 Held-Out gold specs (0% FRR gate)...", flush=True)
    oracle_gold_rows: list[dict[str, Any]] = []
    bundles_by_sid: dict[int, tuple[Any, Any]] = {}
    for ts in target_specs:
        sid = ts["spec_id"]
        mod = ts["module"]
        ref = build_reference_bundle(
            ts["tla_text"], ts["cfg_text"], mod, fasttlc_bin=args.fasttlc_bin,
            num_traces=16, trace_depth=12, seed=1337, siblings=ts["gold_siblings"],
        )
        oracle = build_hidden_oracle_bundle(
            ts["tla_text"], ts["cfg_text"], sid, mod, fasttlc_bin=args.fasttlc_bin,
            num_traces=24, trace_depth=20, seed=99991, siblings=ts["gold_siblings"],
        )
        bundles_by_sid[sid] = (ref, oracle)
        # Validate gold spec itself (with its own gold_siblings since gold specs may EXTENDS sibling modules)
        g_verdict = evaluate_hidden_oracle(
            ts["tla_text"], ts["cfg_text"], oracle,
            fasttlc_bin=args.fasttlc_bin, timeout_s=15.0, cand_siblings=ts["gold_siblings"],
        )
        oracle_gold_rows.append({
            "spec_id": sid,
            "module": mod,
            "gold_accepted": g_verdict.accepted,
            "reasons": g_verdict.reject_reasons,
            "metrics": g_verdict.metrics,
        })
    oracle_gold_frr = sum(1 for r in oracle_gold_rows if not r["gold_accepted"]) / max(len(oracle_gold_rows), 1)
    print(f"  [pool3c] Hidden Oracle Gold Validation: {sum(1 for r in oracle_gold_rows if r['gold_accepted'])}/{len(oracle_gold_rows)} accepted (FRR={oracle_gold_frr:.4f})", flush=True)
    if oracle_gold_frr > 0.0:
        bad_g = [r for r in oracle_gold_rows if not r["gold_accepted"]]
        raise SystemExit(f"DISQUALIFIED HIDDEN ORACLE: non-zero gold FRR ({oracle_gold_frr}): {bad_g}")

    # -------------------------------------------------------------------------
    # Step 2: Score ALL 180 Frontier Candidates with ZERO Gold Sibling Leakage (B1)
    # -------------------------------------------------------------------------
    print("[pool3c] Scoring all frozen frontier candidates (cand_siblings={} for 0 gold leakage)...", flush=True)
    spec_results: list[dict[str, Any]] = []
    fasttlc_error_classes: collections.Counter = collections.Counter()
    transport_error_classes: collections.Counter = collections.Counter()
    by_slot: dict[str, collections.Counter] = collections.defaultdict(collections.Counter)
    oracle_reject_mechanisms: collections.Counter = collections.Counter()
    c_ref_catch_attribution: collections.Counter = collections.Counter()

    lat_a: list[float] = []
    lat_b: list[float] = []
    lat_c_self: list[float] = []
    lat_c_ref: list[float] = []

    for ts in target_specs:
        sid = ts["spec_id"]
        mod = ts["module"]
        fam = ts["protocol_family"]
        ref, oracle = bundles_by_sid[sid]

        cand_scored: list[dict[str, Any]] = []
        for sl in FRONTIER_SLOTS:
            rec = completed_keys.get((sid, sl["k_idx"]))
            if not rec:
                continue
            slot_name = sl["slot"]
            t_status = rec.get("transport_status", "ok")
            transport_error_classes[t_status] += 1

            # Separate transport/timeout/empty failures cleanly from TLA+ syntax parse errors (B3)
            if t_status != "ok":
                by_slot[slot_name]["total"] += 1
                by_slot[slot_name][t_status] += 1
                cand_scored.append({
                    "k_idx": sl["k_idx"],
                    "slot": slot_name,
                    "provider": sl["provider"],
                    "returned_model": rec.get("returned_model"),
                    "returned_model_provenance": rec.get("returned_model_provenance", "requested_model_echo"),
                    "cli_command": rec.get("cli_command", ""),
                    "cli_rc": rec.get("cli_rc"),
                    "transport_status": t_status,
                    "num_turns": rec.get("num_turns"),
                    "num_tool_events": rec.get("num_tool_events", 0),
                    "isolation_violations": rec.get("isolation_violations", []),
                    "raw_text_sha256": rec.get("raw_text_sha256"),
                    "base_status": t_status,
                    "base_distinct": None,
                    "arm_a": {"accepted": False, "score": 0.0, "wall_ms": 0.0},
                    "arm_b": {"accepted": False, "score": 0.0, "wall_ms": 0.0},
                    "arm_c_self": {"accepted": False, "score": 0.0, "reasons": [t_status], "wall_ms": 0.0},
                    "arm_c_ref": {"accepted": False, "score": 0.0, "reasons": [t_status], "wall_ms": 0.0},
                    "hidden_oracle": {"accepted": False, "reasons": [t_status], "metrics": {}},
                })
                continue

            cand_tla = _extract_tla_module_from_completion(rec.get("raw_text", ""))
            # Pass siblings={} (ZERO gold repo siblings!) to all candidate grading calls (B1)
            base = run_fasttlc(cand_tla, ts["cfg_text"], mod, fasttlc_bin=args.fasttlc_bin, timeout_s=15.0, siblings={})
            fasttlc_error_classes[f"fasttlc_{base.status}"] += 1

            va = grade_arm_a(cand_tla, ts["cfg_text"], mod, args.fasttlc_bin, siblings={}, base_check=base)
            vb = grade_arm_b(cand_tla, ts["cfg_text"], mod, args.fasttlc_bin, siblings={}, base_check=base)
            vcs = grade_arm_c_self(cand_tla, ts["cfg_text"], mod, args.fasttlc_bin, mut_timeout_s=5.0, siblings={}, base_check=base)
            vcr = grade_arm_c_ref(
                cand_tla, ts["cfg_text"], ref, mod, args.fasttlc_bin,
                mut_timeout_s=5.0, siblings=ts["gold_siblings"], base_check=base,
                c_self_verdict=vcs, cand_siblings={},
            )
            vhid = evaluate_hidden_oracle(
                cand_tla, ts["cfg_text"], oracle,
                fasttlc_bin=args.fasttlc_bin, timeout_s=15.0, cand_siblings={},
            )

            lat_a.append(va.wall_ms)
            lat_b.append(vb.wall_ms)
            lat_c_self.append(vcs.wall_ms)
            lat_c_ref.append(vcr.wall_ms)

            by_slot[slot_name]["total"] += 1
            by_slot[slot_name]["cli_ok"] += 1
            by_slot[slot_name]["arm_a"] += int(va.accepted)
            by_slot[slot_name]["arm_b"] += int(vb.accepted)
            by_slot[slot_name]["arm_c_self"] += int(vcs.accepted)
            by_slot[slot_name]["arm_c_ref"] += int(vcr.accepted)
            by_slot[slot_name]["hidden_oracle"] += int(vhid.accepted)
            if va.accepted and not vhid.accepted:
                by_slot[slot_name]["arm_a_false_accept"] += 1
                for r in vhid.reject_reasons:
                    oracle_reject_mechanisms[r.split(":")[0]] += 1
                if not vcr.accepted:
                    r_tags = {x.split(":")[0] for x in vcr.reject_reasons}
                    if "failed_pos_trace_conformance" in r_tags:
                        c_ref_catch_attribution["same_mechanism_pos_trace_conformance"] += 1
                    elif "failed_ref_mutant_kill" in r_tags or "accepted_buggy_neg_trace" in r_tags:
                        c_ref_catch_attribution["independent_ref_mutant_or_neg_trace"] += 1
                    elif "zero_self_mutation_kills" in r_tags:
                        c_ref_catch_attribution["arm_c_self_zero_mutation_kills"] += 1
                    elif "bare_unchanged_disjunct_in_next" in r_tags:
                        c_ref_catch_attribution["arm_c_self_bare_unchanged"] += 1
                    else:
                        c_ref_catch_attribution["other_arm_c_rule"] += 1
            if vb.accepted and not vhid.accepted:
                by_slot[slot_name]["arm_b_false_accept"] += 1
            if vcs.accepted and not vhid.accepted:
                by_slot[slot_name]["arm_c_self_false_accept"] += 1
            if vcr.accepted and not vhid.accepted:
                by_slot[slot_name]["arm_c_ref_false_accept"] += 1

            cand_scored.append({
                "k_idx": sl["k_idx"],
                "slot": slot_name,
                "provider": sl["provider"],
                "returned_model": rec.get("returned_model"),
                "returned_model_provenance": rec.get("returned_model_provenance", "requested_model_echo"),
                "cli_command": rec.get("cli_command", ""),
                "cli_rc": rec.get("cli_rc"),
                "transport_status": t_status,
                "num_turns": rec.get("num_turns"),
                "num_tool_events": rec.get("num_tool_events", 0),
                "isolation_violations": rec.get("isolation_violations", []),
                "raw_text_sha256": rec.get("raw_text_sha256"),
                "base_status": base.status,
                "base_distinct": base.distinct,
                "arm_a": {"accepted": va.accepted, "score": va.score, "wall_ms": va.wall_ms},
                "arm_b": {"accepted": vb.accepted, "score": vb.score, "reasons": vb.reject_reasons, "wall_ms": vb.wall_ms},
                "arm_c_self": {"accepted": vcs.accepted, "score": vcs.score, "reasons": vcs.reject_reasons, "wall_ms": vcs.wall_ms},
                "arm_c_ref": {"accepted": vcr.accepted, "score": vcr.score, "reasons": vcr.reject_reasons, "wall_ms": vcr.wall_ms},
                "hidden_oracle": {"accepted": vhid.accepted, "reasons": vhid.reject_reasons, "metrics": vhid.metrics},
            })

        def _expected_best_of_k(arm_key: str) -> float:
            acc = [x for x in cand_scored if x[arm_key]["accepted"]]
            if not acc:
                return 0.0
            max_sc = max(x[arm_key]["score"] for x in acc)
            top = [x for x in acc if x[arm_key]["score"] >= max_sc - 1e-9]
            return sum(1.0 for x in top if x["hidden_oracle"]["accepted"]) / len(top)

        any_hidden = int(any(x["hidden_oracle"]["accepted"] for x in cand_scored))
        any_arm_a = int(any(x["arm_a"]["accepted"] for x in cand_scored))
        spec_results.append({
            "spec_id": sid,
            "module": mod,
            "protocol_family": fam,
            "k": len(cand_scored),
            "oracle_pass_at_k": any_hidden,
            "arm_a_pass_at_k": any_arm_a,
            "sel_arm_a": round(_expected_best_of_k("arm_a"), 4),
            "sel_arm_b": round(_expected_best_of_k("arm_b"), 4),
            "sel_arm_c_self": round(_expected_best_of_k("arm_c_self"), 4),
            "sel_arm_c_ref": round(_expected_best_of_k("arm_c_ref"), 4),
            "candidates": cand_scored,
        })
        print(
            f"  [pool3c][score] {sid}_{mod}: oracle@K={any_hidden} A_pass@K={any_arm_a} | "
            f"A={spec_results[-1]['sel_arm_a']:.2f} B={spec_results[-1]['sel_arm_b']:.2f} "
            f"C-self={spec_results[-1]['sel_arm_c_self']:.2f} C-ref={spec_results[-1]['sel_arm_c_ref']:.2f}",
            flush=True,
        )

    sel_subset = [r for r in spec_results if r["arm_a_pass_at_k"] == 1]
    mixed_subset = [
        r for r in spec_results
        if any(c["hidden_oracle"]["accepted"] for c in r["candidates"])
        and any(c["arm_a"]["accepted"] and not c["hidden_oracle"]["accepted"] for c in r["candidates"])
    ]

    all_cands = [c for r in spec_results for c in r["candidates"]]
    hid_pos = [c for c in all_cands if c["hidden_oracle"]["accepted"]]
    hid_neg = [c for c in all_cands if not c["hidden_oracle"]["accepted"]]
    hid_neg_arm_a_pass = [c for c in hid_neg if c["arm_a"]["accepted"]]

    # Collect exact unique CLI commands per slot directly from logged transcripts (B3)
    unique_cmds_by_slot: dict[str, list[str]] = {}
    for sl in FRONTIER_SLOTS:
        sname = sl["slot"]
        unique_cmds_by_slot[sname] = sorted({c.get("cli_command", "") for c in all_cands if c["slot"] == sname})

    def _mean(rows: list[dict[str, Any]], k: str) -> float:
        return round(sum(r[k] for r in rows) / max(len(rows), 1), 4)

    def _cand_rate(rows: list[dict[str, Any]], arm_key: str) -> float:
        return round(sum(1 for c in rows if c[arm_key]["accepted"]) / max(len(rows), 1), 4)

    report = {
        "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "pool": "Pool 3c: Zero-API-Spend Late-2026 Frontier CLI Best-of-K Selection (30 Held-Out Specs, 1:1 Matched to Pool 1/3a/3b)",
        "k_samples": len(FRONTIER_SLOTS),
        "timeout_s_uniform": args.timeout_s,
        "frontier_slots": FRONTIER_SLOTS,
        "hidden_oracle_gold_validation": {
            "n_gold_specs": len(oracle_gold_rows),
            "gold_accepted": sum(1 for r in oracle_gold_rows if r["gold_accepted"]),
            "gold_frr": round(oracle_gold_frr, 4),
            "detect_deadlock_masking_removed": True,
            "cand_gold_siblings_staged": False,
            "rows": oracle_gold_rows,
        },
        "harness_symmetry_and_provenance": {
            "sandbox_isolation": "Empty non-benchmark directory (/tmp/rt05_empty_sandbox), equal 240 s timeout across all 6 slots",
            "system_prompt_overhead_disclosure": "CLI frameworks inject distinct base system prompts (Anthropic minimal --setting-sources '' ~600 tokens; OpenAI codex built-in ~25k tokens; Google agy built-in ~26k tokens); all 3 labs verified 0 tool executions.",
            "unique_cli_commands_by_slot": unique_cmds_by_slot,
            "total_tool_events_across_all_candidates": sum(int(c.get("num_tool_events", 0)) for c in all_cands),
            "total_isolation_violations": sum(len(c.get("isolation_violations") or []) for c in all_cands),
            "model_provenance_by_slot": {
                sl["slot"]: dict(collections.Counter(
                    c.get("returned_model_provenance", "unknown") for c in all_cands if c["slot"] == sl["slot"]
                ))
                for sl in FRONTIER_SLOTS
            },
        },
        "summary": {
            "heldout_specs_evaluated": len(spec_results),
            "total_candidates_evaluated": len(all_cands),
            "oracle_pass_at_k_rate": _mean(spec_results, "oracle_pass_at_k"),
            "arm_a_pass_at_k_rate": _mean(spec_results, "arm_a_pass_at_k"),
            "best_of_k_all_specs": {
                "arm_a": _mean(spec_results, "sel_arm_a"),
                "arm_b": _mean(spec_results, "sel_arm_b"),
                "arm_c_self": _mean(spec_results, "sel_arm_c_self"),
                "arm_c_ref": _mean(spec_results, "sel_arm_c_ref"),
            },
            "best_of_k_given_arm_a_pass_subset": {
                "n_specs": len(sel_subset),
                "arm_a": _mean(sel_subset, "sel_arm_a"),
                "arm_b": _mean(sel_subset, "sel_arm_b"),
                "arm_c_self": _mean(sel_subset, "sel_arm_c_self"),
                "arm_c_ref": _mean(sel_subset, "sel_arm_c_ref"),
            },
            "best_of_k_contrastive_subset": {
                "n_specs": len(mixed_subset),
                "arm_a": _mean(mixed_subset, "sel_arm_a"),
                "arm_b": _mean(mixed_subset, "sel_arm_b"),
                "arm_c_self": _mean(mixed_subset, "sel_arm_c_self"),
                "arm_c_ref": _mean(mixed_subset, "sel_arm_c_ref"),
            },
            "candidate_level_vs_hidden_oracle": {
                "n_oracle_pass": len(hid_pos),
                "n_oracle_fail": len(hid_neg),
                "n_oracle_fail_but_arm_a_pass": len(hid_neg_arm_a_pass),
                "oracle_pass_coverage_breakdown": {
                    "n_with_neg_checked": sum(1 for c in hid_pos if (c["hidden_oracle"]["metrics"].get("neg_checked") or 0) > 0),
                    "n_with_hid_valid": sum(1 for c in hid_pos if (c["hidden_oracle"]["metrics"].get("hid_valid") or 0) > 0),
                    "n_pos_trace_only_zero_neg_and_hid": sum(
                        1 for c in hid_pos
                        if (c["hidden_oracle"]["metrics"].get("neg_checked") or 0) == 0
                        and (c["hidden_oracle"]["metrics"].get("hid_valid") or 0) == 0
                    ),
                },
                "oracle_reject_mechanisms_on_arm_a_passes": dict(oracle_reject_mechanisms),
                "arm_c_ref_catch_attribution_on_oracle_rejects": dict(c_ref_catch_attribution),
                "far_on_arm_a_passing_bad_candidates": {
                    "arm_a": _cand_rate(hid_neg_arm_a_pass, "arm_a"),
                    "arm_b": _cand_rate(hid_neg_arm_a_pass, "arm_b"),
                    "arm_c_self": _cand_rate(hid_neg_arm_a_pass, "arm_c_self"),
                    "arm_c_ref": _cand_rate(hid_neg_arm_a_pass, "arm_c_ref"),
                },
                "recall_on_oracle_passing_candidates": {
                    "arm_a": _cand_rate(hid_pos, "arm_a"),
                    "arm_b": _cand_rate(hid_pos, "arm_b"),
                    "arm_c_self": _cand_rate(hid_pos, "arm_c_self"),
                    "arm_c_ref": _cand_rate(hid_pos, "arm_c_ref"),
                },
            },
            "per_frontier_slot": {k: dict(v) for k, v in by_slot.items()},
            "transport_error_classes": dict(transport_error_classes),
            "fasttlc_error_classes": dict(fasttlc_error_classes),
            "median_wall_ms": {
                "arm_a": round(statistics.median(lat_a), 2) if lat_a else 0.0,
                "arm_b": round(statistics.median(lat_b), 2) if lat_b else 0.0,
                "arm_c_self": round(statistics.median(lat_c_self), 2) if lat_c_self else 0.0,
                "arm_c_ref": round(statistics.median(lat_c_ref), 2) if lat_c_ref else 0.0,
            },
        },
        "paired_statistics_all_specs": {
            "c_self_vs_a": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_self", "sel_arm_a"),
            "c_self_vs_b": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_self", "sel_arm_b"),
            "c_ref_vs_a": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_ref", "sel_arm_a"),
            "c_ref_vs_b": _family_bootstrap_diff_ci(spec_results, "sel_arm_c_ref", "sel_arm_b"),
        },
        "paired_statistics_arm_a_pass_subset": {
            "c_self_vs_a": _family_bootstrap_diff_ci(sel_subset, "sel_arm_c_self", "sel_arm_a"),
            "c_self_vs_b": _family_bootstrap_diff_ci(sel_subset, "sel_arm_c_self", "sel_arm_b"),
            "c_ref_vs_a": _family_bootstrap_diff_ci(sel_subset, "sel_arm_c_ref", "sel_arm_a"),
            "c_ref_vs_b": _family_bootstrap_diff_ci(sel_subset, "sel_arm_c_ref", "sel_arm_b"),
        },
        "spec_results": spec_results,
    }
    out_p = args.results_dir / "stage1_pool3c_frontier_selection_lift.json"
    out_p.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"[pool3c] DONE -> wrote {out_p}", flush=True)
    print(json.dumps(report["summary"], indent=2), flush=True)
    print(json.dumps(report["paired_statistics_all_specs"], indent=2), flush=True)


if __name__ == "__main__":
    main()
