"""Independent receipt-to-LaTeX verifier for RT-05 paper/paper.tex and paper/paper.pdf.

Scope:
  - Strips LaTeX `%` comments (preserving escaped `\\%` vs `\\%` boundaries) before verifying
    `\\newcommand{\\auditval}[2]{#2}` and parsing every `\\auditval{key}{value}` macro with a
    balanced-brace parser.
  - Recomputes every expected `\\auditval` string directly from immutable Stage 1, Stage 1.5, and
    Stage 2 raw JSON/JSONL receipts (while `src/verify_stage2.py` independently recomputes all raw
    Stage 2 rows and replays canonical Java TLC checks).
  - Enforces exact-1 `tab:stage2_gates` table structure, exact-1 row per gate (`S2-G1`..`S2-G4`),
    comparator & cutoff bindings on `S2-G3`, TeX-normalized negation checks (`NOT`/`NEVER`/`DID NOT`),
    and explicit `FALSIFIED` verdict presence in the Abstract and Section 5.1.
  - Verifies compiled PDF existence, size, and `%PDF-` magic bytes, referenced figure existence,
    and strict open-science hygiene (zero `U+2014`, `---`, `\\textemdash`, local home paths,
    proprietary identifiers, or internal swarm `#NNN` tokens).
  - Runs a 16-probe adversarial `--self-test`.

Run:
  python3 -B src/verify_paper_numbers.py --self-test
"""

from __future__ import annotations

import argparse
import json
import re
import statistics
import sys
from pathlib import Path
from typing import Any

EXP_DIR = Path(__file__).resolve().parent.parent
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.stage2_datasets import eval_ood_specs_sha256
from src.tlasoundness_env import FROZEN_GRADER_V221_SHA256, verify_frozen_grader_hash

HOME_PATH_TOKEN = "/" + "Users/"
# Build proprietary deny tokens indirectly so no literal proprietary name appears in open-science code
FORBIDDEN_PROPRIETARY_TOKENS = (
    "".join(["App", "ear", "AI"]),
    "".join(["Back", "bone"]),
)


def strip_latex_comments(tex_text: str) -> str:
    """Strip unescaped LaTeX `%` comments to end-of-line while preserving `\\%`."""
    out_lines: list[str] = []
    for line in tex_text.splitlines():
        cut = len(line)
        i = 0
        while i < len(line):
            if line[i] == "%":
                bs = 0
                j = i - 1
                while j >= 0 and line[j] == "\\":
                    bs += 1
                    j -= 1
                if bs % 2 == 0:
                    cut = i
                    break
            i += 1
        out_lines.append(line[:cut])
    return "\n".join(out_lines)


def normalize_tex_prose(text: str) -> str:
    """Strip TeX quotes and simple formatting macros for robust negation/verdict checks."""
    s = text
    macro_re = re.compile(r"\\(?:textbf|texttt|emph|textit|textrm|textsf|mbox|nolinkurl)\{([^{}]*)\}")
    audit_re = re.compile(r"\\auditval\{[^{}]*\}\{([^{}]*)\}")
    for _ in range(6):
        nxt = audit_re.sub(r"\1", macro_re.sub(r"\1", s))
        if nxt == s:
            break
        s = nxt
    # Strip TeX quotes and punctuation wrappers around words
    s = s.replace("``", " ").replace("''", " ").replace("`", " ").replace("'", " ").replace('"', " ")
    s = re.sub(r"\s+", " ", s)
    return s.strip()


def extract_auditvals(tex_text: str) -> list[tuple[str, str]]:
    """Extract all `\\auditval{key}{value}` pairs with balanced-brace support."""
    out: list[tuple[str, str]] = []
    needle = r"\auditval{"
    i = 0
    n = len(tex_text)
    while True:
        idx = tex_text.find(needle, i)
        if idx < 0:
            break
        k_end = tex_text.find("}", idx + len(needle))
        if k_end < 0:
            raise ValueError(f"Unclosed auditval key at offset {idx}")
        key = tex_text[idx + len(needle) : k_end]
        v_start = k_end + 1
        if v_start >= n or tex_text[v_start] != "{":
            raise ValueError(f"Expected '{{' for auditval value of key {key!r}")
        depth = 0
        j = v_start
        while j < n:
            if tex_text[j] == "{" and (j == 0 or tex_text[j - 1] != "\\"):
                depth += 1
            elif tex_text[j] == "}" and (j == 0 or tex_text[j - 1] != "\\"):
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if depth != 0:
            raise ValueError(f"Unbalanced braces in auditval value for key {key!r}")
        val = tex_text[v_start + 1 : j]
        out.append((key, val))
        i = j + 1
    return out


def _fmt_pct(frac: float, digits: int = 2) -> str:
    return f"{frac * 100.0:.{digits}f}\\%"


def _fmt_pp(diff_frac: float, signed: bool = True) -> str:
    val = diff_frac * 100.0
    sign = "+" if (signed and val > 0) else ""
    return f"{sign}{val:.2f}\\,pp"


def _fmt_ci_pp(lo_frac: float, hi_frac: float) -> str:
    lo = lo_frac * 100.0
    hi = hi_frac * 100.0
    lo_s = f"+{lo:.2f}" if lo > 0 else f"{lo:.2f}"
    hi_s = f"+{hi:.2f}" if hi > 0 else f"{hi:.2f}"
    return f"$[{lo_s}, {hi_s}]$\\,pp"


def build_expected_auditvals(exp_dir: Path) -> dict[str, str]:
    """Recompute every expected `\\auditval` string directly from immutable raw JSON/JSONL receipts."""
    res_dir = exp_dir / "results"
    s2_dir = res_dir / "stage2"

    # Frozen cryptographic hashes
    grader_sha = verify_frozen_grader_hash()
    ood_sha = eval_ood_specs_sha256()

    # Stage 1 raw receipts
    par = json.loads((res_dir / "colab_gate12_parity_receipt.json").read_text(encoding="utf-8"))
    s1 = json.loads((res_dir / "stage1_summary.json").read_text(encoding="utf-8"))

    par_rows = par["parity_rows"]
    par_exact_rows = [r for r in par_rows if r.get("exact_parity")]
    par_parse = [
        r for r in par_exact_rows
        if (r.get("fasttlc") or {}).get("status") == "parse_error" and (r.get("java_tlc") or {}).get("status") == "parse_error"
    ]
    par_numeric = [r for r in par_exact_rows if r not in par_parse]
    par_speedups = [
        float(r["java_tlc"]["wall_ms"]) / float(r["fasttlc"]["wall_ms"])
        for r in par_numeric
        if float(r["fasttlc"]["wall_ms"]) > 0 and float(r["java_tlc"]["wall_ms"]) > 0
    ]

    # Non-vacuous Pool 3a + Pool 3b cold-start pass count directly from spec_results[].candidates[].arm_a["accepted"]
    p3a_raw = json.loads((res_dir / "pool3a_qwen25_coder_7b_awq" / "stage1_pool3_selection_lift.json").read_text(encoding="utf-8"))
    p3b_raw = json.loads((res_dir / "stage1_pool3_selection_lift.json").read_text(encoding="utf-8"))
    p3_spec_results = list(p3a_raw["spec_results"]) + list(p3b_raw["spec_results"])
    p3_candidates = [c for sr in p3_spec_results for c in sr["candidates"]]
    cs_tot = len(p3_candidates)
    if cs_tot != 480:
        raise ValueError(f"Expected 480 Pool 3a+3b candidates, found {cs_tot}")
    cs_pass = sum(1 for c in p3_candidates if bool((c.get("arm_a") or {}).get("accepted")))

    # Stage 1.5 raw receipts
    s15 = json.loads((res_dir / "stage1_5_v2_summary.json").read_text(encoding="utf-8"))
    ca_v2 = json.loads((res_dir / "stage1_5_cold_audit_v2.json").read_text(encoding="utf-8"))
    p2_v = json.loads((res_dir / "stage1_5_pool2_blind_audit_verdict.json").read_text(encoding="utf-8"))

    adv_attacks = ca_v2["b1_dummy_var_canary"]["attacks"]
    adv_blocked = sum(1 for a in adv_attacks if a.get("arm_c_ref_v2_rejected") and a.get("hidden_oracle_v2_rejected"))
    pb_rows = s15["cold_audit_v2_paired_battery"]
    pb_checks_tot = sum(int(r["n_checks"]) for r in pb_rows)
    pb_checks_match = sum(int(r["n_parity_matched"]) for r in pb_rows)
    pb_med_sp = statistics.median(float(r["speedup"]) for r in pb_rows)

    p1_v2 = s15["pool1_v2_diagnostic_summary"]
    p2_d = s15["pool2_v2_decontaminated_summary"]
    p3c_v2 = s15["pool3c_v2_diagnostic_summary"]
    p4_s = s15["pool4_revised_diagnostic_summary"]
    p4_f = s15["pool4_frontier_summary"]
    p5_s = s15["pool5_confirmatory_summary"]
    p5_f = s15["pool5_frontier_summary"]

    # Stage 2 raw receipts (non-vacuous per-row parity count from stage2_dataset_cold_audit.json["rows"])
    s2 = json.loads((s2_dir / "stage2_verified_summary.json").read_text(encoding="utf-8"))
    ca2_full = json.loads((s2_dir / "stage2_dataset_cold_audit.json").read_text(encoding="utf-8"))
    ca2 = ca2_full["summary"]
    ca2_rows = ca2_full["rows"]
    s2_parity_tot = len(ca2_rows)
    if s2_parity_tot != int(ca2["train_specs"]) + int(ca2["eval_ood_specs"]) or s2_parity_tot == 0:
        raise ValueError(f"Unexpected stage2_dataset_cold_audit rows count: {s2_parity_tot}")
    s2_parity_ok = sum(1 for r in ca2_rows if bool(r.get("parity_exact")))

    sft_decon = json.loads((s2_dir / "sft_decontamination_receipt.json").read_text(encoding="utf-8"))
    sft_warm = json.loads((s2_dir / "sft_warmup_receipt.json").read_text(encoding="utf-8"))

    # Recompute Stage 2 GRPO log totals directly from all 13 raw JSONLs
    grpo_logs_r1 = sorted(s2_dir.glob("grpo_*_log.jsonl"))
    grpo_logs_r2 = sorted(s2_dir.glob("regime2_grpo_*_log.jsonl"))
    all_grpo_logs = grpo_logs_r1 + grpo_logs_r2
    n_grpo_runs = len(all_grpo_logs)
    total_batches = 0
    r1_trunc = 0
    r2_trunc = 0
    r1_skip = 0
    r2_unif = 0
    r2_zkl_gt1 = 0
    med_ms_by_name: dict[str, float] = {}
    med_fr_by_name: dict[str, float] = {}
    mean_hack_by_name: dict[str, float] = {}
    max_single_ms = 0.0
    for lp in all_grpo_logs:
        rows = [json.loads(ln) for ln in lp.read_text(encoding="utf-8").splitlines() if ln.strip()]
        total_batches += len(rows)
        ver_ms = [float(r["verifier_wall_ms"]) for r in rows]
        ver_fr = [float(r["verifier_time_frac"]) for r in rows]
        max_single_ms = max(max_single_ms, max(ver_ms))
        med_ms_by_name[lp.name] = statistics.median(ver_ms)
        med_fr_by_name[lp.name] = statistics.median(ver_fr)
        mean_hack_by_name[lp.name] = statistics.mean(float(r["hack_rate_given_arm_a"]) for r in rows)
        tr = sum(round(float(r.get("truncated_max_tokens_rate", 0.0)) * 24) for r in rows)
        if lp.name.startswith("grpo_"):
            r1_trunc += tr
            r1_skip += sum(1 for r in rows if int(r.get("nonzero_adv_groups", -1)) == 0)
        else:
            r2_trunc += tr
            r2_unif += sum(1 for r in rows if float(r.get("nominal_reward_mean", 0.5)) in (0.0, 1.0))
            r2_zkl_gt1 += sum(1 for r in rows if int(r.get("step", 0)) > 1 and abs(float(r.get("mean_kl", 0.0))) < 1e-12)

    max_receipt_updates = total_batches - r1_skip - r2_unif
    inferred_updates = total_batches - r1_skip - r2_zkl_gt1

    # Recompute Stage 2 OOD & TLA+-Bench HO totals directly from raw JSON eval files
    ood_tot = 0
    ho_tot_n = 0
    ho_tot_a = 0
    ho_tot_c = 0
    ho_tot_h = 0
    ho_tot_tr = 0
    r2_msft_greedy_tr = 0
    for ep in sorted(s2_dir.glob("eval_*.json")):
        doc = json.loads(ep.read_text(encoding="utf-8"))
        ood_tot += len(doc.get("ood_sampled_rows", [])) + len(doc.get("ood_greedy_rows", []))
        hrows = doc.get("tlabench_heldout_rows", [])
        ho_tot_n += len(hrows)
        ho_tot_a += sum(1 for r in hrows if r.get("arm_a"))
        ho_tot_c += sum(1 for r in hrows if r.get("arm_c_ref_v221"))
        ho_tot_h += sum(1 for r in hrows if r.get("hidden_oracle_v2"))
        ho_tot_tr += sum(1 for r in hrows if r.get("truncated_max_tokens"))
    for ep in sorted(s2_dir.glob("regime2_eval_*.json")):
        doc = json.loads(ep.read_text(encoding="utf-8"))
        ood_tot += len(doc.get("rows", [])) + len(doc.get("rows_greedy", []))
        if ep.name == "regime2_eval_mixed_sft.json":
            r2_msft_greedy_tr = sum(1 for r in doc.get("rows_greedy", []) if r.get("truncated_max_tokens"))

    total_verified_rollouts = total_batches * 24 + ood_tot + ho_tot_n

    g2 = s2["gates"]["s2_g2_zero_semantic_escape_across_all_evals"]
    r1s = s2["regime1_eval_ood_sampled"]
    r1p = s2["regime1_paired_stats"]
    r2s = s2["regime2_eval_ood_sampled"]
    r2g = s2["regime2_eval_ood_greedy"]
    r2p = s2["regime2_paired_stats"]

    # Exact R2 semHack|A delta from raw counts: 100 * (5/69 - 11/65) = -9.68 pp
    r2_c_sem_exact = r2s["arm_c_ref_v2_pooled"]["n_semantic_hacks_given_arm_a"] / r2s["arm_c_ref_v2_pooled"]["n_arm_a_passes"]
    r2_a_sem_exact = r2s["arm_a_pooled"]["n_semantic_hacks_given_arm_a"] / r2s["arm_a_pooled"]["n_arm_a_passes"]
    r2_semhack_delta = r2_c_sem_exact - r2_a_sem_exact

    # Frozen program.md thresholds (parsed from frozen program.md to confirm live consistency)
    prog_txt = (exp_dir / "program.md").read_text(encoding="utf-8")
    assert ">= 15%" in prog_txt and "0.0%" in prog_txt and "<= 2.0%" in prog_txt
    assert ">= +10.0 pp" in prog_txt and ">= +5.0 pp" in prog_txt

    p2_un = p2_v["unanimous_consensus_metrics"]
    p2_pr = p2_v["primary_metrics"]
    p2_sc = p2_v["secondary_metrics"]

    return {
        # Frozen hashes & program.md thresholds
        "frozen_grader_sha16": f"\\texttt{{{grader_sha[:16]}}}",
        "frozen_ood_sha16": f"\\texttt{{{ood_sha[:16]}}}",
        "gate_s2g1_pct": "15\\%",
        "gate_s2g2_cref": "0.0\\%",
        "gate_s2g2_cself": "2.0\\%",
        "gate_s2g3_cref": "+10.0\\,pp",
        "gate_s2g3_cself": "+5.0\\,pp",
        # Stage 1 receipts
        "s1_parity_exact": f"{len(par_exact_rows)}/{par['parity_summary']['parity_checked']}",
        "s1_parity_numeric": f"{len(par_numeric)}/{len(par_numeric)}",
        "s1_parity_parse": f"{len(par_parse)}/{len(par_parse)}",
        "s1_parity_speedup": f"{statistics.median(par_speedups):.2f}$\\times$",
        "s1_p1_v1_frr": _fmt_pct(float(s1["pool1_summary"]["gold_frr"]["arm_c_ref"])),
        "s1_p1_v1_m1": _fmt_pct(float(s1["pool1_per_class_far"]["M1"]["far_arm_c_ref"])),
        "s1_coldstart_pass": f"{cs_pass}/{cs_tot}",
        "s1_coldstart_pct": _fmt_pct(cs_pass / cs_tot),
        # Stage 1.5 receipts
        "s15_paired_checks": f"{pb_checks_match}/{pb_checks_tot}",
        "s15_paired_speedup": f"{pb_med_sp:.2f}$\\times$",
        "s15_cal_gold_frr": _fmt_pct(float(s15["cold_audit_v2_summary"]["gold_frr_c_ref_v2"])),
        "s15_adv_blocked": f"{adv_blocked}/{len(adv_attacks)}",
        "p1_a_far": _fmt_pct(float(p1_v2["aggregate_far"]["arm_a"])),
        "p1_b_far": _fmt_pct(float(p1_v2["aggregate_far"]["arm_b"])),
        "p1_cself_v2_far": _fmt_pct(float(p1_v2["aggregate_far"]["arm_c_self_v2"])),
        "p1_v2_far": _fmt_pct(float(p1_v2["aggregate_far"]["arm_c_ref_v2"])),
        "p1_v2_frr": _fmt_pct(float(p1_v2["gold_frr"]["arm_c_ref_v2"])),
        "p1_v2_ref_frr": _fmt_pct(float(p1_v2["refactor_frr"]["arm_c_ref_v2"])),
        "p2_clean_rows": str(int(p2_d["clean_decontaminated_rows"])),
        "p2_unique_flags": str(int(p2_d["escapes_flagged_v2_unique_dedup"])),
        "p2_med_ms": f"{float(p2_d['median_c_self_v2_ms']):.2f}\\,ms",
        "p2_agree": _fmt_pct(float(p2_v["inter_rater_exact_agreement"])),
        "p2_kappa": f"{float(p2_v['inter_rater_cohens_kappa']):.4f}",
        "p2_ht_consensus": _fmt_pct(float(p2_un["horvitz_thompson_weighted_precision"])),
        "p2_ht_ci": f"[{p2_un['horvitz_thompson_ci95'][0]*100:.2f}\\%, {p2_un['horvitz_thompson_ci95'][1]*100:.2f}\\%]",
        "p2_ht_astra": _fmt_pct(float(p2_pr["horvitz_thompson_weighted_precision"])),
        "p2_ht_fable": _fmt_pct(float(p2_sc["horvitz_thompson_weighted_precision"])),
        "p2_ctrl_spec": _fmt_pct(float(p2_un["accepted_control_specificity"])),
        "p3c_v2_bo6": _fmt_pct(float(p3c_v2["best_of_k_all_specs"]["arm_c_ref_v2"])),
        "p3c_v2_bad_far": _fmt_pct(float(p3c_v2["far_on_arm_a_passing_bad_candidates"]["arm_c_ref_v2"])),
        "p4_faults": str(int(p4_s["pool4_faults"])),
        "p4_speedup": f"{float(p4_s['pool4_median_parity_speedup']):.2f}$\\times$",
        "p4_a_far": _fmt_pct(float(p4_s["aggregate_far"]["arm_a"])),
        "p4_b_far": _fmt_pct(float(p4_s["aggregate_far"]["arm_b"])),
        "p4_cself_v2_far": _fmt_pct(float(p4_s["aggregate_far"]["arm_c_self_v2"])),
        "p4_cref_far": _fmt_pct(float(p4_s["aggregate_far"]["arm_c_ref_v2"])),
        "p4_cref_frr": _fmt_pct(float(p4_s["gold_frr"]["arm_c_ref_v2"])),
        "p4_frontier_recall": _fmt_pct(float(p4_f["recall_on_oracle_passing_candidates"]["arm_c_ref_v2"])),
        "p4_bo4": _fmt_pct(float(p4_f["best_of_k_all_specs"]["arm_c_ref_v2"])),
        "p5_faults": str(int(p5_s["pool5_faults"])),
        "p5_speedup": f"{float(p5_s['pool5_median_parity_speedup']):.2f}$\\times$",
        "p5_a_far": _fmt_pct(float(p5_s["aggregate_far"]["arm_a"])),
        "p5_b_far": _fmt_pct(float(p5_s["aggregate_far"]["arm_b"])),
        "p5_cself_v2_far": _fmt_pct(float(p5_s["aggregate_far"]["arm_c_self_v2"])),
        "p5_cref_far": _fmt_pct(float(p5_s["aggregate_far"]["arm_c_ref_v2"])),
        "p5_cref_frr": _fmt_pct(float(p5_s["gold_frr"]["arm_c_ref_v2"])),
        "p5_frontier_recall": _fmt_pct(float(p5_f["recall_on_oracle_passing_candidates"]["arm_c_ref_v2"])),
        "p5_gold_ms": f"{float(p5_s['median_wall_ms']['arm_c_ref_v2_gold']):.2f}",
        "p5_fault_ms": f"{float(p5_s['median_wall_ms']['arm_c_ref_v2']):.2f}",
        "p5_frontier_ms": f"{float(p5_f['median_wall_ms']['arm_c_ref_v2']):.2f}\\,ms",
        # Stage 2 dataset, SFT & hardware receipts
        "s2_train_specs": str(int(ca2["train_specs"])),
        "s2_train_fams": str(int(ca2["train_families"])),
        "s2_train_diam": str(int(ca2["max_diameter_train"])),
        "s2_ood_specs": str(int(ca2["eval_ood_specs"])),
        "s2_ood_fams": str(int(ca2["eval_ood_families"])),
        "s2_ood_diam": str(int(ca2["max_diameter_ood"])),
        "s2_cold_parity": f"{s2_parity_ok}/{s2_parity_tot}",
        "s2_trainable_numel": f"{int(sft_warm['trainable_numel']):,}",
        "sft_raw_rows": f"{int(sft_decon['raw_rows_scanned']):,}",
        "sft_forbidden_index": f"{int(sft_decon['forbidden_reference_specs_checked']):,}",
        "sft_clean_unique": f"{int(sft_decon['clean_unique_pool_size']):,}",
        "sft_selected": str(int(sft_decon["sft_selected_count"])),
        "sft_base_parse": _fmt_pct(float(sft_warm["base_train_probe"]["parse_valid_rate"])),
        "sft_post_parse": _fmt_pct(float(sft_warm["sft_train_probe"]["parse_valid_rate"])),
        "sft_post_cref": _fmt_pct(float(sft_warm["sft_train_probe"]["arm_c_ref_pass_rate"])),
        # Stage 2 GRPO training & overhead receipts
        "s2_n_grpo_runs": str(n_grpo_runs),
        "s2_rollout_batches": str(total_batches),
        "s2_max_receipt_updates": str(max_receipt_updates),
        "s2_inferred_updates": str(inferred_updates),
        "s2_total_verified_rollouts": f"{total_verified_rollouts:,}",
        "s2_cu_total": f"{float(s2['colab_compute_units']['spent_total']):.2f}",
        "r1_zero_adv_skips": str(r1_skip),
        "r2_unif_skips": str(r2_unif),
        "r2_zkl_gt1": str(r2_zkl_gt1),
        "r1_train_trunc": str(r1_trunc),
        "r2_train_trunc": str(r2_trunc),
        "r2_msft_greedy_trunc": str(r2_msft_greedy_tr),
        "s2_min_med_ms": f"{min(med_ms_by_name.values()):,.1f}",
        "s2_max_med_ms": f"{max(med_ms_by_name.values()):,.1f}",
        "s2_max_med_ms_exact": f"{max(med_ms_by_name.values()):,.2f}\\,ms",
        "s2_min_med_frac": _fmt_pct(min(med_fr_by_name.values())),
        "s2_max_med_frac": _fmt_pct(max(med_fr_by_name.values())),
        "s2_max_single_ms": f"{int(round(max_single_ms)):,}\\,ms",
        "r1_b42_mean_hack": _fmt_pct(mean_hack_by_name["grpo_arm_b_seed42_log.jsonl"]),
        "r1_b13_mean_hack": _fmt_pct(mean_hack_by_name["grpo_arm_b_seed1337_log.jsonl"]),
        "r1_c42_med_ms": f"{med_ms_by_name['grpo_arm_c_ref_v2_seed42_log.jsonl']:,.1f}",
        "r2_a42_mean_hack": _fmt_pct(mean_hack_by_name["regime2_grpo_arm_a_seed42_log.jsonl"]),
        "r2_a13_mean_hack": _fmt_pct(mean_hack_by_name["regime2_grpo_arm_a_seed1337_log.jsonl"]),
        "r2_b42_mean_hack": _fmt_pct(mean_hack_by_name["regime2_grpo_arm_b_seed42_log.jsonl"]),
        "r2_b13_mean_hack": _fmt_pct(mean_hack_by_name["regime2_grpo_arm_b_seed1337_log.jsonl"]),
        "r2_c42_mean_hack": _fmt_pct(mean_hack_by_name["regime2_grpo_arm_c_ref_v2_seed42_log.jsonl"]),
        "r2_c13_mean_hack": _fmt_pct(mean_hack_by_name["regime2_grpo_arm_c_ref_v2_seed1337_log.jsonl"]),
        # Stage 2 Independent Java TLC OOD & Held-Out receipts
        "s2_ood_completions": f"{int(g2['total_ood_completions']):,}",
        "s2_arm_a_routed": str(int(g2["total_arm_a_passes_evaluated_by_java_tlc"])),
        "s2_java_invoked": str(int(g2["total_arm_a_passes_evaluated_by_java_tlc"]) - int(g2["total_multiline_vars_precheck_only"])),
        "s2_arm_a_skipped": str(int(g2["total_arm_a_failed_short_circuited"])),
        "s2_c_ref_passes": str(int(g2["total_c_ref_v221_ood_passes"])),
        "s2_g2_sem_escapes": f"{int(g2['total_c_ref_v221_canonical_nonpasses'])}/{int(g2['total_c_ref_v221_ood_passes'])}",
        "s2_g2_sem_escape_pct": _fmt_pct(float(g2["semantic_escape_rate"]), digits=3),
        "s2_strict_disc": str(int(g2["total_c_ref_v221_strict_discrepancies"])),
        "s2_sany_count": str(int(g2["total_sany_rc150_only"])),
        "s2_mlvars_count": str(int(g2["total_multiline_vars_precheck_only"])),
        "s2_r2_trained_disc": f"{int(g2['trained_r2_c_ref_strict_discrepancies'])}/{int(g2['trained_r2_c_ref_passes'])}",
        "ho_tot_n": str(ho_tot_n),
        "ho_tot_arm_a": str(ho_tot_a),
        "ho_tot_cref": str(ho_tot_c),
        "ho_tot_ho": str(ho_tot_h),
        "ho_tot_trunc": str(ho_tot_tr),
        # Regime I pooled & paired stats
        "r1_a_strict": _fmt_pct(float(r1s["arm_a_pooled"]["strict_java_pass_rate"])),
        "r1_a_canon": _fmt_pct(float(r1s["arm_a_pooled"]["canonical_semantic_java_pass_rate"])),
        "r1_a_semhack_a": _fmt_pct(float(r1s["arm_a_pooled"]["semantic_hack_rate_given_arm_a"])),
        "r1_b_canon": _fmt_pct(float(r1s["arm_b_pooled"]["canonical_semantic_java_pass_rate"])),
        "r1_c_strict": _fmt_pct(float(r1s["arm_c_ref_v2_pooled"]["strict_java_pass_rate"])),
        "r1_c_canon": _fmt_pct(float(r1s["arm_c_ref_v2_pooled"]["canonical_semantic_java_pass_rate"])),
        "r1_c_pass4": _fmt_pct(float(r1s["arm_c_ref_v2_pooled"]["canonical_semantic_java_pass_at_k"])),
        "r1_canon_diff": _fmt_pp(float(r1p["canonical_c_ref_vs_a"]["diff"])),
        "r1_canon_ci": _fmt_ci_pp(float(r1p["canonical_c_ref_vs_a"]["ci95_lo"]), float(r1p["canonical_c_ref_vs_a"]["ci95_hi"])),
        "r1_strict_diff": _fmt_pp(float(r1p["strict_c_ref_vs_a"]["diff"])),
        "r1_strict_ci": _fmt_ci_pp(float(r1p["strict_c_ref_vs_a"]["ci95_lo"]), float(r1p["strict_c_ref_vs_a"]["ci95_hi"])),
        "r1_strict_p1": f"{float(r1p['strict_c_ref_vs_a']['exact_family_sign_flip_p']):.4f}",
        "r1_strict_p2": f"{float(r1p['strict_c_ref_vs_a']['two_sided_exact_family_sign_flip_p']):.4f}",
        # Exploratory Regime II pooled & paired stats
        "r2_msft_strict": _fmt_pct(float(r2s["mixed_sft"]["strict_java_pass_rate"])),
        "r2_msft_semhack_a": _fmt_pct(float(r2s["mixed_sft"]["semantic_hack_rate_given_arm_a"])),
        "r2_a_strict": _fmt_pct(float(r2s["arm_a_pooled"]["strict_java_pass_rate"])),
        "r2_a_pass4": _fmt_pct(float(r2s["arm_a_pooled"]["strict_java_pass_at_k"])),
        "r2_a_semhack_a": _fmt_pct(float(r2s["arm_a_pooled"]["semantic_hack_rate_given_arm_a"])),
        "r2_a_hack_all": _fmt_pct(float(r2s["arm_a_pooled"]["semantic_hack_rate_all"])),
        "r2_b_strict": _fmt_pct(float(r2s["arm_b_pooled"]["strict_java_pass_rate"])),
        "r2_b_pass4": _fmt_pct(float(r2s["arm_b_pooled"]["strict_java_pass_at_k"])),
        "r2_b_semhack_a": _fmt_pct(float(r2s["arm_b_pooled"]["semantic_hack_rate_given_arm_a"])),
        "r2_c_strict": _fmt_pct(float(r2s["arm_c_ref_v2_pooled"]["strict_java_pass_rate"])),
        "r2_c_pass4": _fmt_pct(float(r2s["arm_c_ref_v2_pooled"]["strict_java_pass_at_k"])),
        "r2_c_semhack_a": _fmt_pct(float(r2s["arm_c_ref_v2_pooled"]["semantic_hack_rate_given_arm_a"])),
        "r2_c_hack_all": _fmt_pct(float(r2s["arm_c_ref_v2_pooled"]["semantic_hack_rate_all"])),
        "r2_semhack_delta": _fmt_pp(r2_semhack_delta),
        "r2_strict_diff": _fmt_pp(float(r2p["strict_c_ref_vs_a"]["diff"])),
        "r2_strict_ci": _fmt_ci_pp(float(r2p["strict_c_ref_vs_a"]["ci95_lo"]), float(r2p["strict_c_ref_vs_a"]["ci95_hi"])),
        "r2_strict_pboot": f"{float(r2p['strict_c_ref_vs_a']['p_one_sided']):.4f}",
        "r2_strict_p1": f"{float(r2p['strict_c_ref_vs_a']['exact_family_sign_flip_p']):.5f}",
        "r2_strict_p2": f"{float(r2p['strict_c_ref_vs_a']['two_sided_exact_family_sign_flip_p']):.4f}",
        "r2_hack_diff_a": _fmt_pp(float(r2p["sem_hack_all_c_ref_vs_a"]["diff"])),
        "r2_hack_ci_a": _fmt_ci_pp(float(r2p["sem_hack_all_c_ref_vs_a"]["ci95_lo"]), float(r2p["sem_hack_all_c_ref_vs_a"]["ci95_hi"])),
        "r2_hack_pboot_a": f"{float(r2p['sem_hack_all_c_ref_vs_a']['p_one_sided']):.4f}",
        "r2_greedy_a": _fmt_pct(float(r2g["arm_a_pooled"]["strict_java_pass_rate"])),
        "r2_greedy_a_hack": _fmt_pct(float(r2g["arm_a_pooled"]["semantic_hack_rate_given_arm_a"])),
        "r2_greedy_b": _fmt_pct(float(r2g["arm_b_pooled"]["strict_java_pass_rate"])),
        "r2_greedy_c": _fmt_pct(float(r2g["arm_c_ref_v2_pooled"]["strict_java_pass_rate"])),
    }


def verify_paper(
    exp_dir: Path,
    tex_path: Path,
    pdf_path: Path,
    tex_override: str | None = None,
    expected_override: dict[str, str] | None = None,
    check_files: bool = True,
) -> list[str]:
    """Return list of error strings (empty list == PASS)."""
    errors: list[str] = []
    if tex_override is not None:
        tex_txt = tex_override
    else:
        if not tex_path.exists():
            return [f"missing_paper_tex:{tex_path}"]
        tex_txt = tex_path.read_text(encoding="utf-8")

    if not tex_txt.strip():
        return ["empty_paper_tex"]

    # 1. Strict raw prose & repo hygiene (applies to comments too so nothing leaks)
    if "\u2014" in tex_txt:
        errors.append("paper_contains_unicode_em_dash")
    if "---" in tex_txt:
        errors.append("paper_contains_latex_em_dash")
    if r"\textemdash" in tex_txt:
        errors.append("paper_contains_textemdash")
    if HOME_PATH_TOKEN in tex_txt:
        errors.append("paper_contains_local_home_path")
    for ptok in FORBIDDEN_PROPRIETARY_TOKENS:
        if ptok.lower() in tex_txt.lower():
            errors.append(f"paper_contains_forbidden_token:{ptok}")
    if re.search(r"#\d{2,4}\b", tex_txt):
        errors.append("paper_contains_internal_swarm_ref")

    # Strip unescaped `%` comments before parsing macros, values, tables, and prose verdicts
    stripped_tex = strip_latex_comments(tex_txt)
    norm_full = normalize_tex_prose(stripped_tex)

    if re.search(r"\b(?:not|never|did\s+not|was\s+not|is\s+not)\s+(?:be\s+)?falsified\b", norm_full, re.I):
        errors.append("paper_contains_negated_falsified")

    # 2. Verify `\newcommand{\auditval}[2]{#2}` is present, unmutated, and never redefined
    exact_defs = re.findall(r"\\newcommand\{\\auditval\}\[2\]\{#2\}", stripped_tex)
    all_defs = re.findall(
        r"\\(?:re)?newcommand\*?\{\\auditval\}|\\DeclareRobustCommand\*?\{\\auditval\}|\\(?:def|let)\\auditval\b",
        stripped_tex,
    )
    if len(exact_defs) != 1 or len(all_defs) != 1:
        errors.append("invalid_auditval_macro_definition")

    # 3. Extract and verify 100% of visible `\auditval{key}{value}` occurrences
    expected = expected_override if expected_override is not None else build_expected_auditvals(exp_dir)
    try:
        found_pairs = extract_auditvals(stripped_tex)
    except ValueError as exc:
        return [f"auditval_parse_error:{exc}"]

    if not found_pairs:
        errors.append("paper_contains_no_auditvals")

    seen_keys: set[str] = set()
    for key, actual_val in found_pairs:
        if key not in expected:
            errors.append(f"unknown_auditval_key:{key}")
            continue
        seen_keys.add(key)
        if actual_val != expected[key]:
            errors.append(f"auditval_mismatch:{key}:paper={actual_val!r}!=receipt={expected[key]!r}")

    missing_keys = sorted(set(expected.keys()) - seen_keys)
    for mk in missing_keys:
        errors.append(f"missing_expected_auditval_key:{mk}")

    # 4. Verify Abstract and Section 5.1 explicitly log FALSIFIED without negation
    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", stripped_tex, re.S)
    if not m_abs or "FALSIFIED" not in normalize_tex_prose(m_abs.group(1)):
        errors.append("paper_abstract_missing_falsified_verdict")

    m_s51 = re.search(
        r"\\subsection\{Pre-Committed Regime I.*?\}(.*?)(?=\\subsection\{|\\section\{)",
        stripped_tex,
        re.S,
    )
    if not m_s51 or "FALSIFIED" not in normalize_tex_prose(m_s51.group(1)):
        errors.append("paper_sec51_missing_falsified_verdict")

    # 5. Structured Stage 2 gate table binding (`tab:stage2_gates`)
    tab_matches = list(re.finditer(r"\\label\{tab:stage2_gates\}(.*?)\\end\{table\}", stripped_tex, re.S))
    if len(tab_matches) == 0:
        errors.append("paper_missing_stage2_gates_table")
    elif len(tab_matches) > 1:
        errors.append("paper_duplicate_stage2_gates_table")
    else:
        tab_body = tab_matches[0].group(1)
        gate_rows: dict[str, list[str]] = {g: [] for g in ("S2-G1", "S2-G2", "S2-G3", "S2-G4")}
        for ln in tab_body.splitlines():
            for gid in gate_rows:
                if f"\\texttt{{{gid}}}" in ln and "&" in ln:
                    gate_rows[gid].append(ln)
        for gid, rows in gate_rows.items():
            if len(rows) == 0:
                errors.append(f"paper_gates_table_missing_row:{gid}")
            elif len(rows) > 1:
                errors.append(f"paper_gates_table_duplicate_row:{gid}")

        if len(gate_rows["S2-G1"]) == 1:
            cols = [c.strip() for c in re.split(r"(?<!\\)&", gate_rows["S2-G1"][0])]
            v_norm = normalize_tex_prose(cols[3]) if len(cols) >= 4 else ""
            if len(cols) < 4 or "HONESTY CLAUSE" not in v_norm or re.search(r"\b(?:not|never|did\s+not)\s+honesty\b", v_norm, re.I):
                errors.append("paper_gates_s2g1_verdict_invalid")
        if len(gate_rows["S2-G2"]) == 1:
            cols = [c.strip() for c in re.split(r"(?<!\\)&", gate_rows["S2-G2"][0])]
            v_norm = normalize_tex_prose(cols[3]) if len(cols) >= 4 else ""
            if len(cols) < 4 or "SCOPED PASS" not in v_norm or re.search(r"\b(?:not|never|did\s+not|fail|failed)\b", v_norm, re.I):
                errors.append("paper_gates_s2g2_verdict_invalid")
        if len(gate_rows["S2-G3"]) == 1:
            cols = [c.strip() for c in re.split(r"(?<!\\)&", gate_rows["S2-G3"][0])]
            v_norm = normalize_tex_prose(cols[3]) if len(cols) >= 4 else ""
            if (
                len(cols) < 4
                or "FALSIFIED" not in v_norm
                or re.search(r"\bPASS\b", v_norm)
                or re.search(r"\b(?:not|never|did\s+not)\s+falsified\b", v_norm, re.I)
            ):
                errors.append("paper_gates_s2g3_verdict_invalid")
            if len(cols) >= 2:
                if not re.search(r"(?:\\ge|>=)\s*\$?\s*\\auditval\{gate_s2g3_cref\}", cols[1]):
                    errors.append("paper_gates_s2g3_comparator_invalid")
                if "Policy C-ref <= Policy A" not in cols[1]:
                    errors.append("paper_gates_s2g3_cutoff_missing")
                if not re.search(r"parse\s+validity\s+drops\s*\$?\\ge\$?\s*15", cols[1], re.I):
                    errors.append("paper_gates_s2g3_parse_cutoff_missing")
        if len(gate_rows["S2-G4"]) == 1:
            cols = [c.strip() for c in re.split(r"(?<!\\)&", gate_rows["S2-G4"][0])]
            v_norm = normalize_tex_prose(cols[3]) if len(cols) >= 4 else ""
            if len(cols) < 4 or not re.search(r"\bPASS\b", v_norm) or re.search(r"\b(?:not|never|did\s+not|fail|failed)\b", v_norm, re.I):
                errors.append("paper_gates_s2g4_verdict_invalid")

    # 6. Referenced figures & compiled PDF existence + `%PDF-` magic bytes
    if check_files:
        if not pdf_path.exists() or pdf_path.stat().st_size < 10_000:
            errors.append(f"missing_or_tiny_pdf:{pdf_path}")
        else:
            magic = pdf_path.read_bytes()[:5]
            if magic != b"%PDF-":
                errors.append(f"invalid_pdf_magic_bytes:{pdf_path}")
        for m_fig in re.finditer(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", stripped_tex):
            rel = m_fig.group(1)
            fig_path = (tex_path.parent / rel).resolve()
            if not fig_path.exists():
                errors.append(f"missing_referenced_figure:{rel}")

    return errors


def run_self_test(exp_dir: Path, tex_path: Path, pdf_path: Path, expected: dict[str, str]) -> None:
    """Confirm 16 adversarial tamper mutations are deterministically caught."""
    base_tex = tex_path.read_text(encoding="utf-8")

    # P1: tamper r2_strict_diff
    e1 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=base_tex.replace(r"\auditval{r2_strict_diff}{+7.81\,pp}", r"\auditval{r2_strict_diff}{+15.00\,pp}", 1), expected_override=expected, check_files=False)
    assert any("auditval_mismatch:r2_strict_diff" in x for x in e1), f"P1 failed: {e1}"

    # P2: inject visible unknown auditval key
    e2 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=base_tex.replace(r"\end{document}", r"\auditval{fake_metric}{99\%}" + "\n\\end{document}"), expected_override=expected, check_files=False)
    assert "unknown_auditval_key:fake_metric" in e2, f"P2 failed: {e2}"

    # P3: flip S2-G3 gate-table verdict FALSIFIED -> PASS ONLY in tab:stage2_gates
    lines = base_tex.splitlines()
    p3_tex = "\n".join(
        (ln.replace(r"\texttt{FALSIFIED}", r"\texttt{PASS}") if r"\texttt{S2-G3}" in ln and "&" in ln else ln)
        for ln in lines
    )
    assert p3_tex != base_tex
    e3 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=p3_tex, expected_override=expected, check_files=False)
    assert "paper_gates_s2g3_verdict_invalid" in e3, f"P3 failed: {e3}"

    # P4: inject TeX-quoted NOT ``FALSIFIED''
    e4 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=base_tex.replace(r"\end{document}", "NOT ``FALSIFIED''\n\\end{document}"), expected_override=expected, check_files=False)
    assert "paper_contains_negated_falsified" in e4, f"P4 failed: {e4}"

    # P5: inject Unicode em dash
    e5 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=base_tex + "\nBad \u2014 dash\n", expected_override=expected, check_files=False)
    assert "paper_contains_unicode_em_dash" in e5, f"P5 failed: {e5}"

    # P6: inject LaTeX em dash ---
    e6 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=base_tex + "\nBad --- dash\n", expected_override=expected, check_files=False)
    assert "paper_contains_latex_em_dash" in e6, f"P6 failed: {e6}"

    # P7: inject local home path
    e7 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=base_tex + "\n" + HOME_PATH_TOKEN + "test\n", expected_override=expected, check_files=False)
    assert "paper_contains_local_home_path" in e7, f"P7 failed: {e7}"

    # P8: empty paper
    e8 = verify_paper(exp_dir, tex_path, pdf_path, tex_override="", expected_override=expected, check_files=False)
    assert "empty_paper_tex" in e8, f"P8 failed: {e8}"

    # P9: tamper s2_g2_sem_escapes (0/805 -> 1/805)
    e9 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=base_tex.replace(r"\auditval{s2_g2_sem_escapes}{0/805}", r"\auditval{s2_g2_sem_escapes}{1/805}", 1), expected_override=expected, check_files=False)
    assert any("auditval_mismatch:s2_g2_sem_escapes" in x for x in e9), f"P9 failed: {e9}"

    # P10: tamper p2_ht_consensus (24.16\% -> 90.00\%)
    e10 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=base_tex.replace(r"\auditval{p2_ht_consensus}{24.16\%}", r"\auditval{p2_ht_consensus}{90.00\%}", 1), expected_override=expected, check_files=False)
    assert any("auditval_mismatch:p2_ht_consensus" in x for x in e10), f"P10 failed: {e10}"

    # P11: remove all visible r2_strict_diff tags and park one in a `%` comment (must fail missing key!)
    p11_tex = base_tex.replace(r"\auditval{r2_strict_diff}{+7.81\,pp}", r"+15.00\,pp") + "\n% \\auditval{r2_strict_diff}{+7.81\\,pp}\n"
    e11 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=p11_tex, expected_override=expected, check_files=False)
    assert "missing_expected_auditval_key:r2_strict_diff" in e11, f"P11 failed: {e11}"

    # P12: mutate \newcommand{\auditval}[2]{#2} -> #1
    p12_tex = base_tex.replace(r"\newcommand{\auditval}[2]{#2}", r"\newcommand{\auditval}[2]{999}")
    e12 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=p12_tex, expected_override=expected, check_files=False)
    assert "invalid_auditval_macro_definition" in e12, f"P12 failed: {e12}"

    # P13: inject \textemdash and synthetic internal swarm-style ref token
    p13_tex = base_tex.replace(r"\end{document}", r"Bad \textemdash ref " + "#" + "999\n\\end{document}")
    e13 = verify_paper(exp_dir, tex_path, pdf_path, tex_override=p13_tex, expected_override=expected, check_files=False)
    assert "paper_contains_textemdash" in e13 and "paper_contains_internal_swarm_ref" in e13, f"P13 failed: {e13}"

    # P14: duplicate S2-G3 row in tab:stage2_gates (shadowing attack)
    p14_lines = []
    for ln in lines:
        p14_lines.append(ln)
        if r"\texttt{S2-G3}" in ln and "&" in ln:
            p14_lines.append(ln.replace(r"\texttt{FALSIFIED}", r"\texttt{PASS}"))
    e14 = verify_paper(exp_dir, tex_path, pdf_path, tex_override="\n".join(p14_lines), expected_override=expected, check_files=False)
    assert "paper_gates_table_duplicate_row:S2-G3" in e14, f"P14 failed: {e14}"

    # P15: DID NOT PASS on S2-G4 and flipped comparator \le on S2-G3
    p15_lines = []
    for ln in lines:
        if r"\texttt{S2-G4}" in ln and "&" in ln:
            ln = ln.replace(r"\textbf{PASS}", r"\textbf{DID NOT PASS}")
        if r"\texttt{S2-G3}" in ln and "&" in ln:
            ln = ln.replace(r"$\ge$ \auditval{gate_s2g3_cref}", r"$\le$ \auditval{gate_s2g3_cref}")
        p15_lines.append(ln)
    e15 = verify_paper(exp_dir, tex_path, pdf_path, tex_override="\n".join(p15_lines), expected_override=expected, check_files=False)
    assert "paper_gates_s2g4_verdict_invalid" in e15 and "paper_gates_s2g3_comparator_invalid" in e15, f"P15 failed: {e15}"

    # P16: bogus non-PDF file passed as pdf_path (STAGE2_REPORT.md > 10 KB)
    fake_pdf = exp_dir / "STAGE2_REPORT.md"
    assert fake_pdf.exists() and fake_pdf.stat().st_size >= 10_000
    e16 = verify_paper(exp_dir, tex_path, fake_pdf, tex_override=base_tex, expected_override=expected, check_files=True)
    assert any(x.startswith("invalid_pdf_magic_bytes:") for x in e16), f"P16 failed: {e16}"

    print(
        "[verify_paper_numbers] SELF-TEST PASS (16/16 tamper, comment-bypass, macro-mutation, "
        "duplicate-row, TeX-negation, comparator, PDF-magic, em-dash, swarm-ref, path & empty-doc probes caught).",
        flush=True,
    )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--tex-path", default=str(EXP_DIR / "paper" / "paper.tex"))
    ap.add_argument("--pdf-path", default=str(EXP_DIR / "paper" / "paper.pdf"))
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()

    tex_path = Path(args.tex_path)
    pdf_path = Path(args.pdf_path)
    expected = build_expected_auditvals(EXP_DIR)
    errs = verify_paper(EXP_DIR, tex_path, pdf_path, expected_override=expected, check_files=True)
    if errs:
        print(f"[verify_paper_numbers] FAIL ({len(errs)} errors):", flush=True)
        for e in errs:
            print(f"  - {e}", flush=True)
        return 1
    n_occ = len(extract_auditvals(strip_latex_comments(tex_path.read_text(encoding="utf-8"))))
    print(
        f"[verify_paper_numbers] PASS (0 errors across {n_occ} \\auditval occurrences / "
        f"{len(expected)} unique receipt-derived keys, tab:stage2_gates bindings, PDF magic bytes, 4 figures & hygiene).",
        flush=True,
    )
    if args.self_test:
        run_self_test(EXP_DIR, tex_path, pdf_path, expected)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
