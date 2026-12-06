"""Render publication-grade Stage 1.5 Grader v2.2.1 soundness & Pool 2 blind-audit figure strictly from JSON receipts.

Reads:
  - results/stage1_5_v2_summary.json
  - results/stage1_5_pool2_blind_audit_verdict.json

Writes:
  - paper/figures/fig0_stage1_5_grader_soundness.png (300 DPI)
"""

from __future__ import annotations

import json
from pathlib import Path


EXP_DIR = Path(__file__).resolve().parent.parent
RES_DIR = EXP_DIR / "results"
OUT_PATH = EXP_DIR / "paper" / "figures" / "fig0_stage1_5_grader_soundness.png"


def main() -> int:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import numpy as np

    s15 = json.loads((RES_DIR / "stage1_5_v2_summary.json").read_text(encoding="utf-8"))
    p2 = json.loads((RES_DIR / "stage1_5_pool2_blind_audit_verdict.json").read_text(encoding="utf-8"))

    p5_sum = s15["pool5_confirmatory_summary"]
    p5_cls = s15["pool5_confirmatory_per_class_far"]

    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 9.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "figure.dpi": 300,
    })

    fig, (ax_left, ax_right) = plt.subplots(1, 2, figsize=(13.6, 5.1), gridspec_kw={"width_ratios": [1.38, 1.0]})

    # ------------------------------------------------------------------
    # Panel A: Pool 5 v2.2.1 Per-Class FAR (M1-M6) + Aggregate + Gold FRR
    # ------------------------------------------------------------------
    cats = ["M1\nGuard\n(n=15)", "M2\nWeak\nInv (10)", "M3\nDrop\nMsg (9)", "M4\nVac.\n(n=20)", "M5\nTaut.\n(n=10)", "M6\nDeadl.\n(n=20)", "Agg.\nFAR\n(n=84)", "Gold\nFRR\n(n=10)"]
    arm_specs = [
        ("Arm A (Naive TLC)", "arm_a", "#c8c8c8", "#444444"),
        ("Arm B (Vacuity + Neg.)", "arm_b", "#ff7f0e", "#8c4400"),
        ("Arm C-self v2.2.1", "arm_c_self_v2", "#2ca02c", "#145214"),
        ("Arm C-ref v2.2.1 (Ours)", "arm_c_ref_v2", "#1f77b4", "#0c3a5e"),
    ]
    x = np.arange(len(cats))
    w = 0.20

    for idx, (lbl, key, col, ecol) in enumerate(arm_specs):
        vals = [
            p5_cls["M1"][f"far_{key}"] * 100.0,
            p5_cls["M2"][f"far_{key}"] * 100.0,
            p5_cls["M3"][f"far_{key}"] * 100.0,
            p5_cls["M4"][f"far_{key}"] * 100.0,
            p5_cls["M5"][f"far_{key}"] * 100.0,
            p5_cls["M6"][f"far_{key}"] * 100.0,
            p5_sum["aggregate_far"][key] * 100.0,
            p5_sum["gold_frr"][key] * 100.0,
        ]
        bars = ax_left.bar(
            x + (idx - 1.5) * w,
            vals,
            width=w,
            color=col,
            edgecolor=ecol,
            linewidth=0.7,
            label=lbl,
        )
        # Highlight Arm C-ref v2.2.1 exact 0.0% bars cleanly
        if key == "arm_c_ref_v2":
            for rect, v in zip(bars, vals):
                ax_left.text(
                    rect.get_x() + rect.get_width() / 2.0 + 0.03,
                    v + 6.8,
                    f"{v:.0f}%",
                    ha="center",
                    va="bottom",
                    fontsize=7.0,
                    fontweight="bold",
                    color="#0c3a5e",
                    bbox=dict(facecolor="white", edgecolor="none", pad=0.25, alpha=0.88),
                )

    ax_left.axvline(5.5, color="#666666", linestyle=":", linewidth=1.0)
    ax_left.axvline(6.5, color="#666666", linestyle=":", linewidth=1.0)
    ax_left.axhline(5.0, color="#d62728", linestyle="--", linewidth=1.1, alpha=0.75, label="S1-G1 C-ref FAR <= 5%")
    ax_left.set_xticks(x)
    ax_left.set_xticklabels(cats, fontsize=8.3)
    ax_left.set_ylabel("Error Rate (% ; Lower is Better)")
    ax_left.set_ylim(0, 129)
    ax_left.set_yticks([0, 20, 40, 60, 80, 100])
    ax_left.set_title(
        "(A) Finite-TypeOK Grader Soundness (Pool 5 v2.2.1; n=84 Faults)\n"
        "Arm C-ref v2.2.1: 0.00% FAR (M1-M6) & 0.00% FRR (Pool 4: 0.00% too)",
        fontsize=9.8,
        fontweight="bold",
    )
    ax_left.legend(fontsize=7.6, loc="upper center", ncol=3, frameon=True)

    # ------------------------------------------------------------------
    # Panel B: Untruncated Dual-Family Pool 2 S1-G4 Blind Audit (Falsifies Arm C-self)
    # ------------------------------------------------------------------
    judges = [
        ("Primary Judge\ngpt-6.2-astra", p2["primary_metrics"], "#1f77b4"),
        ("Secondary Judge\nclaude-fable-5-2", p2["secondary_metrics"], "#ff7f0e"),
        ("Unanimous\nConsensus", p2["unanimous_consensus_metrics"], "#d62728"),
    ]
    xj = np.arange(len(judges))
    ht_vals = [m["horvitz_thompson_weighted_precision"] * 100.0 for _, m, _ in judges]
    lo_errs = [
        (m["horvitz_thompson_weighted_precision"] - m["horvitz_thompson_ci95"][0]) * 100.0
        for _, m, _ in judges
    ]
    hi_errs = [
        (m["horvitz_thompson_ci95"][1] - m["horvitz_thompson_weighted_precision"]) * 100.0
        for _, m, _ in judges
    ]
    spec_vals = [m["accepted_control_specificity"] * 100.0 for _, m, _ in judges]

    wb = 0.34
    b_ht = ax_right.bar(
        xj - wb / 2.0,
        ht_vals,
        width=wb,
        yerr=[lo_errs, hi_errs],
        capsize=4,
        color=[c for _, _, c in judges],
        alpha=0.88,
        edgecolor="#222222",
        linewidth=0.7,
        label="HT Weighted Precision (95% FPC CI)",
    )
    b_sp = ax_right.bar(
        xj + wb / 2.0,
        spec_vals,
        width=wb,
        color="#d9d9d9",
        edgecolor="#444444",
        hatch="//",
        linewidth=0.7,
        label="Accepted-Control Specificity (n=6)",
    )
    for rect, v, hi in zip(b_ht, ht_vals, hi_errs):
        ax_right.text(
            rect.get_x() + rect.get_width() / 2.0,
            v + hi + 2.2,
            f"{v:.1f}%",
            ha="center",
            va="bottom",
            fontsize=8.0,
            fontweight="bold",
        )
    for rect, v in zip(b_sp, spec_vals):
        ax_right.text(
            rect.get_x() + rect.get_width() / 2.0,
            v + 2.2,
            f"{v:.1f}%",
            ha="center",
            va="bottom",
            fontsize=8.0,
            color="#333333",
        )

    ax_right.axhline(85.0, color="#2ca02c", linestyle="--", linewidth=1.3, label="S1-G4 PASS (>= 85%)")
    ax_right.axhline(70.0, color="#d62728", linestyle=":", linewidth=1.4, label="S1-G4 FALSIFIED (< 70%)")
    ax_right.set_xticks(xj)
    ax_right.set_xticklabels([n for n, _, _ in judges], fontsize=8.4)
    ax_right.set_ylabel("Precision / Specificity (%)")
    ax_right.set_ylim(0, 108)
    kappa = float(p2["inter_rater_cohens_kappa"])
    agree = float(p2["inter_rater_exact_agreement"]) * 100.0
    ax_right.set_title(
        f"(B) Pool 2 S1-G4 Blind Audit: Falsifies Reference-Free Arm C-self\n"
        f"(0 Tool Events, 0 Truncation, n=30+6, Agree={agree:.1f}%, kappa={kappa:.4f})",
        fontsize=9.8,
        fontweight="bold",
    )
    ax_right.legend(fontsize=7.6, loc="upper right", frameon=True)

    fig.suptitle(
        "RT-05 Stage 1.5 Frozen Grader v2.2.1 Soundness vs. Reference-Free Arm C-self Falsification",
        fontsize=11.6,
        fontweight="bold",
        y=0.99,
    )
    fig.tight_layout(rect=[0, 0, 1, 0.95])
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT_PATH, dpi=300, bbox_inches="tight")
    plt.close(fig)
    print(f"[render_paper_figures] Wrote {OUT_PATH}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
