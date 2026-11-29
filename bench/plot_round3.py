import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "axes.edgecolor": "#cbd5e1",
    "axes.linewidth": 0.9,
})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(13.2, 4.9), dpi=180, gridspec_kw={"width_ratios": [1.35, 1.0]})
fig.patch.set_facecolor("#ffffff")

# Panel A: Per-model Wall Time (ms, log scale, -workers auto) comparing Java TLC, Stock 0.4.1, and Round-3 Bit-Packed
models = ["GameOfLife\n(65.5k states)", "Commit\n(2.3M trans)", "Philosophers\n(525k trans)", "Pipeline36\n(36 vars+live)", "Queue\n(87k trans)"]
tlc_ms = [1914.3, 1662.0, 805.3, 807.0, 504.1]
stock_ms = [6562.3, 470.3, 177.8, 83.0, 74.0]
r3_ms = [8.0, 29.8, 20.9, 13.7, 10.0]

x = np.arange(len(models))
w = 0.25
b1 = ax1.bar(x - w, tlc_ms, width=w, label="Java TLC (JVM, auto)", color="#94a3b8", edgecolor="none")
b2 = ax1.bar(x, stock_ms, width=w, label="Stock everystate 0.4.1 (auto)", color="#475569", edgecolor="none")
b3 = ax1.bar(x + w, r3_ms, width=w, label="This engine: Round-3 Bit-Packed (auto)", color="#1d4ed8", edgecolor="none")

ax1.set_yscale("log")
ax1.set_ylim(3, 22000)
ax1.set_xticks(x)
ax1.set_xticklabels(models, fontsize=8.8, color="#0f172a")
ax1.set_ylabel("Median Wall Time (ms, log scale - lower is faster)", fontsize=9.2, color="#0f172a", fontweight="bold")
ax1.set_title("Per-Model Verification Time (Apple M2 Pro, 100% Exact TLC Parity)", fontsize=10.2, fontweight="bold", color="#0f172a", pad=10)
ax1.grid(axis="y", linestyle="--", alpha=0.45, color="#cbd5e1")
ax1.set_axisbelow(True)
ax1.spines["top"].set_visible(False)
ax1.spines["right"].set_visible(False)

for rect, val, s041 in zip(b3, r3_ms, stock_ms):
    sp = s041 / val
    lbl = f"{val:.1f}ms\n({818 if val==8.0 else round(sp)}x)" if sp >= 10 else f"{val:.1f}ms\n({sp:.1f}x)"
    ax1.text(rect.get_x() + rect.get_width() * 0.58, val * 1.24, lbl, ha="center", va="bottom", fontsize=7.1, fontweight="bold", color="#1d4ed8", bbox=dict(facecolor="#ffffff", edgecolor="none", alpha=0.82, pad=0.6))
ax1.legend(frameon=True, facecolor="#f8fafc", edgecolor="#e2e8f0", fontsize=8.2, loc="upper right")

# Panel B: Total 5-Model Suite Time (ms) & Peak RAM (MB) side-by-side normalized bars with exact labels
categories = ["Total 5-Model Time\n(-workers auto)", "Peak Memory (RAM)\n(-workers auto)"]
tlc_vals = [5692.8, 1511.6]
stock_vals = [7367.5, 132.9]
r3_vals = [82.5, 26.8]

# Normalize each group to max for clean visual comparison while printing exact values
y = np.arange(len(categories))
h = 0.24
for idx, (label, vals, color) in enumerate([
    ("Java TLC (JVM)", tlc_vals, "#94a3b8"),
    ("Stock everystate 0.4.1", stock_vals, "#475569"),
    ("Round-3 Bit-Packed (ours)", r3_vals, "#059669"),
]):
    norm = [v / max(tlc_vals[i], stock_vals[i]) * 100 for i, v in enumerate(vals)]
    bars = ax2.barh(y + (idx - 1) * h, norm, height=h, label=label, color=color)
    for bi, (bar, raw_v) in enumerate(zip(bars, vals)):
        unit = "ms" if bi == 0 else "MB"
        extra = ""
        if idx == 2 and bi == 0:
            extra = "  (89x faster vs 0.4.1, 69x vs TLC)"
        elif idx == 2 and bi == 1:
            extra = "  (56x less RAM vs TLC)"
        ax2.text(bar.get_width() + 1.8, bar.get_y() + bar.get_height() / 2,
                 f"{raw_v:,.1f} {unit}{extra}", va="center", ha="left",
                 fontsize=8.2, fontweight="bold" if idx == 2 else "normal",
                 color="#065f46" if idx == 2 else "#334155")

ax2.set_yticks(y)
ax2.set_yticklabels(categories, fontsize=9.0, fontweight="bold", color="#0f172a")
ax2.set_xlim(0, 152)
ax2.set_xticks([])
ax2.set_title("Full 5-Model Suite: Wall Time & Peak RAM", fontsize=10.2, fontweight="bold", color="#0f172a", pad=10)
ax2.spines["top"].set_visible(False)
ax2.spines["right"].set_visible(False)
ax2.spines["bottom"].set_visible(False)
ax2.invert_yaxis()
ax2.legend(frameon=True, facecolor="#f8fafc", edgecolor="#e2e8f0", fontsize=8.0, loc="lower right")

fig.suptitle("Formal Verification Benchmark: Bit-Packed Rust TLA+ Engine vs. Stock everystate 0.4.1 & Java TLC", fontsize=11.6, fontweight="bold", color="#0f172a", y=0.98)
plt.tight_layout(rect=[0, 0, 1, 0.94])

out_dir = Path("/Users/danialhasan/OpenResearch/formal-verification/bench")
fig.savefig(out_dir / "round3_benchmark.svg", format="svg")
fig.savefig(out_dir / "round3_benchmark.png", format="png")
print("WROTE_BENCHMARK_CHARTS")
