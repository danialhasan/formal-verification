# Multi-Model Tournament & Cross-Family Soundness Auditor Protocol

This repository is designed for **parallel multi-model autoresearch** where frontier models from different families compete to accelerate the Rust TLA+ model checker (`engine/`) in isolated git worktrees, gated by:
1. A deterministic **TLC Oracle** (`bench/oracle.json`),
2. `everystate`'s native **worker & community conformance suites**, and
3. An **Adversarial Cross-Family Soundness Auditor** that tries to break every winning optimization before it merges to `main`.

---

## 1. Lane Topology

Run `./scripts/spawn-model-lanes.sh` to create 4 isolated git worktrees inside `.lanes/` (gitignored):

| Worktree | Branch | Assigned Role / Model Family | Focus Areas |
|---|---|---|---|
| `.lanes/neon/` | `lane/neon` | **Gemini 4 Neon** (`xhigh`) | Global compiler analysis, static invariant/conjunct slicing, liveness graph & tableau optimization |
| `.lanes/sol/` | `lane/sol` | **GPT / Codex Sol** | Low-level Rust data layouts, allocation elimination, cache-friendly `FpSet` / SIMD / bit-packed state representations |
| `.lanes/opus/` | `lane/opus` | **Claude Opus** | Formal TLA+ semantics edge cases, recursive operator compilation, parallel BFS / lock-free frontier sync |
| `.lanes/auditor/` | `lane/auditor` | **Adversarial Soundness Auditor** *(always a DIFFERENT model family than the author)* | Constructs counterexample TLA+ specs where the candidate optimization disagrees with `tlc` |

---

## 2. Tournament Round Protocol

### Phase A — Parallel Independent Exploration
1. Run `./scripts/spawn-model-lanes.sh --reset` so competitor lanes branch from the current verified `main` HEAD.
2. Competitor lanes (`neon`, `sol`, `opus`) iterate in parallel following `program.md`.
3. Official `--runs 3` leaderboard timings are serialized in Phase B to avoid CPU/SLC cache contention.

### Phase B — Serialized Clean-Machine Official Benchmark
```bash
for lane in neon sol opus; do
  caffeinate -i node bench/bench.mjs \
    --bin ".lanes/$lane/engine/target/release/everystate" \
    --label "roundN-$lane" \
    --runs 3 --workers 1,auto \
    --baseline bench/baseline-stock-041.json \
    --json-out "bench/runs/roundN-$lane.json"
done
```

### Phase C — Cross-Family Adversarial Soundness Audit (Mandatory Before Merge)
No winning branch merges into `main` until a **different model family** audits `git diff main..lane/<winner>` inside `.lanes/auditor/`:

- `lane/neon` (Gemini) → audited by **Codex Sol** or **Claude Opus**
- `lane/sol` (OpenAI) → audited by **Gemini 4 Neon** or **Claude Opus**
- `lane/opus` (Anthropic) → audited by **Gemini 4 Neon** or **Codex Sol**

**Auditor Attack Checklist (8 Classic TLA+ Soundness Traps):**
1. **Short-circuit & evaluation-order errors** (division-by-zero, domain out-of-bounds, `CHOOSE` failure)
2. **Impure / order-dependent operators** (`TLCGet("level")`, `TLCSet`, `RandomElement`, `Print`, `IOExec`)
3. **`SYMMETRY`, `VIEW`, `CONSTRAINT`, `ACTION_CONSTRAINT`, `ALIAS`** (remember: TLC checks invariants on constraint-rejected states!)
4. **Aliasing & variable shadowing** (`LET`, quantifiers, `INSTANCE ... WITH`, cfg overrides)
5. **Liveness & stuttering** (`ENABLED <<A>>_v`, `WF`/`SF`, self-loop edges)
6. **Multi-worker determinism** (`-workers auto` exact match vs `-workers 1`)
7. **Error reporting & trace fidelity** (exit code, violation name, trace length)
8. **Overflow / arity limits** (`>64` / `>128` vars, empty sets, non-enumerable `Nat`/`STRING`, recursive operators)

Auditor writes targeted adversarial `.tla`/`.cfg` specs in `bench/adversarial/`, runs `node bench/audit-adversarial.mjs --bin <candidate>`, and emits `SOUND_APPROVED` (merge + keep specs permanently) or `SOUNDNESS_BUG_FOUND` (reject + commit counterexample permanently so no future lane repeats it).
