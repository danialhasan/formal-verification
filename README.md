# Formal Verification & Fast TLA+ Autoresearch

Personal OpenResearch workspace for building and benchmarking a faster, 100%-sound, TLC-compatible TLA+ model checker in Rust (`engine/`, MIT-licensed fork of [`mattzcarey/everystate`](https://github.com/mattzcarey/everystate) at `875466d`), driven by multi-model autoresearch lanes, a frozen TLC oracle gate, differential fuzzing, and bit-packed hardware-ceiling probes.

## Structure

- `engine/` — Rust TLA+ model checker (`cargo build --release` → `engine/target/release/everystate`). Upstream MIT license & attribution preserved in `engine/LICENSE`.
- `models/` — Public/original benchmark corpus (`Commit`, `GameOfLife`, `Philosophers`, `Queue`, `Pipeline36`, and negative bug-detection gate `Store`).
- `bench/` — Deterministic oracle-gated benchmark runner (`bench.mjs`), frozen TLC oracle (`oracle.json`), baselines (`baseline-*.json`), and adversarial soundness suite (`audit-adversarial.mjs`, `adversarial/`).
- `fuzz/` — Differential fuzzer (`diff-fuzz.mjs`) hunting `everystate` vs JVM `tlc` semantic parity bugs (includes 2 reproduced `everystate 0.4.1` parity regressions).
- `probe/flashstate-probe/` — Standalone Rust bit-packed silicon-ceiling probe (`GameOfLife` 4×4 in `u16`, `Pipeline36` 36-var finite-domain BFS in `u64`).
- `scripts/spawn-model-lanes.sh` — Spawns isolated per-model git worktrees (`.lanes/{neon,sol,opus,auditor}`) for multi-model tournament rounds.
- `orx/` — OpenResearch (`orx`) telemetry dashboard view & stage plan.
- `program.md` & `MULTI-MODEL.md` — Autonomous iteration rules, hot-path roadmap, and cross-family adversarial soundness auditing protocol.

## Branches

- `main` — Clean upstream `everystate 0.4.1` (`875466d`) baseline + benchmark/oracle/fuzz/probe harness.
- `lane/neon` — Round-1 verified optimization candidate (level-0 constant folding, `Subseteq`/`FnSet`/`Cross`/`Powerset`/`RecSet` compilation, 128-var `UNCHANGED`, conjunct-level invariant dependency slicing, compiled liveness atoms, and large-frontier parallel start), pending cross-family audit by Codex Sol / Claude Opus before merging to `main`.

## Quick Start

```bash
# Build current branch engine
cd engine && cargo build --release && cd ..

# Run oracle-gated benchmark against stock everystate 0.4.1
node bench/bench.mjs --bin engine/target/release/everystate \
  --label current --runs 3 --workers 1,auto \
  --baseline bench/baseline-stock-041.json

# Run adversarial soundness suite against JVM tlc
node bench/audit-adversarial.mjs --bin engine/target/release/everystate

# Run differential parity fuzzer against JVM tlc
EVERYSTATE_BIN=./engine/target/release/everystate node fuzz/diff-fuzz.mjs

# Spawn multi-model tournament worktrees
./scripts/spawn-model-lanes.sh
```
