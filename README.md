# Formal Verification & Fast TLA+ Autoresearch

[![Open In Colab — GPU Bit-Packed TLA+ BFS](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/danialhasan/formal-verification/blob/main/probe/gpu-bfs/gpu_tla_bfs_colab.ipynb)

Personal OpenResearch workspace for engineering and benchmarking a faster, **100%-sound, TLC-compatible TLA+ model checker** in Rust (`engine/`, MIT-licensed fork of [`mattzcarey/everystate`](https://github.com/mattzcarey/everystate) at `875466d`), driven by multi-model autoresearch lanes, a frozen JVM TLC oracle gate, cross-family adversarial soundness auditing, differential fuzzing, and CPU/GPU bit-packed hardware-ceiling probes.

---

## Verified Round-2 Performance (`main`, M2 Pro, median of 3 runs, 100% Exact TLC Oracle Parity)

| Model | States (Gen / Dist / Depth) | JVM `tlc` (`w=1` / `auto`) | Stock `everystate 0.4.1` (`w=1` / `auto`) | Round 1 `neon-v1` (`w=1` / `auto`) | **Round 2 `main`** (`w=1` / `auto`) | Speedup vs `0.4.1` (`w=1` / `auto`) | Speedup vs JVM `tlc` (`w=1` / `auto`) |
|---|---|---:|---:|---:|---:|---:|---:|
| **Pipeline36** *(36 vars, 12 invs, 3 liveness)* | 18,605 / 4,209 / 28 | 1127.2 / 807.0 ms | 88.7 / 83.0 ms | 33.7 / 28.4 ms | **33.4 / 29.6 ms** | **2.65× / 2.80×** | **33.7× / 27.3×** |
| **Commit** *(2PC, 2.3M transitions)* | 2,304,538 / 282,251 / 23 | 5256.8 / 1662.0 ms | 2029.6 / 470.3 ms | 1838.8 / 365.4 ms | **1721.9 / 343.7 ms** | **1.18× / 1.37×** | **3.05× / 4.84×** |
| **GameOfLife** *(N=4, recursive `Sum` + `sc`)* | 131,072 / 65,536 / 1 | 8587.8 / 1914.3 ms | 6581.4 / 6562.3 ms | 6549.4 / 758.3 ms | **1285.8 / 191.3 ms** | **5.12× / 34.31×** | **6.68× / 10.01×** |
| **Philosophers** *(5-seat deadlock-free)* | 524,551 / 128,889 / 51 | 1336.6 / 805.3 ms | 450.6 / 177.8 ms | 345.2 / 87.6 ms | **345.6 / 87.0 ms** | **1.30× / 2.04×** | **3.87× / 9.26×** |
| **Queue** *(bounded FIFO)* | 87,361 / 44,044 / 15 | 453.3 / 504.1 ms | 75.4 / 74.0 ms | 40.4 / 19.2 ms | **38.4 / 17.8 ms** | **1.97× / 4.16×** | **11.8× / 28.3×** |
| **Store** *(negative bug-detection gate)* | 13 / 12 / 5 (`NoLostUpdates`) | 302.5 / 294.8 ms | 36.9 / 35.7 ms | 4.8 / 4.9 ms | **4.5 / 4.4 ms** | **8.23× / 8.04×** | **67.2× / 67.0×** |
| **Total (5 perf models)** | — | 16,761.7 / 5,692.8 ms | 9,225.7 / 7,367.5 ms | 8,807.5 / 1,258.8 ms | **3,425.0 / 669.4 ms** | **2.69× / 11.01×** | **4.89× / 8.50×** |
| **Geomean Speedup (vs `0.4.1`)** | — | 0.265× / 0.318× | 1.000× / 1.000× | 1.481× / 3.030× | **2.102× / 4.072×** *(2.926× all)* | — | **7.93× / 12.82×** |
| **Peak RSS** | — | 680.9 / 1511.6 MB | 121.7 / 132.9 MB | 120.6 / 129.6 MB | **115.7 / 129.4 MB** | **-4.9% / -2.6%** | **5.9× / 11.7× lower** |

---

## Soundness & Parity Verification Gates (100% Green on `main`)

1. **Cross-Family Adversarial Soundness Audit (`bench/audit-adversarial.mjs`) — `SOUND_APPROVED` (8/8 specs × 2 worker modes = 16/16 exact TLC parity):**
   - **Auditor:** OpenAI Codex Sol (`gpt-6.2-sol`) independently audited Gemini 4 Neon's Round-1 branch (`lane/neon` `446e48f`) against the 8 classic TLA+ soundness traps in `MULTI-MODEL.md` inside `.lanes/auditor/`.
   - **3 real soundness regressions caught by Codex Sol & permanently fixed before merge:**
     - `AdvFilterMembership` — Eager materialization of `SetK::Filter` into `SetK::Enum` bypassed base-set membership type checks (`exit 76`). Fixed by never rewriting `SetK::Filter` into `SetK::Enum` during constant folding.
     - `AdvSubsetIdentity` — `K::Subseteq` `Rc::ptr_eq` shortcut skipped lazy set enumeration errors (`exit 76`). Fixed by restricting `ptr_eq` to already-enumerated `SetK::Enum` sets only.
     - `AdvRecursiveMemo` — Provisional `0` recursion guard in `modules.rs::def_level` poisoned mutually recursive operators (`ReadA`/`ReadB`) as level-0 constants (`exit 12` false violation). Fixed with exact monotone least-fixed-point level inference across cyclic definitions.
   - All 3 counterexample specs are permanently committed in `bench/adversarial/` alongside the original 5 (`AdvConstraintInv`, `AdvImpureInv`, `AdvLivenessFairness`, `AdvShortCircuit`, `AdvUnchanged36`).
2. **Differential Parity Fuzzer (`fuzz/diff-fuzz.mjs`) — `14/14 PASS, 0 MISMATCH` (`74.62×` faster than JVM TLC):**
   - Fixed both upstream `everystate 0.4.1` vs JVM `tlc` semantic parity regressions:
     - `13_parity_extends_shadowing` — Rejects module-level redefinition of symbols imported via `EXTENDS` with exit code `150` (matching SANY).
     - `14_parity_unbound_fairness` — Eagerly evaluates fairness `ENABLED <<A>>_v` atoms across reachable states (matching TLC's `LiveCheck` state evaluation, caching results in `state_cache`), catching unconstrained primed variables in `WF`/`SF` with exit code `255`.
3. **Native Conformance & Multi-Worker Determinism Suites:**
   - `engine/test/workers.mjs` (`-workers 4 --repeat 2`): **27/27 PASS** (byte-for-byte identical output, traces, and state graphs vs `-workers 1`).
   - `engine/test/community.mjs`: **21/21 PASS** across official CommunityModules test specs and fixtures.

---

## Round-1 & Round-2 Compiler / Engine Optimizations Landed on `main`

- **Round 1 (`lane/neon`, audited & merged):** Lazy level-0 constant folding, compiled `Subseteq`/`FnSet`/`Cross`/`Powerset`/`RecSet`, 128-variable `UNCHANGED` bitmasks + primeless guard compilation, conjunct-level invariant dependency slicing (`changed_mask` + static `var_reads`), compiled liveness atoms (`LivePred`/`LiveAct`) with flat product table & reusable `ENABLED` buffer, and large-frontier parallel worker startup.
- **Round 2 (`main`):**
  - Direct compiled application of non-recursive `E::FnDef` constructors (including through parameterless definitions and by-name parameters, eliminating millions of `LazyFcn` + `Ctx` allocations),
  - Direct self-recursive operator specialization (`RecSlot`) with by-name invariant parameters + stack-local slot save/restore, plus zero-allocation iterative set-fold loop compilation for `IF S = {} THEN base ELSE LET x == CHOOSE x \in S : TRUE IN item(x) + Self(..., S \ {x})`,
  - Bounded pure level-0 single-slot `E::SetMap` memoization + `Bnds` closed level-0 bound-set enumeration cache (`let_closed`-aware),
  - Constant folding for closed level-0 `E::Rec` and `E::Op(K::Tuple)` + head-element fast path in `set_one`.

---

## GPU-Accelerated Bit-Packed TLA+ BFS Probe (`probe/gpu-bfs/`)

[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/danialhasan/formal-verification/blob/main/probe/gpu-bfs/gpu_tla_bfs_colab.ipynb)

Explores the silicon ceiling of finite-domain TLA+ state-space exploration using **Triton CUDA parallel bit-packed transition kernels** and a **lock-free 64-bit GPU open-addressing hash table (`tl.atomic_cas`) + block-compacted BFS frontier (`tl.sum` + `tl.cumsum` + `tl.atomic_add`)**.

### Verified Live NVIDIA Tesla T4 CUDA Results (`probe/gpu-bfs/results_cuda.json`)

Measured live on Google Colab **NVIDIA Tesla T4** (`14.56 GB`, SM 7.5, 40 SMs, CUDA `13.0`, PyTorch `2.14.1+cu130`, Triton `3.8.0`) — 100% exact state counts, zero hash-table overflows, and full TLC oracle parity on `GameOfLife` N=4:

#### 1. `GameOfLife` End-to-End Throughput Ladder (JVM TLC → Rust → Bit-Packed CPU → Triton CUDA GPU)

| Engine / Backend | Model | States (Gen / Dist / Depth) | Median Time | Throughput (Generated / s) | Speedup vs Stock `0.4.1` (`auto`) |
|---|---|---|---:|---:|---:|
| JVM `tlc` (`w=1` / `auto`, M2 Pro) | `GameOfLife` N=4 | 131,072 / 65,536 / 1 | 8,587.8 / 1,914.3 ms | 0.015M / 0.068M/s | 0.76× / 3.43× |
| Stock `everystate 0.4.1` (`w=1` / `auto`, M2 Pro) | `GameOfLife` N=4 | 131,072 / 65,536 / 1 | 6,581.4 / 6,562.3 ms | 0.020M / 0.020M/s | 1.00× |
| Round-2 Rust `main` (`w=1` / `auto`, M2 Pro) | `GameOfLife` N=4 | 131,072 / 65,536 / 1 | 1,285.8 / 191.3 ms | 0.102M / 0.685M/s | 5.10× / 34.31× |
| Rust `flashstate-probe` (1-thread `u16`, M2 Pro) | `GameOfLife` N=4 | 131,072 / 65,536 / 1 | 13.728 ms | 9.55M/s *(4.77M trans/s)* | 478× |
| **Triton CUDA GPU (Tesla T4, 16-bit kernel)** | `GameOfLife` N=4 *(158 fixed pts)* | **131,072 / 65,536 / 1** | **0.066 ms** | **1,995.34M/s** *(997.7M trans/s)* | **99,900×** *(209× vs CPU probe)* |
| **Triton CUDA GPU (Tesla T4, 25-bit kernel)** | `GameOfLife` N=5 *(725 fixed pts)* | **67,108,864 / 33,554,432 / 1** | **6.156 ms** | **10,901.42M/s** *(5.45B trans/s)* | **10.90B states/s** |

#### 2. General 64-Bit Packed Multi-Lane Concurrency Lattice (`tl.atomic_cas` GPU Hash Table + Compacted BFS Frontier)

| Backend | Lattice | States (Gen / Dist / Depth) | GPU Table Cap / Max Frontier | Median Time | Throughput (Gen / Dist per s) |
|---|---|---|---:|---:|---:|
| Rust `flashstate-probe` (1-thread `U64Set`, M2 Pro) | 4-lane (`12^4`) | 76,033 / 20,736 / 45 | 65,536 / 1,156 | 0.345 ms | 220.49M / 60.13M/s |
| **Triton CUDA GPU (Tesla T4, `tl.atomic_cas`)** | 4-lane (`12^4`) | **76,033 / 20,736 / 45** | 65,536 / 1,156 | 5.621 ms *(launch-bound)* | 13.53M / 3.69M/s |
| **Triton CUDA GPU (Tesla T4, `tl.atomic_cas`)** | 6-lane (`12^6`) | **16,422,913 / 2,985,984 / 67** | 8,388,608 / 137,292 | **37.802 ms** | **434.44M / 78.99M/s** |
| **Triton CUDA GPU (Tesla T4, `tl.atomic_cas`)** | 7-lane (`12^7`) | **229,920,769 / 35,831,808 / 78** | 134,217,728 (1.07 GB) / 1,528,688 | **292.589 ms** | **785.81M / 122.46M/s** |

- **Crossover insight:** Tiny graphs (`12^4`, max frontier `1,156`) are dominated by per-level CUDA kernel launch + host sync latency (~0.125 ms/level), where single-threaded Rust `flashstate-probe` (`0.345 ms`) wins. Once BFS frontiers saturate the GPU's 40 SMs (`12^6` at 2.99M distinct states, `12^7` at **35.83M distinct / 229.92M generated states**), the lock-free `tl.atomic_cas` GPU hash table reaches **785.81M generated states/s** (**3.56×** single-threaded Apple Silicon `flashstate-probe` throughput at **1,728×** larger state space).
- See [`probe/gpu-bfs/README.md`](probe/gpu-bfs/README.md) and [`probe/gpu-bfs/results_cuda.json`](probe/gpu-bfs/results_cuda.json) for full kernel notes, Triton 3.8 CUDA fixes, and per-run timings.

---

## Repository Structure

- `engine/` — Rust TLA+ model checker (`cargo build --release` → `engine/target/release/everystate`). Upstream MIT license & attribution preserved in `engine/LICENSE`.
- `models/` — Public/original benchmark corpus (`Commit`, `GameOfLife`, `Philosophers`, `Queue`, `Pipeline36`, and negative bug-detection gate `Store`).
- `bench/` — Deterministic oracle-gated benchmark runner (`bench.mjs`), frozen TLC oracle (`oracle.json`), baselines (`baseline-*.json`), verified runs (`runs/`), and 8-spec adversarial soundness suite (`audit-adversarial.mjs`, `adversarial/`).
- `fuzz/` — Differential fuzzer (`diff-fuzz.mjs`, `tlc-runner.mjs`) hunting `everystate` vs JVM `tlc` semantic parity bugs (now **14/14 PASS**).
- `probe/flashstate-probe/` — Standalone Rust bit-packed CPU silicon-ceiling probe (`GameOfLife` 4×4 in `u16`, 4-lane lattice in `u64`).
- `probe/gpu-bfs/` — Triton CUDA GPU bit-packed BFS & `tl.atomic_cas` hash-table probe (`gpu_bfs_tla.py`) + 1-click Colab notebook (`gpu_tla_bfs_colab.ipynb`).
- `scripts/spawn-model-lanes.sh` — Spawns/resets isolated per-model git worktrees (`.lanes/{neon,sol,opus,auditor}`) for multi-model tournament rounds.
- `orx/` — OpenResearch (`orx`) telemetry dashboard view & stage plan.
- `program.md` & `MULTI-MODEL.md` — Autonomous iteration rules, hot-path roadmap, and cross-family adversarial soundness auditing protocol.

## Quick Start

```bash
# Build current engine
cd engine && cargo build --release && cd ..

# Run oracle-gated benchmark against stock everystate 0.4.1
node bench/bench.mjs --bin engine/target/release/everystate \
  --label current --runs 3 --workers 1,auto \
  --baseline bench/baseline-stock-041.json

# Run 8-spec adversarial soundness suite against JVM tlc
node bench/audit-adversarial.mjs --bin engine/target/release/everystate

# Run 14-case differential parity fuzzer against JVM tlc
EVERYSTATE_BIN=./engine/target/release/everystate node fuzz/diff-fuzz.mjs

# Verify bit-packed GPU BFS transition logic locally on CPU
python3 probe/gpu-bfs/gpu_bfs_tla.py --cpu-verify

# Spawn or reset multi-model tournament worktrees
./scripts/spawn-model-lanes.sh --reset
```
