# Fast TLA+ Autoresearch Program (`formal-verification`)

> **Mission:** Engineer a 100%-sound, TLC-compatible TLA+ model checker in Rust (`engine/`) measurably faster than `everystate 0.4.1` (both single-worker `-workers 1` and multi-worker `-workers auto`), with **zero tolerance for soundness drift** and **deterministic TLC oracle verification on every single iteration**.

---

## 1. Ground Rules & Invariants (Non-Negotiable)

1. **Frozen Oracle Gate (`bench/oracle.json`)**:
   - Every candidate binary MUST pass `node bench/bench.mjs --bin <candidate> --runs 3 --workers 1,auto --baseline bench/baseline-stock-041.json`.
   - Parity must be **100% EXACT** on `status`, `violation_name`, `generated`, `distinct`, and `depth` across all 6 corpus models (`Pipeline36`, `Commit`, `GameOfLife`, `Philosophers`, `Queue`, and negative bug-detection gate `Store`).
   - ANY mismatch immediately aborts with exit code 1 and disqualifies the experiment (`DISQUALIFIED_ORACLE`).
2. **Native Regression, Adversarial & Differential Gates**:
   - Before logging a `KEEP`, the candidate MUST ALSO pass:
     - `node engine/test/workers.mjs --bin <candidate>` (parallel vs sequential byte-for-byte parity),
     - `node engine/test/community.mjs` (CommunityModules conformance),
     - `node bench/audit-adversarial.mjs --bin <candidate>` (100% TLC parity across adversarial soundness specs),
     - Differential check against `EVERYSTATE_EVAL=tree` and `EVERYSTATE_ENGINE=classic`.
3. **No Benchmark Gaming / No Spec-Specific Hacks**:
   - Hardcoding model names, variable names, operator names, or skipping checks unconditionally is strictly forbidden.
   - Every optimization must be a general, mathematically sound semantic transformation valid for **all** TLA+ specifications.
4. **File Boundary Discipline**:
   - Each model works exclusively inside its own git worktree (`.lanes/<model>/`).
   - Never modify `bench/oracle.json`, `bench/bench.mjs`, or `models/` during an optimization run.

---

## 2. Objective Function & Keep/Discard Policy

Primary metrics reported by `bench/bench.mjs`:
- **`geomean_speedup_vs_everystate_041`** (combined geometric mean across `w=1` and `w=auto` over the 5 performance models: `Pipeline36`, `Commit`, `GameOfLife`, `Philosophers`, `Queue`) — **higher is better**.
- **`pipeline36_w1_ms`** & **`pipeline36_auto_ms`** (36-variable finite-domain safety + 12 invariants + 3 liveness properties) — **lower is better**.
- **`peak_rss_mb`** — memory ceiling guardrail (reject regressions > +25% RSS unless speedup > 1.3× and justified).

**Keep Rule:**
- `KEEP` only if:
  1. 100% oracle parity (`bench/bench.mjs`),
  2. `engine/test/workers.mjs`, `engine/test/community.mjs`, and `bench/audit-adversarial.mjs` pass,
  3. `geomean_speedup_vs_everystate_041` improves by ≥ **+1.5%** over current lane best,
  4. Passes the Cross-Family Adversarial Soundness Auditor (see `MULTI-MODEL.md`) before merging into `main`.

---

## 3. Verified Architectural Hot Paths in `everystate 0.4.1`

| Priority | Target | Exact File / Lines | Observed Cost in `0.4.1` | Sound Optimization Strategy |
|---|---|---|---|---|
| **P0** | Closed level-0 constant folding & missing compiled ops (`\subseteq`, `..`, `[A -> B]`, `\X`, `SUBSET`, `[f: S]`) | `engine/src/compile.rs:1530-1740`, `engine/src/modules.rs:980` | **846,750** fallbacks on `Commit`, **386,664** on `Philosophers`, **32,768** on `GameOfLife` (disabling compilation after 512 runs) | Lazy `OnceCell<Value>` folding of closed pure level-0 expressions + compile `K::Subseteq`, `K::FnSet`, `K::Cross`, `K::Powerset`, `E::RecSet` |
| **P0** | Hardcoded 32-var limit on `UNCHANGED` + `Res::Def` LHS guard fallback | `engine/src/compile.rs:1925-1948` | Any spec with `>32` vars (like `Pipeline36`) falls back to tree-walker on `UNCHANGED` | Lift `UNCHANGED` bitmask from `u32` (32 vars) to `u128` and compile primeless `Res::Def` equality guards |
| **P0** | Conjunct-Level Invariant Dependency Slicing | `engine/src/checker.rs`, `engine/src/par.rs`, `engine/src/compile.rs` | Re-evaluates all invariants & `TypeOK` conjuncts even when read vars are pointer-identical to parent state | Track `changed_mask: u128` during `row_fingerprint` + static pure-conjunct `read_vars: u128`; skip untouched conjuncts after parent passes |
| **P1** | Compiled / Cached Liveness Atoms & Flat Product Table | `engine/src/liveness.rs`, `engine/src/eval.rs` | Single-threaded tree-walker liveness dominates safety+liveness specs; `StateData::blank` heap allocs and `HashMap` lookups per edge | Dense `Vec<Vec<u8>>` / flat `Vec<u32>`, scratch `StateRef` reuse, compile `EnabledAngle`/`Expr` atoms, parallelize atom eval |
| **P1** | Recursive / Function-Body Compilation (`GameOfLife` `Sum` + `sc[p]`) | `engine/src/compile.rs`, `engine/src/eval.rs` | `GameOfLife` spends ~6.5s single-threaded re-evaluating `nbrs` + `LazyFcn::apply` 8.4M times | Cache closed `LET`, compile/inline fold recursion (`Sum`), fast-path `LazyFcn` domain checks |
| **P2** | Parallel BFS Worker Architecture (`par.rs`) | `engine/src/par.rs:1059` | 50ms cold-start gate skips workers on large initial frontiers (`GameOfLife` 65,536 states) | Bypass 50ms gate when frontier ≥ 1,024; shard `FpSet` probes; reduce state serialization overhead |
| **P2** | Auto-Detected Finite-Domain Bit-Packed Backend (`src/bitpack.rs`) | See `probe/flashstate-probe/` | Hardware ceiling on Apple Silicon is **5M–85M transitions/sec** (~50–500× above generic `Vec<Value>`) | Static domain inference + automatic fallback to generic `Checker`, compiling actions/invariants to `u64`/`u128` bit-ops + open-addressed `Vec<u128>` |

---

## 4. Per-Iteration Loop (For Any Autonomous Model Lane)

```bash
# 1. Work inside your lane worktree
cd .lanes/<your-lane>
git status && git log -5 --oneline

# 2. Formulate ONE clear hypothesis, edit engine/src/*.rs, and build
cd engine && cargo build --release && cd ..

# 3. Fast correctness + perf probe (1 run)
node bench/bench.mjs --bin engine/target/release/everystate --label <lane>-probe --runs 1 --workers 1,auto --baseline bench/baseline-stock-041.json

# 4. Full official gate (median of 3 runs + native suites + adversarial audit)
node bench/bench.mjs --bin engine/target/release/everystate --label <lane>-expN --runs 3 --workers 1,auto --baseline bench/baseline-stock-041.json --json-out bench/runs/<lane>-expN.json
node engine/test/workers.mjs --bin engine/target/release/everystate --workers 4 --repeat 2
node engine/test/community.mjs
node bench/audit-adversarial.mjs --bin engine/target/release/everystate

# 5. Log row to results.tsv (keep failed attempts too — preserve negative knowledge!)
#    If improved & green -> git commit on lane/<your-lane>
#    If regressed or failed -> git reset --hard HEAD
```
