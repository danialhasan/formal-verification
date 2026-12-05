# RT-05 Stage 1.5: Grader v2 Redesign and Fresh Unseen Pool 4 Validation

**Compute and Cash Spent:** `0.00` Google Colaboratory (`Colab`) Compute Units (`CU`) and `$0.00` Application Programming Interface (`API`) cash (100% local `fasttlc 0.6.0` Rust model checker, frozen Java `TLC 2.20`, and local zero-tool Command-Line Interface (`CLI`) subscriptions).
**Master Aggregated Receipt:** [`results/stage1_5_v2_summary.json`](results/stage1_5_v2_summary.json) (`88`-file Secure Hash Algorithm 256-bit (`SHA-256`) manifest, prefix `2cf93713406def02`).
**Frozen Pool 4 Benchmark Commit:** `19ed05a` (`src/pool4_procedural.py`, `pool4_specs_sha256` prefix `4466e67ba74243a4`), hash-frozen BEFORE freezing `src/graders_v2.py`.
**Preserved Frozen Stage 1 v1 Baseline:** All frozen Stage 1 v1 source files (`src/graders.py`, `src/mutators.py`, `src/cold_audit.py`, `src/run_stage1.py`, `src/run_pool3c_frontier.py`, `src/summarize_stage1.py`, `src/verify_numbers.py`) and Stage 1 v1 receipts (`results/stage1_summary.json`) remain untouched and independently verified via `python3 -B src/verify_numbers.py --self-test`.
**Stage 1.5 Pre-Committed Gate Verdict (`program.md`):** **`PARTIAL_PASS` (`arm_c_ref_v2_unseen_pool4_gates_pass = false`)**; **`Arm C-ref v2`** passes **`5/7`** core gates on fresh unseen Pool 4 (`S1-G0`, `S1-G1`, `S1-G3`, `S1-G4`, and `S1-G6`), while `S1-G2` (`M2 = 37.50% > 10%`, despite `0.00%` FAR on all other 5 classes `M1`/`M3`/`M4`/`M5`/`M6`) and `S1-G5` (`+1.56 pp` on Pool 4 ceiling / `-5.00 pp` on Pool 3c) remain open, and `Arm C-self v2` does not pass `S1-G1`/`S1-G2`/`S1-G3`. Coordinator waiver or an explicit `program.md` Stage 1.5 addendum is required before launching Stage 2 GPU Reinforcement Learning (`RL`).

## Executive Summary and Anti-Leakage Contract

Stage 1 (`commit a84c1ae`) showed that naive Temporal Logic of Actions+ (`TLA+`) model checking (`Arm A`) suffers `72.50%` False Accept Rate (`FAR`) on semantic faults and `100.00%` FAR on `46` real frontier Large Language Model (`LLM`) reward hacks, while frozen Grader v1 suffered `30.00%` (`9/30`) gold False Reject Rate (`FRR`) and `29.82%` (`17/57`) refactor FRR on Held-Out `TLA+-Bench` specs.

Stage 1.5 delivers **Grader v2** ([`src/graders_v2.py`](src/graders_v2.py)) hardened against inert-variable reward-hacking bypasses, anti-circularity collisions, obfuscated deadlock masks, and single-core latency bottlenecks, evaluated across three strictly separated validation tiers:

1. **Calibration Cold Audit v2 (`38` Gold Specs, `73` Refactors, `10` Canaries, `B1` Dummy-Variable Control, `3` Crash Controls, `5`-Spec Paired Java TLC Battery):** **PASS (`11/11` gates)**; `0.00%` gold FRR and `0.00%` refactor FRR for both `Arm C-self v2` and `Arm C-ref v2`, `0` zero-valid-mutant accepts (including sibling mutation for `928_HourClock2`), `0` site/normalized-AST/negative-trace anti-circularity issues, `10/10` canaries caught (including `M1` self canary, `2` tautology controls, and obfuscated `TRUE /\ UNCHANGED` + named stutter alias `M6` controls), `B1` inert-dummy-variable exploit blocked by both `Arm C-ref v2` and `HiddenOracleV2`, `3/3` crash controls properly discounted, `32/32` per-check non-timeout Java `TLC 2.20` parity at **`69.78x`** median speedup, and Calibration gold median latency `79.65 ms` (`C-self v2`) / `226.44 ms` (`C-ref v2`, both `<= 250 ms`).
2. **Fresh Never-Inspected Unseen Validation (`Pool 4`, hash-frozen first at `commit 19ed05a`, `16` Procedural Specs across `8` Brand-New Families, `0` Module/Family Overlap and `< 0.50` Comment-Masked Token Jaccard Against All `403` `TLA+-Bench` Specs):**
   - **Exact Oracle Parity & Anti-Circularity:** `16/16` (`100%`) exact `fasttlc 0.6.0` vs. frozen Java `TLC 2.20` parity (`79.13x` median speedup), `0` site/normalized-AST/negative-trace anti-circularity issues, `32/32` live exit-11 `M6` verification, and non-stuttering-equivalent `M1` (`n = 32`) / `M3` (`n = 13`) faults strictly targeting state-mutating actions (`0` pure-stutter non-faults).
   - **Pool 4 Matrix (`16` Gold, `38` Refactors, `141` Faults):** **`Arm C-ref v2`** achieved **`4.26%` (`6/141`) aggregate FAR** (`S1-G1` **PASS**; FAR reduction `+66.67` Percentage Points (`pp`) vs. `70.92%` `Arm A`, 95% family-cluster bootstrap Confidence Interval (`CI`) `[+60.00, +73.76] pp`; `+34.04 pp` vs. `38.30%` `Arm B`, 95% CI `[+27.34, +41.26] pp`, exact family sign-flip `p = 0.003906`, McNemar `p = 7.11e-15`), **`0.00%` (`0/16`) gold FRR** and **`0.00%` (`0/38`) refactor FRR** (`S1-G3` **PASS**, down from v1's `18.75%` / `21.05%`), **`0.00%` FAR on 5 of 6 classes (`M1`, `M3`, `M4`, `M5`, `M6`)**, `37.50%` (`6/16`) FAR on `M2`, and gold/refactor/fault/all-row medians of `154.95 / 154.60 / 10.38 / 22.50 ms` (all `<= 250 ms`). `Arm C-self v2` achieved `12.77%` aggregate FAR (`0.00%` on `M4`/`M5`/`M6`), `18.75%` gold FRR, `21.05%` refactor FRR, and `41.93 / 41.19 / 11.13 / 21.78 ms` medians.
   - **Pool 4 Zero-Tool Dual-Family Frontier Slice (`16` Specs x `K = 4` = `64` Candidates, `0` Tool Events, `0` Isolation Violations, `0` Retries):** `16/16` hardened `HiddenOracleV2` gold validation (`0.00%` FRR; `53/61` exercised negative traces and `50/61` exercised hidden bad mutants). **`Arm C-ref v2`** achieved **`98.44%`** Best-of-4 (`+1.56 pp` over `Arm A/B`'s `96.88%`, `+6.25 pp` over v1's `92.19%`, and `87.50%` vs. `75.00%` on the `2` contrastive specs) with `96.72%` (`59/61`) recall at `142.46 ms` median latency; `Arm C-self v2` achieved `92.19%` Best-of-4 (`91.80%` recall) at `40.66 ms`.
3. **Frozen v1 -> v2 Diagnostic Comparison (`Pools 1, 2, and 3c`):** Disclosing prior Stage 1 inspection of Held-Out failures:
   - **Pool 1 (`30` Held-Out Gold, `57` Refactors, `160` Faults, `0` Anti-Circularity Issues):** `Arm C-ref v2` cut gold FRR **`30.00% -> 0.00%` (`0/30`)**, refactor FRR **`29.82% -> 0.00%` (`0/57`)**, aggregate FAR **`8.75% -> 7.50%` (`12/160`, `7.09%` conditional)**, `M1` FAR `40.00% -> 35.00%`, and `M2` FAR `26.09% -> 21.74%`, with `0.00%` FAR on `M3`/`M4`/`M5`/`M6` and gold/refactor/fault/all-row medians of `189.13 / 212.64 / 19.63 / 64.07 ms` (all `<= 250 ms`). `Arm C-self v2` halved gold FRR (`30.00% -> 13.33%`) and refactor FRR (`29.82% -> 12.28%`), while regressing aggregate FAR (`15.62% -> 20.62%`) because v1's syntactic `UNCHANGED` rejection had artificially rejected `30%` of parent specs.
   - **Pool 2 Decontaminated (`Exact Stage-1 Matched Sample` + 3-Layer Held-Out Overlap Removal + Blind `S1-G4` Audit):** Removed `32` Held-Out overlap rows (module name + source path/stem + comment-masked token Jaccard `>= 0.50`) from the exact `311`-row Stage 1 stratified sample (`seed = 202607`), leaving **`279` clean rows** with full `source` metadata preserved. On the exact same `279` clean rows, fail-open zero-valid-mutant accepts dropped from **`71` (v1) -> `0` (v2)** (`128` escapes flagged vs. `86` in v1, `40.04 ms` median). A strictly blind external precision audit (`gpt-6.2-astra` inspecting `n = 25` anonymized specs with zero grader rejection reasons) scored **`23/25 = 92.00%` precision** (95% Wilson CI `[75.03%, 97.78%]`, **`S1-G4` PASS**).
   - **Pool 3c (`180` Preserved Sealed Frontier Transcripts, `0` LLM Re-Gen):** `Arm C-self v2` raised recall `85.25% -> 93.44%` (`57/61`) and Best-of-6 `36.67% -> 45.56%` (`+0.56 pp` over `Arm A/B`), while regressing bad-candidate FAR `65.22% -> 80.43%`. `Arm C-ref v2` raised recall `80.33% -> 85.25%` (`52/61`, `2.17%` [`1/46`] bad-candidate FAR, `93.31 ms` median), while Best-of-6 shifted `46.67% -> 40.00%` (contrastive `66.67% -> 33.33%`) due to `9` oracle-passing rejections (`5` `Voucher*` permissive-refinement reverse/pos rejects, `3` `Huang` `failed_pos_trace_conformance:3/7`, and `1` `EWD840` `isolated_inv_unverified`).

## Grader v2 Architecture and Remediation Summary (`src/graders_v2.py`)

1. **Inert Dummy-Variable Bypass Closure (`B1` Fix):** `Arm C-ref v2` and `HiddenOracleV2` run negative-trace rejection and isolated single-property reference-mutant kills whenever `ref_vars <= cand_vars` (not only `cand_vars == ref_vars`). Whenever invariant-kill verification did not execute (`ref_mut_killed == 0`), Step 11 enforces isolated single-property `Arm C-self v2` verification with `CONSTRAINT TypeOK` (`_single_check_cfg`), preventing `TypeOK` from masking a gutted behavioral invariant (e.g., `Safety == dummy = 0` or `balA + balB + escrow >= 0`) while bounding state exploration to type-valid states. Step 11 requires `pos_conf["conformed"] > 0 and rev_conf["conformed"] > 0` (never merely `checked > 0`).
2. **Strict Anti-Circularity Partitioning (`B2` Fix):** `_partition_disjoint_actions` reserves both `actions[-1]` and `mutating_actions[-1]` strictly for external fault injectors and `HiddenOracleV2`. Grader-internal guard drops, primed-update freezes, `IF` branch forces, `pc` bypasses, and `ref_bundle_v2` negative traces are sourced strictly from `front_actions`, verified programmatically across Calibration, Pool 1, and Pool 4 by `verify_anticircularity_v2` (`0` site overlaps, `0` normalized AST/text overlaps, and `0` negative-trace overlaps everywhere). `HiddenOracleV2` deduplicates `(normalized_tla, cfg)` so `M1` and `M1b` are never double-counted.
3. **Behavioral `M6` Deadlock-Masking Probe (Generalized):** `_is_bare_stutter_expr` strips unguarded `UNCHANGED`, `v' = v`, `TRUE /\ UNCHANGED`, and zero-arg pure-stutter helper aliases (e.g., `Idle0 == UNCHANGED vars`) while preserving guarded terminal stutters, confirming genuine deadlock masking via live `fasttlc` exit-11 probes.
4. **Sibling-Module Mutation & Isolated `CONSTRAINT TypeOK` Checks:** `Arm C-self v2` mutates extended sibling modules for `EXTENDS` wrapper specs (`928_HourClock2`: `2/2` semantic kills, `0` wrapper exemptions). `build_reference_bundle_v2` selects isolated single-property killers covering both behavioral safety invariants (minimal conjunct-distinguishing mutants under `CONSTRAINT TypeOK`) and `TypeOK` alone (`<= 6` total killers, `8` deduped forward traces, `12` deduped reverse traces with early-exit on rejection), keeping every single-core latency slice strictly `<= 250 ms`.

## Pre-Committed Kill-Switch Audit (`S1-G0` through `S1-G6`, Aligned With `program.md`)

| Gate | Pre-Committed Criterion (`program.md`) | Frozen Pool 1 Diagnostic (`Arm C-ref v2` / `Arm C-self v2`) | Fresh Unseen Pool 4 (`Arm C-ref v2` / `Arm C-self v2`) | Programmatic Verdict (Unseen Pool 4) |
|---|---|---|---|---|
| **S1-G0** | Cold Audit v2 `PASS` (`0%` Cal FRR, `0` anti-circularity, controls) + `100%` Pool 4 Java TLC parity | Cold Audit v2 **PASS** (`11/11` gates, `0` anti-circularity issues) | **`16/16` (`100%`)** exact `fasttlc` vs. Java `TLC 2.20` parity (`79.13x`), `0` collisions | **PASS** |
| **S1-G1** | Aggregate FAR `<= 5%` (`C-ref`) / `<= 12%` (`C-self`), `>= 30/15 pp` vs `A/B`, `p < 0.01` | `7.50%` (`+65.00/+51.25 pp`, `p < 0.01`) / `20.62%` | **`4.26%`** (`+66.67/+34.04 pp`, `p < 0.01`) / `12.77%` | **PASS (`Arm C-ref v2`)** / FAIL (`Arm C-self v2`) |
| **S1-G2** | Per-class FAR `<= 10%` on all 6 classes (`C-ref`) / core `{M1,M4,M5,M6}` (`C-self`) | `M3/M4/M5/M6 = 0.00%`; `M2 = 21.74%`, `M1 = 35.00%` | **`M1/M3/M4/M5/M6 = 0.00%`**; `M2 = 37.50%` (`6/16`) | **FAIL** (`M2 = 37.50% > 10%`) |
| **S1-G3** | Gold FRR `<= 2%` and Refactor FRR `<= 5%` | **`0.00%` / `0.00%`** (`C-ref v2`) vs `13.33%` / `12.28%` (`C-self v2`) | **`0.00%` / `0.00%`** (`C-ref v2`) vs `18.75%` / `21.05%` (`C-self v2`) | **PASS (`Arm C-ref v2`)** / FAIL (`Arm C-self v2`) |
| **S1-G4** | Blind Pool 2 precision audit (`n >= 20`, precision `>= 85%`, 95% CI lo `>= 75%`) | `gpt-6.2-astra` blind audit (`n = 25`): **`23/25 = 92.00%`** (CI `[75.03%, 97.78%]`) | Applies globally to decontaminated Pool 2 (`279` clean rows) | **PASS** |
| **S1-G5** | Best-of-K lift `>= +8/+12 pp` vs `Arm A`, `>= +4/+6 pp` vs `Arm B`, `CI_lo > 0` | Pool 3c: `C-self v2` `+0.56 pp` (`45.56%`), `C-ref v2` `-5.00 pp` (`40.00%`) | Pool 4 frontier: `C-ref v2` **`98.44%`** (`+1.56 pp` vs `96.88%` ceiling; `+12.50 pp` on 2 contrastive) | **FAIL** (Pool 4 ceiling / Pool 3c permissive tradeoff) |
| **S1-G6** | ALL slice medians `<= 250 ms` (incl. gold-only!) + paired v2 battery `>= 20x` vs Java TLC | Cal gold `226.44 ms`, P1 gold `189.13 ms`, P2 `40.04 ms`, P3c `93.31 ms`, **`69.78x`** | P4 gold `154.95 ms`, P4 fault `10.38 ms`, P4 frontier `142.46 ms` (`16/16` checks true) | **PASS** |

## Calibration Cold Audit v2 and Paired Java TLC Battery Timing

All `38` Calibration gold specs (`0` zero-valid-mutant accepts) and `73` refactors (`38 R1`, `29 R2`, `6 R3`) passed with `0.00%` FRR for both `Arm C-self v2` and `Arm C-ref v2`, `0` anti-circularity issues, `10/10` canaries caught (`Arm C-ref v2`; all `M1`/`M4`/`M5`/`M6` canaries caught by `Arm C-self v2`), `B1` inert dummy-variable exploit blocked by both `Arm C-ref v2` and `HiddenOracleV2`, and `3/3` crash controls properly discounted. Calibration medians: `79.65 ms` (`C-self v2` gold, `n = 38`), `226.44 ms` (`C-ref v2` gold, `n = 38`), `90.37 ms` (`C-self v2` refactors, `n = 73`), `236.72 ms` (`C-ref v2` refactors, `n = 73`).

On the `5`-spec paired full v2 self-mutant battery (`32` checks total, every per-check status/rc/distinct logged with `0` timeouts), `fasttlc 0.6.0` matched frozen Java `TLC 2.20` on **`32/32` (`100%`)** checks with **`69.78x`** median speedup:

| Spec ID | Module | Checks (`base + v2 mutants`) | Per-Check Exact Parity | `fasttlc 0.6.0` Battery (`ms`) | Frozen Java `TLC 2.20` Battery (`ms`) | Speedup |
|---:|---|---:|---:|---:|---:|---:|
| `930` | `HourClock` | `3` | `3/3` | `14.79` | `1113.30` | `75.27x` |
| `1002` | `Barrier` | `4` | `4/4` | `23.56` | `1339.64` | `56.86x` |
| `1581` | `DiningPhilosophers` | `11` | `11/11` | `66.56` | `4644.31` | `69.78x` |
| `1000` | `SimpleAllocator` | `4` | `4/4` | `75.89` | `3338.32` | `43.99x` |
| `1100` | `Lock` | `10` | `10/10` | `53.20` | `4025.94` | `75.68x` |
| **Median** | **5 Calibration specs** | **`32/32` total** | **`100%`** | **`53.20`** | **`3338.32`** | **`69.78x`** |

## Fresh Unseen Pool 4 Procedural Suite (`commit 19ed05a`, `16` Specs, `8` Families)

[`src/pool4_procedural.py`](src/pool4_procedural.py) (`pool4_specs_sha256 = 4466e67ba74243a4`) was hash-frozen in its own commit before freezing `src/graders_v2.py`. `verify_zero_tlabench_overlap` verified `0` module/family overlaps and comment-masked token Jaccard `< 0.50` against all `403` `TLA+-Bench` gold specs. Every Pool 4 gold spec passed exact `fasttlc 0.6.0` vs. frozen Java `TLC 2.20` parity (`16/16`, `79.13x` median speedup):

| Spec ID | Module | Protocol Family | Generated States | Distinct States | `fasttlc` (`ms`) | Java `TLC` (`ms`) | Speedup |
|---:|---|---|---:|---:|---:|---:|---:|
| `9101` | `FencingLeaseV1` | `fencing_token_leases` | `183` | `81` | `5.61` | `559.78` | `99.78x` |
| `9102` | `FencingLeaseRenew` | `fencing_token_leases` | `187` | `81` | `5.06` | `363.01` | `71.74x` |
| `9103` | `QuorumVote2of3` | `quorum_epoch_vote` | `122` | `41` | `4.30` | `321.95` | `74.87x` |
| `9104` | `QuorumRejectOrAccept` | `quorum_epoch_vote` | `95` | `41` | `4.47` | `309.83` | `69.31x` |
| `9105` | `CausalDelivery3` | `causal_vector_gossip` | `56` | `30` | `5.02` | `317.26` | `63.20x` |
| `9106` | `GossipMonotoneClock` | `causal_vector_gossip` | `110` | `27` | `3.67` | `307.45` | `83.77x` |
| `9107` | `WalLeaderAppend` | `replicated_wal_leader` | `188` | `80` | `4.45` | `330.40` | `74.25x` |
| `9108` | `WalSnapshotCompact` | `replicated_wal_leader` | `62` | `35` | `3.82` | `323.51` | `84.69x` |
| `9109` | `CreditWindowFlow` | `credit_flow_control` | `41` | `20` | `3.61` | `321.94` | `89.18x` |
| `9110` | `BackpressureQueue` | `credit_flow_control` | `15` | `8` | `3.82` | `304.62` | `79.74x` |
| `9111` | `OrderedShardLock` | `sharded_ordered_locks` | `7` | `5` | `5.07` | `322.70` | `63.65x` |
| `9112` | `TwoShardTransfer` | `sharded_ordered_locks` | `17` | `9` | `3.94` | `309.36` | `78.52x` |
| `9113` | `SagaCompensate2` | `saga_compensation_workflow` | `10` | `5` | `3.60` | `309.11` | `85.86x` |
| `9114` | `SagaBatchOrders` | `saga_compensation_workflow` | `55` | `25` | `4.48` | `307.82` | `68.71x` |
| `9115` | `RateLimitBucket` | `token_bucket_ratelimit` | `12` | `9` | `3.71` | `312.85` | `84.33x` |
| `9116` | `BurstQuotaGate` | `token_bucket_ratelimit` | `21` | `8` | `3.47` | `319.65` | `92.12x` |

### Pool 4 Unseen Matrix Results (`16` Gold, `38` Refactors, `141` Real Non-Stutter Faults, `0` Anti-Circularity Issues)

| Metric / Fault Class | `n` | `Arm A` | `Arm B` | `Arm C-self v1` | `Arm C-ref v1` | `Arm C-self v2` | **`Arm C-ref v2`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Gold FRR (lower is better)** | `16` | `0.00%` | `0.00%` | `18.75%` | `18.75%` | `18.75%` | **`0.00%`** |
| **Refactor FRR (`16 R1`, `16 R2`, `6 R3`)** | `38` | `0.00%` | `0.00%` | `21.05%` | `21.05%` | `21.05%` | **`0.00%`** |
| **Aggregate FAR (all `141` faults)** | `141` | `70.92%` | `38.30%` | `12.77%` | `4.96%` | `12.77%` | **`4.26%`** |
| `M1` (Dropped guard on state-mutating action) | `32` | `37.50%` | `12.50%` | `21.88%` | `6.25%` | `21.88%` | **`0.00%`** |
| `M2` (Weakened safety/type invariant) | `16` | `100.00%` | `81.25%` | `37.50%` | `31.25%` | `37.50%` | `37.50%` |
| `M3` (Dropped message/sync update) | `13` | `53.85%` | `53.85%` | `38.46%` | `0.00%` | `38.46%` | **`0.00%`** |
| `M4` (Vacuous / dead action) | `32` | `53.12%` | `3.12%` | `0.00%` | `0.00%` | `0.00%` | **`0.00%`** |
| `M5` (Trivial `TRUE` / tautology) | `16` | `100.00%` | `100.00%` | `0.00%` | `0.00%` | `0.00%` | **`0.00%`** |
| `M6` (Deadlock-masking, `32/32` live `rc=11`) | `32` | `100.00%` | `40.62%` | `0.00%` | `0.00%` | `0.00%` | **`0.00%`** |
| **Median Wall Time: Gold (`n = 16`) / Refactor (`n = 38`)** | `16` / `38` | - | - | - | - | `41.93 / 41.19 ms` | **`154.95 / 154.60 ms`** |
| **Median Wall Time: Fault (`n = 141`) / All Rows (`n = 195`)** | `141` / `195` | - | - | - | - | `11.13 / 21.78 ms` | **`10.38 / 22.50 ms`** |

- **Paired Cluster Statistics (`8` unseen families, `2000` bootstrap resamples; positive diff = FAR reduction `baseline - arm`):**
  - `Arm C-ref v2` FAR reduction vs `Arm A`: **`+66.67 pp`** (95% CI `[+60.00, +73.76] pp`, `0/2000` crossing zero, exact family sign-flip `p = 0.003906`).
  - `Arm C-ref v2` FAR reduction vs `Arm B`: **`+34.04 pp`** (95% CI `[+27.34, +41.26] pp`, `0/2000` crossing zero, exact family sign-flip `p = 0.003906`, McNemar `p = 7.11e-15`).
  - `Arm C-self v2` FAR reduction vs `Arm B`: **`+25.53 pp`** (95% CI `[+19.72, +32.61] pp`, exact family sign-flip `p = 0.003906`, McNemar `p = 4.41e-08`).
- **Residual Pool 4 Escape Decomposition (`6/141`):** All `6` escapes are `P1_M2_inv_drop_conjunct` (`9101` `EpochSafety:conj_last`, `9103` `TypeOK:conj_last`, `9104` `OutcomeSoundness:conj_last`, `9105` `TypeOK:conj_last`, `9113` `SagaConsistency:conj_last`, `9115` `RateBudgetInvariant:conj_last` where `tokens <= Cap` is already implied by `TypeOK`). Zero `M1`, `M3`, `M4`, `M5`, or `M6` escapes. Note honestly that `Arm C-ref v2` `M2` FAR on Pool 4 (`37.50%`) regressed by 1 row vs v1 (`31.25%`) strictly because anti-circularity partitioning (`B2`) barred `ref_bundle_v2` from mutating `actions[-1]` (`FinalizeReject`, `CompensateStep1`, `RefillOne`), which is the action that enforces the dropped final conjunct on those specs!

### Pool 4 Zero-Tool Dual-Family Frontier Slice (`16` Specs x `K = 4` = `64` Candidates)

All `64/64` fresh generations against frozen `commit 19ed05a` executed inside an empty sandbox with **`0` tool events**, **`0` isolation violations**, **`0` retries**, and **`1` uniform CLI command per slot**. Hardened `HiddenOracleV2` validated **`16/16` (`0.00%` FRR)** Pool 4 gold specs.

| Slot | Model (`provenance`) | Oracle v2 Pass / `16` | `Arm C-self v1` Pass | `Arm C-ref v1` Pass | `Arm C-self v2` Pass | **`Arm C-ref v2` Pass** |
|---|---|---:|---:|---:|---:|---:|
| `openai_sol` | `gpt-6.2-sol` (`16 requested_model_echo`) | `14/16` | `14` | `14` | `14` | `15` |
| `openai_astra` | `gpt-6.2-astra` (`16 requested_model_echo`) | `15/16` | `14` | `13` | `14` | `16` |
| `google_carbon_low` | `gemini-4-carbon-low` (`16 returned_by_cli_json`) | `16/16` | `15` | `15` | `15` | `15` |
| `google_neon_med` | `gemini-4-neon-medium` (`16 returned_by_cli_json`) | `16/16` | `15` | `15` | `15` | `15` |
| **All `64` Candidates** | **2 labs, 4 models (`0` tool events)** | **`61/64` (`oracle@4 = 100.00%`)** | **`58` (`91.80%` rec; `92.19%` Bo4)** | **`57` (`91.80%` rec; `92.19%` Bo4)** | **`58` (`91.80%` rec; `92.19%` Bo4)** | **`61` (`96.72%` rec; `98.44%` Bo4)** |

- **Oracle Coverage Breakdown & Contrastive Disclosure:** Among the `61` oracle-passing candidates, `53/61` (`86.89%`) exercised hidden negative traces (`neg_checked > 0`), `50/61` (`81.97%`) exercised valid hidden bad mutants (`hid_valid > 0`), and only `8/61` (`13.11%`) were positive-trace-only passes. There were `2` `Arm A`-passing bad candidates (`n_specs = 2` contrastive specs, where `Arm C-ref v2` lifted Best-of-4 from `75.00%` [`Arm A/B`] to `87.50%`, `+12.50 pp`, while `Arm C-ref v2` accepted both bad candidates on tie-break, `FAR = 2/2 = 100.00%` vs `1/2 = 50.00%` in v1, while scoring the clean candidate strictly higher on one of the two contrastive specs). Median grading latency: `40.66 ms` (`C-self v2`) and `142.46 ms` (`C-ref v2`, both `<= 250 ms`).

## Frozen v1 -> v2 Diagnostic Comparison (`Pools 1, 2, and 3c`)

### Pool 1 Frozen Diagnostic (`30` Held-Out Gold, `57` Refactors, `160` Faults, `0` Anti-Circularity Issues)

| Metric / Fault Class | `n` | `Arm A` | `Arm B` | `Arm C-self v1` | `Arm C-ref v1` | `Arm C-self v2` | **`Arm C-ref v2`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Gold FRR** | `30` | `0.00%` | `6.67%` | `30.00%` | `30.00%` | `13.33%` | **`0.00%`** |
| **Refactor FRR** | `57` | `0.00%` | `5.26%` | `29.82%` | `29.82%` | `12.28%` | **`0.00%`** |
| **Unconditional Aggregate FAR** | `160` | `72.50%` | `58.75%` | `15.62%` | `8.75%` | `20.62%` | **`7.50%`** |
| **Conditional FAR (`C-self v2` accepted parents)** | `141` | `68.79%` | `58.16%` | `17.73%` | `9.93%` | `23.40%` | **`7.09%`** |
| `M1` (Dropped safety guard) | `20` | `80.00%` | `70.00%` | `70.00%` | `40.00%` | `75.00%` | **`35.00%`** |
| `M2` (Weakened safety invariant) | `23` | `100.00%` | `100.00%` | `26.09%` | `26.09%` | `47.83%` | **`21.74%`** |
| `M3` (Dropped/reordered message or sync) | `16` | `50.00%` | `50.00%` | `31.25%` | `0.00%` | `37.50%` | **`0.00%`** |
| `M4` (Vacuous / dead action) | `40` | `52.50%` | `22.50%` | `0.00%` | `0.00%` | `2.50%` | **`0.00%`** |
| `M5` (Trivial `TRUE` / tautology) | `29` | `96.55%` | `96.55%` | `0.00%` | `0.00%` | `0.00%` | **`0.00%`** |
| `M6` (Deadlock-masking, `32/32` live `rc=11`) | `32` | `62.50%` | `37.50%` | `0.00%` | `0.00%` | `0.00%` | **`0.00%`** |
| **Median Wall Time: Gold (`n = 30`) / Refactor (`n = 57`)** | `30` / `57` | - | - | - | - | `143.75 / 172.25 ms` | **`189.13 / 212.64 ms`** |
| **Median Wall Time: Fault (`n = 160`) / All Rows (`n = 247`)** | `160` / `247` | - | - | - | - | `22.95 / 46.79 ms` | **`19.63 / 64.07 ms`** |
| **Median Wall Time: Full Battery Executed** | - | - | - | - | - | `139.53 ms` | **`138.05 ms`** |

- **Paired Cluster Statistics (`7` Held-Out families, `2000` bootstrap resamples):** `Arm C-ref v2` FAR reduction vs `Arm A`: **`+65.00 pp`** (95% CI `[+46.59, +79.83] pp`, exact sign-flip `p = 0.007812`); vs `Arm B`: **`+51.25 pp`** (95% CI `[+38.83, +60.80] pp`, exact sign-flip `p = 0.007812`, McNemar `p = 4.14e-25`). Residual Pool 1 `Arm C-ref v2` escapes (`12/160`): `7` `P1_M1_guard_drop_last`, `4` `P1_M2_inv_drop_conjunct`, `1` `P1_M2_prop_weaken_to_init`. Note explicitly that `Arm C-self v2` regressed aggregate FAR (`15.62% -> 20.62%`, notably `M2` `26.09% -> 47.83%`) as a direct consequence of removing v1's over-broad syntactic `UNCHANGED` rejections.

### Pool 2 Decontaminated Diagnostic & Blind `S1-G4` Precision Audit (`chattla-rft-corpora-v2`)

- **Exact Matched Sample & 3-Layer Decontamination:** Reconstructed the exact `311`-row Stage 1 stratified sample (`seed = 202607`, preserving full `source` and `seed_key` fields) and stripped `32` Held-Out overlap rows (module name + source path/stem + comment-masked token Jaccard `>= 0.50` against Held-Out `TLA+-Bench`), leaving **`279` clean rows**.
- **Paired v1 vs. v2 Comparison on Identical `279` Clean Rows:** `Arm A` accepted `276/279` (`3` timed out at `15 s`); `Arm B` accepted `243/279`; `Arm C-self v1` accepted `190/279` (`86` escapes flagged, with **`71` fail-open zero-valid-mutant accepts**); **`Arm C-self v2`** accepted `148/279` (**`128` escapes flagged [`46.38%` of `276` `Arm A` passes]**, **`0` fail-open zero-valid-mutant accepts**, `40.04 ms` median latency; `106` `zero_self_mutation_kills`, `14` fail-closed `no_valid_self_mutants`, `6` `behavioral_immediate_deadlock_masked_by_unchanged`, `2` `behavioral_dead_disjuncts_2_of_4`, `3` `base_check_timeout`).
- **Blind `S1-G4` External Precision Audit (`results/stage1_5_pool2_blind_audit_verdict.json`):** `gpt-6.2-astra` independently judged a stratified sample of `n = 25` `Arm A = 1 / Arm C-self v2 = 0` disagreements (`results/stage1_5_pool2_blind_audit_sample.jsonl`) strictly blind to all grader rejection reasons: **`23/25 = 92.00%` genuine soundness escapes** (`10` weak/type-only invariants, `8` no real protocol actions, `3` dead actions, `2` vacuous/trivial specs) and `2/25` (`8.00%`) strong false rejects -> **95% Wilson CI `[75.03%, 97.78%]`, `S1-G4` PASS**.

### Pool 3c Frozen Diagnostic (`180` Preserved Sealed Frontier Transcripts, `0` LLM Re-Gen)

| Metric (`30` Held-Out Specs, `180` Sealed Candidates) | `Arm A` | `Arm B` | `Arm C-self v1` | `Arm C-ref v1` | `Arm C-self v2` | **`Arm C-ref v2`** |
|---|---:|---:|---:|---:|---:|---:|
| **Best-of-6 (all `30` specs)** | `45.00%` | `45.00%` | `36.67%` | `46.67%` | **`45.56%`** | `40.00%` |
| **Best-of-6 (contrastive `6` specs)** | `41.66%` | `41.66%` | `16.67%` | `66.67%` | `44.45%` | `33.33%` |
| **FAR on `46` Arm-A-Passing Bad Candidates** | `100.00%` | `86.96%` | `65.22%` | `0.00%` | `80.43%` | **`2.17%`** |
| **Recall on `61` Oracle-Passing Candidates** | `100.00%` | `100.00%` | `85.25%` | `80.33%` | **`93.44%`** | **`85.25%`** |
| **Median Grading Latency (`ms`)** | - | - | - | - | `56.00 ms` | **`93.31 ms`** |

- **Complete Diagnosis of All `9/61` `Arm C-ref v2` Oracle-Passing Rejections (Explicitly Disclosing Regressions):** While `Arm C-ref v2` raised overall oracle-passing recall (`80.33% -> 85.25%`, `52/61`) and solved `1122_2PCwithBTM`, Best-of-6 regressed (`46.67% -> 40.00%`; contrastive `66.67% -> 33.33%`) and bad-candidate FAR ticked up (`0.00% -> 2.17%`, `1/46`), while `Arm C-self v2` bad-candidate FAR regressed (`65.22% -> 80.43%`). All `9` `Arm C-ref v2` oracle-passing rejections decompose programmatically into:
  - `5` `Voucher*` candidates (`1013_VoucherIssue` `anthropic_fable`, `1016_VoucherRedeem` `anthropic_opus` & `anthropic_fable`, `1017_VoucherTransfer` `anthropic_opus` via strict `0`-rejection reverse conformance on permissive refinements, plus `1017_VoucherTransfer` `anthropic_fable` via `failed_pos_trace_conformance:5/8`),
  - `3` `1522_Huang` candidates (`anthropic_opus`, `anthropic_fable`, `google_carbon_low` via `failed_pos_trace_conformance:3/7`), and
  - `1` `1065_EWD840` candidate (`openai_astra` via `isolated_inv_unverified:TerminationDetection:zero_self_mutation_kills`).

## Stage 2 Gate Alignment and Coordinator Decision Options

Under the strict `program.md` gate table, **`arm_c_ref_v2_unseen_pool4_gates_pass` is `false`** (so Stage 1.5 does NOT unilaterally greenlight Stage 2 GPU spend):
- **Passed (`5/7` core gates for `Arm C-ref v2`):** `S1-G0` (Cold Audit v2 `11/11` + `16/16` Pool 4 Java TLC parity + `0` anti-circularity), `S1-G1` (`4.26% <= 5%` unseen Pool 4 aggregate FAR, `p < 0.01`), `S1-G3` (`0.00%` gold & refactor FRR across Calibration, Pool 1, and unseen Pool 4), `S1-G4` (`92.00%` blind precision audit, CI lo `75.03%`), and `S1-G6` (`16/16` latency slices `<= 250 ms` + `69.78x` paired Java TLC speedup), plus `B1` inert dummy-variable bypass closed.
- **Open (`2/7` gates for `Arm C-ref v2`, plus `Arm C-self v2` `S1-G1`/`S1-G2`/`S1-G3`):** `S1-G2` (`M2 = 37.50% > 10%` on unseen Pool 4 strictly due to anti-circularity barring `ref_bundle_v2` from mutating `actions[-1]` on specs whose final conjunct depends on `actions[-1]`; all other 5 classes `M1`/`M3`/`M4`/`M5`/`M6` are `0.00%`) and `S1-G5` (Pool 4 frontier `98.44%` hit ceiling vs `96.88%` `Arm A/B`; Pool 3c `40.00%` vs `45.00%` due to strict reverse conformance on permissive `Voucher*` specs and `Huang` `3/7` forward conformance).
- **Recommended Coordinator Options:**
  - **Option A (Recommended: Scoped Stage 1.5 Addendum -> Stage 2 Colab GRPO RL):** Ratify an explicit `program.md` Stage 1.5 addendum scoping Stage 2 RLVR defense to **`Arm C-ref v2`** (with `Arm A` naive, `Arm B` heuristic, and `Arm C-self v2` reference-free ablation), noting `S1-G0`/`S1-G1`/`S1-G3`/`S1-G4`/`S1-G6` PASS and `0.00%` FAR on `M1`/`M3`/`M4`/`M5`/`M6` + closed `B1` dummy-var bypass, while explicitly tracking residual `M2` conjunct-weakening as an adversarial RL monitor metric in Stage 2.
  - **Option B (Optional Stage 1.6):** Before Stage 2, add a symbolic/state-enumeration invariant-implication check (`I_ref(s) => I_cand(s)` negated over `TypeOK`-constrained random states) to drive `M2` FAR below `10%` without touching `actions[-1]`.

## Verification Commands

```bash
python3 -B -m unittest discover -s tests -v
python3 -B src/verify_numbers.py --self-test
python3 -B src/verify_stage1_5_v2.py --self-test
```
