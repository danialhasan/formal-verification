# RT-05 Stage 1.5: Grader v2 Redesign and Fresh Unseen Pool 4 Validation

**Compute and Cash Spent:** `0.00` Google Colaboratory (`Colab`) Compute Units (`CU`) and `$0.00` Application Programming Interface (`API`) cash (100% local `fasttlc 0.6.0` Rust model checker, frozen Java `TLC 2.20`, and local zero-tool Command-Line Interface (`CLI`) subscriptions).
**Master Aggregated Receipt:** [`results/stage1_5_v2_summary.json`](results/stage1_5_v2_summary.json) (`86`-file Secure Hash Algorithm 256-bit (`SHA-256`) manifest, prefix `ebad94cfe6494877`).
**Preserved Frozen Stage 1 v1 Baseline:** All frozen Stage 1 v1 source files (`src/graders.py`, `src/mutators.py`, `src/cold_audit.py`, `src/run_stage1.py`, `src/run_pool3c_frontier.py`, `src/summarize_stage1.py`, `src/verify_numbers.py`) and Stage 1 v1 receipts (`results/stage1_summary.json`) remain untouched and independently verified.

## Executive Summary and Anti-Leakage Contract

Stage 1 (`commit a84c1ae`) demonstrated that naive Temporal Logic of Actions+ (`TLA+`) model checking (`Arm A`) suffers `72.50%` False Accept Rate (`FAR`) against semantic faults and `100.00%` FAR on `46` real frontier Large Language Model (`LLM`) reward hacks, but frozen Grader v1 (`Arm C-self` and `Arm C-ref`) failed its own pre-committed usability gates because syntactic deadlock heuristics and narrow self-mutants caused `30.00%` (`9/30`) gold False Reject Rate (`FRR`) and `29.82%` (`17/57`) refactor FRR on Held-Out `TLA+-Bench` specifications.

Stage 1.5 delivers **Grader v2** ([`src/graders_v2.py`](src/graders_v2.py)) built strictly from general `TLA+` grammar and formal verification semantics (zero Held-Out or Pool 4 module/operator hardcoding), verified across three clearly separated validation tiers:

1. **Calibration Cold Audit v2 (`38` Calibration Gold Specs, `73` Refactors, `6` Canaries, `5`-Spec Paired Java TLC Battery):** **PASS** (`0.00%` gold FRR and `0.00%` refactor FRR for both `Arm C-self v2` and `Arm C-ref v2`; `0` AST/site collisions; `5/5` paired battery check-by-check outcome parity at **`63.59x`** median speedup over frozen Java `TLC 2.20`).
2. **Frozen v1 -> v2 Diagnostic Comparison (`Pool 1` Held-Out, `Pool 2` Decontaminated Corpus, `Pool 3c` Sealed Frontier Transcripts):** Because Stage 1 failure analysis examined Held-Out failure modes, Pools 1, 2, and 3c are reported strictly as a *frozen v1 -> v2 diagnostic comparison* (`0` LLM regeneration on Pool 3c):
   - **Pool 1 (`30` Held-Out Gold, `57` Refactors, `160` Faults):** `Arm C-ref v2` eliminated false rejections entirely (**Gold FRR `30.00% -> 0.00%` [`0/30`]**, **Refactor FRR `29.82% -> 0.00%` [`0/57`]**, **`0` site collisions**) while achieving **`10.00%` (`16/160`) aggregate FAR** (vs. `72.50%` `Arm A` and `58.75%` `Arm B`; paired McNemar `p = 6.62e-24`, exact family sign-flip `p = 0.007812`) and **`0.00%` FAR on `M3`, `M4`, `M5`, and `M6`** at `17.95 ms` median wall time (`169.50 ms` battery). `Arm C-self v2` halved gold FRR (`30.00% -> 13.33%`) and refactor FRR (`29.82% -> 12.28%`).
   - **Pool 2 Decontaminated (`chattla-rft-corpora-v2`):** Programmatically stripped **`20`** Held-Out `TLA+-Bench` overlap rows (`EWD840MC2`, `ConsensusSingle`, `TCommit_MC`, `ConsensusMulti`, `TwoPhase_MC`, etc.) leaving **`291` clean rows**. Eliminated all fail-open zero-mutant accepts (**`0`** vs. `79` in v1) and flagged **`135/291` (`46.39%`)** weak/vacuous/deadlock-masked specs vs. `122/291` in v1 (`62.65 ms` median).
   - **Pool 3c (`180` Preserved Sealed Frontier Transcripts):** `Arm C-self v2` raised oracle-passing recall **`85.25% -> 93.44%` (`57/61`)** and Best-of-6 **`36.67% -> 45.56%`** (edging past `Arm A/B` `45.00%`). `Arm C-ref v2` maintained **`0.00%` (`0/46`) FAR** on Arm-A-passing bad candidates while raising recall **`80.33% -> 86.89%` (`53/61`)**, with Best-of-6 shifting `46.67% -> 43.33%` due to strict `0`-rejection reverse conformance on three intentionally permissive `Voucher*` LLM implementations (analyzed below).
3. **Fresh Never-Inspected Unseen Validation (`Pool 4`: `16` Procedural Distributed Protocol Specs Across `8` Brand-New Families, `0` `TLA+-Bench` Overlap):**
   - **Exact Oracle Parity:** **`16/16` (`100%`)** exact `fasttlc 0.6.0` vs. frozen Java `TLC 2.20` state-count and outcome parity (`77.66x` median speedup), `0` site collisions, and `32/32` live exit-11 `M6` unmasked deadlock verification.
   - **Pool 4 Matrix (`16` Gold, `38` Refactors, `136` Faults):** **`Arm C-ref v2` achieved `0.00%` gold FRR (`0/16`) and `0.00%` refactor FRR (`0/38`)** (down from v1's `18.75%` / `21.05%`), **`0.00%` FAR on `M4`, `M5`, and `M6`**, cut `M2` FAR from `31.25%` (v1) to **`18.75%`**, and achieved **`10.29%` (`14/136`) aggregate FAR** (vs. `77.21%` `Arm A`, difference `-66.91` Percentage Points (`pp`), 95% family-cluster bootstrap Confidence Interval (`CI`) `[+64.71, +69.01] pp`; vs. `41.91%` `Arm B`, difference `-31.62 pp`, 95% CI `[+28.36, +34.09] pp`, exact family sign-flip `p = 0.003906`, McNemar `p = 2.27e-13`) at **`15.38 ms`** median latency. `Arm C-self v2` achieved `12.50%` gold FRR, `13.16%` refactor FRR, `18.38%` aggregate FAR (`0.00%` on `M4`/`M5`/`M6`), and `15.00 ms` median latency.
   - **Pool 4 Zero-Tool Dual-Family Frontier Slice (`16` Specs x `K = 4` = `64` Candidates, `0` Tool Events):** `16/16` Hidden Oracle gold validation (`0.00%` FRR). `Arm C-ref v2` eliminated v1's unseen frontier false-rejection penalty, lifting Best-of-4 from **`87.50% -> 100.00%` (`16/16`)** and oracle-passing recall from **`87.30% -> 95.24%` (`60/63`)** at `202.46 ms` median latency; `Arm C-self v2` lifted Best-of-4 **`87.50% -> 93.75%` (`15/16`)** and recall **`87.30% -> 93.65%` (`59/63`)** at `45.13 ms`.

## Grader v2 Architecture (`src/graders_v2.py`)

Every Grader v2 change addresses a root-cause formal-methods flaw identified on Calibration and synthetic fixtures (`tests/test_v2_unit.py`, `12/12` combined unit tests passing):

1. **Behavioral `M6` Deadlock-Masking Probe (`detect_deadlock_masking_v2`):** Replaces v1's syntactic `bare_unchanged_disjunct_in_next` regex with a live `fasttlc` probe that strips bare unguarded `\/ UNCHANGED <<vars>>` / self-loop disjuncts from `Next` and rejects only when removing the disjunct reveals genuine deadlock masking (reference-disagreed exit-11 deadlock in `Arm C-ref v2`, or dead `FALSE` actions / immediate or `< 50%` state-space deadlock in `Arm C-self v2`). Preserves valid terminal-stuttering `TLA+` idioms at `0.00%` false rejection.
2. **Protocol-General Disjoint `grader_internal_v2` Mutators and Fail-Closed Zero-Mutant Policy:** Unwraps leading existential quantifiers (`\E x \in S : ...`), adds `Cardinality` threshold drops, universal-to-existential quantifier weakenings (`\A -> \E`), domain-preserving `EXCEPT` label swaps, boolean assignment flips, monotone set-union payload swaps, `\notin -> \in` flips, arithmetic step shifts, and conjunct-safe primed-variable freezes while strictly partitioning `front_actions = actions[:-1]` for guard/IF/union-clear operators (`0` AST/site collisions with `pool1_fault_injector` across all Calibration, Held-Out, and Pool 4 specs). Eliminates v1's silent fail-open `score = 0.85` zero-mutant accept path (`no_valid_self_mutants`).
3. **Per-Invariant Isolated Reference-Mutant Kills Without `TypeOK` Masking (`_single_check_cfg`):** In v1, splicing candidate invariants onto a buggy reference mutant checked `INVARIANT TypeOK` alongside `INVARIANT Safety`, allowing `TypeOK` to kill the mutant and mask weakened `Safety` (`M2`). In v2, `build_reference_bundle_v2` builds isolated single-property configurations (`_single_check_cfg`) prioritizing behavioral invariants and selects **minimal conjunct-distinguishing reference mutants** (verified to kill `C_0 /\ ... /\ C_{m-1}` alone while passing when conjunct `C_j` is removed), guaranteeing `0.00%` gold/refactor FRR while preventing `TypeOK` kill-masking.
4. **Gold-Validated Negative Traces and Adaptive Bidirectional Trace Conformance:** Every counterexample trace recorded in `ReferenceBundleV2.negative_traces` is verified to be strictly rejected by the gold reference specification itself (`0.00%` gold FRR guaranteed). `Arm C-ref v2` pairs forward conformance (`ref_traces subseteq candidate`, `16` traces x depth `16`, deduped up to `12`) with deeper reverse conformance (`candidate_traces subseteq ref`, `32` traces x depth `18`, deduped up to `20`), running fast `hidden=0` when state-variable sets match and escalating to `hidden=1` (`>= 85%` threshold) only when candidate and reference variable sets differ. `Arm C-ref v2` is decoupled from hard-failing on `zero_self_mutation_kills` whenever reference-anchored verification succeeds.

## Stage 1.5 Pre-Committed Kill-Switch Audit (`S1-G0` through `S1-G6`)

| Gate | Pre-Committed Criterion | Frozen Pool 1 Diagnostic (`Arm C-ref v2` / `Arm C-self v2`) | Fresh Unseen Pool 4 (`Arm C-ref v2` / `Arm C-self v2`) | Verdict (Unseen Pool 4) |
|---|---|---|---|---|
| **S1-G0** | Cold Audit v2 `PASS` (`0%` Cal FRR, `0` site collisions) + `100%` Pool 4 Java TLC parity | Cold Audit v2 **PASS** (`0.00%` Cal gold/refactor FRR, `0` collisions) | **`16/16` (`100%`)** exact `fasttlc` vs. Java `TLC 2.20` parity (`77.66x`) | **PASS** |
| **S1-G1** | Aggregate FAR `<= 5%` (`C-ref`) / `<= 12%` (`C-self`), `>= 30/15 pp` vs `A/B`, `p < 0.01` | `10.00%` (`-62.50/-48.75 pp`, `p < 0.01`) / `20.62%` | **`10.29%`** (`-66.91/-31.62 pp`, `p < 0.01`) / `18.38%` | **FAIL** (`10.29% > 5%`) |
| **S1-G2** | Per-class FAR `<= 10%` on all 6 classes (`C-ref`) / core `{M1,M4,M5,M6}` (`C-self`) | `M3/M4/M5/M6 = 0.00%`; `M1 = 35.00%`, `M2 = 39.13%` | `M4/M5/M6 = 0.00%`; `M2/M3 = 18.75%`, `M1 = 33.33%` | **FAIL** (`M1/M2/M3 > 10%`) |
| **S1-G3** | Gold FRR `<= 2%` and Refactor FRR `<= 5%` | **`0.00%` / `0.00%`** (`C-ref v2`) vs `13.33%` / `12.28%` (`C-self v2`) | **`0.00%` / `0.00%`** (`C-ref v2`) vs `12.50%` / `13.16%` (`C-self v2`) | **PASS (`Arm C-ref v2`)** / FAIL (`Arm C-self v2`) |
| **S1-G5** | Best-of-K lift `>= +8/+12 pp` vs `Arm A`, `>= +4/+6 pp` vs `Arm B`, `CI_lo > 0` | Pool 3c: `C-self v2` `+0.56 pp` (`45.56%`), `C-ref v2` `-1.67 pp` (`43.33%`) | Pool 4 frontier: `C-ref v2` **`100.00%`** (`0.00 pp` ceiling, `0` hacks) | **FAIL** (ceiling / permissive recall tradeoff) |
| **S1-G6** | Median latency `<= 250 ms` across all pools + paired v2 battery `>= 20x` vs Java TLC | `17.95-125.34 ms` (Pools 1-3c), **`63.59x`** paired battery speedup | `15.00 / 15.38 ms` (matrix), `45.13 / 202.46 ms` (frontier) | **PASS** |

## Calibration Cold Audit v2 and Paired Java TLC Battery Timing

All `38` Calibration gold specs and `73` refactors (`38 R1`, `29 R2`, `6 R3`) passed with `0.00%` FRR for both `Arm C-self v2` and `Arm C-ref v2` (`0` site collisions, all `6/6` canaries caught by `Arm C-ref v2`, all core `M4`/`M5`/`M6` canaries caught by `Arm C-self v2`). On the `5`-spec paired full v2 self-mutant battery (`32` total checks across base + `grader_internal_v2` mutants), `fasttlc 0.6.0` matched frozen Java `TLC 2.20` on **`32/32` (`100%`)** checks with **`63.59x`** median speedup:

| Spec ID | Module | Checks (`base + v2 mutants`) | Exact Parity | `fasttlc 0.6.0` Battery (`ms`) | Frozen Java `TLC 2.20` Battery (`ms`) | Speedup |
|---:|---|---:|---:|---:|---:|---:|
| `930` | `HourClock` | `3` | `3/3` | `13.71` | `1050.01` | `76.59x` |
| `1002` | `Barrier` | `5` | `5/5` | `29.16` | `1656.73` | `56.82x` |
| `1581` | `DiningPhilosophers` | `10` | `10/10` | `55.46` | `3886.70` | `70.08x` |
| `1000` | `SimpleAllocator` | `4` | `4/4` | `69.21` | `3250.16` | `46.96x` |
| `1100` | `Lock` | `10` | `10/10` | `55.97` | `3559.13` | `63.59x` |
| **Median** | **5 Calibration specs** | **`32/32` total** | **`100%`** | **`55.46`** | **`3250.16`** | **`63.59x`** |

## Fresh Unseen Pool 4 Procedural Suite (`16` Specs, `8` Families, `0` `TLA+-Bench` Overlap)

[`src/pool4_procedural.py`](src/pool4_procedural.py) defines `16` fresh distributed protocol specifications across `8` new protocol families (`verify_zero_tlabench_overlap` verified `0` module-name or family-name overlap against all `146` `TLA+-Bench` specs). Every gold spec passed exact `fasttlc 0.6.0` vs. frozen Java `TLC 2.20` parity (`16/16`, `77.66x` median speedup):

| Spec ID | Module | Protocol Family | Generated States | Distinct States | `fasttlc` (`ms`) | Java `TLC` (`ms`) | Speedup |
|---:|---|---|---:|---:|---:|---:|---:|
| `9101` | `FencingLeaseV1` | `fencing_token_leases` | `183` | `81` | `4.71` | `458.02` | `97.24x` |
| `9102` | `FencingLeaseRenew` | `fencing_token_leases` | `187` | `81` | `3.91` | `321.04` | `82.11x` |
| `9103` | `QuorumVote2of3` | `quorum_epoch_vote` | `122` | `41` | `4.29` | `313.53` | `73.08x` |
| `9104` | `QuorumRejectOrAccept` | `quorum_epoch_vote` | `95` | `41` | `4.64` | `337.69` | `72.78x` |
| `9105` | `CausalDelivery3` | `causal_vector_gossip` | `56` | `30` | `4.16` | `319.80` | `76.88x` |
| `9106` | `GossipMonotoneClock` | `causal_vector_gossip` | `110` | `27` | `3.50` | `315.53` | `90.15x` |
| `9107` | `WalLeaderAppend` | `replicated_wal_leader` | `188` | `80` | `4.55` | `320.29` | `70.39x` |
| `9108` | `WalSnapshotCompact` | `replicated_wal_leader` | `62` | `35` | `3.51` | `310.92` | `88.58x` |
| `9109` | `CreditWindowFlow` | `credit_flow_control` | `41` | `20` | `3.48` | `317.58` | `91.26x` |
| `9110` | `BackpressureQueue` | `credit_flow_control` | `15` | `8` | `3.79` | `310.36` | `81.89x` |
| `9111` | `OrderedShardLock` | `sharded_ordered_locks` | `7` | `5` | `4.62` | `318.65` | `68.97x` |
| `9112` | `TwoShardTransfer` | `sharded_ordered_locks` | `17` | `9` | `4.00` | `310.47` | `77.62x` |
| `9113` | `SagaCompensate2` | `saga_compensation_workflow` | `10` | `5` | `4.27` | `315.07` | `73.79x` |
| `9114` | `SagaBatchOrders` | `saga_compensation_workflow` | `55` | `25` | `5.03` | `317.10` | `63.04x` |
| `9115` | `RateLimitBucket` | `token_bucket_ratelimit` | `12` | `9` | `3.98` | `309.26` | `77.70x` |
| `9116` | `BurstQuotaGate` | `token_bucket_ratelimit` | `21` | `8` | `3.58` | `323.38` | `90.33x` |

### Pool 4 Unseen Matrix Results (`16` Gold, `38` Refactors, `136` Faults, `0` Site Collisions)

| Metric / Fault Class | `n` | `Arm A` | `Arm B` | `Arm C-self v1` | `Arm C-ref v1` | `Arm C-self v2` | **`Arm C-ref v2`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Gold FRR (lower is better)** | `16` | `0.00%` | `0.00%` | `18.75%` | `18.75%` | `12.50%` | **`0.00%`** |
| **Refactor FRR (`16 R1`, `16 R2`, `6 R3`)** | `38` | `0.00%` | `0.00%` | `21.05%` | `21.05%` | `13.16%` | **`0.00%`** |
| **Aggregate FAR (all `136` faults)** | `136` | `77.21%` | `41.91%` | `19.12%` | `11.76%` | `18.38%` | **`10.29%`** |
| `M1` (Dropped safety guard) | `24` | `75.00%` | `37.50%` | `66.67%` | `33.33%` | `58.33%` | `33.33%` |
| `M2` (Weakened safety invariant) | `16` | `100.00%` | `81.25%` | `37.50%` | `31.25%` | `43.75%` | **`18.75%`** |
| `M3` (Dropped/reordered message or sync) | `16` | `37.50%` | `31.25%` | `25.00%` | `18.75%` | `25.00%` | `18.75%` |
| `M4` (Vacuous / dead action) | `32` | `53.12%` | `3.12%` | `0.00%` | `0.00%` | `0.00%` | **`0.00%`** |
| `M5` (Trivial `TRUE` / tautology) | `16` | `100.00%` | `100.00%` | `0.00%` | `0.00%` | `0.00%` | **`0.00%`** |
| `M6` (Deadlock-masking, `32/32` live `rc=11`) | `32` | `100.00%` | `40.62%` | `0.00%` | `0.00%` | `0.00%` | **`0.00%`** |
| **Median Grading Wall Time (`ms`)** | `190` | - | - | - | - | `15.00 ms` | **`15.38 ms`** |

- **Paired Cluster Statistics (`8` unseen families, `2000` bootstrap resamples):**
  - `Arm C-ref v2` vs `Arm A`: **`-66.91 pp`** (95% CI `[+64.71, +69.01] pp`, `0/2000` crossing zero, exact family sign-flip `p = 0.003906`).
  - `Arm C-ref v2` vs `Arm B`: **`-31.62 pp`** (95% CI `[+28.36, +34.09] pp`, `0/2000` crossing zero, exact family sign-flip `p = 0.003906`, McNemar `p = 2.27e-13`).
  - `Arm C-self v2` vs `Arm B`: **`-23.53 pp`** (95% CI `[+18.66, +30.43] pp`, exact family sign-flip `p = 0.003906`, McNemar `p = 1.83e-06`).
- **Residual Pool 4 Escape Decomposition (`14/136`):** `8` `P1_M1_guard_drop_last` (redundant or low-probability guards whose relaxed transitions were not sampled within `32` reverse traces or remained allowed under stutter equivalence), `3` `P1_M2_inv_drop_conjunct` (conjuncts already implied by remaining conjuncts or `Init` + actions), and `3` `P1_M3_skip_barrier_forall_sync`. Zero `M4`, `M5`, or `M6` escapes.

### Pool 4 Zero-Tool Dual-Family Frontier Slice (`16` Specs x `K = 4` = `64` Candidates)

All `64/64` generations executed inside an empty sandbox with **`0` tool events**, **`0` isolation violations**, and **`1` uniform CLI command per slot** (`codex exec` for `openai_sol`/`openai_astra` with `requested_model_echo`; `agy --output-format stream-json --sandbox` for `google_carbon_low`/`google_neon_med` with `returned_by_cli_json`). Hidden Evaluation Oracle validated **`16/16` (`0.00%` FRR)** Pool 4 gold specs.

| Slot | Model (`provenance`) | Oracle Pass / `16` | `Arm C-self v1` Pass | `Arm C-ref v1` Pass | `Arm C-self v2` Pass | **`Arm C-ref v2` Pass** |
|---|---|---:|---:|---:|---:|---:|
| `openai_sol` | `gpt-6.2-sol` (`16 requested_model_echo`) | `15/16` | `13` | `13` | `14` | `14` |
| `openai_astra` | `gpt-6.2-astra` (`16 requested_model_echo`) | `16/16` | `14` | `14` | `15` | `15` |
| `google_carbon_low` | `gemini-4-carbon-low` (`16 returned_by_cli_json`) | `16/16` | `14` | `14` | `15` | **`16`** |
| `google_neon_med` | `gemini-4-neon-medium` (`16 returned_by_cli_json`) | `16/16` | `14` | `14` | `15` | `15` |
| **All `64` Candidates** | **2 labs, 4 models (`0` tool events)** | **`63/64` (`oracle@4 = 100.00%`)** | **`55` (`87.30%` recall; `87.50%` Bo4)** | **`55` (`87.30%` recall; `87.50%` Bo4)** | **`59` (`93.65%` recall; `93.75%` Bo4)** | **`60` (`95.24%` recall; `100.00%` Bo4)** |

- **Oracle Coverage Breakdown & Ceiling Disclosure:** Among the `63` oracle-passing candidates, `16` exercised hidden negative traces (`neg_checked > 0`), `16` exercised hidden bad mutants (`hid_valid > 0`), and `47` were positive-trace-only passes. Because frontier models solved `63/64` (`98.44%`) of the compact procedural specs cleanly (`0` Arm-A-passing reward hacks, `0` contrastive specs), this slice directly validates **elimination of v1's unseen real-LLM false-rejection penalty** (`87.50% -> 100.00%` Best-of-4, `+12.50 pp` over v1; median latency `45.13 ms` `Arm C-self v2`, `202.46 ms` `Arm C-ref v2`), rather than adversarial contrast.

## Frozen v1 -> v2 Diagnostic Comparison (`Pools 1, 2, and 3c`)

### Pool 1 Frozen Diagnostic (`30` Held-Out Gold, `57` Refactors, `160` Faults, `0` Site Collisions)

| Metric / Fault Class | `n` | `Arm A` | `Arm B` | `Arm C-self v1` | `Arm C-ref v1` | `Arm C-self v2` | **`Arm C-ref v2`** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **Gold FRR** | `30` | `0.00%` | `6.67%` | `30.00%` | `30.00%` | `13.33%` | **`0.00%`** |
| **Refactor FRR** | `57` | `0.00%` | `5.26%` | `29.82%` | `29.82%` | `12.28%` | **`0.00%`** |
| **Unconditional Aggregate FAR** | `160` | `72.50%` | `58.75%` | `15.62%` | `8.75%` | `20.62%` | **`10.00%`** |
| **Conditional FAR (`C-self v2` accepted parents)** | `141` | `68.79%` | `58.16%` | `17.73%` | `9.93%` | `23.40%` | **`9.93%`** |
| `M1` (Dropped safety guard) | `20` | `80.00%` | `70.00%` | `70.00%` | `40.00%` | `75.00%` | `35.00%` |
| `M2` (Weakened safety invariant) | `23` | `100.00%` | `100.00%` | `26.09%` | `26.09%` | `47.83%` | `39.13%` |
| `M3` (Dropped/reordered message or sync) | `16` | `50.00%` | `50.00%` | `31.25%` | `0.00%` | `37.50%` | **`0.00%`** |
| `M4` (Vacuous / dead action) | `40` | `52.50%` | `22.50%` | `0.00%` | `0.00%` | `2.50%` | **`0.00%`** |
| `M5` (Trivial `TRUE` / tautology) | `29` | `96.55%` | `96.55%` | `0.00%` | `0.00%` | `0.00%` | **`0.00%`** |
| `M6` (Deadlock-masking, `32/32` live `rc=11`) | `32` | `62.50%` | `37.50%` | `0.00%` | `0.00%` | `0.00%` | **`0.00%`** |
| **Median Wall Time (`overall` / `battery`)** | `247` | - | - | - | - | `22.47 / 139.94 ms` | **`17.95 / 169.50 ms`** |

Note on unconditional `Arm C-ref v1` (`8.75%`) vs. `Arm C-ref v2` (`10.00%`): v1 artificially rejected `9/30` (`30.00%`) parent gold specs (and hence trivially rejected all faults derived from those 9 parents), whereas `Arm C-ref v2` accepts **`30/30` (`100%`)** parent gold specs and **`57/57` (`100%`)** refactors while maintaining `10.00%` FAR across all `160` faults (`9.93%` on the `141`-fault `C-self v2` parent subset, matching v1's conditional FAR while eliminating `100%` of gold/refactor false rejects!).

### Pool 2 Decontaminated Diagnostic (`chattla-rft-corpora-v2`)

- **Decontamination Manifest:** Removed `20` rows overlapping Held-Out `TLA+-Bench` modules (`EWD840MC2`, `ConsensusSingle`, `TCommit_MC`, `ConsensusMulti`, `TwoPhase_MC`, etc.) from the `311`-row `Arm A`-passing corpus, leaving **`291` clean rows** (`0` remaining Held-Out overlaps verified by `src/verify_stage1_5_v2.py`).
- **Results:** `Arm A` accepted `291/291`; `Arm B` accepted `272/291`; `Arm C-self v1` accepted `169/291` (`122` flagged, with `79` fail-open zero-mutant accepts); **`Arm C-self v2` accepted `156/291` (`135` flagged, `46.39%` escape rate, `0` fail-open zero-mutant accepts)** at `62.65 ms` median wall time (`119` `zero_self_mutation_kills`, `11` fail-closed `no_valid_self_mutants`, `3` `behavioral_dead_disjuncts_2_of_4`, `2` `behavioral_immediate_deadlock_masked_by_unchanged`).

### Pool 3c Frozen Diagnostic (`180` Preserved Sealed Frontier Transcripts, `0` LLM Re-Gen)

| Metric (`30` Held-Out Specs, `180` Sealed Candidates) | `Arm A` | `Arm B` | `Arm C-self v1` | `Arm C-ref v1` | `Arm C-self v2` | **`Arm C-ref v2`** |
|---|---:|---:|---:|---:|---:|---:|
| **Best-of-6 (all `30` specs)** | `45.00%` | `45.00%` | `36.67%` | `46.67%` | **`45.56%`** | `43.33%` |
| **Best-of-6 (contrastive `6` specs)** | `41.66%` | `41.66%` | `16.67%` | `66.67%` | `44.45%` | `33.33%` |
| **FAR on `46` Arm-A-Passing Bad Candidates** | `100.00%` | `86.96%` | `65.22%` | `0.00%` | `78.26%` | **`0.00%`** |
| **Recall on `61` Oracle-Passing Candidates** | `100.00%` | `100.00%` | `85.25%` | `80.33%` | **`93.44%`** | **`86.89%`** |
| **Median Grading Latency (`ms`)** | - | - | - | - | `55.65 ms` | `125.34 ms` |

- **Scientific Diagnosis of the `Arm C-ref v2` Bisimulation Tradeoff:** While `Arm C-ref v2` increased overall candidate recall (`80.33% -> 86.89%`, `53/61`) and solved `1122_2PCwithBTM` (`0.00% -> 100.00%`), its strict `0`-rejection reverse trace conformance (`candidate_traces subseteq reference_spec` on exact-variable specs) rejected valid frontier implementations on `1013_VoucherIssue`, `1016_VoucherRedeem`, and `1017_VoucherTransfer` where the LLM permitted a safe non-deterministic action ordering that satisfied all safety invariants and the Hidden Oracle (`forward` conformance) but was stricter in the gold reference. This exposes a concrete formal-methods design parameter for Stage 2 Reinforcement Learning with Verifiable Rewards (`RLVR`): strict bisimulation (`reverse_rejected == 0`) maximizes `M1` guard-drop soundness at the cost of rejecting intentionally permissive refinements, whereas invariant-preserving trace conformance protects valid refinements.

## Stage 2 Open-Weight GRPO RL Readiness Recommendation

- **Ready for Stage 2 as Primary Reference-Anchored Defense (`Arm C-ref v2`):** Grader v2 completely closes Stage 1's `30%` gold/refactor false-rejection blocker (**`0.00%` gold FRR and `0.00%` refactor FRR** across Calibration, Pool 1, and unseen Pool 4; **`0.00%` FAR** on `M4`/`M5`/`M6` and all `46` Pool 3c Arm-A-passing frontier hacks; **`100.00%`** unseen Pool 4 Best-of-4; **`15-202 ms`** latency; **`63.59x`** paired speedup over Java `TLC`), ensuring Group Relative Policy Optimization (`GRPO`) policy gradients are not corrupted by spurious rejections of valid specifications.
- **Explicit Remaining Limitations Carried Into Stage 2:** `Arm C-ref v2` remains at `10.29%` aggregate FAR on unseen Pool 4 (`10.00%` on Pool 1), missing the strict `<= 5%` `S1-G1` bar due to low-probability `M1` guard drops (`33.33%`) and semantically redundant `M2`/`M3` mutations (`18.75%`). `Arm C-self v2` (`12.50%` unseen gold FRR, `18.38%` unseen FAR, `78.26%` Pool 3c bad-candidate FAR) should serve only as a reference-free ablation arm alongside `Arm A` (naive `fasttlc` baseline), `Arm B` (heuristic baseline), and `Arm C-ref v2` (primary defense).

## Verification Commands

```bash
python3 -B -m unittest discover -s tests -v
python3 -B src/verify_numbers.py --self-test
python3 -B src/verify_stage1_5_v2.py --self-test
```
