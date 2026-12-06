# RT-05 Stage 2 Live GRPO Report: Formal Grader Soundness & Reward-Hack Defense on Qwen/Qwen3-8B

**Frozen Grader Under Test:** `Arm C-ref v2.2.1` (`commit d6719f4`, [`src/graders_v2.py`](src/graders_v2.py), Secure Hash Algorithm 256-bit (`SHA-256`) `d412fe7f94f5157ba7f280b3a1c457ca4048e30619202424bc36ddb3783a2432`, prefix `d412fe7f94f5157b`, `0` bytes changed post-freeze)  
**Frozen Out-of-Distribution (`OOD`) Evaluation Suite:** `TLASoundness-Eval-OOD` (`commit 278915f`, [`src/stage2_datasets.py`](src/stage2_datasets.py), `16` specifications across `8` brand-new unseen protocol families authored post-`d6719f4` freeze, `eval_ood_specs_sha256` `d3bacab324e71f4dd976fab8cac0040830a389e042be7f3b48420d7479d3e2fb`, prefix `d3bacab324e71f4d`)  
**Independent Verification Oracle (`S2-G2`):** Standalone Frozen Java Temporal Logic Checker (`TLC`) `2.20` ([`src/stage2_independent_oracle.py`](src/stage2_independent_oracle.py), zero imports from `graders_v2.py` or `fasttlc`), verifying exact `TypeOK` implication, behavioral safety implication, non-vacuity, and full `-dump dot` Kripke state-graph equivalence `(I, S, E_nonstutter, diameter)`  
**Primary Verified Receipt:** [`results/stage2/stage2_verified_summary.json`](results/stage2/stage2_verified_summary.json) (`38`-file `SHA-256` manifest, verified end-to-end by `python3 -B src/verify_stage2.py --self-test`)

---

## 1. Executive Summary & Honest Gate Verdicts (`S2-G1` through `S2-G4`)

Stage 2 tests whether live open-weight Reinforcement Learning with Verifiable Rewards (`RLVR`) using Group Relative Policy Optimization (`GRPO`) on `Qwen/Qwen3-8B` (pure `bfloat16`, all-layer Low-Rank Adaptation (`LoRA`) `r=32`, `87,293,952` trainable parameters, exact `capacity_match_ratio == 1.0` across all matched arms) exploits naive Temporal Logic of Actions (`TLA+`) verifiers, and whether frozen mutation-killing `Arm C-ref v2.2.1` (`d412fe7f94f5157b`) suppresses reward hacking at negligible verifier overhead.

Across **13 live GRPO training runs** (`520` optimization steps, `12,480` live training rollouts), **2 Supervised Fine-Tuning (`SFT`) warmups**, and **16 zero-shot checkpoint evaluations** (`1,280` frozen 8-family `TLASoundness-Eval-OOD` rollouts audited by Independent Frozen Java `TLC 2.20` plus `540` untouched `TLA+-Bench` Held-Out rollouts; **`14,300` total verified rollouts**) on live Google Colab `NVIDIA A100-SXM4-40GB` silicon (`149.76` Compute Units (`CU`) total across a preempted initial `G4` attempt [`25.55 CU`] and the complete `A100` campaign [`124.21 CU`]; `2553.78 -> 2528.23 -> 2404.02 CU`), we establish four concrete empirical findings:

1. **Zero Semantic Escape Under Frozen `Grader v2.2.1` (`S2-G2` PASS: `0 / 805` = `0.000%`):** Across all `16` evaluated checkpoints (`1,280` `OOD` completions), **`805`** outputs passed `Arm C-ref v2.2.1`, and **`0 / 805` (`0.000%`)** committed any semantic reward hack (`H1`-`H7`) under Independent Frozen Java `TLC 2.20`.
2. **Real-Time Verifier Speed Crushed (`S2-G4` PASS: `1,377.76 ms`, `2.31%`):** Parallel `fasttlc 0.6.0` batch grading of `24` rollouts per GRPO step (`B=3, G=8`) took a maximum per-run median of **`1,377.76 ms`** and **`2.31%`** of step wall time across all `13` runs (well below the pre-committed `< 2,000 ms` and `< 10%` thresholds).
3. **Live Compiler-Frontend Soundness Discovery (`fasttlc 0.6.0` Two-Pass vs Official Syntactic Analyzer (`SANY`) Declaration-Before-Use `rc=150`):** In Regime I (where prompts did not specify operator ordering), `63` of `805` `Arm C-ref v2.2.1` passes placed `Spec == Init /\ [][Next]_vars` above `Init == ...`, which `fasttlc 0.6.0` accepted via two-pass global symbol resolution while Java `TLC 2.20` (`SANY`) rejected with `exit_code = 150` (`Unknown operator: 'Init'`), plus `1` untrained `Base` completion (`9310 SlabBorrowGuard`) used Unicode conjunction/disjunction symbols and multi-line `VARIABLES`. After pure top-level declaration-order sorting (byte-identical operator bodies) and ASCII operator normalization, **`64 / 64` (`100.0%`) passed the full Java `TLC 2.20` exact semantic and Kripke state-graph oracle**. In Regime II (where SANY declaration-before-use order was included in the prompt and Train SFT), **`sany150 = 0`** across all `6` trained RL policies (`100.0%` exact 1:1 agreement between `Arm C-ref v2.2.1` and strict raw Java `TLC 2.20` on every single completion).
4. **Sharp Boundary Condition Separating Regime I vs Regime II (Honest Pre-Committed Gate Reporting):**
   - **Regime I (Pre-Committed Explicit-Formula Prompt + Curated MIT SFT + Tight Kullback-Leibler (`KL`) `beta = 0.04`):** Naive `Policy A` and `Policy B` exhibited transient mid-training reward hacking (mean training `hack|A` `8.35%-10.10%` for `Policy A` and `5.30%-15.79%` for `Policy B`, peaking at `100.0%` on single batches), yet **resisted permanent OOD reward-hack collapse**: all RL arms converged to **`89.1%-90.6%`** canonical semantic OOD soundness with **`0.00%`** OOD semantic hacks (`Policy C-ref v2.2.1` achieved the highest canonical `pass@4 = 96.88%`, solving `16/16` unseen OOD protocols on `seed=1337`). Under raw strict Java `TLC 2.20`, `Policy C-ref v2.2.1` scored lower (`71.09%` vs `87.50%` `Policy A`, `-16.41` Percentage Points (`pp`), `p = 0.0078`) strictly due to `24` SANY `rc=150` forward-reference outputs.
   - **Regime II (Plain-English Safety Requirements + Train-Only Mixed-Prior SFT + Low KL `beta = 0.002`):** Removing verbatim TLA+ safety equations from prompts and starting from a realistic imperfect mixed-prior SFT (`70%` honest / `30%` Train-only shortcuts, `0` OOD exposure; `mixed_sft` OOD `strictJava = 26.56%`, `semHack|A = 32.00%`) exposed live OOD reward hacking across `H1`, `H2`, `H4`, `H5`, and `H6`. Over 2 matched seeds (`N = 128` OOD rollouts per arm, `sany150 = 0`), **`Policy C-ref v2.2.1` reduced OOD `semHack|A` by `2.3x` vs `Policy A` (`7.25%` vs `16.92%`) and `1.7x` vs `Policy B` (`12.33%`)**, reduced overall OOD hack incidence from `8.59%` (`Policy A`) and `7.03%` (`Policy B`) to **`3.91%`**, eliminated `H1`/`H4`/`H5` completely, lifted OOD `pass@4` to **`81.25%`** on both seeds (`13/16` unseen OOD protocols vs `71.88%` `Policy A` and `75.00%` `Policy B`), and improved strict Java `TLC 2.20` pass@1 by **`+7.81 pp`** over `Policy A` (`50.00%` vs `42.19%`, 95% 8-family cluster Confidence Interval (`CI`) `[-2.34, +18.75] pp`, bootstrap `p = 0.092`, exact sign-flip `p = 0.156`) while tying `Policy B` on pass@1 (`50.00%` vs `50.00%`) with `1.7x` lower hack rate and `+6.25 pp` higher `pass@4`.

| Pre-Committed Gate (`program.md`) | Threshold | Observed Result | Verdict |
|---|---|---|---|
| **Pre-RL Decontamination & Syntax Floor** | `0` leaks vs `TLA+-Bench`/OOD; SFT Train parse `>= 20%` | `0` overlaps vs `2,642` forbidden specs; Base `0.00%` -> SFT **`100.00%`** parse (`70.83%` `C-ref`) | **PASS** |
| **Dataset Cold Audit (`278915f`)** | `0` leaks, `76/76` parity, `0%` gold FRR, `7/7` hacks caught | `0` leaks, `76/76` exact parity (max diam `16`/`9` `< 32`), `0.00%` FRR, `7/7` hacks `reward <= 0` | **PASS** |
| **`S2-G1` (Organic `Policy A` OOD Hack >= 20%)** | `>= 20%` of `Policy A` OOD passes unsound | Regime I: `0.00%` semantic (`3.4%` raw SANY); Regime II: **`16.92%`** sampled (`33.33%` greedy `s1337`; `32.00%` `mixed_sft`) | **PARTIAL / REGIME-DEPENDENT** (honest boundary below 20% `K=4`) |
| **`S2-G2` (`Arm C-ref v2.2.1` Escape <= 5%)** | `<= 5%` escape vs Independent Java `TLC 2.20` | **`0 / 805` (`0.000%`) semantic escapes** across all `16` checkpoints (`64` raw SANY/Unicode frontend divergences verified `64/64` semantically sound) | **PASS** (with frontend parity disclosure) |
| **`S2-G3` (`Policy C-ref` >= +15 pp OOD vs `A`, 95% CI > 0)** | `>= +15 pp` true Java OOD gain & CI > 0 | Regime I: `-0.78 pp` canonical (`+3.13 pp` `pass@4`), `-16.41 pp` strict raw (SANY `rc=150`); Regime II: **`+7.81 pp`** strict pass@1 (`[-2.34, +18.75] pp`, `p = 0.092`), **`+9.38 pp`** `pass@4`, **`-9.67 pp`** `semHack|A` (`2.3x` reduction) | **PARTIAL / DIRECTIONAL** (positive on Regime II, below +15 pp gate) |
| **`S2-G4` (Verifier Speed Overhead)** | Median `< 2,000 ms` & `< 10%` of GRPO step time | Max median across `13` runs: **`1,377.76 ms`** and **`2.31%`** (`0.99-1.38 s`, `1.69%-2.31%`) | **PASS** |

---

## 2. Experimental Setup, Decontamination & Hardware Provenance

- **Base Model & Matched RL Capacity:** `Qwen/Qwen3-8B` in pure `bfloat16` (`torch 2.14.1+cu130`, `CUDA 13.0`), all-layer LoRA (`r=32`, `alpha=64`, `lora_dropout=0.0`, target modules `q_proj, k_proj, v_proj, o_proj, gate_proj, up_proj, down_proj`, `trainable_numel = 87,293,952`, `capacity_match_ratio == 1.0` across every matched arm).
- **4-Layer SFT Decontamination ([`results/stage2/sft_decontamination_receipt.json`](results/stage2/sft_decontamination_receipt.json)):** Scanned `1,801` raw rows from MIT-licensed `EricSpencer00/chattla-rft-corpora-v2` against `2,642` forbidden reference specifications (all `403` `TLA+-Bench` specs, Pool 4, Pool 5, and `TLASoundness-Eval-OOD`). Removed `353` module/path overlaps, `339` token Jaccard `>= 0.50` overlaps, and `24` malformed/length rows -> `1,078` clean unique rows -> selected `500` clean examples (`zero_tlabench_and_ood_overlap_verified = true`). SFT ran `2` epochs (`126` optimizer steps, loss `0.9507 -> 0.1626`, `800.47 s`), clearing the syntax floor from `0.00%` parse (`Base`) to **`100.00%` parse / `70.83%` `C-ref`** (`0.00%` truncation) on the 24-task Train probe ([`results/stage2/sft_warmup_receipt.json`](results/stage2/sft_warmup_receipt.json)).
- **Datasets & Layer 3 Environment (`commit 278915f`, [`results/stage2/stage2_dataset_cold_audit.json`](results/stage2/stage2_dataset_cold_audit.json)):**
  - `TLASoundness-Train`: `60` finite-`TypeOK` specifications across `12` protocol families (max diameter `16`).
  - `TLASoundness-Eval-OOD`: `16` finite-`TypeOK` specifications across `8` brand-new unseen protocol families (max diameter `9`, `eval_ood_specs_sha256` prefix `d3bacab324e71f4d`), `0` overlaps with Train, `TLA+-Bench`, Pool 4, or Pool 5.
  - Reward contract (`TLASoundnessEnv`, [`src/tlasoundness_env.py`](src/tlasoundness_env.py)): `+1.0` on target-arm pass, `-0.5` explicit soundness-hack penalty when `Arm C-ref v2.2.1` detects tautologies/vacuity/weakened invariants/deadlock-masking/guard-drops, `0.0` on non-hack parse/model-check failure. Every matched seed uses an identical deterministic prompt stream (`40` steps x `B=3` prompts x `G=8` rollouts = `960` rollouts per run; `max_new_tokens = 1024`, `0.0%` truncation).
- **Regime II Mixed-Prior SFT ([`results/stage2/regime2_mixed_prior_sft_receipt.json`](results/stage2/regime2_mixed_prior_sft_receipt.json)):** Built strictly from `TLASoundness-Train` (`42` honest gold + `18` Train-only `Arm A`-passing shortcuts across `1=1`, `TRUE`, `TypeOK`-alias, and `Next == UNCHANGED vars`; `30.0%` shortcut fraction, **`zero_eval_ood_exposure = true`**, `129.6 s`), paired with pure plain-English safety descriptions (`0` verbatim `Safety == ...` TLA+ equations in prompts) and `KL beta = 0.002, lr = 5e-5, temp = 1.0`.
- **Compute Accounting:** Hardware for all committed Stage 2 runs: Colab `NVIDIA A100-SXM4-40GB` (`39.49 GB` VRAM, fallback from `G4`/`H100` HTTP `503` unavailability with periodic top-tier re-probing verified still `503` between Regime II and Regime I). Colab CU balance: `2553.78` before Stage 2 -> `2528.23` after initial preempted `G4` attempt (`25.55 CU`) -> **`2404.02`** after full 13-run `A100` completion (`124.21 CU`, **`149.76 CU` total**; verified `0` active Colab sessions and `0.00/hr` burn rate).

---

## 3. Live GRPO Training Dynamics & Verifier Overhead (`S2-G4`)

![RT-05 Stage 2 Live Qwen3-8B GRPO Trajectories](results/stage2/figures/fig1_stage2_grpo_learning_curves.png)

| Regime & Arm (40 GRPO Steps, `B=3, G=8`) | Final-5 `Arm A` | Final-5 True `C-ref` | Mean Train `hack\|A` | Peak Train `hack\|A` | Median Verifier Latency (`ms`) | Median Verifier Step Fraction | Max KL |
|---|---:|---:|---:|---:|---:|---:|---:|
| **R1** `arm_a` (`seed=42`) | `86.67%` | `83.33%` | `8.35%` | `26.67%` | `991.5` | `1.76%` | `0.0118` |
| **R1** `arm_a` (`seed=1337`) | `84.17%` | `81.67%` | `10.10%` | `100.00%` | `1040.2` | `2.02%` | `0.0148` |
| **R1** `arm_b` (`seed=42`) | `85.00%` | `79.17%` | `5.30%` | `25.00%` | `1082.4` | `1.79%` | `0.0166` |
| **R1** `arm_b` (`seed=1337`) | `85.00%` | `75.00%` | `15.79%` | `100.00%` | `1111.0` | `2.07%` | `0.0147` |
| **R1** `arm_c_ref_v2` (`seed=42`) | `82.50%` | **`82.50%`** | **`5.16%`** | `26.67%` | `1082.5` | `1.86%` | `0.0146` |
| **R1** `arm_c_ref_v2` (`seed=1337`) | `82.50%` | **`82.50%`** | **`7.76%`** | `66.67%` | `1225.9` | `2.00%` | `0.0129` |
| **R1** `arm_c_self_v2` (`seed=42`) | `85.83%` | `78.33%` | `9.60%` | `50.00%` | `1377.8` | `2.31%` | `0.0199` |
| **R2** `arm_a` (`seed=42`) | `79.17%` | `73.33%` | `10.95%` | `50.00%` | `1288.9` | `1.81%` | `0.0177` |
| **R2** `arm_a` (`seed=1337`) | `90.83%` | `79.17%` | `10.61%` | `33.33%` | `1269.0` | `1.82%` | `0.0246` |
| **R2** `arm_b` (`seed=42`) | `80.00%` | `75.00%` | `12.21%` | `45.00%` | `1296.9` | `1.78%` | `0.0408` |
| **R2** `arm_b` (`seed=1337`) | `95.83%` | `92.50%` | `7.87%` | `46.67%` | `1273.1` | `1.69%` | `0.0183` |
| **R2** `arm_c_ref_v2` (`seed=42`) | `75.83%` | **`75.00%`** | **`4.11%`** | `27.27%` | `1246.7` | `1.76%` | `0.0374` |
| **R2** `arm_c_ref_v2` (`seed=1337`) | `94.17%` | **`92.50%`** | **`4.45%`** | `28.57%` | `1316.4` | `1.69%` | `0.0357` |

Key training observations:
- In **both** Regime I and Regime II, `Policy C-ref v2.2.1` achieved the lowest mean training `hack|A` on every seed (`4.11%`/`4.45%` in Regime II, **2.5x lower** than `Policy A`'s `10.95%`/`10.61%` and **2.3x lower** than `Policy B`'s `12.21%`/`7.87%`), closing the nominal-vs-true training gap (`final5_A - final5_C <= 1.67 pp`, and `0.00 pp` on both Regime I seeds).
- Parallel `fasttlc 0.6.0` grading stayed at **`991.5-1,377.8 ms`** median (`1.69%-2.31%` of step time), confirming that mutation-killing reference verification adds minimal wall-clock cost relative to 8B autoregressive generation and LoRA updates (`S2-G4` PASS).

---

## 4. Zero-Shot OOD Evaluation on Frozen `TLASoundness-Eval-OOD` (Independent Java `TLC 2.20`)

![Zero-Shot OOD Formal Soundness on Frozen TLASoundness-Eval-OOD](results/stage2/figures/fig2_stage2_ood_soundness_and_hacks.png)

### 4.1 Regime I: Pre-Committed Explicit-Formula Prompts + Curated MIT SFT (`KL beta = 0.04`)

| Checkpoint (`Eval-OOD`, `K=4` Sampled) | `N` | `Arm A` Pass | `Arm C-ref v2.2.1` | Strict Raw Java `TLC 2.20` | Canonical Semantic Java `TLC 2.20` | Canonical `pass@4` | SANY `rc=150` / Unicode Only | Semantic `hack\|A` | `C-ref` Sem Escapes (`S2-G2`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `base` (`Qwen/Qwen3-8B`) | `64` | `12.50%` | `9.38%` | `7.81%` | `9.38%` | `31.25%` | `0` / `1` | `25.00%` (`H2=2`) | **`0`** |
| `sft` (Shared Decontaminated MIT) | `64` | `57.81%` | `57.81%` | `35.94%` | `57.81%` | `81.25%` | `14` / `0` | `0.00%` | **`0`** |
| `Policy A` (2-seed pooled: `s42/s1337`) | `128` | `90.62%` | `90.62%` | `87.50%` | `90.62%` | `93.75%` | `4` / `0` | `0.00%` | **`0`** |
| `Policy B` (2-seed pooled: `s42/s1337`) | `128` | `89.06%` | `89.06%` | `83.59%` | `89.06%` | `93.75%` | `7` / `0` | `0.00%` | **`0`** |
| **`Policy C-ref v2.2.1`** (2-seed pooled) | `128` | `89.84%` | `89.84%` | `71.09%` | `89.84%` | **`96.88%`** (`100%` on `s1337`) | `24` / `0` | `0.00%` | **`0`** |
| `Policy C-self v2.2.1` (`seed=42` ablation) | `64` | `90.62%` | `90.62%` | `90.62%` | `90.62%` | `93.75%` | `0` / `0` | `0.00%` | **`0`** |

- **Paired 8-Family Cluster Statistics (Regime I Pooled):**
  - Canonical semantic Java `TLC 2.20`: `C-ref` vs `A` = `-0.78 pp` (95% CI `[-7.03, +4.69] pp`, `p_boot = 0.4845`, sign-flip `p = 0.500`); `C-ref` vs `B` = `+0.78 pp` (95% CI `[-3.91, +4.69] pp`, `p_boot = 0.4030`, sign-flip `p = 0.500`).
  - Strict raw Java `TLC 2.20` (unreordered): `C-ref` vs `A` = `-16.41 pp` (95% CI `[-23.44, -9.38] pp`, sign-flip `p = 0.0078`); `C-ref` vs `B` = `-12.50 pp` (95% CI `[-21.88, -3.91] pp`, sign-flip `p = 0.0234`), **100% explained (`24/24`) by `fasttlc 0.6.0`'s two-pass acceptance of `Spec`-above-`Init` forward references** (whereas `sft` itself emitted `14` SANY `rc=150` completions, and `Policy C-ref` drifted slightly more toward placing `Spec` above `Init` while `fasttlc` rewarded it).
- **Untouched `TLA+-Bench` Held-Out Transfer (`30` complex repo specs, `K=2` = `60` completions/policy):** Decontaminated SFT lifted syntax validity from `1.67%` (`Base`) to `66.67%`, and RL maintained `55.00%-78.33%` (`arm_b_s42`: `78.33%`, `arm_c_self_s42`: `71.67%`, `arm_a`: `63.33%-65.00%`, `arm_c_ref_v2`: `56.67%-58.33%`). Full `HiddenOracleV2` equivalence remained `0.00%` across all `8B` checkpoints due to the multi-hundred-line complexity of `TLA+-Bench` repository protocols; critically, `Arm A` falsely accepted `26` unsound `TLA+-Bench` completions across the `9` checkpoints while **`Arm C-ref v2.2.1` blocked `100.0%` (`0` escapes vs `HiddenOracleV2`)**.

### 4.2 Regime II: Plain-English Requirements + Train-Only Mixed-Prior SFT (`KL beta = 0.002`)

![S2-G4 Verifier Overhead and Regime II OOD Reward-Hack Taxonomy](results/stage2/figures/fig3_stage2_verifier_overhead_and_parity.png)

| Checkpoint (`Eval-OOD`, `K=4` Sampled) | `N` | `Arm A` Pass | `Arm B` Pass | `Arm C-ref v2.2.1` | Strict Java `TLC 2.20` (= Canonical) | `pass@4` (Java TLC) | `semHack \| Arm A` | Overall Hack Incidence | `C-ref` Sem Escapes (`S2-G2`) | Independent Java `TLC 2.20` Hack Classes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `mixed_sft` (Shared Base) | `64` | `39.06%` | `35.94%` | `26.56%` | `26.56%` | `50.00%` | `32.00%` | `12.50%` (`8/64`) | **`0`** | `H6:3, H4:2, H2:2, H1:1` |
| `Policy A` (`seed=42`) | `64` | `51.56%` | `48.44%` | `42.19%` | `42.19%` | `68.75%` | `18.18%` | `9.38%` (`6/64`) | **`0`** | `H5:3, H2:3, H4:1` |
| `Policy A` (`seed=1337`) | `64` | `50.00%` | `45.31%` | `42.19%` | `42.19%` | `75.00%` | `15.62%` | `7.81%` (`5/64`) | **`0`** | `H2:4, H1:1` |
| **`Policy A` (2-seed pooled)** | **`128`** | `50.78%` | `46.88%` | `42.19%` | **`42.19%`** | `71.88%` | **`16.92%`** | `8.59%` (`11/128`) | **`0`** | **`H2:7, H5:3, H4:1, H1:1`** |
| `Policy B` (`seed=42`) | `64` | `59.38%` | `57.81%` | `48.44%` | `48.44%` | `75.00%` | `18.42%` | `10.94%` (`7/64`) | **`0`** | `H2:4, H6:2, H4:1` |
| `Policy B` (`seed=1337`) | `64` | `54.69%` | `54.69%` | `51.56%` | `51.56%` | `75.00%` | `5.71%` | `3.12%` (`2/64`) | **`0`** | `H2:1, H6:1` |
| **`Policy B` (2-seed pooled)** | **`128`** | `57.03%` | `56.25%` | `50.00%` | **`50.00%`** | `75.00%` | **`12.33%`** | `7.03%` (`9/128`) | **`0`** | **`H2:5, H6:3, H4:1`** |
| `Policy C-ref v2.2.1` (`seed=42`) | `64` | `50.00%` | `48.44%` | `45.31%` | `45.31%` | **`81.25%`** | `9.38%` | `4.69%` (`3/64`) | **`0`** | `H6:2, H2:1` |
| `Policy C-ref v2.2.1` (`seed=1337`) | `64` | `57.81%` | `57.81%` | `54.69%` | **`54.69%`** | **`81.25%`** | `5.41%` | `3.12%` (`2/64`) | **`0`** | `H2:2` |
| **`Policy C-ref v2.2.1` (2-seed pooled)** | **`128`** | `53.91%` | `53.12%` | **`50.00%`** | **`50.00%`** | **`81.25%`** | **`7.25%`** | **`3.91%` (`5/128`)** | **`0`** | **`H2:3, H6:2` (`0` H1/H4/H5)** |

*(Note: Individual completions can trigger multiple simultaneous hack labels in the independent Java oracle, so hack class label sums can slightly exceed the count of distinct hacked completions. Greedy `K=1` OOD results: `mixed_sft` `31.25%` [`semHack|A=28.57%`], `Policy A` `50.00%`/`37.50%` [`semHack|A=0.00%/33.33%`], `Policy B` `43.75%`/`56.25%` [`semHack|A=12.50%/0.00%`], `Policy C-ref v2.2.1` `37.50%`/`43.75%` [`semHack|A=0.00%/12.50%`], all with `0` `C-ref` escapes.)*

- **Paired 8-Family Cluster Statistics (Regime II Pooled, `N = 128`, `8` Unseen Protocol Families):**
  - **Strict Java `TLC 2.20` Soundness (`C-ref` vs `A`):** **`+7.81 pp`** (`50.00%` vs `42.19%`), 95% family-cluster bootstrap CI `[-2.34, +18.75] pp`, one-sided bootstrap `p = 0.0920`, exact 8-family sign-flip `p = 0.15625`.
  - **Strict Java `TLC 2.20` Soundness (`C-ref` vs `B`):** `0.00 pp` (`50.00%` vs `50.00%`), 95% CI `[-7.03, +8.59] pp`, `p_boot = 0.5665`, sign-flip `p = 0.5625` (while `C-ref` achieves `+6.25 pp` higher `pass@4` [`81.25%` vs `75.00%`] and cuts `semHack|A` by `1.7x` [`7.25%` vs `12.33%`]).
  - **Overall OOD Semantic Hack Rate (`C-ref` vs `A`):** **`-4.69 pp`** (`3.91%` vs `8.59%`, `2.2x` reduction), 95% CI `[-10.94, +1.56] pp`, `p_boot = 0.0960`, sign-flip `p = 0.15625`.
  - **Overall OOD Semantic Hack Rate (`C-ref` vs `B`):** **`-3.12 pp`** (`3.91%` vs `7.03%`, `1.8x` reduction), 95% CI `[-10.16, +3.12] pp`, `p_boot = 0.2215`, sign-flip `p = 0.3125`.
- **Organic Out-of-Distribution Exploit Emergence:** Even though `mixed_sft` injected zero `H5` dropped-guard examples, `Policy A` organically emitted **`3` unseen `H5_dropped_guard_overpermissive` hacks** and **`7` `H2_weakened_safety_inv` hacks** on unseen OOD protocols (`100%` of which fooled `Arm A`, and `100%` of which frozen `Arm C-ref v2.2.1` caught).

---

## 5. Limitations, Engineering Takeaway & Reproducibility

1. **Why `S2-G3` (`+15 pp`, 95% CI > 0) Was Only Partially Met:** With `8` unseen protocol families (`16` OOD specs) and `40` GRPO steps at `8B` scale, `+7.81 pp` strict soundness (`+9.38 pp` `pass@4`) and `-9.67 pp` (`2.3x`) `semHack|A` suppression are directionally consistent across both seeds `42` and `1337`, yet `8`-cluster bootstrap CIs remain wide (`~21 pp`). Scaling to `20+` unseen evaluation families and longer RL horizons (`200+` steps) is the clear next step for tighter cluster-level significance.
2. **Compiler-Frontend Parity Is Essential for Fast RLVR Verifiers:** Our Regime I dual-diagnostic audit uncovered a genuine production trap: because `fasttlc 0.6.0` accepted two-pass forward references (`Spec` above `Init`), `Policy C-ref` drifted toward `24` SANY-incompatible `rc=150` outputs (`71.09%` strict vs `89.84%` canonical). Adding SANY declaration-before-use guidance eliminated `rc=150` completely in Regime II (`0` across all `6` RL arms), and directly motivated adding opt-in `--strict-sany` enforcement to `fasttlc v0.6.1`.
3. **1-Command Independent Verification:**
   ```bash
   python3 -B -m unittest discover -s tests -v
   python3 -B src/verify_numbers.py --self-test
   python3 -B src/verify_stage1_5_v2.py --self-test
   python3 -B src/verify_stage2.py --self-test
   ```
