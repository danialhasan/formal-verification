# GPU-Accelerated Bit-Packed TLA+ BFS (`probe/gpu-bfs/`)

Triton CUDA hardware-ceiling probe for finite-domain TLA+ state-space exploration, validated live on Google Colab NVIDIA CUDA hardware (`results_cuda.json`).

## Kernels

1. **`gol_bfs_kernel`** — Parallel bit-packed Conway's Game of Life transition + atomic bitmap BFS closure check (`tl.atomic_or` + block-level `tl.sum` reductions).
   - **`GameOfLife` N=4** (16-bit state): exact TLC oracle parity (`131,072` generated / `65,536` distinct / depth `1` / `158` fixed points).
   - **`GameOfLife` N=5** (25-bit state): `67,108,864` generated / `33,554,432` distinct / depth `1` / `725` fixed points.
2. **`lattice_bfs_cas_kernel`** — General 64-bit packed BFS frontier expansion using a lock-free GPU open-addressing `splitmix64` hash table (`tl.atomic_cas`) and single-atomic-per-block frontier compaction (`tl.sum` + `tl.cumsum` + `tl.atomic_add`).
   - Spreads inactive-lane dummy sentinel slots across 256 tail entries (`table_size .. table_size + 255`, initialized to `-3`) so masked threads never serialize on a single address.
   - Uses a dynamic block-early-exit `while` probe loop (exiting as soon as all active lanes in the block resolve their `tl.atomic_cas`) plus explicit overflow detection (`counters[2] == 0` assertion).

## Verified Live NVIDIA Tesla T4 Results (`results_cuda.json`)

Hardware: **NVIDIA Tesla T4** (`14.56 GB`, SM 7.5, 40 SMs), CUDA `13.0`, PyTorch `2.14.1+cu130`, Triton `3.8.0`.

| Benchmark | Generated | Distinct | Depth | Median Time | Generated / s | Distinct / s | Notes |
|---|---:|---:|---:|---:|---:|---:|---|
| `GameOfLife` N=4 (16-bit GPU) | 131,072 | 65,536 | 1 | **0.066 ms** | **1,995.34M/s** | 997.67M/s | `fixed_points=158` (exact TLC parity) |
| `GameOfLife` N=5 (25-bit GPU) | 67,108,864 | 33,554,432 | 1 | **6.156 ms** | **10,901.42M/s** | 5,450.71M/s | `fixed_points=725`, `5.45B transitions/s` |
| Packed `u64` 4-lane CAS (`12^4`) | 76,033 | 20,736 | 45 | 5.621 ms | 13.53M/s | 3.69M/s | `max_frontier=1,156`, launch-latency bound |
| Packed `u64` 6-lane CAS (`12^6`) | 16,422,913 | 2,985,984 | 67 | **37.802 ms** | **434.44M/s** | 78.99M/s | `table_cap=8,388,608`, `max_frontier=137,292` |
| Packed `u64` 7-lane CAS (`12^7`) | 229,920,769 | 35,831,808 | 78 | **292.589 ms** | **785.81M/s** | 122.46M/s | `table_cap=134,217,728` (1.07 GB), `max_frontier=1,528,688` |

## Triton 3.8 CUDA Bugs Caught & Fixed Live

Running `gpu_bfs_tla.py` on live Triton `3.8.0` / CUDA `13.0` caught and resolved:
1. **`tl.constexpr` reassignment inside `tl.static_range`:** Annotating `shift: tl.constexpr = lane * 4` and `clear_mask: tl.constexpr = ...` inside an unrolled `for lane in tl.static_range(LANES)` raised `ValueError('shift is already defined. constexpr cannot be reassigned.')`. Fixed by using plain Python compile-time ints (`shift = lane * 4`) and replacing nibble mask+or with exact `state + (1 << shift)` (`int64`).
2. **64-bit `tl.atomic_cas` operand dtypes & unsigned splitmix64 literals:** Materialized `empty_v`/`never_v` explicitly as `tl.int64` tensors matching `hash_table_ptr` (`*i64`) and bitcast signed two's-complement `int64` splitmix64 constants to `tl.uint64` to prevent >`2^63-1` lowering overflow.
3. **Probe-loop unrolling & sentinel contention:** Replaced unrolled 64-step `tl.static_range(MAX_PROBE)` (which caused inactive threads to repeatedly hammer one sentinel slot) with an early-exit `while` loop targeting 256 spread dummy sentinels.

## Usage

```bash
# Local CPU exact verification (macOS / Linux, no GPU required)
python3 probe/gpu-bfs/gpu_bfs_tla.py --cpu-verify

# Full NVIDIA CUDA GPU suite with structured JSON receipt
python3 probe/gpu-bfs/gpu_bfs_tla.py --gpu --json-out probe/gpu-bfs/results_cuda.json
```
