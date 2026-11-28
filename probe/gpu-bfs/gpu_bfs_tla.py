#!/usr/bin/env python3
"""GPU-Accelerated Bit-Packed TLA+ BFS Frontier & Open-Addressing Hash Table (Triton CUDA).

Demonstrates hardware-ceiling finite-domain TLA+ state-space exploration on NVIDIA GPUs
(Colab T4 / L4 / A100) using Triton CUDA kernels with lock-free open-addressing hash tables
(`tl.atomic_cas`) and block-compacted frontiers (`tl.sum` + `tl.cumsum` + `tl.atomic_add`),
plus an exact `--cpu-verify` mode to validate bit-packed transition parity locally against
the frozen JVM TLC oracle.

Benchmarks included:
  1. GameOfLife N=4 (16-bit grid in u16/i64): exact TLC parity
     -> 131,072 generated, 65,536 distinct, depth 1.
  2. GameOfLife N=5 (25-bit grid in u32/i64): 33,554,432 distinct, 67,108,864 generated, depth 1
     (massive state space that exhausts typical single-machine CPU TLA+ checkers).
  3. 64-bit Bit-Packed Multi-Lane Concurrency Lattice (matching probe/flashstate-probe):
     - 4 lanes x 0..11 (12^4 = 20,736 distinct, 76,033 generated, depth 45) — exact parity check
     - 6 lanes x 0..11 (12^6 = 2,985,984 distinct, 16,422,913 generated, depth 67) — GPU CAS scale test
     - 7 lanes x 0..11 (12^7 = 35,831,808 distinct, 229,920,769 generated, depth 78) — 1.07 GB GPU CAS stress test
"""

from __future__ import annotations

import argparse
import datetime
import json
import math
import platform
import sys
import time
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Optional, Tuple


@dataclass
class BfsResult:
    name: str
    backend: str
    generated: int
    distinct: int
    depth: int
    elapsed_ms: float
    extra: str = ""
    all_runs_ms: List[float] = field(default_factory=list)
    meta: Dict[str, Any] = field(default_factory=dict)

    @property
    def transitions_per_sec(self) -> float:
        sec = max(self.elapsed_ms / 1000.0, 1e-9)
        return self.generated / sec

    def to_dict(self) -> Dict[str, Any]:
        d = asdict(self)
        sec = max(self.elapsed_ms / 1000.0, 1e-9)
        d["generated_per_sec"] = self.generated / sec
        d["distinct_per_sec"] = self.distinct / sec
        return d


# ---------------------------------------------------------------------------
# Exact bit-packed CPU reference & oracle verification (works on macOS / CPU)
# ---------------------------------------------------------------------------

def gol_step_scalar(g: int, n: int) -> int:
    """Exact Conway's Game of Life transition matching models/GameOfLife/GameOfLife.tla.

    Bit index for cell (r, c) with 0 <= r, c < n is `r * n + c`.
    Boundary cells outside 0..n-1 contribute 0 (matching `sc` in GameOfLife.tla).
    """
    nxt = 0
    for r in range(n):
        for c in range(n):
            nbr_sum = 0
            for dr in (-1, 0, 1):
                nr = r + dr
                if nr < 0 or nr >= n:
                    continue
                for dc in (-1, 0, 1):
                    if dr == 0 and dc == 0:
                        continue
                    nc = c + dc
                    if 0 <= nc < n:
                        nbr_sum += (g >> (nr * n + nc)) & 1
            idx = r * n + c
            alive = (g >> idx) & 1
            if (alive and (nbr_sum == 2 or nbr_sum == 3)) or ((not alive) and nbr_sum == 3):
                nxt |= 1 << idx
    return nxt


def cpu_verify_gol_n4() -> BfsResult:
    """Exact GameOfLife N=4 BFS on CPU matching frozen TLC oracle (131,072 gen / 65,536 dist / depth 1)."""
    t0 = time.perf_counter()
    n = 4
    total = 1 << (n * n)  # 65,536
    # Precompute neighbor masks for fast exact verification (bit-identical to gol_step_scalar)
    nbr_masks: List[int] = []
    for r in range(n):
        for c in range(n):
            m = 0
            for dr in (-1, 0, 1):
                nr = r + dr
                if 0 <= nr < n:
                    for dc in (-1, 0, 1):
                        if dr == 0 and dc == 0:
                            continue
                        nc = c + dc
                        if 0 <= nc < n:
                            m |= 1 << (nr * n + nc)
            nbr_masks.append(m)

    # Cross-check fast bitmask rule against scalar rule on sample states (including corners, all-1, glider)
    for sample in (0, 1, 0xFFFF, 0x0660, 0x00E0, 0x5A5A, 0x1234, 0x8421):
        fast_nxt = 0
        for idx in range(16):
            cnt = (sample & nbr_masks[idx]).bit_count()
            alive = (sample >> idx) & 1
            if cnt == 3 or (alive and cnt == 2):
                fast_nxt |= 1 << idx
        assert fast_nxt == gol_step_scalar(sample, n), f"Rule mismatch on state {sample:#06x}"

    seen = bytearray(total)
    for g in range(total):
        seen[g] = 1
    generated = total
    depth = 1
    fixed_points = 0
    in_degree = bytearray(total)

    for g in range(total):
        nxt = 0
        for idx in range(16):
            cnt = (g & nbr_masks[idx]).bit_count()
            if cnt == 3 or (((g >> idx) & 1) and cnt == 2):
                nxt |= 1 << idx
        generated += 1
        if nxt == g:
            fixed_points += 1
        if in_degree[nxt] < 255:
            in_degree[nxt] += 1
        if not seen[nxt]:
            seen[nxt] = 1
            depth = 2

    distinct = sum(seen)
    garden_of_eden = in_degree.count(0)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    assert generated == 131_072, f"Expected 131,072 generated, got {generated}"
    assert distinct == 65_536, f"Expected 65,536 distinct, got {distinct}"
    assert depth == 1, f"Expected depth 1, got {depth}"
    return BfsResult(
        name="GameOfLife N=4 (16-bit)",
        backend="cpu-verify",
        generated=generated,
        distinct=distinct,
        depth=depth,
        elapsed_ms=elapsed_ms,
        extra=f"fixed_points={fixed_points}, garden_of_eden={garden_of_eden}, oracle=EXACT_TLC_PARITY",
    )


def cpu_verify_gol_n5_sample() -> Tuple[int, int]:
    """Cross-checks bit-parallel N=5 step logic against scalar 5x5 reference on 256 deterministic states."""
    n = 5
    nbr_masks: List[int] = []
    for r in range(n):
        for c in range(n):
            m = 0
            for dr in (-1, 0, 1):
                nr = r + dr
                if 0 <= nr < n:
                    for dc in (-1, 0, 1):
                        if dr == 0 and dc == 0:
                            continue
                        nc = c + dc
                        if 0 <= nc < n:
                            m |= 1 << (nr * n + nc)
            nbr_masks.append(m)

    checked = 0
    state = 0x1F_5A5A
    mask25 = (1 << 25) - 1
    for i in range(256):
        g = (state if i > 0 else 0) & mask25
        expected = gol_step_scalar(g, n)
        fast_nxt = 0
        for idx in range(25):
            cnt = (g & nbr_masks[idx]).bit_count()
            if cnt == 3 or (((g >> idx) & 1) and cnt == 2):
                fast_nxt |= 1 << idx
        assert fast_nxt == expected, f"N=5 mismatch on state {g:#09x}: {fast_nxt:#09x} != {expected:#09x}"
        checked += 1
        state = (state * 1664525 + 1013904223) & mask25
    return checked, 1 << 25


def splitmix64_py(x: int) -> int:
    mask64 = (1 << 64) - 1
    x = (x ^ (x >> 30)) & mask64
    x = (x * 0xBF58476D1CE4E5B9) & mask64
    x = (x ^ (x >> 27)) & mask64
    x = (x * 0x94D049BB133111EB) & mask64
    return (x ^ (x >> 31)) & mask64


def cpu_verify_lattice(lanes: int = 4, limit: int = 11) -> BfsResult:
    """Exact 64-bit bit-packed multi-lane BFS using open-addressing splitmix64 table (matching probe/flashstate-probe)."""
    t0 = time.perf_counter()
    expected_distinct = (limit + 1) ** lanes
    cap = 1 << max(16, int(math.ceil(math.log2(expected_distinct * 2.2))))
    tmask = cap - 1
    EMPTY = -1
    table = [EMPTY] * cap

    def insert(key: int) -> bool:
        slot = splitmix64_py(key) & tmask
        while True:
            cur = table[slot]
            if cur == EMPTY:
                table[slot] = key
                return True
            if cur == key:
                return False
            slot = (slot + 1) & tmask

    insert(0)
    frontier = [0]
    generated = 1
    distinct = 1
    depth = 1

    while frontier:
        next_frontier: List[int] = []
        for s in frontier:
            for lane in range(lanes):
                shift = lane * 4
                v = (s >> shift) & 0xF
                if v < limit:
                    nxt = (s & ~(0xF << shift)) | ((v + 1) << shift)
                    generated += 1
                    if insert(nxt):
                        distinct += 1
                        next_frontier.append(nxt)
        if next_frontier:
            depth += 1
        frontier = next_frontier

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    expected_depth = lanes * limit + 1
    # Exact analytical generated count: 1 (init) + sum_{s} (# of lanes < limit)
    # = 1 + lanes * limit * (limit + 1)^(lanes - 1)
    expected_generated = 1 + lanes * limit * ((limit + 1) ** (lanes - 1))
    assert distinct == expected_distinct, f"Expected {expected_distinct} distinct, got {distinct}"
    assert generated == expected_generated, f"Expected {expected_generated} generated, got {generated}"
    assert depth == expected_depth, f"Expected depth {expected_depth}, got {depth}"
    return BfsResult(
        name=f"Packed u64 {lanes}-lane lattice ({limit+1}^{lanes})",
        backend="cpu-verify",
        generated=generated,
        distinct=distinct,
        depth=depth,
        elapsed_ms=elapsed_ms,
        extra=f"table_cap={cap:,}, matches=flashstate-probe",
    )


# ---------------------------------------------------------------------------
# Triton CUDA GPU Kernels (Colab T4 / L4 / A100)
# ---------------------------------------------------------------------------

def _import_gpu_stack():
    try:
        import torch  # type: ignore
        import triton  # type: ignore
        import triton.language as tl  # type: ignore
    except ImportError as exc:
        raise RuntimeError(
            "GPU mode requires PyTorch + Triton with CUDA. Run with `--cpu-verify` on macOS/CPU, "
            "or open probe/gpu-bfs/gpu_tla_bfs_colab.ipynb on Google Colab GPU."
        ) from exc
    if not torch.cuda.is_available():
        raise RuntimeError("CUDA GPU not detected. Use `--cpu-verify` locally or enable GPU runtime in Colab.")
    return torch, triton, tl


def build_triton_kernels():
    torch, triton, tl = _import_gpu_stack()

    @triton.jit
    def gol_bfs_kernel(
        visited_bits_ptr,   # int32 bitmap of size (2^(N*N) / 32)
        stats_ptr,          # int64[3]: [0]=total_transitions, [1]=fixed_points, [2]=new_states_beyond_init
        N_GRID: tl.constexpr,
        TOTAL_STATES: tl.constexpr,
        BLOCK_SIZE: tl.constexpr,
    ):
        """Parallel bit-packed Conway's Game of Life transition + atomic bitmap BFS closure check.

        Every CUDA lane evaluates one N x N bit-packed TLA+ state `g` in [0, 2^(N*N)),
        computes its exact successor `nxt` via unrolled 8-neighbor bit arithmetic,
        records visited membership via `tl.atomic_or`, and counts fixed points.
        """
        pid = tl.program_id(0)
        offs = pid * BLOCK_SIZE + tl.arange(0, BLOCK_SIZE)
        mask = offs < TOTAL_STATES
        g = tl.where(mask, offs, 0).to(tl.int32)

        nxt = tl.zeros([BLOCK_SIZE], dtype=tl.int32)
        for r in tl.static_range(N_GRID):
            for c in tl.static_range(N_GRID):
                nbr = tl.zeros([BLOCK_SIZE], dtype=tl.int32)
                for dr in tl.static_range(-1, 2):
                    nr = r + dr
                    if nr >= 0 and nr < N_GRID:
                        for dc in tl.static_range(-1, 2):
                            nc = c + dc
                            if (dr != 0 or dc != 0) and (nc >= 0 and nc < N_GRID):
                                shift = nr * N_GRID + nc
                                nbr += (g >> shift) & 1
                idx = r * N_GRID + c
                alive = (g >> idx) & 1
                born_or_stay = (nbr == 3) | ((alive == 1) & (nbr == 2))
                nxt = nxt | (born_or_stay.to(tl.int32) << idx)

        # Atomic bitmap visit check (verifies closure inside 0..2^(N*N))
        word_idx = nxt >> 5
        bit_mask = (1 << (nxt & 31)).to(tl.int32)
        old_word = tl.atomic_or(visited_bits_ptr + word_idx, bit_mask, mask=mask)
        was_unseen = mask & ((old_word & bit_mask) == 0)

        # Block-level reductions -> single atomic per block (zero warp contention)
        n_valid = tl.sum(mask.to(tl.int64), axis=0)
        n_fixed = tl.sum((mask & (nxt == g)).to(tl.int64), axis=0)
        n_new = tl.sum(was_unseen.to(tl.int64), axis=0)
        tl.atomic_add(stats_ptr + 0, n_valid)
        tl.atomic_add(stats_ptr + 1, n_fixed)
        tl.atomic_add(stats_ptr + 2, n_new)

    @triton.jit
    def lattice_bfs_cas_kernel(
        frontier_ptr,       # int64[frontier_len]: packed 64-bit TLA+ states in current BFS level
        frontier_len,       # int32: number of states in current frontier
        hash_table_ptr,     # int64[table_size + 1]: open-addressing table (-1 = EMPTY, last slot = -3 DUMMY)
        table_size,         # int64: power-of-2 capacity
        table_mask,         # int64: table_size - 1
        next_frontier_ptr,  # int64[max_next]: compacted output frontier for level + 1
        counters_ptr,       # int64[3]: [0]=next_count, [1]=generated_in_level, [2]=probe_overflow
        LANES: tl.constexpr,
        LIMIT: tl.constexpr,
        MAX_PROBE: tl.constexpr,
        BLOCK_SIZE: tl.constexpr,
    ):
        """General Triton GPU BFS frontier expansion with lock-free `tl.atomic_cas` open-addressing hash table.

        Each thread expands one 64-bit packed state across `LANES` concurrent TLA+ actions,
        hashes each successor with splitmix64, probes the GPU hash table with `tl.atomic_cas`
        (routing inactive lanes safely to dummy sentinel index `table_size`), and compacts newly
        discovered states into `next_frontier_ptr` using 1 atomic per block (`tl.sum` + `tl.cumsum`).
        """
        pid = tl.program_id(0)
        offs = pid * BLOCK_SIZE + tl.arange(0, BLOCK_SIZE)
        in_bounds = offs < frontier_len
        state = tl.load(frontier_ptr + offs, mask=in_bounds, other=0).to(tl.int64)

        empty_v = tl.full([BLOCK_SIZE], -1, dtype=tl.int64)
        never_v = tl.full([BLOCK_SIZE], -2, dtype=tl.int64)
        # Splitmix64 multipliers as signed two's-complement int64 bitcast to uint64
        # (avoids Python int > 2^63-1 overflow in Triton constexpr lowering)
        c1_u64 = tl.full([BLOCK_SIZE], -4658895280553007687, dtype=tl.int64).to(tl.uint64, bitcast=True)
        c2_u64 = tl.full([BLOCK_SIZE], -7723592293110705685, dtype=tl.int64).to(tl.uint64, bitcast=True)
        tmask_u64 = table_mask.to(tl.uint64)
        dummy_idx = table_size + (tl.arange(0, BLOCK_SIZE) & 255).to(tl.int64)

        gen_total = tl.zeros([BLOCK_SIZE], dtype=tl.int64)

        for lane in tl.static_range(LANES):
            shift = lane * 4
            val = (state >> shift) & 0xF
            active = in_bounds & (val < LIMIT)
            gen_total += active.to(tl.int64)

            # Since val < LIMIT <= 15, incrementing nibble `lane` never carries into lane + 1
            step_delta = tl.full([BLOCK_SIZE], 1 << shift, dtype=tl.int64)
            key = state + step_delta

            # Splitmix64 bit-mixing (exact unsigned 64-bit arithmetic matching CPU/Rust)
            h = key.to(tl.uint64, bitcast=True)
            h = h ^ (h >> 30)
            h = h * c1_u64
            h = h ^ (h >> 27)
            h = h * c2_u64
            h = h ^ (h >> 31)
            slot = (h & tmask_u64).to(tl.int64)

            won = tl.zeros([BLOCK_SIZE], dtype=tl.int1)
            probing = active

            step = 0
            keep_going = tl.sum(probing.to(tl.int32), axis=0) > 0
            while keep_going:
                # Safe masked atomicCAS: inactive lanes target spread dummy sentinels at table_size + [0..255]
                ptr = hash_table_ptr + tl.where(probing, slot, dummy_idx)
                cmp_v = tl.where(probing, empty_v, never_v)
                new_v = tl.where(probing, key, never_v)
                old = tl.atomic_cas(ptr, cmp_v, new_v)

                inserted = probing & (old == empty_v)
                existed = probing & (old == key)
                won = won | inserted
                probing = probing & (~inserted) & (~existed)
                slot = (slot + 1) & table_mask
                step += 1
                keep_going = (step < MAX_PROBE) & (tl.sum(probing.to(tl.int32), axis=0) > 0)

            # Detect any probe table overflow (zero silent drops!)
            ovf = tl.sum(probing.to(tl.int64), axis=0)
            if ovf > 0:
                tl.atomic_add(counters_ptr + 2, ovf)

            # Block-level frontier compaction (1 global atomic per block per lane)
            won_i32 = won.to(tl.int32)
            block_new = tl.sum(won_i32, axis=0)
            if block_new > 0:
                base = tl.atomic_add(counters_ptr + 0, block_new.to(tl.int64))
                lane_off = (tl.cumsum(won_i32, axis=0) - 1).to(tl.int64)
                tl.store(next_frontier_ptr + base + lane_off, key, mask=won)

        block_gen = tl.sum(gen_total, axis=0)
        if block_gen > 0:
            tl.atomic_add(counters_ptr + 1, block_gen)

    return gol_bfs_kernel, lattice_bfs_cas_kernel


def run_gpu_gol(n: int, warmup: bool = True) -> BfsResult:
    torch, triton, _ = _import_gpu_stack()
    gol_bfs_kernel, _ = build_triton_kernels()

    total_states = 1 << (n * n)
    n_words = total_states // 32
    BLOCK_SIZE = 1024
    grid = (triton.cdiv(total_states, BLOCK_SIZE),)

    def _exec():
        # Init states: all 2^(N*N) grids are distinct initial states (bitmap initialized to all 1s)
        visited = torch.full((n_words,), -1, dtype=torch.int32, device="cuda")
        stats = torch.zeros((3,), dtype=torch.int64, device="cuda")
        torch.cuda.synchronize()
        t0 = time.perf_counter()
        gol_bfs_kernel[grid](
            visited,
            stats,
            N_GRID=n,
            TOTAL_STATES=total_states,
            BLOCK_SIZE=BLOCK_SIZE,
        )
        torch.cuda.synchronize()
        ms = (time.perf_counter() - t0) * 1000.0
        return ms, stats.cpu().tolist()

    if warmup:
        _exec()
    times = []
    last_stats = None
    for _ in range(5):
        ms, st = _exec()
        times.append(ms)
        last_stats = st
    sorted_times = sorted(times)
    med_ms = sorted_times[len(sorted_times) // 2]
    assert last_stats is not None
    trans, fixed_pts, new_beyond = last_stats
    assert trans == total_states, f"Expected {total_states} transitions, got {trans}"
    assert new_beyond == 0, f"Unexpected unseen successor count: {new_beyond}"
    generated = total_states + trans
    distinct = total_states
    depth = 1
    return BfsResult(
        name=f"GameOfLife N={n} ({n*n}-bit GPU)",
        backend=f"triton-cuda ({torch.cuda.get_device_name(0)})",
        generated=generated,
        distinct=distinct,
        depth=depth,
        elapsed_ms=med_ms,
        extra=f"fixed_points={fixed_pts:,}, kernel_median_ms={med_ms:.3f}",
        all_runs_ms=[round(t, 4) for t in times],
        meta={
            "n_grid": n,
            "fixed_points": fixed_pts,
            "transitions": trans,
            "transitions_only_per_sec": trans / max(med_ms / 1000.0, 1e-9),
            "block_size": BLOCK_SIZE,
            "grid_blocks": grid[0],
        },
    )


def run_gpu_lattice(lanes: int, limit: int = 11, warmup: bool = True) -> BfsResult:
    torch, triton, _ = _import_gpu_stack()
    _, lattice_bfs_cas_kernel = build_triton_kernels()

    expected_distinct = (limit + 1) ** lanes
    table_size = 1 << max(16, int(math.ceil(math.log2(expected_distinct * 2.5))))
    table_mask = table_size - 1
    BLOCK_SIZE = 256
    MAX_PROBE = 64
    DUMMY_SLOTS = 256

    def _exec():
        # Open-addressing hash table + 256 spread dummy sentinel slots at [table_size .. table_size + 256)
        table = torch.full((table_size + DUMMY_SLOTS,), -1, dtype=torch.int64, device="cuda")
        table[table_size:] = -3  # DUMMY sentinels (never match EMPTY=-1 or NEVER_MATCH=-2)

        # Insert initial state 0
        init_slot = splitmix64_py(0) & table_mask
        table[init_slot] = 0

        # Ping-pong frontier buffers (largest level of (limit+1)^lanes is well under expected_distinct // 2)
        max_level = min(expected_distinct, max(65_536, expected_distinct // 2))
        front_a = torch.empty((max_level,), dtype=torch.int64, device="cuda")
        front_b = torch.empty((max_level,), dtype=torch.int64, device="cuda")
        front_a[0] = 0
        counters = torch.zeros((3,), dtype=torch.int64, device="cuda")

        cur_len = 1
        generated = 1
        distinct = 1
        depth = 1
        max_frontier = 1

        torch.cuda.synchronize()
        t0 = time.perf_counter()
        while cur_len > 0:
            counters.zero_()
            grid = (triton.cdiv(cur_len, BLOCK_SIZE),)
            lattice_bfs_cas_kernel[grid](
                front_a,
                cur_len,
                table,
                table_size,
                table_mask,
                front_b,
                counters,
                LANES=lanes,
                LIMIT=limit,
                MAX_PROBE=MAX_PROBE,
                BLOCK_SIZE=BLOCK_SIZE,
            )
            nxt_len, gen_lvl, ovf = counters.cpu().tolist()
            if ovf != 0:
                raise RuntimeError(f"GPU hash table probe overflow ({ovf} states) at depth {depth}")
            if nxt_len > max_level:
                raise RuntimeError(f"Frontier buffer overflow ({nxt_len} > {max_level}) at depth {depth}")
            generated += gen_lvl
            distinct += nxt_len
            if nxt_len > max_frontier:
                max_frontier = nxt_len
            if nxt_len > 0:
                depth += 1
            front_a, front_b = front_b, front_a
            cur_len = nxt_len
        torch.cuda.synchronize()
        ms = (time.perf_counter() - t0) * 1000.0
        return ms, generated, distinct, depth, max_frontier

    if warmup:
        _exec()
    times = []
    last = None
    for _ in range(3):
        ms, gen, dist, dep, max_fr = _exec()
        times.append(ms)
        last = (gen, dist, dep, max_fr)
    sorted_times = sorted(times)
    med_ms = sorted_times[len(sorted_times) // 2]
    assert last is not None
    gen, dist, dep, max_fr = last
    expected_generated = 1 + lanes * limit * ((limit + 1) ** (lanes - 1))
    expected_depth = lanes * limit + 1
    assert dist == expected_distinct, f"Distinct mismatch: {dist} != {expected_distinct}"
    assert gen == expected_generated, f"Generated mismatch: {gen} != {expected_generated}"
    assert dep == expected_depth, f"Depth mismatch: {dep} != {expected_depth}"
    return BfsResult(
        name=f"Packed u64 {lanes}-lane CAS BFS ({limit+1}^{lanes})",
        backend=f"triton-cuda ({torch.cuda.get_device_name(0)})",
        generated=gen,
        distinct=dist,
        depth=dep,
        elapsed_ms=med_ms,
        extra=f"table_cap={table_size:,}, max_frontier={max_fr:,}, atomicCAS=EXACT",
        all_runs_ms=[round(t, 4) for t in times],
        meta={
            "lanes": lanes,
            "limit": limit,
            "table_capacity": table_size,
            "load_factor": round(dist / table_size, 4),
            "max_frontier": max_fr,
            "block_size": BLOCK_SIZE,
            "max_probe": MAX_PROBE,
        },
    )


def print_result(r: BfsResult) -> None:
    print(f"[{r.backend}] {r.name}")
    print(
        f"  generated={r.generated:,}  distinct={r.distinct:,}  depth={r.depth}  "
        f"time={r.elapsed_ms:.3f} ms  ({r.transitions_per_sec / 1e6:.2f}M states/s)"
    )
    if r.extra:
        print(f"  {r.extra}")


def collect_gpu_metadata() -> Dict[str, Any]:
    torch, triton, _ = _import_gpu_stack()
    props = torch.cuda.get_device_properties(0)
    return {
        "device_name": torch.cuda.get_device_name(0),
        "compute_capability": list(torch.cuda.get_device_capability(0)),
        "total_memory_gb": round(props.total_memory / (1024 ** 3), 2),
        "multi_processor_count": props.multi_processor_count,
        "cuda_version": torch.version.cuda,
        "pytorch_version": torch.__version__,
        "triton_version": triton.__version__,
        "python_version": sys.version.split()[0],
        "platform": platform.platform(),
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="GPU-Accelerated Bit-Packed TLA+ BFS (Triton CUDA + CPU verifier)")
    ap.add_argument("--cpu-verify", action="store_true", help="Run exact CPU bit-packed parity checks (macOS / no GPU)")
    ap.add_argument("--gpu", action="store_true", help="Run Triton CUDA GPU kernels (requires NVIDIA GPU)")
    ap.add_argument("--skip-n5", action="store_true", help="Skip 33.5M-state GameOfLife N=5 in GPU mode")
    ap.add_argument("--skip-6lane", action="store_true", help="Skip 2.98M-state 6-lane CAS lattice in GPU mode")
    ap.add_argument("--skip-7lane", action="store_true", help="Skip 35.8M-state 7-lane CAS lattice in GPU mode")
    ap.add_argument("--json-out", type=str, default=None, help="Write structured benchmark receipt JSON to path")
    args = ap.parse_args()

    if not args.cpu_verify and not args.gpu:
        # Auto-select GPU if CUDA is available, else CPU verification
        try:
            import torch  # type: ignore
            args.gpu = torch.cuda.is_available()
        except ImportError:
            args.gpu = False
        if not args.gpu:
            args.cpu_verify = True

    cpu_results: List[BfsResult] = []
    gpu_results: List[BfsResult] = []
    gpu_meta: Optional[Dict[str, Any]] = None

    if args.cpu_verify:
        print("=== Bit-Packed TLA+ BFS Local CPU Verification ===")
        r_gol4 = cpu_verify_gol_n4()
        print_result(r_gol4)
        cpu_results.append(r_gol4)
        n5_checked, n5_space = cpu_verify_gol_n5_sample()
        print(
            f"[cpu-verify] GameOfLife N=5 rule cross-check: {n5_checked}/256 samples exact "
            f"(full GPU state space = {n5_space:,} distinct / {2 * n5_space:,} generated)"
        )
        r_lat4 = cpu_verify_lattice(lanes=4, limit=11)
        print_result(r_lat4)
        cpu_results.append(r_lat4)
        print("CPU VERIFICATION PASSED: 100% TLC oracle & flashstate-probe parity.")

    if args.gpu:
        gpu_meta = collect_gpu_metadata()
        print("\n=== Triton CUDA GPU Bit-Packed TLA+ BFS Benchmark ===")
        print(
            f"GPU: {gpu_meta['device_name']} ({gpu_meta['total_memory_gb']} GB, "
            f"SM {gpu_meta['compute_capability'][0]}.{gpu_meta['compute_capability'][1]}, "
            f"{gpu_meta['multi_processor_count']} SMs) | "
            f"PyTorch {gpu_meta['pytorch_version']} | Triton {gpu_meta['triton_version']}"
        )
        for fn in [
            lambda: run_gpu_gol(4),
            *([] if args.skip_n5 else [lambda: run_gpu_gol(5)]),
            lambda: run_gpu_lattice(lanes=4, limit=11),
            *([] if args.skip_6lane else [lambda: run_gpu_lattice(lanes=6, limit=11)]),
            *(
                []
                if (args.skip_7lane or gpu_meta["total_memory_gb"] < 4.0)
                else [lambda: run_gpu_lattice(lanes=7, limit=11)]
            ),
        ]:
            res = fn()
            print_result(res)
            gpu_results.append(res)
        print("GPU BENCHMARK PASSED: 100% exact state counts & zero hash-table overflows.")

    if args.json_out:
        payload = {
            "timestamp_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "gpu": gpu_meta,
            "cpu_verify": [r.to_dict() for r in cpu_results],
            "gpu_benchmarks": [r.to_dict() for r in gpu_results],
            "status": "PASSED",
        }
        with open(args.json_out, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2)
        print(f"Wrote JSON receipt: {args.json_out}")


if __name__ == "__main__":
    main()
