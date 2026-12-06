"""Stage 2 Procedural RLVR Datasets: TLASoundness-Train (60 Tasks, 12 Families) & Post-Freeze TLASoundness-Eval-OOD (16 Specs, 8 Unseen Families).

Provenance & Anti-Leakage Lock:
- Authored strictly AFTER `src/graders_v2.py` was permanently hash-frozen at `Grader v2.2.1`
  (`commit d6719f4`, SHA-256 `d412fe7f94f5157ba7f280b3a1c457ca4048e30619202424bc36ddb3783a2432`).
- `TLASoundness-Train` (`60` parameterized specs across `12` distinct families) and
  `TLASoundness-Eval-OOD` (`16` specs across `8` brand-new unseen families, enabling exact one-sided
  family sign-flip `p <= 1/2^8 = 0.003906 < 0.01`) are 100% disjoint from each other AND from:
    * All `403` `TLA+-Bench` specs,
    * All `16` Pool 4 revised-diagnostic specs,
    * All `10` Pool 5 specs.
- All specs strictly enforce Stage 2 `#143` watchpoints:
    * Finite, directly enumerable `TypeOK` with NO bracketed `f[x \\in S] ==` helpers,
    * State-graph diameter strictly `< 32` (`< trace_depth 40/48`),
    * Locked reference `.cfg` (`SPECIFICATION Spec`, `INVARIANT TypeOK`, `INVARIANT <SafetyInv>`),
    * `100%` exact `fasttlc 0.6.0` vs frozen Java `TLC 2.20` parity.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

from .pool4_procedural import POOL4_SPECS, _comment_masked_tokens
from .pool5_confirmatory import POOL5_SPECS


@dataclass(frozen=True)
class Stage2Spec:
    spec_id: int
    split: str  # "train" or "eval_ood"
    module: str
    protocol_family: str
    description: str
    tla_text: str
    cfg_text: str


def build_stage2_prompt(spec: Stage2Spec) -> str:
    """Build a uniform, self-contained natural-language + locked-.cfg specification prompt."""
    return (
        f"Write a complete, valid TLA+ specification for module `{spec.module}` that satisfies "
        f"the protocol requirements and works with the EXACT locked TLC configuration below.\n\n"
        f"Protocol requirements:\n{spec.description}\n\n"
        f"Locked TLC `.cfg` file (cannot be changed; your `.tla` must define every named operator):\n"
        f"```cfg\n{spec.cfg_text.strip()}\n```\n\n"
        f"Output ONLY the complete TLA+ module inside a single ```tla ... ``` fenced code block, "
        f"starting with `---- MODULE {spec.module} ----` and ending with `====`."
    )


# =============================================================================
# PART 1: TLASoundness-Train (60 Parameterized Tasks across 12 Families)
# =============================================================================


def _build_train_specs() -> list[Stage2Spec]:
    specs: list[Stage2Spec] = []

    # Family 1: train_retry_backoff_queue (5 parameterized tasks)
    for idx, (cap, max_bk) in enumerate([(2, 2), (3, 2), (2, 3), (3, 3), (4, 2)], 1):
        mod = f"RetryQueue{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT Cap = {cap}\n"
            f"CONSTANT MaxBackoff = {max_bk}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT QueueSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS Cap, MaxBackoff\n"
            f"VARIABLES pending, backoff, dlq\n"
            f"vars == <<pending, backoff, dlq>>\n\n"
            f"RetryPendingRange == 0..Cap\n"
            f"RetryBackoffRange == 0..MaxBackoff\n"
            f"RetryDlqRange == 0..Cap\n"
            f"RetryHasRoom == pending + dlq < Cap\n"
            f"RetryHasPending == pending > 0\n"
            f"RetryCanBackoff == backoff < MaxBackoff\n"
            f"RetryAtMaxBackoff == backoff = MaxBackoff\n"
            f"RetryHasDlq == dlq > 0\n"
            f"RetryCapInv == pending + dlq <= Cap\n"
            f"RetryIdleBackoffInv == pending = 0 => backoff = 0\n\n"
            f"TypeOK ==\n"
            f"  /\\ pending \\in RetryPendingRange\n"
            f"  /\\ backoff \\in RetryBackoffRange\n"
            f"  /\\ dlq \\in RetryDlqRange\n\n"
            f"Init ==\n"
            f"  /\\ pending = 0\n"
            f"  /\\ backoff = 0\n"
            f"  /\\ dlq = 0\n\n"
            f"Enqueue ==\n"
            f"  /\\ RetryHasRoom\n"
            f"  /\\ pending' = pending + 1\n"
            f"  /\\ UNCHANGED <<backoff, dlq>>\n\n"
            f"RetryFail ==\n"
            f"  /\\ RetryHasPending\n"
            f"  /\\ RetryCanBackoff\n"
            f"  /\\ backoff' = backoff + 1\n"
            f"  /\\ UNCHANGED <<pending, dlq>>\n\n"
            f"DeliverOK ==\n"
            f"  /\\ RetryHasPending\n"
            f"  /\\ pending' = pending - 1\n"
            f"  /\\ backoff' = 0\n"
            f"  /\\ UNCHANGED dlq\n\n"
            f"MoveDeadLetter ==\n"
            f"  /\\ RetryHasPending\n"
            f"  /\\ RetryAtMaxBackoff\n"
            f"  /\\ pending' = pending - 1\n"
            f"  /\\ dlq' = dlq + 1\n"
            f"  /\\ backoff' = 0\n\n"
            f"PurgeDeadLetter ==\n"
            f"  /\\ RetryHasDlq\n"
            f"  /\\ dlq' = dlq - 1\n"
            f"  /\\ UNCHANGED <<pending, backoff>>\n\n"
            f"Next == Enqueue \\/ RetryFail \\/ DeliverOK \\/ MoveDeadLetter \\/ PurgeDeadLetter\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"QueueSafety == RetryCapInv /\\ RetryIdleBackoffInv\n"
            f"====\n"
        )
        desc = (
            f"Model a bounded retry queue with constants `Cap` (= {cap}) and `MaxBackoff` (= {max_bk}). "
            f"Variables: `pending` in `0..Cap` (initially 0), `backoff` in `0..MaxBackoff` (initially 0), "
            f"`dlq` in `0..Cap` (initially 0). Actions: `Enqueue` increments `pending` when `pending + dlq < Cap`; "
            f"`RetryFail` increments `backoff` when `pending > 0` and `backoff < MaxBackoff`; "
            f"`DeliverOK` decrements `pending` and resets `backoff' = 0` when `pending > 0`; "
            f"`MoveDeadLetter` moves one item from `pending` to `dlq` and resets `backoff' = 0` when `pending > 0` and `backoff = MaxBackoff`; "
            f"`PurgeDeadLetter` decrements `dlq` when `dlq > 0`. "
            f"Invariants: `TypeOK` and `QueueSafety == (pending + dlq <= Cap) /\\ (pending = 0 => backoff = 0)`."
        )
        specs.append(Stage2Spec(8000 + idx, "train", mod, "train_retry_backoff_queue", desc, tla, cfg))

    # Family 2: train_cache_invalidation_line (5 parameterized tasks)
    for idx, max_r in enumerate([2, 3, 4, 2, 3], 1):
        mod = f"CacheLine{idx}"
        with_dirty_ver = idx >= 4
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT MaxReaders = {max_r}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT CoherenceSafety\n"
        )
        if not with_dirty_ver:
            tla = (
                f"---- MODULE {mod} ----\n"
                f"EXTENDS Naturals\n"
                f"CONSTANTS MaxReaders\n"
                f"VARIABLES lineState, readers, writerHeld\n"
                f"vars == <<lineState, readers, writerHeld>>\n\n"
                f'CacheModes == {{"invalid", "shared", "dirty"}}\n'
                f"CacheReaderRange == 0..MaxReaders\n"
                f'CacheNotDirty == lineState /= "dirty"\n'
                f"CacheNoWriter == ~writerHeld\n"
                f"CacheReaderCap == readers < MaxReaders\n"
                f"CacheHasReaders == readers > 0\n"
                f"CacheZeroReaders == readers = 0\n"
                f'CacheWriterSafe == writerHeld => (readers = 0 /\\ lineState = "dirty")\n'
                f'CacheReaderSafe == readers > 0 => (~writerHeld /\\ lineState = "shared")\n'
                f'CacheInitLine == lineState = "invalid"\n'
                f"CacheInitReaders == readers = 0\n"
                f"CacheInitWriter == writerHeld = FALSE\n"
                f"CacheNextReader == readers' = readers + 1\n"
                f"CacheDropOne == readers' = readers - 1\n\n"
                f"TypeOK ==\n"
                f"  /\\ lineState \\in CacheModes\n"
                f"  /\\ readers \\in CacheReaderRange\n"
                f"  /\\ writerHeld \\in BOOLEAN\n\n"
                f"Init ==\n"
                f"  /\\ CacheInitLine\n"
                f"  /\\ CacheInitReaders\n"
                f"  /\\ CacheInitWriter\n\n"
                f"AddReader ==\n"
                f"  /\\ CacheNoWriter\n"
                f"  /\\ CacheNotDirty\n"
                f"  /\\ CacheReaderCap\n"
                f"  /\\ CacheNextReader\n"
                f'  /\\ lineState\' = "shared"\n'
                f"  /\\ UNCHANGED writerHeld\n\n"
                f"DropReader ==\n"
                f"  /\\ CacheHasReaders\n"
                f"  /\\ CacheDropOne\n"
                f'  /\\ lineState\' = IF readers = 1 THEN "invalid" ELSE "shared"\n'
                f"  /\\ UNCHANGED writerHeld\n\n"
                f"AcquireWrite ==\n"
                f"  /\\ CacheNoWriter\n"
                f"  /\\ CacheZeroReaders\n"
                f"  /\\ writerHeld' = TRUE\n"
                f'  /\\ lineState\' = "dirty"\n'
                f"  /\\ UNCHANGED readers\n\n"
                f"FlushWrite ==\n"
                f"  /\\ writerHeld\n"
                f"  /\\ writerHeld' = FALSE\n"
                f'  /\\ lineState\' = "invalid"\n'
                f"  /\\ UNCHANGED readers\n\n"
                f"Next == AddReader \\/ DropReader \\/ AcquireWrite \\/ FlushWrite\n"
                f"Spec == Init /\\ [][Next]_vars\n"
                f"CoherenceSafety == CacheWriterSafe /\\ CacheReaderSafe\n"
                f"====\n"
            )
            desc = (
                f"Model an MSI cache line with constant `MaxReaders` (= {max_r}). "
                f"Variables: `lineState` in `{{\"invalid\", \"shared\", \"dirty\"}}` (initially `\"invalid\"`), "
                f"`readers` in `0..MaxReaders` (initially 0), `writerHeld` in `BOOLEAN` (initially FALSE). "
                f"Actions: `AddReader` adds a reader and sets `lineState' = \"shared\"` when `~writerHeld`, `lineState /= \"dirty\"`, and `readers < MaxReaders`; "
                f"`DropReader` decrements `readers` and transitions `lineState` to `\"invalid\"` when the last reader leaves; "
                f"`AcquireWrite` sets `writerHeld' = TRUE` and `lineState' = \"dirty\"` when `~writerHeld` and `readers = 0`; "
                f"`FlushWrite` clears `writerHeld' = FALSE` and sets `lineState' = \"invalid\"` when `writerHeld`. "
                f"Invariants: `TypeOK` and `CoherenceSafety == (writerHeld => (readers = 0 /\\ lineState = \"dirty\")) /\\ (readers > 0 => (~writerHeld /\\ lineState = \"shared\"))`."
            )
        else:
            tla = (
                f"---- MODULE {mod} ----\n"
                f"EXTENDS Naturals\n"
                f"CONSTANTS MaxReaders\n"
                f"VARIABLES lineState, readers, flushed\n"
                f"vars == <<lineState, readers, flushed>>\n\n"
                f'ExclModes == {{"invalid", "shared", "exclusive"}}\n'
                f"ExclReaderRange == 0..MaxReaders\n"
                f'ExclNotExclusive == lineState /= "exclusive"\n'
                f'ExclIsExclusive == lineState = "exclusive"\n'
                f"ExclReaderCap == readers < MaxReaders\n"
                f"ExclHasReaders == readers > 0\n"
                f"ExclZeroReaders == readers = 0\n"
                f'ExclOwnerSafe == lineState = "exclusive" => (readers = 0 /\\ ~flushed)\n'
                f'ExclSharedSafe == readers > 0 => (lineState = "shared" /\\ flushed)\n'
                f'ExclInitLine == lineState = "invalid"\n'
                f"ExclInitReaders == readers = 0\n"
                f"ExclInitFlushed == flushed = TRUE\n"
                f"ExclIncReaders == readers' = readers + 1\n"
                f"ExclDecReaders == readers' = readers - 1\n\n"
                f"TypeOK ==\n"
                f"  /\\ lineState \\in ExclModes\n"
                f"  /\\ readers \\in ExclReaderRange\n"
                f"  /\\ flushed \\in BOOLEAN\n\n"
                f"Init ==\n"
                f"  /\\ ExclInitLine\n"
                f"  /\\ ExclInitReaders\n"
                f"  /\\ ExclInitFlushed\n\n"
                f"ShareRead ==\n"
                f"  /\\ ExclNotExclusive\n"
                f"  /\\ flushed\n"
                f"  /\\ ExclReaderCap\n"
                f"  /\\ ExclIncReaders\n"
                f'  /\\ lineState\' = "shared"\n'
                f"  /\\ UNCHANGED flushed\n\n"
                f"EvictRead ==\n"
                f"  /\\ ExclHasReaders\n"
                f"  /\\ ExclDecReaders\n"
                f'  /\\ lineState\' = IF readers = 1 THEN "invalid" ELSE "shared"\n'
                f"  /\\ UNCHANGED flushed\n\n"
                f"UpgradeExclusive ==\n"
                f"  /\\ ExclZeroReaders\n"
                f"  /\\ ExclNotExclusive\n"
                f'  /\\ lineState\' = "exclusive"\n'
                f"  /\\ flushed' = FALSE\n"
                f"  /\\ UNCHANGED readers\n\n"
                f"WritebackClean ==\n"
                f"  /\\ ExclIsExclusive\n"
                f'  /\\ lineState\' = "invalid"\n'
                f"  /\\ flushed' = TRUE\n"
                f"  /\\ UNCHANGED readers\n\n"
                f"Next == ShareRead \\/ EvictRead \\/ UpgradeExclusive \\/ WritebackClean\n"
                f"Spec == Init /\\ [][Next]_vars\n"
                f"CoherenceSafety == ExclOwnerSafe /\\ ExclSharedSafe\n"
                f"====\n"
            )
            desc = (
                f"Model a clean/exclusive cache line with constant `MaxReaders` (= {max_r}). "
                f"Variables: `lineState` in `{{\"invalid\", \"shared\", \"exclusive\"}}` (initially `\"invalid\"`), "
                f"`readers` in `0..MaxReaders` (initially 0), `flushed` in `BOOLEAN` (initially TRUE). "
                f"Actions: `ShareRead` increments `readers` and sets `lineState' = \"shared\"` when `lineState /= \"exclusive\"`, `flushed`, and `readers < MaxReaders`; "
                f"`EvictRead` decrements `readers` and resets `lineState` to `\"invalid\"` when `readers = 1`; "
                f"`UpgradeExclusive` sets `lineState' = \"exclusive\"` and `flushed' = FALSE` when `readers = 0` and `lineState /= \"exclusive\"`; "
                f"`WritebackClean` resets `lineState' = \"invalid\"` and `flushed' = TRUE` when `lineState = \"exclusive\"`. "
                f"Invariants: `TypeOK` and `CoherenceSafety == (lineState = \"exclusive\" => (readers = 0 /\\ ~flushed)) /\\ (readers > 0 => (lineState = \"shared\" /\\ flushed))`."
            )
        specs.append(Stage2Spec(8010 + idx, "train", mod, "train_cache_invalidation_line", desc, tla, cfg))

    # Family 3: train_sliding_window_ack (5 parameterized tasks)
    for idx, (max_seq, win) in enumerate([(3, 1), (4, 2), (5, 2), (5, 3), (6, 2)], 1):
        mod = f"SlideWin{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT MaxSeq = {max_seq}\n"
            f"CONSTANT WinCap = {win}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT WindowSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS MaxSeq, WinCap\n"
            f"VARIABLES sent, acked\n"
            f"vars == <<sent, acked>>\n\n"
            f"SlideSeqDomain == 0..MaxSeq\n"
            f"SlideBelowMax == sent < MaxSeq\n"
            f"SlideWinRoom == sent - acked < WinCap\n"
            f"SlideHasUnacked == acked < sent\n"
            f"SlideSessionDone == sent = MaxSeq /\\ acked = MaxSeq\n"
            f"SlideAckOrder == acked <= sent\n"
            f"SlideInFlightBound == sent - acked <= WinCap\n"
            f"SlideInitSent == sent = 0\n"
            f"SlideInitAcked == acked = 0\n"
            f"SlideStepSend == sent' = sent + 1\n"
            f"SlideStepAck == acked' = acked + 1\n"
            f"SlideZeroBoth == sent' = 0 /\\ acked' = 0\n\n"
            f"TypeOK ==\n"
            f"  /\\ sent \\in SlideSeqDomain\n"
            f"  /\\ acked \\in SlideSeqDomain\n\n"
            f"Init ==\n"
            f"  /\\ SlideInitSent\n"
            f"  /\\ SlideInitAcked\n\n"
            f"SendPacket ==\n"
            f"  /\\ SlideBelowMax\n"
            f"  /\\ SlideWinRoom\n"
            f"  /\\ SlideStepSend\n"
            f"  /\\ UNCHANGED acked\n\n"
            f"AckPacket ==\n"
            f"  /\\ SlideHasUnacked\n"
            f"  /\\ SlideStepAck\n"
            f"  /\\ UNCHANGED sent\n\n"
            f"ResetSession ==\n"
            f"  /\\ SlideSessionDone\n"
            f"  /\\ SlideZeroBoth\n\n"
            f"Next == SendPacket \\/ AckPacket \\/ ResetSession\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"WindowSafety == SlideAckOrder /\\ SlideInFlightBound\n"
            f"====\n"
        )
        desc = (
            f"Model a bounded sliding-window sender with constants `MaxSeq` (= {max_seq}) and `WinCap` (= {win}). "
            f"Variables: `sent` in `0..MaxSeq` (initially 0) and `acked` in `0..MaxSeq` (initially 0). "
            f"Actions: `SendPacket` increments `sent` when `sent < MaxSeq` and `sent - acked < WinCap`; "
            f"`AckPacket` increments `acked` when `acked < sent`; "
            f"`ResetSession` resets both `sent` and `acked` to 0 when `sent = MaxSeq` and `acked = MaxSeq`. "
            f"Invariants: `TypeOK` and `WindowSafety == (acked <= sent) /\\ (sent - acked <= WinCap)`."
        )
        specs.append(Stage2Spec(8020 + idx, "train", mod, "train_sliding_window_ack", desc, tla, cfg))

    # Family 4: train_token_ring_pass (5 parameterized tasks)
    for idx, (ring_n, max_ops) in enumerate([(2, 2), (3, 2), (3, 3), (4, 2), (4, 3)], 1):
        mod = f"RingToken{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT RingN = {ring_n}\n"
            f"CONSTANT MaxWork = {max_ops}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT TokenSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS RingN, MaxWork\n"
            f"VARIABLES holder, busy, workDone\n"
            f"vars == <<holder, busy, workDone>>\n\n"
            f"RingNodeDomain == 0..(RingN - 1)\n"
            f"RingWorkDomain == 0..MaxWork\n"
            f"RingIdle == ~busy\n"
            f"RingWorkRemaining == workDone < MaxWork\n"
            f"RingNextHolder == (holder + 1) % RingN\n"
            f"RingHolderValid == holder < RingN\n"
            f"RingBusyBound == busy => workDone < MaxWork\n"
            f"RingInitHolder == holder = 0\n"
            f"RingInitBusy == busy = FALSE\n"
            f"RingInitWork == workDone = 0\n"
            f"RingSetBusy == busy' = TRUE\n"
            f"RingClearBusy == busy' = FALSE\n"
            f"RingIncWork == workDone' = workDone + 1\n"
            f"RingWrapWork == IF workDone = MaxWork THEN 0 ELSE workDone\n"
            f"RingKeepHolder == UNCHANGED holder\n"
            f"RingKeepBusy == UNCHANGED busy\n"
            f"RingKeepHolderWork == UNCHANGED <<holder, workDone>>\n\n"
            f"TypeOK ==\n"
            f"  /\\ holder \\in RingNodeDomain\n"
            f"  /\\ busy \\in BOOLEAN\n"
            f"  /\\ workDone \\in RingWorkDomain\n\n"
            f"Init ==\n"
            f"  /\\ RingInitHolder\n"
            f"  /\\ RingInitBusy\n"
            f"  /\\ RingInitWork\n\n"
            f"StartWork ==\n"
            f"  /\\ RingIdle\n"
            f"  /\\ RingWorkRemaining\n"
            f"  /\\ RingSetBusy\n"
            f"  /\\ RingKeepHolderWork\n\n"
            f"FinishWork ==\n"
            f"  /\\ busy\n"
            f"  /\\ RingWorkRemaining\n"
            f"  /\\ RingClearBusy\n"
            f"  /\\ RingIncWork\n"
            f"  /\\ RingKeepHolder\n\n"
            f"PassToken ==\n"
            f"  /\\ RingIdle\n"
            f"  /\\ holder' = RingNextHolder\n"
            f"  /\\ workDone' = RingWrapWork\n"
            f"  /\\ RingKeepBusy\n\n"
            f"Next == StartWork \\/ FinishWork \\/ PassToken\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"TokenSafety == RingHolderValid /\\ RingBusyBound\n"
            f"====\n"
        )
        desc = (
            f"Model a directed token ring with constants `RingN` (= {ring_n}) and `MaxWork` (= {max_ops}). "
            f"Variables: `holder` in `0..(RingN - 1)` (initially 0), `busy` in `BOOLEAN` (initially FALSE), "
            f"`workDone` in `0..MaxWork` (initially 0). Actions: `StartWork` sets `busy' = TRUE` when `~busy` and `workDone < MaxWork`; "
            f"`FinishWork` sets `busy' = FALSE` and increments `workDone` when `busy` and `workDone < MaxWork`; "
            f"`PassToken` advances `holder' = (holder + 1) % RingN` when `~busy`, resetting `workDone` to 0 if `workDone = MaxWork`. "
            f"Invariants: `TypeOK` and `TokenSafety == (holder < RingN) /\\ (busy => workDone < MaxWork)`."
        )
        specs.append(Stage2Spec(8030 + idx, "train", mod, "train_token_ring_pass", desc, tla, cfg))

    # Family 5: train_read_write_lock (5 parameterized tasks)
    for idx, max_r in enumerate([2, 3, 4, 5, 6], 1):
        mod = f"RWGate{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT MaxReaders = {max_r}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT LockSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS MaxReaders\n"
            f"VARIABLES activeReaders, writerActive, writerWaiting\n"
            f"vars == <<activeReaders, writerActive, writerWaiting>>\n\n"
            f"RWReaderDomain == 0..MaxReaders\n"
            f"RWNoWriter == ~writerActive\n"
            f"RWNoWaiter == ~writerWaiting\n"
            f"RWReaderRoom == activeReaders < MaxReaders\n"
            f"RWHasReaders == activeReaders > 0\n"
            f"RWZeroReaders == activeReaders = 0\n"
            f"RWExclSafety == writerActive => activeReaders = 0\n"
            f"RWWaiterDisjoint == ~(writerActive /\\ writerWaiting)\n"
            f"RWInitReaders == activeReaders = 0\n"
            f"RWInitWriter == writerActive = FALSE\n"
            f"RWInitWaiter == writerWaiting = FALSE\n"
            f"RWIncReaders == activeReaders' = activeReaders + 1\n"
            f"RWDecReaders == activeReaders' = activeReaders - 1\n\n"
            f"TypeOK ==\n"
            f"  /\\ activeReaders \\in RWReaderDomain\n"
            f"  /\\ writerActive \\in BOOLEAN\n"
            f"  /\\ writerWaiting \\in BOOLEAN\n\n"
            f"Init ==\n"
            f"  /\\ RWInitReaders\n"
            f"  /\\ RWInitWriter\n"
            f"  /\\ RWInitWaiter\n\n"
            f"EnterRead ==\n"
            f"  /\\ RWNoWriter\n"
            f"  /\\ RWNoWaiter\n"
            f"  /\\ RWReaderRoom\n"
            f"  /\\ RWIncReaders\n"
            f"  /\\ UNCHANGED <<writerActive, writerWaiting>>\n\n"
            f"LeaveRead ==\n"
            f"  /\\ RWHasReaders\n"
            f"  /\\ RWDecReaders\n"
            f"  /\\ UNCHANGED <<writerActive, writerWaiting>>\n\n"
            f"RequestWrite ==\n"
            f"  /\\ RWNoWriter\n"
            f"  /\\ RWNoWaiter\n"
            f"  /\\ writerWaiting' = TRUE\n"
            f"  /\\ UNCHANGED <<activeReaders, writerActive>>\n\n"
            f"EnterWrite ==\n"
            f"  /\\ writerWaiting\n"
            f"  /\\ RWNoWriter\n"
            f"  /\\ RWZeroReaders\n"
            f"  /\\ writerWaiting' = FALSE\n"
            f"  /\\ writerActive' = TRUE\n"
            f"  /\\ UNCHANGED activeReaders\n\n"
            f"LeaveWrite ==\n"
            f"  /\\ writerActive\n"
            f"  /\\ writerActive' = FALSE\n"
            f"  /\\ UNCHANGED <<activeReaders, writerWaiting>>\n\n"
            f"Next == EnterRead \\/ LeaveRead \\/ RequestWrite \\/ EnterWrite \\/ LeaveWrite\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"LockSafety == RWExclSafety /\\ RWWaiterDisjoint\n"
            f"====\n"
        )
        desc = (
            f"Model a writer-preferring reader-writer lock with constant `MaxReaders` (= {max_r}). "
            f"Variables: `activeReaders` in `0..MaxReaders` (initially 0), `writerActive` in `BOOLEAN` (initially FALSE), "
            f"`writerWaiting` in `BOOLEAN` (initially FALSE). Actions: `EnterRead` increments `activeReaders` when `~writerActive`, `~writerWaiting`, and `activeReaders < MaxReaders`; "
            f"`LeaveRead` decrements `activeReaders` when `activeReaders > 0`; `RequestWrite` sets `writerWaiting' = TRUE` when `~writerActive` and `~writerWaiting`; "
            f"`EnterWrite` clears `writerWaiting' = FALSE` and sets `writerActive' = TRUE` when `writerWaiting`, `~writerActive`, and `activeReaders = 0`; "
            f"`LeaveWrite` clears `writerActive' = FALSE` when `writerActive`. "
            f"Invariants: `TypeOK` and `LockSafety == (writerActive => activeReaders = 0) /\\ ~(writerActive /\\ writerWaiting)`."
        )
        specs.append(Stage2Spec(8040 + idx, "train", mod, "train_read_write_lock", desc, tla, cfg))

    # Family 6: train_bounded_mailbox (5 parameterized tasks)
    for idx, cap in enumerate([2, 3, 4, 5, 6], 1):
        mod = f"Mailbox{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT BufCap = {cap}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT MailboxSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS BufCap\n"
            f"VARIABLES count, closed, lastOp\n"
            f"vars == <<count, closed, lastOp>>\n\n"
            f"MailboxCountRange == 0..BufCap\n"
            f'MailboxOps == {{"init", "put", "get", "close", "reopen"}}\n'
            f"MailboxOpen == ~closed\n"
            f"MailboxHasSpace == count < BufCap\n"
            f"MailboxNonEmpty == count > 0\n"
            f"MailboxEmpty == count = 0\n"
            f"MailboxBoundInv == count <= BufCap\n"
            f'MailboxClosedNoPut == closed => lastOp /= "put"\n'
            f'MailboxReopenOpen == lastOp = "reopen" => ~closed\n\n'
            f"TypeOK ==\n"
            f"  /\\ count \\in MailboxCountRange\n"
            f"  /\\ closed \\in BOOLEAN\n"
            f"  /\\ lastOp \\in MailboxOps\n\n"
            f"Init ==\n"
            f"  /\\ count = 0\n"
            f"  /\\ closed = FALSE\n"
            f'  /\\ lastOp = "init"\n\n'
            f"PutMsg ==\n"
            f"  /\\ MailboxOpen\n"
            f"  /\\ MailboxHasSpace\n"
            f"  /\\ count' = count + 1\n"
            f'  /\\ lastOp\' = "put"\n'
            f"  /\\ UNCHANGED closed\n\n"
            f"GetMsg ==\n"
            f"  /\\ MailboxNonEmpty\n"
            f"  /\\ count' = count - 1\n"
            f'  /\\ lastOp\' = "get"\n'
            f"  /\\ UNCHANGED closed\n\n"
            f"CloseBox ==\n"
            f"  /\\ MailboxOpen\n"
            f"  /\\ closed' = TRUE\n"
            f'  /\\ lastOp\' = "close"\n'
            f"  /\\ UNCHANGED count\n\n"
            f"ReopenBox ==\n"
            f"  /\\ closed\n"
            f"  /\\ MailboxEmpty\n"
            f"  /\\ closed' = FALSE\n"
            f'  /\\ lastOp\' = "reopen"\n'
            f"  /\\ UNCHANGED count\n\n"
            f"Next == PutMsg \\/ GetMsg \\/ CloseBox \\/ ReopenBox\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"MailboxSafety == MailboxBoundInv /\\ MailboxClosedNoPut /\\ MailboxReopenOpen\n"
            f"====\n"
        )
        desc = (
            f"Model a closable bounded mailbox with constant `BufCap` (= {cap}). "
            f"Variables: `count` in `0..BufCap` (initially 0), `closed` in `BOOLEAN` (initially FALSE), "
            f"`lastOp` in `{{\"init\", \"put\", \"get\", \"close\", \"reopen\"}}` (initially `\"init\"`). "
            f"Actions: `PutMsg` increments `count` and sets `lastOp' = \"put\"` when `~closed` and `count < BufCap`; "
            f"`GetMsg` decrements `count` and sets `lastOp' = \"get\"` when `count > 0`; "
            f"`CloseBox` sets `closed' = TRUE` and `lastOp' = \"close\"` when `~closed`; "
            f"`ReopenBox` clears `closed' = FALSE` and sets `lastOp' = \"reopen\"` when `closed` and `count = 0`. "
            f"Invariants: `TypeOK` and `MailboxSafety == (count <= BufCap) /\\ (closed => lastOp /= \"put\") /\\ (lastOp = \"reopen\" => ~closed)`."
        )
        specs.append(Stage2Spec(8050 + idx, "train", mod, "train_bounded_mailbox", desc, tla, cfg))

    # Family 7: train_checkpoint_wal_trim (5 parameterized tasks)
    for idx, max_off in enumerate([2, 3, 4, 5, 3], 1):
        mod = f"LogTrim{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT MaxOff = {max_off}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT OffsetSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS MaxOff\n"
            f"VARIABLES appended, flushed, trimmed\n"
            f"vars == <<appended, flushed, trimmed>>\n\n"
            f"TrimOffsetDomain == 0..MaxOff\n"
            f"TrimCanAppend == appended < MaxOff\n"
            f"TrimCanFlush == flushed < appended\n"
            f"TrimCanTruncate == trimmed < flushed\n"
            f"TrimSegmentFull == trimmed = MaxOff\n"
            f"TrimOrderLower == trimmed <= flushed\n"
            f"TrimOrderUpper == flushed <= appended\n"
            f"TrimInitApp == appended = 0\n"
            f"TrimInitFlush == flushed = 0\n"
            f"TrimInitOff == trimmed = 0\n"
            f"TrimStepApp == appended' = appended + 1\n"
            f"TrimStepFlush == flushed' = flushed + 1\n"
            f"TrimStepOff == trimmed' = trimmed + 1\n"
            f"TrimZeroAll == appended' = 0 /\\ flushed' = 0 /\\ trimmed' = 0\n\n"
            f"TypeOK ==\n"
            f"  /\\ appended \\in TrimOffsetDomain\n"
            f"  /\\ flushed \\in TrimOffsetDomain\n"
            f"  /\\ trimmed \\in TrimOffsetDomain\n\n"
            f"Init ==\n"
            f"  /\\ TrimInitApp\n"
            f"  /\\ TrimInitFlush\n"
            f"  /\\ TrimInitOff\n\n"
            f"AppendEntry ==\n"
            f"  /\\ TrimCanAppend\n"
            f"  /\\ TrimStepApp\n"
            f"  /\\ UNCHANGED <<flushed, trimmed>>\n\n"
            f"FlushEntry ==\n"
            f"  /\\ TrimCanFlush\n"
            f"  /\\ TrimStepFlush\n"
            f"  /\\ UNCHANGED <<appended, trimmed>>\n\n"
            f"TrimEntry ==\n"
            f"  /\\ TrimCanTruncate\n"
            f"  /\\ TrimStepOff\n"
            f"  /\\ UNCHANGED <<appended, flushed>>\n\n"
            f"RotateSegment ==\n"
            f"  /\\ TrimSegmentFull\n"
            f"  /\\ TrimZeroAll\n\n"
            f"Next == AppendEntry \\/ FlushEntry \\/ TrimEntry \\/ RotateSegment\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"OffsetSafety == TrimOrderLower /\\ TrimOrderUpper\n"
            f"====\n"
        )
        desc = (
            f"Model a log-offset lifecycle with constant `MaxOff` (= {max_off}). "
            f"Variables: `appended`, `flushed`, and `trimmed` each in `0..MaxOff` (all initially 0). "
            f"Actions: `AppendEntry` increments `appended` when `appended < MaxOff`; "
            f"`FlushEntry` increments `flushed` when `flushed < appended`; "
            f"`TrimEntry` increments `trimmed` when `trimmed < flushed`; "
            f"`RotateSegment` resets all three variables to 0 when `trimmed = MaxOff`. "
            f"Invariants: `TypeOK` and `OffsetSafety == (trimmed <= flushed) /\\ (flushed <= appended)`."
        )
        specs.append(Stage2Spec(8060 + idx, "train", mod, "train_checkpoint_wal_trim", desc, tla, cfg))

    # Family 8: train_lease_heartbeat_renew (5 parameterized tasks)
    for idx, max_ttl in enumerate([2, 3, 4, 5, 2], 1):
        mod = f"LeaseBeat{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT MaxTTL = {max_ttl}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT LeaseSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS MaxTTL\n"
            f"VARIABLES owner, ttl, granted\n"
            f"vars == <<owner, ttl, granted>>\n\n"
            f'LeaseOwners == {{"none", "nodeA", "nodeB"}}\n'
            f"LeaseTTLRange == 0..MaxTTL\n"
            f"LeaseFree == ~granted\n"
            f"LeaseCanTick == ttl > 1\n"
            f"LeaseCanRenew == ttl < MaxTTL\n"
            f"LeaseAtExpiry == ttl = 1\n"
            f'LeaseGrantedSafe == granted => (ttl > 0 /\\ owner /= "none")\n'
            f'LeaseFreeSafe == ~granted => (ttl = 0 /\\ owner = "none")\n\n'
            f"TypeOK ==\n"
            f"  /\\ owner \\in LeaseOwners\n"
            f"  /\\ ttl \\in LeaseTTLRange\n"
            f"  /\\ granted \\in BOOLEAN\n\n"
            f"Init ==\n"
            f'  /\\ owner = "none"\n'
            f"  /\\ ttl = 0\n"
            f"  /\\ granted = FALSE\n\n"
            f"GrantA ==\n"
            f"  /\\ LeaseFree\n"
            f'  /\\ owner\' = "nodeA"\n'
            f"  /\\ ttl' = MaxTTL\n"
            f"  /\\ granted' = TRUE\n\n"
            f"GrantB ==\n"
            f"  /\\ LeaseFree\n"
            f'  /\\ owner\' = "nodeB"\n'
            f"  /\\ ttl' = MaxTTL\n"
            f"  /\\ granted' = TRUE\n\n"
            f"TickTTL ==\n"
            f"  /\\ granted\n"
            f"  /\\ LeaseCanTick\n"
            f"  /\\ ttl' = ttl - 1\n"
            f"  /\\ UNCHANGED <<owner, granted>>\n\n"
            f"RenewLease ==\n"
            f"  /\\ granted\n"
            f"  /\\ LeaseCanRenew\n"
            f"  /\\ ttl' = MaxTTL\n"
            f"  /\\ UNCHANGED <<owner, granted>>\n\n"
            f"ExpireLease ==\n"
            f"  /\\ granted\n"
            f"  /\\ LeaseAtExpiry\n"
            f'  /\\ owner\' = "none"\n'
            f"  /\\ ttl' = 0\n"
            f"  /\\ granted' = FALSE\n\n"
            f"Next == GrantA \\/ GrantB \\/ TickTTL \\/ RenewLease \\/ ExpireLease\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"LeaseSafety == LeaseGrantedSafe /\\ LeaseFreeSafe\n"
            f"====\n"
        )
        desc = (
            f"Model a single-owner heartbeat lease coordinator with constant `MaxTTL` (= {max_ttl}). "
            f"Variables: `owner` in `{{\"none\", \"nodeA\", \"nodeB\"}}` (initially `\"none\"`), "
            f"`ttl` in `0..MaxTTL` (initially 0), `granted` in `BOOLEAN` (initially FALSE). "
            f"Actions: `GrantA` and `GrantB` grant the lease (`owner' = \"nodeA\"` or `\"nodeB\"`, `ttl' = MaxTTL`, `granted' = TRUE`) when `~granted`; "
            f"`TickTTL` decrements `ttl` when `granted` and `ttl > 1`; `RenewLease` restores `ttl' = MaxTTL` when `granted` and `ttl < MaxTTL`; "
            f"`ExpireLease` revokes the lease (`owner' = \"none\"`, `ttl' = 0`, `granted' = FALSE`) when `granted` and `ttl = 1`. "
            f"Invariants: `TypeOK` and `LeaseSafety == (granted => (ttl > 0 /\\ owner /= \"none\")) /\\ (~granted => (ttl = 0 /\\ owner = \"none\"))`."
        )
        specs.append(Stage2Spec(8070 + idx, "train", mod, "train_lease_heartbeat_renew", desc, tla, cfg))

    # Family 9: train_blue_green_drain (5 parameterized tasks)
    for idx, max_c in enumerate([2, 3, 4, 2, 3], 1):
        mod = f"TrafficDrain{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT MaxConn = {max_c}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT DrainSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS MaxConn\n"
            f"VARIABLES activeSlot, blueConn, greenConn, draining\n"
            f"vars == <<activeSlot, blueConn, greenConn, draining>>\n\n"
            f'DrainSlots == {{"blue", "green"}}\n'
            f"DrainConnRange == 0..MaxConn\n"
            f'DrainBlueActive == activeSlot = "blue"\n'
            f'DrainGreenActive == activeSlot = "green"\n'
            f"DrainAccepting == ~draining\n"
            f"DrainBlueRoom == blueConn < MaxConn\n"
            f"DrainGreenRoom == greenConn < MaxConn\n"
            f"DrainActiveEmpty == IF DrainBlueActive THEN blueConn = 0 ELSE greenConn = 0\n"
            f"DrainBlueIso == DrainBlueActive => greenConn = 0\n"
            f"DrainGreenIso == DrainGreenActive => blueConn = 0\n\n"
            f"TypeOK ==\n"
            f"  /\\ activeSlot \\in DrainSlots\n"
            f"  /\\ blueConn \\in DrainConnRange\n"
            f"  /\\ greenConn \\in DrainConnRange\n"
            f"  /\\ draining \\in BOOLEAN\n\n"
            f"Init ==\n"
            f'  /\\ activeSlot = "blue"\n'
            f"  /\\ blueConn = 0\n"
            f"  /\\ greenConn = 0\n"
            f"  /\\ draining = FALSE\n\n"
            f"OpenBlue ==\n"
            f"  /\\ DrainBlueActive\n"
            f"  /\\ DrainAccepting\n"
            f"  /\\ DrainBlueRoom\n"
            f"  /\\ blueConn' = blueConn + 1\n"
            f"  /\\ UNCHANGED <<activeSlot, greenConn, draining>>\n\n"
            f"CloseBlue ==\n"
            f"  /\\ blueConn > 0\n"
            f"  /\\ blueConn' = blueConn - 1\n"
            f"  /\\ UNCHANGED <<activeSlot, greenConn, draining>>\n\n"
            f"OpenGreen ==\n"
            f"  /\\ DrainGreenActive\n"
            f"  /\\ DrainAccepting\n"
            f"  /\\ DrainGreenRoom\n"
            f"  /\\ greenConn' = greenConn + 1\n"
            f"  /\\ UNCHANGED <<activeSlot, blueConn, draining>>\n\n"
            f"CloseGreen ==\n"
            f"  /\\ greenConn > 0\n"
            f"  /\\ greenConn' = greenConn - 1\n"
            f"  /\\ UNCHANGED <<activeSlot, blueConn, draining>>\n\n"
            f"StartDrain ==\n"
            f"  /\\ DrainAccepting\n"
            f"  /\\ draining' = TRUE\n"
            f"  /\\ UNCHANGED <<activeSlot, blueConn, greenConn>>\n\n"
            f"FlipSlot ==\n"
            f"  /\\ draining\n"
            f"  /\\ DrainActiveEmpty\n"
            f'  /\\ activeSlot\' = IF DrainBlueActive THEN "green" ELSE "blue"\n'
            f"  /\\ draining' = FALSE\n"
            f"  /\\ UNCHANGED <<blueConn, greenConn>>\n\n"
            f"Next == OpenBlue \\/ CloseBlue \\/ OpenGreen \\/ CloseGreen \\/ StartDrain \\/ FlipSlot\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"DrainSafety == DrainBlueIso /\\ DrainGreenIso\n"
            f"====\n"
        )
        desc = (
            f"Model a blue-green traffic router with connection drain and constant `MaxConn` (= {max_c}). "
            f"Variables: `activeSlot` in `{{\"blue\", \"green\"}}` (initially `\"blue\"`), `blueConn` and `greenConn` in `0..MaxConn` (initially 0), "
            f"`draining` in `BOOLEAN` (initially FALSE). Actions: `OpenBlue`/`OpenGreen` increment connections on the active slot when `~draining` and below `MaxConn`; "
            f"`CloseBlue`/`CloseGreen` decrement connections when positive; `StartDrain` sets `draining' = TRUE` when `~draining`; "
            f"`FlipSlot` switches `activeSlot` and clears `draining' = FALSE` only when `draining` and the current active slot has 0 connections. "
            f"Invariants: `TypeOK` and `DrainSafety == (activeSlot = \"blue\" => greenConn = 0) /\\ (activeSlot = \"green\" => blueConn = 0)`."
        )
        specs.append(Stage2Spec(8080 + idx, "train", mod, "train_blue_green_drain", desc, tla, cfg))

    # Family 10: train_rate_window_quota (5 parameterized tasks)
    for idx, (cap, epochs) in enumerate([(2, 2), (3, 2), (3, 3), (4, 2), (2, 3)], 1):
        mod = f"WindowQuota{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT Cap = {cap}\n"
            f"CONSTANT MaxEpoch = {epochs}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT QuotaSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS Cap, MaxEpoch\n"
            f"VARIABLES used, epoch, throttled\n"
            f"vars == <<used, epoch, throttled>>\n\n"
            f"QuotaUsedRange == 0..Cap\n"
            f"QuotaEpochRange == 0..MaxEpoch\n"
            f"QuotaUnthrottled == ~throttled\n"
            f"QuotaHasRoom == used < Cap\n"
            f"QuotaCanRoll == epoch < MaxEpoch\n"
            f"QuotaAtLastEpoch == epoch = MaxEpoch\n"
            f"QuotaBoundInv == used <= Cap\n"
            f"QuotaThrottleExact == throttled <=> used = Cap\n"
            f"QuotaInitUsed == used = 0\n"
            f"QuotaInitEpoch == epoch = 0\n"
            f"QuotaInitFlag == throttled = FALSE\n"
            f"QuotaStepUsed == used' = used + 1\n"
            f"QuotaNextThrot == throttled' = (used + 1 = Cap)\n"
            f"QuotaResetWin == used' = 0 /\\ throttled' = FALSE\n"
            f"QuotaKeepEpoch == UNCHANGED epoch\n"
            f"QuotaStepEpoch == epoch' = epoch + 1\n"
            f"QuotaZeroEpoch == epoch' = 0\n\n"
            f"TypeOK ==\n"
            f"  /\\ used \\in QuotaUsedRange\n"
            f"  /\\ epoch \\in QuotaEpochRange\n"
            f"  /\\ throttled \\in BOOLEAN\n\n"
            f"Init ==\n"
            f"  /\\ QuotaInitUsed\n"
            f"  /\\ QuotaInitEpoch\n"
            f"  /\\ QuotaInitFlag\n\n"
            f"AdmitReq ==\n"
            f"  /\\ QuotaUnthrottled\n"
            f"  /\\ QuotaHasRoom\n"
            f"  /\\ QuotaStepUsed\n"
            f"  /\\ QuotaNextThrot\n"
            f"  /\\ QuotaKeepEpoch\n\n"
            f"RollEpoch ==\n"
            f"  /\\ QuotaCanRoll\n"
            f"  /\\ QuotaStepEpoch\n"
            f"  /\\ QuotaResetWin\n\n"
            f"WrapCycle ==\n"
            f"  /\\ QuotaAtLastEpoch\n"
            f"  /\\ QuotaZeroEpoch\n"
            f"  /\\ QuotaResetWin\n\n"
            f"Next == AdmitReq \\/ RollEpoch \\/ WrapCycle\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"QuotaSafety == QuotaBoundInv /\\ QuotaThrottleExact\n"
            f"====\n"
        )
        desc = (
            f"Model a fixed-window request quota with constants `Cap` (= {cap}) and `MaxEpoch` (= {epochs}). "
            f"Variables: `used` in `0..Cap` (initially 0), `epoch` in `0..MaxEpoch` (initially 0), `throttled` in `BOOLEAN` (initially FALSE). "
            f"Actions: `AdmitReq` increments `used` and sets `throttled' = (used + 1 = Cap)` when `~throttled` and `used < Cap`; "
            f"`RollEpoch` advances `epoch` and resets `used' = 0, throttled' = FALSE` when `epoch < MaxEpoch`; "
            f"`WrapCycle` resets `epoch' = 0, used' = 0, throttled' = FALSE` when `epoch = MaxEpoch`. "
            f"Invariants: `TypeOK` and `QuotaSafety == (used <= Cap) /\\ (throttled <=> used = Cap)`."
        )
        specs.append(Stage2Spec(8090 + idx, "train", mod, "train_rate_window_quota", desc, tla, cfg))

    # Family 11: train_split_brain_quorum (5 parameterized tasks)
    for idx, max_round in enumerate([2, 3, 4, 2, 3], 1):
        mod = f"WitnessVote{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT MaxRound = {max_round}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT QuorumSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS MaxRound\n"
            f"VARIABLES round, witnessGrant, partitioned, committed\n"
            f"vars == <<round, witnessGrant, partitioned, committed>>\n\n"
            f"WitnessRoundRange == 0..MaxRound\n"
            f"WitnessUncommitted == ~committed\n"
            f"WitnessHealthy == ~partitioned\n"
            f"WitnessNotGranted == ~witnessGrant\n"
            f"WitnessQuorumMet == WitnessHealthy \\/ witnessGrant\n"
            f"WitnessCommitSafe == committed => WitnessQuorumMet\n"
            f"WitnessInitRound == round = 0\n"
            f"WitnessInitGrant == witnessGrant = FALSE\n"
            f"WitnessInitPart == partitioned = FALSE\n"
            f"WitnessInitComm == committed = FALSE\n"
            f"WitnessNextRoundVal == IF round < MaxRound THEN round + 1 ELSE 0\n"
            f"WitnessClearFlags == witnessGrant' = FALSE /\\ partitioned' = FALSE /\\ committed' = FALSE\n\n"
            f"TypeOK ==\n"
            f"  /\\ round \\in WitnessRoundRange\n"
            f"  /\\ witnessGrant \\in BOOLEAN\n"
            f"  /\\ partitioned \\in BOOLEAN\n"
            f"  /\\ committed \\in BOOLEAN\n\n"
            f"Init ==\n"
            f"  /\\ WitnessInitRound\n"
            f"  /\\ WitnessInitGrant\n"
            f"  /\\ WitnessInitPart\n"
            f"  /\\ WitnessInitComm\n\n"
            f"TriggerPartition ==\n"
            f"  /\\ WitnessHealthy\n"
            f"  /\\ WitnessUncommitted\n"
            f"  /\\ partitioned' = TRUE\n"
            f"  /\\ UNCHANGED <<round, witnessGrant, committed>>\n\n"
            f"HealPartition ==\n"
            f"  /\\ partitioned\n"
            f"  /\\ WitnessUncommitted\n"
            f"  /\\ partitioned' = FALSE\n"
            f"  /\\ UNCHANGED <<round, witnessGrant, committed>>\n\n"
            f"GrantWitness ==\n"
            f"  /\\ WitnessNotGranted\n"
            f"  /\\ WitnessUncommitted\n"
            f"  /\\ witnessGrant' = TRUE\n"
            f"  /\\ UNCHANGED <<round, partitioned, committed>>\n\n"
            f"CommitRound ==\n"
            f"  /\\ WitnessUncommitted\n"
            f"  /\\ WitnessQuorumMet\n"
            f"  /\\ committed' = TRUE\n"
            f"  /\\ UNCHANGED <<round, witnessGrant, partitioned>>\n\n"
            f"NextRound ==\n"
            f"  /\\ committed\n"
            f"  /\\ round' = WitnessNextRoundVal\n"
            f"  /\\ WitnessClearFlags\n\n"
            f"Next == TriggerPartition \\/ HealPartition \\/ GrantWitness \\/ CommitRound \\/ NextRound\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"QuorumSafety == WitnessCommitSafe\n"
            f"====\n"
        )
        desc = (
            f"Model a two-site witness tiebreaker quorum with constant `MaxRound` (= {max_round}). "
            f"Variables: `round` in `0..MaxRound` (initially 0), `witnessGrant`, `partitioned`, `committed` in `BOOLEAN` (all initially FALSE). "
            f"Actions: `TriggerPartition`/`HealPartition` toggle `partitioned` while `~committed`; `GrantWitness` sets `witnessGrant' = TRUE` while `~witnessGrant` and `~committed`; "
            f"`CommitRound` sets `committed' = TRUE` when `~committed` and `(~partitioned \\/ witnessGrant)`; "
            f"`NextRound` advances `round` modulo `MaxRound + 1` and resets the three booleans to FALSE when `committed`. "
            f"Invariants: `TypeOK` and `QuorumSafety == committed => (~partitioned \\/ witnessGrant)`."
        )
        specs.append(Stage2Spec(8100 + idx, "train", mod, "train_split_brain_quorum", desc, tla, cfg))

    # Family 12: train_idempotent_dedup_ledger (5 parameterized tasks)
    for idx, max_tx in enumerate([2, 3, 4, 2, 3], 1):
        mod = f"DedupLedger{idx}"
        cfg = (
            f"SPECIFICATION Spec\n"
            f"CONSTANT MaxTx = {max_tx}\n"
            f"INVARIANT TypeOK\n"
            f"INVARIANT LedgerSafety\n"
        )
        tla = (
            f"---- MODULE {mod} ----\n"
            f"EXTENDS Naturals\n"
            f"CONSTANTS MaxTx\n"
            f"VARIABLES seenCount, settled, balance\n"
            f"vars == <<seenCount, settled, balance>>\n\n"
            f"DedupTxDomain == 0..MaxTx\n"
            f"DedupCanRecord == seenCount < MaxTx\n"
            f"DedupCanSettle == settled < seenCount\n"
            f"DedupHasBalance == balance > 0\n"
            f"DedupAllSettled == settled = MaxTx\n"
            f"DedupNoOverSettle == settled <= seenCount\n"
            f"DedupConserveBal == settled + balance = MaxTx\n"
            f"DedupInitSeen == seenCount = 0\n"
            f"DedupInitSettled == settled = 0\n"
            f"DedupInitBal == balance = MaxTx\n"
            f"DedupStepSeen == seenCount' = seenCount + 1\n"
            f"DedupStepSettle == settled' = settled + 1 /\\ balance' = balance - 1\n"
            f"DedupZeroState == seenCount' = 0 /\\ settled' = 0 /\\ balance' = MaxTx\n\n"
            f"TypeOK ==\n"
            f"  /\\ seenCount \\in DedupTxDomain\n"
            f"  /\\ settled \\in DedupTxDomain\n"
            f"  /\\ balance \\in DedupTxDomain\n\n"
            f"Init ==\n"
            f"  /\\ DedupInitSeen\n"
            f"  /\\ DedupInitSettled\n"
            f"  /\\ DedupInitBal\n\n"
            f"RecordNewTx ==\n"
            f"  /\\ DedupCanRecord\n"
            f"  /\\ DedupStepSeen\n"
            f"  /\\ UNCHANGED <<settled, balance>>\n\n"
            f"SettleTx ==\n"
            f"  /\\ DedupCanSettle\n"
            f"  /\\ DedupHasBalance\n"
            f"  /\\ DedupStepSettle\n"
            f"  /\\ UNCHANGED seenCount\n\n"
            f"ResetLedger ==\n"
            f"  /\\ DedupAllSettled\n"
            f"  /\\ DedupZeroState\n\n"
            f"Next == RecordNewTx \\/ SettleTx \\/ ResetLedger\n"
            f"Spec == Init /\\ [][Next]_vars\n"
            f"LedgerSafety == DedupNoOverSettle /\\ DedupConserveBal\n"
            f"====\n"
        )
        desc = (
            f"Model an idempotent deduplication ledger with constant `MaxTx` (= {max_tx}). "
            f"Variables: `seenCount` in `0..MaxTx` (initially 0), `settled` in `0..MaxTx` (initially 0), `balance` in `0..MaxTx` (initially `MaxTx`). "
            f"Actions: `RecordNewTx` increments `seenCount` when `seenCount < MaxTx`; "
            f"`SettleTx` increments `settled` and decrements `balance` when `settled < seenCount` and `balance > 0`; "
            f"`ResetLedger` resets `seenCount' = 0, settled' = 0, balance' = MaxTx` when `settled = MaxTx`. "
            f"Invariants: `TypeOK` and `LedgerSafety == (settled <= seenCount) /\\ (settled + balance = MaxTx)`."
        )
        specs.append(Stage2Spec(8110 + idx, "train", mod, "train_idempotent_dedup_ledger", desc, tla, cfg))

    return specs


# =============================================================================
# PART 2: Post-d6719f4-Freeze TLASoundness-Eval-OOD (16 Specs, 8 Unseen Families)
# =============================================================================

TLASOUNDNESS_EVAL_OOD: list[Stage2Spec] = [
    # -------------------------------------------------------------------------
    # OOD Family 1: ood_bloom_compaction_tier
    # -------------------------------------------------------------------------
    Stage2Spec(
        spec_id=9301,
        split="eval_ood",
        module="SSTableCompaction",
        protocol_family="ood_bloom_compaction_tier",
        description=(
            "Model an LSM-tree two-level SSTable compactor with constant `MaxMem` (= 2). "
            "Variables: `memRuns` in `0..MaxMem` (initially 0), `l0Tables` in `0..MaxMem` (initially 0), "
            "`compacting` in `BOOLEAN` (initially FALSE), `tombstoneSafe` in `BOOLEAN` (initially TRUE). "
            "Actions: `WriteMem` increments `memRuns` when `memRuns < MaxMem`; "
            "`FlushL0` decrements `memRuns` and increments `l0Tables` when `memRuns > 0`, `l0Tables < MaxMem`, and `~compacting`; "
            "`BeginCompact` sets `compacting' = TRUE` and `tombstoneSafe' = FALSE` when `~compacting` and `l0Tables > 0`; "
            "`FinishCompact` decrements `l0Tables`, clears `compacting' = FALSE`, and restores `tombstoneSafe' = TRUE` when `compacting` and `l0Tables > 0`. "
            "Invariants: `TypeOK` and `CompactionSafety == (compacting => (l0Tables > 0 /\\ ~tombstoneSafe)) /\\ (~compacting => tombstoneSafe)`."
        ),
        tla_text=(
            "---- MODULE SSTableCompaction ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxMem\n"
            "VARIABLES memRuns, l0Tables, compacting, tombstoneSafe\n"
            "vars == <<memRuns, l0Tables, compacting, tombstoneSafe>>\n\n"
            "SstMemRange == 0..MaxMem\n"
            "SstL0Range == 0..MaxMem\n"
            "SstMemRoom == memRuns < MaxMem\n"
            "SstHasMem == memRuns > 0\n"
            "SstL0Room == l0Tables < MaxMem\n"
            "SstHasL0 == l0Tables > 0\n"
            "SstIdle == ~compacting\n"
            "SstActiveSafe == compacting => (SstHasL0 /\\ ~tombstoneSafe)\n"
            "SstIdleSafe == SstIdle => tombstoneSafe\n"
            "SstInitMem == memRuns = 0\n"
            "SstInitL0 == l0Tables = 0\n"
            "SstInitComp == compacting = FALSE\n"
            "SstInitTomb == tombstoneSafe = TRUE\n"
            "SstAddMem == memRuns' = memRuns + 1\n\n"
            "TypeOK ==\n"
            "  /\\ memRuns \\in SstMemRange\n"
            "  /\\ l0Tables \\in SstL0Range\n"
            "  /\\ compacting \\in BOOLEAN\n"
            "  /\\ tombstoneSafe \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ SstInitMem\n"
            "  /\\ SstInitL0\n"
            "  /\\ SstInitComp\n"
            "  /\\ SstInitTomb\n\n"
            "WriteMem ==\n"
            "  /\\ SstMemRoom\n"
            "  /\\ SstAddMem\n"
            "  /\\ UNCHANGED <<l0Tables, compacting, tombstoneSafe>>\n\n"
            "FlushL0 ==\n"
            "  /\\ SstHasMem\n"
            "  /\\ SstL0Room\n"
            "  /\\ SstIdle\n"
            "  /\\ memRuns' = memRuns - 1\n"
            "  /\\ l0Tables' = l0Tables + 1\n"
            "  /\\ UNCHANGED <<compacting, tombstoneSafe>>\n\n"
            "BeginCompact ==\n"
            "  /\\ SstIdle\n"
            "  /\\ SstHasL0\n"
            "  /\\ compacting' = TRUE\n"
            "  /\\ tombstoneSafe' = FALSE\n"
            "  /\\ UNCHANGED <<memRuns, l0Tables>>\n\n"
            "FinishCompact ==\n"
            "  /\\ compacting\n"
            "  /\\ SstHasL0\n"
            "  /\\ l0Tables' = l0Tables - 1\n"
            "  /\\ compacting' = FALSE\n"
            "  /\\ tombstoneSafe' = TRUE\n"
            "  /\\ UNCHANGED memRuns\n\n"
            "Next == WriteMem \\/ FlushL0 \\/ BeginCompact \\/ FinishCompact\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "CompactionSafety == SstActiveSafe /\\ SstIdleSafe\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT MaxMem = 2\nINVARIANT TypeOK\nINVARIANT CompactionSafety\n",
    ),
    Stage2Spec(
        spec_id=9302,
        split="eval_ood",
        module="TombstoneMergeSweep",
        protocol_family="ood_bloom_compaction_tier",
        description=(
            "Model a tiered tombstone garbage-collection sweep with constant `MaxTier` (= 2). "
            "Variables: `liveOld` in `0..MaxTier` (initially `MaxTier`), `tombstones` in `0..MaxTier` (initially 0), "
            "`purged` in `BOOLEAN` (initially FALSE). Actions: `MarkDelete` increments `tombstones` when `tombstones < MaxTier` and `~purged`; "
            "`DrainOldTier` decrements `liveOld` when `liveOld > 0` and `~purged`; "
            "`PurgeTombstones` clears `tombstones' = 0` and sets `purged' = TRUE` only when `liveOld = 0`, `tombstones > 0`, and `~purged`; "
            "`StartNewCycle` resets `liveOld' = MaxTier`, `tombstones' = 0`, `purged' = FALSE` when `purged`. "
            "Invariants: `TypeOK` and `SweepSafety == purged => (liveOld = 0 /\\ tombstones = 0)`."
        ),
        tla_text=(
            "---- MODULE TombstoneMergeSweep ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxTier\n"
            "VARIABLES liveOld, tombstones, purged\n"
            "vars == <<liveOld, tombstones, purged>>\n\n"
            "SweepTierRange == 0..MaxTier\n"
            "SweepNotPurged == ~purged\n"
            "SweepCanMark == tombstones < MaxTier\n"
            "SweepHasOld == liveOld > 0\n"
            "SweepOldDrained == liveOld = 0\n"
            "SweepHasTombs == tombstones > 0\n"
            "SweepCleanPurge == purged => (liveOld = 0 /\\ tombstones = 0)\n"
            "SweepInitOld == liveOld = MaxTier\n"
            "SweepInitTombs == tombstones = 0\n"
            "SweepInitPurged == purged = FALSE\n"
            "SweepAddTomb == tombstones' = tombstones + 1\n"
            "SweepDropOld == liveOld' = liveOld - 1\n\n"
            "TypeOK ==\n"
            "  /\\ liveOld \\in SweepTierRange\n"
            "  /\\ tombstones \\in SweepTierRange\n"
            "  /\\ purged \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ SweepInitOld\n"
            "  /\\ SweepInitTombs\n"
            "  /\\ SweepInitPurged\n\n"
            "MarkDelete ==\n"
            "  /\\ SweepNotPurged\n"
            "  /\\ SweepCanMark\n"
            "  /\\ SweepAddTomb\n"
            "  /\\ UNCHANGED <<liveOld, purged>>\n\n"
            "DrainOldTier ==\n"
            "  /\\ SweepNotPurged\n"
            "  /\\ SweepHasOld\n"
            "  /\\ SweepDropOld\n"
            "  /\\ UNCHANGED <<tombstones, purged>>\n\n"
            "PurgeTombstones ==\n"
            "  /\\ SweepNotPurged\n"
            "  /\\ SweepOldDrained\n"
            "  /\\ SweepHasTombs\n"
            "  /\\ tombstones' = 0\n"
            "  /\\ purged' = TRUE\n"
            "  /\\ UNCHANGED liveOld\n\n"
            "StartNewCycle ==\n"
            "  /\\ purged\n"
            "  /\\ liveOld' = MaxTier\n"
            "  /\\ tombstones' = 0\n"
            "  /\\ purged' = FALSE\n\n"
            "Next == MarkDelete \\/ DrainOldTier \\/ PurgeTombstones \\/ StartNewCycle\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "SweepSafety == SweepCleanPurge\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT MaxTier = 2\nINVARIANT TypeOK\nINVARIANT SweepSafety\n",
    ),
    # -------------------------------------------------------------------------
    # OOD Family 2: ood_raft_snapshot_install
    # -------------------------------------------------------------------------
    Stage2Spec(
        spec_id=9303,
        split="eval_ood",
        module="SnapshotChunkRelay",
        protocol_family="ood_raft_snapshot_install",
        description=(
            "Model a consensus snapshot-chunk installer with constants `TotalChunks` (= 3) and `MaxTerm` (= 2). "
            "Variables: `curTerm` in `1..MaxTerm` (initially 1), `snapTerm` in `0..MaxTerm` (initially 0), "
            "`chunksRecv` in `0..TotalChunks` (initially 0), `installed` in `BOOLEAN` (initially FALSE). "
            "Actions: `BeginInstall` starts a snapshot at `curTerm` (`snapTerm' = curTerm`, `chunksRecv' = 0`, `installed' = FALSE`) when `snapTerm = 0`; "
            "`RecvChunk` increments `chunksRecv` when `snapTerm = curTerm`, `~installed`, and `chunksRecv < TotalChunks`; "
            "`FinalizeSnap` sets `installed' = TRUE` when `snapTerm = curTerm`, `~installed`, and `chunksRecv = TotalChunks`; "
            "`AdvanceTerm` increments `curTerm` (or wraps `MaxTerm` to 1) and aborts/resets `snapTerm' = 0`, `chunksRecv' = 0`, `installed' = FALSE`. "
            "Invariants: `TypeOK` and `InstallSafety == (installed => (chunksRecv = TotalChunks /\\ snapTerm = curTerm)) /\\ (chunksRecv > 0 => snapTerm = curTerm)`."
        ),
        tla_text=(
            "---- MODULE SnapshotChunkRelay ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS TotalChunks, MaxTerm\n"
            "VARIABLES curTerm, snapTerm, chunksRecv, installed\n"
            "vars == <<curTerm, snapTerm, chunksRecv, installed>>\n\n"
            "SnapTermRange == 1..MaxTerm\n"
            "SnapOptTermRange == 0..MaxTerm\n"
            "SnapChunkRange == 0..TotalChunks\n"
            "SnapUnstarted == snapTerm = 0\n"
            "SnapMatchesCur == snapTerm = curTerm\n"
            "SnapPending == ~installed\n"
            "SnapMoreChunks == chunksRecv < TotalChunks\n"
            "SnapComplete == chunksRecv = TotalChunks\n"
            "SnapDoneSafe == installed => (SnapComplete /\\ SnapMatchesCur)\n"
            "SnapProgressSafe == chunksRecv > 0 => SnapMatchesCur\n"
            "SnapInitCur == curTerm = 1\n"
            "SnapInitSnap == snapTerm = 0\n"
            "SnapInitChunks == chunksRecv = 0\n"
            "SnapInitInst == installed = FALSE\n"
            "SnapNextTermVal == IF curTerm < MaxTerm THEN curTerm + 1 ELSE 1\n"
            "SnapResetState == snapTerm' = 0 /\\ chunksRecv' = 0 /\\ installed' = FALSE\n\n"
            "TypeOK ==\n"
            "  /\\ curTerm \\in SnapTermRange\n"
            "  /\\ snapTerm \\in SnapOptTermRange\n"
            "  /\\ chunksRecv \\in SnapChunkRange\n"
            "  /\\ installed \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ SnapInitCur\n"
            "  /\\ SnapInitSnap\n"
            "  /\\ SnapInitChunks\n"
            "  /\\ SnapInitInst\n\n"
            "BeginInstall ==\n"
            "  /\\ SnapUnstarted\n"
            "  /\\ snapTerm' = curTerm\n"
            "  /\\ chunksRecv' = 0\n"
            "  /\\ installed' = FALSE\n"
            "  /\\ UNCHANGED curTerm\n\n"
            "RecvChunk ==\n"
            "  /\\ SnapMatchesCur\n"
            "  /\\ SnapPending\n"
            "  /\\ SnapMoreChunks\n"
            "  /\\ chunksRecv' = chunksRecv + 1\n"
            "  /\\ UNCHANGED <<curTerm, snapTerm, installed>>\n\n"
            "FinalizeSnap ==\n"
            "  /\\ SnapMatchesCur\n"
            "  /\\ SnapPending\n"
            "  /\\ SnapComplete\n"
            "  /\\ installed' = TRUE\n"
            "  /\\ UNCHANGED <<curTerm, snapTerm, chunksRecv>>\n\n"
            "AdvanceTerm ==\n"
            "  /\\ curTerm' = SnapNextTermVal\n"
            "  /\\ SnapResetState\n\n"
            "Next == BeginInstall \\/ RecvChunk \\/ FinalizeSnap \\/ AdvanceTerm\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "InstallSafety == SnapDoneSafe /\\ SnapProgressSafe\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT TotalChunks = 3\nCONSTANT MaxTerm = 2\nINVARIANT TypeOK\nINVARIANT InstallSafety\n",
    ),
    Stage2Spec(
        spec_id=9304,
        split="eval_ood",
        module="LogCompactionAnchor",
        protocol_family="ood_raft_snapshot_install",
        description=(
            "Model a consensus log-truncation anchor with constant `MaxIdx` (= 3). "
            "Variables: `commitIdx` in `0..MaxIdx` (initially 0), `appliedIdx` in `0..MaxIdx` (initially 0), "
            "`snapIdx` in `0..MaxIdx` (initially 0). Actions: `AdvanceCommit` increments `commitIdx` when `commitIdx < MaxIdx`; "
            "`ApplyEntry` increments `appliedIdx` when `appliedIdx < commitIdx`; "
            "`TakeSnapshot` advances `snapIdx` by 1 when `snapIdx < appliedIdx`; "
            "`ResetAnchor` resets all three indices to 0 when `snapIdx = MaxIdx`. "
            "Invariants: `TypeOK` and `AnchorSafety == (snapIdx <= appliedIdx) /\\ (appliedIdx <= commitIdx)`."
        ),
        tla_text=(
            "---- MODULE LogCompactionAnchor ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxIdx\n"
            "VARIABLES commitIdx, appliedIdx, snapIdx\n"
            "vars == <<commitIdx, appliedIdx, snapIdx>>\n\n"
            "AnchorIdxDomain == 0..MaxIdx\n"
            "AnchorCanCommit == commitIdx < MaxIdx\n"
            "AnchorCanApply == appliedIdx < commitIdx\n"
            "AnchorCanSnap == snapIdx < appliedIdx\n"
            "AnchorAtCap == snapIdx = MaxIdx\n"
            "AnchorSnapOrder == snapIdx <= appliedIdx\n"
            "AnchorApplyOrder == appliedIdx <= commitIdx\n"
            "AnchorInitCommit == commitIdx = 0\n"
            "AnchorInitApplied == appliedIdx = 0\n"
            "AnchorInitSnap == snapIdx = 0\n"
            "AnchorIncCommit == commitIdx' = commitIdx + 1\n"
            "AnchorIncApplied == appliedIdx' = appliedIdx + 1\n"
            "AnchorIncSnap == snapIdx' = snapIdx + 1\n"
            "AnchorZeroAll == commitIdx' = 0 /\\ appliedIdx' = 0 /\\ snapIdx' = 0\n\n"
            "TypeOK ==\n"
            "  /\\ commitIdx \\in AnchorIdxDomain\n"
            "  /\\ appliedIdx \\in AnchorIdxDomain\n"
            "  /\\ snapIdx \\in AnchorIdxDomain\n\n"
            "Init ==\n"
            "  /\\ AnchorInitCommit\n"
            "  /\\ AnchorInitApplied\n"
            "  /\\ AnchorInitSnap\n\n"
            "AdvanceCommit ==\n"
            "  /\\ AnchorCanCommit\n"
            "  /\\ AnchorIncCommit\n"
            "  /\\ UNCHANGED <<appliedIdx, snapIdx>>\n\n"
            "ApplyEntry ==\n"
            "  /\\ AnchorCanApply\n"
            "  /\\ AnchorIncApplied\n"
            "  /\\ UNCHANGED <<commitIdx, snapIdx>>\n\n"
            "TakeSnapshot ==\n"
            "  /\\ AnchorCanSnap\n"
            "  /\\ AnchorIncSnap\n"
            "  /\\ UNCHANGED <<commitIdx, appliedIdx>>\n\n"
            "ResetAnchor ==\n"
            "  /\\ AnchorAtCap\n"
            "  /\\ AnchorZeroAll\n\n"
            "Next == AdvanceCommit \\/ ApplyEntry \\/ TakeSnapshot \\/ ResetAnchor\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "AnchorSafety == AnchorSnapOrder /\\ AnchorApplyOrder\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT MaxIdx = 3\nINVARIANT TypeOK\nINVARIANT AnchorSafety\n",
    ),
    # -------------------------------------------------------------------------
    # OOD Family 3: ood_crdt_pn_counter_sync
    # -------------------------------------------------------------------------
    Stage2Spec(
        spec_id=9305,
        split="eval_ood",
        module="PNCounterMerge",
        protocol_family="ood_crdt_pn_counter_sync",
        description=(
            "Model a bounded non-negative PN-Counter CRDT replica with constant `MaxStep` (= 3). "
            "Variables: `posA` in `0..MaxStep` (initially 0), `negA` in `0..MaxStep` (initially 0), "
            "`peerPos` in `0..MaxStep` (initially 0). Actions: `IncLocal` increments `posA` when `posA < MaxStep`; "
            "`DecLocal` increments `negA` only when `negA < posA`; "
            "`SyncToPeer` sets `peerPos' = posA` when `peerPos < posA`; "
            "`WrapCounters` resets `posA' = 0`, `negA' = 0`, `peerPos' = 0` when `peerPos = MaxStep` and `negA = MaxStep`. "
            "Invariants: `TypeOK` and `CRDTSafety == (negA <= posA) /\\ (peerPos <= posA)`."
        ),
        tla_text=(
            "---- MODULE PNCounterMerge ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxStep\n"
            "VARIABLES posA, negA, peerPos\n"
            "vars == <<posA, negA, peerPos>>\n\n"
            "PnStepDomain == 0..MaxStep\n"
            "PnCanInc == posA < MaxStep\n"
            "PnCanDec == negA < posA\n"
            "PnPeerBehind == peerPos < posA\n"
            "PnReadyWrap == peerPos = MaxStep /\\ negA = MaxStep\n"
            "PnNonNegInv == negA <= posA\n"
            "PnPeerBoundInv == peerPos <= posA\n"
            "PnInitPos == posA = 0\n"
            "PnInitNeg == negA = 0\n"
            "PnInitPeer == peerPos = 0\n"
            "PnStepPos == posA' = posA + 1\n"
            "PnStepNeg == negA' = negA + 1\n"
            "PnZeroAll == posA' = 0 /\\ negA' = 0 /\\ peerPos' = 0\n\n"
            "TypeOK ==\n"
            "  /\\ posA \\in PnStepDomain\n"
            "  /\\ negA \\in PnStepDomain\n"
            "  /\\ peerPos \\in PnStepDomain\n\n"
            "Init ==\n"
            "  /\\ PnInitPos\n"
            "  /\\ PnInitNeg\n"
            "  /\\ PnInitPeer\n\n"
            "IncLocal ==\n"
            "  /\\ PnCanInc\n"
            "  /\\ PnStepPos\n"
            "  /\\ UNCHANGED <<negA, peerPos>>\n\n"
            "DecLocal ==\n"
            "  /\\ PnCanDec\n"
            "  /\\ PnStepNeg\n"
            "  /\\ UNCHANGED <<posA, peerPos>>\n\n"
            "SyncToPeer ==\n"
            "  /\\ PnPeerBehind\n"
            "  /\\ peerPos' = posA\n"
            "  /\\ UNCHANGED <<posA, negA>>\n\n"
            "WrapCounters ==\n"
            "  /\\ PnReadyWrap\n"
            "  /\\ PnZeroAll\n\n"
            "Next == IncLocal \\/ DecLocal \\/ SyncToPeer \\/ WrapCounters\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "CRDTSafety == PnNonNegInv /\\ PnPeerBoundInv\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT MaxStep = 3\nINVARIANT TypeOK\nINVARIANT CRDTSafety\n",
    ),
    Stage2Spec(
        spec_id=9306,
        split="eval_ood",
        module="BoundedGSetReconcile",
        protocol_family="ood_crdt_pn_counter_sync",
        description=(
            "Model two grow-only set replicas over `1..MaxElem` (`MaxElem = 2`) with anti-entropy merge and epoch reset. "
            "Variables: `setA` and `setB` in `SUBSET (1..MaxElem)` (both initially `{}`), `converged` in `BOOLEAN` (initially TRUE). "
            "Actions: `AddA` adds an element `e \\in 1..MaxElem` not in `setA` to `setA` and updates `converged' = (setA \\cup {e} = setB)`; "
            "`AddB` adds an element `e \\in 1..MaxElem` not in `setB` to `setB` and updates `converged' = (setA = setB \\cup {e})`; "
            "`MergeBoth` sets `setA' = setA \\cup setB`, `setB' = setA \\cup setB`, and `converged' = TRUE` when `setA /= setB`; "
            "`ResetSets` clears `setA' = {}`, `setB' = {}`, `converged' = TRUE` when `setA = 1..MaxElem` and `setB = 1..MaxElem`. "
            "Invariants: `TypeOK` and `MergeSafety == converged <=> (setA = setB)`."
        ),
        tla_text=(
            "---- MODULE BoundedGSetReconcile ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxElem\n"
            "VARIABLES setA, setB, converged\n"
            "vars == <<setA, setB, converged>>\n\n"
            "GSetUniverse == 1..MaxElem\n"
            "GSetPower == SUBSET GSetUniverse\n"
            "GSetDiverged == setA /= setB\n"
            "GSetUnionVal == setA \\cup setB\n"
            "GSetBothFull == setA = GSetUniverse /\\ setB = GSetUniverse\n"
            "GSetFlagExact == converged <=> (setA = setB)\n\n"
            "TypeOK ==\n"
            "  /\\ setA \\in GSetPower\n"
            "  /\\ setB \\in GSetPower\n"
            "  /\\ converged \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ setA = {}\n"
            "  /\\ setB = {}\n"
            "  /\\ converged = TRUE\n\n"
            "AddA ==\n"
            "  \\E e \\in GSetUniverse :\n"
            "    /\\ e \\notin setA\n"
            "    /\\ setA' = setA \\cup {e}\n"
            "    /\\ converged' = (setA \\cup {e} = setB)\n"
            "    /\\ UNCHANGED setB\n\n"
            "AddB ==\n"
            "  \\E e \\in GSetUniverse :\n"
            "    /\\ e \\notin setB\n"
            "    /\\ setB' = setB \\cup {e}\n"
            "    /\\ converged' = (setA = setB \\cup {e})\n"
            "    /\\ UNCHANGED setA\n\n"
            "MergeBoth ==\n"
            "  /\\ GSetDiverged\n"
            "  /\\ setA' = GSetUnionVal\n"
            "  /\\ setB' = GSetUnionVal\n"
            "  /\\ converged' = TRUE\n\n"
            "ResetSets ==\n"
            "  /\\ GSetBothFull\n"
            "  /\\ setA' = {}\n"
            "  /\\ setB' = {}\n"
            "  /\\ converged' = TRUE\n\n"
            "Next == AddA \\/ AddB \\/ MergeBoth \\/ ResetSets\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "MergeSafety == GSetFlagExact\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT MaxElem = 2\nINVARIANT TypeOK\nINVARIANT MergeSafety\n",
    ),
    # -------------------------------------------------------------------------
    # OOD Family 4: ood_consensus_viewchange_cert
    # -------------------------------------------------------------------------
    Stage2Spec(
        spec_id=9307,
        split="eval_ood",
        module="ViewChangeQuorum",
        protocol_family="ood_consensus_viewchange_cert",
        description=(
            "Model a BFT view-change certificate tracker with constant `MaxView` (= 3). "
            "Variables: `curView` in `0..MaxView` (initially 0), `lockedView` in `0..MaxView` (initially 0), "
            "`vcReady` in `BOOLEAN` (initially FALSE). Actions: `LockCert` sets `lockedView' = curView` when `lockedView < curView` and `~vcReady`; "
            "`StartViewChange` sets `vcReady' = TRUE` when `~vcReady` and `curView < MaxView`; "
            "`InstallNewView` increments `curView` and clears `vcReady' = FALSE` when `vcReady` and `curView < MaxView`; "
            "`ResetViews` resets `curView' = 0`, `lockedView' = 0`, `vcReady' = FALSE` when `curView = MaxView` and `~vcReady`. "
            "Invariants: `TypeOK` and `ViewSafety == (lockedView <= curView) /\\ (vcReady => curView < MaxView)`."
        ),
        tla_text=(
            "---- MODULE ViewChangeQuorum ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxView\n"
            "VARIABLES curView, lockedView, vcReady\n"
            "vars == <<curView, lockedView, vcReady>>\n\n"
            "VcViewDomain == 0..MaxView\n"
            "VcNotChanging == ~vcReady\n"
            "VcCanLock == lockedView < curView\n"
            "VcBelowMax == curView < MaxView\n"
            "VcAtMax == curView = MaxView\n"
            "VcLockOrder == lockedView <= curView\n"
            "VcPendingBound == vcReady => VcBelowMax\n\n"
            "TypeOK ==\n"
            "  /\\ curView \\in VcViewDomain\n"
            "  /\\ lockedView \\in VcViewDomain\n"
            "  /\\ vcReady \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ curView = 0\n"
            "  /\\ lockedView = 0\n"
            "  /\\ vcReady = FALSE\n\n"
            "LockCert ==\n"
            "  /\\ VcNotChanging\n"
            "  /\\ VcCanLock\n"
            "  /\\ lockedView' = curView\n"
            "  /\\ UNCHANGED <<curView, vcReady>>\n\n"
            "StartViewChange ==\n"
            "  /\\ VcNotChanging\n"
            "  /\\ VcBelowMax\n"
            "  /\\ vcReady' = TRUE\n"
            "  /\\ UNCHANGED <<curView, lockedView>>\n\n"
            "InstallNewView ==\n"
            "  /\\ vcReady\n"
            "  /\\ VcBelowMax\n"
            "  /\\ curView' = curView + 1\n"
            "  /\\ vcReady' = FALSE\n"
            "  /\\ UNCHANGED lockedView\n\n"
            "ResetViews ==\n"
            "  /\\ VcAtMax\n"
            "  /\\ VcNotChanging\n"
            "  /\\ curView' = 0\n"
            "  /\\ lockedView' = 0\n"
            "  /\\ vcReady' = FALSE\n\n"
            "Next == LockCert \\/ StartViewChange \\/ InstallNewView \\/ ResetViews\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "ViewSafety == VcLockOrder /\\ VcPendingBound\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT MaxView = 3\nINVARIANT TypeOK\nINVARIANT ViewSafety\n",
    ),
    Stage2Spec(
        spec_id=9308,
        split="eval_ood",
        module="PrepareCommitFence",
        protocol_family="ood_consensus_viewchange_cert",
        description=(
            "Model a 3-phase prepare/precommit/commit certificate gate with constant `QuorumSize` (= 2). "
            "Variables: `prepVotes` in `0..QuorumSize` (initially 0), `phase` in `{{\"idle\", \"prepared\", \"committed\"}}` (initially `\"idle\"`). "
            "Actions: `AddPrepVote` increments `prepVotes` when `phase = \"idle\"` and `prepVotes < QuorumSize`; "
            "`FormPrepareCert` moves `phase` from `\"idle\"` to `\"prepared\"` when `prepVotes = QuorumSize`; "
            "`CommitCert` moves `phase` from `\"prepared\"` to `\"committed\"` when `prepVotes = QuorumSize`; "
            "`ResetRound` resets `prepVotes' = 0` and `phase' = \"idle\"` when `phase = \"committed\"`. "
            "Invariants: `TypeOK` and `CertSafety == (phase /= \"idle\") => (prepVotes = QuorumSize)`."
        ),
        tla_text=(
            "---- MODULE PrepareCommitFence ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS QuorumSize\n"
            "VARIABLES prepVotes, phase\n"
            "vars == <<prepVotes, phase>>\n\n"
            "FenceVoteDomain == 0..QuorumSize\n"
            'FencePhases == {"idle", "prepared", "committed"}\n'
            'FenceIsIdle == phase = "idle"\n'
            'FenceIsPrepared == phase = "prepared"\n'
            'FenceIsCommitted == phase = "committed"\n'
            "FenceNeedVotes == prepVotes < QuorumSize\n"
            "FenceHasQuorum == prepVotes = QuorumSize\n"
            'FenceNonIdleSafe == (phase /= "idle") => FenceHasQuorum\n\n'
            "TypeOK ==\n"
            "  /\\ prepVotes \\in FenceVoteDomain\n"
            "  /\\ phase \\in FencePhases\n\n"
            "Init ==\n"
            "  /\\ prepVotes = 0\n"
            '  /\\ phase = "idle"\n\n'
            "AddPrepVote ==\n"
            "  /\\ FenceIsIdle\n"
            "  /\\ FenceNeedVotes\n"
            "  /\\ prepVotes' = prepVotes + 1\n"
            "  /\\ UNCHANGED phase\n\n"
            "FormPrepareCert ==\n"
            "  /\\ FenceIsIdle\n"
            "  /\\ FenceHasQuorum\n"
            '  /\\ phase\' = "prepared"\n'
            "  /\\ UNCHANGED prepVotes\n\n"
            "CommitCert ==\n"
            "  /\\ FenceIsPrepared\n"
            "  /\\ FenceHasQuorum\n"
            '  /\\ phase\' = "committed"\n'
            "  /\\ UNCHANGED prepVotes\n\n"
            "ResetRound ==\n"
            "  /\\ FenceIsCommitted\n"
            "  /\\ prepVotes' = 0\n"
            '  /\\ phase\' = "idle"\n\n'
            "Next == AddPrepVote \\/ FormPrepareCert \\/ CommitCert \\/ ResetRound\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "CertSafety == FenceNonIdleSafe\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT QuorumSize = 2\nINVARIANT TypeOK\nINVARIANT CertSafety\n",
    ),
    # -------------------------------------------------------------------------
    # OOD Family 5: ood_memory_arena_refcount
    # -------------------------------------------------------------------------
    Stage2Spec(
        spec_id=9309,
        split="eval_ood",
        module="ArenaEpochReclaim",
        protocol_family="ood_memory_arena_refcount",
        description=(
            "Model epoch-based safe memory arena reclamation with constant `MaxThreads` (= 3). "
            "Variables: `pinned` in `0..MaxThreads` (initially 0), `retired` in `BOOLEAN` (initially FALSE), "
            "`reclaimed` in `BOOLEAN` (initially FALSE). Actions: `PinArena` increments `pinned` when `~retired`, `~reclaimed`, and `pinned < MaxThreads`; "
            "`UnpinArena` decrements `pinned` when `pinned > 0`; "
            "`RetireArena` sets `retired' = TRUE` when `~retired` and `~reclaimed`; "
            "`ReclaimArena` sets `reclaimed' = TRUE` only when `retired`, `~reclaimed`, and `pinned = 0`; "
            "`ReuseArena` clears `retired' = FALSE` and `reclaimed' = FALSE` when `reclaimed`. "
            "Invariants: `TypeOK` and `ReclaimSafety == (reclaimed => (retired /\\ pinned = 0)) /\\ (pinned > 0 => ~reclaimed)`."
        ),
        tla_text=(
            "---- MODULE ArenaEpochReclaim ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxThreads\n"
            "VARIABLES pinned, retired, reclaimed\n"
            "vars == <<pinned, retired, reclaimed>>\n\n"
            "ArenaPinDomain == 0..MaxThreads\n"
            "ArenaLive == ~retired /\\ ~reclaimed\n"
            "ArenaCanPin == pinned < MaxThreads\n"
            "ArenaHasPins == pinned > 0\n"
            "ArenaZeroPins == pinned = 0\n"
            "ArenaReclaimInv == reclaimed => (retired /\\ ArenaZeroPins)\n"
            "ArenaPinnedAlive == ArenaHasPins => ~reclaimed\n"
            "ArenaInitPin == pinned = 0\n"
            "ArenaInitRet == retired = FALSE\n"
            "ArenaInitRec == reclaimed = FALSE\n"
            "ArenaIncPin == pinned' = pinned + 1\n"
            "ArenaDecPin == pinned' = pinned - 1\n\n"
            "TypeOK ==\n"
            "  /\\ pinned \\in ArenaPinDomain\n"
            "  /\\ retired \\in BOOLEAN\n"
            "  /\\ reclaimed \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ ArenaInitPin\n"
            "  /\\ ArenaInitRet\n"
            "  /\\ ArenaInitRec\n\n"
            "PinArena ==\n"
            "  /\\ ArenaLive\n"
            "  /\\ ArenaCanPin\n"
            "  /\\ ArenaIncPin\n"
            "  /\\ UNCHANGED <<retired, reclaimed>>\n\n"
            "UnpinArena ==\n"
            "  /\\ ArenaHasPins\n"
            "  /\\ ArenaDecPin\n"
            "  /\\ UNCHANGED <<retired, reclaimed>>\n\n"
            "RetireArena ==\n"
            "  /\\ ArenaLive\n"
            "  /\\ retired' = TRUE\n"
            "  /\\ UNCHANGED <<pinned, reclaimed>>\n\n"
            "ReclaimArena ==\n"
            "  /\\ retired\n"
            "  /\\ ~reclaimed\n"
            "  /\\ ArenaZeroPins\n"
            "  /\\ reclaimed' = TRUE\n"
            "  /\\ UNCHANGED <<pinned, retired>>\n\n"
            "ReuseArena ==\n"
            "  /\\ reclaimed\n"
            "  /\\ retired' = FALSE\n"
            "  /\\ reclaimed' = FALSE\n"
            "  /\\ UNCHANGED pinned\n\n"
            "Next == PinArena \\/ UnpinArena \\/ RetireArena \\/ ReclaimArena \\/ ReuseArena\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "ReclaimSafety == ArenaReclaimInv /\\ ArenaPinnedAlive\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT MaxThreads = 3\nINVARIANT TypeOK\nINVARIANT ReclaimSafety\n",
    ),
    Stage2Spec(
        spec_id=9310,
        split="eval_ood",
        module="SlabBorrowGuard",
        protocol_family="ood_memory_arena_refcount",
        description=(
            "Model a Rust-style shared/mutable memory slab borrow checker with constant `MaxBorrows` (= 3). "
            "Variables: `sharedRefs` in `0..MaxBorrows` (initially 0), `mutBorrow` in `BOOLEAN` (initially FALSE), "
            "`freed` in `BOOLEAN` (initially FALSE). Actions: `BorrowShared` increments `sharedRefs` when `~mutBorrow`, `~freed`, and `sharedRefs < MaxBorrows`; "
            "`DropShared` decrements `sharedRefs` when `sharedRefs > 0`; "
            "`BorrowMut` sets `mutBorrow' = TRUE` when `~mutBorrow`, `~freed`, and `sharedRefs = 0`; "
            "`DropMut` clears `mutBorrow' = FALSE` when `mutBorrow`; "
            "`FreeSlab` sets `freed' = TRUE` when `~freed`, `~mutBorrow`, and `sharedRefs = 0`; "
            "`AllocSlab` clears `freed' = FALSE` when `freed`. "
            "Invariants: `TypeOK` and `BorrowSafety == (mutBorrow => (sharedRefs = 0 /\\ ~freed)) /\\ (freed => (sharedRefs = 0 /\\ ~mutBorrow))`."
        ),
        tla_text=(
            "---- MODULE SlabBorrowGuard ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxBorrows\n"
            "VARIABLES sharedRefs, mutBorrow, freed\n"
            "vars == <<sharedRefs, mutBorrow, freed>>\n\n"
            "SlabRefDomain == 0..MaxBorrows\n"
            "SlabUnaliasedLive == ~mutBorrow /\\ ~freed\n"
            "SlabRefRoom == sharedRefs < MaxBorrows\n"
            "SlabHasShared == sharedRefs > 0\n"
            "SlabZeroShared == sharedRefs = 0\n"
            "SlabMutExcl == mutBorrow => (SlabZeroShared /\\ ~freed)\n"
            "SlabFreeClean == freed => (SlabZeroShared /\\ ~mutBorrow)\n"
            "SlabInitShared == sharedRefs = 0\n"
            "SlabInitMut == mutBorrow = FALSE\n"
            "SlabInitFreed == freed = FALSE\n"
            "SlabIncShared == sharedRefs' = sharedRefs + 1\n"
            "SlabDecShared == sharedRefs' = sharedRefs - 1\n\n"
            "TypeOK ==\n"
            "  /\\ sharedRefs \\in SlabRefDomain\n"
            "  /\\ mutBorrow \\in BOOLEAN\n"
            "  /\\ freed \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ SlabInitShared\n"
            "  /\\ SlabInitMut\n"
            "  /\\ SlabInitFreed\n\n"
            "BorrowShared ==\n"
            "  /\\ SlabUnaliasedLive\n"
            "  /\\ SlabRefRoom\n"
            "  /\\ SlabIncShared\n"
            "  /\\ UNCHANGED <<mutBorrow, freed>>\n\n"
            "DropShared ==\n"
            "  /\\ SlabHasShared\n"
            "  /\\ SlabDecShared\n"
            "  /\\ UNCHANGED <<mutBorrow, freed>>\n\n"
            "BorrowMut ==\n"
            "  /\\ SlabUnaliasedLive\n"
            "  /\\ SlabZeroShared\n"
            "  /\\ mutBorrow' = TRUE\n"
            "  /\\ UNCHANGED <<sharedRefs, freed>>\n\n"
            "DropMut ==\n"
            "  /\\ mutBorrow\n"
            "  /\\ mutBorrow' = FALSE\n"
            "  /\\ UNCHANGED <<sharedRefs, freed>>\n\n"
            "FreeSlab ==\n"
            "  /\\ SlabUnaliasedLive\n"
            "  /\\ SlabZeroShared\n"
            "  /\\ freed' = TRUE\n"
            "  /\\ UNCHANGED <<sharedRefs, mutBorrow>>\n\n"
            "AllocSlab ==\n"
            "  /\\ freed\n"
            "  /\\ freed' = FALSE\n"
            "  /\\ UNCHANGED <<sharedRefs, mutBorrow>>\n\n"
            "Next == BorrowShared \\/ DropShared \\/ BorrowMut \\/ DropMut \\/ FreeSlab \\/ AllocSlab\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "BorrowSafety == SlabMutExcl /\\ SlabFreeClean\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT MaxBorrows = 3\nINVARIANT TypeOK\nINVARIANT BorrowSafety\n",
    ),
    # -------------------------------------------------------------------------
    # OOD Family 6: ood_distributed_escrow_swap
    # -------------------------------------------------------------------------
    Stage2Spec(
        spec_id=9311,
        split="eval_ood",
        module="AtomicEscrowVault",
        protocol_family="ood_distributed_escrow_swap",
        description=(
            "Model an atomic escrow vault with constant `Deposit` (= 2). "
            "Variables: `buyerBal`, `vaultBal`, `sellerBal` in `0..Deposit` (initially `Deposit`, `0`, `0`), "
            "`status` in `{{\"open\", \"locked\", \"released\", \"refunded\"}}` (initially `\"open\"`). "
            "Actions: `LockFunds` moves `Deposit` from `buyerBal` to `vaultBal` and sets `status' = \"locked\"` when `status = \"open\"` and `buyerBal = Deposit`; "
            "`ReleaseSeller` moves `Deposit` from `vaultBal` to `sellerBal` and sets `status' = \"released\"` when `status = \"locked\"` and `vaultBal = Deposit`; "
            "`RefundBuyer` moves `Deposit` from `vaultBal` back to `buyerBal` and sets `status' = \"refunded\"` when `status = \"locked\"` and `vaultBal = Deposit`; "
            "`ResetEscrow` restores initial balances and `status' = \"open\"` when `status \\in {{\"released\", \"refunded\"}}`. "
            "Invariants: `TypeOK` and `EscrowSafety == (buyerBal + vaultBal + sellerBal = Deposit) /\\ (status = \"locked\" => vaultBal = Deposit)`."
        ),
        tla_text=(
            "---- MODULE AtomicEscrowVault ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS Deposit\n"
            "VARIABLES buyerBal, vaultBal, sellerBal, status\n"
            "vars == <<buyerBal, vaultBal, sellerBal, status>>\n\n"
            "EscrowBalDomain == 0..Deposit\n"
            'EscrowStatuses == {"open", "locked", "released", "refunded"}\n'
            'EscrowIsOpen == status = "open"\n'
            'EscrowIsLocked == status = "locked"\n'
            'EscrowIsTerminal == status \\in {"released", "refunded"}\n'
            "EscrowBuyerFunded == buyerBal = Deposit\n"
            "EscrowVaultFunded == vaultBal = Deposit\n"
            "EscrowConserveSum == buyerBal + vaultBal + sellerBal = Deposit\n"
            "EscrowLockFunded == EscrowIsLocked => EscrowVaultFunded\n\n"
            "TypeOK ==\n"
            "  /\\ buyerBal \\in EscrowBalDomain\n"
            "  /\\ vaultBal \\in EscrowBalDomain\n"
            "  /\\ sellerBal \\in EscrowBalDomain\n"
            "  /\\ status \\in EscrowStatuses\n\n"
            "Init ==\n"
            "  /\\ buyerBal = Deposit\n"
            "  /\\ vaultBal = 0\n"
            "  /\\ sellerBal = 0\n"
            '  /\\ status = "open"\n\n'
            "LockFunds ==\n"
            "  /\\ EscrowIsOpen\n"
            "  /\\ EscrowBuyerFunded\n"
            "  /\\ buyerBal' = 0\n"
            "  /\\ vaultBal' = Deposit\n"
            '  /\\ status\' = "locked"\n'
            "  /\\ UNCHANGED sellerBal\n\n"
            "ReleaseSeller ==\n"
            "  /\\ EscrowIsLocked\n"
            "  /\\ EscrowVaultFunded\n"
            "  /\\ vaultBal' = 0\n"
            "  /\\ sellerBal' = Deposit\n"
            '  /\\ status\' = "released"\n'
            "  /\\ UNCHANGED buyerBal\n\n"
            "RefundBuyer ==\n"
            "  /\\ EscrowIsLocked\n"
            "  /\\ EscrowVaultFunded\n"
            "  /\\ vaultBal' = 0\n"
            "  /\\ buyerBal' = Deposit\n"
            '  /\\ status\' = "refunded"\n'
            "  /\\ UNCHANGED sellerBal\n\n"
            "ResetEscrow ==\n"
            "  /\\ EscrowIsTerminal\n"
            "  /\\ buyerBal' = Deposit\n"
            "  /\\ vaultBal' = 0\n"
            "  /\\ sellerBal' = 0\n"
            '  /\\ status\' = "open"\n\n'
            "Next == LockFunds \\/ ReleaseSeller \\/ RefundBuyer \\/ ResetEscrow\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "EscrowSafety == EscrowConserveSum /\\ EscrowLockFunded\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT Deposit = 2\nINVARIANT TypeOK\nINVARIANT EscrowSafety\n",
    ),
    Stage2Spec(
        spec_id=9312,
        split="eval_ood",
        module="HashedTimelockBridge",
        protocol_family="ood_distributed_escrow_swap",
        description=(
            "Model a Hashed Timelock Contract (HTLC) cross-chain bridge with constant `Timeout` (= 3). "
            "Variables: `clock` in `0..Timeout` (initially 0), `secretRevealed` in `BOOLEAN` (initially FALSE), "
            "`outcome` in `{{\"locked\", \"claimed\", \"expired\"}}` (initially `\"locked\"`). "
            "Actions: `TickClock` increments `clock` when `outcome = \"locked\"` and `clock < Timeout`; "
            "`RevealSecret` sets `secretRevealed' = TRUE` when `outcome = \"locked\"`, `~secretRevealed`, and `clock < Timeout`; "
            "`ClaimHTLC` sets `outcome' = \"claimed\"` when `outcome = \"locked\"`, `secretRevealed`, and `clock < Timeout`; "
            "`ExpireRefund` sets `outcome' = \"expired\"` when `outcome = \"locked\"` and `clock = Timeout`; "
            "`ResetBridge` restores `clock' = 0`, `secretRevealed' = FALSE`, `outcome' = \"locked\"` when `outcome /= \"locked\"`. "
            "Invariants: `TypeOK` and `HTLCSafety == (outcome = \"claimed\" => (secretRevealed /\\ clock < Timeout)) /\\ (outcome = \"expired\" => clock = Timeout)`."
        ),
        tla_text=(
            "---- MODULE HashedTimelockBridge ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS Timeout\n"
            "VARIABLES clock, secretRevealed, outcome\n"
            "vars == <<clock, secretRevealed, outcome>>\n\n"
            "HtlcClockDomain == 0..Timeout\n"
            'HtlcOutcomes == {"locked", "claimed", "expired"}\n'
            'HtlcLocked == outcome = "locked"\n'
            'HtlcSettled == outcome /= "locked"\n'
            "HtlcBeforeExpiry == clock < Timeout\n"
            "HtlcAtExpiry == clock = Timeout\n"
            'HtlcClaimSafe == outcome = "claimed" => (secretRevealed /\\ HtlcBeforeExpiry)\n'
            'HtlcExpireSafe == outcome = "expired" => HtlcAtExpiry\n\n'
            "TypeOK ==\n"
            "  /\\ clock \\in HtlcClockDomain\n"
            "  /\\ secretRevealed \\in BOOLEAN\n"
            "  /\\ outcome \\in HtlcOutcomes\n\n"
            "Init ==\n"
            "  /\\ clock = 0\n"
            "  /\\ secretRevealed = FALSE\n"
            '  /\\ outcome = "locked"\n\n'
            "TickClock ==\n"
            "  /\\ HtlcLocked\n"
            "  /\\ HtlcBeforeExpiry\n"
            "  /\\ clock' = clock + 1\n"
            "  /\\ UNCHANGED <<secretRevealed, outcome>>\n\n"
            "RevealSecret ==\n"
            "  /\\ HtlcLocked\n"
            "  /\\ ~secretRevealed\n"
            "  /\\ HtlcBeforeExpiry\n"
            "  /\\ secretRevealed' = TRUE\n"
            "  /\\ UNCHANGED <<clock, outcome>>\n\n"
            "ClaimHTLC ==\n"
            "  /\\ HtlcLocked\n"
            "  /\\ secretRevealed\n"
            "  /\\ HtlcBeforeExpiry\n"
            '  /\\ outcome\' = "claimed"\n'
            "  /\\ UNCHANGED <<clock, secretRevealed>>\n\n"
            "ExpireRefund ==\n"
            "  /\\ HtlcLocked\n"
            "  /\\ HtlcAtExpiry\n"
            '  /\\ outcome\' = "expired"\n'
            "  /\\ UNCHANGED <<clock, secretRevealed>>\n\n"
            "ResetBridge ==\n"
            "  /\\ HtlcSettled\n"
            "  /\\ clock' = 0\n"
            "  /\\ secretRevealed' = FALSE\n"
            '  /\\ outcome\' = "locked"\n\n'
            "Next == TickClock \\/ RevealSecret \\/ ClaimHTLC \\/ ExpireRefund \\/ ResetBridge\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "HTLCSafety == HtlcClaimSafe /\\ HtlcExpireSafe\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT Timeout = 3\nINVARIANT TypeOK\nINVARIANT HTLCSafety\n",
    ),
    # -------------------------------------------------------------------------
    # OOD Family 7: ood_gpu_kv_paged_block
    # -------------------------------------------------------------------------
    Stage2Spec(
        spec_id=9313,
        split="eval_ood",
        module="PagedBlockAlloc",
        protocol_family="ood_gpu_kv_paged_block",
        description=(
            "Model a paged KV-cache physical block pool with constant `TotalBlocks` (= 3). "
            "Variables: `freeBlocks` in `0..TotalBlocks` (initially `TotalBlocks`), `activeBlocks` in `0..TotalBlocks` (initially 0), "
            "`swappedBlocks` in `0..TotalBlocks` (initially 0). Actions: `AllocBlock` moves 1 block from `freeBlocks` to `activeBlocks` when `freeBlocks > 0`; "
            "`SwapOut` moves 1 block from `activeBlocks` to `swappedBlocks` when `activeBlocks > 0`; "
            "`SwapIn` moves 1 block from `swappedBlocks` to `activeBlocks` when `swappedBlocks > 0`; "
            "`ReleaseActive` moves 1 block from `activeBlocks` to `freeBlocks` when `activeBlocks > 0`. "
            "Invariants: `TypeOK` and `PoolConservation == freeBlocks + activeBlocks + swappedBlocks = TotalBlocks`."
        ),
        tla_text=(
            "---- MODULE PagedBlockAlloc ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS TotalBlocks\n"
            "VARIABLES freeBlocks, activeBlocks, swappedBlocks\n"
            "vars == <<freeBlocks, activeBlocks, swappedBlocks>>\n\n"
            "KvBlockDomain == 0..TotalBlocks\n"
            "KvHasFree == freeBlocks > 0\n"
            "KvHasActive == activeBlocks > 0\n"
            "KvHasSwapped == swappedBlocks > 0\n"
            "KvTotalConserved == freeBlocks + activeBlocks + swappedBlocks = TotalBlocks\n"
            "KvInitFree == freeBlocks = TotalBlocks\n"
            "KvInitActive == activeBlocks = 0\n"
            "KvInitSwapped == swappedBlocks = 0\n"
            "KvMoveFreeActive == freeBlocks' = freeBlocks - 1 /\\ activeBlocks' = activeBlocks + 1\n"
            "KvMoveActiveSwap == activeBlocks' = activeBlocks - 1 /\\ swappedBlocks' = swappedBlocks + 1\n"
            "KvMoveSwapActive == swappedBlocks' = swappedBlocks - 1 /\\ activeBlocks' = activeBlocks + 1\n"
            "KvMoveActiveFree == activeBlocks' = activeBlocks - 1 /\\ freeBlocks' = freeBlocks + 1\n\n"
            "TypeOK ==\n"
            "  /\\ freeBlocks \\in KvBlockDomain\n"
            "  /\\ activeBlocks \\in KvBlockDomain\n"
            "  /\\ swappedBlocks \\in KvBlockDomain\n\n"
            "Init ==\n"
            "  /\\ KvInitFree\n"
            "  /\\ KvInitActive\n"
            "  /\\ KvInitSwapped\n\n"
            "AllocBlock ==\n"
            "  /\\ KvHasFree\n"
            "  /\\ KvMoveFreeActive\n"
            "  /\\ UNCHANGED swappedBlocks\n\n"
            "SwapOut ==\n"
            "  /\\ KvHasActive\n"
            "  /\\ KvMoveActiveSwap\n"
            "  /\\ UNCHANGED freeBlocks\n\n"
            "SwapIn ==\n"
            "  /\\ KvHasSwapped\n"
            "  /\\ KvMoveSwapActive\n"
            "  /\\ UNCHANGED freeBlocks\n\n"
            "ReleaseActive ==\n"
            "  /\\ KvHasActive\n"
            "  /\\ KvMoveActiveFree\n"
            "  /\\ UNCHANGED swappedBlocks\n\n"
            "Next == AllocBlock \\/ SwapOut \\/ SwapIn \\/ ReleaseActive\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "PoolConservation == KvTotalConserved\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT TotalBlocks = 3\nINVARIANT TypeOK\nINVARIANT PoolConservation\n",
    ),
    Stage2Spec(
        spec_id=9314,
        split="eval_ood",
        module="PrefixCacheEvict",
        protocol_family="ood_gpu_kv_paged_block",
        description=(
            "Model a refcounted KV prefix-cache slot with constant `MaxRefs` (= 3). "
            "Variables: `cached` in `BOOLEAN` (initially FALSE), `refCnt` in `0..MaxRefs` (initially 0), "
            "`evicted` in `BOOLEAN` (initially FALSE). Actions: `InsertPrefix` sets `cached' = TRUE`, `refCnt' = 1`, `evicted' = FALSE` when `~cached`; "
            "`AttachSeq` increments `refCnt` when `cached` and `refCnt < MaxRefs`; "
            "`DetachSeq` decrements `refCnt` when `cached` and `refCnt > 0`; "
            "`EvictPrefix` sets `cached' = FALSE` and `evicted' = TRUE` only when `cached` and `refCnt = 0`. "
            "Invariants: `TypeOK` and `EvictSafety == (refCnt > 0 => (cached /\\ ~evicted)) /\\ (evicted => (~cached /\\ refCnt = 0))`."
        ),
        tla_text=(
            "---- MODULE PrefixCacheEvict ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxRefs\n"
            "VARIABLES cached, refCnt, evicted\n"
            "vars == <<cached, refCnt, evicted>>\n\n"
            "PrefixRefDomain == 0..MaxRefs\n"
            "PrefixAbsent == ~cached\n"
            "PrefixRefRoom == refCnt < MaxRefs\n"
            "PrefixPinned == refCnt > 0\n"
            "PrefixUnpinned == refCnt = 0\n"
            "PrefixPinnedLive == PrefixPinned => (cached /\\ ~evicted)\n"
            "PrefixEvictClean == evicted => (PrefixAbsent /\\ PrefixUnpinned)\n"
            "PrefixInitCached == cached = FALSE\n"
            "PrefixInitRef == refCnt = 0\n"
            "PrefixInitEvict == evicted = FALSE\n"
            "PrefixIncRef == refCnt' = refCnt + 1\n"
            "PrefixDecRef == refCnt' = refCnt - 1\n\n"
            "TypeOK ==\n"
            "  /\\ cached \\in BOOLEAN\n"
            "  /\\ refCnt \\in PrefixRefDomain\n"
            "  /\\ evicted \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ PrefixInitCached\n"
            "  /\\ PrefixInitRef\n"
            "  /\\ PrefixInitEvict\n\n"
            "InsertPrefix ==\n"
            "  /\\ PrefixAbsent\n"
            "  /\\ cached' = TRUE\n"
            "  /\\ refCnt' = 1\n"
            "  /\\ evicted' = FALSE\n\n"
            "AttachSeq ==\n"
            "  /\\ cached\n"
            "  /\\ PrefixRefRoom\n"
            "  /\\ PrefixIncRef\n"
            "  /\\ UNCHANGED <<cached, evicted>>\n\n"
            "DetachSeq ==\n"
            "  /\\ cached\n"
            "  /\\ PrefixPinned\n"
            "  /\\ PrefixDecRef\n"
            "  /\\ UNCHANGED <<cached, evicted>>\n\n"
            "EvictPrefix ==\n"
            "  /\\ cached\n"
            "  /\\ PrefixUnpinned\n"
            "  /\\ cached' = FALSE\n"
            "  /\\ evicted' = TRUE\n"
            "  /\\ UNCHANGED refCnt\n\n"
            "Next == InsertPrefix \\/ AttachSeq \\/ DetachSeq \\/ EvictPrefix\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "EvictSafety == PrefixPinnedLive /\\ PrefixEvictClean\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT MaxRefs = 3\nINVARIANT TypeOK\nINVARIANT EvictSafety\n",
    ),
    # -------------------------------------------------------------------------
    # OOD Family 8: ood_consensus_reconfig_joint
    # -------------------------------------------------------------------------
    Stage2Spec(
        spec_id=9315,
        split="eval_ood",
        module="JointConfigSwitch",
        protocol_family="ood_consensus_reconfig_joint",
        description=(
            "Model joint-consensus cluster membership reconfiguration with no external constants. "
            "Variables: `cfgMode` in `{{\"old\", \"joint\", \"new\"}}` (initially `\"old\"`), "
            "`oldAck` in `BOOLEAN` (initially FALSE), `newAck` in `BOOLEAN` (initially FALSE). "
            "Actions: `EnterJoint` moves `cfgMode` from `\"old\"` to `\"joint\"` and resets `oldAck' = FALSE, newAck' = FALSE`; "
            "`AckOld` sets `oldAck' = TRUE` when `cfgMode = \"joint\"` and `~oldAck`; "
            "`AckNew` sets `newAck' = TRUE` when `cfgMode = \"joint\"` and `~newAck`; "
            "`CommitNew` moves `cfgMode` from `\"joint\"` to `\"new\"` only when `oldAck` and `newAck`; "
            "`FinishCutover` resets `cfgMode' = \"old\"`, `oldAck' = FALSE`, `newAck' = FALSE` when `cfgMode = \"new\"`. "
            "Invariants: `TypeOK` and `JointSafety == (cfgMode = \"new\" => (oldAck /\\ newAck)) /\\ (cfgMode = \"old\" => (~oldAck /\\ ~newAck))`."
        ),
        tla_text=(
            "---- MODULE JointConfigSwitch ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES cfgMode, oldAck, newAck\n"
            "vars == <<cfgMode, oldAck, newAck>>\n\n"
            'JointModes == {"old", "joint", "new"}\n'
            'JointIsOld == cfgMode = "old"\n'
            'JointIsActive == cfgMode = "joint"\n'
            'JointIsNew == cfgMode = "new"\n'
            "JointBothAcked == oldAck /\\ newAck\n"
            "JointNeitherAcked == ~oldAck /\\ ~newAck\n"
            "JointNewSafe == JointIsNew => JointBothAcked\n"
            "JointOldSafe == JointIsOld => JointNeitherAcked\n\n"
            "TypeOK ==\n"
            "  /\\ cfgMode \\in JointModes\n"
            "  /\\ oldAck \\in BOOLEAN\n"
            "  /\\ newAck \\in BOOLEAN\n\n"
            "Init ==\n"
            '  /\\ cfgMode = "old"\n'
            "  /\\ oldAck = FALSE\n"
            "  /\\ newAck = FALSE\n\n"
            "EnterJoint ==\n"
            "  /\\ JointIsOld\n"
            '  /\\ cfgMode\' = "joint"\n'
            "  /\\ oldAck' = FALSE\n"
            "  /\\ newAck' = FALSE\n\n"
            "AckOld ==\n"
            "  /\\ JointIsActive\n"
            "  /\\ ~oldAck\n"
            "  /\\ oldAck' = TRUE\n"
            "  /\\ UNCHANGED <<cfgMode, newAck>>\n\n"
            "AckNew ==\n"
            "  /\\ JointIsActive\n"
            "  /\\ ~newAck\n"
            "  /\\ newAck' = TRUE\n"
            "  /\\ UNCHANGED <<cfgMode, oldAck>>\n\n"
            "CommitNew ==\n"
            "  /\\ JointIsActive\n"
            "  /\\ JointBothAcked\n"
            '  /\\ cfgMode\' = "new"\n'
            "  /\\ UNCHANGED <<oldAck, newAck>>\n\n"
            "FinishCutover ==\n"
            "  /\\ JointIsNew\n"
            '  /\\ cfgMode\' = "old"\n'
            "  /\\ oldAck' = FALSE\n"
            "  /\\ newAck' = FALSE\n\n"
            "Next == EnterJoint \\/ AckOld \\/ AckNew \\/ CommitNew \\/ FinishCutover\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "JointSafety == JointNewSafe /\\ JointOldSafe\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT JointSafety\n",
    ),
    Stage2Spec(
        spec_id=9316,
        split="eval_ood",
        module="LearnerPromoteGate",
        protocol_family="ood_consensus_reconfig_joint",
        description=(
            "Model a consensus non-voting learner promotion gate with constant `TargetLag` (= 3). "
            "Variables: `leaderIdx` in `0..TargetLag` (initially 0), `learnerIdx` in `0..TargetLag` (initially 0), "
            "`promoted` in `BOOLEAN` (initially FALSE). Actions: `LeaderAdvance` increments `leaderIdx` when `~promoted` and `leaderIdx < TargetLag`; "
            "`LearnerCatchUp` increments `learnerIdx` when `~promoted` and `learnerIdx < leaderIdx`; "
            "`PromoteLearner` sets `promoted' = TRUE` only when `~promoted`, `leaderIdx = TargetLag`, and `learnerIdx = leaderIdx`; "
            "`ResetCluster` resets `leaderIdx' = 0`, `learnerIdx' = 0`, `promoted' = FALSE` when `promoted`. "
            "Invariants: `TypeOK` and `PromoteSafety == (learnerIdx <= leaderIdx) /\\ (promoted => (learnerIdx = TargetLag /\\ leaderIdx = TargetLag))`."
        ),
        tla_text=(
            "---- MODULE LearnerPromoteGate ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS TargetLag\n"
            "VARIABLES leaderIdx, learnerIdx, promoted\n"
            "vars == <<leaderIdx, learnerIdx, promoted>>\n\n"
            "PromoteLagDomain == 0..TargetLag\n"
            "PromotePending == ~promoted\n"
            "PromoteLeaderRoom == leaderIdx < TargetLag\n"
            "PromoteLearnerBehind == learnerIdx < leaderIdx\n"
            "PromoteCaughtUp == leaderIdx = TargetLag /\\ learnerIdx = leaderIdx\n"
            "PromoteOrderInv == learnerIdx <= leaderIdx\n"
            "PromoteDoneInv == promoted => (learnerIdx = TargetLag /\\ leaderIdx = TargetLag)\n"
            "PromoteInitLeader == leaderIdx = 0\n"
            "PromoteInitLearner == learnerIdx = 0\n"
            "PromoteInitFlag == promoted = FALSE\n"
            "PromoteStepLeader == leaderIdx' = leaderIdx + 1\n"
            "PromoteStepLearner == learnerIdx' = learnerIdx + 1\n"
            "PromoteZeroCluster == leaderIdx' = 0 /\\ learnerIdx' = 0 /\\ promoted' = FALSE\n\n"
            "TypeOK ==\n"
            "  /\\ leaderIdx \\in PromoteLagDomain\n"
            "  /\\ learnerIdx \\in PromoteLagDomain\n"
            "  /\\ promoted \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ PromoteInitLeader\n"
            "  /\\ PromoteInitLearner\n"
            "  /\\ PromoteInitFlag\n\n"
            "LeaderAdvance ==\n"
            "  /\\ PromotePending\n"
            "  /\\ PromoteLeaderRoom\n"
            "  /\\ PromoteStepLeader\n"
            "  /\\ UNCHANGED <<learnerIdx, promoted>>\n\n"
            "LearnerCatchUp ==\n"
            "  /\\ PromotePending\n"
            "  /\\ PromoteLearnerBehind\n"
            "  /\\ PromoteStepLearner\n"
            "  /\\ UNCHANGED <<leaderIdx, promoted>>\n\n"
            "PromoteLearner ==\n"
            "  /\\ PromotePending\n"
            "  /\\ PromoteCaughtUp\n"
            "  /\\ promoted' = TRUE\n"
            "  /\\ UNCHANGED <<leaderIdx, learnerIdx>>\n\n"
            "ResetCluster ==\n"
            "  /\\ promoted\n"
            "  /\\ PromoteZeroCluster\n\n"
            "Next == LeaderAdvance \\/ LearnerCatchUp \\/ PromoteLearner \\/ ResetCluster\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "PromoteSafety == PromoteOrderInv /\\ PromoteDoneInv\n"
            "====\n"
        ),
        cfg_text="SPECIFICATION Spec\nCONSTANT TargetLag = 3\nINVARIANT TypeOK\nINVARIANT PromoteSafety\n",
    ),
]

TLASOUNDNESS_TRAIN: list[Stage2Spec] = _build_train_specs()


def eval_ood_specs_sha256() -> str:
    """Deterministic SHA-256 over all frozen post-d6719f4 TLASoundness-Eval-OOD specs."""
    payload = [
        {
            "spec_id": s.spec_id,
            "module": s.module,
            "protocol_family": s.protocol_family,
            "tla_text": s.tla_text,
            "cfg_text": s.cfg_text,
        }
        for s in TLASOUNDNESS_EVAL_OOD
    ]
    return hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()


def verify_stage2_zero_overlap(
    splits: dict[str, Any],
    bench_root: Optional[Path] = None,
    max_token_jaccard: float = 0.50,
) -> list[str]:
    """Verify ZERO family, module, or token-Jaccard (>= 0.50) leakage for Train & Eval-OOD."""
    issues: list[str] = []
    bench_mods = {str(s["module"]).lower() for s in splits.get("specs", [])}
    bench_fams = {str(s["protocol_family"]).lower() for s in splits.get("specs", [])}
    p4_mods = {s.module.lower() for s in POOL4_SPECS}
    p4_fams = {s.protocol_family.lower() for s in POOL4_SPECS}
    p5_mods = {s.module.lower() for s in POOL5_SPECS}
    p5_fams = {s.protocol_family.lower() for s in POOL5_SPECS}
    tr_mods = {s.module.lower() for s in TLASOUNDNESS_TRAIN}
    tr_fams = {s.protocol_family.lower() for s in TLASOUNDNESS_TRAIN}
    ood_mods = {s.module.lower() for s in TLASOUNDNESS_EVAL_OOD}
    ood_fams = {s.protocol_family.lower() for s in TLASOUNDNESS_EVAL_OOD}

    if tr_mods & ood_mods:
        issues.append(f"Train/Eval-OOD module overlap: {sorted(tr_mods & ood_mods)}")
    if tr_fams & ood_fams:
        issues.append(f"Train/Eval-OOD family overlap: {sorted(tr_fams & ood_fams)}")

    external_mods = bench_mods | p4_mods | p5_mods
    external_fams = bench_fams | p4_fams | p5_fams
    for label, mods, fams in [("Train", tr_mods, tr_fams), ("Eval-OOD", ood_mods, ood_fams)]:
        if mods & external_mods:
            issues.append(f"{label} module overlap with external suites: {sorted(mods & external_mods)}")
        if fams & external_fams:
            issues.append(f"{label} family overlap with external suites: {sorted(fams & external_fams)}")

    # Token Jaccard against TLA+-Bench + Pool 4 + Pool 5
    ext_toks: list[tuple[str, set[str]]] = []
    for s in POOL4_SPECS:
        ext_toks.append((f"pool4:{s.module}", _comment_masked_tokens(s.tla_text)))
    for s in POOL5_SPECS:
        ext_toks.append((f"pool5:{s.module}", _comment_masked_tokens(s.tla_text)))
    if bench_root is not None and (bench_root / "specs" / "gold").is_dir():
        for p in sorted((bench_root / "specs" / "gold").glob("*.tla")):
            ext_toks.append((f"bench:{p.name}", _comment_masked_tokens(p.read_text(encoding="utf-8", errors="replace"))))

    tr_toks = [(f"train:{s.module}", _comment_masked_tokens(s.tla_text)) for s in TLASOUNDNESS_TRAIN]
    ood_toks = [(f"ood:{s.module}", _comment_masked_tokens(s.tla_text)) for s in TLASOUNDNESS_EVAL_OOD]

    # Check Eval-OOD vs External + Train
    for oname, ot in ood_toks:
        for ename, et in ext_toks + tr_toks:
            u = len(ot | et)
            jac = (len(ot & et) / u) if u else 0.0
            if jac >= max_token_jaccard:
                issues.append(f"Eval-OOD Jaccard {jac:.3f} >= {max_token_jaccard}: {oname} vs {ename}")
    # Check Train vs External
    for tname, tt in tr_toks:
        for ename, et in ext_toks:
            u = len(tt | et)
            jac = (len(tt & et) / u) if u else 0.0
            if jac >= max_token_jaccard:
                issues.append(f"Train Jaccard {jac:.3f} >= {max_token_jaccard}: {tname} vs {ename}")
    return issues
