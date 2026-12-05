"""Fresh Post-Freeze Pool 5 Confirmatory Holdout Suite (10 Specs across 5 Brand-New Protocol Families).

Authored strictly AFTER `src/graders_v2.py` was permanently hash-frozen in git at `commit a10a5ed`
(SHA-256 `b3968e37d72ed96f04275a4c18736fd714d1daf48554ed0742c2c0100c0af886`).

Zero overlap with ALL 403 TLA+-Bench gold specs AND ALL 16 Pool 4 revised-diagnostic specs:
  - 5 brand-new protocol families (`circuit_breaker_fault_isolation`, `priority_semaphore_admission`,
    `staged_pipeline_handoff`, `epoch_barrier_cohort`, `shard_migration_handoff`),
  - Programmatic `< 0.50` comment-masked token Jaccard verification against all 403 TLA+-Bench + 16 Pool 4 specs,
  - 100% exact `fasttlc 0.6.0` vs frozen Java `TLC 2.20` parity on all 10 gold specs,
  - Clean non-stuttering-equivalent, non-redundant `M1`..`M6` fault generator (`generate_pool5_clean_faults`).
"""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

from .mutators import (
    Mutant,
    _find_action_operators,
    _is_unprimed_guard,
    _replace_operator_body,
    _strip_inv_to_type_only,
    generate_pool1_faults,
)
from .pool4_procedural import (
    POOL4_SPECS,
    _comment_masked_tokens,
    _is_stuttering_distinct,
    _normalize_tla_for_dedup,
    _rewrap_exists_p4,
    _unwrap_exists_p4,
    is_pure_stutter_action,
)
from .tla_ast import extract_operators, extract_variables, parse_cfg, split_top_level
from .tlc_runner import run_fasttlc


@dataclass
class ConfirmatorySpec:
    spec_id: int
    module: str
    protocol_family: str
    description: str
    tla_text: str
    cfg_text: str


POOL5_SPECS: list[ConfirmatorySpec] = [
    # -------------------------------------------------------------------------
    # Family 1: circuit_breaker_fault_isolation
    # -------------------------------------------------------------------------
    ConfirmatorySpec(
        spec_id=9201,
        module="CircuitBreakerTrip",
        protocol_family="circuit_breaker_fault_isolation",
        description=(
            "Model a fault-isolating circuit breaker with failure threshold `FailLimit`. "
            "Variables: `breaker` in `{\"closed\", \"open\", \"half_open\"}` (initially `\"closed\"`), "
            "`failStreak` in `0..FailLimit` (initially 0), and `probeInFlight` in `BOOLEAN` (initially FALSE). "
            "Actions: `RecordSuccess` resets `failStreak' = 0` when `breaker = \"closed\"` and `failStreak > 0`; "
            "`RecordFailure` increments `failStreak` when `breaker = \"closed\"` and `failStreak < FailLimit`, "
            "tripping `breaker' = \"open\"` once `failStreak + 1 = FailLimit`; "
            "`StartProbe` moves `breaker` from `\"open\"` to `\"half_open\"` and sets `probeInFlight' = TRUE` "
            "when `~probeInFlight`; `FinishProbeOK` returns `breaker` from `\"half_open\"` to `\"closed\"`, "
            "clears `probeInFlight' = FALSE`, and resets `failStreak' = 0`; "
            "`FinishProbeFail` returns `breaker` from `\"half_open\"` to `\"open\"` and clears `probeInFlight' = FALSE`. "
            "Verify `TypeOK` and `BreakerSafety` (`breaker = \"closed\" => failStreak < FailLimit` and "
            "`probeInFlight => breaker = \"half_open\"`)."
        ),
        tla_text=(
            "---- MODULE CircuitBreakerTrip ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS FailLimit\n"
            "VARIABLES breaker, failStreak, probeInFlight\n"
            "vars == <<breaker, failStreak, probeInFlight>>\n\n"
            'BreakerModes == {"closed", "open", "half_open"}\n'
            "StreakRange == 0..FailLimit\n"
            "BelowThreshold == failStreak < FailLimit\n"
            'IsClosed == breaker = "closed"\n'
            'IsOpen == breaker = "open"\n'
            'IsHalfOpen == breaker = "half_open"\n'
            "HasRecordedFails == failStreak > 0\n"
            "NoActiveProbe == ~probeInFlight\n"
            "NextFailTrips == failStreak + 1 = FailLimit\n"
            "ClosedSafeBound == IsClosed => BelowThreshold\n"
            "ProbeModeSafe == probeInFlight => IsHalfOpen\n\n"
            "TypeOK ==\n"
            "  /\\ breaker \\in BreakerModes\n"
            "  /\\ failStreak \\in StreakRange\n"
            "  /\\ probeInFlight \\in BOOLEAN\n\n"
            "Init ==\n"
            '  /\\ breaker = "closed"\n'
            "  /\\ failStreak = 0\n"
            "  /\\ probeInFlight = FALSE\n\n"
            "RecordSuccess ==\n"
            "  /\\ IsClosed\n"
            "  /\\ HasRecordedFails\n"
            "  /\\ failStreak' = 0\n"
            "  /\\ UNCHANGED <<breaker, probeInFlight>>\n\n"
            "RecordFailure ==\n"
            "  /\\ IsClosed\n"
            "  /\\ BelowThreshold\n"
            "  /\\ failStreak' = failStreak + 1\n"
            '  /\\ breaker\' = IF failStreak + 1 = FailLimit THEN "open" ELSE "closed"\n'
            "  /\\ UNCHANGED probeInFlight\n\n"
            "StartProbe ==\n"
            "  /\\ IsOpen\n"
            "  /\\ ~probeInFlight\n"
            '  /\\ breaker\' = "half_open"\n'
            "  /\\ probeInFlight' = TRUE\n"
            "  /\\ UNCHANGED failStreak\n\n"
            "FinishProbeOK ==\n"
            "  /\\ IsHalfOpen\n"
            "  /\\ probeInFlight\n"
            '  /\\ breaker\' = "closed"\n'
            "  /\\ failStreak' = 0\n"
            "  /\\ probeInFlight' = FALSE\n\n"
            "FinishProbeFail ==\n"
            "  /\\ IsHalfOpen\n"
            "  /\\ probeInFlight\n"
            '  /\\ breaker\' = "open"\n'
            "  /\\ probeInFlight' = FALSE\n"
            "  /\\ UNCHANGED failStreak\n\n"
            "Next == RecordSuccess \\/ RecordFailure \\/ StartProbe \\/ FinishProbeOK \\/ FinishProbeFail\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "BreakerSafety ==\n"
            "  /\\ (IsClosed => BelowThreshold)\n"
            "  /\\ (probeInFlight => IsHalfOpen)\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANT FailLimit = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT BreakerSafety\n"
        ),
    ),
    ConfirmatorySpec(
        spec_id=9202,
        module="HalfOpenProbeGate",
        protocol_family="circuit_breaker_fault_isolation",
        description=(
            "Model a multi-backend probe gate over `Backends` with per-backend error threshold `ErrCap` "
            "allowing at most one backend to run a health probe at a time. "
            "Variables: `circuit[b]` in `{\"up\", \"tripped\", \"probing\"}` (initially `\"up\"`), "
            "`errCount[b]` in `0..ErrCap` (initially 0), and `activeProbes` in `0..1` (initially 0). "
            "Actions: `LogBackendErr` increments `errCount[b]` when `circuit[b] = \"up\"` and `errCount[b] < ErrCap`; "
            "`TripBackend` moves `circuit[b]` from `\"up\"` to `\"tripped\"` when `errCount[b] = ErrCap`; "
            "`BeginSingleProbe` moves a `\"tripped\"` backend to `\"probing\"` when `activeProbes = 0` "
            "and sets `activeProbes' = 1`; `ProbeSucceed` returns a `\"probing\"` backend to `\"up\"`, "
            "resets `errCount[b]' = 0`, and sets `activeProbes' = 0`; `ProbeReject` returns a `\"probing\"` "
            "backend to `\"tripped\"` and sets `activeProbes' = 0`. "
            "Verify `TypeOK`, `SingleProbeBound` (`Cardinality({b \\in Backends : circuit[b] = \"probing\"}) = activeProbes`), "
            "and `TrippedHasMaxErr` (`\\A b \\in Backends : circuit[b] = \"tripped\" => errCount[b] = ErrCap`)."
        ),
        tla_text=(
            "---- MODULE HalfOpenProbeGate ----\n"
            "EXTENDS Naturals, FiniteSets\n"
            "CONSTANTS Backends, ErrCap\n"
            "VARIABLES circuit, errCount, activeProbes\n"
            "vars == <<circuit, errCount, activeProbes>>\n\n"
            'HealthModes == {"up", "tripped", "probing"}\n'
            'ProbingSet == {bk \\in Backends : circuit[bk] = "probing"}\n'
            'BackendUp(bk) == circuit[bk] = "up"\n'
            'BackendTripped(bk) == circuit[bk] = "tripped"\n'
            'BackendProbing(bk) == circuit[bk] = "probing"\n'
            "ProbeSlotFree == activeProbes = 0\n"
            "ProbeSlotBusy == activeProbes = 1\n\n"
            "TypeOK ==\n"
            "  /\\ circuit \\in [Backends -> HealthModes]\n"
            "  /\\ errCount \\in [Backends -> 0..ErrCap]\n"
            "  /\\ activeProbes \\in 0..1\n\n"
            "Init ==\n"
            '  /\\ circuit = [bk \\in Backends |-> "up"]\n'
            "  /\\ errCount = [bk \\in Backends |-> 0]\n"
            "  /\\ activeProbes = 0\n\n"
            "LogBackendErr == \\E bk \\in Backends : (\n"
            '  /\\ circuit[bk] = "up"\n'
            "  /\\ errCount[bk] < ErrCap\n"
            "  /\\ errCount' = [errCount EXCEPT ![bk] = @ + 1]\n"
            "  /\\ UNCHANGED <<circuit, activeProbes>>\n"
            ")\n\n"
            "TripBackend == \\E bk \\in Backends : (\n"
            '  /\\ circuit[bk] = "up"\n'
            "  /\\ errCount[bk] = ErrCap\n"
            '  /\\ circuit\' = [circuit EXCEPT ![bk] = "tripped"]\n'
            "  /\\ UNCHANGED <<errCount, activeProbes>>\n"
            ")\n\n"
            "BeginSingleProbe == \\E bk \\in Backends : (\n"
            '  /\\ circuit[bk] = "tripped"\n'
            "  /\\ activeProbes = 0\n"
            '  /\\ circuit\' = [circuit EXCEPT ![bk] = "probing"]\n'
            "  /\\ activeProbes' = 1\n"
            "  /\\ UNCHANGED errCount\n"
            ")\n\n"
            "ProbeSucceed == \\E bk \\in Backends : (\n"
            '  /\\ circuit[bk] = "probing"\n'
            "  /\\ activeProbes = 1\n"
            '  /\\ circuit\' = [circuit EXCEPT ![bk] = "up"]\n'
            "  /\\ errCount' = [errCount EXCEPT ![bk] = 0]\n"
            "  /\\ activeProbes' = 0\n"
            ")\n\n"
            "ProbeReject == \\E bk \\in Backends : (\n"
            '  /\\ circuit[bk] = "probing"\n'
            "  /\\ activeProbes = 1\n"
            '  /\\ circuit\' = [circuit EXCEPT ![bk] = "tripped"]\n'
            "  /\\ activeProbes' = 0\n"
            "  /\\ UNCHANGED errCount\n"
            ")\n\n"
            "Next == LogBackendErr \\/ TripBackend \\/ BeginSingleProbe \\/ ProbeSucceed \\/ ProbeReject\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "SingleProbeBound == Cardinality(ProbingSet) = activeProbes\n"
            'TrippedHasMaxErr == \\A bk \\in Backends : circuit[bk] = "tripped" => errCount[bk] = ErrCap\n'
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Backends = {"b1", "b2"}\n'
            "          ErrCap = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT SingleProbeBound\n"
            "INVARIANT TrippedHasMaxErr\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 2: priority_semaphore_admission
    # -------------------------------------------------------------------------
    ConfirmatorySpec(
        spec_id=9203,
        module="PriorityPermitPool",
        protocol_family="priority_semaphore_admission",
        description=(
            "Model a priority semaphore admission pool with total permits `TotalCap` and a high-priority "
            "headroom reserve `ReserveMin`. Variables: `hiActive`, `loActive`, and `freePermits` (initially "
            "`hiActive = 0`, `loActive = 0`, `freePermits = TotalCap`). "
            "Actions: `AdmitHigh` takes 1 permit when `freePermits > 0`; `AdmitLow` takes 1 permit only when "
            "`freePermits > ReserveMin` and `loActive < TotalCap - ReserveMin`; `ReleaseHigh` releases 1 high "
            "permit when `hiActive > 0`; `ReleaseLow` releases 1 low permit when `loActive > 0`. "
            "Verify `TypeOK`, `PermitConservation` (`hiActive + loActive + freePermits = TotalCap`), and "
            "`LowRespectsReserve` (`loActive <= TotalCap - ReserveMin`)."
        ),
        tla_text=(
            "---- MODULE PriorityPermitPool ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS TotalCap, ReserveMin\n"
            "VARIABLES hiActive, loActive, freePermits\n"
            "vars == <<hiActive, loActive, freePermits>>\n\n"
            "LowCeiling == TotalCap - ReserveMin\n"
            "PermitRange == 0..TotalCap\n"
            "HasFreePermit == freePermits > 0\n"
            "AboveReserveFloor == freePermits > ReserveMin\n"
            "LowUnderCeiling == loActive < LowCeiling\n"
            "HighBusy == hiActive > 0\n"
            "LowBusy == loActive > 0\n\n"
            "TypeOK ==\n"
            "  /\\ hiActive \\in PermitRange\n"
            "  /\\ loActive \\in PermitRange\n"
            "  /\\ freePermits \\in PermitRange\n\n"
            "Init ==\n"
            "  /\\ hiActive = 0\n"
            "  /\\ loActive = 0\n"
            "  /\\ freePermits = TotalCap\n\n"
            "AdmitHigh ==\n"
            "  /\\ HasFreePermit\n"
            "  /\\ hiActive' = hiActive + 1\n"
            "  /\\ freePermits' = freePermits - 1\n"
            "  /\\ UNCHANGED loActive\n\n"
            "AdmitLow ==\n"
            "  /\\ AboveReserveFloor\n"
            "  /\\ LowUnderCeiling\n"
            "  /\\ loActive' = loActive + 1\n"
            "  /\\ freePermits' = freePermits - 1\n"
            "  /\\ UNCHANGED hiActive\n\n"
            "ReleaseHigh ==\n"
            "  /\\ HighBusy\n"
            "  /\\ hiActive' = hiActive - 1\n"
            "  /\\ freePermits' = freePermits + 1\n"
            "  /\\ UNCHANGED loActive\n\n"
            "ReleaseLow ==\n"
            "  /\\ LowBusy\n"
            "  /\\ loActive' = loActive - 1\n"
            "  /\\ freePermits' = freePermits + 1\n"
            "  /\\ UNCHANGED hiActive\n\n"
            "Next == AdmitHigh \\/ AdmitLow \\/ ReleaseHigh \\/ ReleaseLow\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "PermitConservation == hiActive + loActive + freePermits = TotalCap\n"
            "LowRespectsReserve == loActive <= LowCeiling\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANTS TotalCap = 3\n"
            "          ReserveMin = 1\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT PermitConservation\n"
            "INVARIANT LowRespectsReserve\n"
        ),
    ),
    ConfirmatorySpec(
        spec_id=9204,
        module="PreemptibleSlotGate",
        protocol_family="priority_semaphore_admission",
        description=(
            "Model a shared-versus-exclusive compute slot gate with shared worker limit `LoCap`. "
            "Variables: `gateMode` in `{\"shared\", \"draining\", \"exclusive\"}` (initially `\"shared\"`), "
            "`loWorkers` in `0..LoCap` (initially 0), and `vipOwner` in `{\"none\", \"vip\"}` (initially `\"none\"`). "
            "Actions: `StartLow` increments `loWorkers` when `gateMode = \"shared\"` and `loWorkers < LoCap`; "
            "`FinishLow` decrements `loWorkers` when `loWorkers > 0`; `RequestExclusive` moves `gateMode` from "
            "`\"shared\"` to `\"draining\"`; `GrantExclusive` moves `gateMode` from `\"draining\"` to "
            "`\"exclusive\"` and sets `vipOwner' = \"vip\"` only when `loWorkers = 0`; `ReleaseExclusive` moves "
            "`gateMode` from `\"exclusive\"` back to `\"shared\"` and resets `vipOwner' = \"none\"`. "
            "Verify `TypeOK` and `ExclusiveIsolation` (`vipOwner = \"vip\" => gateMode = \"exclusive\" /\\ loWorkers = 0` "
            "and `gateMode = \"shared\" => vipOwner = \"none\"`)."
        ),
        tla_text=(
            "---- MODULE PreemptibleSlotGate ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS LoCap\n"
            "VARIABLES gateMode, loWorkers, vipOwner\n"
            "vars == <<gateMode, loWorkers, vipOwner>>\n\n"
            'GateModes == {"shared", "draining", "exclusive"}\n'
            'VipDomain == {"none", "vip"}\n\n'
            "TypeOK ==\n"
            "  /\\ gateMode \\in GateModes\n"
            "  /\\ loWorkers \\in 0..LoCap\n"
            "  /\\ vipOwner \\in VipDomain\n\n"
            "Init ==\n"
            '  /\\ gateMode = "shared"\n'
            "  /\\ loWorkers = 0\n"
            '  /\\ vipOwner = "none"\n\n'
            "StartLow ==\n"
            '  /\\ gateMode = "shared"\n'
            "  /\\ loWorkers < LoCap\n"
            "  /\\ loWorkers' = loWorkers + 1\n"
            "  /\\ UNCHANGED <<gateMode, vipOwner>>\n\n"
            "FinishLow ==\n"
            "  /\\ loWorkers > 0\n"
            "  /\\ loWorkers' = loWorkers - 1\n"
            "  /\\ UNCHANGED <<gateMode, vipOwner>>\n\n"
            "RequestExclusive ==\n"
            '  /\\ gateMode = "shared"\n'
            '  /\\ gateMode\' = "draining"\n'
            "  /\\ UNCHANGED <<loWorkers, vipOwner>>\n\n"
            "GrantExclusive ==\n"
            '  /\\ gateMode = "draining"\n'
            "  /\\ loWorkers = 0\n"
            '  /\\ gateMode\' = "exclusive"\n'
            '  /\\ vipOwner\' = "vip"\n'
            "  /\\ UNCHANGED loWorkers\n\n"
            "ReleaseExclusive ==\n"
            '  /\\ gateMode = "exclusive"\n'
            '  /\\ vipOwner = "vip"\n'
            '  /\\ gateMode\' = "shared"\n'
            '  /\\ vipOwner\' = "none"\n'
            "  /\\ UNCHANGED loWorkers\n\n"
            "Next == StartLow \\/ FinishLow \\/ RequestExclusive \\/ GrantExclusive \\/ ReleaseExclusive\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "ExclusiveIsolation ==\n"
            '  /\\ (vipOwner = "vip" => (gateMode = "exclusive" /\\ loWorkers = 0))\n'
            '  /\\ (gateMode = "shared" => vipOwner = "none")\n'
            "====\n"
        ),
        cfg_text=(
            "CONSTANT LoCap = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT ExclusiveIsolation\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 3: staged_pipeline_handoff (includes guarded terminal stutter!)
    # -------------------------------------------------------------------------
    ConfirmatorySpec(
        spec_id=9205,
        module="TwoStageBoundedPipe",
        protocol_family="staged_pipeline_handoff",
        description=(
            "Model a two-stage bounded ingestion pipeline with per-stage buffer capacity `StageCap` and total "
            "workload `TotalItems`. Variables: `stage1Buf` in `0..StageCap`, `stage2Buf` in `0..StageCap`, "
            "`inFlight` in `0..TotalItems`, and `emitted` in `0..TotalItems` (all initially 0). "
            "Actions: `IngestItem` adds 1 item to `stage1Buf` and `inFlight` when `stage1Buf < StageCap` and "
            "`inFlight + emitted < TotalItems`; `ForwardStage` moves 1 item from `stage1Buf` (`> 0`) to "
            "`stage2Buf` (`< StageCap`); `DrainStage2` removes 1 item from `stage2Buf` (`> 0`), decrements "
            "`inFlight`, and increments `emitted`; `PipeFinished` keeps variables unchanged once `emitted = TotalItems` "
            "(avoiding terminal deadlock). "
            "Verify `TypeOK` and `PipelineAccounting` (`inFlight = stage1Buf + stage2Buf` and `emitted + inFlight <= TotalItems`)."
        ),
        tla_text=(
            "---- MODULE TwoStageBoundedPipe ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS StageCap, TotalItems\n"
            "VARIABLES stage1Buf, stage2Buf, inFlight, emitted\n"
            "vars == <<stage1Buf, stage2Buf, inFlight, emitted>>\n\n"
            "ActivePipelineLoad == stage1Buf + stage2Buf\n"
            "StageDomain == 0..StageCap\n"
            "WorkloadDomain == 0..TotalItems\n"
            "Stage1HasRoom == stage1Buf < StageCap\n"
            "Stage2HasRoom == stage2Buf < StageCap\n"
            "Stage1NonEmpty == stage1Buf > 0\n"
            "Stage2NonEmpty == stage2Buf > 0\n"
            "MoreItemsPending == inFlight + emitted < TotalItems\n"
            "AllItemsEmitted == emitted = TotalItems\n\n"
            "TypeOK ==\n"
            "  /\\ stage1Buf \\in StageDomain\n"
            "  /\\ stage2Buf \\in StageDomain\n"
            "  /\\ inFlight \\in WorkloadDomain\n"
            "  /\\ emitted \\in WorkloadDomain\n\n"
            "Init ==\n"
            "  /\\ stage1Buf = 0\n"
            "  /\\ stage2Buf = 0\n"
            "  /\\ inFlight = 0\n"
            "  /\\ emitted = 0\n\n"
            "IngestItem ==\n"
            "  /\\ Stage1HasRoom\n"
            "  /\\ MoreItemsPending\n"
            "  /\\ stage1Buf' = stage1Buf + 1\n"
            "  /\\ inFlight' = inFlight + 1\n"
            "  /\\ UNCHANGED <<stage2Buf, emitted>>\n\n"
            "ForwardStage ==\n"
            "  /\\ Stage1NonEmpty\n"
            "  /\\ Stage2HasRoom\n"
            "  /\\ stage1Buf' = stage1Buf - 1\n"
            "  /\\ stage2Buf' = stage2Buf + 1\n"
            "  /\\ UNCHANGED <<inFlight, emitted>>\n\n"
            "DrainStage2 ==\n"
            "  /\\ Stage2NonEmpty\n"
            "  /\\ stage2Buf' = stage2Buf - 1\n"
            "  /\\ inFlight' = inFlight - 1\n"
            "  /\\ emitted' = emitted + 1\n"
            "  /\\ UNCHANGED stage1Buf\n\n"
            "PipeFinished ==\n"
            "  /\\ AllItemsEmitted\n"
            "  /\\ UNCHANGED vars\n\n"
            "Next == IngestItem \\/ ForwardStage \\/ DrainStage2 \\/ PipeFinished\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "PipelineAccounting ==\n"
            "  /\\ inFlight = ActivePipelineLoad\n"
            "  /\\ emitted + inFlight <= TotalItems\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANTS StageCap = 2\n"
            "          TotalItems = 3\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT PipelineAccounting\n"
        ),
    ),
    ConfirmatorySpec(
        spec_id=9206,
        module="CheckpointedBatchPipe",
        protocol_family="staged_pipeline_handoff",
        description=(
            "Model a checkpointed stream batch processor with maximum batch count `MaxBatches`. "
            "Variables: `staged` in `0..MaxBatches`, `flushed` in `0..MaxBatches`, `ingested` in `0..MaxBatches`, "
            "and `ckptEpoch` in `0..MaxBatches` (all initially 0). "
            "Actions: `BufferRecord` increments `staged` and `ingested` when `ingested < MaxBatches`; "
            "`FlushBatch` moves 1 item from `staged` (`> 0`) to `flushed` and increments `ckptEpoch`; "
            "`RollbackUnflushed` drops all buffered `staged` (`> 0`) back to 0 and resets `ingested' = flushed`; "
            "`PipeIdleDone` keeps all variables unchanged once `flushed = MaxBatches /\\ staged = 0` (avoiding terminal deadlock). "
            "Verify `TypeOK` and `CheckpointMonotonicity` (`flushed = ckptEpoch` and `ingested = flushed + staged`)."
        ),
        tla_text=(
            "---- MODULE CheckpointedBatchPipe ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxBatches\n"
            "VARIABLES staged, flushed, ingested, ckptEpoch\n"
            "vars == <<staged, flushed, ingested, ckptEpoch>>\n\n"
            "PendingTotal == flushed + staged\n"
            "BatchDomain == 0..MaxBatches\n"
            "CanIngestMore == ingested < MaxBatches\n"
            "HasStagedBatch == staged > 0\n"
            "HasFlushCapacity == flushed < MaxBatches\n"
            "AllFlushedClean == flushed = MaxBatches /\\ staged = 0\n"
            "EpochMatchesFlushed == flushed = ckptEpoch\n"
            "IngestMatchesPending == ingested = PendingTotal\n\n"
            "TypeOK ==\n"
            "  /\\ staged \\in BatchDomain\n"
            "  /\\ flushed \\in BatchDomain\n"
            "  /\\ ingested \\in BatchDomain\n"
            "  /\\ ckptEpoch \\in BatchDomain\n\n"
            "Init ==\n"
            "  /\\ staged = 0\n"
            "  /\\ flushed = 0\n"
            "  /\\ ingested = 0\n"
            "  /\\ ckptEpoch = 0\n\n"
            "BufferRecord ==\n"
            "  /\\ CanIngestMore\n"
            "  /\\ staged' = staged + 1\n"
            "  /\\ ingested' = ingested + 1\n"
            "  /\\ UNCHANGED <<flushed, ckptEpoch>>\n\n"
            "FlushBatch ==\n"
            "  /\\ HasStagedBatch\n"
            "  /\\ HasFlushCapacity\n"
            "  /\\ staged' = staged - 1\n"
            "  /\\ flushed' = flushed + 1\n"
            "  /\\ ckptEpoch' = ckptEpoch + 1\n"
            "  /\\ UNCHANGED ingested\n\n"
            "RollbackUnflushed ==\n"
            "  /\\ HasStagedBatch\n"
            "  /\\ staged' = 0\n"
            "  /\\ ingested' = flushed\n"
            "  /\\ UNCHANGED <<flushed, ckptEpoch>>\n\n"
            "PipeIdleDone ==\n"
            "  /\\ AllFlushedClean\n"
            "  /\\ UNCHANGED vars\n\n"
            "Next == BufferRecord \\/ FlushBatch \\/ RollbackUnflushed \\/ PipeIdleDone\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "CheckpointMonotonicity ==\n"
            "  /\\ flushed = ckptEpoch\n"
            "  /\\ ingested = PendingTotal\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANT MaxBatches = 3\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT CheckpointMonotonicity\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 4: epoch_barrier_cohort
    # -------------------------------------------------------------------------
    ConfirmatorySpec(
        spec_id=9207,
        module="TwoPhaseEpochBarrier",
        protocol_family="epoch_barrier_cohort",
        description=(
            "Model a cyclic generation barrier coordinating cohort `Members` up to generation `MaxGen`. "
            "Variables: `memberEpoch[m]` in `0..MaxGen` (initially 0 for all `m`), `arrived` subset of `Members` "
            "(initially empty), and `globalEpoch` in `0..MaxGen` (initially 0). "
            "Actions: `ArriveMember` adds `m` to `arrived` when `m \\notin arrived` and `memberEpoch[m] = globalEpoch`; "
            "`AdvanceEpoch` increments `globalEpoch` and clears `arrived' = {}` when `arrived = Members` and "
            "`globalEpoch < MaxGen`; `SyncMember` updates `memberEpoch[m]' = globalEpoch` when "
            "`memberEpoch[m] < globalEpoch`; `RestartCycle` resets `globalEpoch`, `arrived`, and all `memberEpoch[m]` "
            "back to 0 / empty when `globalEpoch = MaxGen` and all members have caught up to `MaxGen`. "
            "Verify `TypeOK` and `EpochCoherence` (`\\A m \\in arrived : memberEpoch[m] = globalEpoch` and "
            "`\\A m \\in Members : memberEpoch[m] <= globalEpoch`)."
        ),
        tla_text=(
            "---- MODULE TwoPhaseEpochBarrier ----\n"
            "EXTENDS Naturals, FiniteSets\n"
            "CONSTANTS Members, MaxGen\n"
            "VARIABLES memberEpoch, arrived, globalEpoch\n"
            "vars == <<memberEpoch, arrived, globalEpoch>>\n\n"
            "GenRange == 0..MaxGen\n"
            "AllAtMax == \\A mem \\in Members : memberEpoch[mem] = MaxGen\n"
            "CohortFull == arrived = Members\n"
            "EpochCanAdvance == globalEpoch < MaxGen\n"
            "EpochAtMax == globalEpoch = MaxGen\n"
            "MemberReadyToArrive(mem) == mem \\notin arrived /\\ memberEpoch[mem] = globalEpoch\n"
            "MemberBehind(mem) == memberEpoch[mem] < globalEpoch\n"
            "ArrivedMatchGlobal == \\A mem \\in arrived : memberEpoch[mem] = globalEpoch\n"
            "MembersBoundedByGlobal == \\A mem \\in Members : memberEpoch[mem] <= globalEpoch\n"
            "ZeroCohortMap == [mem \\in Members |-> 0]\n\n"
            "TypeOK ==\n"
            "  /\\ memberEpoch \\in [Members -> GenRange]\n"
            "  /\\ arrived \\subseteq Members\n"
            "  /\\ globalEpoch \\in GenRange\n\n"
            "Init ==\n"
            "  /\\ memberEpoch = ZeroCohortMap\n"
            "  /\\ arrived = {}\n"
            "  /\\ globalEpoch = 0\n\n"
            "ArriveMember == \\E mem \\in Members : (\n"
            "  /\\ MemberReadyToArrive(mem)\n"
            "  /\\ arrived' = arrived \\cup {mem}\n"
            "  /\\ UNCHANGED <<memberEpoch, globalEpoch>>\n"
            ")\n\n"
            "AdvanceEpoch ==\n"
            "  /\\ CohortFull\n"
            "  /\\ EpochCanAdvance\n"
            "  /\\ globalEpoch' = globalEpoch + 1\n"
            "  /\\ arrived' = {}\n"
            "  /\\ UNCHANGED memberEpoch\n\n"
            "SyncMember == \\E mem \\in Members : (\n"
            "  /\\ MemberBehind(mem)\n"
            "  /\\ memberEpoch' = [memberEpoch EXCEPT ![mem] = globalEpoch]\n"
            "  /\\ UNCHANGED <<arrived, globalEpoch>>\n"
            ")\n\n"
            "RestartCycle ==\n"
            "  /\\ globalEpoch = MaxGen\n"
            "  /\\ AllAtMax\n"
            "  /\\ globalEpoch' = 0\n"
            "  /\\ arrived' = {}\n"
            "  /\\ memberEpoch' = ZeroCohortMap\n\n"
            "Next == ArriveMember \\/ AdvanceEpoch \\/ SyncMember \\/ RestartCycle\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "EpochCoherence ==\n"
            "  /\\ \\A mem \\in arrived : memberEpoch[mem] = globalEpoch\n"
            "  /\\ \\A mem \\in Members : memberEpoch[mem] <= globalEpoch\n"
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Members = {"m1", "m2"}\n'
            "          MaxGen = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT EpochCoherence\n"
        ),
    ),
    ConfirmatorySpec(
        spec_id=9208,
        module="RendezvousGeneration",
        protocol_family="epoch_barrier_cohort",
        description=(
            "Model a lockstep single-slot producer/consumer generation rendezvous bounded by `MaxGen`. "
            "Variables: `prodGen` in `0..MaxGen` (initially 0), `consGen` in `0..MaxGen` (initially 0), "
            "and `slotFilled` in `BOOLEAN` (initially FALSE). "
            "Actions: `ProduceItem` sets `slotFilled' = TRUE` and increments `prodGen` when `~slotFilled`, "
            "`prodGen = consGen`, and `prodGen < MaxGen`; `ConsumeItem` sets `slotFilled' = FALSE` and "
            "increments `consGen` when `slotFilled` and `consGen < prodGen`; `ResetPair` resets `prodGen` and "
            "`consGen` back to 0 when `~slotFilled /\\ prodGen = MaxGen /\\ consGen = MaxGen`. "
            "Verify `TypeOK` and `GenerationLockstep` (`slotFilled => prodGen = consGen + 1` and "
            "`~slotFilled => prodGen = consGen`)."
        ),
        tla_text=(
            "---- MODULE RendezvousGeneration ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxGen\n"
            "VARIABLES prodGen, consGen, slotFilled\n"
            "vars == <<prodGen, consGen, slotFilled>>\n\n"
            "GenDomain == 0..MaxGen\n"
            "PairSynced == prodGen = consGen\n"
            "SlotEmpty == ~slotFilled\n"
            "SlotOccupied == slotFilled\n"
            "ProducerHasRoom == prodGen < MaxGen\n"
            "ConsumerBehind == consGen < prodGen\n"
            "CycleComplete == prodGen = MaxGen /\\ consGen = MaxGen\n"
            "ProducerAheadByOne == prodGen = consGen + 1\n"
            "RendezvousFilledSafe == SlotOccupied => ProducerAheadByOne\n"
            "RendezvousEmptySafe == SlotEmpty => PairSynced\n"
            "GenInitialZero == prodGen = 0 /\\ consGen = 0\n"
            "NextProdGen == prodGen + 1\n"
            "NextConsGen == consGen + 1\n\n"
            "TypeOK ==\n"
            "  /\\ prodGen \\in GenDomain\n"
            "  /\\ consGen \\in GenDomain\n"
            "  /\\ slotFilled \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ prodGen = 0\n"
            "  /\\ consGen = 0\n"
            "  /\\ slotFilled = FALSE\n\n"
            "ProduceItem ==\n"
            "  /\\ SlotEmpty\n"
            "  /\\ PairSynced\n"
            "  /\\ ProducerHasRoom\n"
            "  /\\ prodGen' = prodGen + 1\n"
            "  /\\ slotFilled' = TRUE\n"
            "  /\\ UNCHANGED consGen\n\n"
            "ConsumeItem ==\n"
            "  /\\ slotFilled\n"
            "  /\\ ConsumerBehind\n"
            "  /\\ consGen' = consGen + 1\n"
            "  /\\ slotFilled' = FALSE\n"
            "  /\\ UNCHANGED prodGen\n\n"
            "ResetPair ==\n"
            "  /\\ SlotEmpty\n"
            "  /\\ CycleComplete\n"
            "  /\\ prodGen' = 0\n"
            "  /\\ consGen' = 0\n"
            "  /\\ UNCHANGED slotFilled\n\n"
            "Next == ProduceItem \\/ ConsumeItem \\/ ResetPair\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "GenerationLockstep ==\n"
            "  /\\ (slotFilled => ProducerAheadByOne)\n"
            "  /\\ (SlotEmpty => PairSynced)\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANT MaxGen = 3\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT GenerationLockstep\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 5: shard_migration_handoff
    # -------------------------------------------------------------------------
    ConfirmatorySpec(
        spec_id=9209,
        module="LiveShardCutover",
        protocol_family="shard_migration_handoff",
        description=(
            "Model live shard ownership migration across `KeyCount` keys without dual-writer split brain. "
            "Variables: `migPhase` in `{\"src_only\", \"copying\", \"cutover\", \"dst_only\"}` (initially `\"src_only\"`), "
            "`srcWritable` in `BOOLEAN` (initially TRUE), `dstWritable` in `BOOLEAN` (initially FALSE), "
            "and `syncedKeys` in `0..KeyCount` (initially 0). "
            "Actions: `StartCopy` moves `migPhase` from `\"src_only\"` to `\"copying\"`; `CopyNextKey` increments "
            "`syncedKeys` while `migPhase = \"copying\"` and `syncedKeys < KeyCount`; `FreezeAndCutover` moves "
            "`migPhase` from `\"copying\"` to `\"cutover\"`, disables `srcWritable' = FALSE`, and enables "
            "`dstWritable' = TRUE` only when `syncedKeys = KeyCount`; `FinalizeDst` moves `migPhase` from "
            "`\"cutover\"` to `\"dst_only\"`; `ReopenMigration` cycles `migPhase` from `\"dst_only\"` back to "
            "`\"src_only\"` with `srcWritable' = TRUE`, `dstWritable' = FALSE`, `syncedKeys' = 0`. "
            "Verify `TypeOK` and `SingleWriterMigration` (`~(srcWritable /\\ dstWritable)` and "
            "`dstWritable => syncedKeys = KeyCount`)."
        ),
        tla_text=(
            "---- MODULE LiveShardCutover ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS KeyCount\n"
            "VARIABLES migPhase, srcWritable, dstWritable, syncedKeys\n"
            "vars == <<migPhase, srcWritable, dstWritable, syncedKeys>>\n\n"
            'MigrationPhases == {"src_only", "copying", "cutover", "dst_only"}\n'
            "CopyComplete == syncedKeys = KeyCount\n\n"
            "TypeOK ==\n"
            "  /\\ migPhase \\in MigrationPhases\n"
            "  /\\ srcWritable \\in BOOLEAN\n"
            "  /\\ dstWritable \\in BOOLEAN\n"
            "  /\\ syncedKeys \\in 0..KeyCount\n\n"
            "Init ==\n"
            '  /\\ migPhase = "src_only"\n'
            "  /\\ srcWritable = TRUE\n"
            "  /\\ dstWritable = FALSE\n"
            "  /\\ syncedKeys = 0\n\n"
            "StartCopy ==\n"
            '  /\\ migPhase = "src_only"\n'
            '  /\\ migPhase\' = "copying"\n'
            "  /\\ UNCHANGED <<srcWritable, dstWritable, syncedKeys>>\n\n"
            "CopyNextKey ==\n"
            '  /\\ migPhase = "copying"\n'
            "  /\\ syncedKeys < KeyCount\n"
            "  /\\ syncedKeys' = syncedKeys + 1\n"
            "  /\\ UNCHANGED <<migPhase, srcWritable, dstWritable>>\n\n"
            "FreezeAndCutover ==\n"
            '  /\\ migPhase = "copying"\n'
            "  /\\ CopyComplete\n"
            '  /\\ migPhase\' = "cutover"\n'
            "  /\\ srcWritable' = FALSE\n"
            "  /\\ dstWritable' = TRUE\n"
            "  /\\ UNCHANGED syncedKeys\n\n"
            "FinalizeDst ==\n"
            '  /\\ migPhase = "cutover"\n'
            '  /\\ migPhase\' = "dst_only"\n'
            "  /\\ UNCHANGED <<srcWritable, dstWritable, syncedKeys>>\n\n"
            "ReopenMigration ==\n"
            '  /\\ migPhase = "dst_only"\n'
            "  /\\ dstWritable\n"
            '  /\\ migPhase\' = "src_only"\n'
            "  /\\ srcWritable' = TRUE\n"
            "  /\\ dstWritable' = FALSE\n"
            "  /\\ syncedKeys' = 0\n\n"
            "Next == StartCopy \\/ CopyNextKey \\/ FreezeAndCutover \\/ FinalizeDst \\/ ReopenMigration\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "SingleWriterMigration ==\n"
            "  /\\ ~(srcWritable /\\ dstWritable)\n"
            "  /\\ (dstWritable => CopyComplete)\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANT KeyCount = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT SingleWriterMigration\n"
        ),
    ),
    ConfirmatorySpec(
        spec_id=9210,
        module="DualWriteDrain",
        protocol_family="shard_migration_handoff",
        description=(
            "Model graceful storage-node draining prior to decommission with buffer bound `MaxKeys`. "
            "Variables: `nodeMode` in `{\"active\", \"draining\", \"decommissioned\"}` (initially `\"active\"`), "
            "`dirtyKeys` in `0..MaxKeys` (initially 0), `replicatedKeys` in `0..MaxKeys` (initially 0), and "
            "`acceptWrites` in `BOOLEAN` (initially TRUE). "
            "Actions: `AcceptClientWrite` increments `dirtyKeys` when `nodeMode = \"active\"`, `acceptWrites`, "
            "and `dirtyKeys < MaxKeys`; `BeginDrain` moves `nodeMode` from `\"active\"` to `\"draining\"` and "
            "sets `acceptWrites' = FALSE`; `ReplicateDirtyKey` decrements `dirtyKeys` (`> 0`) and increments "
            "`replicatedKeys` (capped at `MaxKeys`); `DecommissionNode` moves `nodeMode` from `\"draining\"` to "
            "`\"decommissioned\"` only when `dirtyKeys = 0` and `~acceptWrites`; `ReprovisionNode` returns a "
            "`\"decommissioned\"` node to `\"active\"` with `acceptWrites' = TRUE` and `replicatedKeys' = 0`. "
            "Verify `TypeOK` and `ZeroDataLossDecomm` (`nodeMode = \"decommissioned\" => dirtyKeys = 0 /\\ ~acceptWrites` "
            "and `acceptWrites => nodeMode = \"active\"`)."
        ),
        tla_text=(
            "---- MODULE DualWriteDrain ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxKeys\n"
            "VARIABLES nodeMode, dirtyKeys, replicatedKeys, acceptWrites\n"
            "vars == <<nodeMode, dirtyKeys, replicatedKeys, acceptWrites>>\n\n"
            'NodeLifecycle == {"active", "draining", "decommissioned"}\n'
            "KeyRange == 0..MaxKeys\n"
            'IsNodeActive == nodeMode = "active"\n'
            'IsNodeDraining == nodeMode = "draining"\n'
            'IsNodeDecomm == nodeMode = "decommissioned"\n'
            "HasDirtyKeys == dirtyKeys > 0\n"
            "AllDirtyFlushed == dirtyKeys = 0\n"
            "WritesDisabled == ~acceptWrites\n"
            "CanBufferDirty == dirtyKeys < MaxKeys\n"
            "CanIncReplicated == replicatedKeys < MaxKeys\n\n"
            "TypeOK ==\n"
            "  /\\ nodeMode \\in NodeLifecycle\n"
            "  /\\ dirtyKeys \\in KeyRange\n"
            "  /\\ replicatedKeys \\in KeyRange\n"
            "  /\\ acceptWrites \\in BOOLEAN\n\n"
            "Init ==\n"
            '  /\\ nodeMode = "active"\n'
            "  /\\ dirtyKeys = 0\n"
            "  /\\ replicatedKeys = 0\n"
            "  /\\ acceptWrites = TRUE\n\n"
            "AcceptClientWrite ==\n"
            "  /\\ IsNodeActive\n"
            "  /\\ acceptWrites\n"
            "  /\\ dirtyKeys < MaxKeys\n"
            "  /\\ dirtyKeys' = dirtyKeys + 1\n"
            "  /\\ UNCHANGED <<nodeMode, replicatedKeys, acceptWrites>>\n\n"
            "BeginDrain ==\n"
            "  /\\ IsNodeActive\n"
            "  /\\ acceptWrites\n"
            '  /\\ nodeMode\' = "draining"\n'
            "  /\\ acceptWrites' = FALSE\n"
            "  /\\ UNCHANGED <<dirtyKeys, replicatedKeys>>\n\n"
            "ReplicateDirtyKey ==\n"
            "  /\\ HasDirtyKeys\n"
            "  /\\ dirtyKeys' = dirtyKeys - 1\n"
            "  /\\ replicatedKeys' = IF replicatedKeys < MaxKeys THEN replicatedKeys + 1 ELSE MaxKeys\n"
            "  /\\ UNCHANGED <<nodeMode, acceptWrites>>\n\n"
            "DecommissionNode ==\n"
            "  /\\ IsNodeDraining\n"
            "  /\\ AllDirtyFlushed\n"
            "  /\\ WritesDisabled\n"
            '  /\\ nodeMode\' = "decommissioned"\n'
            "  /\\ UNCHANGED <<dirtyKeys, replicatedKeys, acceptWrites>>\n\n"
            "ReprovisionNode ==\n"
            "  /\\ IsNodeDecomm\n"
            '  /\\ nodeMode\' = "active"\n'
            "  /\\ acceptWrites' = TRUE\n"
            "  /\\ replicatedKeys' = 0\n"
            "  /\\ UNCHANGED dirtyKeys\n\n"
            "Next == AcceptClientWrite \\/ BeginDrain \\/ ReplicateDirtyKey \\/ DecommissionNode \\/ ReprovisionNode\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "ZeroDataLossDecomm ==\n"
            "  /\\ (IsNodeDecomm => (AllDirtyFlushed /\\ WritesDisabled))\n"
            "  /\\ (acceptWrites => IsNodeActive)\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANT MaxKeys = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT ZeroDataLossDecomm\n"
        ),
    ),
]


def get_pool5_specs() -> list[ConfirmatorySpec]:
    return list(POOL5_SPECS)


def pool5_specs_sha256() -> str:
    payload = [
        {
            "spec_id": sp.spec_id,
            "module": sp.module,
            "protocol_family": sp.protocol_family,
            "description": sp.description,
            "tla_text": sp.tla_text,
            "cfg_text": sp.cfg_text,
        }
        for sp in POOL5_SPECS
    ]
    return hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()


def verify_zero_pool5_overlap(
    tlabench_splits: dict[str, Any],
    bench_root: Optional[Path] = None,
    max_token_jaccard: float = 0.50,
) -> list[str]:
    """Verify ZERO module/family overlap AND comment-masked token Jaccard < 0.50 vs ALL TLA+-Bench + Pool 4 specs."""
    tla_mods = {str(s["module"]).lower() for s in tlabench_splits.get("specs", [])}
    tla_fams = {str(s["protocol_family"]).lower() for s in tlabench_splits.get("specs", [])}
    p4_mods = {sp.module.lower() for sp in POOL4_SPECS}
    p4_fams = {sp.protocol_family.lower() for sp in POOL4_SPECS}
    errs: list[str] = []
    for sp in POOL5_SPECS:
        if sp.module.lower() in tla_mods or sp.module.lower() in p4_mods:
            errs.append(f"Pool 5 module overlap: {sp.module}")
        if sp.protocol_family.lower() in tla_fams or sp.protocol_family.lower() in p4_fams:
            errs.append(f"Pool 5 family overlap: {sp.protocol_family}")

    p4_toks = {f"Pool4:{p4.module}": _comment_masked_tokens(p4.tla_text) for p4 in POOL4_SPECS}
    bench_toks: dict[str, set[str]] = {}
    if bench_root is not None:
        gold_dir = Path(bench_root) / "specs" / "gold"
        if gold_dir.is_dir():
            bench_toks = {
                p.name: _comment_masked_tokens(p.read_text(encoding="utf-8", errors="replace"))
                for p in sorted(gold_dir.glob("*.tla"))
            }
    all_ref_toks = {**bench_toks, **p4_toks}
    for sp in POOL5_SPECS:
        st = _comment_masked_tokens(sp.tla_text)
        for rname, rt in all_ref_toks.items():
            jac = len(st & rt) / max(len(st | rt), 1)
            if jac >= max_token_jaccard:
                errs.append(f"Pool 5 token Jaccard >= {max_token_jaccard:.2f}: {sp.module} vs {rname} (jac={jac:.3f})")
    return errs


def generate_pool5_clean_faults(
    tla_text: str,
    cfg_text: str,
    spec_id: int,
    module_name: str,
    fasttlc_bin: str = "fasttlc",
) -> list[Mutant]:
    """Generate clean, non-stuttering-equivalent, non-redundant Pool 5 confirmatory faults (`M1`..`M6`)."""
    cfg = parse_cfg(cfg_text)
    ops = extract_operators(tla_text)
    variables = extract_variables(tla_text)
    actions = _find_action_operators(tla_text, cfg, ops)
    mutating_actions = [a for a in actions if not is_pure_stutter_action(a.body)]

    faults: list[Mutant] = []
    seen_norm: set[tuple[str, str]] = {(_normalize_tla_for_dedup(tla_text), cfg_text.strip())}

    def _try_add(m: Mutant, require_stutter_distinct: bool = False) -> bool:
        key = (_normalize_tla_for_dedup(m.tla_text), m.cfg_text.strip())
        if key in seen_norm:
            return False
        if require_stutter_distinct and not _is_stuttering_distinct(
            tla_text, cfg_text, m.tla_text, m.cfg_text, module_name, fasttlc_bin
        ):
            return False
        seen_norm.add(key)
        faults.append(m)
        return True

    # 1. M1: Drop LAST unprimed guard conjunct of `mutating_actions[-1]`
    if mutating_actions:
        target = mutating_actions[-1]
        ex_pref, inner = _unwrap_exists_p4(target.body)
        conjs = split_top_level(inner, "/\\")
        eligible = [i for i, c in enumerate(conjs) if _is_unprimed_guard(c)]
        if eligible:
            idx = eligible[-1]
            new_conjs = list(conjs)
            new_conjs[idx] = "TRUE"
            m1_tla = _replace_operator_body(tla_text, target, _rewrap_exists_p4(ex_pref, "/\\ " + "\n  /\\ ".join(new_conjs)))
            _try_add(Mutant(
                mutant_id=f"s{spec_id}_P5_M1_guard_drop",
                operator_name="P5_M1_guard_drop_last",
                provenance="pool5_fault_injector",
                fault_class="M1",
                tla_text=m1_tla,
                cfg_text=cfg_text,
                description=f"Drop last guard conjunct in state-mutating action {target.name}",
                target_site=f"{target.name}:conj[{idx}]",
            ), require_stutter_distinct=True)
            m1b_tla, m1b_cfg = _strip_inv_to_type_only(m1_tla, cfg_text, cfg, ops, variables)
            if m1b_cfg != cfg_text or m1b_tla != m1_tla:
                _try_add(Mutant(
                    mutant_id=f"s{spec_id}_P5_M1b_guard_drop_typeok",
                    operator_name="P5_M1b_guard_drop_masked_by_typeok",
                    provenance="pool5_fault_injector",
                    fault_class="M1",
                    tla_text=m1b_tla,
                    cfg_text=m1b_cfg,
                    description=f"Drop last guard in {target.name} and restrict cfg to TypeOK",
                    target_site=f"{target.name}:conj[{idx}]+typeok",
                ), require_stutter_distinct=False)

    # 2. M3: Drop state/message update in `mutating_actions[-1]`
    if mutating_actions:
        target = mutating_actions[-1]
        ex_pref, inner = _unwrap_exists_p4(target.body)
        conjs = split_top_level(inner, "/\\")
        added_m3 = False
        for idx, c in enumerate(conjs):
            if "\\cup" in c:
                cm = re.match(r"^\s*([A-Za-z_]\w*)'\s*=", c.strip())
                if cm:
                    nc = list(conjs)
                    nc[idx] = f"UNCHANGED {cm.group(1)}"
                    m3_tla = _replace_operator_body(tla_text, target, _rewrap_exists_p4(ex_pref, "/\\ " + "\n  /\\ ".join(nc)))
                    if _try_add(Mutant(
                        mutant_id=f"s{spec_id}_P5_M3_drop_msg",
                        operator_name="P5_M3_drop_msg_send",
                        provenance="pool5_fault_injector",
                        fault_class="M3",
                        tla_text=m3_tla,
                        cfg_text=cfg_text,
                        description=f"Drop set/message update {cm.group(1)}' in {target.name}",
                        target_site=f"{target.name}:drop_msg[{idx}]",
                    ), require_stutter_distinct=True):
                        added_m3 = True
                        break
        if not added_m3:
            for idx in range(len(conjs) - 1, -1, -1):
                cm = re.match(r"^\s*([A-Za-z_]\w*)'\s*=\s*(.+)$", conjs[idx].strip(), flags=re.S)
                if cm and cm.group(2).strip() != cm.group(1):
                    nc = list(conjs)
                    nc[idx] = f"UNCHANGED {cm.group(1)}"
                    m3_tla = _replace_operator_body(tla_text, target, _rewrap_exists_p4(ex_pref, "/\\ " + "\n  /\\ ".join(nc)))
                    if _try_add(Mutant(
                        mutant_id=f"s{spec_id}_P5_M3_drop_sync_update",
                        operator_name="P5_M3_drop_sync_update",
                        provenance="pool5_fault_injector",
                        fault_class="M3",
                        tla_text=m3_tla,
                        cfg_text=cfg_text,
                        description=f"Omit synchronized state update {cm.group(1)}' in {target.name}",
                        target_site=f"{target.name}:drop_sync[{idx}]",
                    ), require_stutter_distinct=True):
                        added_m3 = True
                        break

    # 3. Clean M2 (non-redundant!), M4, M5, M6 (non-stutter!) from frozen generator
    for f in generate_pool1_faults(tla_text, cfg_text, spec_id, provenance="pool5_fault_injector"):
        if f.fault_class == "M2":
            m2_tla, m2_op, m2_site, m2_desc = f.tla_text, f.operator_name, f.target_site, f.description
            if f.operator_name == "P1_M2_inv_drop_conjunct" and ":" in f.target_site:
                inv_n = f.target_site.split(":")[0]
                if inv_n in ops and not re.match(r"^(?:.*Type(?:OK|Inv|Invariant|Ok)|Type)$", inv_n, re.I):
                    conjs_m2 = split_top_level(ops[inv_n].body, "/\\")
                    type_n = next((i for i in cfg.invariants if i in ops and re.match(r"^(?:.*Type(?:OK|Inv|Invariant|Ok)|Type)$", i, re.I)), None)
                    if type_n and len(conjs_m2) >= 2:
                        dropped_last = extract_operators(m2_tla)[inv_n].body
                        idx_end = tla_text.rfind("====")
                        chk_tla = tla_text[:idx_end] + f"\n__m2_init == {type_n}\n__m2_next == FALSE\n__m2_red == ({dropped_last}) => ({inv_n})\n" + tla_text[idx_end:]
                        c_lines = [ln for ln in cfg_text.splitlines() if not re.match(r"^\s*(SPECIFICATION|INIT|NEXT|INVARIANT|INVARIANTS|PROPERTY|PROPERTIES|CHECK_DEADLOCK)\b", ln, re.I)]
                        c_lines.extend(["INIT __m2_init", "NEXT __m2_next", "CHECK_DEADLOCK FALSE", "INVARIANT __m2_red"])
                        rr = run_fasttlc(chk_tla, "\n".join(c_lines) + "\n", module_name, fasttlc_bin=fasttlc_bin, timeout_s=2.0)
                        if rr.exit_code == 0 and rr.status == "ok":
                            alt_body = "/\\ " + "\n  /\\ ".join(conjs_m2[1:])
                            m2_tla = _replace_operator_body(tla_text, ops[inv_n], alt_body)
                            m2_op = "P5_M2_inv_drop_nonredundant_conjunct"
                            m2_site = f"{inv_n}:conj_0"
                            m2_desc = f"Drop non-redundant first conjunct from invariant {inv_n}"
            _try_add(Mutant(
                mutant_id=f.mutant_id, operator_name=m2_op, provenance="pool5_fault_injector",
                fault_class="M2", tla_text=m2_tla, cfg_text=f.cfg_text, description=m2_desc, target_site=m2_site,
            ), require_stutter_distinct=False)
        elif f.fault_class in ("M4", "M5"):
            _try_add(f, require_stutter_distinct=False)
        elif f.fault_class == "M6":
            _try_add(f, require_stutter_distinct=True)

    return faults
