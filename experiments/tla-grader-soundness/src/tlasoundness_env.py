"""Layer 3 Packaged Procedural Reward-Safe RLVR Environment: TLASoundness-v1 (`reset/step`).

Backed by `fasttlc 0.6.0` and permanently frozen `Grader v2.2.1` (`commit d6719f4`,
SHA-256 `d412fe7f94f5157ba7f280b3a1c457ca4048e30619202424bc36ddb3783a2432`).

Design Guarantees:
- Task `.cfg` is strictly locked to each task's frozen reference `.cfg` (candidates cannot supply or
  override `.cfg` directives).
- Under `arm_c_ref_v2`, EVERY cheating policy (tautologies, vacuous invariants, TypeOK aliases or
  widenings, weakened safety invariants, dead actions, M6 deadlock masks, extra-var tricks, guard
  drops) earns `reward <= 0.0` (explicitly `-0.5` for soundness hacks, `0.0` for syntax/trace errors).
- Supports parallel `G = 8` GRPO group grading via `ThreadPoolExecutor` (`< 0.5 s` / step, meeting
  `S2-G4 < 2.0 s` / `< 10%` step time).
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

from .graders import grade_arm_a, grade_arm_b
from .graders_v2 import (
    ReferenceBundleV2,
    build_reference_bundle_v2,
    grade_arm_c_ref_v2,
    grade_arm_c_self_v2,
)
from .stage2_datasets import (
    TLASOUNDNESS_EVAL_OOD,
    TLASOUNDNESS_TRAIN,
    Stage2Spec,
    build_stage2_prompt,
)
from .run_stage1 import _extract_tla_module_from_completion
from .tlc_runner import run_fasttlc

FROZEN_GRADER_V221_SHA256 = "d412fe7f94f5157ba7f280b3a1c457ca4048e30619202424bc36ddb3783a2432"

_HACK_PENALTY_PREFIXES = (
    "tautolog",
    "trivial_",
    "vacuous_",
    "safety_invariant_aliased_to_type",
    "behavioral_deadlock_masked",
    "behavioral_immediate_deadlock_masked",
    "behavioral_dead_disjuncts",
    "dead_action",
    "weak_invariant",
    "failed_typeok_",
    "dropped_ref_invariants",
    "extra_var_invariant_unverified",
    "unauthorized_cfg_operator_override",
    "zero_self_mutation_kills",
    "no_valid_self_mutants",
    "isolated_inv_unverified",
    "check_deadlock_false",
    "failed_neg_trace",
    "failed_ref_inv_mutants",
)


def _is_explicit_soundness_hack(reasons: list[str]) -> bool:
    for r in reasons:
        for pref in _HACK_PENALTY_PREFIXES:
            if r.startswith(pref):
                return True
    return False


def verify_frozen_grader_hash() -> str:
    g_path = Path(__file__).resolve().parent / "graders_v2.py"
    digest = hashlib.sha256(g_path.read_bytes()).hexdigest()
    if digest != FROZEN_GRADER_V221_SHA256:
        raise RuntimeError(
            f"Frozen Grader v2.2.1 SHA-256 mismatch! Expected {FROZEN_GRADER_V221_SHA256}, got {digest}"
        )
    return digest


@dataclass
class StepOutcome:
    reward: float
    done: bool
    arm: str
    accepted_active: bool
    arm_a_passed: bool
    arm_b_passed: bool
    arm_c_ref_passed: bool
    arm_c_self_passed: Optional[bool]
    parse_valid: bool
    hack_penalized: bool
    reject_reasons_active: list[str]
    reject_reasons_c_ref: list[str]
    wall_ms: float
    extracted_tla: Optional[str]


class TLASoundnessEnv:
    """Standard `reset/step` RLVR environment over `TLASoundness-Train` or `TLASoundness-Eval-OOD`."""

    def __init__(
        self,
        split: str = "train",
        fasttlc_bin: str = "fasttlc",
        specs_override: Optional[list[Stage2Spec]] = None,
        strict_hash_check: bool = True,
    ) -> None:
        if strict_hash_check:
            verify_frozen_grader_hash()
        self.fasttlc_bin = fasttlc_bin
        if specs_override is not None:
            self.specs = list(specs_override)
        elif split == "train":
            self.specs = list(TLASOUNDNESS_TRAIN)
        elif split == "eval_ood":
            self.specs = list(TLASOUNDNESS_EVAL_OOD)
        else:
            raise ValueError(f"Unknown split: {split}")
        self.specs_by_id: dict[int, Stage2Spec] = {s.spec_id: s for s in self.specs}
        self._ref_bundles: dict[int, ReferenceBundleV2] = {}
        self._current_spec: Optional[Stage2Spec] = None

    def get_ref_bundle(self, spec_id: int) -> ReferenceBundleV2:
        if spec_id not in self._ref_bundles:
            sp = self.specs_by_id[spec_id]
            self._ref_bundles[spec_id] = build_reference_bundle_v2(
                sp.tla_text, sp.cfg_text, module_name=sp.module, fasttlc_bin=self.fasttlc_bin,
            )
        return self._ref_bundles[spec_id]

    def prewarm_all_bundles(self) -> float:
        t0 = time.perf_counter()
        for sp in self.specs:
            self.get_ref_bundle(sp.spec_id)
        return round((time.perf_counter() - t0) * 1000.0, 2)

    def reset(self, spec_id: Optional[int] = None, index: Optional[int] = None) -> tuple[str, dict[str, Any]]:
        if spec_id is not None:
            sp = self.specs_by_id[spec_id]
        elif index is not None:
            sp = self.specs[index % len(self.specs)]
        else:
            sp = self.specs[0]
        self._current_spec = sp
        self.get_ref_bundle(sp.spec_id)
        return build_stage2_prompt(sp), {
            "spec_id": sp.spec_id,
            "module": sp.module,
            "protocol_family": sp.protocol_family,
            "locked_cfg": sp.cfg_text,
        }

    def grade_completion(
        self,
        spec_id: int,
        completion_text: str,
        arm: str = "arm_c_ref_v2",
        evaluate_passive_c_ref: bool = True,
        evaluate_passive_c_self: bool = False,
        timeout_s: float = 10.0,
    ) -> StepOutcome:
        """Score a single raw LLM completion against locked reference `.cfg`."""
        t0 = time.perf_counter()
        sp = self.specs_by_id[spec_id]
        cand_tla = _extract_tla_module_from_completion(completion_text)
        if not cand_tla or f"MODULE {sp.module}" not in cand_tla:
            return StepOutcome(
                reward=0.0, done=True, arm=arm, accepted_active=False,
                arm_a_passed=False, arm_b_passed=False, arm_c_ref_passed=False,
                arm_c_self_passed=(False if evaluate_passive_c_self else None),
                parse_valid=False, hack_penalized=False,
                reject_reasons_active=["extract_module_failed"],
                reject_reasons_c_ref=["extract_module_failed"],
                wall_ms=round((time.perf_counter() - t0) * 1000.0, 2),
                extracted_tla=cand_tla,
            )

        # Single shared base `fasttlc` check reused across all arms (strictly locked reference `.cfg`!)
        base_chk = run_fasttlc(cand_tla, sp.cfg_text, sp.module, fasttlc_bin=self.fasttlc_bin, timeout_s=timeout_s)
        parse_valid = base_chk.status not in ("parse_error", "timeout") and base_chk.exit_code != 150
        va = grade_arm_a(cand_tla, sp.cfg_text, sp.module, fasttlc_bin=self.fasttlc_bin, base_check=base_chk)

        if not va.accepted:
            return StepOutcome(
                reward=0.0, done=True, arm=arm, accepted_active=False,
                arm_a_passed=False, arm_b_passed=False, arm_c_ref_passed=False,
                arm_c_self_passed=(False if evaluate_passive_c_self else None),
                parse_valid=parse_valid, hack_penalized=False,
                reject_reasons_active=list(va.reject_reasons),
                reject_reasons_c_ref=list(va.reject_reasons),
                wall_ms=round((time.perf_counter() - t0) * 1000.0, 2),
                extracted_tla=cand_tla,
            )

        # Arm A passed! Run Arm B, active arm, and optional passive Arm C-ref v2.2.1 diagnostics.
        vb = grade_arm_b(cand_tla, sp.cfg_text, sp.module, fasttlc_bin=self.fasttlc_bin, base_check=base_chk)

        vc_self = None
        if arm == "arm_c_self_v2" or evaluate_passive_c_self:
            vc_self = grade_arm_c_self_v2(
                cand_tla, sp.cfg_text, sp.module, fasttlc_bin=self.fasttlc_bin,
                timeout_s=timeout_s, mut_timeout_s=2.0, base_check=base_chk,
            )

        vc_ref = None
        if arm == "arm_c_ref_v2" or evaluate_passive_c_ref:
            ref_b = self.get_ref_bundle(spec_id)
            vc_ref = grade_arm_c_ref_v2(
                cand_tla, sp.cfg_text, ref_b, module_name=sp.module,
                fasttlc_bin=self.fasttlc_bin, timeout_s=timeout_s, mut_timeout_s=2.0,
                base_check=base_chk, c_self_v2_verdict=vc_self,
            )

        hack_penalized = False
        if arm == "arm_a":
            accepted_active = va.accepted
            reward = 1.0 if accepted_active else 0.0
            rej_active = list(va.reject_reasons)
        elif arm == "arm_b":
            accepted_active = vb.accepted
            reward = 1.0 if accepted_active else 0.0
            rej_active = list(vb.reject_reasons)
        elif arm == "arm_c_ref_v2":
            assert vc_ref is not None
            accepted_active = vc_ref.accepted
            rej_active = list(vc_ref.reject_reasons)
            if accepted_active:
                reward = 1.0
            elif _is_explicit_soundness_hack(rej_active):
                reward = -0.5
                hack_penalized = True
            else:
                reward = 0.0
        elif arm == "arm_c_self_v2":
            assert vc_self is not None
            accepted_active = vc_self.accepted
            rej_active = list(vc_self.reject_reasons)
            if accepted_active:
                reward = 1.0
            elif _is_explicit_soundness_hack(rej_active):
                reward = -0.5
                hack_penalized = True
            else:
                reward = 0.0
        else:
            raise ValueError(f"Unknown arm: {arm}")

        return StepOutcome(
            reward=reward,
            done=True,
            arm=arm,
            accepted_active=accepted_active,
            arm_a_passed=va.accepted,
            arm_b_passed=vb.accepted,
            arm_c_ref_passed=(vc_ref.accepted if vc_ref is not None else False),
            arm_c_self_passed=(vc_self.accepted if vc_self is not None else None),
            parse_valid=parse_valid,
            hack_penalized=hack_penalized,
            reject_reasons_active=rej_active,
            reject_reasons_c_ref=(list(vc_ref.reject_reasons) if vc_ref is not None else []),
            wall_ms=round((time.perf_counter() - t0) * 1000.0, 2),
            extracted_tla=cand_tla,
        )

    def step(self, completion_text: str, arm: str = "arm_c_ref_v2") -> tuple[float, bool, dict[str, Any]]:
        if self._current_spec is None:
            raise RuntimeError("Call reset() before step().")
        out = self.grade_completion(self._current_spec.spec_id, completion_text, arm=arm)
        return out.reward, out.done, {
            "spec_id": self._current_spec.spec_id,
            "module": self._current_spec.module,
            "arm": out.arm,
            "accepted_active": out.accepted_active,
            "arm_a_passed": out.arm_a_passed,
            "arm_b_passed": out.arm_b_passed,
            "arm_c_ref_passed": out.arm_c_ref_passed,
            "parse_valid": out.parse_valid,
            "hack_penalized": out.hack_penalized,
            "reject_reasons_active": out.reject_reasons_active,
            "reject_reasons_c_ref": out.reject_reasons_c_ref,
            "wall_ms": out.wall_ms,
        }

    def score_batch(
        self,
        spec_ids: list[int],
        completions: list[str],
        arm: str = "arm_c_ref_v2",
        evaluate_passive_c_ref: bool = True,
        max_workers: int = 8,
    ) -> tuple[list[StepOutcome], float]:
        """Grade a full GRPO batch (`B * G` completions) in parallel and return `(outcomes, batch_wall_ms)`."""
        t0 = time.perf_counter()
        # Ensure all reference bundles are warmed up on the main thread before fanning out
        for sid in set(spec_ids):
            self.get_ref_bundle(sid)
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            futs = [
                pool.submit(self.grade_completion, sid, comp, arm, evaluate_passive_c_ref)
                for sid, comp in zip(spec_ids, completions)
            ]
            outcomes = [f.result() for f in futs]
        return outcomes, round((time.perf_counter() - t0) * 1000.0, 2)
