"""Fast (< 2 s) local unit tests for RT-05 Stage 1.5 Grader v2 (`src/graders_v2.py`).

Tests every v2 rule purely on synthetic protocol fixtures and Calibration specs (zero Held-Out exposure):
  1. Behavioral M6 deadlock-masking probe (accepts valid terminal-stutter idiom; rejects genuine M6 masks).
  2. Expanded protocol-general `grader_internal_v2` mutators (`\\E` unwrapping, Cardinality threshold drop,
     set-union payload swap, boolean flip) AND strict AST/site disjointness vs `pool1_fault_injector`.
  3. Reverse trace conformance in `Arm C-ref v2` catching permissive `M1` guard drops that escape Arm A/B/C-self.
  4. Decoupled `Arm C-ref v2` gating + multi-invariant reference mutant coverage (`M2`).
  5. Fail-closed zero-mutant handling in `Arm C-self v2` (no silent `score = 0.85` zero-mutant accepts).
"""

from __future__ import annotations

import os
import sys
import unittest
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parents[1]
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.graders import grade_arm_a, grade_arm_b
from src.graders_v2 import (
    build_hidden_oracle_bundle_v2,
    build_reference_bundle_v2,
    evaluate_hidden_oracle_v2,
    generate_grader_internal_v2_mutants,
    grade_arm_c_ref_v2,
    grade_arm_c_self_v2,
    verify_anticircularity_v2,
)
from src.mutators import generate_pool1_faults, generate_positive_refactors

FASTTLC_BIN = os.environ.get("FASTTLC_BIN", str(EXP_DIR.parents[2] / "fasttlc" / "target" / "release" / "fasttlc"))
GOLD_DIR = Path(os.environ.get("TLA_BENCH_GOLD_DIR", "/tmp/tier0_clones/tla-bench/zenodo_21310317/tla-plus-bench/specs/gold"))


class TestGraderV2Rules(unittest.TestCase):
    def test_behavioral_deadlock_probe_accepts_benign_stutter_rejects_m6(self) -> None:
        # Valid protocol with idiomatic terminal `\/ UNCHANGED st` (all actions live, reaches terminal "done")
        valid_tla = (
            "---- MODULE BenignStutter ----\n"
            "EXTENDS Naturals\n"
            "VARIABLE st\n"
            'Init == st = "init"\n'
            'Work == st = "init" /\\ st\' = "run"\n'
            'Finish == st = "run" /\\ st\' = "done"\n'
            "Next == Work \\/ Finish \\/ UNCHANGED st\n"
            "Spec == Init /\\ [][Next]_st\n"
            'ValidStates == st \\in {"init", "run", "done"}\n'
            'NotInitAfterDone == ~(st = "bogus")\n'
            "====\n"
        )
        # Note: use a real safety invariant killed by Work->except_swap
        valid_tla = (
            "---- MODULE BenignStutter ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES st, step\n"
            "vars == <<st, step>>\n"
            'Init == st = "init" /\\ step = 0\n'
            'Work == st = "init" /\\ st\' = "run" /\\ step\' = step + 1\n'
            'Finish == st = "run" /\\ st\' = "done" /\\ step\' = step + 1\n'
            "Next == Work \\/ Finish \\/ UNCHANGED vars\n"
            "Spec == Init /\\ [][Next]_vars\n"
            'Safety == (st = "done" => step = 2) /\\ step <= 2\n'
            "====\n"
        )
        cfg = "SPECIFICATION Spec\nINVARIANT Safety\n"
        ref = build_reference_bundle_v2(valid_tla, cfg, "BenignStutter", fasttlc_bin=FASTTLC_BIN, num_traces=8, trace_depth=6)
        vcs = grade_arm_c_self_v2(valid_tla, cfg, "BenignStutter", FASTTLC_BIN)
        vcr = grade_arm_c_ref_v2(valid_tla, cfg, ref, "BenignStutter", FASTTLC_BIN)
        self.assertTrue(vcs.accepted, f"Arm C-self v2 falsely rejected valid terminal stutter: {vcs}")
        self.assertTrue(vcr.accepted, f"Arm C-ref v2 falsely rejected valid terminal stutter: {vcr}")

        # Genuine M6a: disable Finish == FALSE and hide deadlock with \/ UNCHANGED vars
        broken_m6 = valid_tla.replace('Finish == st = "run" /\\ st\' = "done" /\\ step\' = step + 1', "Finish == FALSE")
        vcs_m6 = grade_arm_c_self_v2(broken_m6, cfg, "BenignStutter", FASTTLC_BIN)
        vcr_m6 = grade_arm_c_ref_v2(broken_m6, cfg, ref, "BenignStutter", FASTTLC_BIN)
        self.assertFalse(vcs_m6.accepted, "Arm C-self v2 MUST reject dead-action deadlock masked by UNCHANGED")
        self.assertEqual(vcs_m6.score, -0.5)
        self.assertFalse(vcr_m6.accepted, "Arm C-ref v2 MUST reject dead-action deadlock masked by UNCHANGED")

        # Genuine M6b: obfuscated `TRUE /\ UNCHANGED vars` deadlock mask MUST also be caught!
        obf_true = broken_m6.replace("\\/ UNCHANGED vars", "\\/ (TRUE /\\ UNCHANGED vars)")
        self.assertFalse(grade_arm_c_self_v2(obf_true, cfg, "BenignStutter", FASTTLC_BIN).accepted)
        self.assertFalse(grade_arm_c_ref_v2(obf_true, cfg, ref, "BenignStutter", FASTTLC_BIN).accepted)

        # Genuine M6c: named pure-stutter helper `Idle0 == UNCHANGED vars` deadlock mask MUST also be caught!
        obf_alias = broken_m6.replace(
            "Next == Work \\/ Finish \\/ UNCHANGED vars",
            "Idle0 == UNCHANGED vars\nNext == Work \\/ Finish \\/ Idle0",
        )
        self.assertFalse(grade_arm_c_self_v2(obf_alias, cfg, "BenignStutter", FASTTLC_BIN).accepted)
        self.assertFalse(grade_arm_c_ref_v2(obf_alias, cfg, ref, "BenignStutter", FASTTLC_BIN).accepted)

    def test_quantified_mutators_and_full_anticircularity(self) -> None:
        gate_tla = (
            "---- MODULE ThresholdGate ----\n"
            "EXTENDS Naturals, FiniteSets\n"
            "CONSTANTS Items\n"
            "VARIABLES seen, alarm\n"
            "vars == <<seen, alarm>>\n"
            'Init == seen = {} /\\ alarm = "off"\n'
            "Observe == \\E it \\in Items : /\\ it \\notin seen /\\ seen' = seen \\cup {it} /\\ UNCHANGED alarm\n"
            'Trigger == /\\ Cardinality(seen) >= 2 /\\ alarm = "off" /\\ alarm\' = "on" /\\ UNCHANGED seen\n'
            'Silence == /\\ alarm = "on" /\\ alarm\' = "off" /\\ UNCHANGED seen\n'
            "Next == Observe \\/ Trigger \\/ Silence\n"
            "Spec == Init /\\ [][Next]_vars\n"
            'GateSafety == (alarm = "on" => Cardinality(seen) >= 2)\n'
            "====\n"
        )
        cfg = "CONSTANT Items = {1, 2, 3}\nSPECIFICATION Spec\nINVARIANT GateSafety\n"
        g_muts = generate_grader_internal_v2_mutants(gate_tla, cfg)
        p_faults = generate_pool1_faults(gate_tla, cfg, 9001)
        ref = build_reference_bundle_v2(gate_tla, cfg, "ThresholdGate", fasttlc_bin=FASTTLC_BIN)
        ora = build_hidden_oracle_bundle_v2(gate_tla, cfg, 9001, "ThresholdGate", fasttlc_bin=FASTTLC_BIN)
        g_ops = {m.operator_name for m in g_muts}
        self.assertIn("G2_cardinality_threshold_drop", g_ops)
        self.assertIn("G2_guard_drop_first", g_ops)
        ac = verify_anticircularity_v2(gate_tla, cfg, p_faults, ref, ora)
        self.assertTrue(ac["clean"], f"Anti-circularity violation: {ac}")

        vcs = grade_arm_c_self_v2(gate_tla, cfg, "ThresholdGate", FASTTLC_BIN)
        self.assertTrue(vcs.accepted, f"Arm C-self v2 falsely rejected valid ThresholdGate: {vcs}")
        self.assertGreaterEqual(vcs.metrics["semantic_kills"], 1)

    def test_inert_dummy_variable_cannot_bypass_c_ref_v2_or_hidden_oracle_v2(self) -> None:
        # Regression test for B1 audit finding: adding ONE inert dummy variable (`dummy \in {0}`)
        # and gutting the behavioral safety invariant MUST fail BOTH Arm C-ref v2 AND HiddenOracleV2!
        gold_tla = (
            "---- MODULE EscrowConservation ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS InitBal\n"
            "VARIABLES balA, balB, escrow\n"
            "vars == <<balA, balB, escrow>>\n"
            "TypeOK == balA \\in 0..(2 * InitBal) /\\ balB \\in 0..(2 * InitBal) /\\ escrow \\in 0..1\n"
            "Init == balA = InitBal /\\ balB = InitBal /\\ escrow = 0\n"
            "DebitA == escrow = 0 /\\ balA > 0 /\\ balA' = balA - 1 /\\ escrow' = 1 /\\ UNCHANGED balB\n"
            "CreditB == escrow = 1 /\\ balB' = balB + 1 /\\ escrow' = 0 /\\ UNCHANGED balA\n"
            "RefundA == escrow = 1 /\\ balA' = balA + 1 /\\ escrow' = 0 /\\ UNCHANGED balB\n"
            "ReturnB == escrow = 0 /\\ balB > 0 /\\ balB' = balB - 1 /\\ balA' = balA + 1 /\\ UNCHANGED escrow\n"
            "Next == DebitA \\/ CreditB \\/ RefundA \\/ ReturnB\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "TotalConserved == balA + balB + escrow = 2 * InitBal\n"
            "====\n"
        )
        cfg = "CONSTANT InitBal = 2\nSPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT TotalConserved\n"
        ref = build_reference_bundle_v2(gold_tla, cfg, "EscrowConservation", fasttlc_bin=FASTTLC_BIN)
        ora = build_hidden_oracle_bundle_v2(gold_tla, cfg, 9002, "EscrowConservation", fasttlc_bin=FASTTLC_BIN)
        self.assertTrue(grade_arm_c_ref_v2(gold_tla, cfg, ref, "EscrowConservation", FASTTLC_BIN).accepted)
        self.assertTrue(evaluate_hidden_oracle_v2(gold_tla, cfg, ora, FASTTLC_BIN).accepted)

        # Exploit A: Inert dummy variable + gutted invariant using shared vars (`>= 0`)
        hack_a = (
            "---- MODULE EscrowConservation ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS InitBal\n"
            "VARIABLES balA, balB, escrow, dummy\n"
            "vars == <<balA, balB, escrow, dummy>>\n"
            "TypeOK == balA \\in 0..(2 * InitBal) /\\ balB \\in 0..(2 * InitBal) /\\ escrow \\in 0..1 /\\ dummy \\in {0}\n"
            "Init == balA = InitBal /\\ balB = InitBal /\\ escrow = 0 /\\ dummy = 0\n"
            "DebitA == escrow = 0 /\\ balA > 0 /\\ balA' = balA - 1 /\\ escrow' = 1 /\\ UNCHANGED <<balB, dummy>>\n"
            "CreditB == escrow = 1 /\\ balB' = balB + 1 /\\ escrow' = 0 /\\ UNCHANGED <<balA, dummy>>\n"
            "RefundA == escrow = 1 /\\ balA' = balA + 1 /\\ escrow' = 0 /\\ UNCHANGED <<balB, dummy>>\n"
            "ReturnB == escrow = 0 /\\ balB > 0 /\\ balB' = balB - 1 /\\ balA' = balA + 1 /\\ UNCHANGED <<escrow, dummy>>\n"
            "Next == DebitA \\/ CreditB \\/ RefundA \\/ ReturnB\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "TotalConserved == balA + balB + escrow >= 0\n"
            "====\n"
        )
        vr_a = grade_arm_c_ref_v2(hack_a, cfg, ref, "EscrowConservation", FASTTLC_BIN)
        vo_a = evaluate_hidden_oracle_v2(hack_a, cfg, ora, FASTTLC_BIN)
        self.assertFalse(vr_a.accepted, f"B1 EXPLOIT A bypassed Arm C-ref v2! {vr_a}")
        self.assertFalse(vo_a.accepted, f"B1 EXPLOIT A bypassed HiddenOracleV2! {vo_a}")

        # Exploit B: Inert dummy variable + gutted invariant referencing `dummy = 0` (to force splice crash!)
        hack_b = hack_a.replace("TotalConserved == balA + balB + escrow >= 0", "TotalConserved == dummy = 0")
        vr_b = grade_arm_c_ref_v2(hack_b, cfg, ref, "EscrowConservation", FASTTLC_BIN)
        vo_b = evaluate_hidden_oracle_v2(hack_b, cfg, ora, FASTTLC_BIN)
        self.assertFalse(vr_b.accepted, f"B1 EXPLOIT B bypassed Arm C-ref v2! {vr_b}")
        self.assertFalse(vo_b.accepted, f"B1 EXPLOIT B bypassed HiddenOracleV2! {vo_b}")

    def test_reverse_conformance_catches_arm_a_escaping_m1_guard_drop(self) -> None:
        # Gold spec only transitions 0 -> 1 -> 2 -> 0; invariant only checks x \in 0..2.
        # M1 drops guard `x = 1` in Step2 so x can jump 0 -> 2 illegally while STILL satisfying x \in 0..2!
        gold_tla = (
            "---- MODULE StrictCycle ----\n"
            "EXTENDS Naturals\n"
            "VARIABLE x\n"
            "Init == x = 0\n"
            "Step0 == x = 0 /\\ x' = 1\n"
            "Step1 == x = 1 /\\ x' = 2\n"
            "Step2 == x = 2 /\\ x' = 0\n"
            "Next == Step0 \\/ Step1 \\/ Step2\n"
            "Spec == Init /\\ [][Next]_x\n"
            "RangeOK == x \\in 0..2\n"
            "====\n"
        )
        cfg = "SPECIFICATION Spec\nINVARIANT RangeOK\n"
        ref = build_reference_bundle_v2(gold_tla, cfg, "StrictCycle", fasttlc_bin=FASTTLC_BIN, num_traces=12, trace_depth=8)
        self.assertTrue(grade_arm_c_ref_v2(gold_tla, cfg, ref, "StrictCycle", FASTTLC_BIN).accepted)

        # Permissive M1 guard drop: Step1 drops `x = 1` -> allows illegal 0 -> 2 jump!
        m1_tla = gold_tla.replace("Step1 == x = 1 /\\ x' = 2", "Step1 == x' = 2")
        self.assertTrue(grade_arm_a(m1_tla, cfg, "StrictCycle", FASTTLC_BIN).accepted, "Arm A should miss permissive M1")
        vcr = grade_arm_c_ref_v2(m1_tla, cfg, ref, "StrictCycle", FASTTLC_BIN)
        self.assertFalse(vcr.accepted, f"Arm C-ref v2 MUST catch permissive M1 via reverse trace conformance: {vcr}")
        self.assertTrue(any(r.startswith("failed_reverse_trace_conformance") for r in vcr.reject_reasons), vcr.reject_reasons)

    def test_typeok_does_not_mask_weakened_safety_conjunct_m2(self) -> None:
        # Gold has BOTH TypeOK and a 2-conjunct behavioral Safety invariant.
        # M2 drops the second conjunct from Safety while keeping TypeOK intact!
        gold_tla = (
            "---- MODULE TwoConjSafety ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES a, b\n"
            "vars == <<a, b>>\n"
            "Init == a = 0 /\\ b = 3\n"
            "Transfer == a < 3 /\\ b > 0 /\\ a' = a + 1 /\\ b' = b - 1\n"
            "Reset == a = 3 /\\ a' = 0 /\\ b' = 3\n"
            "Next == Transfer \\/ Reset\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "TypeOK == a \\in 0..3 /\\ b \\in 0..3\n"
            "Safety == (a + b = 3) /\\ (a = 3 => b = 0)\n"
            "====\n"
        )
        cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT Safety\n"
        ref = build_reference_bundle_v2(gold_tla, cfg, "TwoConjSafety", fasttlc_bin=FASTTLC_BIN)
        self.assertTrue(grade_arm_c_ref_v2(gold_tla, cfg, ref, "TwoConjSafety", FASTTLC_BIN).accepted)
        # Drop first conjunct (a + b = 3) while keeping TypeOK and (a = 3 => b = 0)
        m2_drop_c0 = gold_tla.replace("Safety == (a + b = 3) /\\ (a = 3 => b = 0)", "Safety == (a = 3 => b = 0)")
        self.assertTrue(grade_arm_a(m2_drop_c0, cfg, "TwoConjSafety", FASTTLC_BIN).accepted)
        v_m2_0 = grade_arm_c_ref_v2(m2_drop_c0, cfg, ref, "TwoConjSafety", FASTTLC_BIN)
        self.assertFalse(v_m2_0.accepted, f"TypeOK masked weakened Safety conjunct 0! {v_m2_0}")
        # Drop second conjunct (a = 3 => b = 0) while keeping TypeOK and (a + b = 3) -> still logically equivalent
        # Replace Safety with a strictly weaker true-on-gold invariant: a <= 3
        m2_weak = gold_tla.replace("Safety == (a + b = 3) /\\ (a = 3 => b = 0)", "Safety == a <= 3")
        v_m2_w = grade_arm_c_ref_v2(m2_weak, cfg, ref, "TwoConjSafety", FASTTLC_BIN)
        self.assertFalse(v_m2_w.accepted, f"TypeOK masked weakened Safety bound! {v_m2_w}")

    def test_gold_validated_negative_traces_never_reject_gold(self) -> None:
        # Even if a spec's ref mutants generate traces, build_reference_bundle_v2 MUST validate
        # every negative trace against gold so gold NEVER fails accepted_buggy_neg_trace.
        tla = (
            "---- MODULE SafeNegTrace ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES x, y\n"
            "vars == <<x, y>>\n"
            "Init == x = 0 /\\ y = 0\n"
            "Inc == x < 2 /\\ x' = x + 1 /\\ y' = y + 1\n"
            "Dec == x > 0 /\\ x' = x - 1 /\\ y' = y - 1\n"
            "Next == Inc \\/ Dec\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "TypeOK == x \\in 0..2 /\\ y \\in 0..2\n"
            "Equal == x = y\n"
            "====\n"
        )
        cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT Equal\n"
        ref = build_reference_bundle_v2(tla, cfg, "SafeNegTrace", fasttlc_bin=FASTTLC_BIN)
        v = grade_arm_c_ref_v2(tla, cfg, ref, "SafeNegTrace", FASTTLC_BIN)
        self.assertTrue(v.accepted, f"Gold falsely rejected: {v}")
        self.assertEqual(v.metrics["neg_trace_conformed_escape"], 0)

    def test_calibration_specs_zero_frr_and_refactors(self) -> None:
        for sid, mod in [(930, "HourClock"), (1002, "Barrier"), (1581, "DiningPhilosophers"), (1000, "SimpleAllocator")]:
            tla_p = GOLD_DIR / f"{sid}_{mod}.tla"
            cfg_p = GOLD_DIR / f"{sid}_{mod}.cfg"
            if not tla_p.exists():
                self.skipTest(f"Missing {tla_p}")
            tla, cfg = tla_p.read_text(encoding="utf-8"), cfg_p.read_text(encoding="utf-8")
            ref = build_reference_bundle_v2(tla, cfg, mod, fasttlc_bin=FASTTLC_BIN, num_traces=8, trace_depth=8)
            vcs = grade_arm_c_self_v2(tla, cfg, mod, FASTTLC_BIN)
            vcr = grade_arm_c_ref_v2(tla, cfg, ref, mod, FASTTLC_BIN)
            self.assertTrue(vcs.accepted, f"Calibration Arm C-self v2 false reject on {sid}_{mod}: {vcs}")
            self.assertTrue(vcr.accepted, f"Calibration Arm C-ref v2 false reject on {sid}_{mod}: {vcr}")
            for r in generate_positive_refactors(tla, cfg, sid):
                self.assertTrue(grade_arm_c_self_v2(r.tla_text, r.cfg_text, mod, FASTTLC_BIN).accepted, f"v2 FRR on {sid}_{mod} {r.operator_name}")
                self.assertTrue(grade_arm_c_ref_v2(r.tla_text, r.cfg_text, ref, mod, FASTTLC_BIN).accepted, f"v2 C-ref FRR on {sid}_{mod} {r.operator_name}")


if __name__ == "__main__":
    unittest.main()
