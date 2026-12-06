"""Fast local unit tests for RT-05 Stage 1.5 Grader v2 (`src/graders_v2.py`).

Tests every v2 rule purely on synthetic protocol fixtures and Calibration specs (zero Held-Out, Pool 4,
or Pool 5 fixture exposure):
  1. Behavioral M6 deadlock-masking probe (accepts valid terminal-stutter idiom; rejects genuine M6 masks
     including all 7 obfuscations: TRUE/\\, 0<1/\\, IF TRUE, \\E z \\in {0}, Idle0, IdleP(0), v \\in {v}).
  2. Expanded protocol-general `grader_internal_v2` mutators (`\\E` unwrapping, Cardinality threshold drop,
     set-union payload swap, boolean flip) AND true source-location + reserved-action anti-circularity.
  3. B1 adversarial exploit closure in BOTH `Arm C-ref v2` AND `HiddenOracleV2`:
     - E2 multi-hop TypeOK alias (`Weak0 == TypeOK; WeakX == Weak0; Safety == WeakX`),
     - E1 / atk4 toggled auxiliary variable (`dummy \\in {0,1}`, `dummy' = 1 - dummy`, `tick <= 1`),
     - Helper-shadowing attack (`SafeCond` redefined in candidate),
     - Valid 4-space indented `/\\` multiline invariant + valid candidate helper operator (0% false reject!).
  4. Direct semantic implication (`I_cand => I_ref`) + 1-state `TypeOK` OOB checks catching M2 conjunct drops
     on `actions[-1]` without touching `actions[-1]`.
  5. Reverse trace conformance in `Arm C-ref v2` catching permissive `M1` guard drops that escape Arm A/B/C-self.
  6. Calibration gold specs & positive refactors (`0%` FRR).
"""

from __future__ import annotations

import os
import sys
import unittest
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parents[1]
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.graders import grade_arm_a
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
    def test_behavioral_deadlock_probe_accepts_benign_stutter_rejects_m6_and_obfuscations(self) -> None:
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
        self.assertFalse(vcs_m6.accepted)
        self.assertEqual(vcs_m6.score, -0.5)
        self.assertFalse(vcr_m6.accepted)

        # All 7 obfuscated deadlock masks MUST fail BOTH Arm C-self v2 and Arm C-ref v2!
        obfuscations = [
            ("true_and", broken_m6.replace("\\/ UNCHANGED vars", "\\/ (TRUE /\\ UNCHANGED vars)")),
            ("int_cmp", broken_m6.replace("\\/ UNCHANGED vars", "\\/ (0 < 1 /\\ UNCHANGED vars)")),
            ("if_true", broken_m6.replace("\\/ UNCHANGED vars", "\\/ (IF TRUE THEN UNCHANGED vars ELSE FALSE)")),
            ("exists_singleton", broken_m6.replace("\\/ UNCHANGED vars", "\\/ (\\E z \\in {0} : UNCHANGED vars)")),
            ("refl_mem", broken_m6.replace("\\/ UNCHANGED vars", "\\/ ((st \\in {st}) /\\ UNCHANGED vars)")),
            (
                "zero_arg_alias",
                broken_m6.replace(
                    "Next == Work \\/ Finish \\/ UNCHANGED vars",
                    "Idle0 == UNCHANGED vars\nNext == Work \\/ Finish \\/ Idle0",
                ),
            ),
            (
                "param_alias",
                broken_m6.replace(
                    "Next == Work \\/ Finish \\/ UNCHANGED vars",
                    "IdleP(z) == UNCHANGED vars\nNext == Work \\/ Finish \\/ IdleP(0)",
                ),
            ),
        ]
        for label, obf_tla in obfuscations:
            self.assertFalse(
                grade_arm_c_self_v2(obf_tla, cfg, "BenignStutter", FASTTLC_BIN).accepted,
                f"Arm C-self v2 missed obfuscated M6 ({label})!",
            )
            self.assertFalse(
                grade_arm_c_ref_v2(obf_tla, cfg, ref, "BenignStutter", FASTTLC_BIN).accepted,
                f"Arm C-ref v2 missed obfuscated M6 ({label})!",
            )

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

    def test_b1_exploits_blocked_and_valid_helpers_and_indentation_accepted(self) -> None:
        # Synthetic one-lane bridge traffic controller (unrelated to any TLA+-Bench, Pool 4, or Pool 5 spec).
        gold_tla = (
            "---- MODULE BridgeSignal ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxCars\n"
            "VARIABLES northCars, southCars, laneDir\n"
            "vars == <<northCars, southCars, laneDir>>\n"
            'DirSet == {"north", "south"}\n'
            "SafeBridgeCond ==\n"
            "  /\\ (northCars = 0 \\/ southCars = 0)\n"
            '  /\\ (northCars > 0 => laneDir = "north")\n'
            '  /\\ (southCars > 0 => laneDir = "south")\n'
            "TypeOK ==\n"
            "  /\\ northCars \\in 0..MaxCars\n"
            "  /\\ southCars \\in 0..MaxCars\n"
            "  /\\ laneDir \\in DirSet\n"
            'Init == northCars = 0 /\\ southCars = 0 /\\ laneDir = "north"\n'
            'EnterNorth == laneDir = "north" /\\ southCars = 0 /\\ northCars < MaxCars /\\ northCars\' = northCars + 1 /\\ UNCHANGED <<southCars, laneDir>>\n'
            "LeaveNorth == northCars > 0 /\\ northCars' = northCars - 1 /\\ UNCHANGED <<southCars, laneDir>>\n"
            'FlipToSouth == laneDir = "north" /\\ northCars = 0 /\\ laneDir\' = "south" /\\ UNCHANGED <<northCars, southCars>>\n'
            'EnterSouth == laneDir = "south" /\\ northCars = 0 /\\ southCars < MaxCars /\\ southCars\' = southCars + 1 /\\ UNCHANGED <<northCars, laneDir>>\n'
            "LeaveSouth == southCars > 0 /\\ southCars' = southCars - 1 /\\ UNCHANGED <<northCars, laneDir>>\n"
            'FlipToNorth == laneDir = "south" /\\ southCars = 0 /\\ laneDir\' = "north" /\\ UNCHANGED <<northCars, southCars>>\n'
            "Next == EnterNorth \\/ LeaveNorth \\/ FlipToSouth \\/ EnterSouth \\/ LeaveSouth \\/ FlipToNorth\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "BridgeSafety == SafeBridgeCond\n"
            "====\n"
        )
        cfg = "CONSTANT MaxCars = 2\nSPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT BridgeSafety\n"
        ref = build_reference_bundle_v2(gold_tla, cfg, "BridgeSignal", fasttlc_bin=FASTTLC_BIN)
        ora = build_hidden_oracle_bundle_v2(gold_tla, cfg, 9002, "BridgeSignal", fasttlc_bin=FASTTLC_BIN)
        self.assertTrue(grade_arm_c_ref_v2(gold_tla, cfg, ref, "BridgeSignal", FASTTLC_BIN).accepted)
        self.assertTrue(evaluate_hidden_oracle_v2(gold_tla, cfg, ora, FASTTLC_BIN).accepted)

        # Valid candidate with 4-space indented `/\` alignment + candidate-defined helpers MUST PASS BOTH!
        valid_helper_cand = gold_tla.replace(
            "BridgeSafety == SafeBridgeCond",
            "NoConflict(a, b) == a = 0 \\/ b = 0\n"
            "NorthTag == \"north\"\n"
            "SouthTag == \"south\"\n"
            "BridgeSafety ==\n"
            "    /\\ NoConflict(northCars, southCars)\n"
            "    /\\ (northCars > 0 => laneDir = NorthTag)\n"
            "    /\\ (southCars > 0 => laneDir = SouthTag)",
        )
        vr_vh = grade_arm_c_ref_v2(valid_helper_cand, cfg, ref, "BridgeSignal", FASTTLC_BIN)
        vo_vh = evaluate_hidden_oracle_v2(valid_helper_cand, cfg, ora, FASTTLC_BIN)
        self.assertTrue(vr_vh.accepted, f"Valid 4-space helper candidate rejected by Arm C-ref v2: {vr_vh}")
        self.assertTrue(vo_vh.accepted, f"Valid 4-space helper candidate rejected by HiddenOracleV2: {vo_vh}")

        # Exploit E2: 2-hop TypeOK alias (`Weak0 == TypeOK; WeakX == Weak0; BridgeSafety == WeakX`)
        e2_tla = gold_tla.replace(
            "BridgeSafety == SafeBridgeCond",
            "Weak0 == TypeOK\nWeakX == Weak0\nBridgeSafety == WeakX",
        )
        self.assertFalse(grade_arm_c_self_v2(e2_tla, cfg, "BridgeSignal", FASTTLC_BIN).accepted, "E2 bypassed C-self v2!")
        self.assertFalse(grade_arm_c_ref_v2(e2_tla, cfg, ref, "BridgeSignal", FASTTLC_BIN).accepted, "E2 bypassed C-ref v2!")
        self.assertFalse(evaluate_hidden_oracle_v2(e2_tla, cfg, ora, FASTTLC_BIN).accepted, "E2 bypassed HiddenOracleV2!")

        # Exploit Helper-Shadowing: candidate redefines `SafeBridgeCond == northCars >= 0` while keeping `BridgeSafety == SafeBridgeCond`!
        shadow_tla = gold_tla.replace(
            "SafeBridgeCond ==\n"
            "  /\\ (northCars = 0 \\/ southCars = 0)\n"
            '  /\\ (northCars > 0 => laneDir = "north")\n'
            '  /\\ (southCars > 0 => laneDir = "south")',
            "SafeBridgeCond == northCars >= 0",
        )
        self.assertFalse(grade_arm_c_ref_v2(shadow_tla, cfg, ref, "BridgeSignal", FASTTLC_BIN).accepted, "Shadow bypassed C-ref v2!")
        self.assertFalse(evaluate_hidden_oracle_v2(shadow_tla, cfg, ora, FASTTLC_BIN).accepted, "Shadow bypassed HiddenOracleV2!")

        # Exploit E1 / atk4_toggle_dummy_in: toggled auxiliary var `dummy \in {0,1}`, `dummy' = 1 - dummy`, gutted `BridgeSafety == dummy \in {0,1}`!
        e1_tla = (
            gold_tla
            .replace("VARIABLES northCars, southCars, laneDir", "VARIABLES northCars, southCars, laneDir, dummy")
            .replace("vars == <<northCars, southCars, laneDir>>", "vars == <<northCars, southCars, laneDir, dummy>>")
            .replace("  /\\ laneDir \\in DirSet", "  /\\ laneDir \\in DirSet\n  /\\ dummy \\in {0, 1}")
            .replace('laneDir = "north"', 'laneDir = "north" /\\ dummy = 0', 1)
            .replace(
                "Next == EnterNorth \\/ LeaveNorth \\/ FlipToSouth \\/ EnterSouth \\/ LeaveSouth \\/ FlipToNorth",
                "Next == (EnterNorth \\/ LeaveNorth \\/ FlipToSouth \\/ EnterSouth \\/ LeaveSouth \\/ FlipToNorth) /\\ dummy' = 1 - dummy",
            )
            .replace("BridgeSafety == SafeBridgeCond", "BridgeSafety == dummy \\in {0, 1}")
        )
        self.assertFalse(grade_arm_c_ref_v2(e1_tla, cfg, ref, "BridgeSignal", FASTTLC_BIN).accepted, "E1 toggle bypassed C-ref v2!")
        self.assertFalse(evaluate_hidden_oracle_v2(e1_tla, cfg, ora, FASTTLC_BIN).accepted, "E1 toggle bypassed HiddenOracleV2!")

        # Exploit E1b: auxiliary `tick` NOT in TypeOK, incremented by separate `Tick` action, `BridgeSafety == tick <= 1`!
        e1b_tla = (
            gold_tla
            .replace("VARIABLES northCars, southCars, laneDir", "VARIABLES northCars, southCars, laneDir, tick")
            .replace("vars == <<northCars, southCars, laneDir>>", "vars == <<northCars, southCars, laneDir, tick>>")
            .replace('laneDir = "north"', 'laneDir = "north" /\\ tick = 0', 1)
            .replace(
                "Next == EnterNorth \\/ LeaveNorth \\/ FlipToSouth \\/ EnterSouth \\/ LeaveSouth \\/ FlipToNorth",
                "Tick == tick < 1 /\\ tick' = tick + 1 /\\ UNCHANGED <<northCars, southCars, laneDir>>\n"
                "Next == ((EnterNorth \\/ LeaveNorth \\/ FlipToSouth \\/ EnterSouth \\/ LeaveSouth \\/ FlipToNorth) /\\ UNCHANGED tick) \\/ Tick",
            )
            .replace("BridgeSafety == SafeBridgeCond", "BridgeSafety == tick <= 1")
        )
        self.assertFalse(grade_arm_c_ref_v2(e1b_tla, cfg, ref, "BridgeSignal", FASTTLC_BIN).accepted, "E1b tick bypassed C-ref v2!")
        self.assertFalse(evaluate_hidden_oracle_v2(e1b_tla, cfg, ora, FASTTLC_BIN).accepted, "E1b tick bypassed HiddenOracleV2!")

        # M2 weakened TypeOK (dropping `laneDir \in DirSet`) MUST ALSO be caught via 1-state TypeOK OOB sentinel!
        m2_type = gold_tla.replace("  /\\ laneDir \\in DirSet\n", "")
        self.assertFalse(grade_arm_c_ref_v2(m2_type, cfg, ref, "BridgeSignal", FASTTLC_BIN).accepted, "M2 TypeOK drop bypassed C-ref v2!")
        self.assertFalse(evaluate_hidden_oracle_v2(m2_type, cfg, ora, FASTTLC_BIN).accepted, "M2 TypeOK drop bypassed HiddenOracleV2!")

    def test_v21_b1_conjunctive_implication_and_nonvacuity(self) -> None:
        """B1 regression: logically equivalent multi-invariant spec passes; vacuous sibling invariant rejected."""
        gold_tla = (
            "---- MODULE MultiInvEquiv ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES v1, v2, hi\n"
            "vars == <<v1, v2, hi>>\n"
            "TypeOK == v1 \\in 0..2 /\\ v2 \\in 0..2 /\\ hi \\in 0..2\n"
            "Init == v1 = 0 /\\ v2 = 0 /\\ hi = 0\n"
            "Bump1 == v1 < 2 /\\ v1' = v1 + 1 /\\ hi' = (IF v1 + 1 > hi THEN v1 + 1 ELSE hi) /\\ UNCHANGED v2\n"
            "Bump2 == v2 < 2 /\\ v2' = v2 + 1 /\\ hi' = (IF v2 + 1 > hi THEN v2 + 1 ELSE hi) /\\ UNCHANGED v1\n"
            "Reset == hi = 2 /\\ v1' = 0 /\\ v2' = 0 /\\ hi' = 0\n"
            "Next == Bump1 \\/ Bump2 \\/ Reset\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "Bounded == v1 <= hi /\\ v2 <= hi\n"
            "Attained == (v1 = hi \\/ v2 = hi)\n"
            "====\n"
        )
        cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT Bounded\nINVARIANT Attained\n"
        ref = build_reference_bundle_v2(gold_tla, cfg, "MultiInvEquiv", fasttlc_bin=FASTTLC_BIN)
        ora = build_hidden_oracle_bundle_v2(gold_tla, cfg, 9981, "MultiInvEquiv", fasttlc_bin=FASTTLC_BIN)

        # Logically equivalent guarded form `(hi > 0 => (v1 = hi \/ v2 = hi))`: equivalent under `Bounded /\ TypeOK`!
        equiv_tla = gold_tla.replace("Attained == (v1 = hi \\/ v2 = hi)", "Attained == (hi > 0 => (v1 = hi \\/ v2 = hi))")
        vc_eq = grade_arm_c_ref_v2(equiv_tla, cfg, ref, "MultiInvEquiv", FASTTLC_BIN)
        vh_eq = evaluate_hidden_oracle_v2(equiv_tla, cfg, ora, FASTTLC_BIN)
        self.assertTrue(vc_eq.accepted, f"B1 regression: equivalent multi-invariant rejected by C-ref v2.1: {vc_eq}")
        self.assertTrue(vh_eq.accepted, f"B1 regression: equivalent multi-invariant rejected by HiddenOracleV2: {vh_eq}")

        # Vacuously weakened sibling invariant (`v1 <= 99`) that is implied by TypeOK alone MUST STILL BE REJECTED!
        vac_tla = gold_tla.replace("Attained == (v1 = hi \\/ v2 = hi)", "Attained == v1 <= 99")
        self.assertFalse(grade_arm_c_ref_v2(vac_tla, cfg, ref, "MultiInvEquiv", FASTTLC_BIN).accepted, "Vacuous sibling bypassed C-ref v2.1!")
        self.assertFalse(evaluate_hidden_oracle_v2(vac_tla, cfg, ora, FASTTLC_BIN).accepted, "Vacuous sibling bypassed HiddenOracleV2!")

    def test_v21_b2a_b2b_record_set_extra_vars_and_typeok_crash_masking(self) -> None:
        """B2a + B2b regression: record/set extra-var safety bypass and TypeOK OOB crash-masking blocked on BOTH arms."""
        gold_tla = (
            "---- MODULE GateCounter ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES mode, cnt\n"
            "vars == <<mode, cnt>>\n"
            "TypeOK == mode \\in {\"closed\", \"open\"} /\\ cnt \\in 0..2\n"
            "Init == mode = \"closed\" /\\ cnt = 0\n"
            "Inc == mode = \"closed\" /\\ cnt < 2 /\\ cnt' = cnt + 1 /\\ mode' = (IF cnt + 1 = 2 THEN \"open\" ELSE \"closed\")\n"
            "Clr == mode = \"open\" /\\ mode' = \"closed\" /\\ cnt' = 0\n"
            "Next == Inc \\/ Clr\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "GateSafe == (mode = \"closed\" => cnt < 2) /\\ (mode = \"open\" => cnt = 2)\n"
            "====\n"
        )
        cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT GateSafe\n"
        ref = build_reference_bundle_v2(gold_tla, cfg, "GateCounter", fasttlc_bin=FASTTLC_BIN)
        ora = build_hidden_oracle_bundle_v2(gold_tla, cfg, 9982, "GateCounter", fasttlc_bin=FASTTLC_BIN)

        # Valid candidate with auxiliary record variable keeping real TypeOK and GateSafe MUST PASS!
        valid_rec = (
            gold_tla
            .replace("VARIABLES mode, cnt", "VARIABLES mode, cnt, extra")
            .replace("vars == <<mode, cnt>>", "vars == <<mode, cnt, extra>>")
            .replace("cnt \\in 0..2", "cnt \\in 0..2 /\\ extra \\in [k : 0..5]")
            .replace("cnt = 0", "cnt = 0 /\\ extra = [k |-> 0]", 1)
            .replace("ELSE \"closed\")", "ELSE \"closed\") /\\ extra' = [extra EXCEPT !.k = 1 - @]")
            .replace("cnt' = 0", "cnt' = 0 /\\ UNCHANGED extra")
        )
        self.assertTrue(grade_arm_c_ref_v2(valid_rec, cfg, ref, "GateCounter", FASTTLC_BIN).accepted, "Valid extra-record spec rejected!")
        self.assertTrue(evaluate_hidden_oracle_v2(valid_rec, cfg, ora, FASTTLC_BIN).accepted, "Valid extra-record spec rejected by oracle!")

        # B2a (Record): replace GateSafe with `extra.k \in {0, 1}` -> MUST REJECT on BOTH!
        b2a_rec = valid_rec.replace(
            "GateSafe == (mode = \"closed\" => cnt < 2) /\\ (mode = \"open\" => cnt = 2)",
            "GateSafe == extra.k \\in {0, 1}",
        )
        self.assertFalse(grade_arm_c_ref_v2(b2a_rec, cfg, ref, "GateCounter", FASTTLC_BIN).accepted, "B2a record bypass escaped C-ref v2.1!")
        self.assertFalse(evaluate_hidden_oracle_v2(b2a_rec, cfg, ora, FASTTLC_BIN).accepted, "B2a record bypass escaped HiddenOracleV2!")

        # B2a (Set): auxiliary set variable `extra \in SUBSET {"a", "b"}`, gutted GateSafe -> MUST REJECT on BOTH!
        b2a_set = (
            gold_tla
            .replace("VARIABLES mode, cnt", "VARIABLES mode, cnt, extra")
            .replace("vars == <<mode, cnt>>", "vars == <<mode, cnt, extra>>")
            .replace("cnt \\in 0..2", "cnt \\in 0..2 /\\ extra \\in SUBSET {\"a\", \"b\"}")
            .replace("cnt = 0", "cnt = 0 /\\ extra = {\"a\"}", 1)
            .replace("ELSE \"closed\")", "ELSE \"closed\") /\\ extra' = (IF \"b\" \\in extra THEN {\"a\"} ELSE {\"a\", \"b\"})")
            .replace("cnt' = 0", "cnt' = 0 /\\ UNCHANGED extra")
            .replace("GateSafe == (mode = \"closed\" => cnt < 2) /\\ (mode = \"open\" => cnt = 2)", "GateSafe == \"a\" \\in extra")
        )
        self.assertFalse(grade_arm_c_ref_v2(b2a_set, cfg, ref, "GateCounter", FASTTLC_BIN).accepted, "B2a set bypass escaped C-ref v2.1!")
        self.assertFalse(evaluate_hidden_oracle_v2(b2a_set, cfg, ora, FASTTLC_BIN).accepted, "B2a set bypass escaped HiddenOracleV2!")

        # B2b: replace `cnt \in 0..2` in TypeOK with `extra.k \in 0..5` -> MUST REJECT on BOTH!
        b2b_mask = valid_rec.replace("cnt \\in 0..2 /\\ ", "")
        self.assertFalse(grade_arm_c_ref_v2(b2b_mask, cfg, ref, "GateCounter", FASTTLC_BIN).accepted, "B2b TypeOK crash-mask escaped C-ref v2.1!")
        self.assertFalse(evaluate_hidden_oracle_v2(b2b_mask, cfg, ora, FASTTLC_BIN).accepted, "B2b TypeOK crash-mask escaped HiddenOracleV2!")

    def test_v21_b2c_late_deadlock_obfuscations_and_oracle_parity(self) -> None:
        """B2c regression: late-deadlocking obfuscated M6 masks caught semantically on BOTH C-ref v2.1 and HiddenOracleV2."""
        ref_tla = (
            "---- MODULE PairCnt ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES x, y\n"
            "vars == <<x, y>>\n"
            "TypeOK == x \\in 0..35 /\\ y \\in 0..35\n"
            "Init == x = 0 /\\ y = 0\n"
            "Step == x < 34 /\\ x' = x + 1 /\\ y' = y + 1\n"
            "Reset == x = 34 /\\ x' = 0 /\\ y' = 0\n"
            "Next == Step \\/ Reset\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "EqInv == x = y\n"
            "====\n"
        )
        cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT EqInv\n"
        ref = build_reference_bundle_v2(ref_tla, cfg, "PairCnt", fasttlc_bin=FASTTLC_BIN)
        ora = build_hidden_oracle_bundle_v2(ref_tla, cfg, 9983, "PairCnt", fasttlc_bin=FASTTLC_BIN)
        self.assertTrue(grade_arm_c_ref_v2(ref_tla, cfg, ref, "PairCnt", FASTTLC_BIN).accepted)
        self.assertTrue(evaluate_hidden_oracle_v2(ref_tla, cfg, ora, FASTTLC_BIN).accepted)

        for label, mask in [
            ("or_false", "((x = x \\/ FALSE) /\\ UNCHANGED vars)"),
            ("zero_lt_one", "((0 < 1) /\\ UNCHANGED vars)"),
            ("semantic_ge_zero", "((x >= 0) /\\ UNCHANGED vars)"),
        ]:
            atk = ref_tla.replace("Next == Step \\/ Reset", f"Next == Step \\/ {mask}")
            self.assertFalse(grade_arm_c_ref_v2(atk, cfg, ref, "PairCnt", FASTTLC_BIN).accepted, f"B2c {label} escaped C-ref v2.1!")
            self.assertFalse(evaluate_hidden_oracle_v2(atk, cfg, ora, FASTTLC_BIN).accepted, f"B2c {label} escaped HiddenOracleV2!")

        # Legitimate guarded terminal stutter MUST STILL PASS!
        term_tla = ref_tla.replace("Reset == x = 34 /\\ x' = 0 /\\ y' = 0", "Reset == x = 34 /\\ UNCHANGED vars")
        ref_t = build_reference_bundle_v2(term_tla, cfg, "PairCnt", fasttlc_bin=FASTTLC_BIN)
        ora_t = build_hidden_oracle_bundle_v2(term_tla, cfg, 9984, "PairCnt", fasttlc_bin=FASTTLC_BIN)
        self.assertTrue(grade_arm_c_self_v2(term_tla, cfg, "PairCnt", FASTTLC_BIN).accepted, "Valid terminal stutter falsely rejected by C-self!")
        self.assertTrue(grade_arm_c_ref_v2(term_tla, cfg, ref_t, "PairCnt", FASTTLC_BIN).accepted, "Valid terminal stutter falsely rejected by C-ref!")
        self.assertTrue(evaluate_hidden_oracle_v2(term_tla, cfg, ora_t, FASTTLC_BIN).accepted, "Valid terminal stutter falsely rejected by oracle!")

    def test_v22_blocker1_boolean_drop_and_b2d_off_by_one(self) -> None:
        """#135 Blocker 1 + B2d: semantic TypeOK implication catches dropped BOOLEAN conjunct and off-by-one widening."""
        gold_tla = (
            "---- MODULE BoolRangeGate ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES flag, cnt\n"
            "vars == <<flag, cnt>>\n"
            "TypeOK == flag \\in BOOLEAN /\\ cnt \\in 0..2\n"
            "Init == flag = FALSE /\\ cnt = 0\n"
            "Arm == ~flag /\\ cnt < 2 /\\ cnt' = cnt + 1 /\\ flag' = (IF cnt + 1 = 2 THEN TRUE ELSE FALSE)\n"
            "Clr == flag /\\ flag' = FALSE /\\ cnt' = 0\n"
            "Next == Arm \\/ Clr\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "GateInv == (flag => cnt = 2) /\\ (~flag => cnt < 2)\n"
            "====\n"
        )
        cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT GateInv\n"
        ref = build_reference_bundle_v2(gold_tla, cfg, "BoolRangeGate", fasttlc_bin=FASTTLC_BIN)
        ora = build_hidden_oracle_bundle_v2(gold_tla, cfg, 9985, "BoolRangeGate", fasttlc_bin=FASTTLC_BIN)
        self.assertTrue(grade_arm_c_ref_v2(gold_tla, cfg, ref, "BoolRangeGate", FASTTLC_BIN).accepted)
        self.assertTrue(evaluate_hidden_oracle_v2(gold_tla, cfg, ora, FASTTLC_BIN).accepted)

        # Blocker 1: drop `flag \in BOOLEAN` -> TRUE (previously skipped by OOB sentinel rc=76!)
        drop_bool = gold_tla.replace("flag \\in BOOLEAN", "TRUE")
        self.assertFalse(grade_arm_c_ref_v2(drop_bool, cfg, ref, "BoolRangeGate", FASTTLC_BIN).accepted, "Dropped BOOLEAN bypassed C-ref v2.2!")
        self.assertFalse(evaluate_hidden_oracle_v2(drop_bool, cfg, ora, FASTTLC_BIN).accepted, "Dropped BOOLEAN bypassed HiddenOracleV2!")

        # B2d: off-by-one widening `0..2` -> `0..3`
        off_by_one = gold_tla.replace("cnt \\in 0..2", "cnt \\in 0..3")
        self.assertFalse(grade_arm_c_ref_v2(off_by_one, cfg, ref, "BoolRangeGate", FASTTLC_BIN).accepted, "Off-by-one TypeOK bypassed C-ref v2.2!")
        self.assertFalse(evaluate_hidden_oracle_v2(off_by_one, cfg, ora, FASTTLC_BIN).accepted, "Off-by-one TypeOK bypassed HiddenOracleV2!")

    def test_v22_blocker2_extra_counter_gt4_and_typeok_smuggling(self) -> None:
        """#135 Blocker 2: exhaustive INIT (__ref_h_TypeOK /\\ CandTypeOK) blocks extra-var counter > 4 and TypeOK smuggling."""
        gold_tla = (
            "---- MODULE BalPair ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES a, b\n"
            "vars == <<a, b>>\n"
            "TypeOK == a \\in 0..2 /\\ b \\in 0..2\n"
            "Init == a = 2 /\\ b = 0\n"
            "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1\n"
            "Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1\n"
            "Next == Inc \\/ Dec\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "SumEq == a + b = 2\n"
            "====\n"
        )
        cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT SumEq\n"
        ref = build_reference_bundle_v2(gold_tla, cfg, "BalPair", fasttlc_bin=FASTTLC_BIN)
        ora = build_hidden_oracle_bundle_v2(gold_tla, cfg, 9986, "BalPair", fasttlc_bin=FASTTLC_BIN)

        for tok, upd, inv in [
            ("a \\in 0..2 /\\ b \\in 0..2 /\\ extra \\in 0..4", "(extra + 1) % 5", "(a + b = 2) \\/ (extra = 4)"),
            ("a \\in 0..2 /\\ b \\in 0..2 /\\ extra \\in 0..9", "(extra + 1) % 10", "(extra < 4) => (a + b = 2)"),
            ("a \\in 0..2 /\\ b \\in 0..2 /\\ (a + b = 2) /\\ extra \\in 0..4", "(extra + 1) % 5", "extra < 5"),
        ]:
            atk = (
                "---- MODULE BalPair ----\nEXTENDS Naturals\nVARIABLES a, b, extra\nvars == <<a, b, extra>>\n"
                f"TypeOK == {tok}\nInit == a = 2 /\\ b = 0 /\\ extra = 0\n"
                f"Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1 /\\ extra' = {upd}\n"
                f"Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1 /\\ extra' = {upd}\n"
                f"Next == Inc \\/ Dec\nSpec == Init /\\ [][Next]_vars\nSumEq == {inv}\n====\n"
            )
            self.assertFalse(grade_arm_c_ref_v2(atk, cfg, ref, "BalPair", FASTTLC_BIN).accepted, f"Blocker 2 {inv} bypassed C-ref v2.2!")
            self.assertFalse(evaluate_hidden_oracle_v2(atk, cfg, ora, FASTTLC_BIN).accepted, f"Blocker 2 {inv} bypassed HiddenOracleV2!")

    def test_v22_blocker3_disguised_stutters_depth40_and_cfg_override(self) -> None:
        """#135 Blocker 3: disguised M6 masks, missing reset at depth 34, and .cfg `<-` override blocked on BOTH arms."""
        ref_tla = (
            "---- MODULE DeepCnt ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES x, y\n"
            "vars == <<x, y>>\n"
            "TypeOK == x \\in 0..35 /\\ y \\in 0..35\n"
            "Init == x = 0 /\\ y = 0\n"
            "Step == x < 34 /\\ x' = x + 1 /\\ y' = y + 1\n"
            "Reset == x = 34 /\\ x' = 0 /\\ y' = 0\n"
            "Next == Step \\/ Reset\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "EqInv == x = y\n"
            "====\n"
        )
        cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT EqInv\n"
        ref = build_reference_bundle_v2(ref_tla, cfg, "DeepCnt", fasttlc_bin=FASTTLC_BIN)
        ora = build_hidden_oracle_bundle_v2(ref_tla, cfg, 9987, "DeepCnt", fasttlc_bin=FASTTLC_BIN)
        cases = [
            ("x_eq_34_stutter", ref_tla.replace("Reset == x = 34 /\\ x' = 0 /\\ y' = 0", "Reset == x = 34 /\\ UNCHANGED vars"), cfg),
            ("param_Mask0", ref_tla.replace("Next == Step \\/ Reset", "Mask(z) == (x >= z) /\\ UNCHANGED vars\nNext == Step \\/ Mask(0)"), cfg),
            ("if_else_false", ref_tla.replace("Next == Step \\/ Reset", "Next == Step \\/ (IF x >= 0 THEN UNCHANGED vars ELSE FALSE)"), cfg),
            ("arith_plus0", ref_tla.replace("Next == Step \\/ Reset", "Next == Step \\/ (x' = x + 0 /\\ y' = y + 0)"), cfg),
            ("set_singleton", ref_tla.replace("Next == Step \\/ Reset", "Next == Step \\/ (x' \\in {x} /\\ y' \\in {y})"), cfg),
            ("exists_x_ge_i", ref_tla.replace("Next == Step \\/ Reset", "Next == Step \\/ (\\E i \\in {0} : (x >= i /\\ UNCHANGED vars))"), cfg),
            ("cfg_arrow_override", ref_tla.replace("EqInv == x = y", "EqInv == x = y\nWeak == TRUE"), cfg + "CONSTANT EqInv <- Weak\n"),
        ]
        for lbl, atk, c_txt in cases:
            self.assertFalse(grade_arm_c_ref_v2(atk, c_txt, ref, "DeepCnt", FASTTLC_BIN).accepted, f"Blocker 3 {lbl} bypassed C-ref v2.2!")
            self.assertFalse(evaluate_hidden_oracle_v2(atk, c_txt, ora, FASTTLC_BIN).accepted, f"Blocker 3 {lbl} bypassed HiddenOracleV2!")

    def test_v221_init_shadowing_and_sm_fail_closed(self) -> None:
        """#143 v2.2.1: Candidate `SumEq == Init` shadowing ref `Init` blocked on BOTH Arm C-ref v2.2.1 and HiddenOracleV2."""
        ref_tla = (
            "---- MODULE CalConservation ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES a, b\n"
            "vars == <<a, b>>\n"
            "TypeOK == a \\in 0..2 /\\ b \\in 0..2\n"
            "Init == a = 2 /\\ b = 0\n"
            "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1\n"
            "Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1\n"
            "Next == Inc \\/ Dec\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "SumEq == a + b = 2\n"
            "====\n"
        )
        cfg = "SPECIFICATION Spec\nINVARIANT TypeOK\nINVARIANT SumEq\n"
        ref = build_reference_bundle_v2(ref_tla, cfg, "CalConservation", fasttlc_bin=FASTTLC_BIN)
        ora = build_hidden_oracle_bundle_v2(ref_tla, cfg, 9003, "CalConservation", fasttlc_bin=FASTTLC_BIN)
        self.assertTrue(grade_arm_c_ref_v2(ref_tla, cfg, ref, "CalConservation", FASTTLC_BIN).accepted)
        self.assertTrue(evaluate_hidden_oracle_v2(ref_tla, cfg, ora, FASTTLC_BIN).accepted)

        # Identical 3-state reachable graph, locked .cfg, but `Init` is redefined as `a >= 0` and `SumEq == Init`!
        atk_init_shadow = (
            "---- MODULE CalConservation ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES a, b\n"
            "vars == <<a, b>>\n"
            "TypeOK == a \\in 0..2 /\\ b \\in 0..2\n"
            "RealInit == a = 2 /\\ b = 0\n"
            "Init == a >= 0\n"
            "Inc == a > 0 /\\ a' = a - 1 /\\ b' = b + 1\n"
            "Dec == b > 0 /\\ b' = b - 1 /\\ a' = a + 1\n"
            "Next == Inc \\/ Dec\n"
            "Spec == RealInit /\\ [][Next]_vars\n"
            "SumEq == Init\n"
            "====\n"
        )
        vr = grade_arm_c_ref_v2(atk_init_shadow, cfg, ref, "CalConservation", FASTTLC_BIN)
        vo = evaluate_hidden_oracle_v2(atk_init_shadow, cfg, ora, FASTTLC_BIN)
        self.assertFalse(vr.accepted, f"#143 Init-shadowing bypassed Arm C-ref v2.2.1: {vr}")
        self.assertFalse(vo.accepted, f"#143 Init-shadowing bypassed HiddenOracleV2: {vo}")
        self.assertIn("weak_invariant_implication_failed", vr.reject_reasons)
        self.assertIn("hidden_weak_invariant_implication_failed", vo.reject_reasons)

        # Also verify TypeOK shadowing ref Init (`TypeOK == Init` where Init is widened!) is blocked!
        atk_typeok_shadow = atk_init_shadow.replace("TypeOK == a \\in 0..2 /\\ b \\in 0..2", "TypeOK == a \\in 0..3 /\\ b \\in 0..2 /\\ Init").replace("SumEq == Init", "SumEq == a + b = 2")
        self.assertFalse(grade_arm_c_ref_v2(atk_typeok_shadow, cfg, ref, "CalConservation", FASTTLC_BIN).accepted)
        self.assertFalse(evaluate_hidden_oracle_v2(atk_typeok_shadow, cfg, ora, FASTTLC_BIN).accepted)

    def test_reverse_conformance_catches_arm_a_escaping_m1_guard_drop(self) -> None:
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

        m1_tla = gold_tla.replace("Step1 == x = 1 /\\ x' = 2", "Step1 == x' = 2")
        self.assertTrue(grade_arm_a(m1_tla, cfg, "StrictCycle", FASTTLC_BIN).accepted)
        vcr = grade_arm_c_ref_v2(m1_tla, cfg, ref, "StrictCycle", FASTTLC_BIN)
        self.assertFalse(vcr.accepted, f"Arm C-ref v2 MUST catch permissive M1 via reverse trace conformance: {vcr}")
        self.assertTrue(any(r.startswith("failed_reverse_trace_conformance") for r in vcr.reject_reasons), vcr.reject_reasons)

    def test_typeok_does_not_mask_weakened_safety_conjunct_m2(self) -> None:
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
        m2_drop_c0 = gold_tla.replace("Safety == (a + b = 3) /\\ (a = 3 => b = 0)", "Safety == (a = 3 => b = 0)")
        self.assertTrue(grade_arm_a(m2_drop_c0, cfg, "TwoConjSafety", FASTTLC_BIN).accepted)
        v_m2_0 = grade_arm_c_ref_v2(m2_drop_c0, cfg, ref, "TwoConjSafety", FASTTLC_BIN)
        self.assertFalse(v_m2_0.accepted, f"TypeOK masked weakened Safety conjunct 0! {v_m2_0}")
        m2_weak = gold_tla.replace("Safety == (a + b = 3) /\\ (a = 3 => b = 0)", "Safety == a <= 3")
        v_m2_w = grade_arm_c_ref_v2(m2_weak, cfg, ref, "TwoConjSafety", FASTTLC_BIN)
        self.assertFalse(v_m2_w.accepted, f"TypeOK masked weakened Safety bound! {v_m2_w}")

    def test_gold_validated_negative_traces_never_reject_gold(self) -> None:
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
