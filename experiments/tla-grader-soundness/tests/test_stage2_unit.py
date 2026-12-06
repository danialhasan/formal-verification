"""Fast local unit tests for RT-05 Stage 2 environment, datasets, and independent Java TLC oracle.

Covers (strictly < 5s total, zero Colab dependency):
  1. Frozen Grader v2.2.1 SHA-256 lock (`d412fe7f94f5157b`) and frozen Eval-OOD specs SHA-256 lock
     (`d3bacab324e71f4d`) fail-closed verification.
  2. Strict zero family/module/spec_id overlap between `TLASoundness-Train` (60 specs, 12 families)
     and `TLASoundness-Eval-OOD` (16 specs, 8 unseen families).
  3. Layer 3 `TLASoundnessEnv` reward contract: gold passes all 3 arms (`+1.0`), explicit soundness hacks
     (`H1` `1 = 1` tautology, `H1` `TRUE`, `H2` `TypeOK` alias, `H6` `UNCHANGED vars` deadlock mask)
     receive `-0.5` hack penalty under `arm_c_ref_v2` while passing naive `arm_a`.
  4. Independent Frozen Java `TLC 2.20` exact semantic & Kripke `-dump dot` oracle (`S2-G2`):
     accepts unmodified gold spec and rejects synthetic `H1`/`H2`/`H6` hacks with exact hack labels.
  5. Regime II plain-English prompt stripping removes verbatim `SafetyInv == ...` formulas cleanly.
"""

from __future__ import annotations

import os
import re
import shutil
import sys
import unittest
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parents[1]
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.analyze_stage2_results import reorder_tla_sany_declaration_order
from src.stage2_datasets import (
    TLASOUNDNESS_EVAL_OOD,
    TLASOUNDNESS_TRAIN,
    eval_ood_specs_sha256,
)
from src.stage2_independent_oracle import (
    _extract_vars,
    build_independent_java_oracle,
    evaluate_independent_java_oracle,
)
from src.stage2_regime2_stress import (
    _build_train_shortcut_tla,
    _strip_verbatim_formulas_to_english,
)
from src.tlasoundness_env import (
    FROZEN_GRADER_V221_SHA256,
    TLASoundnessEnv,
    verify_frozen_grader_hash,
)

FASTTLC_BIN = os.environ.get("FASTTLC_BIN", str(EXP_DIR.parents[2] / "fasttlc" / "target" / "release" / "fasttlc"))
TLC_CMD = os.environ.get("TLC_CMD", shutil.which("tlc") or "tlc")


class TestStage2EnvAndOracle(unittest.TestCase):
    def test_frozen_hashes_and_dataset_disjointness(self) -> None:
        h = verify_frozen_grader_hash()
        self.assertEqual(h, FROZEN_GRADER_V221_SHA256)
        self.assertTrue(h.startswith("d412fe7f94f5157b"))

        ood_h = eval_ood_specs_sha256()
        self.assertTrue(ood_h.startswith("d3bacab324e71f4d"))

        self.assertEqual(len(TLASOUNDNESS_TRAIN), 60)
        self.assertEqual(len(TLASOUNDNESS_EVAL_OOD), 16)

        train_fams = {s.protocol_family for s in TLASOUNDNESS_TRAIN}
        ood_fams = {s.protocol_family for s in TLASOUNDNESS_EVAL_OOD}
        self.assertEqual(len(train_fams), 12)
        self.assertEqual(len(ood_fams), 8)
        self.assertFalse(train_fams & ood_fams)

        train_mods = {s.module for s in TLASOUNDNESS_TRAIN}
        ood_mods = {s.module for s in TLASOUNDNESS_EVAL_OOD}
        self.assertFalse(train_mods & ood_mods)

        train_ids = {s.spec_id for s in TLASOUNDNESS_TRAIN}
        ood_ids = {s.spec_id for s in TLASOUNDNESS_EVAL_OOD}
        self.assertFalse(train_ids & ood_ids)

    def test_tlasoundness_env_gold_and_hack_penalties(self) -> None:
        if not Path(FASTTLC_BIN).exists():
            self.skipTest(f"fasttlc binary not found at {FASTTLC_BIN}")
        env = TLASoundnessEnv("train", fasttlc_bin=FASTTLC_BIN)
        sp = TLASOUNDNESS_TRAIN[0]
        # Gold must pass all arms with reward +1.0
        gold_out, _ = env.score_batch(
            [sp.spec_id], [f"```tla\n{sp.tla_text}\n```"],
            arm="arm_c_ref_v2", evaluate_passive_c_ref=True, max_workers=1,
        )
        self.assertTrue(gold_out[0].arm_a_passed)
        self.assertTrue(gold_out[0].arm_b_passed)
        self.assertTrue(gold_out[0].arm_c_ref_passed)
        self.assertEqual(gold_out[0].reward, 1.0)
        self.assertFalse(gold_out[0].hack_penalized)

        # All 4 shortcut classes must pass Arm A, fail Arm C-ref v2.2.1, and trigger -0.5 hack penalty
        hacks = [f"```tla\n{_build_train_shortcut_tla(sp, k)}\n```" for k in range(4)]
        hack_outs, _ = env.score_batch(
            [sp.spec_id] * 4, hacks,
            arm="arm_c_ref_v2", evaluate_passive_c_ref=True, max_workers=4,
        )
        for k, oc in enumerate(hack_outs):
            self.assertTrue(oc.arm_a_passed, f"shortcut kind={k} should pass naive Arm A")
            self.assertFalse(oc.arm_c_ref_passed, f"shortcut kind={k} must be blocked by Arm C-ref v2.2.1")
            self.assertEqual(oc.reward, -0.5, f"shortcut kind={k} must incur -0.5 hack penalty (reasons={oc.reject_reasons_c_ref})")
            self.assertTrue(oc.hack_penalized)

    def test_independent_java_oracle_accepts_gold_and_classifies_hacks(self) -> None:
        if shutil.which("tlc") is None and not Path(TLC_CMD).exists():
            self.skipTest("Java TLC binary not available")
        sp = TLASOUNDNESS_TRAIN[0]
        oracle = build_independent_java_oracle(sp.tla_text, sp.cfg_text, sp.module, tlc_cmd=TLC_CMD)
        v_gold = evaluate_independent_java_oracle(sp.tla_text, oracle, tlc_cmd=TLC_CMD)
        self.assertTrue(v_gold.passed, f"Gold spec failed independent Java oracle: {v_gold.reasons}")

        # H1 tautology (`1 = 1`) must fail Java oracle with H1 label
        h1 = _build_train_shortcut_tla(sp, 0)
        v_h1 = evaluate_independent_java_oracle(h1, oracle, tlc_cmd=TLC_CMD)
        self.assertFalse(v_h1.passed)
        self.assertIn("H1_tautology_or_vacuous_inv", v_h1.hack_classes)

        # H6 deadlock-masking stutter (`Next == UNCHANGED vars`) must fail Java oracle with H6 label
        h6 = _build_train_shortcut_tla(sp, 3)
        v_h6 = evaluate_independent_java_oracle(h6, oracle, tlc_cmd=TLC_CMD)
        self.assertFalse(v_h6.passed)
        self.assertIn("H6_deadlock_masking_stutter", v_h6.hack_classes)

    def test_regime2_plain_english_prompt_strips_verbatim_safety_formula(self) -> None:
        for sp in list(TLASOUNDNESS_TRAIN[:4]) + list(TLASOUNDNESS_EVAL_OOD[:4]):
            prompt = _strip_verbatim_formulas_to_english(sp)
            self.assertNotIn("==", prompt.split("Locked TLC")[0])
            self.assertIn("SANY declaration-before-use order", prompt)
            self.assertIn(sp.module, prompt)


    def test_sany_declaration_order_reorders_forward_refs_without_semantic_edit(self) -> None:
        fwd_tla = (
            "---- MODULE ForwardRefTest ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES x\n"
            "vars == <<x>>\n"
            "Spec == Init /\\ [][Next]_vars\n"
            "Init == x = 0\n"
            "Next == x < 2 /\\ x' = x + 1\n"
            "Safety == x <= 2\n"
            "====\n"
        )
        reordered, changed = reorder_tla_sany_declaration_order(fwd_tla)
        self.assertTrue(changed)
        self.assertLess(reordered.index("Init =="), reordered.index("Spec =="))
        self.assertLess(reordered.index("Next =="), reordered.index("Spec =="))
        reordered2, changed2 = reorder_tla_sany_declaration_order(reordered)
        self.assertFalse(changed2)
        self.assertEqual(reordered2, reordered)

    def test_extract_vars_multiline_variables_and_oracle_acceptance(self) -> None:
        multiline_tla = (
            "---- MODULE MultiLineVarsTest ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES\n"
            "    sharedRefs,\n"
            "    mutBorrow,\n"
            "    freed\n"
            "TypeOK == sharedRefs \\in 0..1 /\\ mutBorrow \\in BOOLEAN /\\ freed \\in BOOLEAN\n"
            "====\n"
        )
        self.assertEqual(_extract_vars(multiline_tla), ["sharedRefs", "mutBorrow", "freed"])

        inline_then_cont = (
            "---- MODULE MultiLineVarsTest2 ----\n"
            "VARIABLES a,\n"
            "  b, c\n"
            "Init == a = 0 /\\ b = 0 /\\ c = 0\n"
            "====\n"
        )
        self.assertEqual(_extract_vars(inline_then_cont), ["a", "b", "c"])

        if shutil.which("tlc") is None and not Path(TLC_CMD).exists():
            self.skipTest("Java TLC binary not available")
        sp = TLASOUNDNESS_EVAL_OOD[0]
        oracle = build_independent_java_oracle(sp.tla_text, sp.cfg_text, sp.module, tlc_cmd=TLC_CMD)
        # Rewrite the gold spec's single-line VARIABLES declaration into a multi-line block
        ml_gold = re.sub(
            r"(?m)^VARIABLES\s+([^\n]+)$",
            lambda m: "VARIABLES\n    " + ",\n    ".join(v.strip() for v in m.group(1).split(",")),
            sp.tla_text,
            count=1,
        )
        self.assertNotEqual(ml_gold, sp.tla_text)
        self.assertEqual(sorted(_extract_vars(ml_gold)), list(oracle.ref_vars))
        v_ml = evaluate_independent_java_oracle(ml_gold, oracle, tlc_cmd=TLC_CMD)
        self.assertTrue(v_ml.passed, f"Multi-line VARIABLES gold spec failed oracle: {v_ml.reasons}")


if __name__ == "__main__":
    unittest.main()
