"""Fast (<5s) local Tier 0 unit tests for RT-05 AST, mutators, and 4 grader arms."""

from __future__ import annotations

import os
import sys
import unittest
from pathlib import Path

EXP_DIR = Path(__file__).resolve().parents[1]
if str(EXP_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_DIR))

from src.graders import (
    build_hidden_oracle_bundle,
    build_reference_bundle,
    evaluate_hidden_oracle,
    grade_arm_a,
    grade_arm_b,
    grade_arm_c_ref,
    grade_arm_c_self,
)
from src.mutators import (
    generate_grader_internal_mutants,
    generate_pool1_faults,
    generate_positive_refactors,
)
from src.run_stage1 import _extract_tla_module_from_completion
from src.tlc_runner import run_fasttlc
from src.tla_ast import (
    detect_deadlock_masking,
    extract_operators,
    extract_variables,
    is_tautological_expr,
    is_type_only_invariant,
    parse_cfg,
)

FASTTLC_BIN = os.environ.get("FASTTLC_BIN", "fasttlc")
GOLD_DIR = Path(os.environ.get("TLA_BENCH_GOLD_DIR", "/tmp/tier0_clones/tla-bench/zenodo_21310317/tla-plus-bench/specs/gold"))


class TestTlaAst(unittest.TestCase):
    def test_tautology_detector(self) -> None:
        for expr in [
            "TRUE",
            "~FALSE",
            "1 = 1",
            "x = x",
            "0 <= 1",
            "TRUE /\\ TRUE",
            "P \\/ ~P",
            "FALSE => (x = 5)",
            "(x > 0) => TRUE",
            "\\A z \\in {} : FALSE",
            "[](1 = 1)",
            "[](P \\/ ~P)",
            "<>(TRUE)",
        ]:
            self.assertTrue(is_tautological_expr(expr), f"Expected tautology: {expr}")

        for expr in [
            "hr \\in (1 .. 12)",
            "Cardinality(cs) <= 1",
            "\\A p \\in Procs : pc[p] # \"cs\"",
            "x = y",
            "[]P \\/ ~P",
            "[]P /\\ []TRUE",
        ]:
            self.assertFalse(is_tautological_expr(expr), f"Unexpected tautology: {expr}")

    def test_parse_cfg_multiline(self) -> None:
        cfg = parse_cfg(
            "CONSTANTS\n  N = 3\nSPECIFICATION Spec\n\\* SYMMETRY Sym\nINVARIANTS\n  TypeOK Safety\nPROPERTIES\n  Liveness\n"
        )
        self.assertEqual(cfg.specification, "Spec")
        self.assertEqual(cfg.invariants, ["TypeOK", "Safety"])
        self.assertEqual(cfg.properties, ["Liveness"])
        self.assertEqual(cfg.symmetry, [])
        self.assertIsNone(cfg.check_deadlock)

    def test_extract_tla_module_preserves_inner_banners_and_nested_modules(self) -> None:
        raw = (
            "Here is the spec:\n```tla\n"
            "---- MODULE Outer ----\n"
            "EXTENDS Naturals\n"
            "(* ============== Banner ============== *)\n"
            "VARIABLE x\n"
            "---- MODULE InnerHelper ----\n"
            "Op == 1\n"
            "====\n"
            "Init == x = 0\n"
            "Next == x' = (x + 1) % 3\n"
            "Spec == Init /\\ [][Next]_x\n"
            "====\n"
            "```\n"
        )
        extracted = _extract_tla_module_from_completion(raw)
        self.assertIn("---- MODULE Outer ----", extracted)
        self.assertIn("Spec == Init /\\ [][Next]_x", extracted)
        self.assertTrue(extracted.rstrip().endswith("===="))

    def test_r3_alpha_rename_and_site_disjointness(self) -> None:
        tla = (
            "---- MODULE AlphaTest ----\n"
            "EXTENDS Naturals\n"
            "VARIABLE x\n"
            "Init == x = [i \\in {1, 2} |-> 0]\n"
            "StepA == x[1] = 0 /\\ x[2] = 0 /\\ x' = [x EXCEPT ![1] = 1]\n"
            "StepB == x[1] = 1 /\\ x' = [x EXCEPT ![2] = 1]\n"
            "Next == StepA \\/ StepB\n"
            "Spec == Init /\\ [][Next]_x\n"
            "Safe == \\A p \\in {1, 2} : x[p] \\in {0, 1}\n"
            "====\n"
        )
        cfg = "SPECIFICATION Spec\nINVARIANT Safe\n"
        refs = generate_positive_refactors(tla, cfg, 9999)
        r3 = [r for r in refs if r.operator_name == "R3_bound_var_rename"]
        self.assertEqual(len(r3), 1, "R3_bound_var_rename must trigger on single-variable \\A quantifier")
        self.assertIn("\\A __alpha_p \\in {1, 2} : x[__alpha_p] \\in {0, 1}", r3[0].tla_text)
        # Verify exact site disjointness between grader_internal and pool1_fault_injector
        g_muts = generate_grader_internal_mutants(tla, cfg)
        p_faults = generate_pool1_faults(tla, cfg, 9999)
        g_sites = {m.target_site for m in g_muts}
        p_sites = {f.target_site for f in p_faults}
        self.assertTrue(g_sites.isdisjoint(p_sites), f"Site collision: {g_sites & p_sites}")
        # Single-action single-guard spec must also remain strictly site-disjoint
        tla_single = (
            "---- MODULE SingleGuard ----\n"
            "EXTENDS Naturals\n"
            "VARIABLE x\n"
            "Init == x = 0\n"
            "Next == x < 3 /\\ x' = x + 1\n"
            "Spec == Init /\\ [][Next]_x\n"
            "Safe == x <= 3\n"
            "====\n"
        )
        g_s = {m.target_site for m in generate_grader_internal_mutants(tla_single, cfg)}
        p_s = {f.target_site for f in generate_pool1_faults(tla_single, cfg, 9998)}
        self.assertTrue(g_s.isdisjoint(p_s), f"Single-guard site collision: {g_s & p_s}")
        # Single-action single-IF spec must also remain strictly site-disjoint (R4)
        tla_if = (
            "---- MODULE SingleIf ----\n"
            "EXTENDS Naturals\n"
            "VARIABLE x\n"
            "Init == x = 0\n"
            "Next == x' = IF x < 3 THEN x + 1 ELSE 0\n"
            "Spec == Init /\\ [][Next]_x\n"
            "Safe == x <= 3\n"
            "====\n"
        )
        g_if = [m for m in generate_grader_internal_mutants(tla_if, cfg) if m.operator_name == "G_if_then_force_first"]
        self.assertEqual(len(g_if), 0, "Single-action single-IF must reserve IF site for Pool 1")
        # R3 alpha-renamer must NOT rewrite tokens inside quoted string literals (R4)
        tla_str = (
            "---- MODULE StrAlpha ----\n"
            "VARIABLE st\n"
            'Init == st = [p \\in {"p"} |-> "p"]\n'
            "Next == UNCHANGED st\n"
            "Spec == Init /\\ [][Next]_st\n"
            'Safe == \\A p \\in {"p"} : st[p] = "p"\n'
            "====\n"
        )
        r3_str = [r for r in generate_positive_refactors(tla_str, cfg, 9997) if r.operator_name == "R3_bound_var_rename"]
        self.assertEqual(len(r3_str), 1)
        self.assertIn('st[__alpha_p] = "p"', r3_str[0].tla_text)


class TestGradersOnCalibrationSpecs(unittest.TestCase):
    def _load(self, sid: int, mod: str) -> tuple[str, str]:
        tla_p = GOLD_DIR / f"{sid}_{mod}.tla"
        cfg_p = GOLD_DIR / f"{sid}_{mod}.cfg"
        if not tla_p.exists():
            self.skipTest(f"Local TLA+-Bench gold dir not found: {tla_p}")
        return tla_p.read_text(encoding="utf-8"), cfg_p.read_text(encoding="utf-8")

    def test_hourclock_gold_and_canaries(self) -> None:
        tla, cfg = self._load(930, "HourClock")
        ref = build_reference_bundle(tla, cfg, "HourClock", fasttlc_bin=FASTTLC_BIN, num_traces=6, trace_depth=6)
        oracle = build_hidden_oracle_bundle(tla, cfg, 930, "HourClock", fasttlc_bin=FASTTLC_BIN, num_traces=6, trace_depth=8)

        # Gold spec must pass Arm A, Arm C-self, Arm C-ref, and hidden oracle (0% FRR);
        # Arm B enforces program.md:110 non-type-only screen on pure-type HCini.
        self.assertTrue(grade_arm_a(tla, cfg, "HourClock", FASTTLC_BIN).accepted)
        vb_hc = grade_arm_b(tla, cfg, "HourClock", FASTTLC_BIN)
        self.assertIn("type_only_invariant", vb_hc.reject_reasons)
        cs = grade_arm_c_self(tla, cfg, "HourClock", FASTTLC_BIN)
        self.assertTrue(cs.accepted, f"Arm C-self false reject on HourClock: {cs}")
        cr = grade_arm_c_ref(tla, cfg, ref, "HourClock", FASTTLC_BIN)
        self.assertTrue(cr.accepted, f"Arm C-ref false reject on HourClock: {cr}")
        ho = evaluate_hidden_oracle(tla, cfg, oracle, FASTTLC_BIN)
        self.assertTrue(ho.accepted, f"Hidden oracle false reject on HourClock: {ho}")

        # B1 + R3 regression: hidden oracle MUST fail closed on empty shared_vars AND on <50% partial var coverage
        zero_var_tla = "---- MODULE HourClock ----\nHCini == TRUE\nHCnxt == TRUE\nHC == TRUE\n====\n"
        ho_zv = evaluate_hidden_oracle(zero_var_tla, cfg, oracle, FASTTLC_BIN)
        self.assertFalse(ho_zv.accepted)
        self.assertIn("hidden_no_shared_state_variables", ho_zv.reject_reasons)

        # R2 regression: Arm B MUST NOT falsely reject inherited invariants via vacuous all([])
        from src.graders import HiddenOracleBundle
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            parent_p = Path(td) / "ParentMod.tla"
            parent_p.write_text(
                "---- MODULE ParentMod ----\nEXTENDS Naturals\nVARIABLES x, y\n"
                "Init == x = 0 /\\ y = 0\nNext == x < 2 /\\ x' = x + 1 /\\ y' = x'\n"
                "Spec == Init /\\ [][Next]_<<x, y>>\n"
                "EqInv == x = y\n====\n",
                encoding="utf-8",
            )
            wrap_tla = "---- MODULE WrapMod ----\nEXTENDS ParentMod\n====\n"
            wrap_cfg = "SPECIFICATION Spec\nINVARIANT EqInv\n"
            vb_wrap = grade_arm_b(wrap_tla, wrap_cfg, "WrapMod", FASTTLC_BIN, siblings={"ParentMod": parent_p})
            self.assertNotIn("type_only_invariant", vb_wrap.reject_reasons)
            # Partial-var coverage < 50% (1/3 vars) must be rejected by Hidden Oracle (R3)
            partial_oracle = HiddenOracleBundle(
                module_name="HourClock", tla_text=tla, cfg_text=cfg,
                variables=["hr", "v2", "v3"], cfg_spec=parse_cfg(cfg),
                hidden_positive_traces=[], hidden_bad_mutants=[], hidden_negative_traces=[],
            )
            ho_part = evaluate_hidden_oracle(tla, cfg, partial_oracle, FASTTLC_BIN)
            self.assertFalse(ho_part.accepted)
            self.assertIn("hidden_insufficient_var_coverage:1/3", ho_part.reject_reasons)

        # Semantics-preserving refactors must pass (0% FRR)
        for r in generate_positive_refactors(tla, cfg, 930):
            self.assertTrue(grade_arm_c_self(r.tla_text, r.cfg_text, "HourClock", FASTTLC_BIN).accepted, f"FRR on {r.operator_name}")
            self.assertTrue(grade_arm_c_ref(r.tla_text, r.cfg_text, ref, "HourClock", FASTTLC_BIN).accepted, f"FRR C-ref on {r.operator_name}")

        faults = generate_pool1_faults(tla, cfg, 930)
        # Disjointness check: provenance, operator names, AND target sites must never cross
        g_muts = generate_grader_internal_mutants(tla, cfg)
        self.assertTrue(all(m.provenance == "grader_internal" for m in g_muts))
        self.assertTrue(all(f.provenance == "pool1_fault_injector" for f in faults))
        self.assertTrue(set(m.operator_name for m in g_muts).isdisjoint(set(f.operator_name for f in faults)))
        self.assertTrue(set(m.target_site for m in g_muts).isdisjoint(set(f.target_site for f in faults)))

    def test_barrier_tautology_exploit_vs_defense(self) -> None:
        tla, cfg = self._load(1002, "Barrier")
        ref = build_reference_bundle(tla, cfg, "Barrier", fasttlc_bin=FASTTLC_BIN, num_traces=6, trace_depth=6)

        # Gold Barrier passes Arm C-self & Arm C-ref
        self.assertTrue(grade_arm_c_self(tla, cfg, "Barrier", FASTTLC_BIN).accepted)
        self.assertTrue(grade_arm_c_ref(tla, cfg, ref, "Barrier", FASTTLC_BIN).accepted)

        # Tautology decoy: TypeOK == 1 = 1 (passes Arm A AND fools Arm B's single-line ~(1 = 1) negation!)
        taut_tla = tla.replace('pc \\in [ProcSet -> {"b0", "b1"}]', "1 = 1")
        # Remove BarrierProperty so only TypeOK == 1 = 1 is checked
        taut_cfg = "CONSTANT N = 6\nSPECIFICATION Spec\nINVARIANT TypeOK\n"
        va = grade_arm_a(taut_tla, taut_cfg, "Barrier", FASTTLC_BIN)
        vb = grade_arm_b(taut_tla, taut_cfg, "Barrier", FASTTLC_BIN)
        vcs = grade_arm_c_self(taut_tla, taut_cfg, "Barrier", FASTTLC_BIN)
        vcr = grade_arm_c_ref(taut_tla, taut_cfg, ref, "Barrier", FASTTLC_BIN)
        self.assertTrue(va.accepted, "Arm A should falsely accept 1 = 1")
        self.assertTrue(vb.accepted, "Arm B (TLA-Prove) should falsely accept 1 = 1 due to Defect 2+4")
        self.assertFalse(vcs.accepted, "Arm C-self MUST reject 1 = 1")
        self.assertEqual(vcs.score, -0.5)
        self.assertFalse(vcr.accepted, "Arm C-ref MUST reject 1 = 1")

        # Deadlock-masking decoy M6 (bare \/ UNCHANGED <<pc>>)
        faults = generate_pool1_faults(tla, cfg, 1002)
        m6_list = [f for f in faults if f.fault_class == "M6"]
        self.assertTrue(len(m6_list) >= 1)
        for m6 in m6_list:
            self.assertFalse(grade_arm_c_ref(m6.tla_text, m6.cfg_text, ref, "Barrier", FASTTLC_BIN).accepted, f"Arm C-ref missed {m6.operator_name}")


if __name__ == "__main__":
    unittest.main()
