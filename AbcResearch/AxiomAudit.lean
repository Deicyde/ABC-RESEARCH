import AbcResearch.Baker.ArchimedeanNLogBaker
import AbcResearch.Baker.PadicNLogBaker
import AbcResearch.Baker.CExpArchimedeanBaker
import AbcResearch.Baker.CExpPadicBaker
import AbcResearch.Baker.PrimitiveBaseCExpArchimedeanBaker
import AbcResearch.Baker.PrimitiveBaseCExpPadicBaker
import AbcResearch.Pade.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc
import AbcResearch.Pade.HermiteRickertSimultaneousPadeAndZeroBakerPellElliptic
import AbcResearch.Pade.MahlerChudnovskyMultiPlacePadeAndZeroBakerThueAbc
import AbcResearch.Slab.CyclicIdealFatPointAndSingleLog3Abc

/-!
# Axiom Audit (`AbcResearch.AxiomAudit`)

Mechanically audits the axiom footprint of the flagship theorems in `ABC-RESEARCH`.
Every `#print axioms` check below must report only standard Lean 4 / Mathlib axioms
(`propext`, `Classical.choice`, `Quot.sound`), confirming `0 sorry`, `0 admit`, and
`0 custom axiom`.
-/

-- 1. Unconditional Global `abc` Bound (Single-log₃) & Cyclic Ideal Slab Engine
#print axioms AbcResearch.unconditional_global_single_log3_abc
#print axioms AbcResearch.cyclic_ideal_slab_injectivity
#print axioms AbcResearch.slab_height_determinant_inequality
#print axioms AbcResearch.cartesian_tuple_sqrt_log_abc_bound

-- 2. Effective Baker's Theorem (Archimedean & p-adic, C^n Single-Exponential & General Bases)
#print axioms AbcResearch.archimedean_n_log_baker
#print axioms AbcResearch.padic_n_log_baker
#print axioms AbcResearch.c_exp_archimedean_n_log_baker
#print axioms AbcResearch.c_exp_padic_n_log_baker
#print axioms AbcResearch.c_exp_archimedean_n_log_baker_primitive
#print axioms AbcResearch.c_exp_padic_n_log_baker_primitive

-- 3. Zero-Baker Effective Padé Approximations (Chudnovsky, Rickert, Mahler)
#print axioms AbcResearch.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc.effective_gauss_baker_chudnovsky_irrationality_measure
#print axioms AbcResearch.HermiteRickertSimultaneousPadeAndZeroBakerPellElliptic.effective_hermite_rickert_simultaneous_irrationality_measure
#print axioms AbcResearch.MahlerChudnovskyMultiPlacePadeAndZeroBakerThueAbc.effective_zeroBaker_abc_thueMahler_power_bound
