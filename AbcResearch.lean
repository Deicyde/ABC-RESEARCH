import AbcResearch.Core.InvAut
import AbcResearch.Core.CarryLattice
import AbcResearch.Core.Obstructions
import AbcResearch.Core.Reductions
import AbcResearch.Core.WeightedDeriv
import AbcResearch.Core.KummerEntropy
import AbcResearch.AbcBounds.PolynomialAbc
import AbcResearch.Pade.PadeRepulsion
import AbcResearch.Pade.PadeDegree2
import AbcResearch.Core.SpecialFamilies
import AbcResearch.Core.FermatConsequences
import AbcResearch.Core.HasseSchmidtJets
import AbcResearch.Pade.AllDegreePade
import AbcResearch.Core.CarryHierarchy
import AbcResearch.Core.AllScaleRepulsion
import AbcResearch.Core.HasseSchmidtAbc
import AbcResearch.Baker.GlobalOneLogBound
import AbcResearch.Core.ZeroEstimateGaGm
import AbcResearch.Pade.MahlerDetEngine
import AbcResearch.Baker.PadicTwoLogBound
import AbcResearch.Core.MultivariatePadicEngine
import AbcResearch.Baker.ArchimedeanTwoLogBound
import AbcResearch.Baker.ReducedLatticePadicTwoLog
import AbcResearch.AbcBounds.SublinearThreePrimeAbc
import AbcResearch.Core.BesicovitchAndHermite
import AbcResearch.Baker.ArchimedeanNLogBaker
import AbcResearch.Baker.PadicNLogBaker
import AbcResearch.AbcBounds.ArbitraryOmegaAbc
import AbcResearch.Core.CoprimeRootBesicovitch
import AbcResearch.Baker.SingleExpPadicBaker
import AbcResearch.AbcBounds.GlobalStewartTijdeman
import AbcResearch.AbcBounds.SharpenedGlobalAbc
import AbcResearch.Geometry.FreySzpiroBridge
import AbcResearch.Core.SignedQuadraticBesicovitch
import AbcResearch.Core.SignedPadicPhases
import AbcResearch.Baker.LinearPadicBaker
import AbcResearch.AbcBounds.LinearExponentAbc
import AbcResearch.Core.CongruenceLatticeEngine
import AbcResearch.Core.ProjectiveBezout
import AbcResearch.Core.LocalWeightedMultiplicity
import AbcResearch.Core.TorusLocalRegularity
import AbcResearch.Core.TorusMultiplicityEstimate
import AbcResearch.Baker.ZeroLogBNPadicBaker
import AbcResearch.AbcBounds.SublinearAbc
import AbcResearch.Baker.ZeroLogBNArchimedeanBaker
import AbcResearch.AbcBounds.TwoThirdsAbc
import AbcResearch.Baker.CExpArchimedeanBaker
import AbcResearch.Baker.CExpPadicBaker
import AbcResearch.AbcBounds.OneThirdAbc
import AbcResearch.Core.PrimePowerConcentration
import AbcResearch.AbcBounds.StewartYuNoEps
import AbcResearch.AbcBounds.BeatStewartYu
import AbcResearch.Slab.ShearedDeterminantEngine
import AbcResearch.AbcBounds.BeatOneThird
import AbcResearch.Slab.ShearedFilterEngine
import AbcResearch.AbcBounds.BeatOneFourth
import AbcResearch.Slab.ShearedBezout2DEngine
import AbcResearch.AbcBounds.BeatOneFourthStrict
import AbcResearch.Slab.MultiDimShearedEngine
import AbcResearch.AbcBounds.SubexponentialAbc
import AbcResearch.AbcBounds.SubpolynomialAbc
import AbcResearch.AbcBounds.SharpSubpolynomialAbc
import AbcResearch.Geometry.FreyMinimalModel
import AbcResearch.Geometry.FreyRealPeriodAndFaltingsHeight
import AbcResearch.Geometry.FreyPastenShimuraReduction
import AbcResearch.Geometry.FreyGamma0IndexAndGoldfeldSzpiro
import AbcResearch.AbcBounds.UnconditionalPastenShimura
import AbcResearch.Geometry.BrandtModuleAndQuaternionicTransfer
import AbcResearch.Geometry.FreyJInvariantAndVojtaX0Ell
import AbcResearch.Geometry.HeckeAnnihilatorAndCongruenceDuality
import AbcResearch.Geometry.MultiPrimeHeckeGcdAndKleinQuarticVojta
import AbcResearch.Geometry.TamagawaAbsorptionAndSharpBrandtAbc
import AbcResearch.Geometry.MixedHeckeLeftMultiplierAndSmithDuality
import AbcResearch.Geometry.ExactCongruenceDualityAndModPHeckeRank
import AbcResearch.Geometry.BrandtGramDiscriminantAndOrthDuality
import AbcResearch.Geometry.FreyBrandtCriticalWindowAndBinaryRigidity
import AbcResearch.Geometry.HeckeTraceGramDiscriminantAndSplitting
import AbcResearch.Geometry.CyclicKummerBelyiAndKleinSyzygyAbc
import AbcResearch.Geometry.RationalHyperellipticCMTwistAbc
import AbcResearch.Geometry.ExactCMTwistBijectionAndAbcEquivalence
import AbcResearch.Geometry.CMTwistColemanChabautyAndLocalRigidity
import AbcResearch.Geometry.DualSignCMTwistAndOddParityChabautyAbc
import AbcResearch.Geometry.SexticMordellPairSplittingAndInfiniteOrder
import AbcResearch.Geometry.CubicTwistBijectionAndFreySerreLevelBridge
import AbcResearch.Geometry.IteratedColemanKimAndThetaMetricConservation
import AbcResearch.Geometry.CMTwistSchaeferDescentVojtaPackingAndBrandtGap
import AbcResearch.Geometry.ArakelovHriljacBMYAndExplicitCubicThreeIsogeny
import AbcResearch.Geometry.BohrSimplexDimensionFloorAndSimultaneousSerre
import AbcResearch.Geometry.ExplicitCubicThreeSelmerGroupAndDescentFiniteness
import AbcResearch.Geometry.HeightCollisionTradeoffMinkowskiDualityAndSimultaneousDescent
import AbcResearch.Geometry.CommutingHeckeAlgebraBlowupAndGenusTwoReduction
import AbcResearch.Geometry.HigherGenusSelmerTowerAndGeneralizedWieferichObstruction
import AbcResearch.AbcBounds.MinimaxValuationSpectrumAbcAndStrongMultiplicityOneBlowup
import AbcResearch.Geometry.GenusTwoFiveTorsionAllGenusDescentAndPolylogEffectiveMordell
import AbcResearch.AbcBounds.SymmetricMaxPrimeMinimaxAbcAndHeckeCongruenceDivisibility
import AbcResearch.Geometry.OrderStatisticTwoPrimeCollapseAndGenusTwoRealMultiplication
import AbcResearch.Geometry.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight
import AbcResearch.Geometry.GenusTwoBiquadraticParallelogramAndLangLowerBound
import AbcResearch.Geometry.GenusTwoSqrtFiveKummerIsogenyAndFiveDescent
import AbcResearch.Geometry.RibetHeckeCongruenceIdealAndGoldenRatioKummerTower
import AbcResearch.Geometry.GenusTwoMumfordGapUniformPointCountingAndCMNeronSeveri
import AbcResearch.Geometry.KummerSixteenTropesChebyshevNormAndExplicitTwoDescent
import AbcResearch.Geometry.KummerGopelTetradAndAnisotropicTwoSelmerObstruction
import AbcResearch.Pade.GaussChudnovskyEffectiveIrrationalityAndZeroBakerThueAbc
import AbcResearch.Pade.MahlerChudnovskyMultiPlacePadeAndZeroBakerThueAbc
import AbcResearch.Pade.HermiteRickertSimultaneousPadeAndZeroBakerPellElliptic
import AbcResearch.Geometry.DedekindReciprocityRademacherCocycleAndMazurEisensteinQuotient
import AbcResearch.Geometry.KnoppHeckeDedekindIdentityManinSymbolsAndMazurEisensteinEigenform
import AbcResearch.AbcBounds.SubpolynomialMinimaxPStarAbcAndCompositeRadicalShearedEngine
import AbcResearch.Geometry.FreyAtkinLehnerSignLawManinSturmCongruenceCeilingAndHomogeneityLock
import AbcResearch.AbcBounds.SubpolynomialMinimaxPStarAbcCollapseAndUniformGenusCmTwist
import AbcResearch.Slab.CompositeRadicalDyadicShearedAbcUnboundedThirdTerm
import AbcResearch.Slab.CompositeRadicalDyadicUnboundedThirdTermAbcTheorems
import AbcResearch.Baker.SquarefreeBaseCExpArchimedeanBaker
import AbcResearch.Baker.SquarefreeBaseCExpPadicBaker
import AbcResearch.AbcBounds.GlobalSquarefullRadicalSharpSubpolynomialAbc
import AbcResearch.AbcBounds.SquarefreeBaseFermatCatalanAndSpectrumAbc
import AbcResearch.AbcBounds.GlobalThresholdAndEvenExcludedRadicalMinimaxAbc
import AbcResearch.AbcBounds.GlobalMultiAnchorAndSpectrumMinimaxAbc
import AbcResearch.Baker.PrimitiveBaseCExpArchimedeanBaker
import AbcResearch.Baker.PrimitiveBaseCExpPadicBaker
import AbcResearch.AbcBounds.ArbitrarySplitAndFermatCatalanBreakthroughAbc
import AbcResearch.Slab.RationalConeAndArbitrarySplitSharpAbc
import AbcResearch.Slab.MultiConeArbitrarySplitAndArchimedeanBridgeAbc
import AbcResearch.Slab.ValuationEntropyMultiConePastenBreakthroughAbc
import AbcResearch.Slab.CompositeShearedMultiConeValEntropyAbc
import AbcResearch.AbcBounds.DistinctValuationCollapseAndSuperspecialCMTwistAbc
import AbcResearch.AbcBounds.ChainCollapseConservationLaw30AndSuperspecialChabautyAbc
import AbcResearch.Slab.MultiTupleShellFiltrationAndUnipotentTriangularAbc
import AbcResearch.Slab.CyclicIdealFatPointAndSingleLog3Abc

namespace AbcResearch

/-- 종수 $g = (p-1)/2$에 완전히 무관한 무조건 부다항식 유효 $S$-정수점 높이 정리 (모듈 62 + 모듈 86 결합):
    절대 상수 $C > 0$에 대해 모든 $p \ge 1$, $d \ge 1$, $S_0 \ge 1$, 그리고
    $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 모든 $S$-정수 유리점 $(u, t)$ ($t > 0$)에서
    $\log(u.\mathrm{den}) \le \exp\bigl(C \frac{\log R_0 \cdot (\log_3 R_0)^3}{\log_2 R_0}\bigr)$ ($R_0 = \operatorname{rad}(2 d S_0)$). -/
theorem unconditional_uniform_genus_effective_S_integral_cmTwist :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p d S₀ : ℕ), 1 ≤ p → 1 ≤ d → 1 ≤ S₀ →
        ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
          (∀ q : ℕ, q.Prime → (q ∣ t.num.natAbs ∨ q ∣ t.den) → q ∣ S₀) →
          let R₀ : ℝ := (rad (2 * d * S₀) : ℝ)
          Real.log (u.den : ℝ) ≤
            Real.exp (C * Real.log R₀ * ((log3R R₀) ^ (3 : ℕ) / log2R R₀)) := by
  obtain ⟨C, hC_pos, hC⟩ := unconditional_global_sharp_subpolynomial_abc
  refine ⟨C, hC_pos, ?_⟩
  let F : ℝ → ℝ := fun x => Real.exp (C * Real.log x * ((log3R x) ^ (3 : ℕ) / log2R x))
  have hF_mono : ∀ x y : ℝ, 2 ≤ x → x ≤ y → F x ≤ F y := fun x y hx hxy => by
    dsimp only [F]
    apply Real.exp_le_exp.mpr
    have hm := sharp_subpoly_exponent_mono_raw hx hxy
    have hmul := mul_le_mul_of_nonneg_left hm hC_pos.le
    unfold log3R log2R
    linarith only [hmul,
      show C * (Real.log x * ((Real.log (max 3 (Real.log (max 3 (Real.log x))))) ^ (3 : ℕ) / Real.log (max 3 (Real.log x)))) =
        C * Real.log x * ((Real.log (max 3 (Real.log (max 3 (Real.log x))))) ^ (3 : ℕ) / Real.log (max 3 (Real.log x))) by ring,
      show C * (Real.log y * ((Real.log (max 3 (Real.log (max 3 (Real.log y))))) ^ (3 : ℕ) / Real.log (max 3 (Real.log y)))) =
        C * Real.log y * ((Real.log (max 3 (Real.log (max 3 (Real.log y))))) ^ (3 : ℕ) / Real.log (max 3 (Real.log y))) by ring]
  exact uniform_genus_effective_S_integral_cmTwist_of_monotone_abc_bound F hF_mono hC

end AbcResearch
