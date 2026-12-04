import Mathlib
import AbcResearch.Core.CongruenceLatticeEngine
import AbcResearch.Core.LocalWeightedMultiplicity
import AbcResearch.Core.TorusLocalRegularity

/-!
# Module 39C2: 토러스 가중 다중도 추정 (`TorusMultiplicityEstimate.lean`)

Philippon(1986) / Masser–Wüstholz(1983)의 가중 토러스 다중도 추정(`weighted_torus_multiplicity_estimate`)을
위상공간·텐서곱 없이 **100% 초등 가환대수 + RREF 안정화군 + 일반 절단 + Cauchy–Binet +
`weighted_zero_dim_bezout_laurent`**만으로 완전히 증명한다 (`sorry` / `admit` / 커스텀 `axiom` 0개):

1. **Section 1 (`LaurPolyAlgebra`)**:
   - `polyToLaur : MvPolynomial (Fin r) ℂ →ₐ[ℂ] LaurPoly r`가 `∏ X_i`에서의 국소화 `IsLocalization.Away`임을 증명.
   - `IsNoetherianRing (LaurPoly r)`, `IsDomain (LaurPoly r)`, `ringKrullDim (LaurPoly r) ≤ r`,
     그리고 **토러스 영점정리**(`torus_nullstellensatz`, `MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`로부터 12줄 증명).
2. **Section 2 (`TorusTranslationsAndCosets`)**:
   - 평행이동 `laurTrans`, 방향 오일러 미분 `laurDirDeriv`, 격자 동형 `laurMonomialHom`,
   - 포화 부분격자 `Λ ⊆ ℤ^r`의 단모듈러 기저 확장 (`exists_unimodular_basis_of_saturated`),
   - 잉여류 이데알 `cosetIdeal Λ x₀`가 소이데알이고 `height = rank(Λ)`임을 증명.
3. **Section 3 (`RREFStabilizer`)**:
   - 임의의 비영 소이데알 `𝔭`의 안정화군 `torusStab 𝔭`을 유한 차원 부분공간 `V_S`의 피벗 기저로
     `{g | ∀ m ∈ Λ_stab, g^m = 1}`과 정확히 일치시킴.
   - 포화 격자 `Λ_H` (`rank ≥ 1`)와 유한 개의 연결성분 잉여류 분해를 구성.
4. **Section 4 (`PhilipponStabilizerDescent`)**:
   - 비둘기집 원리(`𝔍_0 ⊇ ⋯ ⊇ 𝔍_r`) + 일반 안정화군 절단(`generic_stabilizer_cut`) +
     `exists_linear_comb_not_mem_ideals`로 정확히 `j`개의 로랑 다항식 `G_0, …, G_{j-1}` 추출.
5. **Section 5 (`WeightedTorusMultiplicityEstimate`)**:
   - 격자 `Λ ⊆ ℤ^n` 위의 로랑 다항식을 `LaurPoly r`로 당겨 Section 4 적용 → Cauchy–Binet
     (`exists_max_minor_sq_ge`) + `card_torus_isogeny_fiber_eq_natAbs_det` + 일반 절편 `ψ_h` +
     `weighted_zero_dim_bezout_laurent`로 최종 정리 `weighted_torus_multiplicity_estimate` 증명!
-/

namespace AbcResearch

open scoped BigOperators Matrix Polynomial

/-! ## Section 1: `LaurPoly r`의 국소화·뇌터성·크룰 차원·토러스 영점정리 -/

section LaurPolyAlgebra

/-- 다항식환 `MvPolynomial (Fin r) ℂ`에서 로랑 다항식환 `LaurPoly r`로의 자연스러운 `ℂ`-대수 준동형. -/
noncomputable def polyToLaur (r : ℕ) : MvPolynomial (Fin r) ℂ →ₐ[ℂ] LaurPoly r :=
  MvPolynomial.aeval fun i : Fin r => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ)

/-- 모든 변수의 곱 `∏ i, X i ∈ MvPolynomial (Fin r) ℂ`. -/
noncomputable def laurProdX (r : ℕ) : MvPolynomial (Fin r) ℂ :=
  ∏ i : Fin r, MvPolynomial.X i

lemma laur_zpow_sum {ι : Type*} {z : ℂ} (hz : z ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    z ^ (∑ i ∈ s, f i) = ∏ i ∈ s, z ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hz, ih]

lemma laur_prod_zpow {ι : Type*} (s : Finset ι) (f : ι → ℂ) (k : ℤ) :
    (∏ i ∈ s, f i) ^ k = ∏ i ∈ s, (f i) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]

lemma laur_algebraMap_eq_single {r : ℕ} (c : ℂ) :
    algebraMap ℂ (LaurPoly r) c = AddMonoidAlgebra.single 0 c := by
  rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

/-- `(Fin r → ℤ)`에서의 유한합을 지수로 가지는 단일항 곱셈 보조정리. -/
lemma laurSingle_prod {r : ℕ} {ι : Type*} (s : Finset ι) (e : ι → (Fin r → ℤ)) (c : ι → ℂ) :
    (∏ i ∈ s, AddMonoidAlgebra.single (e i) (c i) : LaurPoly r) =
      AddMonoidAlgebra.single (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [AddMonoidAlgebra.one_def]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single,
      Finset.sum_insert ha, Finset.prod_insert ha]

lemma laurSingle_pow {r : ℕ} (e : Fin r → ℤ) (c : ℂ) (k : ℕ) :
    (AddMonoidAlgebra.single e c : LaurPoly r) ^ k =
      AddMonoidAlgebra.single (k • e) (c ^ k) := by
  induction k with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, pow_succ, succ_nsmul]

lemma polyToLaur_monomial {r : ℕ} (s : Fin r →₀ ℕ) (c : ℂ) :
    polyToLaur r (MvPolynomial.monomial s c) =
      AddMonoidAlgebra.single (fun i => (s i : ℤ)) c := by
  dsimp only [polyToLaur]
  rw [MvPolynomial.aeval_monomial]
  have hprod : (s.prod fun i k =>
      (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ) : LaurPoly r) ^ k) =
      ∏ i : Fin r, (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ) : LaurPoly r) ^ (s i) := by
    rw [Finsupp.prod]
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hprod]
  simp_rw [laurSingle_pow, one_pow]
  rw [laurSingle_prod, Finset.prod_const_one, laur_algebraMap_eq_single,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  congr 1
  ext j
  rw [Finset.sum_apply]
  simp_rw [Pi.smul_apply, nsmul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp

lemma polyToLaur_prodX {r : ℕ} :
    polyToLaur r (laurProdX r) = AddMonoidAlgebra.single (fun _ => (1 : ℤ)) (1 : ℂ) := by
  dsimp only [laurProdX, polyToLaur]
  rw [map_prod]
  simp only [MvPolynomial.aeval_X]
  rw [laurSingle_prod, Finset.prod_const_one]
  congr 1
  ext j
  simp only [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma polyToLaur_isUnit_prodX (r : ℕ) : IsUnit (polyToLaur r (laurProdX r)) := by
  rw [polyToLaur_prodX]
  refine ⟨⟨AddMonoidAlgebra.single (fun _ => (1 : ℤ)) (1 : ℂ),
    AddMonoidAlgebra.single (fun _ => (-1 : ℤ)) (1 : ℂ), ?_, ?_⟩, rfl⟩
  · rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : (fun _ : Fin r => (1 : ℤ)) + (fun _ : Fin r => (-1 : ℤ)) = 0 := by ext; simp
    rw [h0, ← AddMonoidAlgebra.one_def]
  · rw [AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : (fun _ : Fin r => (-1 : ℤ)) + (fun _ : Fin r => (1 : ℤ)) = 0 := by ext; simp
    rw [h0, ← AddMonoidAlgebra.one_def]

lemma polyToLaur_injective (r : ℕ) : Function.Injective (polyToLaur r) := by
  intro p q hpq
  have hsub : polyToLaur r (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  suffices h0 : ∀ f : MvPolynomial (Fin r) ℂ, polyToLaur r f = 0 → f = 0 from
    sub_eq_zero.mp (h0 (p - q) hsub)
  intro f hf
  ext s
  have hcoeff : (polyToLaur r f).coeff (fun i => (s i : ℤ)) = 0 := by rw [hf]; simp
  rw [MvPolynomial.as_sum f, map_sum] at hcoeff
  have hsum_coeff : ∀ (T : Finset (Fin r →₀ ℕ)) (g : (Fin r →₀ ℕ) → LaurPoly r) (m : Fin r → ℤ),
      (∑ x ∈ T, g x).coeff m = ∑ x ∈ T, (g x).coeff m := by
    intro T g m
    induction T using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hsum_coeff] at hcoeff
  simp_rw [polyToLaur_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hcoeff
  by_cases hs : s ∈ f.support
  · rw [Finset.sum_eq_single s] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      simpa using hcoeff
    · intro b _ hbs
      refine if_neg fun h => hbs ?_
      ext i
      exact Int.ofNat.inj (congrFun h i)
    · intro h; exact absurd hs h
  · rw [MvPolynomial.notMem_support_iff.mp hs, MvPolynomial.coeff_zero, Finsupp.zero_apply]

/-- 모든 `f : LaurPoly r`는 적당한 `D : ℕ`에 대해 `(∏ X_i)^D`를 곱하면 다항식 `MvPolynomial (Fin r) ℂ`의 상이 된다. -/
lemma exists_prodX_pow_mul_eq_polyToLaur {r : ℕ} (f : LaurPoly r) :
    ∃ (D : ℕ) (g : MvPolynomial (Fin r) ℂ),
      polyToLaur r g = polyToLaur r (laurProdX r ^ D) * f := by
  classical
  let D : ℕ := f.coeff.support.sup fun m => Finset.univ.sup fun i : Fin r => (-m i).toNat
  have hD : ∀ m ∈ f.coeff.support, ∀ i : Fin r, 0 ≤ (D : ℤ) + m i := fun m hm i => by
    have h1 : (-m i).toNat ≤ Finset.univ.sup fun j : Fin r => (-m j).toNat :=
      Finset.le_sup (f := fun j : Fin r => (-m j).toNat) (Finset.mem_univ i)
    have h2 : (Finset.univ.sup fun j : Fin r => (-m j).toNat) ≤ D :=
      Finset.le_sup (f := fun m' => Finset.univ.sup fun j : Fin r => (-m' j).toNat) hm
    omega
  let toExp (m : Fin r → ℤ) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => ((D : ℤ) + m i).toNat
  let g : MvPolynomial (Fin r) ℂ := ∑ m ∈ f.coeff.support, MvPolynomial.monomial (toExp m) (f.coeff m)
  refine ⟨D, g, ?_⟩
  rw [map_pow, polyToLaur_prodX, laurSingle_pow, one_pow]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [polyToLaur_monomial, AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  ext i
  have hi := hD m hm i
  change (((D : ℤ) + m i).toNat : ℤ) = (D • (fun _ : Fin r => (1 : ℤ)) + m) i
  rw [Int.toNat_of_nonneg hi]
  simp [add_comm]

/-- `LaurPoly r`는 `MvPolynomial (Fin r) ℂ`의 `laurProdX r`에서의 국소화 `IsLocalization.Away`이다. -/
lemma isLocalization_away_laurPoly (r : ℕ) :
    letI : Algebra (MvPolynomial (Fin r) ℂ) (LaurPoly r) := (polyToLaur r).toRingHom.toAlgebra
    IsLocalization.Away (laurProdX r) (LaurPoly r) := by
  letI : Algebra (MvPolynomial (Fin r) ℂ) (LaurPoly r) := (polyToLaur r).toRingHom.toAlgebra
  have halg : ∀ p : MvPolynomial (Fin r) ℂ, algebraMap (MvPolynomial (Fin r) ℂ) (LaurPoly r) p =
      polyToLaur r p := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    rw [halg, map_pow]
    exact (polyToLaur_isUnit_prodX r).pow k
  · intro f
    obtain ⟨D, g, hfg⟩ := exists_prodX_pow_mul_eq_polyToLaur f
    refine ⟨(g, ⟨laurProdX r ^ D, D, rfl⟩), ?_⟩
    change f * polyToLaur r (laurProdX r ^ D) = polyToLaur r g
    rw [mul_comm, hfg]
  · intro x y hxy
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    exact polyToLaur_injective r hxy

/-- `LaurPoly r`는 뇌터 환이다! -/
instance laurPoly_isNoetherianRing (r : ℕ) : IsNoetherianRing (LaurPoly r) := by
  letI : Algebra (MvPolynomial (Fin r) ℂ) (LaurPoly r) := (polyToLaur r).toRingHom.toAlgebra
  haveI : IsLocalization.Away (laurProdX r) (LaurPoly r) := isLocalization_away_laurPoly r
  exact IsLocalization.isNoetherianRing (Submonoid.powers (laurProdX r)) (LaurPoly r) inferInstance

/-- `LaurPoly r`는 정역이다! -/
instance laurPoly_isDomain (r : ℕ) : IsDomain (LaurPoly r) := by
  letI : Algebra (MvPolynomial (Fin r) ℂ) (LaurPoly r) := (polyToLaur r).toRingHom.toAlgebra
  haveI : IsLocalization.Away (laurProdX r) (LaurPoly r) := isLocalization_away_laurPoly r
  have hle : Submonoid.powers (laurProdX r) ≤ nonZeroDivisors (MvPolynomial (Fin r) ℂ) := by
    rintro _ ⟨k, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    refine pow_ne_zero k ?_
    dsimp only [laurProdX]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (LaurPoly r) hle

/-- `MvPolynomial (Fin r) ℂ`의 크룰 차원은 `r`이다. -/
lemma ringKrullDim_mvPolynomial_fin (r : ℕ) :
    ringKrullDim (MvPolynomial (Fin r) ℂ) = (r : WithBot ℕ∞) := by
  induction r with
  | zero =>
    have hfield : IsField (MvPolynomial (Fin 0) ℂ) :=
      (MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)).toMulEquiv.isField (Field.toIsField ℂ)
    rw [ringKrullDim_eq_zero_of_isField hfield]
    rfl
  | succ r ih =>
    have heq := ringKrullDim_eq_of_ringEquiv (MvPolynomial.finSuccEquiv ℂ r).toRingEquiv
    rw [heq, Polynomial.ringKrullDim_of_isNoetherianRing, ih]
    norm_cast

/-- `LaurPoly r`의 크룰 차원은 최대 `r`이다! -/
lemma ringKrullDim_laurPoly_le (r : ℕ) :
    ringKrullDim (LaurPoly r) ≤ (r : WithBot ℕ∞) := by
  letI : Algebra (MvPolynomial (Fin r) ℂ) (LaurPoly r) := (polyToLaur r).toRingHom.toAlgebra
  haveI : IsLocalization.Away (laurProdX r) (LaurPoly r) := isLocalization_away_laurPoly r
  let f : PrimeSpectrum (LaurPoly r) → PrimeSpectrum (MvPolynomial (Fin r) ℂ) :=
    fun p => ⟨p.asIdeal.comap (algebraMap (MvPolynomial (Fin r) ℂ) (LaurPoly r)),
      Ideal.IsPrime.comap _⟩
  have hstrict : StrictMono f := by
    intro p q hpq
    exact (IsLocalization.orderIsoOfPrime (Submonoid.powers (laurProdX r)) (LaurPoly r)).lt_iff_lt.mpr
      (show (⟨p.asIdeal, p.isPrime⟩ : {I : Ideal (LaurPoly r) // I.IsPrime}) <
        ⟨q.asIdeal, q.isPrime⟩ from hpq)
  calc ringKrullDim (LaurPoly r)
      ≤ ringKrullDim (MvPolynomial (Fin r) ℂ) := Order.krullDim_le_of_strictMono f hstrict
    _ = (r : WithBot ℕ∞) := ringKrullDim_mvPolynomial_fin r

/-- `polyToLaur r`과 `laurEval`의 호환성. -/
lemma laurEval_polyToLaur {r : ℕ} (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0)
    (p : MvPolynomial (Fin r) ℂ) :
    laurEval x hx (polyToLaur r p) = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval_C]
    dsimp only [polyToLaur]
    rw [MvPolynomial.aeval_C, laur_algebraMap_eq_single, laurEval_single]
    simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.eval_X]
    congr 1
    dsimp only [polyToLaur]
    rw [MvPolynomial.aeval_X, laurEval_single, one_mul]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- **토러스 영점정리 (`torus_nullstellensatz`)**:
`LaurPoly r`의 임의의 소이데알 `𝔭`에 대해, `f ∈ 𝔭`은 `f`가 `𝔭`의 모든 토러스 영점
`x ∈ (ℂ×)^r`에서 소멸하는 것과 동치이다! (`MvPolynomial.IsPrime.vanishingIdeal_zeroLocus`로부터 직접 유도) -/
theorem torus_nullstellensatz {r : ℕ} (𝔭 : Ideal (LaurPoly r)) [h𝔭 : 𝔭.IsPrime]
    (f : LaurPoly r) :
    f ∈ 𝔭 ↔ ∀ (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0),
      (∀ g ∈ 𝔭, laurEval x hx g = 0) → laurEval x hx f = 0 := by
  constructor
  · intro hf x hx hvan
    exact hvan f hf
  · intro hvan
    let 𝔭₀ : Ideal (MvPolynomial (Fin r) ℂ) := 𝔭.comap (polyToLaur r).toRingHom
    haveI : 𝔭₀.IsPrime := Ideal.IsPrime.comap _
    have hprod_not : laurProdX r ∉ 𝔭₀ := by
      intro hmem
      have hu : IsUnit (polyToLaur r (laurProdX r)) := polyToLaur_isUnit_prodX r
      exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hmem hu)
    obtain ⟨D, g, hfg⟩ := exists_prodX_pow_mul_eq_polyToLaur f
    have hmem_van : g * laurProdX r ∈
        MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ 𝔭₀) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx_loc
      by_cases hnz : ∀ i : Fin r, x i ≠ 0
      · have h𝔭_van : ∀ h ∈ 𝔭, laurEval x hnz h = 0 := by
          intro h hh
          obtain ⟨Dh, gh, hgh⟩ := exists_prodX_pow_mul_eq_polyToLaur h
          have hgh_mem : gh ∈ 𝔭₀ := by
            change polyToLaur r gh ∈ 𝔭
            rw [hgh]
            exact Ideal.mul_mem_left _ _ hh
          have hgh0 : MvPolynomial.eval x gh = 0 := hx_loc gh hgh_mem
          have hmul0 : laurEval x hnz (polyToLaur r (laurProdX r ^ Dh)) * laurEval x hnz h = 0 := by
            rw [← map_mul, ← hgh, laurEval_polyToLaur, hgh0]
          have hpx_ne : laurEval x hnz (polyToLaur r (laurProdX r ^ Dh)) ≠ 0 := by
            rw [laurEval_polyToLaur, map_pow]
            refine pow_ne_zero Dh ?_
            dsimp only [laurProdX]
            rw [map_prod]
            exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa using hnz i
          exact (mul_eq_zero.mp hmul0).resolve_left hpx_ne
        have hf0 : laurEval x hnz f = 0 := hvan x hnz h𝔭_van
        have hg0 : MvPolynomial.eval x g = 0 := by
          rw [← laurEval_polyToLaur x hnz g, hfg, map_mul, hf0, mul_zero]
        change MvPolynomial.eval x (g * laurProdX r) = 0
        rw [map_mul, hg0, zero_mul]
      · push Not at hnz
        obtain ⟨i, hi⟩ := hnz
        change MvPolynomial.eval x (g * laurProdX r) = 0
        rw [map_mul]
        have hpx0 : MvPolynomial.eval x (laurProdX r) = 0 := by
          dsimp only [laurProdX]
          rw [map_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi)
        rw [hpx0, mul_zero]
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus 𝔭₀] at hmem_van
    have hg_mem : g ∈ 𝔭₀ := (‹𝔭₀.IsPrime›.mem_or_mem hmem_van).resolve_right hprod_not
    have hmul_mem : polyToLaur r (laurProdX r ^ D) * f ∈ 𝔭 := by
      rw [← hfg]; exact hg_mem
    have hu : IsUnit (polyToLaur r (laurProdX r ^ D)) := by
      rw [map_pow]; exact (polyToLaur_isUnit_prodX r).pow D
    obtain ⟨u, hu_eq⟩ := hu
    have hf_eq : f = (u⁻¹ : (LaurPoly r)ˣ) * (polyToLaur r (laurProdX r ^ D) * f) := by
      rw [← hu_eq, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hf_eq]
    exact Ideal.mul_mem_left _ _ hmul_mem

/-- 비자명 소이데알 `𝔭`와 `f ∉ 𝔭`에 대해, `Z(𝔭)` 위에 `f(x) ≠ 0`인 토러스 점 `x ∈ (ℂ×)^r`가 존재한다! -/
lemma exists_torus_point_of_notMem {r : ℕ} (𝔭 : Ideal (LaurPoly r)) [𝔭.IsPrime]
    {f : LaurPoly r} (hf : f ∉ 𝔭) :
    ∃ (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0),
      (∀ g ∈ 𝔭, laurEval x hx g = 0) ∧ laurEval x hx f ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hf ((torus_nullstellensatz 𝔭 f).mpr hall)

/-- 비영 로랑 다항식 `f ≠ 0`은 어떤 `x ∈ (ℂ×)^r`에서 0이 아니다! -/
lemma exists_laurEval_ne_zero {r : ℕ} {f : LaurPoly r} (hf : f ≠ 0) :
    ∃ (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0), laurEval x hx f ≠ 0 := by
  haveI : (⊥ : Ideal (LaurPoly r)).IsPrime := Ideal.isPrime_bot
  have hnot : f ∉ (⊥ : Ideal (LaurPoly r)) := by simpa using hf
  obtain ⟨x, hx, _, hne⟩ := exists_torus_point_of_notMem (⊥ : Ideal (LaurPoly r)) hnot
  exact ⟨x, hx, hne⟩

end LaurPolyAlgebra

/-! ## Section 2: 토러스 평행이동·오일러 미분·단모듈러 기저·잉여류 소이데알 -/

section TorusTranslationsAndCosets

/-- 토러스 평행이동 `ℂ`-대수 준동형 `laurTransHom g hg : LaurPoly r →ₐ[ℂ] LaurPoly r`,
`single m c ↦ single m (c * ∏ i, (g i)^(m i))`. -/
noncomputable def laurTransHom {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0) :
    LaurPoly r →ₐ[ℂ] LaurPoly r :=
  AddMonoidAlgebra.lift ℂ (LaurPoly r) (Fin r → ℤ)
    { toFun := fun m => AddMonoidAlgebra.single (Multiplicative.toAdd m)
        (∏ i : Fin r, (g i) ^ (Multiplicative.toAdd m i))
      map_one' := by
        simp only [toAdd_one, Pi.zero_apply, zpow_zero, Finset.prod_const_one]
        exact AddMonoidAlgebra.one_def.symm
      map_mul' := fun m₁ m₂ => by
        simp only [toAdd_mul, AddMonoidAlgebra.single_mul_single]
        congr 1
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.add_apply, zpow_add₀ (hg i)] }

lemma laurTransHom_single {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0)
    (m : Fin r → ℤ) (c : ℂ) :
    laurTransHom g hg (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single m (c * ∏ i : Fin r, (g i) ^ (m i)) := by
  dsimp only [laurTransHom]
  rw [AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, AddMonoidAlgebra.smul_single, smul_eq_mul]

lemma laurTransHom_apply {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0) (f : LaurPoly r) :
    laurTransHom g hg f =
      ∑ m ∈ f.coeff.support, AddMonoidAlgebra.single m (f.coeff m * ∏ i : Fin r, (g i) ^ (m i)) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => laurTransHom_single g hg m (f.coeff m)

lemma laurTransHom_coeff {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0) (f : LaurPoly r)
    (m : Fin r → ℤ) :
    (laurTransHom g hg f).coeff m = f.coeff m * ∏ i : Fin r, (g i) ^ (m i) := by
  rw [laurTransHom_apply]
  have hcsum : ∀ (T : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → LaurPoly r),
      (∑ x ∈ T, h x).coeff m = ∑ x ∈ T, (h x).coeff m := by
    intro T h
    induction T using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hcsum]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : m ∈ f.coeff.support
  · rw [Finset.sum_eq_single m (fun x _ hne => if_neg hne) (fun h => absurd hm h), if_pos rfl]
  · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
    exact Finset.sum_eq_zero fun x hx => if_neg (fun (h : x = m) => hm (h ▸ hx))

lemma laurTransHom_support {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0) (f : LaurPoly r) :
    (laurTransHom g hg f).coeff.support = f.coeff.support := by
  ext m
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, laurTransHom_coeff]
  have hnz : (∏ i : Fin r, (g i) ^ (m i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hg i)
  exact mul_ne_zero_iff_right hnz

lemma laurTransHom_comp {r : ℕ} (g₁ g₂ : Fin r → ℂ) (hg₁ : ∀ i, g₁ i ≠ 0) (hg₂ : ∀ i, g₂ i ≠ 0)
    (f : LaurPoly r) :
    laurTransHom g₁ hg₁ (laurTransHom g₂ hg₂ f) =
      laurTransHom (fun i => g₁ i * g₂ i) (fun i => mul_ne_zero (hg₁ i) (hg₂ i)) f := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext m
  rw [laurTransHom_coeff, laurTransHom_coeff, laurTransHom_coeff, mul_assoc]
  congr 1
  rw [mul_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => (mul_zpow (g₁ i) (g₂ i) (m i)).symm

lemma laurTransHom_one {r : ℕ} (f : LaurPoly r) :
    laurTransHom (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) f = f := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext m
  rw [laurTransHom_coeff]
  simp

lemma laurTransHom_congr {r : ℕ} {g₁ g₂ : Fin r → ℂ} (hg₁ : ∀ i, g₁ i ≠ 0) (hg₂ : ∀ i, g₂ i ≠ 0)
    (h : ∀ i, g₁ i = g₂ i) (f : LaurPoly r) :
    laurTransHom g₁ hg₁ f = laurTransHom g₂ hg₂ f := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext m
  rw [laurTransHom_coeff, laurTransHom_coeff]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [h i]

/-- 토러스 평행이동 자기동형사상 `laurTrans g hg : LaurPoly r ≃ₐ[ℂ] LaurPoly r`. -/
noncomputable def laurTrans {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0) :
    LaurPoly r ≃ₐ[ℂ] LaurPoly r :=
  AlgEquiv.ofAlgHom
    (laurTransHom g hg)
    (laurTransHom (fun i => (g i)⁻¹) (fun i => inv_ne_zero (hg i)))
    (AlgHom.ext fun f => by
      change laurTransHom g hg (laurTransHom (fun i => (g i)⁻¹) (fun i => inv_ne_zero (hg i)) f) = f
      rw [laurTransHom_comp]
      exact (laurTransHom_congr _ (fun _ => one_ne_zero) (fun i => mul_inv_cancel₀ (hg i)) f).trans
        (laurTransHom_one f))
    (AlgHom.ext fun f => by
      change laurTransHom (fun i => (g i)⁻¹) (fun i => inv_ne_zero (hg i)) (laurTransHom g hg f) = f
      rw [laurTransHom_comp]
      exact (laurTransHom_congr _ (fun _ => one_ne_zero) (fun i => inv_mul_cancel₀ (hg i)) f).trans
        (laurTransHom_one f))

lemma laurTrans_apply {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0) (f : LaurPoly r) :
    laurTrans g hg f = laurTransHom g hg f := rfl

lemma laurTrans_symm_apply {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0) (f : LaurPoly r) :
    (laurTrans g hg).symm f = laurTransHom (fun i => (g i)⁻¹) (fun i => inv_ne_zero (hg i)) f := rfl

lemma laurEval_laurTrans {r : ℕ} (g x : Fin r → ℂ) (hg : ∀ i, g i ≠ 0) (hx : ∀ i, x i ≠ 0)
    (f : LaurPoly r) :
    laurEval x hx (laurTrans g hg f) =
      laurEval (fun i => g i * x i) (fun i => mul_ne_zero (hg i) (hx i)) f := by
  rw [laurTrans_apply, laurTransHom_apply, map_sum]
  conv_rhs => rw [laurEval_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [laurEval_single, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => (mul_zpow (g i) (x i) (m i)).symm

/-- 방향 오일러 미분 `laurDirDeriv v : LaurPoly r →ₗ[ℂ] LaurPoly r`,
`single m c ↦ single m (c * ∑ i, (m i : ℂ) * v i)`. -/
noncomputable def laurDirDeriv {r : ℕ} (v : Fin r → ℂ) : LaurPoly r →ₗ[ℂ] LaurPoly r where
  toFun f := ∑ m ∈ f.coeff.support,
    AddMonoidAlgebra.single m (f.coeff m * ∑ i : Fin r, (m i : ℂ) * v i)
  map_add' f g := by
    apply AddMonoidAlgebra.coeff_inj.mp
    ext m
    have hcsum : ∀ (T : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → LaurPoly r),
        (∑ x ∈ T, h x).coeff m = ∑ x ∈ T, (h x).coeff m := by
      intro T h
      induction T using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    have hval : ∀ p : LaurPoly r,
        (∑ x ∈ p.coeff.support,
          AddMonoidAlgebra.single x (p.coeff x * ∑ i : Fin r, (x i : ℂ) * v i)).coeff m =
        p.coeff m * ∑ i : Fin r, (m i : ℂ) * v i := fun p => by
      rw [hcsum]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hm : m ∈ p.coeff.support
      · rw [Finset.sum_eq_single m (fun x _ hne => if_neg hne) (fun h => absurd hm h), if_pos rfl]
      · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
        exact Finset.sum_eq_zero fun x hx => if_neg (fun (h : x = m) => hm (h ▸ hx))
    rw [hval (f + g), AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hval f, hval g]
  map_smul' a f := by
    apply AddMonoidAlgebra.coeff_inj.mp
    ext m
    have hcsum : ∀ (T : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → LaurPoly r),
        (∑ x ∈ T, h x).coeff m = ∑ x ∈ T, (h x).coeff m := by
      intro T h
      induction T using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    have hval : ∀ p : LaurPoly r,
        (∑ x ∈ p.coeff.support,
          AddMonoidAlgebra.single x (p.coeff x * ∑ i : Fin r, (x i : ℂ) * v i)).coeff m =
        p.coeff m * ∑ i : Fin r, (m i : ℂ) * v i := fun p => by
      rw [hcsum]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hm : m ∈ p.coeff.support
      · rw [Finset.sum_eq_single m (fun x _ hne => if_neg hne) (fun h => absurd hm h), if_pos rfl]
      · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
        exact Finset.sum_eq_zero fun x hx => if_neg (fun (h : x = m) => hm (h ▸ hx))
    change (∑ x ∈ (a • f).coeff.support,
        AddMonoidAlgebra.single x ((a • f).coeff x * ∑ i : Fin r, (x i : ℂ) * v i)).coeff m =
      (a • ∑ x ∈ f.coeff.support,
        AddMonoidAlgebra.single x (f.coeff x * ∑ i : Fin r, (x i : ℂ) * v i)).coeff m
    rw [hval (a • f), AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hval f, mul_assoc]

lemma laurDirDeriv_coeff {r : ℕ} (v : Fin r → ℂ) (f : LaurPoly r) (m : Fin r → ℤ) :
    (laurDirDeriv v f).coeff m = f.coeff m * ∑ i : Fin r, (m i : ℂ) * v i := by
  dsimp only [laurDirDeriv, LinearMap.coe_mk, AddHom.coe_mk]
  have hcsum : ∀ (T : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → LaurPoly r),
      (∑ x ∈ T, h x).coeff m = ∑ x ∈ T, (h x).coeff m := by
    intro T h
    induction T using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hcsum]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : m ∈ f.coeff.support
  · rw [Finset.sum_eq_single m (fun x _ hne => if_neg hne) (fun h => absurd hm h), if_pos rfl]
  · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
    exact Finset.sum_eq_zero fun x hx => if_neg (fun (h : x = m) => hm (h ▸ hx))

lemma laurDirDeriv_single {r : ℕ} (v : Fin r → ℂ) (m : Fin r → ℤ) (c : ℂ) :
    laurDirDeriv v (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single m (c * ∑ i : Fin r, (m i : ℂ) * v i) := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext m'
  rw [laurDirDeriv_coeff, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; rfl
  · simp

lemma laurDirDeriv_support_subset {r : ℕ} (v : Fin r → ℂ) (f : LaurPoly r) :
    (laurDirDeriv v f).coeff.support ⊆ f.coeff.support := by
  intro m hm
  rw [Finsupp.mem_support_iff, laurDirDeriv_coeff] at hm
  exact Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hm)

lemma laurDirDeriv_mul {r : ℕ} (v : Fin r → ℂ) (f g : LaurPoly r) :
    laurDirDeriv v (f * g) = laurDirDeriv v f * g + f * laurDirDeriv v g := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f, ← AddMonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f, ← AddMonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₁ _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, laurDirDeriv_single, laurDirDeriv_single,
    laurDirDeriv_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
    ← AddMonoidAlgebra.single_add]
  congr 1
  have hsum : ∑ i : Fin r, (((m₁ + m₂) i : ℤ) : ℂ) * v i =
      (∑ i : Fin r, (m₁ i : ℂ) * v i) + (∑ i : Fin r, (m₂ i : ℂ) * v i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, add_mul]
  change (f.coeff m₁ * g.coeff m₂) * ∑ i : Fin r, (((m₁ + m₂) i : ℤ) : ℂ) * v i =
    (f.coeff m₁ * ∑ i : Fin r, (m₁ i : ℂ) * v i) * g.coeff m₂ +
    f.coeff m₁ * (g.coeff m₂ * ∑ i : Fin r, (m₂ i : ℂ) * v i)
  rw [hsum]; ring

lemma laurDirDeriv_comm {r : ℕ} (v w : Fin r → ℂ) (f : LaurPoly r) :
    laurDirDeriv v (laurDirDeriv w f) = laurDirDeriv w (laurDirDeriv v f) := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext m
  rw [laurDirDeriv_coeff, laurDirDeriv_coeff, laurDirDeriv_coeff, laurDirDeriv_coeff]
  ring

lemma laurTrans_laurDirDeriv_comm {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0)
    (v : Fin r → ℂ) (f : LaurPoly r) :
    laurTrans g hg (laurDirDeriv v f) = laurDirDeriv v (laurTrans g hg f) := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext m
  rw [laurTrans_apply, laurTransHom_coeff, laurDirDeriv_coeff, laurDirDeriv_coeff,
    laurTrans_apply, laurTransHom_coeff]
  ring

lemma laurDirDeriv_add_vec {r : ℕ} (v w : Fin r → ℂ) (f : LaurPoly r) :
    laurDirDeriv (v + w) f = laurDirDeriv v f + laurDirDeriv w f := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, laurDirDeriv_coeff, laurDirDeriv_coeff,
    laurDirDeriv_coeff, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, mul_add]

lemma laurDirDeriv_smul_vec {r : ℕ} (c : ℂ) (v : Fin r → ℂ) (f : LaurPoly r) :
    laurDirDeriv (c • v) f = c • laurDirDeriv v f := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext m
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, laurDirDeriv_coeff,
    laurDirDeriv_coeff]
  have hsum : ∑ i : Fin r, (m i : ℂ) * (c • v) i = c * ∑ i : Fin r, (m i : ℂ) * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]; ring

/-- 리스트 `vs`에 대한 반복 방향 오일러 미분 `laurListDeriv vs f`. -/
noncomputable def laurListDeriv {r : ℕ} (vs : List (Fin r → ℂ)) (f : LaurPoly r) : LaurPoly r :=
  vs.foldl (fun acc v => laurDirDeriv v acc) f

lemma laurListDeriv_nil {r : ℕ} (f : LaurPoly r) : laurListDeriv [] f = f := rfl

lemma laurListDeriv_cons {r : ℕ} (v : Fin r → ℂ) (vs : List (Fin r → ℂ)) (f : LaurPoly r) :
    laurListDeriv (v :: vs) f = laurListDeriv vs (laurDirDeriv v f) := rfl

lemma laurListDeriv_append {r : ℕ} (vs₁ vs₂ : List (Fin r → ℂ)) (f : LaurPoly r) :
    laurListDeriv (vs₁ ++ vs₂) f = laurListDeriv vs₂ (laurListDeriv vs₁ f) := by
  dsimp only [laurListDeriv]
  exact List.foldl_append

lemma laurListDeriv_add {r : ℕ} (vs : List (Fin r → ℂ)) (f g : LaurPoly r) :
    laurListDeriv vs (f + g) = laurListDeriv vs f + laurListDeriv vs g := by
  induction vs generalizing f g with
  | nil => rfl
  | cons v vs ih => rw [laurListDeriv_cons, map_add, ih, laurListDeriv_cons, laurListDeriv_cons]

lemma laurListDeriv_smul {r : ℕ} (vs : List (Fin r → ℂ)) (c : ℂ) (f : LaurPoly r) :
    laurListDeriv vs (c • f) = c • laurListDeriv vs f := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih => rw [laurListDeriv_cons, map_smul, ih, laurListDeriv_cons]

lemma laurListDeriv_zero {r : ℕ} (vs : List (Fin r → ℂ)) :
    laurListDeriv vs (0 : LaurPoly r) = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [laurListDeriv_cons, map_zero, ih]

lemma laurListDeriv_sum {r : ℕ} {ι : Type*} (s : Finset ι) (vs : List (Fin r → ℂ))
    (g : ι → LaurPoly r) :
    laurListDeriv vs (∑ i ∈ s, g i) = ∑ i ∈ s, laurListDeriv vs (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurListDeriv_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, laurListDeriv_add, ih, Finset.sum_insert ha]

lemma laurTrans_laurListDeriv_comm {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0)
    (vs : List (Fin r → ℂ)) (f : LaurPoly r) :
    laurTrans g hg (laurListDeriv vs f) = laurListDeriv vs (laurTrans g hg f) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v vs ih =>
    rw [laurListDeriv_cons, laurListDeriv_cons, ih, laurTrans_laurDirDeriv_comm]

lemma laurListDeriv_support_subset {r : ℕ} (vs : List (Fin r → ℂ)) (f : LaurPoly r) :
    (laurListDeriv vs f).coeff.support ⊆ f.coeff.support := by
  induction vs generalizing f with
  | nil => exact Finset.Subset.rfl
  | cons v vs ih => exact (ih _).trans (laurDirDeriv_support_subset v f)

lemma laurListDeriv_coeff {r : ℕ} (vs : List (Fin r → ℂ)) (f : LaurPoly r) (m : Fin r → ℤ) :
    (laurListDeriv vs f).coeff m = f.coeff m * (vs.map fun v => ∑ i : Fin r, (m i : ℂ) * v i).prod := by
  induction vs generalizing f with
  | nil => simp [laurListDeriv]
  | cons v vs ih =>
    rw [laurListDeriv_cons, ih, laurDirDeriv_coeff, List.map_cons, List.prod_cons, mul_assoc]

/-- 정수 행렬 `M : Matrix (Fin r) (Fin s) ℤ`가 유도하는 로랑 대수 준동형
`laurMonomialHom M : LaurPoly r →ₐ[ℂ] LaurPoly s`, `z^c ↦ y^(c ᵥ* M)`. -/
noncomputable def laurMonomialHom {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℤ) :
    LaurPoly r →ₐ[ℂ] LaurPoly s :=
  AddMonoidAlgebra.lift ℂ (LaurPoly s) (Fin r → ℤ)
    { toFun := fun c => AddMonoidAlgebra.single (Multiplicative.toAdd c ᵥ* M) (1 : ℂ)
      map_one' := by
        simp only [toAdd_one, Matrix.zero_vecMul]
        exact AddMonoidAlgebra.one_def.symm
      map_mul' := fun c₁ c₂ => by
        simp only [toAdd_mul, AddMonoidAlgebra.single_mul_single, mul_one, Matrix.add_vecMul] }

lemma laurMonomialHom_single {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℤ)
    (c : Fin r → ℤ) (a : ℂ) :
    laurMonomialHom M (AddMonoidAlgebra.single c a) =
      AddMonoidAlgebra.single (c ᵥ* M) a := by
  dsimp only [laurMonomialHom]
  rw [AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, AddMonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

lemma laurMonomialHom_comp {r s t : ℕ} (M₁ : Matrix (Fin r) (Fin s) ℤ)
    (M₂ : Matrix (Fin s) (Fin t) ℤ) (f : LaurPoly r) :
    laurMonomialHom M₂ (laurMonomialHom M₁ f) = laurMonomialHom (M₁ * M₂) f := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, map_sum, laurMonomialHom_single, Matrix.vecMul_vecMul]

lemma laurMonomialHom_one {r : ℕ} (f : LaurPoly r) :
    laurMonomialHom (1 : Matrix (Fin r) (Fin r) ℤ) f = f := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  simp_rw [laurMonomialHom_single, Matrix.vecMul_one]
  exact AddMonoidAlgebra.sum_coeff_single f

/-- 단모듈러 행렬 `U ∈ GL_r(ℤ)`가 유도하는 로랑 환 자기동형 `laurMonomialEquiv U hU`. -/
noncomputable def laurMonomialEquiv {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ) (hU : IsUnit U.det) :
    LaurPoly r ≃ₐ[ℂ] LaurPoly r :=
  AlgEquiv.ofAlgHom
    (laurMonomialHom U)
    (laurMonomialHom U⁻¹)
    (AlgHom.ext fun f => by
      change laurMonomialHom U (laurMonomialHom U⁻¹ f) = f
      rw [laurMonomialHom_comp, Matrix.nonsing_inv_mul U hU, laurMonomialHom_one])
    (AlgHom.ext fun f => by
      change laurMonomialHom U⁻¹ (laurMonomialHom U f) = f
      rw [laurMonomialHom_comp, Matrix.mul_nonsing_inv U hU, laurMonomialHom_one])

lemma laurMonomialEquiv_apply {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ) (hU : IsUnit U.det)
    (f : LaurPoly r) :
    laurMonomialEquiv U hU f = laurMonomialHom U f := rfl

lemma laurEval_laurMonomialHom {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℤ)
    (y : Fin s → ℂ) (hy : ∀ j, y j ≠ 0) (f : LaurPoly r) :
    laurEval y hy (laurMonomialHom M f) =
      laurEval (fun i => ∏ j : Fin s, (y j) ^ (M i j))
        (fun i => Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hy j)) f := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, map_sum, laurMonomialHom_single, laurEval_single]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have h1 : ∀ j : Fin s, (y j) ^ ((c ᵥ* M) j) = ∏ i : Fin r, (y j) ^ (c i * M i j) := fun j => by
    change (y j) ^ (∑ i : Fin r, c i * M i j) = _
    exact laur_zpow_sum (hy j) Finset.univ (fun i => c i * M i j)
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [laur_prod_zpow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_mul, mul_comm]

lemma laurDirDeriv_laurMonomialHom {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℤ)
    (v : Fin s → ℂ) (f : LaurPoly r) :
    laurDirDeriv v (laurMonomialHom M f) =
      laurMonomialHom M (laurDirDeriv (fun i => ∑ j : Fin s, (M i j : ℂ) * v j) f) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, map_sum, laurMonomialHom_single, laurDirDeriv_single]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1; congr 1
  have h1 : ∀ j : Fin s, (((c ᵥ* M) j : ℤ) : ℂ) * v j =
      ∑ i : Fin r, (c i : ℂ) * ((M i j : ℂ) * v j) := fun j => by
    change ((∑ i : Fin r, c i * M i j : ℤ) : ℂ) * v j = _
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- 부분격자 `Λ ⊆ ℤ^r`와 점 `x₀ ∈ (ℂ×)^r`가 정하는 잉여류 이데알
`cosetIdeal Λ x₀ hx₀ := Ideal.span { z^m - x₀^m | m ∈ Λ }`. -/
noncomputable def cosetIdeal {r : ℕ} (Λ : Submodule ℤ (Fin r → ℤ))
    (x₀ : Fin r → ℂ) (_hx₀ : ∀ i, x₀ i ≠ 0) : Ideal (LaurPoly r) :=
  Ideal.span { p : LaurPoly r | ∃ m ∈ Λ,
    p = AddMonoidAlgebra.single m (1 : ℂ) - AddMonoidAlgebra.single 0 (∏ i : Fin r, (x₀ i) ^ (m i)) }

/-- 포화 부분격자 `Λ ⊆ ℤ^r`의 **단모듈러 기저 확장 정리**:
`Λ`가 포화 (`k ≠ 0 → k • v ∈ Λ → v ∈ Λ`)이면, `j = finrank ℤ Λ ≤ r`이고
처음 `j`개 행이 `Λ`의 `ℤ`-기저인 단모듈러 행렬 `U ∈ GL_r(ℤ)` (`IsUnit U.det`)이 존재한다! -/
theorem exists_unimodular_basis_of_saturated {r : ℕ} (Λ : Submodule ℤ (Fin r → ℤ))
    (hsat : ∀ (k : ℤ) (v : Fin r → ℤ), k ≠ 0 → k • v ∈ Λ → v ∈ Λ) :
    ∃ (j : ℕ) (hj : j ≤ r) (U : Matrix (Fin r) (Fin r) ℤ),
      IsUnit U.det ∧
      Λ = Submodule.span ℤ (Set.range fun a : Fin j => U (Fin.castLE hj a)) := by
  -- Step 1: `(Fin r → ℤ) ⧸ Λ` is finite and torsion-free over the PID `ℤ`, hence free!
  haveI : Module.Finite ℤ ((Fin r → ℤ) ⧸ Λ) := Module.Finite.of_surjective Λ.mkQ Λ.mkQ_surjective
  haveI : Module.IsTorsionFree ℤ ((Fin r → ℤ) ⧸ Λ) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro k q hk
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective Λ q
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hk
      rw [Submodule.Quotient.mk_eq_zero]
      exact hsat k v hk0 hk
  haveI : Module.Free ℤ ((Fin r → ℤ) ⧸ Λ) := Module.free_of_finite_type_torsion_free'
  haveI : Module.Free ℤ Λ := inferInstance
  haveI : Module.Finite ℤ Λ := inferInstance
  let j := Module.finrank ℤ Λ
  let q_rank := Module.finrank ℤ ((Fin r → ℤ) ⧸ Λ)
  have hsum_rank : j + q_rank = r := by
    have h1 := Submodule.finrank_quotient_add_finrank Λ
    have h2 : Module.finrank ℤ (Fin r → ℤ) = r := by simp
    omega
  have hj : j ≤ r := by omega
  -- Step 2: Split `0 → Λ → (Fin r → ℤ) → (Fin r → ℤ) ⧸ Λ → 0` using projectivity of the free quotient!
  haveI : Module.Projective ℤ ((Fin r → ℤ) ⧸ Λ) := Module.Projective.of_free
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property Λ.mkQ LinearMap.id Λ.mkQ_surjective
  let bΛ : Module.Basis (Fin j) ℤ Λ := Module.finBasis ℤ Λ
  let bQ : Module.Basis (Fin q_rank) ℤ ((Fin r → ℤ) ⧸ Λ) := Module.finBasis ℤ ((Fin r → ℤ) ⧸ Λ)
  -- Build a `ℤ`-linear equivalence `e : (Fin j ⊕ Fin q_rank → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)`!
  let toE : (Fin j ⊕ Fin q_rank → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    { toFun := fun c => (∑ a : Fin j, c (Sum.inl a) • (bΛ a : Fin r → ℤ)) +
        ∑ b : Fin q_rank, c (Sum.inr b) • sec (bQ b)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun k c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply,
          smul_add] }
  let mkΛ (v : Fin r → ℤ) : Λ := ⟨v - sec (Λ.mkQ v), by
    rw [← Submodule.Quotient.mk_eq_zero]
    change Λ.mkQ (v - sec (Λ.mkQ v)) = 0
    rw [map_sub]
    have h1 : Λ.mkQ (sec (Λ.mkQ v)) = Λ.mkQ v := by
      have := LinearMap.congr_fun hsec (Λ.mkQ v)
      simpa using this
    rw [h1, sub_self]⟩
  let fromE : (Fin r → ℤ) →ₗ[ℤ] (Fin j ⊕ Fin q_rank → ℤ) :=
    { toFun := fun v x =>
        match x with
        | Sum.inl a => bΛ.repr (mkΛ v) a
        | Sum.inr b => bQ.repr (Λ.mkQ v) b
      map_add' := fun v₁ v₂ => by
        ext x; cases x with
        | inl a =>
          simp only [Pi.add_apply]
          have hsub : mkΛ (v₁ + v₂) = mkΛ v₁ + mkΛ v₂ := by
            apply Subtype.ext; dsimp only [mkΛ]; simp only [Submodule.coe_add, map_add]; abel
          rw [hsub, map_add, Finsupp.add_apply]
        | inr b => simp only [Pi.add_apply, map_add, Finsupp.add_apply]
      map_smul' := fun k v => by
        ext x; cases x with
        | inl a =>
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hsub : mkΛ (k • v) = k • mkΛ v := by
            apply Subtype.ext; dsimp only [mkΛ]; simp only [Submodule.coe_smul, map_smul, smul_sub]
          rw [hsub, map_smul, Finsupp.smul_apply, smul_eq_mul]
        | inr b => simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul,
            Finsupp.smul_apply] }
  have hleft : ∀ c, fromE (toE c) = c := fun c => by
    have hmkQ : Λ.mkQ (toE c) = ∑ b : Fin q_rank, c (Sum.inr b) • bQ b := by
      dsimp only [toE, LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_add, map_sum, map_sum]
      have h0 : ∑ a : Fin j, Λ.mkQ (c (Sum.inl a) • (bΛ a : Fin r → ℤ)) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          rw [map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Λ).mpr (bΛ a).property, smul_zero]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul]
      have := LinearMap.congr_fun hsec (bQ b)
      simpa using congrArg (fun z => c (Sum.inr b) • z) this
    have hsum_finsupp : ∀ {ι α : Type} [DecidableEq ι] (s : Finset ι) (g : ι → (α →₀ ℤ)) (y : α),
        (∑ i ∈ s, g i) y = ∑ i ∈ s, g i y := by
      intro ι α _ s g y
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    ext x; cases x with
    | inl a =>
      dsimp only [fromE, LinearMap.coe_mk, AddHom.coe_mk]
      have hdiff : mkΛ (toE c) = ∑ a' : Fin j, c (Sum.inl a') • bΛ a' := by
        apply Subtype.ext
        dsimp only [mkΛ]
        rw [hmkQ, map_sum]
        simp_rw [map_smul]
        dsimp only [toE, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [Submodule.coe_sum, SetLike.val_smul, add_sub_cancel_right]
      rw [hdiff, map_sum]
      simp_rw [map_smul, bΛ.repr_self]
      rw [hsum_finsupp]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    | inr b =>
      dsimp only [fromE, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hmkQ, map_sum]
      simp_rw [map_smul, bQ.repr_self]
      rw [hsum_finsupp]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hright : ∀ v, toE (fromE v) = v := fun v => by
    dsimp only [toE, fromE, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : (∑ a : Fin j, (bΛ.repr (mkΛ v) a) • (bΛ a : Fin r → ℤ)) =
        v - sec (Λ.mkQ v) := by
      have hsum := bΛ.sum_repr (mkΛ v)
      simpa only [Submodule.coe_sum, SetLike.val_smul, mkΛ] using
        congrArg (Subtype.val : Λ → Fin r → ℤ) hsum
    have h2 : (∑ b : Fin q_rank, (bQ.repr (Λ.mkQ v) b) • sec (bQ b)) = sec (Λ.mkQ v) := by
      have hsum := congrArg sec (bQ.sum_repr (Λ.mkQ v))
      rw [map_sum] at hsum
      simpa only [map_smul] using hsum
    rw [h1, h2, sub_add_cancel]
  -- Step 3: Re-index `Fin j ⊕ Fin q_rank ≃ Fin r` preserving `Fin j` on the first `j` indices!
  let idxEquiv : Fin j ⊕ Fin q_rank ≃ Fin r :=
    finSumFinEquiv.trans (finCongr hsum_rank)
  let e1 : (Fin j ⊕ Fin q_rank → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) :=
    LinearEquiv.ofLinear toE fromE (LinearMap.ext hright) (LinearMap.ext hleft)
  let equivE : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) :=
    (LinearEquiv.funCongrLeft ℤ ℤ idxEquiv).trans e1
  -- Matrix `U` whose `k`-th row is `equivE (Pi.single k 1)`!
  let U : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun k i => equivE (Pi.single k 1) i
  let V : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun k i => equivE.symm (Pi.single k 1) i
  have hUV : U * V = 1 := by
    ext k i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hv : ∀ v : Fin r → ℤ, equivE.symm v = ∑ t : Fin r, v t • equivE.symm (Pi.single t 1) := fun v => by
      have hv_eq : v = ∑ t : Fin r, v t • Pi.single (M := fun _ => ℤ) t (1 : ℤ) := by
        ext s; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => map_smul _ _ _
    have h1 := congrFun (hv (equivE (Pi.single k 1))) i
    rw [equivE.symm_apply_apply] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte] at h1 ⊢
      rw [h1]
      refine Finset.sum_congr rfl fun t _ => by simp [U, V]
    · simp only [hki, Ne.symm hki, ↓reduceIte] at h1 ⊢
      rw [h1]
      refine Finset.sum_congr rfl fun t _ => by simp [U, V]
  have hU_unit : IsUnit U.det := by
    have hdet : U.det * V.det = 1 := by rw [← Matrix.det_mul, hUV, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨V.det, hdet⟩
  have hrow_eq : ∀ a : Fin j, U (Fin.castLE hj a) = (bΛ a : Fin r → ℤ) := fun a => by
    ext i
    change ((∑ a' : Fin j,
        (Pi.single (M := fun _ => ℤ) (Fin.castLE hj a) (1 : ℤ) (idxEquiv (Sum.inl a'))) • (bΛ a' : Fin r → ℤ)) +
      ∑ b : Fin q_rank,
        (Pi.single (M := fun _ => ℤ) (Fin.castLE hj a) (1 : ℤ) (idxEquiv (Sum.inr b))) • sec (bQ b)) i =
      (bΛ a : Fin r → ℤ) i
    have hidx : idxEquiv (Sum.inl a) = Fin.castLE hj a := by
      ext; simp [idxEquiv]
    have hsum1 : ∑ a' : Fin j,
        (Pi.single (M := fun _ => ℤ) (Fin.castLE hj a) (1 : ℤ) (idxEquiv (Sum.inl a'))) • (bΛ a' : Fin r → ℤ) =
        (bΛ a : Fin r → ℤ) := by
      rw [Finset.sum_eq_single a]
      · simp [hidx]
      · intro a' _ hne
        have hne' : idxEquiv (Sum.inl a') ≠ Fin.castLE hj a := by
          rw [← hidx]; intro h; exact hne (Sum.inl.inj (idxEquiv.injective h))
        simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ a) h
    have hsum2 : ∑ b : Fin q_rank,
        (Pi.single (M := fun _ => ℤ) (Fin.castLE hj a) (1 : ℤ) (idxEquiv (Sum.inr b))) • sec (bQ b) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        have hne' : idxEquiv (Sum.inr b) ≠ Fin.castLE hj a := by
          rw [← hidx]; intro h; exact Sum.inr_ne_inl (idxEquiv.injective h)
        simp [Pi.single_eq_of_ne hne']
    rw [hsum1, hsum2, add_zero]
  refine ⟨j, hj, U, hU_unit, ?_⟩
  apply le_antisymm
  · intro v hv
    have hrepr := bΛ.sum_repr ⟨v, hv⟩
    have hv_eq : v = ∑ a : Fin j, bΛ.repr ⟨v, hv⟩ a • U (Fin.castLE hj a) := by
      have := congrArg (Subtype.val : Λ → Fin r → ℤ) hrepr.symm
      simpa only [Submodule.coe_sum, SetLike.val_smul, hrow_eq] using this
    rw [hv_eq]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    change U (Fin.castLE hj a) ∈ Λ
    rw [hrow_eq a]
    exact (bΛ a).property

/-- 좌표 이데알 `coordIdeal r j := Ideal.span { z_a - 1 | a < j } ⊂ LaurPoly r`는 소이데알이고 `height = j`이다! -/
noncomputable def coordIdeal (r j : ℕ) (hj : j ≤ r) : Ideal (LaurPoly r) :=
  Ideal.span (Set.range fun a : Fin j =>
    AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (1 : ℤ)) (1 : ℂ) - 1)

/-- 좌표 사영 `LaurPoly r →ₐ[ℂ] LaurPoly (r - j)`: 처음 `j`개 변수를 `1`로 대입. -/
noncomputable def coordProj (r j : ℕ) (hj : j ≤ r) : LaurPoly r →ₐ[ℂ] LaurPoly (r - j) :=
  AddMonoidAlgebra.lift ℂ (LaurPoly (r - j)) (Fin r → ℤ)
    { toFun := fun m => AddMonoidAlgebra.single
        (fun b : Fin (r - j) => Multiplicative.toAdd m ⟨j + b.val, by omega⟩) (1 : ℂ)
      map_one' := by
        have h0 : (fun b : Fin (r - j) => (0 : Fin r → ℤ) ⟨j + b.val, by omega⟩) = 0 := rfl
        rw [toAdd_one, h0, ← AddMonoidAlgebra.one_def]
      map_mul' := fun m₁ m₂ => by
        simp only [toAdd_mul, AddMonoidAlgebra.single_mul_single, mul_one]
        rfl }

lemma coordProj_single {r j : ℕ} (hj : j ≤ r) (m : Fin r → ℤ) (c : ℂ) :
    coordProj r j hj (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (fun b : Fin (r - j) => m ⟨j + b.val, by omega⟩) c := by
  dsimp only [coordProj]
  rw [AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, AddMonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

/-- `coordIdeal r j hj`는 정확히 `RingHom.ker (coordProj r j hj)`이다! -/
lemma coordIdeal_eq_ker_coordProj (r j : ℕ) (hj : j ≤ r) :
    coordIdeal r j hj = RingHom.ker (coordProj r j hj).toRingHom := by
  apply le_antisymm
  · rw [coordIdeal, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      map_one, coordProj_single]
    have h0 : (fun b : Fin (r - j) => Pi.single (M := fun _ => ℤ) (Fin.castLE hj a) (1 : ℤ) ⟨j + b.val, by omega⟩) = 0 := by
      ext b
      have hne : (⟨j + b.val, by omega⟩ : Fin r) ≠ Fin.castLE hj a := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hne]
    rw [h0, ← AddMonoidAlgebra.one_def, sub_self]
  · intro f hf
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
    -- For every `m : Fin r → ℤ`, `z^m - z^{tail(m)} ∈ coordIdeal r j hj`!
    let tail (m : Fin r → ℤ) : Fin r → ℤ := fun i => if i.val < j then 0 else m i
    have hmod : ∀ m : Fin r → ℤ,
        AddMonoidAlgebra.single m (1 : ℂ) - AddMonoidAlgebra.single (tail m) (1 : ℂ) ∈ coordIdeal r j hj := by
      intro m
      -- Prove that `z_a^{m_a} - 1 ∈ coordIdeal` for every `a : Fin j`!
      have hsingle_zpow : ∀ (a : Fin j) (e : ℤ),
          AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) e) (1 : ℂ) - 1 ∈ coordIdeal r j hj := by
        intro a e
        have hgen : AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (1 : ℤ)) (1 : ℂ) - 1 ∈ coordIdeal r j hj :=
          Ideal.subset_span ⟨a, rfl⟩
        have hnat : ∀ n : ℕ,
            AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (n : ℤ)) (1 : ℂ) - 1 ∈ coordIdeal r j hj := by
          intro n
          induction n with
          | zero =>
            have h0 : Pi.single (Fin.castLE hj a) (0 : ℤ) = (0 : Fin r → ℤ) := by ext; simp
            rw [Nat.cast_zero, h0, ← AddMonoidAlgebra.one_def, sub_self]
            exact Ideal.zero_mem _
          | succ n ih =>
            have hdecomp : (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) ((n + 1 : ℕ) : ℤ)) (1 : ℂ) : LaurPoly r) - 1 =
                (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (n : ℤ)) (1 : ℂ) : LaurPoly r) *
                  ((AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (1 : ℤ)) (1 : ℂ) : LaurPoly r) - 1) +
                ((AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (n : ℤ)) (1 : ℂ) : LaurPoly r) - 1) := by
              rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, mul_one]
              have hadd : Pi.single (M := fun _ => ℤ) (Fin.castLE hj a) (n : ℤ) +
                  Pi.single (M := fun _ => ℤ) (Fin.castLE hj a) (1 : ℤ) =
                  Pi.single (M := fun _ => ℤ) (Fin.castLE hj a) ((n + 1 : ℕ) : ℤ) := by
                ext i; by_cases hi : i = Fin.castLE hj a
                · subst hi; simp
                · simp [Pi.single_eq_of_ne hi]
              rw [hadd]; ring
            rw [hdecomp]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hgen) ih
        rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
        · exact hnat n
        · have hneg : (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (-(n : ℤ))) (1 : ℂ) : LaurPoly r) - 1 =
              -((AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (-(n : ℤ))) (1 : ℂ) : LaurPoly r) *
                ((AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (n : ℤ)) (1 : ℂ) : LaurPoly r) - 1)) := by
            rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, mul_one]
            have h0 : Pi.single (M := fun _ => ℤ) (Fin.castLE hj a) (-(n : ℤ)) +
                Pi.single (M := fun _ => ℤ) (Fin.castLE hj a) (n : ℤ) = 0 := by
              ext i; by_cases hi : i = Fin.castLE hj a
              · subst hi; simp
              · simp [Pi.single_eq_of_ne hi]
            rw [h0, ← AddMonoidAlgebra.one_def]; ring
          rw [hneg]
          exact (coordIdeal r j hj).neg_mem (Ideal.mul_mem_left _ _ (hnat n))
      -- Multiply `∏ a : Fin j, z_a^{m_a} ≡ 1 (mod coordIdeal)`!
      have hprod_head : ∀ S : Finset (Fin j),
          (∏ a ∈ S, (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (m (Fin.castLE hj a))) (1 : ℂ) : LaurPoly r)) - 1 ∈
            coordIdeal r j hj := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          have hdecomp :
              (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (m (Fin.castLE hj a))) (1 : ℂ) : LaurPoly r) *
                (∏ b ∈ t, (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj b) (m (Fin.castLE hj b))) (1 : ℂ) : LaurPoly r)) - 1 =
              (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (m (Fin.castLE hj a))) (1 : ℂ) : LaurPoly r) *
                ((∏ b ∈ t, (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj b) (m (Fin.castLE hj b))) (1 : ℂ) : LaurPoly r)) - 1) +
              ((AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (m (Fin.castLE hj a))) (1 : ℂ) : LaurPoly r) - 1) := by ring
          rw [hdecomp]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (hsingle_zpow a _)
      have hhead := hprod_head Finset.univ
      rw [laurSingle_prod, Finset.prod_const_one] at hhead
      have hmul := Ideal.mul_mem_left (coordIdeal r j hj) (AddMonoidAlgebra.single (tail m) (1 : ℂ)) hhead
      rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, mul_one] at hmul
      have hadd : tail m + ∑ a : Fin j, Pi.single (Fin.castLE hj a) (m (Fin.castLE hj a)) = m := by
        ext i
        simp only [Pi.add_apply, tail, Finset.sum_apply, Pi.single_apply]
        by_cases hi : i.val < j
        · rw [if_pos hi, zero_add]
          let a₀ : Fin j := ⟨i.val, hi⟩
          rw [Finset.sum_eq_single a₀]
          · have : i = Fin.castLE hj a₀ := Fin.ext rfl
            simp [this]
          · intro a _ hne
            have hne' : i ≠ Fin.castLE hj a := fun h => hne (Fin.ext (by simpa [a₀] using congrArg Fin.val h.symm))
            exact if_neg hne'
          · intro h; exact absurd (Finset.mem_univ a₀) h
        · rw [if_neg hi]
          have h0 : ∑ a : Fin j, (if i = Fin.castLE hj a then m (Fin.castLE hj a) else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => if_neg fun h => hi (by have := congrArg Fin.val h; dsimp at this; omega)
          rw [h0, add_zero]
      rwa [hadd] at hmul
    -- Now rewrite `f = (f - tailSum) + tailSum`, where `tailSum = 0` because `coordProj f = 0`!
    let tailSum : LaurPoly r := ∑ m ∈ f.coeff.support, AddMonoidAlgebra.single (tail m) (f.coeff m)
    have hdiff : f - tailSum ∈ coordIdeal r j hj := by
      have hf_eq : f = ∑ m ∈ f.coeff.support, AddMonoidAlgebra.single m (f.coeff m) :=
        (AddMonoidAlgebra.sum_coeff_single f).symm
      rw [hf_eq]
      dsimp only [tailSum]
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun m _ => ?_
      have hsmul : AddMonoidAlgebra.single m (f.coeff m) - AddMonoidAlgebra.single (tail m) (f.coeff m) =
          (AddMonoidAlgebra.single 0 (f.coeff m)) *
            (AddMonoidAlgebra.single m (1 : ℂ) - AddMonoidAlgebra.single (tail m) (1 : ℂ)) := by
        rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          zero_add, zero_add, mul_one]
      rw [hsmul]
      exact Ideal.mul_mem_left _ _ (hmod m)
    -- Show `tailSum = 0` since `tail m₁ = tail m₂ ↔ proj(m₁) = proj(m₂)` and `coordProj f = 0`!
    have htail0 : tailSum = 0 := by
      -- Map `LaurPoly (r - j) → LaurPoly r` via `embedTail` sending `k` to `fun i => if i < j then 0 else k (i - j)`!
      let embedTail : LaurPoly (r - j) →ₐ[ℂ] LaurPoly r :=
        AddMonoidAlgebra.lift ℂ (LaurPoly r) (Fin (r - j) → ℤ)
          { toFun := fun k => AddMonoidAlgebra.single
              (fun i : Fin r => if h : i.val < j then 0 else Multiplicative.toAdd k ⟨i.val - j, by omega⟩) (1 : ℂ)
            map_one' := by
              have h0 : (fun i : Fin r => if _ : i.val < j then (0 : ℤ) else 0) = 0 := by ext; simp
              rw [toAdd_one]
              change AddMonoidAlgebra.single (fun i : Fin r => if _ : i.val < j then (0 : ℤ) else 0) (1 : ℂ) = 1
              rw [h0, ← AddMonoidAlgebra.one_def]
            map_mul' := fun k₁ k₂ => by
              simp only [toAdd_mul, AddMonoidAlgebra.single_mul_single, mul_one]
              congr 1; ext i; simp only [Pi.add_apply]; split_ifs <;> simp }
      have hemb : embedTail (coordProj r j hj f) = tailSum := by
        conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
        dsimp only [tailSum]
        rw [Finsupp.sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [coordProj_single]
        dsimp only [embedTail]
        rw [AddMonoidAlgebra.lift_single]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, AddMonoidAlgebra.smul_single,
          smul_eq_mul, mul_one]
        congr 1; ext i
        dsimp only [tail]
        split_ifs with h
        · rfl
        · congr 1; ext; dsimp; omega
      rw [← hemb, hf, map_zero]
    rw [htail0, sub_zero] at hdiff
    exact hdiff

lemma coordIdeal_isPrime (r j : ℕ) (hj : j ≤ r) : (coordIdeal r j hj).IsPrime := by
  rw [coordIdeal_eq_ker_coordProj r j hj]
  exact RingHom.ker_isPrime _

lemma coordIdeal_height (r j : ℕ) (hj : j ≤ r) : (coordIdeal r j hj).height = (j : ℕ∞) := by
  haveI : (coordIdeal r j hj).IsPrime := coordIdeal_isPrime r j hj
  apply le_antisymm
  · -- Upper bound `≤ j` by Krull's height theorem (`Ideal.height_le_card_of_mem_minimalPrimes_span_finset`)!
    let s : Finset (LaurPoly r) := Finset.univ.image fun a : Fin j =>
      AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (1 : ℤ)) (1 : ℂ) - 1
    have hspan : coordIdeal r j hj = Ideal.span (s : Set (LaurPoly r)) := by
      dsimp only [coordIdeal, s]; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    have hmin : coordIdeal r j hj ∈ (Ideal.span (s : Set (LaurPoly r))).minimalPrimes := by
      rw [← hspan]
      exact Ideal.minimalPrimes_eq_subsingleton_self (I := coordIdeal r j hj) ▸ Set.mem_singleton _
    calc (coordIdeal r j hj).height
        ≤ s.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
      _ ≤ (Finset.univ : Finset (Fin j)).card := by exact_mod_cast Finset.card_image_le
      _ = (j : ℕ∞) := by simp
  · -- Lower bound `≥ j` by strict chain `coordIdeal r 0 ⊂ coordIdeal r 1 ⊂ ⋯ ⊂ coordIdeal r j`!
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ r := by omega
      haveI : (coordIdeal r j hj').IsPrime := coordIdeal_isPrime r j hj'
      have hlt : coordIdeal r j hj' < coordIdeal r (j + 1) hj := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [coordIdeal, Ideal.span_le]
          rintro _ ⟨a, rfl⟩
          exact Ideal.subset_span ⟨⟨a.val, by omega⟩, rfl⟩
        · intro heq
          have hmem : AddMonoidAlgebra.single (Pi.single (Fin.castLE hj ⟨j, by omega⟩) (1 : ℤ)) (1 : ℂ) - 1 ∈
              coordIdeal r j hj' := by
            rw [heq]; exact Ideal.subset_span ⟨⟨j, by omega⟩, rfl⟩
          rw [coordIdeal_eq_ker_coordProj, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            map_sub, map_one, coordProj_single, sub_eq_zero] at hmem
          have h1 := congrArg (fun p : LaurPoly (r - j) => p.coeff 0) hmem
          have hne0 : (fun b : Fin (r - j) => Pi.single (M := fun _ => ℤ) (Fin.castLE hj ⟨j, by omega⟩) (1 : ℤ) ⟨j + b.val, by omega⟩) ≠ 0 := by
            intro h0
            have hb := congrFun h0 ⟨0, by omega⟩
            simp [Fin.castLE] at hb
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hne0] at h1
          rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl] at h1
          exact zero_ne_one h1
      have hstep : (coordIdeal r j hj').height < (coordIdeal r (j + 1) hj).height :=
        Ideal.height_strict_mono_of_isPrime hlt
      have hih : (j : ℕ∞) ≤ (coordIdeal r j hj').height := ih hj' (coordIdeal_isPrime r j hj')
      have hlt' : (j : ℕ∞) < (coordIdeal r (j + 1) hj).height := lt_of_le_of_lt hih hstep
      exact Order.add_one_le_of_lt hlt'

/-- 포화 격자 `Λ ⊆ ℤ^r` (계수 `j`)의 잉여류 이데알 `cosetIdeal Λ x₀`는
단모듈러 변환 + 평행이동으로 `coordIdeal r j`와 동형이므로, 소이데알이고 `height = j`이다! -/
theorem cosetIdeal_equiv_coordIdeal {r : ℕ} (Λ : Submodule ℤ (Fin r → ℤ))
    (hsat : ∀ (k : ℤ) (v : Fin r → ℤ), k ≠ 0 → k • v ∈ Λ → v ∈ Λ)
    (x₀ : Fin r → ℂ) (hx₀ : ∀ i, x₀ i ≠ 0) :
    ∃ (j : ℕ) (hj : j ≤ r) (e : LaurPoly r ≃ₐ[ℂ] LaurPoly r),
      j = Module.finrank ℤ Λ ∧
      Ideal.map e.toRingHom (coordIdeal r j hj) = cosetIdeal Λ x₀ hx₀ := by
  obtain ⟨j, hj, U, hU, hΛ⟩ := exists_unimodular_basis_of_saturated Λ hsat
  have hj_eq : j = Module.finrank ℤ Λ := by
    have hfree : Module.Free ℤ Λ := inferInstance
    -- Show the first `j` rows of `U` are linearly independent over `ℤ`, hence form a basis of `Λ`!
    let rows : Fin j → Λ := fun a => ⟨U (Fin.castLE hj a), by rw [hΛ]; exact Submodule.subset_span ⟨a, rfl⟩⟩
    have hli : LinearIndependent ℤ rows := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hU_vec : (fun k : Fin r => if h : k.val < j then c ⟨k.val, h⟩ else 0) ᵥ* U = 0 := by
        ext i
        have hi := congrFun (congrArg Subtype.val hc) i
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, rows] at hi
        calc (∑ k : Fin r, (if h : k.val < j then c ⟨k.val, h⟩ else 0) * U k i)
            = ∑ k ∈ (Finset.univ : Finset (Fin j)).image (Fin.castLE hj),
                (if h : k.val < j then c ⟨k.val, h⟩ else 0) * U k i := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not => ?_
              have hge : ¬ k.val < j := fun hlt =>
                hk_not (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              simp [hge]
          _ = ∑ a : Fin j, c a * U (Fin.castLE hj a) i := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun a _ => by simp [a.isLt]
              · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          _ = 0 := hi
      have hzero_vec : (fun k : Fin r => if h : k.val < j then c ⟨k.val, h⟩ else 0) = 0 := by
        have h1 := congrArg (fun v => v ᵥ* U⁻¹) hU_vec
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv U hU, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
        exact h1
      intro a
      have ha := congrFun hzero_vec (Fin.castLE hj a)
      simpa [a.isLt] using ha
    have hspan : Submodule.span ℤ (Set.range rows) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨v, hv⟩ _
      rw [hΛ, Finsupp.mem_span_range_iff_exists_finsupp] at hv
      obtain ⟨c, hc⟩ := hv
      have hv_eq : (⟨v, hv⟩ : Λ) = ∑ a : Fin j, c a • rows a := by
        apply Subtype.ext
        simpa [Finsupp.sum_fintype, rows] using hc.symm
      rw [hv_eq]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
    let b : Module.Basis (Fin j) ℤ Λ := Module.Basis.mk hli (le_of_eq hspan.symm)
    have hcard := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin] at hcard
    exact hcard.symm
  -- Compose `laurMonomialEquiv U hU` followed by `(laurTrans x₀ hx₀).symm`!
  let e : LaurPoly r ≃ₐ[ℂ] LaurPoly r := (laurMonomialEquiv U hU).trans (laurTrans x₀ hx₀).symm
  refine ⟨j, hj, e, hj_eq, ?_⟩
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, coordIdeal, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have he_coe : e.toRingHom (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (1 : ℤ)) (1 : ℂ) - 1) =
        e (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (1 : ℤ)) (1 : ℂ) - 1) := rfl
    rw [he_coe]
    have heval : e (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (1 : ℤ)) (1 : ℂ) - 1) =
        AddMonoidAlgebra.single 0 (∏ i : Fin r, (x₀ i) ^ (-(U (Fin.castLE hj a) i))) *
          (AddMonoidAlgebra.single (U (Fin.castLE hj a)) (1 : ℂ) -
            AddMonoidAlgebra.single 0 (∏ i : Fin r, (x₀ i) ^ (U (Fin.castLE hj a) i))) := by
      have hstep1 : e (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (1 : ℤ)) (1 : ℂ) - 1) =
          (laurTrans x₀ hx₀).symm ((laurMonomialEquiv U hU) (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj a) (1 : ℤ)) (1 : ℂ) - 1)) :=
        AlgEquiv.trans_apply _ _ _
      rw [hstep1, laurMonomialEquiv_apply, map_sub, map_one, laurMonomialHom_single, map_sub, map_one]
      simp_rw [laurTrans_symm_apply, laurTransHom_single]
      rw [one_mul]
      have hvec : Pi.single (Fin.castLE hj a) (1 : ℤ) ᵥ* U = U (Fin.castLE hj a) := by
        ext i; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      rw [hvec, mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        zero_add, zero_add, mul_one]
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun i _ => inv_zpow' (x₀ i) _
      · rw [← Finset.prod_mul_distrib]
        have h1 : ∀ i : Fin r, (x₀ i) ^ (-(U (Fin.castLE hj a) i)) * (x₀ i) ^ (U (Fin.castLE hj a) i) = 1 :=
          fun i => by rw [← zpow_add₀ (hx₀ i), neg_add_cancel, zpow_zero]
        simp_rw [h1, Finset.prod_const_one]
        exact AddMonoidAlgebra.one_def.symm
    rw [heval]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨U (Fin.castLE hj a), ?_, rfl⟩)
    rw [hΛ]; exact Submodule.subset_span ⟨a, rfl⟩
  · -- Reverse inclusion: every generator `z^m - x₀^m` (`m ∈ Λ`) lies in `Ideal.map e (coordIdeal)`!
    rw [cosetIdeal, Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    rw [hΛ, Finsupp.mem_span_range_iff_exists_finsupp] at hm
    obtain ⟨c, hc⟩ := hm
    have hm_eq : m = (fun k : Fin r => if h : k.val < j then c ⟨k.val, h⟩ else 0) ᵥ* U := by
      rw [Finsupp.sum_fintype c (fun a k => k • U (Fin.castLE hj a)) (fun _ => zero_smul ℤ _)] at hc
      ext i
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      calc m i = ∑ a : Fin j, c a * U (Fin.castLE hj a) i := hi.symm
        _ = ∑ k ∈ (Finset.univ : Finset (Fin j)).image (Fin.castLE hj),
              (if h : k.val < j then c ⟨k.val, h⟩ else 0) * U k i := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun a _ => by simp [a.isLt]
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        _ = ∑ k : Fin r, (if h : k.val < j then c ⟨k.val, h⟩ else 0) * U k i := by
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not => ?_
            have hge : ¬ k.val < j := fun hlt =>
              hk_not (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hge]
    let v : Fin r → ℤ := fun k => if h : k.val < j then c ⟨k.val, h⟩ else 0
    have hv_in : AddMonoidAlgebra.single v (1 : ℂ) - 1 ∈ coordIdeal r j hj := by
      rw [coordIdeal_eq_ker_coordProj, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, map_one, coordProj_single]
      have h0 : (fun b : Fin (r - j) => v ⟨j + b.val, by omega⟩) = 0 := by
        ext b
        change (if h : j + b.val < j then c ⟨j + b.val, h⟩ else 0) = 0
        rw [dif_neg (by omega)]
      rw [h0, ← AddMonoidAlgebra.one_def, sub_self]
    have hmap_v := Ideal.mem_map_of_mem e.toRingHom hv_in
    have he_v : e (AddMonoidAlgebra.single v (1 : ℂ) - 1) =
        AddMonoidAlgebra.single 0 (∏ i : Fin r, (x₀ i) ^ (-(m i))) *
          (AddMonoidAlgebra.single m (1 : ℂ) - AddMonoidAlgebra.single 0 (∏ i : Fin r, (x₀ i) ^ (m i))) := by
      have hstep1 : e (AddMonoidAlgebra.single v (1 : ℂ) - 1) =
          (laurTrans x₀ hx₀).symm ((laurMonomialEquiv U hU) (AddMonoidAlgebra.single v (1 : ℂ) - 1)) :=
        AlgEquiv.trans_apply _ _ _
      rw [hstep1, laurMonomialEquiv_apply, map_sub, map_one, laurMonomialHom_single, ← hm_eq,
        map_sub, map_one, laurTrans_symm_apply, laurTransHom_single, one_mul, mul_sub,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, zero_add, zero_add,
        mul_one]
      congr 1
      · congr 1; refine Finset.prod_congr rfl fun i _ => inv_zpow' (x₀ i) _
      · rw [← Finset.prod_mul_distrib]
        have h1 : ∀ i : Fin r, (x₀ i) ^ (-(m i)) * (x₀ i) ^ (m i) = 1 :=
          fun i => by rw [← zpow_add₀ (hx₀ i), neg_add_cancel, zpow_zero]
        simp_rw [h1, Finset.prod_const_one]
        exact AddMonoidAlgebra.one_def.symm
    have hmul_back := Ideal.mul_mem_left _ (AddMonoidAlgebra.single 0 (∏ i : Fin r, (x₀ i) ^ (m i)))
      (he_v ▸ hmap_v)
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, zero_add, ← Finset.prod_mul_distrib] at hmul_back
    have h1 : ∀ i : Fin r, (x₀ i) ^ (m i) * (x₀ i) ^ (-(m i)) = 1 :=
      fun i => by rw [← zpow_add₀ (hx₀ i), add_neg_cancel, zpow_zero]
    simp_rw [h1, Finset.prod_const_one] at hmul_back
    rwa [← AddMonoidAlgebra.one_def, one_mul] at hmul_back

lemma cosetIdeal_isPrime {r : ℕ} (Λ : Submodule ℤ (Fin r → ℤ))
    (hsat : ∀ (k : ℤ) (v : Fin r → ℤ), k ≠ 0 → k • v ∈ Λ → v ∈ Λ)
    (x₀ : Fin r → ℂ) (hx₀ : ∀ i, x₀ i ≠ 0) :
    (cosetIdeal Λ x₀ hx₀).IsPrime := by
  obtain ⟨j, hj, e, _, hmap⟩ := cosetIdeal_equiv_coordIdeal Λ hsat x₀ hx₀
  rw [← hmap]
  haveI := coordIdeal_isPrime r j hj
  exact Ideal.map_isPrime_of_equiv e.toRingEquiv

lemma cosetIdeal_height {r : ℕ} (Λ : Submodule ℤ (Fin r → ℤ))
    (hsat : ∀ (k : ℤ) (v : Fin r → ℤ), k ≠ 0 → k • v ∈ Λ → v ∈ Λ)
    (x₀ : Fin r → ℂ) (hx₀ : ∀ i, x₀ i ≠ 0) :
    (cosetIdeal Λ x₀ hx₀).height = (Module.finrank ℤ Λ : ℕ∞) := by
  obtain ⟨j, hj, e, hj_eq, hmap⟩ := cosetIdeal_equiv_coordIdeal Λ hsat x₀ hx₀
  rw [← hmap, ← hj_eq]
  have h1 : (Ideal.map e.toRingHom (coordIdeal r j hj)).height = (coordIdeal r j hj).height :=
    RingEquiv.height_map e.toRingEquiv (coordIdeal r j hj)
  rw [h1, coordIdeal_height r j hj]

/-- 잉여류 이데알 `cosetIdeal Λ x₀`는 `Λ⊥` 방향의 모든 오일러 미분 `laurDirDeriv v`에 대해 불변이다! -/
lemma laurDirDeriv_mem_cosetIdeal {r : ℕ} (Λ : Submodule ℤ (Fin r → ℤ))
    (x₀ : Fin r → ℂ) (hx₀ : ∀ i, x₀ i ≠ 0)
    (v : Fin r → ℂ) (hv : ∀ m ∈ Λ, ∑ i : Fin r, (m i : ℂ) * v i = 0)
    {f : LaurPoly r} (hf : f ∈ cosetIdeal Λ x₀ hx₀) :
    laurDirDeriv v f ∈ cosetIdeal Λ x₀ hx₀ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨m, hm, rfl⟩
    rw [map_sub, laurDirDeriv_single, laurDirDeriv_single, hv m hm, mul_zero]
    have h0 : ∑ i : Fin r, (((0 : Fin r → ℤ) i : ℤ) : ℂ) * v i = 0 := by simp
    rw [h0, mul_zero, AddMonoidAlgebra.single_zero, AddMonoidAlgebra.single_zero, sub_self]
    exact Ideal.zero_mem _
  · rw [map_zero]; exact Ideal.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
  · intro a x hx_mem hx_ih
    change laurDirDeriv v (a * x) ∈ cosetIdeal Λ x₀ hx₀
    rw [laurDirDeriv_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx_mem) (Ideal.mul_mem_left _ _ hx_ih)

/-- `laurTrans g hg`의 `cosetIdeal`에 대한 작용:
`Ideal.map (laurTrans g hg) (cosetIdeal Λ x₀) = cosetIdeal Λ (g⁻¹ * x₀)` (또는 역방향)! -/
lemma map_laurTrans_cosetIdeal {r : ℕ} (Λ : Submodule ℤ (Fin r → ℤ))
    (g x₀ : Fin r → ℂ) (hg : ∀ i, g i ≠ 0) (hx₀ : ∀ i, x₀ i ≠ 0) :
    Ideal.map (laurTrans g hg).toRingHom (cosetIdeal Λ x₀ hx₀) =
      cosetIdeal Λ (fun i => (g i)⁻¹ * x₀ i) (fun i => mul_ne_zero (inv_ne_zero (hg i)) (hx₀ i)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, cosetIdeal, Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    change laurTrans g hg (AddMonoidAlgebra.single m (1 : ℂ) -
        AddMonoidAlgebra.single 0 (∏ i : Fin r, (x₀ i) ^ (m i))) ∈
      cosetIdeal Λ (fun i => (g i)⁻¹ * x₀ i) (fun i => mul_ne_zero (inv_ne_zero (hg i)) (hx₀ i))
    rw [map_sub]
    simp_rw [laurTrans_apply, laurTransHom_single]
    rw [one_mul]
    have h0 : (∏ i : Fin r, (g i) ^ ((0 : Fin r → ℤ) i)) = 1 := by simp
    rw [h0, mul_one]
    have hfac : AddMonoidAlgebra.single m (∏ i : Fin r, (g i) ^ (m i)) -
        AddMonoidAlgebra.single 0 (∏ i : Fin r, (x₀ i) ^ (m i)) =
        AddMonoidAlgebra.single 0 (∏ i : Fin r, (g i) ^ (m i)) *
          (AddMonoidAlgebra.single m (1 : ℂ) -
            AddMonoidAlgebra.single 0 (∏ i : Fin r, ((g i)⁻¹ * x₀ i) ^ (m i))) := by
      rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        zero_add, zero_add, mul_one, ← Finset.prod_mul_distrib]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_zpow, inv_zpow, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ (hg i)), one_mul]
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, hm, rfl⟩)
  · rw [cosetIdeal, Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have hmem := Ideal.mem_map_of_mem (laurTrans g hg).toRingHom
      (Ideal.subset_span ⟨m, hm, rfl⟩ : _ ∈ cosetIdeal Λ x₀ hx₀)
    have heq : (laurTrans g hg).toRingHom (AddMonoidAlgebra.single m (1 : ℂ) -
        AddMonoidAlgebra.single 0 (∏ i : Fin r, (x₀ i) ^ (m i))) =
        AddMonoidAlgebra.single 0 (∏ i : Fin r, (g i) ^ (m i)) *
          (AddMonoidAlgebra.single m (1 : ℂ) -
            AddMonoidAlgebra.single 0 (∏ i : Fin r, ((g i)⁻¹ * x₀ i) ^ (m i))) := by
      change laurTrans g hg (AddMonoidAlgebra.single m (1 : ℂ) -
        AddMonoidAlgebra.single 0 (∏ i : Fin r, (x₀ i) ^ (m i))) = _
      rw [map_sub]
      simp_rw [laurTrans_apply, laurTransHom_single]
      rw [one_mul]
      have h0 : (∏ i : Fin r, (g i) ^ ((0 : Fin r → ℤ) i)) = 1 := by simp
      rw [h0, mul_one, mul_sub, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, zero_add, zero_add, mul_one, ← Finset.prod_mul_distrib]
      congr 1; congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_zpow, inv_zpow, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ (hg i)), one_mul]
    have hmul := Ideal.mul_mem_left _ (AddMonoidAlgebra.single 0 (∏ i : Fin r, (g i) ^ (-(m i))))
      (heq ▸ hmem)
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, zero_add, ← Finset.prod_mul_distrib] at hmul
    have h1 : ∀ i : Fin r, (g i) ^ (-(m i)) * (g i) ^ (m i) = 1 :=
      fun i => by rw [← zpow_add₀ (hg i), neg_add_cancel, zpow_zero]
    simp_rw [h1, Finset.prod_const_one] at hmul
    rwa [← AddMonoidAlgebra.one_def, one_mul] at hmul

end TorusTranslationsAndCosets

/-! ## Section 3: 피벗 기저(RREF)를 이용한 안정화군 `torusStab 𝔭`의 완전 특성화 -/

section RREFStabilizer

/-- 유한 집합 `S` 위의 부분공간 `V ≤ (S → ℂ)`에 대해, 제한 사상 `V → (P → ℂ)`이 전단사인
피벗 부분집합 `P ⊆ S`가 존재한다! (`|S|`에 대한 초등 귀납법 — 가우스 소거법 불필요) -/
lemma exists_pivot_subset {α : Type*} [DecidableEq α] (S : Finset α)
    (V : Submodule ℂ (S → ℂ)) :
    ∃ P : Finset S,
      Function.Bijective (fun v : V => fun p : P => v.val p.val) := by
  classical
  -- Induct on `Module.finrank ℂ V`!
  generalize hd : Module.finrank ℂ V = d
  induction d generalizing V with
  | zero =>
    refine ⟨∅, ?_, ?_⟩
    · intro v₁ v₂ _
      haveI : Subsingleton V := Module.finrank_zero_iff.mp hd
      exact Subsingleton.elim v₁ v₂
    · intro f
      exact ⟨0, funext fun p => Finset.notMem_empty p.val p.property |>.elim⟩
  | succ d ih =>
    -- `V ≠ ⊥`, so pick a nonzero `v₀ ∈ V` and a coordinate `s₀ ∈ S` with `v₀ s₀ ≠ 0`!
    have hne : V ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hd
      omega
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, v₀ s₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv₀_ne (funext hall)
    -- Let `V' := ker(v ↦ v s₀) ≤ V`! Its finrank is `d`.
    let eval0 : V →ₗ[ℂ] ℂ :=
      { toFun := fun v => v.val s₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heval0_surj : Function.Surjective eval0 := fun c =>
      ⟨(c * (v₀ s₀)⁻¹) • ⟨v₀, hv₀_mem⟩, by
        change (c * (v₀ s₀)⁻¹) * v₀ s₀ = c
        rw [mul_assoc, inv_mul_cancel₀ hs₀, mul_one]⟩
    let V' : Submodule ℂ (S → ℂ) := (LinearMap.ker eval0).map V.subtype
    have hfin_V' : Module.finrank ℂ V' = d := by
      have h1 : Module.finrank ℂ (LinearMap.range eval0) + Module.finrank ℂ (LinearMap.ker eval0) =
          Module.finrank ℂ V := LinearMap.finrank_range_add_finrank_ker eval0
      have hr1 : Module.finrank ℂ (LinearMap.range eval0) = 1 := by
        rw [LinearMap.range_eq_top.mpr heval0_surj, finrank_top, Module.finrank_self]
      have heq_map : Module.finrank ℂ V' = Module.finrank ℂ (LinearMap.ker eval0) :=
        (Submodule.equivMapOfInjective V.subtype Subtype.val_injective (LinearMap.ker eval0)).finrank_eq.symm
      omega
    obtain ⟨P', hP'_inj, hP'_surj⟩ := ih V' hfin_V'
    have hs₀_not : s₀ ∉ P' := by
      intro hmem
      -- Every `w ∈ V'` has `w s₀ = 0`, contradicting surjectivity onto `P' → ℂ`!
      obtain ⟨w, hw⟩ := hP'_surj (fun p => if p.val = s₀ then 1 else 0)
      have hw0 : w.val s₀ = 0 := by
        rcases w.property with ⟨⟨u, hu_mem⟩, hu_ker, hu_eq⟩
        rw [← hu_eq]
        exact hu_ker
      have h1 := congrFun hw ⟨s₀, hmem⟩
      simp [hw0] at h1
    refine ⟨insert s₀ P', ?_, ?_⟩
    · intro v₁ v₂ heq
      -- First `v₁ - v₂ ∈ V'` because `(v₁ - v₂) s₀ = 0`, then injectivity on `P'` forces `v₁ = v₂`!
      have hs0_eq : v₁.val s₀ = v₂.val s₀ := congrFun heq ⟨s₀, Finset.mem_insert_self _ _⟩
      have hsub_mem : v₁.val - v₂.val ∈ V' := by
        refine ⟨v₁ - v₂, ?_, rfl⟩
        change (v₁.val - v₂.val) s₀ = 0
        simp [hs0_eq]
      have hsub_zero : (⟨v₁.val - v₂.val, hsub_mem⟩ : V') = 0 := by
        apply hP'_inj
        ext p
        have hp := congrFun heq ⟨p.val, Finset.mem_insert_of_mem p.property⟩
        change (v₁.val - v₂.val) p.val = 0
        simp [hp]
      exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hsub_zero))
    · intro f
      let c₀ : ℂ := f ⟨s₀, Finset.mem_insert_self _ _⟩ * (v₀ s₀)⁻¹
      let f' : P' → ℂ := fun p =>
        f ⟨p.val, Finset.mem_insert_of_mem p.property⟩ - c₀ * v₀ p.val
      obtain ⟨w, hw⟩ := hP'_surj f'
      have hw_V : w.val ∈ V := by
        rcases w.property with ⟨u, _, hu_eq⟩; rw [← hu_eq]; exact u.property
      have hw_s0 : w.val s₀ = 0 := by
        rcases w.property with ⟨u, hu_ker, hu_eq⟩; rw [← hu_eq]; exact hu_ker
      refine ⟨⟨w.val + c₀ • v₀, V.add_mem hw_V (V.smul_mem c₀ hv₀_mem)⟩, ?_⟩
      ext p
      rcases Finset.mem_insert.mp p.property with hp0 | hp'
      · change w.val p.val + c₀ * v₀ p.val = f p
        have hpeq : p = ⟨s₀, Finset.mem_insert_self _ _⟩ := Subtype.ext hp0
        rw [hpeq, hw_s0, zero_add]
        dsimp only [c₀]
        rw [mul_assoc, inv_mul_cancel₀ hs₀, mul_one]
      · have h1 := congrFun hw ⟨p.val, hp'⟩
        change w.val p.val + c₀ * v₀ p.val = f p
        have hpeq : (⟨p.val, Finset.mem_insert_of_mem hp'⟩ : (insert s₀ P' : Finset S)) = p := Subtype.ext rfl
        dsimp only [f'] at h1
        rw [hpeq] at h1
        linear_combination h1

/-- 소이데알 `𝔭`의 안정화군 `torusStab 𝔭`. -/
def torusStab {r : ℕ} (𝔭 : Ideal (LaurPoly r)) : Set (Fin r → ℂ) :=
  { g : Fin r → ℂ | ∃ hg : ∀ i, g i ≠ 0,
    Ideal.map (laurTrans g hg).toRingHom 𝔭 = 𝔭 }

lemma mem_torusStab_iff {r : ℕ} {𝔭 : Ideal (LaurPoly r)} {g : Fin r → ℂ} (hg : ∀ i, g i ≠ 0) :
    g ∈ torusStab 𝔭 ↔ Ideal.map (laurTrans g hg).toRingHom 𝔭 = 𝔭 := by
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨hg, h⟩

/-- **핵심 정리 39C2.1 (RREF 안정화군 완전 특성화 — `exists_stabilizer_lattice`)**:
임의의 비영 소이데알 `𝔭 : Ideal (LaurPoly r)` (`𝔭 ≠ ⊥`)에 대해,
포화 부분격자 `Λ_H : Submodule ℤ (Fin r → ℤ)`와 유한 잉여류 대표원 집합 `F : Finset (Fin r → ℂ)`가 존재하여:
1. `1 ≤ Module.finrank ℤ Λ_H` (비자명),
2. `Λ_H`는 포화 (`k ≠ 0 → k • v ∈ Λ_H → v ∈ Λ_H`),
3. 모든 `ζ ∈ F`에 대해 `∀ i, ζ i ≠ 0`,
4. `∀ g : Fin r → ℂ, (∀ i, g i ≠ 0) → (g ∈ torusStab 𝔭 ↔ ∃ ζ ∈ F, ∀ m ∈ Λ_H, ∏ i, (g i)^(m i) = ∏ i, (ζ i)^(m i))`,
5. 특히 `H = {g | ∀ m ∈ Λ_H, g^m = 1} ⊆ torusStab 𝔭`이고, 임의의 `x₀ ∈ Z(𝔭)`에 대해 `𝔭 ≤ cosetIdeal Λ_H x₀ hx₀`! -/
theorem exists_stabilizer_lattice {r : ℕ} (𝔭 : Ideal (LaurPoly r)) [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) :
    ∃ (Λ_H : Submodule ℤ (Fin r → ℤ)) (F : Finset (Fin r → ℂ)),
      (∀ (k : ℤ) (v : Fin r → ℤ), k ≠ 0 → k • v ∈ Λ_H → v ∈ Λ_H) ∧
      1 ≤ Module.finrank ℤ Λ_H ∧
      (∀ ζ ∈ F, ∀ i, ζ i ≠ 0) ∧
      (∀ (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0),
        (∀ m ∈ Λ_H, ∏ i : Fin r, (g i) ^ (m i) = 1) → g ∈ torusStab 𝔭) ∧
      (∀ (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0),
        g ∈ torusStab 𝔭 → ∃ ζ ∈ F, ∀ m ∈ Λ_H,
          ∏ i : Fin r, (g i) ^ (m i) = ∏ i : Fin r, (ζ i) ^ (m i)) ∧
      (∀ (x₀ : Fin r → ℂ) (hx₀ : ∀ i, x₀ i ≠ 0),
        (∀ f ∈ 𝔭, laurEval x₀ hx₀ f = 0) → 𝔭 ≤ cosetIdeal Λ_H x₀ hx₀) := by
  classical
  -- Step 1: Finite generating set `T` of `𝔭` and combined support `S`.
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian 𝔭 : 𝔭.FG)
  let S : Finset (Fin r → ℤ) := T.biUnion fun f => f.coeff.support
  -- Finite-dimensional subspace `V_S ≤ (S → ℂ)` of polynomials in `𝔭` supported on `S`!
  let toPoly : (S → ℂ) →ₗ[ℂ] LaurPoly r :=
    { toFun := fun v => ∑ s : S, AddMonoidAlgebra.single s.val (v s)
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, AddMonoidAlgebra.single_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
          AddMonoidAlgebra.smul_single, smul_eq_mul] }
  have htoPoly_coeff : ∀ (v : S → ℂ) (s : S), (toPoly v).coeff s.val = v s := fun v s => by
    dsimp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk]
    have hcsum : ∀ (U : Finset S) (h : S → LaurPoly r),
        (∑ x ∈ U, h x).coeff s.val = ∑ x ∈ U, (h x).coeff s.val := by
      intro U h
      induction U using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    rw [hcsum]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.sum_eq_single s]
    · simp
    · intro x _ hne; exact if_neg fun h => hne (Subtype.ext h)
    · intro h; exact absurd (Finset.mem_univ s) h
  have htoPoly_coeff_not : ∀ (v : S → ℂ) (m : Fin r → ℤ), m ∉ S → (toPoly v).coeff m = 0 := by
    intro v m hm
    dsimp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk]
    have hcsum : ∀ (U : Finset S) (h : S → LaurPoly r),
        (∑ x ∈ U, h x).coeff m = ∑ x ∈ U, (h x).coeff m := by
      intro U h
      induction U using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    rw [hcsum]
    exact Finset.sum_eq_zero fun x _ => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      exact if_neg fun (h : x.val = m) => hm (h ▸ x.property)
  have htoPoly_of_supp : ∀ f : LaurPoly r, f.coeff.support ⊆ S →
      toPoly (fun s : S => f.coeff s.val) = f := fun f hf => by
    apply AddMonoidAlgebra.coeff_inj.mp
    ext m
    by_cases hm : m ∈ S
    · exact htoPoly_coeff _ ⟨m, hm⟩
    · rw [htoPoly_coeff_not _ m hm]
      symm
      exact Finsupp.notMem_support_iff.mp fun h => hm (hf h)
  let V : Submodule ℂ (S → ℂ) := (𝔭.restrictScalars ℂ).comap toPoly
  -- Step 2: Obtain pivot subset `P ⊆ S` with bijection `V ≃ (P → ℂ)`!
  obtain ⟨P, hP_inj, hP_surj⟩ := exists_pivot_subset S V
  -- For each `μ ∈ P`, let `e μ ∈ V` be the unique pivot basis vector!
  have hex_e : ∀ μ : P, ∃ v : V, ∀ p : P, v.val p.val = if p = μ then 1 else 0 := fun μ => by
    obtain ⟨v, hv⟩ := hP_surj (fun p => if p = μ then 1 else 0)
    exact ⟨v, fun p => congrFun hv p⟩
  choose e he using hex_e
  -- Define `Λ_stab := span_ℤ { μ - ν | μ ∈ P, ν ∈ S, (e μ).val ν ≠ 0 }`!
  let Λ_stab : Submodule ℤ (Fin r → ℤ) :=
    Submodule.span ℤ { m : Fin r → ℤ | ∃ (μ : P) (ν : S), (e μ).val ν ≠ 0 ∧ m = μ.val.val - ν.val }
  -- Step 3: Exact characterization `g ∈ torusStab 𝔭 ↔ ∀ m ∈ Λ_stab, g^m = 1`!
  have hstab_iff : ∀ (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0),
      g ∈ torusStab 𝔭 ↔ ∀ m ∈ Λ_stab, ∏ i : Fin r, (g i) ^ (m i) = 1 := by
    intro g hg
    -- Diagonal action `diag g : (S → ℂ) →ₗ[ℂ] (S → ℂ)` matching `laurTrans g hg`!
    let diag : (S → ℂ) →ₗ[ℂ] (S → ℂ) :=
      { toFun := fun v s => v s * ∏ i : Fin r, (g i) ^ (s.val i)
        map_add' := fun _ _ => by ext s; simp [add_mul]
        map_smul' := fun c v => by ext s; simp [mul_assoc] }
    have hdiag_comm : ∀ v : S → ℂ, toPoly (diag v) = laurTrans g hg (toPoly v) := fun v => by
      apply AddMonoidAlgebra.coeff_inj.mp
      ext m
      rw [laurTrans_apply, laurTransHom_coeff]
      by_cases hm : m ∈ S
      · exact (htoPoly_coeff (diag v) ⟨m, hm⟩).trans
          (by rw [htoPoly_coeff v ⟨m, hm⟩]; rfl)
      · rw [htoPoly_coeff_not _ m hm, htoPoly_coeff_not _ m hm, zero_mul]
    have hdiag_inj : Function.Injective diag := fun v₁ v₂ h => by
      ext s
      have hs := congrFun h s
      have hnz : (∏ i : Fin r, (g i) ^ (s.val i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hg i)
      exact mul_right_cancel₀ hnz hs
    constructor
    · intro hmem
      rw [mem_torusStab_iff hg] at hmem
      -- Show `diag (e μ).val ∈ V` for every `μ : P`!
      have hdiag_V : ∀ μ : P, diag (e μ).val ∈ V := fun μ => by
        change toPoly (diag (e μ).val) ∈ 𝔭
        rw [hdiag_comm, ← hmem]
        exact Ideal.mem_map_of_mem _ (e μ).property
      -- On `P`, `diag (e μ)` equals `(g^μ) • (e μ)`, so by injectivity on `P` they are equal on all `S`!
      have hdiag_eq : ∀ μ : P, diag (e μ).val = (∏ i : Fin r, (g i) ^ (μ.val.val i)) • (e μ).val := fun μ => by
        have h1 : (⟨diag (e μ).val, hdiag_V μ⟩ : V) =
            (∏ i : Fin r, (g i) ^ (μ.val.val i)) • e μ := by
          apply hP_inj
          ext p
          change (e μ).val p.val * (∏ i : Fin r, (g i) ^ (p.val.val i)) =
            (∏ i : Fin r, (g i) ^ (μ.val.val i)) * (e μ).val p.val
          rw [he μ p]
          split_ifs with hp
          · subst hp; ring
          · simp
        exact congrArg Subtype.val h1
      -- Deduce `g^(μ - ν) = 1` on every generator of `Λ_stab`, hence on all of `Λ_stab`!
      intro m hm
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
      · rintro _ ⟨μ, ν, hne, rfl⟩
        have hν := congrFun (hdiag_eq μ) ν
        change (e μ).val ν * (∏ i : Fin r, (g i) ^ (ν.val i)) =
          (∏ i : Fin r, (g i) ^ (μ.val.val i)) * (e μ).val ν at hν
        have hprod_eq : (∏ i : Fin r, (g i) ^ (μ.val.val i)) = ∏ i : Fin r, (g i) ^ (ν.val i) := by
          apply mul_left_cancel₀ hne
          linear_combination hν.symm
        have hdiv : (∏ i : Fin r, (g i) ^ (μ.val.val i - ν.val i)) =
            (∏ i : Fin r, (g i) ^ (μ.val.val i)) * (∏ i : Fin r, (g i) ^ (ν.val i))⁻¹ := by
          rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => by rw [zpow_sub₀ (hg i), div_eq_mul_inv]
        rw [show (∏ i : Fin r, (g i) ^ ((μ.val.val - ν.val) i)) =
          ∏ i : Fin r, (g i) ^ (μ.val.val i - ν.val i) from rfl, hdiv, hprod_eq,
          mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hg i))]
      · simp
      · intro x y _ _ hx hy
        have hmul : (∏ i : Fin r, (g i) ^ ((x + y) i)) =
            (∏ i : Fin r, (g i) ^ (x i)) * (∏ i : Fin r, (g i) ^ (y i)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => zpow_add₀ (hg i) _ _
        rw [hmul, hx, hy, mul_one]
      · intro k x _ hx
        have hpow : (∏ i : Fin r, (g i) ^ ((k • x) i)) = (∏ i : Fin r, (g i) ^ (x i)) ^ k := by
          rw [laur_prod_zpow]
          refine Finset.prod_congr rfl fun i _ => by
            rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]
        rw [hpow, hx, one_zpow]
    · intro hΛ
      rw [mem_torusStab_iff hg]
      -- First prove `diag (e μ) = g^μ • (e μ)` for every `μ : P`, hence `diag(V) ⊆ V` and `diag⁻¹(V) ⊆ V`!
      have hdiag_e : ∀ μ : P, diag (e μ).val = (∏ i : Fin r, (g i) ^ (μ.val.val i)) • (e μ).val := fun μ => by
        ext ν
        change (e μ).val ν * (∏ i : Fin r, (g i) ^ (ν.val i)) =
          (∏ i : Fin r, (g i) ^ (μ.val.val i)) * (e μ).val ν
        by_cases h0 : (e μ).val ν = 0
        · simp [h0]
        · have h1 := hΛ (μ.val.val - ν.val) (Submodule.subset_span ⟨μ, ν, h0, rfl⟩)
          have hdiv : (∏ i : Fin r, (g i) ^ (μ.val.val i)) * (∏ i : Fin r, (g i) ^ (ν.val i))⁻¹ = 1 := by
            rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
            simpa only [Pi.sub_apply, zpow_sub₀ (hg _), div_eq_mul_inv] using h1
          have hprod_eq : (∏ i : Fin r, (g i) ^ (μ.val.val i)) = ∏ i : Fin r, (g i) ^ (ν.val i) := by
            have hnz : (∏ i : Fin r, (g i) ^ (ν.val i)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hg i)
            calc (∏ i : Fin r, (g i) ^ (μ.val.val i))
                = (∏ i : Fin r, (g i) ^ (μ.val.val i)) * (∏ i : Fin r, (g i) ^ (ν.val i))⁻¹ *
                    (∏ i : Fin r, (g i) ^ (ν.val i)) := by rw [mul_assoc, inv_mul_cancel₀ hnz, mul_one]
              _ = ∏ i : Fin r, (g i) ^ (ν.val i) := by rw [hdiv, one_mul]
          rw [hprod_eq, mul_comm]
      have hV_span : ∀ v : V, v = ∑ μ : P, (v.val μ.val) • e μ := fun v => by
        apply hP_inj
        ext p
        change v.val p.val = (∑ μ : P, (v.val μ.val) • e μ).val p.val
        rw [Submodule.coe_sum]
        simp only [Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, he, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hdiag_mem : ∀ v ∈ V, diag v ∈ V := fun v hv => by
        have h1 := congrArg (fun u : V => diag u.val) (hV_span ⟨v, hv⟩)
        dsimp only at h1
        rw [Submodule.coe_sum, map_sum] at h1
        rw [h1]
        refine V.sum_mem fun μ _ => ?_
        rw [SetLike.val_smul, map_smul, hdiag_e μ]
        exact V.smul_mem _ (V.smul_mem _ (e μ).property)
      have hgen_le : Ideal.map (laurTrans g hg).toRingHom 𝔭 ≤ 𝔭 := by
        rw [← hT, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨f, hfT, rfl⟩
        have hsupp : f.coeff.support ⊆ S :=
          Finset.subset_biUnion_of_mem (fun f' : LaurPoly r => f'.coeff.support) hfT
        let v : S → ℂ := fun s => f.coeff s.val
        have hv_mem : v ∈ V := by
          change toPoly v ∈ 𝔭
          rw [htoPoly_of_supp f hsupp, ← hT]
          exact Ideal.subset_span hfT
        rw [SetLike.mem_coe, hT]
        have hcoe : (laurTrans g hg).toRingHom f = laurTrans g hg f := rfl
        rw [hcoe, ← htoPoly_of_supp f hsupp, ← hdiag_comm v]
        exact hdiag_mem v hv_mem
      -- Same for `g⁻¹` (since `(g⁻¹)^m = (g^m)⁻¹ = 1`)!
      have hΛ_inv : ∀ m ∈ Λ_stab, ∏ i : Fin r, ((g i)⁻¹) ^ (m i) = 1 := fun m hm => by
        have h1 : (∏ i : Fin r, ((g i)⁻¹) ^ (m i)) = (∏ i : Fin r, (g i) ^ (m i))⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun i _ => inv_zpow (g i) (m i)
        rw [h1, hΛ m hm, inv_one]
      have hinv_le : Ideal.map (laurTrans (fun i => (g i)⁻¹) (fun i => inv_ne_zero (hg i))).toRingHom 𝔭 ≤ 𝔭 := by
        -- Identical argument using `diag_inv`!
        let diagInv : (S → ℂ) →ₗ[ℂ] (S → ℂ) :=
          { toFun := fun v s => v s * ∏ i : Fin r, ((g i)⁻¹) ^ (s.val i)
            map_add' := fun _ _ => by ext s; simp [add_mul]
            map_smul' := fun c v => by ext s; simp [mul_assoc] }
        have hdiagInv_e : ∀ μ : P, diagInv (e μ).val = (∏ i : Fin r, ((g i)⁻¹) ^ (μ.val.val i)) • (e μ).val := fun μ => by
          ext ν
          change (e μ).val ν * (∏ i : Fin r, ((g i)⁻¹) ^ (ν.val i)) =
            (∏ i : Fin r, ((g i)⁻¹) ^ (μ.val.val i)) * (e μ).val ν
          by_cases h0 : (e μ).val ν = 0
          · simp [h0]
          · have h1 := hΛ_inv (μ.val.val - ν.val) (Submodule.subset_span ⟨μ, ν, h0, rfl⟩)
            have hdiv : (∏ i : Fin r, ((g i)⁻¹) ^ (μ.val.val i)) * (∏ i : Fin r, ((g i)⁻¹) ^ (ν.val i))⁻¹ = 1 := by
              rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
              simpa only [Pi.sub_apply, zpow_sub₀ (inv_ne_zero (hg _)), div_eq_mul_inv] using h1
            have hnz : (∏ i : Fin r, ((g i)⁻¹) ^ (ν.val i)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (inv_ne_zero (hg i))
            have hpeq : (∏ i : Fin r, ((g i)⁻¹) ^ (μ.val.val i)) = ∏ i : Fin r, ((g i)⁻¹) ^ (ν.val i) := by
              calc (∏ i : Fin r, ((g i)⁻¹) ^ (μ.val.val i))
                  = (∏ i : Fin r, ((g i)⁻¹) ^ (μ.val.val i)) * (∏ i : Fin r, ((g i)⁻¹) ^ (ν.val i))⁻¹ *
                      (∏ i : Fin r, ((g i)⁻¹) ^ (ν.val i)) := by rw [mul_assoc, inv_mul_cancel₀ hnz, mul_one]
                _ = ∏ i : Fin r, ((g i)⁻¹) ^ (ν.val i) := by rw [hdiv, one_mul]
            rw [hpeq, mul_comm]
        have hdiagInv_comm : ∀ v : S → ℂ, toPoly (diagInv v) =
            laurTrans (fun i => (g i)⁻¹) (fun i => inv_ne_zero (hg i)) (toPoly v) := fun v => by
          apply AddMonoidAlgebra.coeff_inj.mp
          ext m
          rw [laurTrans_apply, laurTransHom_coeff]
          by_cases hm : m ∈ S
          · exact (htoPoly_coeff (diagInv v) ⟨m, hm⟩).trans
              (by rw [htoPoly_coeff v ⟨m, hm⟩]; rfl)
          · rw [htoPoly_coeff_not _ m hm, htoPoly_coeff_not _ m hm, zero_mul]
        rw [← hT, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨f, hfT, rfl⟩
        have hsupp : f.coeff.support ⊆ S :=
          Finset.subset_biUnion_of_mem (fun f' : LaurPoly r => f'.coeff.support) hfT
        let v : S → ℂ := fun s => f.coeff s.val
        have hv_mem : v ∈ V := by
          change toPoly v ∈ 𝔭
          rw [htoPoly_of_supp f hsupp, ← hT]
          exact Ideal.subset_span hfT
        rw [SetLike.mem_coe, hT]
        have hcoe : (laurTrans (fun i => (g i)⁻¹) (fun i => inv_ne_zero (hg i))).toRingHom f =
            laurTrans (fun i => (g i)⁻¹) (fun i => inv_ne_zero (hg i)) f := rfl
        rw [hcoe, ← htoPoly_of_supp f hsupp, ← hdiagInv_comm v]
        have h1 := congrArg (fun u : V => diagInv u.val) (hV_span ⟨v, hv_mem⟩)
        dsimp only at h1
        rw [Submodule.coe_sum, map_sum] at h1
        change toPoly (diagInv v) ∈ 𝔭
        rw [h1]
        refine V.sum_mem fun μ _ => ?_
        rw [SetLike.val_smul, map_smul, hdiagInv_e μ]
        exact V.smul_mem _ (V.smul_mem _ (e μ).property)
      apply le_antisymm hgen_le
      intro f hf
      have hfinv : (laurTrans g hg).symm f ∈ 𝔭 := by
        have h1 := hinv_le (Ideal.mem_map_of_mem _ hf)
        exact h1
      have := Ideal.mem_map_of_mem (laurTrans g hg).toRingHom hfinv
      simpa using this
  -- Step 4: Define the saturation `Λ_H := { v ∈ ℤ^r | ∃ k : ℤ, k ≠ 0 ∧ k • v ∈ Λ_stab }`!
  let Λ_H : Submodule ℤ (Fin r → ℤ) :=
    { carrier := { v | ∃ k : ℤ, k ≠ 0 ∧ k • v ∈ Λ_stab }
      add_mem' := by
        rintro v₁ v₂ ⟨k₁, hk₁, hv₁⟩ ⟨k₂, hk₂, hv₂⟩
        refine ⟨k₁ * k₂, mul_ne_zero hk₁ hk₂, ?_⟩
        rw [smul_add]
        have h1 : (k₁ * k₂) • v₁ = k₂ • (k₁ • v₁) := by rw [mul_comm, mul_smul]
        have h2 : (k₁ * k₂) • v₂ = k₁ • (k₂ • v₂) := by rw [mul_smul]
        rw [h1, h2]
        exact Λ_stab.add_mem (Λ_stab.smul_mem k₂ hv₁) (Λ_stab.smul_mem k₁ hv₂)
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      smul_mem' := by
        rintro c v ⟨k, hk, hv⟩
        refine ⟨k, hk, ?_⟩
        rw [smul_comm]
        exact Λ_stab.smul_mem c hv }
  have hΛ_H_sat : ∀ (k : ℤ) (v : Fin r → ℤ), k ≠ 0 → k • v ∈ Λ_H → v ∈ Λ_H := by
    rintro k v hk ⟨k', hk', hmem⟩
    exact ⟨k' * k, mul_ne_zero hk' hk, by rwa [mul_smul]⟩
  have hΛ_stab_le : Λ_stab ≤ Λ_H := fun v hv => ⟨1, one_ne_zero, by simpa using hv⟩
  -- Step 5: Show `1 ≤ Module.finrank ℤ Λ_H` (since `𝔭 ≠ ⊥`, some `e μ` has ≥ 2 support points, else `e μ` would be a unit!).
  have hΛ_H_ne_bot : Λ_H ≠ ⊥ := by
    intro hΛ0
    have hstab0 : Λ_stab = ⊥ := eq_bot_iff.mpr (hΛ_stab_le.trans (le_of_eq hΛ0))
    -- Then `P` is nonempty (since `𝔭 ≠ ⊥`, so `T` has a nonzero element, so `V ≠ ⊥`)!
    have hV_ne : V ≠ ⊥ := by
      intro hV0
      apply hbot
      rw [← hT, eq_bot_iff, Ideal.span_le]
      intro f hfT
      have hsupp : f.coeff.support ⊆ S :=
        Finset.subset_biUnion_of_mem (fun f' : LaurPoly r => f'.coeff.support) hfT
      have hv_mem : (fun s : S => f.coeff s.val) ∈ V := by
        change toPoly _ ∈ 𝔭
        rw [htoPoly_of_supp f hsupp, ← hT]; exact Ideal.subset_span hfT
      rw [hV0, Submodule.mem_bot] at hv_mem
      have hf0 : f = 0 := by rw [← htoPoly_of_supp f hsupp, hv_mem, map_zero]
      simp [hf0]
    have hP_ne : P.Nonempty := by
      by_contra hP0
      rw [Finset.not_nonempty_iff_eq_empty] at hP0
      obtain ⟨v, hv, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
      have : (⟨v, hv⟩ : V) = 0 := hP_inj (funext fun p => by simp [hP0] at p; exact p.property.elim)
      exact hv_ne (congrArg Subtype.val this)
    obtain ⟨μ, hμ⟩ := hP_ne
    -- Every `ν ≠ μ.val` has `(e ⟨μ, hμ⟩).val ν = 0`, so `toPoly (e ⟨μ, hμ⟩).val = single μ.val 1` (a unit in `𝔭`)!
    have he_unit : toPoly (e ⟨μ, hμ⟩).val = AddMonoidAlgebra.single μ.val (1 : ℂ) := by
      apply AddMonoidAlgebra.coeff_inj.mp
      ext m
      by_cases hm : m ∈ S
      · rw [htoPoly_coeff _ ⟨m, hm⟩, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hmeq : μ.val = m
        · subst hmeq
          have h1 := he ⟨μ, hμ⟩ ⟨μ, hμ⟩
          simpa using h1
        · rw [if_neg hmeq]
          by_contra hne0
          have hmem_stab : μ.val - m ∈ Λ_stab :=
            Submodule.subset_span ⟨⟨μ, hμ⟩, ⟨m, hm⟩, hne0, rfl⟩
          rw [hstab0, Submodule.mem_bot, sub_eq_zero] at hmem_stab
          exact hmeq hmem_stab
      · rw [htoPoly_coeff_not _ m hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        exact (if_neg fun (h : μ.val = m) => hm (h ▸ μ.property)).symm
    have hu : IsUnit (AddMonoidAlgebra.single μ.val (1 : ℂ) : LaurPoly r) := by
      refine ⟨⟨AddMonoidAlgebra.single μ.val 1, AddMonoidAlgebra.single (-μ.val) 1, ?_, ?_⟩, rfl⟩
      · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, ← AddMonoidAlgebra.one_def]
      · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, ← AddMonoidAlgebra.one_def]
    exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 (he_unit ▸ (e ⟨μ, hμ⟩).property) hu)
  have hfinrank_pos : 1 ≤ Module.finrank ℤ Λ_H := by
    haveI : Module.Free ℤ Λ_H := inferInstance
    haveI : Module.Finite ℤ Λ_H := inferInstance
    by_contra h0
    have hz : Module.finrank ℤ Λ_H = 0 := by omega
    haveI : Subsingleton Λ_H := Module.finrank_zero_iff.mp hz
    apply hΛ_H_ne_bot
    rw [eq_bot_iff]
    intro v hv
    exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : Λ_H) 0)
  -- Step 6: Find `N₀ ≥ 1` with `N₀ • Λ_H ≤ Λ_stab`, then enumerate the finitely many coset reps `F`!
  obtain ⟨j, hj, U, hU, hΛ_H_span⟩ := exists_unimodular_basis_of_saturated Λ_H hΛ_H_sat
  have hex_k : ∀ a : Fin j, ∃ k : ℤ, k ≠ 0 ∧ k • U (Fin.castLE hj a) ∈ Λ_stab := fun a => by
    have hmem : U (Fin.castLE hj a) ∈ Λ_H := by rw [hΛ_H_span]; exact Submodule.subset_span ⟨a, rfl⟩
    exact hmem
  choose ka hka_ne hka_mem using hex_k
  let N₀ : ℕ := ∏ a : Fin j, (ka a).natAbs
  have hN₀_pos : 1 ≤ N₀ := by
    have hpos : 0 < N₀ := Finset.prod_pos fun a _ => Int.natAbs_pos.mpr (hka_ne a)
    omega
  have hN₀_mem : ∀ m ∈ Λ_H, (N₀ : ℤ) • m ∈ Λ_stab := by
    intro m hm
    rw [hΛ_H_span] at hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨a, rfl⟩
      have hdvd : (ka a).natAbs ∣ N₀ := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
      obtain ⟨q, hq⟩ := hdvd
      have hdvd_z : ka a ∣ (N₀ : ℤ) := by
        have h1 : (ka a : ℤ) ∣ ((ka a).natAbs : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
        have h2 : ((ka a).natAbs : ℤ) ∣ (N₀ : ℤ) := Int.ofNat_dvd.mpr ⟨q, hq⟩
        exact h1.trans h2
      obtain ⟨c, hc⟩ := hdvd_z
      rw [hc, mul_comm, mul_smul]
      exact Λ_stab.smul_mem c (hka_mem a)
    · simp
    · intro x y _ _ hx hy; rw [smul_add]; exact Λ_stab.add_mem hx hy
    · intro c x _ hx; rw [smul_comm]; exact Λ_stab.smul_mem c hx
  -- Build the finite set `F` of all `N₀`-th root coset reps: `ζ_t` has `(ζ_t)^(U_a) = exp(2πi t_a / N₀)`!
  let toRep (t : Fin j → Fin N₀) : Fin r → ℂ :=
    let w : Fin r → ℂ := fun k => if h : k.val < j then
      Complex.exp (2 * Real.pi * Complex.I * ((t ⟨k.val, h⟩).val : ℂ) / (N₀ : ℂ)) else 1
    fun i => ∏ k : Fin r, (w k) ^ (U⁻¹ i k)
  let F : Finset (Fin r → ℂ) := Finset.univ.image toRep
  have hF_nz : ∀ ζ ∈ F, ∀ i, ζ i ≠ 0 := by
    intro ζ hζ i
    rcases Finset.mem_image.mp hζ with ⟨t, _, rfl⟩
    refine Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ ?_
    dsimp only
    split_ifs
    · exact Complex.exp_ne_zero _
    · exact one_ne_zero
  -- Verify `(toRep t)^(U_a) = exp(2πi (t a) / N₀)`!
  have htoRep_eval : ∀ (t : Fin j → Fin N₀) (a : Fin j),
      (∏ i : Fin r, (toRep t i) ^ (U (Fin.castLE hj a) i)) =
        Complex.exp (2 * Real.pi * Complex.I * ((t a).val : ℂ) / (N₀ : ℂ)) := by
    intro t a
    let w : Fin r → ℂ := fun k => if h : k.val < j then
      Complex.exp (2 * Real.pi * Complex.I * ((t ⟨k.val, h⟩).val : ℂ) / (N₀ : ℂ)) else 1
    have hw_nz : ∀ k, w k ≠ 0 := fun k => by
      dsimp only [w]; split_ifs
      · exact Complex.exp_ne_zero _
      · exact one_ne_zero
    have hstep1 : ∀ i : Fin r, (toRep t i) ^ (U (Fin.castLE hj a) i) =
        ∏ k : Fin r, (w k) ^ (U (Fin.castLE hj a) i * U⁻¹ i k) := fun i => by
      change (∏ k : Fin r, (w k) ^ (U⁻¹ i k)) ^ (U (Fin.castLE hj a) i) = _
      rw [laur_prod_zpow]
      refine Finset.prod_congr rfl fun k _ => by rw [← zpow_mul, mul_comm]
    simp_rw [hstep1]
    rw [Finset.prod_comm]
    have hstep2 : ∀ k : Fin r, (∏ i : Fin r, (w k) ^ (U (Fin.castLE hj a) i * U⁻¹ i k)) =
        (w k) ^ ((U * U⁻¹) (Fin.castLE hj a) k) := fun k =>
      (laur_zpow_sum (hw_nz k) Finset.univ (fun i => U (Fin.castLE hj a) i * U⁻¹ i k)).symm
    simp_rw [hstep2, Matrix.mul_nonsing_inv U hU, Matrix.one_apply]
    rw [Finset.prod_eq_single (Fin.castLE hj a)]
    · rw [if_pos rfl, zpow_one]
      change (if h : a.val < j then Complex.exp (2 * Real.pi * Complex.I * ((t ⟨a.val, h⟩).val : ℂ) / (N₀ : ℂ)) else 1) = _
      rw [dif_pos a.isLt]
    · intro k _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Λ_H, F, hΛ_H_sat, hfinrank_pos, hF_nz, ?_, ?_, ?_⟩
  · -- `H ⊆ torusStab 𝔭`!
    intro g hg hH
    exact (hstab_iff g hg).mpr fun m hm => hH m (hΛ_stab_le hm)
  · -- `g ∈ torusStab 𝔭 → ∃ ζ ∈ F, ∀ m ∈ Λ_H, g^m = ζ^m`!
    intro g hg hstab
    have hΛ := (hstab_iff g hg).mp hstab
    -- For each `a : Fin j`, `(g^(U_a))^N₀ = 1`, so `g^(U_a) = exp(2πi t_a / N₀)` for some `t_a : Fin N₀`!
    have hex_t : ∀ a : Fin j, ∃ t : Fin N₀,
        (∏ i : Fin r, (g i) ^ (U (Fin.castLE hj a) i)) =
          Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (N₀ : ℂ)) := fun a => by
      have hU_mem : U (Fin.castLE hj a) ∈ Λ_H := by
        rw [hΛ_H_span]; exact Submodule.subset_span ⟨a, rfl⟩
      have hN1 := hΛ ((N₀ : ℤ) • U (Fin.castLE hj a)) (hN₀_mem _ hU_mem)
      set z : ℂ := ∏ i : Fin r, (g i) ^ (U (Fin.castLE hj a) i)
      have hz_pow : z ^ N₀ = 1 := by
        have h1 : (∏ i : Fin r, (g i) ^ (((N₀ : ℤ) • U (Fin.castLE hj a)) i)) = z ^ (N₀ : ℤ) := by
          change (∏ i : Fin r, (g i) ^ ((N₀ : ℤ) * U (Fin.castLE hj a) i)) =
            (∏ i : Fin r, (g i) ^ (U (Fin.castLE hj a) i)) ^ (N₀ : ℤ)
          rw [laur_prod_zpow]
          refine Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul]
        rw [h1, zpow_natCast] at hN1
        exact hN1
      have hz_ne : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hg i)
      have hexp : Complex.exp ((N₀ : ℂ) * Complex.log z) = 1 := by
        rw [Complex.exp_natCast_mul, Complex.exp_log hz_ne, hz_pow]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
      let rem : ℕ := (k % (N₀ : ℤ)).toNat
      have hN₀_z : (0 : ℤ) < (N₀ : ℤ) := by omega
      have hrem_lt : rem < N₀ := by
        have h1 := Int.emod_nonneg k (ne_of_gt hN₀_z)
        have h2 := Int.emod_lt_of_pos k hN₀_z
        omega
      refine ⟨⟨rem, hrem_lt⟩, ?_⟩
      have hlog : Complex.log z = 2 * Real.pi * Complex.I * (k : ℂ) / (N₀ : ℂ) := by
        have hN₀_c : (N₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        apply mul_left_cancel₀ hN₀_c
        rw [mul_div_cancel₀ _ hN₀_c]
        linear_combination hk
      rw [← Complex.exp_log hz_ne, hlog]
      have hdiv_eq : (k : ℤ) = (N₀ : ℤ) * (k / (N₀ : ℤ)) + (rem : ℤ) := by
        have h1 := Int.emod_nonneg k (ne_of_gt hN₀_z)
        have h2 := Int.mul_ediv_add_emod k (N₀ : ℤ)
        dsimp only [rem]; omega
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) / (N₀ : ℂ) =
          2 * Real.pi * Complex.I * (rem : ℂ) / (N₀ : ℂ) +
          ((k / (N₀ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hN₀_c : (N₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk_c : (k : ℂ) = (N₀ : ℂ) * ((k / (N₀ : ℤ) : ℤ) : ℂ) + (rem : ℂ) := by
          exact_mod_cast hdiv_eq
        rw [hk_c]
        field_simp [hN₀_c]
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    choose t ht using hex_t
    refine ⟨toRep t, Finset.mem_image_of_mem toRep (Finset.mem_univ t), ?_⟩
    intro m hm
    rw [hΛ_H_span] at hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨a, rfl⟩
      rw [ht a, htoRep_eval t a]
    · simp
    · intro x y _ _ hx hy
      have h1 : (∏ i : Fin r, (g i) ^ ((x + y) i)) =
          (∏ i : Fin r, (g i) ^ (x i)) * (∏ i : Fin r, (g i) ^ (y i)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hg i) _ _
      have h2 : (∏ i : Fin r, (toRep t i) ^ ((x + y) i)) =
          (∏ i : Fin r, (toRep t i) ^ (x i)) * (∏ i : Fin r, (toRep t i) ^ (y i)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hF_nz _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) i) _ _
      rw [h1, h2, hx, hy]
    · intro k x _ hx
      have h1 : (∏ i : Fin r, (g i) ^ ((k • x) i)) = (∏ i : Fin r, (g i) ^ (x i)) ^ k := by
        rw [laur_prod_zpow]
        exact Finset.prod_congr rfl fun i _ => by
          rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]
      have h2 : (∏ i : Fin r, (toRep t i) ^ ((k • x) i)) = (∏ i : Fin r, (toRep t i) ^ (x i)) ^ k := by
        rw [laur_prod_zpow]
        exact Finset.prod_congr rfl fun i _ => by
          rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]
      rw [h1, h2, hx]
  · -- `∀ x₀ ∈ Z(𝔭), 𝔭 ≤ cosetIdeal Λ_H x₀ hx₀`!
    intro x₀ hx₀ hx₀_van f hf
    haveI : (cosetIdeal Λ_H x₀ hx₀).IsPrime := cosetIdeal_isPrime Λ_H hΛ_H_sat x₀ hx₀
    rw [torus_nullstellensatz (cosetIdeal Λ_H x₀ hx₀) f]
    intro x hx hcoset_van
    -- `g := x * x₀⁻¹` satisfies `g^m = 1` for all `m ∈ Λ_H`, so `g ∈ torusStab 𝔭`, hence `laurTrans g f ∈ 𝔭`, hence `f(x) = (laurTrans g f)(x₀) = 0`!
    let g : Fin r → ℂ := fun i => x i * (x₀ i)⁻¹
    have hg : ∀ i, g i ≠ 0 := fun i => mul_ne_zero (hx i) (inv_ne_zero (hx₀ i))
    have hg_H : ∀ m ∈ Λ_H, ∏ i : Fin r, (g i) ^ (m i) = 1 := fun m hm => by
      have hgen0 := hcoset_van _ (Ideal.subset_span ⟨m, hm, rfl⟩)
      rw [map_sub, laurEval_single, laurEval_single, one_mul, sub_eq_zero] at hgen0
      have h0 : (∏ i : Fin r, (x i) ^ ((0 : Fin r → ℤ) i)) = 1 := by simp
      rw [h0, mul_one] at hgen0
      have hdiv : (∏ i : Fin r, (g i) ^ (m i)) =
          (∏ i : Fin r, (x i) ^ (m i)) * (∏ i : Fin r, (x₀ i) ^ (m i))⁻¹ := by
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by dsimp only [g]; rw [mul_zpow, inv_zpow]
      rw [hdiv, hgen0, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx₀ i))]
    have hg_stab : g ∈ torusStab 𝔭 := (hstab_iff g hg).mpr fun m hm => hg_H m (hΛ_stab_le hm)
    have hf_trans : laurTrans g hg f ∈ 𝔭 := by
      rw [← (mem_torusStab_iff hg).mp hg_stab]
      exact Ideal.mem_map_of_mem _ hf
    have h0 := hx₀_van _ hf_trans
    rw [laurEval_laurTrans] at h0
    have hgx : (fun i => g i * x₀ i) = x := funext fun i => by
      dsimp only [g]; rw [mul_assoc, inv_mul_cancel₀ (hx₀ i), mul_one]
    simpa only [hgx] using h0

end RREFStabilizer

/-! ## Section 4: Philippon 안정화군 절단 및 `j`개 로랑 다항식 추출 (`PhilipponStabilizerDescent`) -/

section PhilipponStabilizerDescent

lemma laur_isPrime_finiteHeight {r : ℕ} (𝔭 : Ideal (LaurPoly r)) [𝔭.IsPrime] :
    𝔭.FiniteHeight := by
  have hle : (𝔭.height : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) :=
    (Ideal.height_le_ringKrullDim_of_isPrime (I := 𝔭)).trans (ringKrullDim_laurPoly_le r)
  rw [Ideal.finiteHeight_iff]
  right
  intro htop
  rw [htop] at hle
  exact absurd (WithBot.coe_le_coe.mp hle) (by simp)

lemma laur_eq_of_le_of_height_le {r : ℕ} {I J : Ideal (LaurPoly r)} [I.IsPrime]
    (h : I ≤ J) (hht : J.height ≤ I.height) : I = J := by
  haveI : I.FiniteHeight := laur_isPrime_finiteHeight I
  exact eq_of_le_of_not_lt h fun hlt => not_le.mpr (Ideal.height_strict_mono_of_isPrime hlt) hht

lemma map_laurTrans_congr {r : ℕ} {g₁ g₂ : Fin r → ℂ} (hg₁ : ∀ i, g₁ i ≠ 0) (hg₂ : ∀ i, g₂ i ≠ 0)
    (h : ∀ i, g₁ i = g₂ i) (I : Ideal (LaurPoly r)) :
    Ideal.map (laurTrans g₁ hg₁).toRingHom I = Ideal.map (laurTrans g₂ hg₂).toRingHom I := by
  have hhom : (laurTrans g₁ hg₁).toRingHom = (laurTrans g₂ hg₂).toRingHom :=
    RingHom.ext fun f => laurTransHom_congr hg₁ hg₂ h f
  rw [hhom]

lemma map_laurTrans_comp {r : ℕ} (g₁ g₂ : Fin r → ℂ) (hg₁ : ∀ i, g₁ i ≠ 0) (hg₂ : ∀ i, g₂ i ≠ 0)
    (I : Ideal (LaurPoly r)) :
    Ideal.map (laurTrans g₁ hg₁).toRingHom (Ideal.map (laurTrans g₂ hg₂).toRingHom I) =
      Ideal.map (laurTrans (fun i => g₁ i * g₂ i) (fun i => mul_ne_zero (hg₁ i) (hg₂ i))).toRingHom I := by
  rw [Ideal.map_map]
  have hhom : (laurTrans g₁ hg₁).toRingHom.comp (laurTrans g₂ hg₂).toRingHom =
      (laurTrans (fun i => g₁ i * g₂ i) (fun i => mul_ne_zero (hg₁ i) (hg₂ i))).toRingHom :=
    RingHom.ext fun f => laurTransHom_comp g₁ g₂ hg₁ hg₂ f
  rw [hhom]

lemma map_laurTrans_comm {r : ℕ} (g₁ g₂ : Fin r → ℂ) (hg₁ : ∀ i, g₁ i ≠ 0) (hg₂ : ∀ i, g₂ i ≠ 0)
    (I : Ideal (LaurPoly r)) :
    Ideal.map (laurTrans g₁ hg₁).toRingHom (Ideal.map (laurTrans g₂ hg₂).toRingHom I) =
      Ideal.map (laurTrans g₂ hg₂).toRingHom (Ideal.map (laurTrans g₁ hg₁).toRingHom I) := by
  rw [map_laurTrans_comp, map_laurTrans_comp]
  exact map_laurTrans_congr _ _ (fun i => mul_comm (g₁ i) (g₂ i)) I

lemma cosetIdeal_congr {r : ℕ} (Λ : Submodule ℤ (Fin r → ℤ))
    {x₁ x₂ : Fin r → ℂ} (hx₁ : ∀ i, x₁ i ≠ 0) (hx₂ : ∀ i, x₂ i ≠ 0)
    (h : ∀ i, x₁ i = x₂ i) :
    cosetIdeal Λ x₁ hx₁ = cosetIdeal Λ x₂ hx₂ := by
  have heq : x₁ = x₂ := funext h
  subst heq; rfl

lemma laurTrans_symm_eq {r : ℕ} (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0) :
    (laurTrans g hg).symm = laurTrans (fun i => (g i)⁻¹) (fun i => inv_ne_zero (hg i)) :=
  AlgEquiv.ext fun _ => rfl

/-- 유한 생성 부분공간 `W ≤ (Fin r → ℂ)`의 기저 방향 미분이 모두 이데알 `I`에 속하면,
`W`의 임의의 방향 리스트에 대한 반복 오일러 미분도 `I`에 속한다. -/
lemma laurListDeriv_mem_of_basis {r M d : ℕ} (W : Submodule ℂ (Fin r → ℂ))
    (b : Module.Basis (Fin d) ℂ W) (I : Ideal (LaurPoly r)) (f : LaurPoly r)
    (hbasis : ∀ vs : List (Fin r → ℂ), vs.length < M →
      (∀ v ∈ vs, ∃ a : Fin d, v = (b a : Fin r → ℂ)) → laurListDeriv vs f ∈ I) :
    ∀ vs : List (Fin r → ℂ), vs.length < M →
      (∀ v ∈ vs, v ∈ W) → laurListDeriv vs f ∈ I := by
  intro vs
  induction vs generalizing f M with
  | nil =>
    intro hlen _
    exact hbasis [] hlen (fun _ h => by cases h)
  | cons v rest ih =>
    intro hlen hmem
    have hvW : v ∈ W := hmem v (List.mem_cons_self ..)
    have hv_sum : v = ∑ a : Fin d, b.repr ⟨v, hvW⟩ a • (b a : Fin r → ℂ) := by
      have := congrArg (Subtype.val : W → Fin r → ℂ) (b.sum_repr ⟨v, hvW⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using this
    have hdir_sum : laurDirDeriv v f =
        ∑ a : Fin d, b.repr ⟨v, hvW⟩ a • laurDirDeriv (b a : Fin r → ℂ) f := by
      conv_lhs => rw [hv_sum]
      have hlin : ∀ (s : Finset (Fin d)) (c : Fin d → ℂ) (u : Fin d → (Fin r → ℂ)),
          laurDirDeriv (∑ a ∈ s, c a • u a) f = ∑ a ∈ s, c a • laurDirDeriv (u a) f := by
        intro s c u
        induction s using Finset.induction_on with
        | empty =>
          apply AddMonoidAlgebra.coeff_inj.mp; ext m
          rw [laurDirDeriv_coeff]; simp
        | insert a t ha ihs =>
          rw [Finset.sum_insert ha, laurDirDeriv_add_vec, laurDirDeriv_smul_vec, ihs,
            Finset.sum_insert ha]
      exact hlin Finset.univ _ _
    rw [laurListDeriv_cons, hdir_sum, laurListDeriv_sum]
    refine Ideal.sum_mem _ fun a _ => ?_
    rw [laurListDeriv_smul, Algebra.smul_def]
    refine Ideal.mul_mem_left _ _ ?_
    have hlen' : rest.length < M - 1 := by simp at hlen; omega
    refine ih (M := M - 1) (laurDirDeriv (b a : Fin r → ℂ) f) ?_ hlen'
      (fun w hw => hmem w (List.mem_cons_of_mem v hw))
    intro ws hws_len hws_b
    have hlen_tot : ((b a : Fin r → ℂ) :: ws).length < M := by simp; omega
    exact hbasis ((b a : Fin r → ℂ) :: ws) hlen_tot (fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨a, rfl⟩
      · exact hws_b w hw')

/-- **핵심 보조정리 39C2.2 (일반 안정화군 절단 — `generic_stabilizer_cut`)**:
비영 소이데알 `𝔭 ⊂ LaurPoly r`, 그 포화 안정화 격자 `Λ_H` (`rank = j`)와 유한 연결성분 대표원 `F`,
토러스 점 `x₀ ∈ Z(𝔭)` 및 회피 다항식 `F_avoid ∉ 𝔭` (`F_avoid(x₀) ≠ 0`)가 주어지면,
유한 개의 평행이동 `h_0, …, h_m ∈ (ℂ×)^r` (`h_t = x₀ * y_t⁻¹`, `y_t ∈ Z(𝔭)`, `F_avoid(y_t) ≠ 0`, `h_0 = 1`)이 존재하여
`cosetIdeal Λ_H x₀ hx₀`가 `⨆ t, Ideal.map (laurTrans h_t⁻¹) 𝔭`의 **극소 소이데알**이 된다! -/
theorem generic_stabilizer_cut {r : ℕ} (𝔭 : Ideal (LaurPoly r)) [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥)
    (Λ_H : Submodule ℤ (Fin r → ℤ)) (F : Finset (Fin r → ℂ))
    (hsat : ∀ (k : ℤ) (v : Fin r → ℤ), k ≠ 0 → k • v ∈ Λ_H → v ∈ Λ_H)
    (hF_nz : ∀ ζ ∈ F, ∀ i, ζ i ≠ 0)
    (hH_sub : ∀ (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0),
      (∀ m ∈ Λ_H, ∏ i : Fin r, (g i) ^ (m i) = 1) → g ∈ torusStab 𝔭)
    (hStab_F : ∀ (g : Fin r → ℂ) (hg : ∀ i, g i ≠ 0),
      g ∈ torusStab 𝔭 → ∃ ζ ∈ F, ∀ m ∈ Λ_H,
        ∏ i : Fin r, (g i) ^ (m i) = ∏ i : Fin r, (ζ i) ^ (m i))
    (h𝔭_le_coset : ∀ (y : Fin r → ℂ) (hy : ∀ i, y i ≠ 0),
      (∀ f ∈ 𝔭, laurEval y hy f = 0) → 𝔭 ≤ cosetIdeal Λ_H y hy)
    (x₀ : Fin r → ℂ) (hx₀ : ∀ i, x₀ i ≠ 0)
    (hx₀_van : ∀ f ∈ 𝔭, laurEval x₀ hx₀ f = 0)
    (F_avoid : LaurPoly r) (hF_not : F_avoid ∉ 𝔭) (hF_x₀ : laurEval x₀ hx₀ F_avoid ≠ 0) :
    ∃ (m : ℕ) (y : Fin (m + 1) → (Fin r → ℂ)) (hy : ∀ t i, y t i ≠ 0),
      y 0 = x₀ ∧
      (∀ t, (∀ f ∈ 𝔭, laurEval (y t) (hy t) f = 0) ∧ laurEval (y t) (hy t) F_avoid ≠ 0) ∧
      cosetIdeal Λ_H x₀ hx₀ ∈
        (⨆ t : Fin (m + 1), Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭).minimalPrimes := by
  classical
  let 𝔮₀ : Ideal (LaurPoly r) := cosetIdeal Λ_H x₀ hx₀
  have h𝔮₀_prime : 𝔮₀.IsPrime := cosetIdeal_isPrime Λ_H hsat x₀ hx₀
  let j : ℕ := Module.finrank ℤ Λ_H
  have h𝔮₀_ht : 𝔮₀.height = (j : ℕ∞) := cosetIdeal_height Λ_H hsat x₀ hx₀
  have h𝔭_finht : 𝔭.FiniteHeight := laur_isPrime_finiteHeight 𝔭
  -- Helper: any `y ∈ Z(𝔭)` gives `Ideal.map (laurTrans (y * x₀⁻¹)) 𝔭 ≤ 𝔮₀`!
  have hmap_le_q0 : ∀ (y : Fin r → ℂ) (hy : ∀ i, y i ≠ 0),
      (∀ f ∈ 𝔭, laurEval y hy f = 0) →
      Ideal.map (laurTrans (fun i => y i * (x₀ i)⁻¹)
        (fun i => mul_ne_zero (hy i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭 ≤ 𝔮₀ := by
    intro y hy hy_van
    have h1 : 𝔭 ≤ cosetIdeal Λ_H y hy := h𝔭_le_coset y hy hy_van
    have h2 := Ideal.map_mono (f := (laurTrans (fun i => y i * (x₀ i)⁻¹)
      (fun i => mul_ne_zero (hy i) (inv_ne_zero (hx₀ i)))).toRingHom) h1
    rw [map_laurTrans_cosetIdeal] at h2
    have hcoset_eq : cosetIdeal Λ_H (fun i => (y i * (x₀ i)⁻¹)⁻¹ * y i)
        (fun i => mul_ne_zero (inv_ne_zero (mul_ne_zero (hy i) (inv_ne_zero (hx₀ i)))) (hy i)) = 𝔮₀ :=
      cosetIdeal_congr Λ_H _ hx₀ fun i => by
        rw [mul_inv, inv_inv, mul_comm (y i)⁻¹, mul_assoc, inv_mul_cancel₀ (hy i), mul_one]
    rwa [hcoset_eq] at h2
  -- Induct on `k ≤ j`: build `y : Fin (m + 1) → (Fin r → ℂ)` so that every minimal prime `𝔴 < 𝔮₀` has `k ≤ 𝔴.height`!
  have hind : ∀ k : ℕ, ∃ (m : ℕ) (y : Fin (m + 1) → (Fin r → ℂ)) (hy : ∀ t i, y t i ≠ 0),
      y 0 = x₀ ∧
      (∀ t, (∀ f ∈ 𝔭, laurEval (y t) (hy t) f = 0) ∧ laurEval (y t) (hy t) F_avoid ≠ 0) ∧
      ∀ 𝔴 ∈ (⨆ t : Fin (m + 1), Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭).minimalPrimes,
        𝔴 < 𝔮₀ → (k : ℕ∞) ≤ 𝔴.height := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, fun _ => x₀, fun _ => hx₀, rfl, fun _ => ⟨hx₀_van, hF_x₀⟩, fun _ _ _ => by simp⟩
    | succ k ih =>
      obtain ⟨m, y, hy, hy0, hy_prop, hmin_ht⟩ := ih
      let L : Ideal (LaurPoly r) :=
        ⨆ t : Fin (m + 1), Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭
      have hL_fin : L.minimalPrimes.Finite := L.finite_minimalPrimes_of_isNoetherianRing
      let Bad : Finset (Ideal (LaurPoly r)) := hL_fin.toFinset.filter (fun 𝔴 => 𝔴 < 𝔮₀)
      -- For every `𝔴 ∈ Bad`, find `z ∈ Z(𝔴)` with `g₀ := z * x₀⁻¹ ∉ torusStab 𝔭`, and `f_w ∈ 𝔭` with `laurTrans g₀ f_w ∉ 𝔭`!
      have hex_avoid : ∀ 𝔴 ∈ Bad, ∃ f : LaurPoly r, f ∈ 𝔭 ∧
          ∃ (z : Fin r → ℂ) (hz : ∀ i, z i ≠ 0),
            (∀ g ∈ 𝔴, laurEval z hz g = 0) ∧
            laurTrans (fun i => z i * (x₀ i)⁻¹)
              (fun i => mul_ne_zero (hz i) (inv_ne_zero (hx₀ i))) f ∉ 𝔭 := by
        intro 𝔴 h𝔴
        have h𝔴_mem : 𝔴 ∈ L.minimalPrimes := (Set.Finite.mem_toFinset hL_fin).mp (Finset.mem_filter.mp h𝔴).1
        have h𝔴_lt : 𝔴 < 𝔮₀ := (Finset.mem_filter.mp h𝔴).2
        have h𝔴_prime : 𝔴.IsPrime := h𝔴_mem.1.1
        -- Claim: ∃ z ∈ Z(𝔴) with z * x₀⁻¹ ∉ torusStab 𝔭!
        obtain ⟨z, hz, hz_van, hz_nstab⟩ :
            ∃ (z : Fin r → ℂ) (hz : ∀ i, z i ≠ 0),
              (∀ g ∈ 𝔴, laurEval z hz g = 0) ∧
              (fun i => z i * (x₀ i)⁻¹) ∉ torusStab 𝔭 := by
          by_contra hall
          push Not at hall
          -- Every `z ∈ Z(𝔴)` lies in some coset `ζ * x₀ * H` (`ζ ∈ F`)!
          have hnot_le : ∀ ζ, ∀ hζ : ζ ∈ F, ¬ cosetIdeal Λ_H (fun i => ζ i * x₀ i)
              (fun i => mul_ne_zero (hF_nz ζ hζ i) (hx₀ i)) ≤ 𝔴 := by
            intro ζ hζ hle
            let Iζ := cosetIdeal Λ_H (fun i => ζ i * x₀ i) (fun i => mul_ne_zero (hF_nz ζ hζ i) (hx₀ i))
            haveI : Iζ.IsPrime := cosetIdeal_isPrime Λ_H hsat _ _
            haveI : Iζ.FiniteHeight := laur_isPrime_finiteHeight Iζ
            have hIζ_ht : Iζ.height = (j : ℕ∞) := cosetIdeal_height Λ_H hsat _ _
            have hIζ_le_q0 : Iζ ≤ 𝔮₀ := hle.trans h𝔴_lt.le
            have heq : Iζ = 𝔮₀ := laur_eq_of_le_of_height_le hIζ_le_q0 (by rw [h𝔮₀_ht, hIζ_ht])
            exact h𝔴_lt.not_ge (heq ▸ hle)
          -- Pick `p_ζ ∈ I_ζ \ 𝔴` for each `ζ ∈ F`; then `∏ p_ζ ∉ 𝔴` (by primality), yet vanishes on all `z ∈ Z(𝔴)`!
          have hex_p : ∀ ζ : F, ∃ p : LaurPoly r,
              p ∈ cosetIdeal Λ_H (fun i => ζ.val i * x₀ i)
                (fun i => mul_ne_zero (hF_nz ζ.val ζ.property i) (hx₀ i)) ∧ p ∉ 𝔴 := fun ζ => by
            by_contra hnone; push Not at hnone
            exact hnot_le ζ.val ζ.property hnone
          choose p hp_mem hp_not using hex_p
          let prodP : LaurPoly r := ∏ ζ : F, p ζ
          have hprod_not : prodP ∉ 𝔴 := by
            intro hmem
            have hex : ∃ ζ ∈ (Finset.univ : Finset F), p ζ ∈ 𝔴 :=
              (h𝔴_prime.prod_mem_iff).mp hmem
            obtain ⟨ζ, _, hζ⟩ := hex
            exact hp_not ζ hζ
          have hprod_in : prodP ∈ 𝔴 := by
            rw [torus_nullstellensatz 𝔴 prodP]
            intro z hz hz_van
            have hstab := hall z hz hz_van
            obtain ⟨ζ, hζF, hζ_eq⟩ := hStab_F (fun i => z i * (x₀ i)⁻¹)
              (fun i => mul_ne_zero (hz i) (inv_ne_zero (hx₀ i))) hstab
            rw [map_prod]
            refine Finset.prod_eq_zero (Finset.mem_univ (⟨ζ, hζF⟩ : F)) ?_
            -- Show every element of `cosetIdeal Λ_H (ζ * x₀)` vanishes at `z`!
            have hvan_Iζ : ∀ g ∈ cosetIdeal Λ_H (fun i => ζ i * x₀ i)
                (fun i => mul_ne_zero (hF_nz ζ hζF i) (hx₀ i)), laurEval z hz g = 0 := by
              intro g hg
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
              · rintro _ ⟨m, hm, rfl⟩
                rw [map_sub, laurEval_single, laurEval_single, one_mul, sub_eq_zero]
                have h0 : (∏ i : Fin r, (z i) ^ ((0 : Fin r → ℤ) i)) = 1 := by simp
                rw [h0, mul_one]
                have hm_eq := hζ_eq m hm
                have hprod1 : (∏ i : Fin r, (z i * (x₀ i)⁻¹) ^ (m i)) =
                    (∏ i : Fin r, (z i) ^ (m i)) * (∏ i : Fin r, (x₀ i) ^ (m i))⁻¹ := by
                  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun i _ => by rw [mul_zpow, inv_zpow]
                have hprod2 : (∏ i : Fin r, (ζ i * x₀ i) ^ (m i)) =
                    (∏ i : Fin r, (ζ i) ^ (m i)) * (∏ i : Fin r, (x₀ i) ^ (m i)) := by
                  rw [← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun i _ => mul_zpow _ _ _
                have hx0_ne : (∏ i : Fin r, (x₀ i) ^ (m i)) ≠ 0 :=
                  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx₀ i)
                rw [hprod2, ← hm_eq, hprod1, mul_assoc, inv_mul_cancel₀ hx0_ne, mul_one]
              · exact map_zero _
              · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
              · intro a b _ hb; change laurEval z hz (a * b) = 0; rw [map_mul, hb, mul_zero]
            exact hvan_Iζ (p ⟨ζ, hζF⟩) (hp_mem ⟨ζ, hζF⟩)
          exact hprod_not hprod_in
        -- Now `g₀ := z * x₀⁻¹ ∉ torusStab 𝔭`, so `Ideal.map (laurTrans g₀) 𝔭 ≠ 𝔭`.
        -- Since both are prime of the same finite height, `¬ Ideal.map (laurTrans g₀) 𝔭 ≤ 𝔭`!
        let g₀ : Fin r → ℂ := fun i => z i * (x₀ i)⁻¹
        have hg₀ : ∀ i, g₀ i ≠ 0 := fun i => mul_ne_zero (hz i) (inv_ne_zero (hx₀ i))
        have hnot_le : ¬ Ideal.map (laurTrans g₀ hg₀).toRingHom 𝔭 ≤ 𝔭 := by
          intro hle
          apply hz_nstab
          rw [mem_torusStab_iff hg₀]
          haveI : (Ideal.map (laurTrans g₀ hg₀).toRingHom 𝔭).IsPrime :=
            Ideal.map_isPrime_of_equiv (laurTrans g₀ hg₀).toRingEquiv
          haveI : (Ideal.map (laurTrans g₀ hg₀).toRingHom 𝔭).FiniteHeight :=
            laur_isPrime_finiteHeight _
          have hht : (Ideal.map (laurTrans g₀ hg₀).toRingHom 𝔭).height = 𝔭.height :=
            RingEquiv.height_map (laurTrans g₀ hg₀).toRingEquiv 𝔭
          exact laur_eq_of_le_of_height_le hle (le_of_eq hht.symm)
        obtain ⟨f, hf_mem, hf_not⟩ : ∃ f ∈ 𝔭, laurTrans g₀ hg₀ f ∉ 𝔭 := by
          by_contra hall; push Not at hall
          apply hnot_le
          rw [Ideal.map_le_iff_le_comap]
          intro f hf
          exact hall f hf
        exact ⟨f, hf_mem, z, hz, hz_van, hf_not⟩
      -- Choose `f_w, z_w` for each `𝔴 ∈ Bad`, take product with `F_avoid`, and pick `y_new ∈ Z(𝔭)`!
      let fw (𝔴 : Bad) : LaurPoly r := (hex_avoid 𝔴.val 𝔴.property).choose
      have hfw_mem : ∀ 𝔴 : Bad, fw 𝔴 ∈ 𝔭 := fun 𝔴 => (hex_avoid 𝔴.val 𝔴.property).choose_spec.1
      let zw (𝔴 : Bad) : Fin r → ℂ := (hex_avoid 𝔴.val 𝔴.property).choose_spec.2.choose
      have hzw_nz : ∀ 𝔴 : Bad, ∀ i, zw 𝔴 i ≠ 0 := fun 𝔴 =>
        (hex_avoid 𝔴.val 𝔴.property).choose_spec.2.choose_spec.choose
      have hzw_van : ∀ 𝔴 : Bad, ∀ g ∈ 𝔴.val, laurEval (zw 𝔴) (hzw_nz 𝔴) g = 0 := fun 𝔴 =>
        (hex_avoid 𝔴.val 𝔴.property).choose_spec.2.choose_spec.choose_spec.1
      have hfw_not : ∀ 𝔴 : Bad, laurTrans (fun i => zw 𝔴 i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hzw_nz 𝔴 i) (inv_ne_zero (hx₀ i))) (fw 𝔴) ∉ 𝔭 := fun 𝔴 =>
        (hex_avoid 𝔴.val 𝔴.property).choose_spec.2.choose_spec.choose_spec.2
      let F_step : LaurPoly r := F_avoid * ∏ 𝔴 : Bad,
        laurTrans (fun i => zw 𝔴 i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hzw_nz 𝔴 i) (inv_ne_zero (hx₀ i))) (fw 𝔴)
      have hFstep_not : F_step ∉ 𝔭 := by
        intro hmem
        rcases h𝔭.mem_or_mem hmem with h1 | h2
        · exact hF_not h1
        · obtain ⟨𝔴, _, h𝔴⟩ := (h𝔭.prod_mem_iff).mp h2
          exact hfw_not 𝔴 h𝔴
      obtain ⟨y_new, hy_new, hy_new_van, hy_new_Fstep⟩ := exists_torus_point_of_notMem 𝔭 hFstep_not
      rw [map_mul, map_prod] at hy_new_Fstep
      have hy_new_Favoid : laurEval y_new hy_new F_avoid ≠ 0 := left_ne_zero_of_mul hy_new_Fstep
      have hy_new_fw : ∀ 𝔴 : Bad, laurEval y_new hy_new
          (laurTrans (fun i => zw 𝔴 i * (x₀ i)⁻¹)
            (fun i => mul_ne_zero (hzw_nz 𝔴 i) (inv_ne_zero (hx₀ i))) (fw 𝔴)) ≠ 0 := fun 𝔴 =>
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy_new_Fstep) 𝔴 (Finset.mem_univ 𝔴)
      -- Append `y_new` to `y`!
      let y' : Fin (m + 2) → (Fin r → ℂ) := fun t => if h : t.val < m + 1 then y ⟨t.val, h⟩ else y_new
      have hy' : ∀ t i, y' t i ≠ 0 := fun t i => by
        dsimp only [y']; split_ifs with h
        · exact hy ⟨t.val, h⟩ i
        · exact hy_new i
      have hy'_cast : ∀ t₀ : Fin (m + 1), y' t₀.castSucc = y t₀ := fun t₀ => by
        dsimp only [y']; simp [t₀.isLt]
      have hy'_last : y' (Fin.last (m + 1)) = y_new := by
        dsimp only [y']
        exact dif_neg (Nat.lt_irrefl (m + 1))
      refine ⟨m + 1, y', hy', ?_, ?_, ?_⟩
      · exact (hy'_cast 0).trans hy0
      · intro t
        by_cases ht : t.val < m + 1
        · have heq : y' t = y ⟨t.val, ht⟩ := by dsimp only [y']; rw [dif_pos ht]
          refine ⟨fun f hf => ?_, ?_⟩
          · simpa [heq] using (hy_prop ⟨t.val, ht⟩).1 f hf
          · simpa [heq] using (hy_prop ⟨t.val, ht⟩).2
        · have heq : y' t = y_new := by dsimp only [y']; rw [dif_neg ht]
          refine ⟨fun f hf => ?_, ?_⟩
          · simpa [heq] using hy_new_van f hf
          · simpa [heq] using hy_new_Favoid
      · -- Every minimal prime `𝔴'` of `L'` with `𝔴' < 𝔮₀` strictly contains some `𝔴 ∈ Bad`, hence has `height ≥ k + 1`!
        intro 𝔴' h𝔴'_mem h𝔴'_lt
        have h𝔴'_prime : 𝔴'.IsPrime := h𝔴'_mem.1.1
        let L' : Ideal (LaurPoly r) :=
          ⨆ t : Fin (m + 2), Ideal.map (laurTrans (fun i => y' t i * (x₀ i)⁻¹)
            (fun i => mul_ne_zero (hy' t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭
        have hL_le_L' : L ≤ L' := by
          refine iSup_le fun t₀ => ?_
          have h1 := map_laurTrans_congr
            (fun i => mul_ne_zero (hy t₀ i) (inv_ne_zero (hx₀ i)))
            (fun i => mul_ne_zero (hy' t₀.castSucc i) (inv_ne_zero (hx₀ i)))
            (fun i => by rw [hy'_cast t₀]) 𝔭
          rw [h1]
          exact le_iSup (fun t : Fin (m + 2) => Ideal.map (laurTrans (fun i => y' t i * (x₀ i)⁻¹)
            (fun i => mul_ne_zero (hy' t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭) t₀.castSucc
        have hL_le_w' : L ≤ 𝔴' := hL_le_L'.trans h𝔴'_mem.1.2
        obtain ⟨𝔴, h𝔴_min, h𝔴_le⟩ := Ideal.exists_minimalPrimes_le hL_le_w'
        have h𝔴_prime : 𝔴.IsPrime := h𝔴_min.1.1
        have h𝔴_lt_q0 : 𝔴 < 𝔮₀ := lt_of_le_of_lt h𝔴_le h𝔴'_lt
        have h𝔴_Bad : 𝔴 ∈ Bad :=
          Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hL_fin).mpr h𝔴_min, h𝔴_lt_q0⟩
        -- Show `𝔴 ≠ 𝔴'` because `laurTrans (y_new * x₀⁻¹) (fw ⟨𝔴, h𝔴_Bad⟩) ∈ L' ≤ 𝔴'` yet `∉ 𝔴`!
        have hne : 𝔴 ≠ 𝔴' := by
          intro heq
          subst heq
          have hmem_L' : laurTrans (fun i => y_new i * (x₀ i)⁻¹)
              (fun i => mul_ne_zero (hy_new i) (inv_ne_zero (hx₀ i))) (fw ⟨𝔴, h𝔴_Bad⟩) ∈ 𝔴 := by
            have hlast : Ideal.map (laurTrans (fun i => y_new i * (x₀ i)⁻¹)
                (fun i => mul_ne_zero (hy_new i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭 ≤ L' := by
              have h1 := map_laurTrans_congr
                (fun i => mul_ne_zero (hy_new i) (inv_ne_zero (hx₀ i)))
                (fun i => mul_ne_zero (hy' (Fin.last (m + 1)) i) (inv_ne_zero (hx₀ i)))
                (fun i => by rw [hy'_last]) 𝔭
              rw [h1]
              exact le_iSup (fun t : Fin (m + 2) => Ideal.map (laurTrans (fun i => y' t i * (x₀ i)⁻¹)
                (fun i => mul_ne_zero (hy' t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭) (Fin.last (m + 1))
            exact h𝔴'_mem.1.2 (hlast (Ideal.mem_map_of_mem _ (hfw_mem ⟨𝔴, h𝔴_Bad⟩)))
          have heval0 := hzw_van ⟨𝔴, h𝔴_Bad⟩ _ hmem_L'
          have hne0 := hy_new_fw ⟨𝔴, h𝔴_Bad⟩
          rw [laurEval_laurTrans] at heval0 hne0
          have hpt : (fun i => y_new i * (x₀ i)⁻¹ * zw ⟨𝔴, h𝔴_Bad⟩ i) =
              fun i => zw ⟨𝔴, h𝔴_Bad⟩ i * (x₀ i)⁻¹ * y_new i := funext fun i => by ring
          exact hne0 (by simpa only [hpt] using heval0)
        have hstrict : 𝔴 < 𝔴' := lt_of_le_of_ne h𝔴_le hne
        haveI : 𝔴.FiniteHeight := laur_isPrime_finiteHeight 𝔴
        have hht_lt : 𝔴.height < 𝔴'.height := Ideal.height_strict_mono_of_isPrime hstrict
        have hk_le : (k : ℕ∞) ≤ 𝔴.height := hmin_ht 𝔴 h𝔴_min h𝔴_lt_q0
        exact Order.add_one_le_of_lt (lt_of_le_of_lt hk_le hht_lt)
  -- Take `k = j`: no minimal prime of `L` can be strictly `< 𝔮₀`, so `𝔮₀ ∈ L.minimalPrimes`!
  obtain ⟨m, y, hy, hy0, hy_prop, hmin_j⟩ := hind j
  refine ⟨m, y, hy, hy0, hy_prop, ?_⟩
  let L : Ideal (LaurPoly r) :=
    ⨆ t : Fin (m + 1), Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
      (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭
  have hL_le : L ≤ 𝔮₀ := iSup_le fun t => hmap_le_q0 (y t) (hy t) (hy_prop t).1
  obtain ⟨𝔴, h𝔴_min, h𝔴_le⟩ := Ideal.exists_minimalPrimes_le hL_le
  have h𝔴_eq : 𝔴 = 𝔮₀ := by
    by_contra hne
    have hlt : 𝔴 < 𝔮₀ := lt_of_le_of_ne h𝔴_le hne
    have h𝔴_prime : 𝔴.IsPrime := h𝔴_min.1.1
    have h𝔴_finht : 𝔴.FiniteHeight := by
      have hle : (𝔴.height : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) :=
        (Ideal.height_le_ringKrullDim_of_isPrime (I := 𝔴)).trans (ringKrullDim_laurPoly_le r)
      rw [Ideal.finiteHeight_iff]; right; intro htop; rw [htop] at hle
      exact absurd (WithBot.coe_le_coe.mp hle) (by simp)
    have hlt_ht : 𝔴.height < 𝔮₀.height := Ideal.height_strict_mono_of_isPrime hlt
    have hge_ht : (j : ℕ∞) ≤ 𝔴.height := hmin_j 𝔴 h𝔴_min hlt
    rw [h𝔮₀_ht] at hlt_ht
    exact (not_le_of_gt hlt_ht) hge_ht
  change 𝔮₀ ∈ L.minimalPrimes
  rw [← h𝔴_eq]
  exact h𝔴_min

/-- **핵심 보조정리 39C2.3 (`extract_j_generators`)**:
유한 생성원 `H : Fin N → LaurPoly r`로 생성되는 이데알 `J`와, 모두 높이 `j`인 유한 개의
극소 소이데알 `q : Fin L → Ideal (LaurPoly r)` (`∀ s, q s ∈ J.minimalPrimes ∧ (q s).height = j`)에 대해,
`H`의 `ℂ`-선형결합으로 이루어진 **정확히 `j`개의 다항식** `G : Fin j → LaurPoly r`이 존재하여
모든 `q s`가 `Ideal.span (Set.range G)`의 극소(고립) 소이데알이 된다! -/
theorem extract_j_generators {r N L j : ℕ} (H : Fin N → LaurPoly r)
    (q : Fin L → Ideal (LaurPoly r))
    (hq_min : ∀ s : Fin L, q s ∈ (Ideal.span (Set.range H)).minimalPrimes)
    (hq_ht : ∀ s : Fin L, (q s).height = (j : ℕ∞)) :
    ∃ G : Fin j → LaurPoly r,
      (∀ a : Fin j, ∃ c : Fin N → ℂ, G a = ∑ b : Fin N, c b • H b) ∧
      (∀ s : Fin L, ∀ 𝔴 : Ideal (LaurPoly r),
        𝔴.IsPrime → Ideal.span (Set.range G) ≤ 𝔴 → 𝔴 ≤ q s → 𝔴 = q s) := by
  classical
  let J : Ideal (LaurPoly r) := Ideal.span (Set.range H)
  -- Induct on `t ≤ j`: build `G : Fin t → LaurPoly r` of `ℂ`-linear combs of `H` so that
  -- every prime `𝔴` with `span(G) ≤ 𝔴 ≤ q s` has `t ≤ 𝔴.height`!
  have hind : ∀ t : ℕ, t ≤ j →
      ∃ G : Fin t → LaurPoly r,
        (∀ a : Fin t, ∃ c : Fin N → ℂ, G a = ∑ b : Fin N, c b • H b) ∧
        (∀ s : Fin L, ∀ 𝔴 : Ideal (LaurPoly r),
          𝔴.IsPrime → Ideal.span (Set.range G) ≤ 𝔴 → 𝔴 ≤ q s → (t : ℕ∞) ≤ 𝔴.height) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨Fin.elim0, fun a => a.elim0, fun _ _ _ _ _ => by simp⟩
    | succ t ih =>
      obtain ⟨G, hG_comb, hG_ht⟩ := ih (by omega)
      let K : Ideal (LaurPoly r) := Ideal.span (Set.range G)
      have hK_fin : K.minimalPrimes.Finite := K.finite_minimalPrimes_of_isNoetherianRing
      let Bad : Finset (Ideal (LaurPoly r)) :=
        hK_fin.toFinset.filter fun 𝔴 => ∃ s : Fin L, 𝔴 ≤ q s
      -- Every `𝔴 ∈ Bad` has `height ≤ t < j = (q s).height`, so `𝔴 < q s`, so `J ≰ 𝔴`, so `∃ b, H b ∉ 𝔴`!
      have havoid : ∀ 𝔴 ∈ Bad, ∃ b : Fin N, H b ∉ 𝔴 := by
        intro 𝔴 h𝔴
        have h𝔴_min : 𝔴 ∈ K.minimalPrimes := (Set.Finite.mem_toFinset hK_fin).mp (Finset.mem_filter.mp h𝔴).1
        obtain ⟨s, hs_le⟩ := (Finset.mem_filter.mp h𝔴).2
        have h𝔴_ht_le : 𝔴.height ≤ (t : ℕ∞) := by
          let S_G : Finset (LaurPoly r) := Finset.univ.image G
          have hK_eq : K = Ideal.span (S_G : Set (LaurPoly r)) := by
            dsimp only [K, S_G]; rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
          calc 𝔴.height ≤ S_G.card :=
                Ideal.height_le_card_of_mem_minimalPrimes_span_finset (hK_eq ▸ h𝔴_min)
            _ ≤ (Finset.univ : Finset (Fin t)).card := by exact_mod_cast Finset.card_image_le
            _ = (t : ℕ∞) := by simp
        have hnot_J : ¬ J ≤ 𝔴 := by
          intro hJ_le
          have h𝔴_prime : 𝔴.IsPrime := h𝔴_min.1.1
          have heq : 𝔴 = q s := le_antisymm hs_le ((hq_min s).2 ⟨h𝔴_prime, hJ_le⟩ hs_le)
          rw [heq, hq_ht s] at h𝔴_ht_le
          have : j ≤ t := by exact_mod_cast h𝔴_ht_le
          omega
        by_contra hall; push Not at hall
        apply hnot_J
        rw [Ideal.span_le]
        rintro _ ⟨b, rfl⟩
        exact hall b
      obtain ⟨c, hc⟩ := exists_linear_comb_not_mem_ideals H Bad havoid
      let gNew : LaurPoly r := ∑ b : Fin N, c b • H b
      let G' : Fin (t + 1) → LaurPoly r := Fin.snoc G gNew
      refine ⟨G', ?_, ?_⟩
      · intro a
        refine Fin.lastCases ?_ (fun a₀ => ?_) a
        · exact ⟨c, by simp [G', gNew]⟩
        · obtain ⟨c₀, hc₀⟩ := hG_comb a₀
          exact ⟨c₀, by simp [G', hc₀]⟩
      · intro s 𝔴' h𝔴'_prime hG'_le h𝔴'_le
        have hK_le : K ≤ 𝔴' := by
          refine (Ideal.span_mono ?_).trans hG'_le
          rintro _ ⟨a₀, rfl⟩
          exact ⟨a₀.castSucc, by simp [G']⟩
        obtain ⟨𝔴, h𝔴_min, h𝔴_le⟩ := Ideal.exists_minimalPrimes_le hK_le
        have h𝔴_prime : 𝔴.IsPrime := h𝔴_min.1.1
        have h𝔴_Bad : 𝔴 ∈ Bad :=
          Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hK_fin).mpr h𝔴_min, s, h𝔴_le.trans h𝔴'_le⟩
        have hgNew_in : gNew ∈ 𝔴' := hG'_le (Ideal.subset_span ⟨Fin.last t, by simp [G']⟩)
        have hne : 𝔴 ≠ 𝔴' := fun heq => hc 𝔴 h𝔴_Bad (heq ▸ hgNew_in)
        have hstrict : 𝔴 < 𝔴' := lt_of_le_of_ne h𝔴_le hne
        have h𝔴_finht : 𝔴.FiniteHeight := by
          have hle : (𝔴.height : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) :=
            (Ideal.height_le_ringKrullDim_of_isPrime (I := 𝔴)).trans (ringKrullDim_laurPoly_le r)
          rw [Ideal.finiteHeight_iff]; right; intro htop; rw [htop] at hle
          exact absurd (WithBot.coe_le_coe.mp hle) (by simp)
        have hht_lt : 𝔴.height < 𝔴'.height := Ideal.height_strict_mono_of_isPrime hstrict
        have ht_le : (t : ℕ∞) ≤ 𝔴.height := hG_ht s 𝔴 h𝔴_prime h𝔴_min.1.2 (h𝔴_le.trans h𝔴'_le)
        exact Order.add_one_le_of_lt (lt_of_le_of_lt ht_le hht_lt)
  obtain ⟨G, hG_comb, hG_ht⟩ := hind j le_rfl
  refine ⟨G, hG_comb, fun s 𝔴 h𝔴_prime hG_le h𝔴_le => ?_⟩
  haveI : 𝔴.IsPrime := h𝔴_prime
  haveI : 𝔴.FiniteHeight := laur_isPrime_finiteHeight 𝔴
  have hht_ge : (q s).height ≤ 𝔴.height := by
    rw [hq_ht s]; exact hG_ht s 𝔴 h𝔴_prime hG_le h𝔴_le
  exact laur_eq_of_le_of_height_le h𝔴_le hht_ge

set_option maxHeartbeats 800000 in
/-- **핵심 정리 39C2.4 (Philippon 토러스 강하 정리 — `philippon_torus_descent`)**:
`r ≥ 1`, `h_step ≥ 1`, `M ≥ 1`, `H₁ ≥ r * h_step + 1`, `T₁ ≥ r * M + 1`에 대해,
비영 로랑 다항식 `P : LaurPoly r` (`P ≠ 0`)이 모든 `s < H₁`과 부분공간 `W ≤ (Fin r → ℂ)` 방향의
길이 `< T₁` 오일러 미분에 대해 `γ^s`에서 소멸하면:
포화 부분격자 `Λ_H ⊆ ℤ^r` (`1 ≤ j = finrank ℤ Λ_H ≤ r`), 점 `x₀ ∈ (ℂ×)^r`, 그리고
정확히 `j`개의 로랑 다항식 `G : Fin j → LaurPoly r`이 존재하여:
1. 모든 `a`에 대해 `(G a).coeff.support ⊆ P.coeff.support`,
2. 모든 `s < h_step`에 대해 `q_s := cosetIdeal Λ_H (γ^s * x₀)`는 `Ideal.span (Set.range G)`의 고립(극소) 소이데알,
3. 모든 `s < h_step`, `a < j`, `vs ⊆ W` (`vs.length < M`)에 대해 `laurListDeriv vs (G a) ∈ q_s`! -/
theorem philippon_torus_descent {r h_step M H₁ T₁ : ℕ}
    (hr : 1 ≤ r) (hh : 1 ≤ h_step) (hM : 1 ≤ M)
    (hH₁ : r * h_step + 1 ≤ H₁) (hT₁ : r * M + 1 ≤ T₁)
    (P : LaurPoly r) (hP : P ≠ 0)
    (γ : Fin r → ℂ) (hγ : ∀ i, γ i ≠ 0)
    (W : Submodule ℂ (Fin r → ℂ))
    (hvan : ∀ s < H₁, ∀ vs : List (Fin r → ℂ), vs.length < T₁ →
      (∀ v ∈ vs, v ∈ W) →
      laurEval (fun i => (γ i) ^ (s : ℤ))
        (fun i => zpow_ne_zero _ (hγ i)) (laurListDeriv vs P) = 0) :
    ∃ (Λ_H : Submodule ℤ (Fin r → ℤ)) (x₀ : Fin r → ℂ) (hx₀ : ∀ i, x₀ i ≠ 0)
      (G : Fin (Module.finrank ℤ Λ_H) → LaurPoly r),
      (∀ (k : ℤ) (v : Fin r → ℤ), k ≠ 0 → k • v ∈ Λ_H → v ∈ Λ_H) ∧
      1 ≤ Module.finrank ℤ Λ_H ∧ Module.finrank ℤ Λ_H ≤ r ∧
      (∀ a, (G a).coeff.support ⊆ P.coeff.support) ∧
      (∀ s : Fin h_step,
        let xs : Fin r → ℂ := fun i => (γ i) ^ (s.val : ℤ) * x₀ i
        have hxs : ∀ i, xs i ≠ 0 := fun i => mul_ne_zero (zpow_ne_zero _ (hγ i)) (hx₀ i)
        (∀ 𝔴 : Ideal (LaurPoly r), 𝔴.IsPrime → Ideal.span (Set.range G) ≤ 𝔴 →
          𝔴 ≤ cosetIdeal Λ_H xs hxs → 𝔴 = cosetIdeal Λ_H xs hxs) ∧
        (∀ a, ∀ vs : List (Fin r → ℂ), vs.length < M → (∀ v ∈ vs, v ∈ W) →
          laurListDeriv vs (G a) ∈ cosetIdeal Λ_H xs hxs)) := by
  classical
  -- Step 1: Fix a finite basis `bW` of `W` (`d = finrank ℂ W`), and build the finite generating set
  -- `Gen m := { laurTrans (γ^s) (laurListDeriv vs P) | s ≤ (r - m) * h_step, vs ∈ basis lists of len ≤ (r - m) * M }`!
  let dW : ℕ := Module.finrank ℂ W
  let bW : Module.Basis (Fin dW) ℂ W := Module.finBasis ℂ W
  -- Finite index type for basis-vector lists of length `≤ L`!
  let listIdx (L : ℕ) : Type := Σ l : Fin (L + 1), Fin l.val → Fin dW
  let toList {L : ℕ} (idx : listIdx L) : List (Fin r → ℂ) :=
    List.ofFn fun i : Fin idx.1.val => (bW (idx.2 i) : Fin r → ℂ)
  have htoList_len : ∀ {L : ℕ} (idx : listIdx L), (toList idx).length = idx.1.val := fun idx =>
    List.length_ofFn
  have htoList_mem : ∀ {L : ℕ} (idx : listIdx L), ∀ v ∈ toList idx, v ∈ W := fun idx v hv => by
    rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
    exact (bW (idx.2 i)).property
  let genElem (m : ℕ) (idx : Fin ((r - m) * h_step + 1) × listIdx ((r - m) * M)) : LaurPoly r :=
    laurTrans (fun i => (γ i) ^ (idx.1.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
      (laurListDeriv (toList idx.2) P)
  let 𝔍 (m : ℕ) : Ideal (LaurPoly r) := Ideal.span (Set.range (genElem m))
  -- Verify monotonicity `𝔍 (m + 1) ≤ 𝔍 m` and closure under `laurTrans (γ^s)` (`s < h_step`) & `laurListDeriv vs` (`vs.length < M`)!
  have hshift_in : ∀ (m : ℕ) (hm : m < r) (s : ℕ) (hs : s < h_step)
      (vs : List (Fin r → ℂ)) (hvs_len : vs.length < M)
      (hvs_b : ∀ v ∈ vs, ∃ a : Fin dW, v = (bW a : Fin r → ℂ))
      (idx : Fin ((r - (m + 1)) * h_step + 1) × listIdx ((r - (m + 1)) * M)),
      laurTrans (fun i => (γ i) ^ (s : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
        (laurListDeriv vs (genElem (m + 1) idx)) ∈ 𝔍 m := by
    intro m hm s hs vs hvs_len hvs_b idx
    -- Rewrite `laurTrans (γ^s) (laurListDeriv vs (laurTrans (γ^{s'}) (laurListDeriv vs' P)))` as `genElem m idx'`!
    have hs_tot : s + idx.1.val < (r - m) * h_step + 1 := by
      have h1 := idx.1.isLt
      have hsub : r - m = (r - (m + 1)) + 1 := by omega
      rw [hsub, add_mul, one_mul]
      omega
    have hl_tot : idx.2.1.val + vs.length < (r - m) * M + 1 := by
      have h1 := idx.2.1.isLt
      have hsub : r - m = (r - (m + 1)) + 1 := by omega
      rw [hsub, add_mul, one_mul]
      omega
    -- Represent `vs` as `List.ofFn (fun i => (bW (g i) : Fin r → ℂ))`!
    have hex_g : ∀ i : Fin vs.length, ∃ a : Fin dW, vs.get i = (bW a : Fin r → ℂ) := fun i =>
      hvs_b (vs.get i) (List.get_mem vs i)
    choose g hg using hex_g
    let combFn : Fin (idx.2.1.val + vs.length) → Fin dW := fun i =>
      if h : i.val < idx.2.1.val then idx.2.2 ⟨i.val, h⟩
      else g ⟨i.val - idx.2.1.val, by omega⟩
    let idx' : Fin ((r - m) * h_step + 1) × listIdx ((r - m) * M) :=
      (⟨s + idx.1.val, hs_tot⟩, ⟨⟨idx.2.1.val + vs.length, hl_tot⟩, combFn⟩)
    have hlist_eq : toList idx'.2 = toList idx.2 ++ vs := by
      refine List.ext_get ?_ ?_
      · simp [toList, idx']
      · intro n h1 h2
        rw [List.get_eq_getElem, List.get_eq_getElem]
        simp only [toList, idx', List.getElem_ofFn, combFn]
        by_cases hn : n < idx.2.1.val
        · rw [dif_pos hn, List.getElem_append_left (by simp [hn])]
          simp
        · rw [dif_neg hn, List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn]
          have := hg ⟨n - idx.2.1.val, by simp [toList] at h2; omega⟩
          simpa [List.get_eq_getElem] using this.symm
    have heq : laurTrans (fun i => (γ i) ^ (s : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
        (laurListDeriv vs (genElem (m + 1) idx)) = genElem m idx' := by
      dsimp only [genElem]
      rw [← laurTrans_laurListDeriv_comm, laurTrans_apply, laurTrans_apply, laurTransHom_comp,
        ← laurListDeriv_append, ← hlist_eq]
      exact laurTransHom_congr _ (fun i => zpow_ne_zero _ (hγ i))
        (fun i => by rw [← zpow_add₀ (hγ i)]; norm_cast) _
    rw [heq]
    exact Ideal.subset_span ⟨idx', rfl⟩
  have h𝔍_anti : ∀ m, m < r → 𝔍 (m + 1) ≤ 𝔍 m := fun m hm => by
    rw [Ideal.span_le]
    rintro _ ⟨idx, rfl⟩
    have h0 := hshift_in m hm 0 hh [] hM (fun _ h => by cases h) idx
    have heq : laurTrans (fun i => (γ i) ^ ((0 : ℕ) : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
        (laurListDeriv [] (genElem (m + 1) idx)) = genElem (m + 1) idx := by
      rw [laurListDeriv_nil, laurTrans_apply]
      exact (laurTransHom_congr _ (fun _ => one_ne_zero) (fun i => by simp) _).trans
        (laurTransHom_one _)
    rwa [heq] at h0
  -- Step 2: Height bounds `1 ≤ (𝔍 r).height ≤ ⋯ ≤ (𝔍 0).height ≤ r` and pigeonhole `∃ m < r, height(𝔍 m) = height(𝔍 (m+1))`!
  have h𝔍0_ne_top : 𝔍 0 ≠ ⊤ := by
    have hle : 𝔍 0 ≤ laurPointIdeal (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) := by
      rw [Ideal.span_le]
      rintro _ ⟨idx, rfl⟩
      change laurEval (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) (genElem 0 idx) = 0
      dsimp only [genElem]
      rw [laurEval_laurTrans]
      have h1 : (fun i => (γ i) ^ (idx.1.val : ℤ) * 1) = fun i => (γ i) ^ (idx.1.val : ℤ) :=
        funext fun i => mul_one _
      have hs_lt : idx.1.val < H₁ := by
        have := idx.1.isLt; simp at this; omega
      have hl_lt : (toList idx.2).length < T₁ := by
        rw [htoList_len]; have := idx.2.1.isLt; simp at this; omega
      simpa only [h1] using hvan idx.1.val hs_lt (toList idx.2) hl_lt (htoList_mem idx.2)
    intro htop
    rw [htop] at hle
    have h1 : (1 : LaurPoly r) ∈ laurPointIdeal (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) :=
      hle Submodule.mem_top
    change laurEval (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  have h𝔍r_ht_ge1 : (1 : ℕ∞) ≤ (𝔍 r).height := by
    have hP_in : P ∈ 𝔍 r := by
      let idx0 : Fin ((r - r) * h_step + 1) × listIdx ((r - r) * M) :=
        (⟨0, by simp⟩, ⟨⟨0, by simp⟩, Fin.elim0⟩)
      have heq : genElem r idx0 = P := by
        dsimp only [genElem, idx0, toList]
        have hnil : List.ofFn (fun i : Fin 0 => (bW (Fin.elim0 i) : Fin r → ℂ)) = [] := rfl
        rw [hnil, laurListDeriv_nil, laurTrans_apply]
        exact (laurTransHom_congr _ (fun _ => one_ne_zero) (fun i => by simp) P).trans
          (laurTransHom_one P)
      rw [← heq]
      exact Ideal.subset_span ⟨idx0, rfl⟩
    have h1 : (1 : ℕ∞) ≤ (Ideal.span {P}).height :=
      Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hP)
    exact h1.trans (Ideal.height_mono ((Ideal.span_singleton_le_iff_mem (𝔍 r)).mpr hP_in))
  have h𝔍_ht_le_r : ∀ m ≤ r, (𝔍 m).height ≤ (r : ℕ∞) := fun m hm => by
    have hne : 𝔍 m ≠ ⊤ := by
      have hle : 𝔍 m ≤ 𝔍 0 := by
        clear h𝔍r_ht_ge1
        induction m with
        | zero => exact le_rfl
        | succ k ihk => exact (h𝔍_anti k (by omega)).trans (ihk (by omega))
      intro htop; rw [htop] at hle; exact h𝔍0_ne_top (top_le_iff.mp hle)
    have h1 : ((𝔍 m).height : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) :=
      (Ideal.height_le_ringKrullDim_of_ne_top hne).trans (ringKrullDim_laurPoly_le r)
    exact WithBot.coe_le_coe.mp h1
  -- Pigeonhole on `m ↦ (𝔍 m).height.toNat ∈ {1, ..., r}`!
  have hex_eq : ∃ m < r, (𝔍 m).height = (𝔍 (m + 1)).height := by
    by_contra hall; push Not at hall
    have hstep : ∀ k ≤ r, ((k : ℕ) : ℕ∞) + (𝔍 r).height ≤ (𝔍 (r - k)).height := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        have hlt_m : r - (k + 1) < r := by omega
        have hadd1 : r - (k + 1) + 1 = r - k := by omega
        have hle : (𝔍 (r - k)).height ≤ (𝔍 (r - (k + 1))).height := by
          rw [← hadd1]; exact Ideal.height_mono (h𝔍_anti (r - (k + 1)) hlt_m)
        have hne : (𝔍 (r - (k + 1))).height ≠ (𝔍 (r - k)).height := by
          rw [← hadd1]; exact hall (r - (k + 1)) hlt_m
        have hlt : (𝔍 (r - k)).height < (𝔍 (r - (k + 1))).height := lt_of_le_of_ne hle hne.symm
        have hih := ihk (by omega)
        have hlt' : ((k : ℕ) : ℕ∞) + (𝔍 r).height < (𝔍 (r - (k + 1))).height := lt_of_le_of_lt hih hlt
        have h1 : (((k + 1 : ℕ) : ℕ∞) + (𝔍 r).height) = ((k : ℕ) : ℕ∞) + (𝔍 r).height + 1 := by
          push_cast; ac_rfl
        rw [h1]
        exact Order.add_one_le_of_lt hlt'
    have hbot_le := hstep r le_rfl
    simp only [Nat.sub_self] at hbot_le
    have hr_le : ((r : ℕ∞) + 1) ≤ (r : ℕ∞) := by
      calc (r : ℕ∞) + 1 ≤ (r : ℕ∞) + (𝔍 r).height := add_le_add le_rfl h𝔍r_ht_ge1
        _ ≤ (𝔍 0).height := hbot_le
        _ ≤ (r : ℕ∞) := h𝔍_ht_le_r 0 (Nat.zero_le r)
    have : r + 1 ≤ r := by exact_mod_cast hr_le
    omega
  obtain ⟨m, hm_lt, hm_ht_eq⟩ := hex_eq
  -- Step 3: Pick a minimal prime `𝔭 ∈ (𝔍 m).minimalPrimes` with `𝔭.height = (𝔍 m).height`!
  have h𝔍m_ne_top : 𝔍 m ≠ ⊤ := by
    have hle : 𝔍 m ≤ 𝔍 0 := by
      clear hm_ht_eq
      induction m with
      | zero => exact le_rfl
      | succ k ihk => exact (h𝔍_anti k (by omega)).trans (ihk (by omega))
    intro htop; rw [htop] at hle; exact h𝔍0_ne_top (top_le_iff.mp hle)
  have h𝔍m_fin : (𝔍 m).minimalPrimes.Finite := (𝔍 m).finite_minimalPrimes_of_isNoetherianRing
  have h𝔍m_ne : h𝔍m_fin.toFinset.Nonempty := by
    obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes h𝔍m_ne_top
    exact ⟨q, (Set.Finite.mem_toFinset h𝔍m_fin).mpr hq⟩
  obtain ⟨𝔭, h𝔭_finmem, h𝔭_min_ht⟩ :=
    Finset.exists_min_image h𝔍m_fin.toFinset (fun q => q.height) h𝔍m_ne
  have h𝔭_min_m : 𝔭 ∈ (𝔍 m).minimalPrimes := (Set.Finite.mem_toFinset h𝔍m_fin).mp h𝔭_finmem
  have h𝔭_prime : 𝔭.IsPrime := h𝔭_min_m.1.1
  have h𝔭_ht_eq : 𝔭.height = (𝔍 m).height := by
    conv_rhs => rw [Ideal.height_eq_inf_minimalPrimes]
    apply le_antisymm
    · exact le_iInf₂ fun q hq => h𝔭_min_ht q ((Set.Finite.mem_toFinset h𝔍m_fin).mpr hq)
    · exact iInf₂_le 𝔭 h𝔭_min_m
  have h𝔭_finht : 𝔭.FiniteHeight := laur_isPrime_finiteHeight 𝔭
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    have h1 : (1 : ℕ∞) ≤ (𝔍 m).height := by
      have hle : 𝔍 r ≤ 𝔍 m := by
        clear hm_ht_eq h𝔭_min_m h𝔭_ht_eq h𝔭_finht h𝔭_min_ht h𝔭_finmem h𝔭_prime hbot
        have hstep_le : ∀ k, m + k ≤ r → 𝔍 (m + k) ≤ 𝔍 m := by
          intro k
          induction k with
          | zero => intro _; exact le_rfl
          | succ k ihk => intro hk; exact (h𝔍_anti (m + k) (by omega)).trans (ihk (by omega))
        simpa [Nat.add_sub_of_le (le_of_lt hm_lt)] using hstep_le (r - m) (by omega)
      exact h𝔍r_ht_ge1.trans (Ideal.height_mono hle)
    rw [← h𝔭_ht_eq, hbot] at h1
    have h0 : (⊥ : Ideal (LaurPoly r)).height = 0 := by
      haveI : (⊥ : Ideal (LaurPoly r)).IsPrime := Ideal.isPrime_bot
      rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot]
      exact Set.mem_singleton _
    rw [h0] at h1
    exact absurd h1 (by decide)
  -- For every `s < h_step`, `𝔭_s := Ideal.map (laurTrans (γ^s)⁻¹) 𝔭` is a minimal prime of `𝔍 (m + 1)`!
  let eInv (s : Fin h_step) : LaurPoly r ≃ₐ[ℂ] LaurPoly r :=
    laurTrans (fun i => ((γ i) ^ (s.val : ℤ))⁻¹) (fun i => inv_ne_zero (zpow_ne_zero _ (hγ i)))
  let 𝔭s (s : Fin h_step) : Ideal (LaurPoly r) := Ideal.map (eInv s).toRingHom 𝔭
  have h𝔭s_min : ∀ s : Fin h_step, 𝔭s s ∈ (𝔍 (m + 1)).minimalPrimes := fun s => by
    haveI : (𝔭s s).IsPrime := Ideal.map_isPrime_of_equiv (eInv s).toRingEquiv
    haveI : (𝔭s s).FiniteHeight := laur_isPrime_finiteHeight (𝔭s s)
    have hht_s : (𝔭s s).height = (𝔍 (m + 1)).height :=
      (RingEquiv.height_map (eInv s).toRingEquiv 𝔭).trans (h𝔭_ht_eq.trans hm_ht_eq)
    have hle_s : 𝔍 (m + 1) ≤ 𝔭s s := by
      rw [Ideal.span_le]
      rintro _ ⟨idx, rfl⟩
      have hin_m : laurTrans (fun i => (γ i) ^ (s.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
          (genElem (m + 1) idx) ∈ 𝔭 :=
        h𝔭_min_m.1.2 (hshift_in m hm_lt s.val s.isLt [] hM (fun _ h => by cases h) idx)
      have hback := Ideal.mem_map_of_mem (eInv s).toRingHom hin_m
      have hid : (eInv s).toRingHom (laurTrans (fun i => (γ i) ^ (s.val : ℤ))
          (fun i => zpow_ne_zero _ (hγ i)) (genElem (m + 1) idx)) = genElem (m + 1) idx := by
        change laurTrans (fun i => ((γ i) ^ (s.val : ℤ))⁻¹) (fun i => inv_ne_zero (zpow_ne_zero _ (hγ i)))
          (laurTrans (fun i => (γ i) ^ (s.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i)) (genElem (m + 1) idx)) = _
        rw [laurTrans_apply, laurTrans_apply, laurTransHom_comp]
        exact (laurTransHom_congr _ (fun _ => one_ne_zero)
          (fun i => inv_mul_cancel₀ (zpow_ne_zero _ (hγ i))) _).trans (laurTransHom_one _)
      exact hid ▸ hback
    exact Ideal.mem_minimalPrimes_of_height_le hle_s (le_of_eq hht_s)
  -- Step 4: Obtain the stabilizer lattice `Λ_H` of `𝔭` and build `F_avoid ∉ 𝔭` avoiding all other minimal primes of `𝔍 (m + 1)`!
  obtain ⟨Λ_H, F, hsat, hrank_pos, hF_nz, hH_sub, hStab_F, h𝔭_le_coset⟩ :=
    exists_stabilizer_lattice 𝔭 h𝔭_ne_bot
  have hrank_le : Module.finrank ℤ Λ_H ≤ r := by
    have h1 : (cosetIdeal Λ_H (fun _ => (1 : ℂ)) (fun _ => one_ne_zero)).height = (Module.finrank ℤ Λ_H : ℕ∞) :=
      cosetIdeal_height Λ_H hsat _ _
    haveI := cosetIdeal_isPrime Λ_H hsat (fun _ => (1 : ℂ)) (fun _ => one_ne_zero)
    have h2 : ((cosetIdeal Λ_H (fun _ => (1 : ℂ)) (fun _ => one_ne_zero)).height : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) :=
      (Ideal.height_le_ringKrullDim_of_isPrime).trans (ringKrullDim_laurPoly_le r)
    rw [h1] at h2
    exact_mod_cast WithBot.coe_le_coe.mp h2
  have hJm1_fin : (𝔍 (m + 1)).minimalPrimes.Finite := (𝔍 (m + 1)).finite_minimalPrimes_of_isNoetherianRing
  let Others (s : Fin h_step) : Finset (Ideal (LaurPoly r)) := hJm1_fin.toFinset.erase (𝔭s s)
  have hex_other : ∀ (s : Fin h_step) (𝔯 : Others s),
      ∃ f : LaurPoly r, f ∈ 𝔯.val ∧
        laurTrans (fun i => (γ i) ^ (s.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i)) f ∉ 𝔭 := by
    intro s 𝔯
    have h𝔯_mem : 𝔯.val ∈ (𝔍 (m + 1)).minimalPrimes :=
      (Set.Finite.mem_toFinset hJm1_fin).mp (Finset.mem_of_mem_erase 𝔯.property)
    have h𝔯_ne : 𝔯.val ≠ 𝔭s s := Finset.ne_of_mem_erase 𝔯.property
    have hnot_le : ¬ 𝔯.val ≤ 𝔭s s := fun hle =>
      h𝔯_ne (le_antisymm hle ((h𝔭s_min s).2 h𝔯_mem.1 hle))
    obtain ⟨f, hf_in, hf_not⟩ := SetLike.not_le_iff_exists.mp hnot_le
    refine ⟨f, hf_in, fun hin => hf_not ?_⟩
    have hback := Ideal.mem_map_of_mem (eInv s).toRingHom hin
    have hid : (eInv s).toRingHom (laurTrans (fun i => (γ i) ^ (s.val : ℤ))
        (fun i => zpow_ne_zero _ (hγ i)) f) = f := by
      change laurTrans (fun i => ((γ i) ^ (s.val : ℤ))⁻¹) (fun i => inv_ne_zero (zpow_ne_zero _ (hγ i)))
        (laurTrans (fun i => (γ i) ^ (s.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i)) f) = f
      rw [laurTrans_apply, laurTrans_apply, laurTransHom_comp]
      exact (laurTransHom_congr _ (fun _ => one_ne_zero)
        (fun i => inv_mul_cancel₀ (zpow_ne_zero _ (hγ i))) _).trans (laurTransHom_one _)
    exact hid ▸ hback
  let fOther (s : Fin h_step) (𝔯 : Others s) : LaurPoly r := (hex_other s 𝔯).choose
  have hfOther_in : ∀ s 𝔯, fOther s 𝔯 ∈ 𝔯.val := fun s 𝔯 => (hex_other s 𝔯).choose_spec.1
  have hfOther_not : ∀ s 𝔯, laurTrans (fun i => (γ i) ^ (s.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
      (fOther s 𝔯) ∉ 𝔭 := fun s 𝔯 => (hex_other s 𝔯).choose_spec.2
  let F_avoid : LaurPoly r := ∏ s : Fin h_step, ∏ 𝔯 : Others s,
    laurTrans (fun i => (γ i) ^ (s.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i)) (fOther s 𝔯)
  have hFavoid_not : F_avoid ∉ 𝔭 := by
    intro hmem
    obtain ⟨s, _, hs⟩ := (h𝔭_prime.prod_mem_iff).mp hmem
    obtain ⟨𝔯, _, h𝔯⟩ := (h𝔭_prime.prod_mem_iff).mp hs
    exact hfOther_not s 𝔯 h𝔯
  obtain ⟨x₀, hx₀, hx₀_van, hx₀_Favoid⟩ := exists_torus_point_of_notMem 𝔭 hFavoid_not
  -- Step 5: Apply `generic_stabilizer_cut` to obtain `y : Fin (m_cut + 1) → Z(𝔭)`!
  obtain ⟨m_cut, y, hy, hy0, hy_prop, hcut_min⟩ :=
    generic_stabilizer_cut 𝔭 h𝔭_ne_bot Λ_H F hsat hF_nz hH_sub hStab_F h𝔭_le_coset
      x₀ hx₀ hx₀_van F_avoid hFavoid_not hx₀_Favoid
  -- Build the finite generator family `H_all` of `J_total := ⨆ t, Ideal.map (laurTrans (y t * x₀⁻¹)) (𝔍 (m + 1))`!
  let GenIdx := Fin (m_cut + 1) × (Fin ((r - (m + 1)) * h_step + 1) × listIdx ((r - (m + 1)) * M))
  let eIdx : Fin (Fintype.card GenIdx) ≃ GenIdx := (Fintype.equivFin GenIdx).symm
  let H_all : Fin (Fintype.card GenIdx) → LaurPoly r := fun idx =>
    let p := eIdx idx
    laurTrans (fun i => y p.1 i * (x₀ i)⁻¹)
      (fun i => mul_ne_zero (hy p.1 i) (inv_ne_zero (hx₀ i))) (genElem (m + 1) p.2)
  let J_total : Ideal (LaurPoly r) := Ideal.span (Set.range H_all)
  have hJ_total_eq : J_total = ⨆ t : Fin (m_cut + 1),
      Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
        (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom (𝔍 (m + 1)) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨idx, rfl⟩
      refine le_iSup (fun t : Fin (m_cut + 1) => Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
        (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom (𝔍 (m + 1))) (eIdx idx).1 ?_
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨(eIdx idx).2, rfl⟩)
    · refine iSup_le fun t => ?_
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨g_idx, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨eIdx.symm (t, g_idx), by simp [H_all]⟩
  -- Step 6: Show every `q_s := cosetIdeal Λ_H (γ^s * x₀)` is a minimal prime of `J_total` of height `finrank ℤ Λ_H`!
  let q_s (s : Fin h_step) : Ideal (LaurPoly r) :=
    cosetIdeal Λ_H (fun i => (γ i) ^ (s.val : ℤ) * x₀ i)
      (fun i => mul_ne_zero (zpow_ne_zero _ (hγ i)) (hx₀ i))
  have hqs_min_J : ∀ s : Fin h_step, q_s s ∈ J_total.minimalPrimes := fun s => by
    haveI : (q_s s).IsPrime := cosetIdeal_isPrime Λ_H hsat _ _
    -- First show `J_total ≤ q_s s` (in fact `J_total ≤ ⨆ t, map (laurTrans (y t * x₀⁻¹)) (𝔭s s) ≤ q_s s`)!
    have hL_cut_s_le : (⨆ t : Fin (m_cut + 1),
        Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom (𝔭s s)) ≤ q_s s := by
      refine iSup_le fun t => ?_
      have h1 : Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭 ≤
          cosetIdeal Λ_H x₀ hx₀ :=
        (le_iSup (fun t' : Fin (m_cut + 1) => Ideal.map (laurTrans (fun i => y t' i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t' i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭) t).trans hcut_min.1.2
      have h2 := Ideal.map_mono (f := (eInv s).toRingHom) h1
      dsimp only [eInv] at h2
      rw [map_laurTrans_cosetIdeal, map_laurTrans_comm] at h2
      have heq_rhs : cosetIdeal Λ_H (fun i => (((γ i) ^ (s.val : ℤ))⁻¹)⁻¹ * x₀ i)
          (fun i => mul_ne_zero (inv_ne_zero (inv_ne_zero (zpow_ne_zero _ (hγ i)))) (hx₀ i)) = q_s s :=
        cosetIdeal_congr Λ_H _ _ fun i => by rw [inv_inv]
      rwa [heq_rhs] at h2
    have hJ_le_qs : J_total ≤ q_s s := by
      rw [hJ_total_eq]
      exact (iSup_mono fun t => Ideal.map_mono (h𝔭s_min s).1.2).trans hL_cut_s_le
    -- Now prove minimality: any prime `𝔴` with `J_total ≤ 𝔴 ≤ q_s s` must contain `⨆ t, map (laurTrans (y t * x₀⁻¹)) (𝔭s s)`!
    refine ⟨⟨inferInstance, hJ_le_qs⟩, fun 𝔴 ⟨h𝔴_prime, hJ_le_w⟩ h𝔴_le_qs => ?_⟩
    have h𝔴_contains_cut : (⨆ t : Fin (m_cut + 1),
        Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom (𝔭s s)) ≤ 𝔴 := by
      refine iSup_le fun t => ?_
      -- Pull `𝔴` back by `laurTrans (y t * x₀⁻¹)` to `𝔴_t := map (laurTrans (y t * x₀⁻¹)⁻¹) 𝔴`!
      let e_t := laurTrans (fun i => y t i * (x₀ i)⁻¹) (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))
      let 𝔴_t : Ideal (LaurPoly r) := Ideal.map e_t.symm.toRingHom 𝔴
      haveI : 𝔴_t.IsPrime := Ideal.map_isPrime_of_equiv e_t.symm.toRingEquiv
      have hJm1_le : 𝔍 (m + 1) ≤ 𝔴_t := by
        have h1 : Ideal.map e_t.toRingHom (𝔍 (m + 1)) ≤ 𝔴 :=
          (le_iSup (fun t' : Fin (m_cut + 1) => Ideal.map (laurTrans (fun i => y t' i * (x₀ i)⁻¹)
            (fun i => mul_ne_zero (hy t' i) (inv_ne_zero (hx₀ i)))).toRingHom (𝔍 (m + 1))) t).trans
            (hJ_total_eq ▸ hJ_le_w)
        have h2 := Ideal.map_mono (f := e_t.symm.toRingHom) h1
        rw [Ideal.map_map] at h2
        have hid : e_t.symm.toRingHom.comp e_t.toRingHom = RingHom.id _ :=
          RingHom.ext fun f => e_t.symm_apply_apply f
        rwa [hid, Ideal.map_id] at h2
      obtain ⟨𝔯, h𝔯_min, h𝔯_le⟩ := Ideal.exists_minimalPrimes_le hJm1_le
      -- Show `𝔯 = 𝔭s s` using `F_avoid(y t) ≠ 0`!
      have h𝔯_eq : 𝔯 = 𝔭s s := by
        by_contra hne
        have h𝔯_other : 𝔯 ∈ Others s :=
          Finset.mem_erase.mpr ⟨hne, (Set.Finite.mem_toFinset hJm1_fin).mpr h𝔯_min⟩
        have hf_in_wt : fOther s ⟨𝔯, h𝔯_other⟩ ∈ 𝔴_t := h𝔯_le (hfOther_in s ⟨𝔯, h𝔯_other⟩)
        -- Map `𝔴_t ≤ map e_t.symm (q_s s) = cosetIdeal Λ_H (γ^s * y t)`!
        have hwt_le_y : 𝔴_t ≤ cosetIdeal Λ_H (fun i => (γ i) ^ (s.val : ℤ) * y t i)
            (fun i => mul_ne_zero (zpow_ne_zero _ (hγ i)) (hy t i)) := by
          have h1 := Ideal.map_mono (f := e_t.symm.toRingHom) h𝔴_le_qs
          have hsym : e_t.symm = laurTrans (fun i => (y t i * (x₀ i)⁻¹)⁻¹)
              (fun i => inv_ne_zero (mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))) :=
            laurTrans_symm_eq _ _
          rw [hsym, map_laurTrans_cosetIdeal] at h1
          have hceq : cosetIdeal Λ_H (fun i => ((y t i * (x₀ i)⁻¹)⁻¹)⁻¹ * ((γ i) ^ (s.val : ℤ) * x₀ i))
              (fun i => mul_ne_zero (inv_ne_zero (inv_ne_zero (mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))))
                (mul_ne_zero (zpow_ne_zero _ (hγ i)) (hx₀ i))) =
              cosetIdeal Λ_H (fun i => (γ i) ^ (s.val : ℤ) * y t i)
                (fun i => mul_ne_zero (zpow_ne_zero _ (hγ i)) (hy t i)) :=
            cosetIdeal_congr Λ_H _ _ fun i => by rw [inv_inv]; field_simp [hx₀ i]
          rwa [hceq] at h1
        have hf_in_coset := hwt_le_y hf_in_wt
        -- Evaluate `fOther s ⟨𝔯, h𝔯_other⟩` at `γ^s * y t`: it must be 0, contradicting `F_avoid(y t) ≠ 0`!
        have heval0 : laurEval (fun i => (γ i) ^ (s.val : ℤ) * y t i)
            (fun i => mul_ne_zero (zpow_ne_zero _ (hγ i)) (hy t i)) (fOther s ⟨𝔯, h𝔯_other⟩) = 0 := by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hf_in_coset
          · rintro _ ⟨m', _, rfl⟩
            rw [map_sub, laurEval_single, laurEval_single, one_mul, sub_eq_zero]
            have h0 : (∏ i : Fin r, ((γ i) ^ (s.val : ℤ) * y t i) ^ ((0 : Fin r → ℤ) i)) = 1 := by simp
            rw [h0, mul_one]
          · exact map_zero _
          · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
          · intro a b _ hb; change laurEval _ _ (a * b) = 0; rw [map_mul, hb, mul_zero]
        have hF_ne := (hy_prop t).2
        dsimp only [F_avoid] at hF_ne
        rw [map_prod] at hF_ne
        have h1 := Finset.prod_ne_zero_iff.mp hF_ne s (Finset.mem_univ s)
        rw [map_prod] at h1
        have h2 := Finset.prod_ne_zero_iff.mp h1 ⟨𝔯, h𝔯_other⟩ (Finset.mem_univ _)
        rw [laurEval_laurTrans] at h2
        exact h2 heval0
      rw [h𝔯_eq] at h𝔯_le
      have hmap := Ideal.map_mono (f := e_t.toRingHom) h𝔯_le
      have hrhs : Ideal.map e_t.toRingHom 𝔴_t = 𝔴 := by
        dsimp only [𝔴_t]
        rw [Ideal.map_map]
        have hid : e_t.toRingHom.comp e_t.symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun f => e_t.apply_symm_apply f
        rw [hid, Ideal.map_id]
      rwa [hrhs] at hmap
    -- Pull back `𝔴` by `laurTrans (γ^s)` to compare with `cosetIdeal Λ_H x₀ hx₀` via `hcut_min`!
    let e_s := laurTrans (fun i => (γ i) ^ (s.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
    let 𝔴₀ : Ideal (LaurPoly r) := Ideal.map e_s.toRingHom 𝔴
    have h𝔴₀_prime : 𝔴₀.IsPrime := Ideal.map_isPrime_of_equiv e_s.toRingEquiv
    have h𝔴₀_le : 𝔴₀ ≤ cosetIdeal Λ_H x₀ hx₀ := by
      have h1 := Ideal.map_mono (f := e_s.toRingHom) h𝔴_le_qs
      rw [map_laurTrans_cosetIdeal] at h1
      have hceq : cosetIdeal Λ_H (fun i => ((γ i) ^ (s.val : ℤ))⁻¹ * ((γ i) ^ (s.val : ℤ) * x₀ i))
          (fun i => mul_ne_zero (inv_ne_zero (zpow_ne_zero _ (hγ i)))
            (mul_ne_zero (zpow_ne_zero _ (hγ i)) (hx₀ i))) = cosetIdeal Λ_H x₀ hx₀ :=
        cosetIdeal_congr Λ_H _ _ fun i => inv_mul_cancel_left₀ (zpow_ne_zero _ (hγ i)) (x₀ i)
      rwa [hceq] at h1
    have hcut_le_w0 : (⨆ t : Fin (m_cut + 1),
        Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭) ≤ 𝔴₀ := by
      refine iSup_le fun t => ?_
      have h1 := Ideal.map_mono (f := e_s.toRingHom)
        ((le_iSup (fun t' : Fin (m_cut + 1) => Ideal.map (laurTrans (fun i => y t' i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t' i) (inv_ne_zero (hx₀ i)))).toRingHom (𝔭s s)) t).trans h𝔴_contains_cut)
      have heq_t : Ideal.map e_s.toRingHom (Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom (𝔭s s)) =
        Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭 := by
        dsimp only [e_s, 𝔭s, eInv]
        rw [map_laurTrans_comp, map_laurTrans_comp]
        exact map_laurTrans_congr _ _ (fun i => by
          have hγs : (γ i) ^ (s.val : ℤ) ≠ 0 := zpow_ne_zero _ (hγ i)
          field_simp [hγs]) 𝔭
      rwa [heq_t] at h1
    have hq0_le_w0 : cosetIdeal Λ_H x₀ hx₀ ≤ 𝔴₀ := hcut_min.2 ⟨h𝔴₀_prime, hcut_le_w0⟩ h𝔴₀_le
    have hback := Ideal.map_mono (f := e_s.symm.toRingHom) hq0_le_w0
    have hsym_s : e_s.symm = laurTrans (fun i => ((γ i) ^ (s.val : ℤ))⁻¹)
        (fun i => inv_ne_zero (zpow_ne_zero _ (hγ i))) :=
      laurTrans_symm_eq _ _
    rw [Ideal.map_map] at hback
    have hid : e_s.symm.toRingHom.comp e_s.toRingHom = RingHom.id _ :=
      RingHom.ext fun f => e_s.symm_apply_apply f
    rw [hid, Ideal.map_id, hsym_s, map_laurTrans_cosetIdeal] at hback
    have hceq : cosetIdeal Λ_H (fun i => (((γ i) ^ (s.val : ℤ))⁻¹)⁻¹ * x₀ i)
        (fun i => mul_ne_zero (inv_ne_zero (inv_ne_zero (zpow_ne_zero _ (hγ i)))) (hx₀ i)) = q_s s :=
      cosetIdeal_congr Λ_H _ _ fun i => by rw [inv_inv]
    rwa [hceq] at hback
  -- Step 7: Apply `extract_j_generators` to `H_all` and `q_s` to get `G : Fin (finrank ℤ Λ_H) → LaurPoly r`!
  obtain ⟨G, hG_comb, hG_isol⟩ := extract_j_generators H_all q_s hqs_min_J
    (fun s => cosetIdeal_height Λ_H hsat _ _)
  refine ⟨Λ_H, x₀, hx₀, G, hsat, hrank_pos, hrank_le, ?_, ?_⟩
  · -- Support preservation `(G a).coeff.support ⊆ P.coeff.support`!
    intro a m' hm'
    obtain ⟨c, hc⟩ := hG_comb a
    rw [hc, Finsupp.mem_support_iff] at hm'
    have hcsum : ∀ (S : Finset (Fin (Fintype.card GenIdx))) (g : Fin (Fintype.card GenIdx) → LaurPoly r),
        (∑ b ∈ S, g b).coeff m' = ∑ b ∈ S, (g b).coeff m' := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    rw [hcsum] at hm'
    obtain ⟨b, _, hb_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hb_ne
    have hH_mem : m' ∈ (H_all b).coeff.support := Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hb_ne)
    dsimp only [H_all, genElem] at hH_mem
    rw [laurTrans_apply, laurTransHom_support, laurTrans_apply, laurTransHom_support] at hH_mem
    exact laurListDeriv_support_subset _ P hH_mem
  · -- Isolation + order `M` vanishing along `W` on every `q_s s`!
    intro s
    refine ⟨hG_isol s, fun a vs hvs_len hvs_W => ?_⟩
    obtain ⟨c, hc⟩ := hG_comb a
    rw [hc, laurListDeriv_sum]
    refine Ideal.sum_mem _ fun b _ => ?_
    rw [laurListDeriv_smul, Algebra.smul_def]
    refine Ideal.mul_mem_left _ _ ?_
    -- Show `laurListDeriv vs (H_all b) ∈ q_s s` via `laurListDeriv_mem_of_basis`!
    refine laurListDeriv_mem_of_basis W bW (q_s s) (H_all b) (fun ws hws_len hws_b => ?_) vs hvs_len hvs_W
    -- `H_all b = laurTrans (y t * x₀⁻¹) (genElem (m + 1) g_idx)`!
    let t := (eIdx b).1
    let g_idx := (eIdx b).2
    have h1 : laurTrans (fun i => (γ i) ^ (s.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
        (laurListDeriv ws (genElem (m + 1) g_idx)) ∈ 𝔭 :=
      h𝔭_min_m.1.2 (hshift_in m hm_lt s.val s.isLt ws hws_len hws_b g_idx)
    -- Map by `laurTrans ((γ^s)⁻¹ * y t * x₀⁻¹)`: lands in `q_s s`!
    have h2 : laurListDeriv ws (H_all b) =
        laurTrans (fun i => ((γ i) ^ (s.val : ℤ))⁻¹) (fun i => inv_ne_zero (zpow_ne_zero _ (hγ i)))
          (laurTrans (fun i => y t i * (x₀ i)⁻¹) (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))
            (laurTrans (fun i => (γ i) ^ (s.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
              (laurListDeriv ws (genElem (m + 1) g_idx)))) := by
      dsimp only [H_all]
      rw [← laurTrans_laurListDeriv_comm]
      simp_rw [laurTrans_apply, laurTransHom_comp]
      exact (laurTransHom_congr _ _ (fun i => by
        have hγs : (γ i) ^ (s.val : ℤ) ≠ 0 := zpow_ne_zero _ (hγ i)
        change ((γ i) ^ (s.val : ℤ))⁻¹ * (y t i * (x₀ i)⁻¹ * (γ i) ^ (s.val : ℤ)) =
          y t i * (x₀ i)⁻¹
        field_simp [hγs]) _).symm
    rw [h2]
    have hmem_q0 : laurTrans (fun i => y t i * (x₀ i)⁻¹)
        (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))
        (laurTrans (fun i => (γ i) ^ (s.val : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
          (laurListDeriv ws (genElem (m + 1) g_idx))) ∈ cosetIdeal Λ_H x₀ hx₀ := by
      have hle_q0 : Ideal.map (laurTrans (fun i => y t i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭 ≤ cosetIdeal Λ_H x₀ hx₀ :=
        (le_iSup (fun t' : Fin (m_cut + 1) => Ideal.map (laurTrans (fun i => y t' i * (x₀ i)⁻¹)
          (fun i => mul_ne_zero (hy t' i) (inv_ne_zero (hx₀ i)))).toRingHom 𝔭) t).trans hcut_min.1.2
      exact hle_q0 (Ideal.mem_map_of_mem _ h1)
    have hmap_q0 := Ideal.mem_map_of_mem
      (laurTrans (fun i => ((γ i) ^ (s.val : ℤ))⁻¹) (fun i => inv_ne_zero (zpow_ne_zero _ (hγ i)))).toRingHom hmem_q0
    rw [map_laurTrans_cosetIdeal] at hmap_q0
    have hceq : cosetIdeal Λ_H (fun i => (((γ i) ^ (s.val : ℤ))⁻¹)⁻¹ * x₀ i)
        (fun i => mul_ne_zero (inv_ne_zero (inv_ne_zero (zpow_ne_zero _ (hγ i)))) (hx₀ i)) = q_s s :=
      cosetIdeal_congr Λ_H _ _ fun i => by rw [inv_inv]
    rwa [hceq] at hmap_q0

end PhilipponStabilizerDescent

/-! ## Section 5: 가중 토러스 다중도 추정 주 정리 (`WeightedTorusMultiplicityEstimate`) -/

section WeightedTorusMultiplicityEstimate

lemma laurListDeriv_laurDirDeriv_comm {r : ℕ} (vs : List (Fin r → ℂ))
    (u : Fin r → ℂ) (f : LaurPoly r) :
    laurListDeriv vs (laurDirDeriv u f) = laurDirDeriv u (laurListDeriv vs f) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v rest ih =>
    rw [laurListDeriv_cons, laurListDeriv_cons, laurDirDeriv_comm, ih]

lemma laurListDeriv_laurMonomialHom {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℤ)
    (vs : List (Fin s → ℂ)) (f : LaurPoly r) :
    laurListDeriv vs (laurMonomialHom M f) =
      laurMonomialHom M (laurListDeriv (vs.map fun v i => ∑ j : Fin s, (M i j : ℂ) * v j) f) := by
  induction vs generalizing f with
  | nil => rfl
  | cons v rest ih =>
    rw [laurListDeriv_cons, laurDirDeriv_laurMonomialHom, ih, List.map_cons, laurListDeriv_cons]

/-- `f`의 `W`-방향 미분들이 차수 `< M`까지 `cosetIdeal Λ x₀`에 속하면,
`W + Λ⊥` 방향의 모든 길이 `< M` 반복 미분도 `cosetIdeal Λ x₀`에 속한다! -/
lemma laurListDeriv_mem_cosetIdeal_of_sum_subspace {r M : ℕ}
    (Λ : Submodule ℤ (Fin r → ℤ)) (x₀ : Fin r → ℂ) (hx₀ : ∀ i, x₀ i ≠ 0)
    (W : Submodule ℂ (Fin r → ℂ)) (f : LaurPoly r)
    (hf : ∀ ws : List (Fin r → ℂ), ws.length < M → (∀ w ∈ ws, w ∈ W) →
      laurListDeriv ws f ∈ cosetIdeal Λ x₀ hx₀) :
    ∀ vs : List (Fin r → ℂ), vs.length < M →
      (∀ v ∈ vs, ∃ w ∈ W, ∃ h : Fin r → ℂ,
        (∀ m ∈ Λ, ∑ i : Fin r, (m i : ℂ) * h i = 0) ∧ v = w + h) →
      laurListDeriv vs f ∈ cosetIdeal Λ x₀ hx₀ := by
  intro vs
  induction vs generalizing f M with
  | nil =>
    intro hlen _
    exact hf [] hlen (fun _ h => by cases h)
  | cons v rest ih =>
    intro hlen hdecomp
    obtain ⟨w, hwW, h, hh_perp, rfl⟩ := hdecomp v (List.mem_cons_self ..)
    rw [laurListDeriv_cons, laurDirDeriv_add_vec, laurListDeriv_add]
    have hrest_decomp : ∀ u ∈ rest, ∃ w' ∈ W, ∃ h' : Fin r → ℂ,
        (∀ m ∈ Λ, ∑ i : Fin r, (m i : ℂ) * h' i = 0) ∧ u = w' + h' :=
      fun u hu => hdecomp u (List.mem_cons_of_mem _ hu)
    have hlen' : rest.length < M - 1 := by simp at hlen; omega
    refine Ideal.add_mem _ ?_ ?_
    · refine ih (M := M - 1) (laurDirDeriv w f) ?_ hlen' hrest_decomp
      intro ws hws_len hws_W
      have hlen_tot : (w :: ws).length < M := by simp; omega
      exact hf (w :: ws) hlen_tot (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hwW
        · exact hws_W u hu')
    · rw [laurListDeriv_laurDirDeriv_comm]
      refine laurDirDeriv_mem_cosetIdeal Λ x₀ hx₀ h hh_perp ?_
      exact ih (M := M) f hf (by simp at hlen; omega) hrest_decomp

/-- 다중지수 `α : Fin j →₀ ℕ`와 행렬 `A : Matrix (Fin j) (Fin j) ℂ`에 대응하는 방향 리스트. -/
noncomputable def listOfMultiIndex {j : ℕ} (A : Matrix (Fin j) (Fin j) ℂ) (α : Fin j →₀ ℕ) :
    List (Fin j → ℂ) :=
  (List.finRange j).flatMap fun b => List.replicate (α b) (fun a => A a b)

lemma listOfMultiIndex_length {j : ℕ} (A : Matrix (Fin j) (Fin j) ℂ) (α : Fin j →₀ ℕ) :
    (listOfMultiIndex A α).length = α.degree := by
  dsimp only [listOfMultiIndex]
  rw [List.length_flatMap]
  have hmap : ((List.finRange j).map fun b => (List.replicate (α b) (fun a => A a b)).length) =
      (List.finRange j).map fun b => α b := by
    simp only [List.length_replicate]
  rw [hmap]
  have hsum : ((List.finRange j).map fun b => α b).sum = ∑ b : Fin j, α b := by
    rw [← Fin.sum_univ_def]
  rw [hsum]
  exact (Finsupp.sum_fintype α (fun _ n => n) (fun _ => rfl)).symm

lemma listOfMultiIndex_mem {j : ℕ} (A : Matrix (Fin j) (Fin j) ℂ) (α : Fin j →₀ ℕ)
    {v : Fin j → ℂ} (hv : v ∈ listOfMultiIndex A α) :
    ∃ b : Fin j, 1 ≤ α b ∧ v = fun a => A a b := by
  dsimp only [listOfMultiIndex] at hv
  rw [List.mem_flatMap] at hv
  rcases hv with ⟨b, _, hrep⟩
  rw [List.mem_replicate] at hrep
  exact ⟨b, Nat.pos_of_ne_zero hrep.1, hrep.2⟩

lemma laurIterDeriv_eq_laurListDeriv {j : ℕ} (A : Matrix (Fin j) (Fin j) ℂ)
    (α : Fin j →₀ ℕ) (f : LaurPoly j) :
    laurIterDeriv A α f = laurListDeriv (listOfMultiIndex A α) f := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext m
  rw [laurListDeriv_coeff]
  have hcsum : ∀ (S : Finset (Fin j → ℤ)) (g : (Fin j → ℤ) → LaurPoly j),
      (∑ x ∈ S, g x).coeff m = ∑ x ∈ S, (g x).coeff m := by
    intro S g
    induction S using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  dsimp only [laurIterDeriv]
  rw [hcsum]
  have hlhs : ∑ x ∈ f.coeff.support,
      (AddMonoidAlgebra.single x (f.coeff x * ∏ b : Fin j, (∑ a : Fin j, (x a : ℂ) * A a b) ^ α b)).coeff m =
      f.coeff m * ∏ b : Fin j, (∑ a : Fin j, (m a : ℂ) * A a b) ^ α b := by
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : m ∈ f.coeff.support
    · rw [Finset.sum_eq_single m (fun x _ hne => if_neg hne) (fun h => absurd hm h), if_pos rfl]
    · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
      exact Finset.sum_eq_zero fun x hx => if_neg fun (h : x = m) => hm (h ▸ hx)
  rw [hlhs]
  congr 1
  have hpf : ∀ (l : List (Fin j)) (g : Fin j → List (Fin j → ℂ)) (F : (Fin j → ℂ) → ℂ),
      ((l.flatMap g).map F).prod = (l.map fun x => ((g x).map F).prod).prod := by
    intro l g F
    induction l with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]
  have hrhs : ((listOfMultiIndex A α).map fun v => ∑ a : Fin j, (m a : ℂ) * v a).prod =
      ∏ b : Fin j, (∑ a : Fin j, (m a : ℂ) * A a b) ^ α b := by
    dsimp only [listOfMultiIndex]
    rw [hpf (List.finRange j) (fun b => List.replicate (α b) (fun a => A a b))
      (fun v => ∑ a : Fin j, (m a : ℂ) * v a)]
    have hmap : ((List.finRange j).map fun b =>
        ((List.replicate (α b) (fun a => A a b)).map fun v => ∑ a : Fin j, (m a : ℂ) * v a).prod) =
        (List.finRange j).map fun b => (∑ a : Fin j, (m a : ℂ) * A a b) ^ α b := by
      refine List.map_congr_left fun b _ => ?_
      rw [List.map_replicate, List.prod_replicate]
    rw [hmap, ← Fin.prod_univ_def]
  exact hrhs.symm

/-- `𝔮 ≤ laurPointIdeal t ht`인 소이데알 `𝔮 : Ideal (LaurPoly j)`가 모든 좌표 `a`에 대해
`u_a^D - (t a)^D ∈ 𝔮` (`D ≥ 1`)를 포함하면 `𝔮 = laurPointIdeal t ht`이다! -/
lemma laurQuot_isMaximal_of_power_in_ideal {j D : ℕ} (hD : 1 ≤ D)
    (t : Fin j → ℂ) (ht : ∀ a, t a ≠ 0)
    (𝔮 : Ideal (LaurPoly j)) [𝔮.IsPrime]
    (hle : 𝔮 ≤ laurPointIdeal t ht)
    (hpow : ∀ a : Fin j,
      AddMonoidAlgebra.single (Pi.single a (D : ℤ)) (1 : ℂ) -
        AddMonoidAlgebra.single 0 ((t a) ^ (D : ℤ)) ∈ 𝔮) :
    𝔮 = laurPointIdeal t ht := by
  let Q := LaurPoly j ⧸ 𝔮
  let mk : LaurPoly j →ₐ[ℂ] Q := Ideal.Quotient.mkₐ ℂ 𝔮
  have hmk_eq : ∀ f : LaurPoly j, mk f = Ideal.Quotient.mk 𝔮 f := fun _ => rfl
  have hpow_eq : ∀ (a : Fin j),
      (mk (AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : ℂ))) ^ D =
        algebraMap ℂ Q ((t a) ^ D) := fun a => by
    have hpow_single : (AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : ℂ) : LaurPoly j) ^ D =
        AddMonoidAlgebra.single (Pi.single a (D : ℤ)) (1 : ℂ) := by
      clear hpow hle ht hD
      induction D with
      | zero =>
        simp only [pow_zero, Nat.cast_zero, Pi.single_zero, AddMonoidAlgebra.one_def]
      | succ d ih =>
        rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1; ext i; by_cases hi : i = a
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
    rw [← map_pow, hpow_single]
    have hmem : AddMonoidAlgebra.single (Pi.single a (D : ℤ)) (1 : ℂ) -
        AddMonoidAlgebra.single 0 ((t a) ^ D) ∈ 𝔮 := by
      simpa only [zpow_natCast] using hpow a
    have hzero : mk (AddMonoidAlgebra.single (Pi.single a (D : ℤ)) (1 : ℂ) -
        AddMonoidAlgebra.single 0 ((t a) ^ D)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [map_sub, sub_eq_zero] at hzero
    rw [hzero, ← laur_algebraMap_eq_single]
    exact mk.commutes ((t a) ^ D)
  have hxa_int : ∀ a : Fin j, IsIntegral ℂ (mk (AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : ℂ))) := fun a => by
    refine ⟨Polynomial.X ^ D - Polynomial.C ((t a) ^ D), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by omega)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hpow_eq a, sub_self]
  have hxainv_int : ∀ a : Fin j, IsIntegral ℂ (mk (AddMonoidAlgebra.single (Pi.single a (-1 : ℤ)) (1 : ℂ))) := fun a => by
    have hmul1 : mk (AddMonoidAlgebra.single (Pi.single a (-1 : ℤ)) (1 : ℂ)) *
        mk (AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : ℂ)) = 1 := by
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
      have h0 : Pi.single (M := fun _ => ℤ) a (-1 : ℤ) + Pi.single (M := fun _ => ℤ) a (1 : ℤ) = 0 := by
        ext i; by_cases hi : i = a
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
      rw [h0, ← AddMonoidAlgebra.one_def, map_one]
    have hpow_inv : (mk (AddMonoidAlgebra.single (Pi.single a (-1 : ℤ)) (1 : ℂ))) ^ D =
        algebraMap ℂ Q (((t a) ^ D)⁻¹) := by
      have hprod : (mk (AddMonoidAlgebra.single (Pi.single a (-1 : ℤ)) (1 : ℂ))) ^ D *
          algebraMap ℂ Q ((t a) ^ D) = 1 := by
        rw [← hpow_eq a, ← mul_pow, hmul1, one_pow]
      have h1 := congrArg (· * algebraMap ℂ Q (((t a) ^ D)⁻¹)) hprod
      rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero D (ht a)), map_one, mul_one, one_mul] at h1
      exact h1
    refine ⟨Polynomial.X ^ D - Polynomial.C (((t a) ^ D)⁻¹), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by omega)
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hpow_inv, sub_self]
  have hall_int : Algebra.IsIntegral ℂ Q := by
    refine ⟨fun q => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [← hmk_eq, ← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
    refine IsIntegral.sum _ fun m _ => ?_
    have hmon : AddMonoidAlgebra.single m (f.coeff m) =
        algebraMap ℂ (LaurPoly j) (f.coeff m) *
          ∏ a : Fin j, (if 0 ≤ m a then
            (AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : ℂ) : LaurPoly j) ^ (m a).toNat
          else
            (AddMonoidAlgebra.single (Pi.single a (-1 : ℤ)) (1 : ℂ) : LaurPoly j) ^ (-m a).toNat) := by
      have hfac : ∀ a : Fin j,
          (if 0 ≤ m a then
            (AddMonoidAlgebra.single (Pi.single a (1 : ℤ)) (1 : ℂ) : LaurPoly j) ^ (m a).toNat
          else
            (AddMonoidAlgebra.single (Pi.single a (-1 : ℤ)) (1 : ℂ) : LaurPoly j) ^ (-m a).toNat) =
          AddMonoidAlgebra.single (Pi.single a (m a)) (1 : ℂ) := fun a => by
        have hpow_gen : ∀ (e : ℤ) (k : ℕ),
            (AddMonoidAlgebra.single (Pi.single a e) (1 : ℂ) : LaurPoly j) ^ k =
            AddMonoidAlgebra.single (Pi.single a ((k : ℤ) * e)) (1 : ℂ) := by
          intro e k
          induction k with
          | zero => simp [AddMonoidAlgebra.one_def]
          | succ k ih =>
            rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one]
            congr 1; ext i; by_cases hi : i = a
            · subst hi; simp; ring
            · simp [Pi.single_eq_of_ne hi]
        split_ifs with hnn
        · rw [hpow_gen 1 _, mul_one, Int.toNat_of_nonneg hnn]
        · rw [hpow_gen (-1) _, mul_neg_one, Int.toNat_of_nonneg (by omega), neg_neg]
      simp_rw [hfac, laurSingle_prod, Finset.prod_const_one, laur_algebraMap_eq_single,
        AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      congr 1; ext a
      simp only [Finset.sum_apply, Pi.single_apply]
      rw [Finset.sum_eq_single a (fun b _ hne => if_neg (Ne.symm hne)) (fun h => absurd (Finset.mem_univ a) h),
        if_pos rfl]
    rw [hmon, map_mul, mk.commutes, map_prod]
    refine IsIntegral.mul isIntegral_algebraMap (IsIntegral.prod _ fun a _ => ?_)
    split_ifs
    · exact (hxa_int a).pow _
    · exact (hxainv_int a).pow _
  haveI : IsDomain Q := Ideal.Quotient.isDomain 𝔮
  have hQ_field : IsField Q :=
    (Algebra.IsIntegral.isField_iff_isField (R := ℂ) (S := Q)
      (RingHom.injective (algebraMap ℂ Q))).mp (Field.toIsField ℂ)
  have hmax : 𝔮.IsMaximal := (Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔮).mpr hQ_field
  have hpt_ne_top : laurPointIdeal t ht ≠ ⊤ := by
    intro htop
    have h1 : (1 : LaurPoly j) ∈ laurPointIdeal t ht := by rw [htop]; exact Submodule.mem_top
    have h0 : laurEval t ht 1 = 0 := h1
    rw [map_one] at h0
    exact one_ne_zero h0
  exact hmax.eq_of_le hpt_ne_top hle

/-- `A' : M_{j × n}(ℤ)`의 부분행렬 `A'_f`가 비특이이면, `b`가 `A'`의 `ℂ`-행공간에 속할 때
자동으로 `ℚ`-행공간에도 속한다! -/
lemma rat_sol_of_complex_sol {j n : ℕ} (A' : Matrix (Fin j) (Fin n) ℤ)
    (b : Fin n → ℤ) (f : Fin j → Fin n) (hdet : (A'.submatrix id f).det ≠ 0)
    (c : Fin j → ℂ) (hc : ∀ i : Fin n, (b i : ℂ) = ∑ a : Fin j, c a * (A' a i : ℂ)) :
    ∃ q : Fin j → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ a : Fin j, q a * (A' a i : ℚ) := by
  let Mq : Matrix (Fin j) (Fin j) ℚ := (A'.submatrix id f).map (Int.cast : ℤ → ℚ)
  have hMq_det : IsUnit Mq.det := by
    rw [isUnit_iff_ne_zero, show Mq.det = ((A'.submatrix id f).det : ℚ) from
      (RingHom.map_det (Int.castRingHom ℚ) _).symm]
    exact Int.cast_ne_zero.mpr hdet
  let q : Fin j → ℚ := (fun a => (b (f a) : ℚ)) ᵥ* Mq⁻¹
  have hc_eq : ∀ a : Fin j, c a = (q a : ℂ) := by
    let Mc : Matrix (Fin j) (Fin j) ℂ := Mq.map (Rat.cast : ℚ → ℂ)
    have hMc_eq : ∀ a₁ a₂ : Fin j, Mc a₁ a₂ = (A' a₁ (f a₂) : ℂ) := fun a₁ a₂ => by
      simp [Mc, Mq]
    have hinv_eq : Mq * Mq⁻¹ = 1 := Matrix.mul_nonsing_inv Mq hMq_det
    have hinv_c : Mc * (Mq⁻¹.map (Rat.cast : ℚ → ℂ)) = 1 := by
      have h1 := congrArg (Matrix.map · (Rat.cast : ℚ → ℂ)) hinv_eq
      have hmul : (Mq * Mq⁻¹).map (Rat.cast : ℚ → ℂ) =
          Mq.map (Rat.cast : ℚ → ℂ) * Mq⁻¹.map (Rat.cast : ℚ → ℂ) := by
        ext a₁ a₂; simp [Matrix.mul_apply]
      have hone : (1 : Matrix (Fin j) (Fin j) ℚ).map (Rat.cast : ℚ → ℂ) = 1 := by
        ext a₁ a₂; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [hmul, hone] at h1
      exact h1
    have hvec : c ᵥ* Mc = fun a => (b (f a) : ℂ) := by
      ext a
      simp only [Matrix.vecMul, dotProduct, hMc_eq]
      exact (hc (f a)).symm
    have h2 := congrArg (· ᵥ* (Mq⁻¹.map (Rat.cast : ℚ → ℂ))) hvec
    rw [Matrix.vecMul_vecMul, hinv_c, Matrix.vecMul_one] at h2
    intro a
    have ha := congrFun h2 a
    rw [ha]
    simp only [q, Matrix.vecMul, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_intCast]
  refine ⟨q, fun i => ?_⟩
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_intCast, hc i, Rat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Rat.cast_mul, Rat.cast_intCast, hc_eq a]

/-- 비영 벡터 `d : Fin j → ℂ`에 대해 첫 `j - 1`개 열이 `d⊥`에 놓이고 행렬식이 단원(`±1`)인
`j × j` 복소 행렬 `A_mat`의 명시적 구성! -/
lemma exists_hyperplane_basis_matrix {j : ℕ} (hj : 1 ≤ j) (d : Fin j → ℂ) (hd : d ≠ 0) :
    ∃ A_mat : Matrix (Fin j) (Fin j) ℂ,
      IsUnit A_mat.det ∧
      ∀ k : Fin j, k.val < j - 1 → ∑ a : Fin j, d a * A_mat a k = 0 := by
  classical
  have hex : ∃ a₀ : Fin j, d a₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hd (funext hall)
  obtain ⟨a₀, ha₀⟩ := hex
  let last : Fin j := ⟨j - 1, by omega⟩
  let σ : Equiv.Perm (Fin j) := Equiv.swap a₀ last
  -- Construct `L` lower triangular with 1s on diagonal: `L i k = if i = k then 1 else if i = last then -d (σ k) / d a₀ else 0`!
  let L : Matrix (Fin j) (Fin j) ℂ := Matrix.of fun i k =>
    if i = k then 1 else if i = last then -(d (σ k) / d a₀) else 0
  have hLt_upper : Lᵀ.BlockTriangular id := by
    intro i k hik
    change k < i at hik
    dsimp only [Matrix.transpose_apply, L, Matrix.of_apply]
    have hne : k ≠ i := ne_of_lt hik
    have hne_last : k ≠ last := by
      intro h; subst h
      have h1 : last.val < i.val := hik
      have h2 := i.isLt
      dsimp only [last] at h1
      omega
    rw [if_neg hne, if_neg hne_last]
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hLt_upper]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [L]
  -- Define `A_mat := L.submatrix σ id` (so `A_mat a k = L (σ a) k`)!
  let A_mat : Matrix (Fin j) (Fin j) ℂ := L.submatrix σ id
  have hA_det : IsUnit A_mat.det := by
    rw [Matrix.det_permute, hL_det, mul_one]
    exact isUnit_iff_ne_zero.mpr (by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])
  refine ⟨A_mat, hA_det, fun k hk => ?_⟩
  have hk_ne_last : k ≠ last := fun h => by subst h; dsimp [last] at hk; omega
  -- Evaluate `∑ a, d a * L (σ a) k` by reindexing via `σ` (`a = σ i`, since `σ` is an involution `σ (σ i) = i`)!
  have hsum_eq : ∑ a : Fin j, d a * A_mat a k = ∑ i : Fin j, d (σ i) * L i k := by
    refine Fintype.sum_equiv σ _ _ fun a => ?_
    simp [A_mat, σ, Equiv.swap_apply_self]
  rw [hsum_eq]
  have hterm : ∀ i : Fin j, d (σ i) * L i k =
      (if i = k then d (σ k) else 0) + (if i = last then -(d a₀ * (d (σ k) / d a₀)) else 0) := fun i => by
    dsimp only [L, Matrix.of_apply]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl, if_pos rfl, if_neg hk_ne_last, mul_one, add_zero]
    · by_cases hil : i = last
      · subst hil
        have hσl : σ last = a₀ := Equiv.swap_apply_right a₀ last
        rw [if_neg hik, if_pos rfl, if_neg hik, if_pos rfl, hσl, zero_add, mul_neg]
      · rw [if_neg hik, if_neg hil, if_neg hik, if_neg hil, mul_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp [ha₀]
  ring

set_option maxHeartbeats 600000 in
/-- 보조: 포화 격자 `Λ_H = span {U (castLE a)}` (`U ∈ GL_r(ℤ)`)과 유한 개의 점 `pts_list : Fin K → (Fin r → ℂ)`,
대응 다항식 `F_list : Fin K → LaurPoly r` (`F_list k ∉ cosetIdeal Λ_H (pts_list k)`)에 대해,
`h₀ ∈ H̃` (`∀ m ∈ Λ_H, ∏ u, (h₀ u)^(m u) = 1`)가 존재하여 모든 `k`에 대해
`laurEval (h₀ * pts_list k) _ (F_list k) ≠ 0`이다! -/
lemma exists_generic_slice_point {r j K : ℕ} (hj_le_r : j ≤ r)
    (Λ_H : Submodule ℤ (Fin r → ℤ))
    (U : Matrix (Fin r) (Fin r) ℤ) (hU : IsUnit U.det)
    (hΛ_U : Λ_H = Submodule.span ℤ (Set.range fun a : Fin j => U (Fin.castLE hj_le_r a)))
    (pts_list : Fin K → (Fin r → ℂ)) (hpts_nz : ∀ k u, pts_list k u ≠ 0)
    (F_list : Fin K → LaurPoly r)
    (hF_not : ∀ k : Fin K, F_list k ∉ cosetIdeal Λ_H (pts_list k) (hpts_nz k)) :
    ∃ (h₀ : Fin r → ℂ) (hh₀ : ∀ u, h₀ u ≠ 0),
      (∀ m ∈ Λ_H, ∏ u : Fin r, (h₀ u) ^ (m u) = 1) ∧
      ∀ k : Fin K,
        laurEval (fun u => h₀ u * pts_list k u)
          (fun u => mul_ne_zero (hh₀ u) (hpts_nz k u)) (F_list k) ≠ 0 := by
  let B_H : Matrix (Fin j) (Fin r) ℤ := Matrix.of fun a u => U (Fin.castLE hj_le_r a) u
  let M_H : Matrix (Fin r) (Fin (r - j)) ℤ :=
    Matrix.of fun u l => U⁻¹ u ⟨j + l.val, by omega⟩
  have hUMH : ∀ f : LaurPoly r, laurMonomialHom M_H (laurMonomialHom U f) = coordProj r j hj_le_r f := by
    intro f
    rw [laurMonomialHom_comp]
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
    simp only [Finsupp.sum, map_sum, laurMonomialHom_single, coordProj_single]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1; ext l
    have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
    have hcol : ∀ i : Fin r, (U * M_H) i l = if i = ⟨j + l.val, by omega⟩ then 1 else 0 := fun i => by
      change (∑ u : Fin r, U i u * U⁻¹ u ⟨j + l.val, by omega⟩) = _
      have h := congrFun (congrFun hUU i) ⟨j + l.val, by omega⟩
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    change (∑ i : Fin r, m i * (U * M_H) i l) = m ⟨j + l.val, by omega⟩
    simp_rw [hcol]
    rw [Finset.sum_eq_single ⟨j + l.val, by omega⟩]
    · simp
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let F_k (k : Fin K) : LaurPoly (r - j) :=
    laurMonomialHom M_H (laurTrans (pts_list k) (hpts_nz k) (F_list k))
  have hFk_ne : ∀ k : Fin K, F_k k ≠ 0 := by
    intro k h0
    let e_k : LaurPoly r ≃ₐ[ℂ] LaurPoly r :=
      (laurMonomialEquiv U hU).trans (laurTrans (pts_list k) (hpts_nz k)).symm
    have hproj0 : coordProj r j hj_le_r (e_k.symm (F_list k)) = 0 := by
      rw [← hUMH]
      have h1 : laurMonomialHom U (e_k.symm (F_list k)) =
          laurTrans (pts_list k) (hpts_nz k) (F_list k) := by
        change laurMonomialHom U (laurMonomialHom U⁻¹ (laurTrans (pts_list k) (hpts_nz k) (F_list k))) = _
        rw [laurMonomialHom_comp, Matrix.nonsing_inv_mul U hU, laurMonomialHom_one]
      rw [h1]
      exact h0
    have hmem_coord : e_k.symm (F_list k) ∈ coordIdeal r j hj_le_r := by
      rw [coordIdeal_eq_ker_coordProj]
      exact hproj0
    have hmap_le : Ideal.map e_k.toRingHom (coordIdeal r j hj_le_r) ≤ cosetIdeal Λ_H (pts_list k) (hpts_nz k) := by
      rw [Ideal.map_le_iff_le_comap, coordIdeal, Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      have hcoe : e_k.toRingHom (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj_le_r a) (1 : ℤ)) (1 : ℂ) - 1) =
          (laurTrans (pts_list k) (hpts_nz k)).symm
            (laurMonomialHom U (AddMonoidAlgebra.single (Pi.single (Fin.castLE hj_le_r a) (1 : ℤ)) (1 : ℂ) - 1)) :=
        AlgEquiv.trans_apply _ _ _
      rw [hcoe, map_sub, map_one, laurMonomialHom_single, map_sub, map_one, laurTrans_symm_apply,
        laurTransHom_single, one_mul]
      have hrow : Pi.single (Fin.castLE hj_le_r a) (1 : ℤ) ᵥ* U = U (Fin.castLE hj_le_r a) := by
        ext u
        simp only [Matrix.vecMul, dotProduct]
        rw [Finset.sum_eq_single (Fin.castLE hj_le_r a)
          (fun x _ hne => by simp [Pi.single_eq_of_ne hne])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      rw [hrow]
      have hmem_Λ : U (Fin.castLE hj_le_r a) ∈ Λ_H := by
        rw [hΛ_U]; exact Submodule.subset_span ⟨a, rfl⟩
      have hfac : AddMonoidAlgebra.single (U (Fin.castLE hj_le_r a))
          (∏ u : Fin r, (pts_list k u)⁻¹ ^ (U (Fin.castLE hj_le_r a) u)) - 1 =
          AddMonoidAlgebra.single 0 (∏ u : Fin r, (pts_list k u)⁻¹ ^ (U (Fin.castLE hj_le_r a) u)) *
            (AddMonoidAlgebra.single (U (Fin.castLE hj_le_r a)) (1 : ℂ) -
              AddMonoidAlgebra.single 0 (∏ u : Fin r, (pts_list k u) ^ (U (Fin.castLE hj_le_r a) u))) := by
        rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          zero_add, zero_add, mul_one, ← Finset.prod_mul_distrib]
        congr 1
        have h1 : ∀ u : Fin r, (pts_list k u)⁻¹ ^ (U (Fin.castLE hj_le_r a) u) *
            (pts_list k u) ^ (U (Fin.castLE hj_le_r a) u) = 1 := fun u => by
          rw [inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ (hpts_nz k u))]
        simp_rw [h1, Finset.prod_const_one]
        exact AddMonoidAlgebra.one_def.symm
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨U (Fin.castLE hj_le_r a), hmem_Λ, rfl⟩)
    have hF_in : F_list k ∈ cosetIdeal Λ_H (pts_list k) (hpts_nz k) := by
      have h1 := hmap_le (Ideal.mem_map_of_mem e_k.toRingHom hmem_coord)
      have h2 : e_k.toRingHom (e_k.symm (F_list k)) = F_list k := e_k.apply_symm_apply _
      rwa [h2] at h1
    exact hF_not k hF_in
  let F_prod : LaurPoly (r - j) := ∏ k : Fin K, F_k k
  have hFprod_ne : F_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hFk_ne k
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := exists_laurEval_ne_zero hFprod_ne
  let h₀ : Fin r → ℂ := fun u => ∏ l : Fin (r - j), (v₀ l) ^ (M_H u l)
  have hh₀ : ∀ u : Fin r, h₀ u ≠ 0 := fun u =>
    Finset.prod_ne_zero_iff.mpr fun l _ => zpow_ne_zero _ (hv₀ l)
  refine ⟨h₀, hh₀, ?_, ?_⟩
  · have hB_one : ∀ a : Fin j, ∏ u : Fin r, (h₀ u) ^ (B_H a u) = 1 := fun a => by
      have h1 : ∀ u : Fin r, (h₀ u) ^ (B_H a u) = ∏ l : Fin (r - j), (v₀ l) ^ (B_H a u * M_H u l) := fun u => by
        dsimp only [h₀]
        rw [laur_prod_zpow]
        refine Finset.prod_congr rfl fun l _ => by rw [← zpow_mul, mul_comm]
      simp_rw [h1]
      rw [Finset.prod_comm]
      refine Finset.prod_eq_one fun l _ => ?_
      rw [← laur_zpow_sum (hv₀ l)]
      have h0 : ∑ u : Fin r, B_H a u * M_H u l = 0 := by
        have hUU := congrFun (congrFun (Matrix.mul_nonsing_inv U hU) (Fin.castLE hj_le_r a)) ⟨j + l.val, by omega⟩
        have hne : Fin.castLE hj_le_r a ≠ (⟨j + l.val, by omega⟩ : Fin r) := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simpa [Matrix.mul_apply, Matrix.one_apply, hne, B_H, M_H] using hUU
      rw [h0, zpow_zero]
    intro m hm
    rw [hΛ_U, Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c, rfl⟩ := hm
    have h1 : ∀ u : Fin r, (h₀ u) ^ ((∑ a : Fin j, c a • U (Fin.castLE hj_le_r a)) u) =
        ∏ a : Fin j, (h₀ u) ^ (c a * B_H a u) := fun u => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact laur_zpow_sum (hh₀ u) Finset.univ (fun a => c a * B_H a u)
    simp_rw [h1]
    rw [Finset.prod_comm]
    refine Finset.prod_eq_one fun a _ => ?_
    have h2 : (∏ u : Fin r, (h₀ u) ^ (c a * B_H a u)) = (∏ u : Fin r, (h₀ u) ^ (B_H a u)) ^ (c a) := by
      rw [laur_prod_zpow]
      refine Finset.prod_congr rfl fun u _ => by rw [← zpow_mul, mul_comm]
    rw [h2, hB_one a, one_zpow]
  · intro k
    dsimp only [F_prod] at hv₀_ne
    rw [map_prod] at hv₀_ne
    have hk := Finset.prod_ne_zero_iff.mp hv₀_ne k (Finset.mem_univ k)
    dsimp only [F_k] at hk
    rw [laurEval_laurMonomialHom, laurEval_laurTrans] at hk
    have hpt : (fun u => pts_list k u * ∏ l : Fin (r - j), (v₀ l) ^ (M_H u l)) =
        fun u => h₀ u * pts_list k u := funext fun u => mul_comm _ _
    simpa only [hpt] using hk

set_option maxHeartbeats 1200000 in
/-- **핵심 정리 39C2.5 (가중 토러스 다중도 추정 주 정리 — `weighted_torus_multiplicity_estimate`)**:
계수 `r` 격자 `Λ = rowspace_ℤ(A) ⊆ ℤ^n`의 가중 $\ell_2$-공 `B_w(R_ball)` 위에 지지된
비영 로랑 다항식 `P : LaurPoly n`이 곱셈적으로 독립인 점 `γ ∈ (ℂ×)^n`의 거듭제곱 `γ^s` (`s < H₁`)에서
초평면 `W = b⊥` 방향의 길이 `< T₁` 오일러 미분까지 모두 소멸할 때,
`Λ` 안에 계수 `j` (`1 ≤ j ≤ r`) 부분격자 기저행렬 `A' : M_{j × n}(ℤ)`가 존재하여
(`D₀ := ⌈√j · R_ball⌉₊`):
1. `b ∉ rowspace_ℚ(A')` (일반 장애):
   $$\sqrt{\operatorname{weightedCovolSq}(w, A')} \cdot h_{\mathrm{step}} \cdot M^j
     \le 2^{n/2 + j} \cdot D_0^j,$$
2. 또는 `b ∈ rowspace_ℚ(A')` (`b`-포함 장애):
   $$\sqrt{\operatorname{weightedCovolSq}(w, A')} \cdot h_{\mathrm{step}} \cdot M^{j - 1}
     \le 2^{n/2 + j} \cdot D_0^j!$$ -/
theorem weighted_torus_multiplicity_estimate {n r h_step M H₁ T₁ : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hh : 1 ≤ h_step) (hM : 1 ≤ M)
    (hH₁ : r * h_step + 1 ≤ H₁) (hT₁ : r * M + 1 ≤ T₁)
    (w : Fin n → ℕ) (hw : ∀ i, 1 ≤ w i)
    (A : Matrix (Fin r) (Fin n) ℤ)
    (hA_ind : LinearIndependent ℚ (fun u : Fin r => fun i : Fin n => (A u i : ℚ)))
    (b : Fin n → ℤ) (hb : b ≠ 0)
    (γ : Fin n → ℂ) (hγ : ∀ i, γ i ≠ 0)
    (hγ_ind : ∀ m : Fin n → ℤ, (∏ i : Fin n, (γ i) ^ (m i)) = 1 → m = 0)
    (R_ball : ℝ) (hR_pos : 0 < R_ball)
    (P : LaurPoly n) (hP : P ≠ 0)
    (hP_supp : ∀ m ∈ P.coeff.support,
      (∃ c : Fin r → ℤ, m = c ᵥ* A) ∧
      ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤ R_ball ^ 2)
    (hvan : ∀ s < H₁, ∀ vs : List (Fin n → ℂ), vs.length < T₁ →
      (∀ v ∈ vs, ∑ i : Fin n, (b i : ℂ) * v i = 0) →
      laurEval (fun i => (γ i) ^ (s : ℤ)) (fun i => zpow_ne_zero _ (hγ i))
        (laurListDeriv vs P) = 0) :
    ∃ (j : ℕ) (A' : Matrix (Fin j) (Fin n) ℤ),
      1 ≤ j ∧ j ≤ r ∧
      (∀ a : Fin j, ∃ c : Fin r → ℤ, A' a = c ᵥ* A) ∧
      LinearIndependent ℚ (fun a : Fin j => fun i : Fin n => (A' a i : ℚ)) ∧
      let D₀ : ℕ := ⌈Real.sqrt (j : ℝ) * R_ball⌉₊
      ((Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M : ℝ) ^ j ≤
          (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j) ∨
       ((∃ q : Fin j → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ a : Fin j, q a * (A' a i : ℚ)) ∧
        Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M : ℝ) ^ (j - 1) ≤
          (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j)) := by
  classical
  -- Step 1: Pull back `P` to `Ptilde : LaurPoly r` along `laurMonomialHom A`!
  have hA_inj : Function.Injective (fun c : Fin r → ℤ => c ᵥ* A) := by
    intro c₁ c₂ heq
    change c₁ ᵥ* A = c₂ ᵥ* A at heq
    have hdiff : (c₁ - c₂) ᵥ* A = 0 := by rw [Matrix.sub_vecMul, heq, sub_self]
    have hlin : ∑ u : Fin r, ((c₁ u - c₂ u : ℤ) : ℚ) • (fun i : Fin n => (A u i : ℚ)) = 0 := by
      ext i
      have hi := congrFun hdiff i
      simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact_mod_cast hi
    have h0 := Fintype.linearIndependent_iff.mp hA_ind _ hlin
    ext u
    have hu : (c₁ u : ℚ) - (c₂ u : ℚ) = 0 := by simpa using h0 u
    exact_mod_cast sub_eq_zero.mp hu
  let pullExp (m : Fin n → ℤ) : Fin r → ℤ :=
    if h : ∃ c : Fin r → ℤ, m = c ᵥ* A then h.choose else 0
  have hpull_eq : ∀ m ∈ P.coeff.support, pullExp m ᵥ* A = m := fun m hm => by
    dsimp only [pullExp]
    rw [dif_pos (hP_supp m hm).1]
    exact (hP_supp m hm).1.choose_spec.symm
  let Ptilde : LaurPoly r :=
    ∑ m ∈ P.coeff.support, AddMonoidAlgebra.single (pullExp m) (P.coeff m)
  have hPtilde_map : laurMonomialHom A Ptilde = P := by
    dsimp only [Ptilde]
    rw [map_sum]
    calc ∑ m ∈ P.coeff.support, laurMonomialHom A (AddMonoidAlgebra.single (pullExp m) (P.coeff m))
        = ∑ m ∈ P.coeff.support, AddMonoidAlgebra.single m (P.coeff m) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [laurMonomialHom_single, hpull_eq m hm]
      _ = P := AddMonoidAlgebra.sum_coeff_single P
  have hPtilde_ne : Ptilde ≠ 0 := fun h0 => hP (by rw [← hPtilde_map, h0, map_zero])
  have hPtilde_supp : ∀ c ∈ Ptilde.coeff.support, c ᵥ* A ∈ P.coeff.support := fun c hc => by
    have hcsum : ∀ (S : Finset (Fin n → ℤ)) (g : (Fin n → ℤ) → LaurPoly r),
        (∑ m ∈ S, g m).coeff c = ∑ m ∈ S, (g m).coeff c := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | insert x t hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    rw [Finsupp.mem_support_iff] at hc
    dsimp only [Ptilde] at hc
    rw [hcsum] at hc
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    have hcm : pullExp m = c := by by_contra h; exact hne (if_neg h)
    rw [← hcm, hpull_eq m hm]
    exact hm
  -- Step 2: Set up `γtilde` and `Wtilde` on `Fin r`, verify vanishing, and run `philippon_torus_descent`!
  let γtilde : Fin r → ℂ := fun u => ∏ i : Fin n, (γ i) ^ (A u i)
  have hγtilde : ∀ u : Fin r, γtilde u ≠ 0 := fun u =>
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hγ i)
  let bPerp : Submodule ℂ (Fin n → ℂ) :=
    { carrier := { v | ∑ i : Fin n, (b i : ℂ) * v i = 0 }
      add_mem' := fun {x y} hx hy => by
        change ∑ i : Fin n, (b i : ℂ) * (x i + y i) = 0
        simp_rw [mul_add, Finset.sum_add_distrib]; rw [hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c {x} hx => by
        change ∑ i : Fin n, (b i : ℂ) * (c * x i) = 0
        have : ∑ i : Fin n, (b i : ℂ) * (c * x i) = c * ∑ i : Fin n, (b i : ℂ) * x i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [this, hx, mul_zero] }
  let A_C : Matrix (Fin r) (Fin n) ℂ := A.map (Int.cast : ℤ → ℂ)
  let Wtilde : Submodule ℂ (Fin r → ℂ) := bPerp.map A_C.mulVecLin
  have hvan_tilde : ∀ s < H₁, ∀ ws : List (Fin r → ℂ), ws.length < T₁ →
      (∀ w ∈ ws, w ∈ Wtilde) →
      laurEval (fun u => (γtilde u) ^ (s : ℤ)) (fun u => zpow_ne_zero _ (hγtilde u))
        (laurListDeriv ws Ptilde) = 0 := by
    intro s hs ws hws_len hws_W
    -- Lift each `w ∈ ws` to `v ∈ bPerp` with `A_C *ᵥ v = w`!
    have hex_lift : ∀ w : Fin r → ℂ, w ∈ Wtilde →
        ∃ v : Fin n → ℂ, (∑ i : Fin n, (b i : ℂ) * v i = 0) ∧
          (fun u => ∑ i : Fin n, (A u i : ℂ) * v i) = w := fun w hw => by
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    let liftW (w : Fin r → ℂ) : Fin n → ℂ :=
      if h : w ∈ Wtilde then (hex_lift w h).choose else 0
    let vs : List (Fin n → ℂ) := ws.map liftW
    have hvs_len : vs.length < T₁ := by simpa [vs] using hws_len
    have hvs_b : ∀ v ∈ vs, ∑ i : Fin n, (b i : ℂ) * v i = 0 := by
      intro v hv
      rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
      dsimp only [liftW]
      rw [dif_pos (hws_W w hw)]
      exact (hex_lift w (hws_W w hw)).choose_spec.1
    have hvs_map : (vs.map fun v u => ∑ i : Fin n, (A u i : ℂ) * v i) = ws := by
      dsimp only [vs]
      rw [List.map_map]
      have hcongr : ∀ w ∈ ws, (fun u => ∑ i : Fin n, (A u i : ℂ) * liftW w i) = w := fun w hw => by
        dsimp only [liftW]
        rw [dif_pos (hws_W w hw)]
        exact (hex_lift w (hws_W w hw)).choose_spec.2
      exact (List.map_congr_left hcongr).trans (List.map_id ws)
    have h0 := hvan s hs vs hvs_len hvs_b
    rw [← hPtilde_map, laurListDeriv_laurMonomialHom, hvs_map, laurEval_laurMonomialHom] at h0
    have hγs_eq : (fun u : Fin r => ∏ i : Fin n, ((γ i) ^ (s : ℤ)) ^ (A u i)) =
        fun u : Fin r => (γtilde u) ^ (s : ℤ) := funext fun u => by
      dsimp only [γtilde]
      rw [laur_prod_zpow]
      refine Finset.prod_congr rfl fun i _ => by rw [← zpow_mul, ← zpow_mul, mul_comm]
    have hcongr_eval : laurEval (fun u : Fin r => ∏ i : Fin n, ((γ i) ^ (s : ℤ)) ^ (A u i))
        (fun u => Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (zpow_ne_zero _ (hγ i)))
        (laurListDeriv ws Ptilde) =
        laurEval (fun u => (γtilde u) ^ (s : ℤ)) (fun u => zpow_ne_zero _ (hγtilde u))
          (laurListDeriv ws Ptilde) := by
      simp_rw [hγs_eq]
    rwa [hcongr_eval] at h0
  obtain ⟨Λ_H, x₀, hx₀, G, hsat, hj_pos, hj_le_r, hG_supp, hG_prop⟩ :=
    philippon_torus_descent hr hh hM hH₁ hT₁ Ptilde hPtilde_ne γtilde hγtilde Wtilde hvan_tilde
  -- Step 3: Get unimodular basis `U ∈ GL_r(ℤ)` of `Λ_H`, set `B_H` (top `j` rows) and `A' := B_H * A`!
  obtain ⟨j', hj'_le, U, hU, hΛ_U⟩ := exists_unimodular_basis_of_saturated Λ_H hsat
  have hj'_eq : j' = Module.finrank ℤ Λ_H := by
    let rows : Fin j' → Λ_H := fun a => ⟨U (Fin.castLE hj'_le a), by
      rw [hΛ_U]; exact Submodule.subset_span ⟨a, rfl⟩⟩
    have hli : LinearIndependent ℤ rows := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hU_vec : (fun k : Fin r => if h : k.val < j' then c ⟨k.val, h⟩ else 0) ᵥ* U = 0 := by
        ext u
        have hu := congrFun (congrArg Subtype.val hc) u
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, rows] at hu
        calc ∑ k : Fin r, (if h : k.val < j' then c ⟨k.val, h⟩ else 0) * U k u
            = ∑ k ∈ (Finset.univ : Finset (Fin j')).image (Fin.castLE hj'_le),
                (if h : k.val < j' then c ⟨k.val, h⟩ else 0) * U k u := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
              have hge : ¬ k.val < j' := fun hlt =>
                hk (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              simp [hge]
          _ = ∑ a : Fin j', c a * U (Fin.castLE hj'_le a) u := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun a _ => by simp [a.isLt]
              · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          _ = 0 := hu
      have h0 : (fun k : Fin r => if h : k.val < j' then c ⟨k.val, h⟩ else 0) = 0 := by
        have h1 := congrArg (· ᵥ* U⁻¹) hU_vec
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv U hU, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
        exact h1
      intro a
      have ha := congrFun h0 (Fin.castLE hj'_le a)
      simpa [a.isLt] using ha
    have hsp : ⊤ ≤ Submodule.span ℤ (Set.range rows) := by
      intro x _
      have hx : x.val ∈ Submodule.span ℤ (Set.range fun a : Fin j' => U (Fin.castLE hj'_le a)) :=
        hΛ_U ▸ x.property
      rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, Subtype.ext (by simpa [rows] using hc)⟩
    have hcard := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp)
    rw [Fintype.card_fin] at hcard
    exact hcard.symm
  subst hj'_eq
  let j : ℕ := Module.finrank ℤ Λ_H
  let B_H : Matrix (Fin j) (Fin r) ℤ := Matrix.of fun a u => U (Fin.castLE hj_le_r a) u
  let A' : Matrix (Fin j) (Fin n) ℤ := B_H * A
  have hA'_rows : ∀ a : Fin j, ∃ c : Fin r → ℤ, A' a = c ᵥ* A := fun a =>
    ⟨B_H a, by ext i; rfl⟩
  have hB_H_ind : LinearIndependent ℚ (fun a : Fin j => fun u : Fin r => (B_H a u : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let Uq : Matrix (Fin r) (Fin r) ℚ := U.map (Int.cast : ℤ → ℚ)
    have hUq_det : IsUnit Uq.det := by
      rw [isUnit_iff_ne_zero, show Uq.det = (U.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) U).symm]
      exact Int.cast_ne_zero.mpr hU.ne_zero
    have hvec : (fun k : Fin r => if h : k.val < j then c ⟨k.val, h⟩ else 0) ᵥ* Uq = 0 := by
      ext u
      have hu := congrFun hc u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hu
      calc ∑ k : Fin r, (if h : k.val < j then c ⟨k.val, h⟩ else 0) * Uq k u
          = ∑ k ∈ (Finset.univ : Finset (Fin j)).image (Fin.castLE hj_le_r),
              (if h : k.val < j then c ⟨k.val, h⟩ else 0) * Uq k u := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
            have hge : ¬ k.val < j := fun hlt =>
              hk (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hge]
        _ = ∑ a : Fin j, c a * (B_H a u : ℚ) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun a _ => by simp [j, a.isLt, Uq, B_H]
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        _ = 0 := hu
    have h0 : (fun k : Fin r => if h : k.val < j then c ⟨k.val, h⟩ else 0) = 0 := by
      have h1 := congrArg (· ᵥ* Uq⁻¹) hvec
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv Uq hUq_det, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
      exact h1
    intro a
    have ha := congrFun h0 (Fin.castLE hj_le_r a)
    simpa [a.isLt] using ha
  have hA'_ind : LinearIndependent ℚ (fun a : Fin j => fun i : Fin n => (A' a i : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : ∑ u : Fin r, (∑ a : Fin j, c a * (B_H a u : ℚ)) • (fun i : Fin n => (A u i : ℚ)) = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      calc ∑ u : Fin r, (∑ a : Fin j, c a * (B_H a u : ℚ)) * (A u i : ℚ)
          = ∑ u : Fin r, ∑ a : Fin j, c a * ((B_H a u : ℚ) * (A u i : ℚ)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin j, ∑ u : Fin r, c a * ((B_H a u : ℚ) * (A u i : ℚ)) := Finset.sum_comm
        _ = ∑ a : Fin j, c a * (A' a i : ℚ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            simp [A', Matrix.mul_apply]
        _ = 0 := hi
    have hu0 := Fintype.linearIndependent_iff.mp hA_ind _ hcomb
    have hB0 : ∑ a : Fin j, c a • (fun u : Fin r => (B_H a u : ℚ)) = 0 := by
      ext u; simpa [Finset.sum_apply] using hu0 u
    exact Fintype.linearIndependent_iff.mp hB_H_ind c hB0
  -- Step 4: Pick maximal `j × j` minor `f : Fin j → Fin n` of `weightedMatReal w A'` via Cauchy–Binet!
  have hj_le_n : j ≤ n := hj_le_r.trans hrn
  let Bw : Matrix (Fin j) (Fin n) ℝ := weightedMatReal w A'
  obtain ⟨f, hf_sm, hf_cb⟩ := exists_max_minor_sq_ge hj_le_n Bw
  let A'_f : Matrix (Fin j) (Fin j) ℤ := A'.submatrix id f
  let A_f : Matrix (Fin r) (Fin j) ℤ := Matrix.of fun u a => A u (f a)
  have hBHAf : B_H * A_f = A'_f := by
    ext a b; rfl
  have hBw_det_pos : 0 < (Bw * Bwᵀ).det :=
    (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA'_ind)).det_pos
  have hBw_det_cast : ((weightedGram w A').det : ℝ) = (Bw * Bwᵀ).det := by
    rw [← weightedGram_map_real w A']
    exact RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A')
  have hBw_covol : (weightedCovolSq w A' : ℝ) = (Bw * Bwᵀ).det := by
    unfold weightedCovolSq
    rw [← hBw_det_cast]
    have hnn : 0 ≤ (weightedGram w A').det := by
      have : (0 : ℝ) < ((weightedGram w A').det : ℝ) := hBw_det_cast.symm ▸ hBw_det_pos
      exact_mod_cast le_of_lt this
    have hnat : ((weightedGram w A').det.natAbs : ℤ) = (weightedGram w A').det :=
      Int.natAbs_of_nonneg hnn
    rw [← Int.cast_natCast, hnat]
  have hBw_sub_det : (Bw.submatrix id f).det = (A'_f.det : ℝ) * ∏ a : Fin j, (w (f a) : ℝ) := by
    have hfac : Bw.submatrix id f = (A'_f.map (Int.cast : ℤ → ℝ)) * Matrix.diagonal (fun a : Fin j => (w (f a) : ℝ)) := by
      ext a b
      simp only [Bw, weightedMatReal, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
        Matrix.mul_diagonal, Matrix.map_apply, A'_f]
      ring
    have hdet_map : (A'_f.map (Int.cast : ℤ → ℝ)).det = (A'_f.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) A'_f).symm
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal, hdet_map]
  have hA'_f_det_ne : A'_f.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_mul] at hBw_sub_det
    rw [hBw_sub_det, zero_pow two_ne_zero, mul_zero] at hf_cb
    linarith only [hBw_det_pos, hf_cb]
  -- Step 5: Build the `L = h_step * |det A'_f|` pairwise distinct fiber points `pts_s s`!
  let xs (s : Fin h_step) : Fin r → ℂ := fun u => (γtilde u) ^ (s.val : ℤ) * x₀ u
  have hxs_nz : ∀ s u, xs s u ≠ 0 := fun s u => mul_ne_zero (zpow_ne_zero _ (hγtilde u)) (hx₀ u)
  let c_s (s : Fin h_step) (a : Fin j) : ℂ := ∏ u : Fin r, (xs s u) ^ (B_H a u)
  have hc_s_nz : ∀ s a, c_s s a ≠ 0 := fun s a =>
    Finset.prod_ne_zero_iff.mpr fun u _ => zpow_ne_zero _ (hxs_nz s u)
  have hfib_ex : ∀ s : Fin h_step, ∃ F : Finset (Fin j → ℂ),
      F.card = A'_f.det.natAbs ∧
      ∀ t ∈ F, (∀ a, t a ≠ 0) ∧ ∀ a, (∏ b : Fin j, (t b) ^ (A'_f a b)) = c_s s a :=
    fun s => card_torus_isogeny_fiber_eq_natAbs_det A'_f hA'_f_det_ne (c_s s) (hc_s_nz s)
  let F_s (s : Fin h_step) : Finset (Fin j → ℂ) := (hfib_ex s).choose
  have hFs_card : ∀ s, (F_s s).card = A'_f.det.natAbs := fun s => (hfib_ex s).choose_spec.1
  have hFs_prop : ∀ s t, t ∈ F_s s → (∀ a, t a ≠ 0) ∧ ∀ a, (∏ b : Fin j, (t b) ^ (A'_f a b)) = c_s s a :=
    fun s t ht => (hfib_ex s).choose_spec.2 t ht
  have hFs_disj : ∀ s₁ s₂ : Fin h_step, s₁ ≠ s₂ → Disjoint (F_s s₁) (F_s s₂) := by
    intro s₁ s₂ hne
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    let a₀ : Fin j := ⟨0, hj_pos⟩
    have heq := ((hFs_prop s₁ t ht₁).2 a₀).symm.trans ((hFs_prop s₂ t ht₂).2 a₀)
    dsimp only [c_s, xs] at heq
    have hmul : ∀ s : Fin h_step,
        (∏ u : Fin r, ((γtilde u) ^ (s.val : ℤ) * x₀ u) ^ (B_H a₀ u)) =
        (∏ i : Fin n, (γ i) ^ ((s.val : ℤ) * A' a₀ i)) * (∏ u : Fin r, (x₀ u) ^ (B_H a₀ u)) := fun s => by
      simp_rw [mul_zpow, Finset.prod_mul_distrib]
      congr 1
      have h1 : ∀ u : Fin r, ((γtilde u) ^ (s.val : ℤ)) ^ (B_H a₀ u) =
          ∏ i : Fin n, (γ i) ^ ((s.val : ℤ) * (B_H a₀ u * A u i)) := fun u => by
        dsimp only [γtilde]
        rw [← zpow_mul, laur_prod_zpow]
        refine Finset.prod_congr rfl fun i _ => by rw [← zpow_mul]; congr 1; ring
      simp_rw [h1]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← laur_zpow_sum (hγ i)]
      congr 1
      change (∑ u : Fin r, (s.val : ℤ) * (B_H a₀ u * A u i)) = (s.val : ℤ) * (∑ u : Fin r, B_H a₀ u * A u i)
      rw [Finset.mul_sum]
    rw [hmul s₁, hmul s₂] at heq
    have hx0_prod_ne : (∏ u : Fin r, (x₀ u) ^ (B_H a₀ u)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ => zpow_ne_zero _ (hx₀ u)
    have hγ_eq := mul_right_cancel₀ hx0_prod_ne heq
    have hγ_one : ∏ i : Fin n, (γ i) ^ (((s₁.val : ℤ) - (s₂.val : ℤ)) * A' a₀ i) = 1 := by
      have hdiv : (∏ i : Fin n, (γ i) ^ ((s₁.val : ℤ) * A' a₀ i)) *
          (∏ i : Fin n, (γ i) ^ ((s₂.val : ℤ) * A' a₀ i))⁻¹ = 1 := by
        rw [hγ_eq, mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hγ i))]
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib] at hdiv
      rw [← hdiv]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_neg, ← zpow_add₀ (hγ i)]
      congr 1; ring
    have hzero := hγ_ind _ hγ_one
    have hrow_ne : ∃ i : Fin n, A' a₀ i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 := hA'_ind.ne_zero a₀
      apply h0; ext i; simp [hall i]
    obtain ⟨i₀, hi₀⟩ := hrow_ne
    have hmul0 : ((s₁.val : ℤ) - (s₂.val : ℤ)) * A' a₀ i₀ = 0 := congrFun hzero i₀
    have hs_eq : (s₁.val : ℤ) - (s₂.val : ℤ) = 0 := (mul_eq_zero.mp hmul0).resolve_right hi₀
    exact hne (Fin.ext (by omega))
  -- Step 6: Pick generic slice point `h₀ ∈ H̃` avoiding all extraneous minimal primes of `Ideal.span (range G)`!
  let I_G : Ideal (LaurPoly r) := Ideal.span (Set.range G)
  let q_s (s : Fin h_step) : Ideal (LaurPoly r) := cosetIdeal Λ_H (xs s) (hxs_nz s)
  have hqs_min : ∀ s : Fin h_step, q_s s ∈ I_G.minimalPrimes := fun s => by
    haveI : (q_s s).IsPrime := cosetIdeal_isPrime Λ_H hsat _ _
    have hle : I_G ≤ q_s s := by
      rw [Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      exact (hG_prop s).2 a [] hM (fun _ h => by cases h)
    refine ⟨⟨inferInstance, hle⟩, fun 𝔴 ⟨h𝔴_prime, hIG_le⟩ h𝔴_le => ?_⟩
    exact le_of_eq ((hG_prop s).1 𝔴 h𝔴_prime hIG_le h𝔴_le).symm
  have hIG_fin : I_G.minimalPrimes.Finite := I_G.finite_minimalPrimes_of_isNoetherianRing
  let OtherG (s : Fin h_step) : Finset (Ideal (LaurPoly r)) := hIG_fin.toFinset.erase (q_s s)
  have hex_otherG : ∀ (s : Fin h_step) (𝔯 : OtherG s), ∃ g : LaurPoly r, g ∈ 𝔯.val ∧ g ∉ q_s s := by
    intro s 𝔯
    have h𝔯_mem : 𝔯.val ∈ I_G.minimalPrimes :=
      (Set.Finite.mem_toFinset hIG_fin).mp (Finset.mem_of_mem_erase 𝔯.property)
    have h𝔯_ne : 𝔯.val ≠ q_s s := Finset.ne_of_mem_erase 𝔯.property
    have hnot_le : ¬ 𝔯.val ≤ q_s s := fun hle =>
      h𝔯_ne (le_antisymm hle ((hqs_min s).2 h𝔯_mem.1 hle))
    exact SetLike.not_le_iff_exists.mp hnot_le
  let G_avoid (s : Fin h_step) : LaurPoly r := ∏ 𝔯 : OtherG s, (hex_otherG s 𝔯).choose
  have hGavoid_not : ∀ s : Fin h_step, G_avoid s ∉ q_s s := fun s hmem => by
    have : (q_s s).IsPrime := cosetIdeal_isPrime Λ_H hsat _ _
    obtain ⟨𝔯, _, h𝔯⟩ := (Ideal.IsPrime.prod_mem_iff (p := q_s s)).mp hmem
    exact (hex_otherG s 𝔯).choose_spec.2 h𝔯
  let ψ (t : Fin j → ℂ) : Fin r → ℂ := fun u => ∏ b : Fin j, (t b) ^ (A_f u b)
  have hψ_nz : ∀ s t, t ∈ F_s s → ∀ u, ψ t u ≠ 0 := fun s t ht u =>
    Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ ((hFs_prop s t ht).1 b)
  have hψ_coset : ∀ s t (ht : t ∈ F_s s), cosetIdeal Λ_H (ψ t) (hψ_nz s t ht) = q_s s := fun s t ht => by
    have hmatch_B : ∀ a : Fin j, (∏ u : Fin r, (ψ t u) ^ (B_H a u)) = c_s s a := fun a => by
      have h1 : ∀ u : Fin r, (ψ t u) ^ (B_H a u) = ∏ b : Fin j, (t b) ^ (B_H a u * A_f u b) := fun u => by
        dsimp only [ψ]
        rw [laur_prod_zpow]
        refine Finset.prod_congr rfl fun b _ => by rw [← zpow_mul, mul_comm]
      simp_rw [h1]
      rw [Finset.prod_comm]
      calc ∏ b : Fin j, ∏ u : Fin r, (t b) ^ (B_H a u * A_f u b)
          = ∏ b : Fin j, (t b) ^ (A'_f a b) := by
            refine Finset.prod_congr rfl fun b _ => ?_
            rw [← laur_zpow_sum ((hFs_prop s t ht).1 b)]
            congr 1
        _ = c_s s a := (hFs_prop s t ht).2 a
    have hmatch_Λ : ∀ m ∈ Λ_H, (∏ u : Fin r, (ψ t u) ^ (m u)) = ∏ u : Fin r, (xs s u) ^ (m u) := by
      intro m hm
      rw [hΛ_U, Submodule.mem_span_range_iff_exists_fun] at hm
      obtain ⟨c, rfl⟩ := hm
      have hsplit : ∀ (z : Fin r → ℂ) (hz : ∀ u, z u ≠ 0),
          (∏ u : Fin r, (z u) ^ ((∑ a : Fin j, c a • U (Fin.castLE hj_le_r a)) u)) =
          ∏ a : Fin j, (∏ u : Fin r, (z u) ^ (B_H a u)) ^ (c a) := fun z hz => by
        have h1 : ∀ u : Fin r, (z u) ^ ((∑ a : Fin j, c a • U (Fin.castLE hj_le_r a)) u) =
            ∏ a : Fin j, (z u) ^ (c a * B_H a u) := fun u => by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact laur_zpow_sum (hz u) Finset.univ (fun a => c a * B_H a u)
        simp_rw [h1]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [laur_prod_zpow]
        refine Finset.prod_congr rfl fun u _ => by rw [← zpow_mul, mul_comm]
      rw [hsplit (ψ t) (hψ_nz s t ht), hsplit (xs s) (hxs_nz s)]
      refine Finset.prod_congr rfl fun a _ => by rw [hmatch_B a]
    dsimp only [q_s, cosetIdeal]
    congr 1; ext f
    simp only [Set.mem_setOf_eq]
    constructor <;> rintro ⟨m, hm, rfl⟩ <;> exact ⟨m, hm, by rw [hmatch_Λ m hm]⟩
  -- Invoke `exists_generic_slice_point` on all pairs `(s, t)` (`t ∈ F_s s`)!
  let PairIdx := Σ s : Fin h_step, F_s s
  let ePair : Fin (Fintype.card PairIdx) ≃ PairIdx := (Fintype.equivFin PairIdx).symm
  obtain ⟨h₀, hh₀, hh₀_H, hh₀_avoid_idx⟩ := exists_generic_slice_point hj_le_r Λ_H U hU hΛ_U
    (fun idx => ψ (ePair idx).2.val)
    (fun idx u => hψ_nz (ePair idx).1 (ePair idx).2.val (ePair idx).2.property u)
    (fun idx => G_avoid (ePair idx).1)
    (fun idx => by
      rw [hψ_coset (ePair idx).1 (ePair idx).2.val (ePair idx).2.property]
      exact hGavoid_not (ePair idx).1)
  have hh₀_avoid : ∀ (s : Fin h_step) (t : F_s s),
      laurEval (fun u => h₀ u * ψ t.val u)
        (fun u => mul_ne_zero (hh₀ u) (hψ_nz s t.val t.property u)) (G_avoid s) ≠ 0 := by
    intro s t
    have h1 := hh₀_avoid_idx (ePair.symm ⟨s, t⟩)
    have heq : ePair (ePair.symm ⟨s, t⟩) = ⟨s, t⟩ := ePair.apply_symm_apply ⟨s, t⟩
    revert h1
    generalize ePair (ePair.symm ⟨s, t⟩) = p at heq
    subst heq
    intro h1
    exact h1
  -- Step 7: Define the `j` pulled-back Laurent polynomials `R a := laurMonomialHom A_f (laurTrans h₀ hh₀ (G a))`!
  let φ : LaurPoly r →ₐ[ℂ] LaurPoly j :=
    (laurMonomialHom A_f).comp (laurTrans h₀ hh₀).toAlgHom
  let R : Fin j → LaurPoly j := fun a => φ (G a)
  let D₀ : ℕ := ⌈Real.sqrt (j : ℝ) * R_ball⌉₊
  -- Weighted `L^1`-degree bound `≤ D₀` with weights `w_f b := w (f b)`!
  let w_f : Fin j → ℕ := fun b => w (f b)
  have hw_f : ∀ b : Fin j, 1 ≤ w_f b := fun b => hw (f b)
  have hR_deg : ∀ a : Fin j, ∀ k ∈ (R a).coeff.support, ∑ b : Fin j, w_f b * (k b).natAbs ≤ D₀ := by
    intro a k hk
    have hcsum : ∀ (S : Finset (Fin r → ℤ)) (g : (Fin r → ℤ) → LaurPoly j),
        (∑ c ∈ S, g c).coeff k = ∑ c ∈ S, (g c).coeff k := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | insert x t hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    have hR_eq : R a = ∑ c ∈ (G a).coeff.support,
        AddMonoidAlgebra.single (c ᵥ* A_f) ((G a).coeff c * ∏ u : Fin r, (h₀ u) ^ (c u)) := by
      dsimp only [R, φ]
      change laurMonomialHom A_f (laurTrans h₀ hh₀ (G a)) = _
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single (G a)]
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [laurTrans_apply, laurTransHom_single, laurMonomialHom_single]
    rw [Finsupp.mem_support_iff, hR_eq, hcsum] at hk
    obtain ⟨c, hc_G, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    have hk_eq : c ᵥ* A_f = k := by by_contra h; exact hne (if_neg h)
    have hm_P : c ᵥ* A ∈ P.coeff.support := hPtilde_supp c (hG_supp a hc_G)
    have hball := (hP_supp (c ᵥ* A) hm_P).2
    have hcs_sq : (∑ b : Fin j, (w_f b : ℝ) * ((k b).natAbs : ℝ)) ^ 2 ≤ (j : ℝ) * R_ball ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin j))
        (fun _ => (1 : ℝ)) (fun b => (w_f b : ℝ) * ((k b).natAbs : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h1
      have h2 : ∑ b : Fin j, ((w_f b : ℝ) * ((k b).natAbs : ℝ)) ^ 2 ≤
          ∑ i : Fin n, ((w i : ℝ) * (((c ᵥ* A) i : ℤ) : ℝ)) ^ 2 := by
        have hterm_eq : ∀ b : Fin j, ((w_f b : ℝ) * ((k b).natAbs : ℝ)) ^ 2 =
            ((w (f b) : ℝ) * (((c ᵥ* A) (f b) : ℤ) : ℝ)) ^ 2 := fun b => by
          have hkb : k b = (c ᵥ* A) (f b) := by
            rw [← hk_eq]; rfl
          rw [hkb, mul_pow, mul_pow, show (((((c ᵥ* A) (f b)).natAbs : ℕ) : ℝ) ^ 2) =
            ((((c ᵥ* A) (f b) : ℤ) : ℝ) ^ 2) by
            have hsq : (((((c ᵥ* A) (f b)).natAbs : ℕ) : ℤ) ^ 2) = ((c ᵥ* A) (f b)) ^ 2 := Int.natAbs_sq _
            have hsq_r := congrArg (Int.cast : ℤ → ℝ) hsq
            simpa only [Int.cast_pow, Int.cast_natCast] using hsq_r]
        simp_rw [hterm_eq]
        rw [← Finset.sum_image (f := fun i => ((w i : ℝ) * (((c ᵥ* A) i : ℤ) : ℝ)) ^ 2)
          (g := f) (fun a₁ _ a₂ _ h => hf_sm.injective h)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      calc (∑ b : Fin j, (w_f b : ℝ) * ((k b).natAbs : ℝ)) ^ 2
          ≤ (j : ℝ) * ∑ b : Fin j, ((w_f b : ℝ) * ((k b).natAbs : ℝ)) ^ 2 := h1
        _ ≤ (j : ℝ) * ∑ i : Fin n, ((w i : ℝ) * (((c ᵥ* A) i : ℤ) : ℝ)) ^ 2 := by gcongr
        _ ≤ (j : ℝ) * R_ball ^ 2 := by gcongr
    have hsum_real : ((∑ b : Fin j, w_f b * (k b).natAbs : ℕ) : ℝ) ≤ Real.sqrt (j : ℝ) * R_ball := by
      have hcast : ((∑ b : Fin j, w_f b * (k b).natAbs : ℕ) : ℝ) =
          ∑ b : Fin j, (w_f b : ℝ) * ((k b).natAbs : ℝ) := by push_cast; rfl
      rw [hcast]
      have hrhs : Real.sqrt ((j : ℝ) * R_ball ^ 2) = Real.sqrt (j : ℝ) * R_ball := by
        rw [Real.sqrt_mul (Nat.cast_nonneg j), Real.sqrt_sq hR_pos.le]
      rw [← hrhs]
      exact Real.le_sqrt_of_sq_le hcs_sq
    exact_mod_cast hsum_real.trans (Nat.le_ceil _)
  -- Step 8: Collect all `L = h_step * |det A'_f|` points into `pts : Fin L → (Fin j → ℂ)` and verify isolation!
  let AllPts : Finset (Fin j → ℂ) := Finset.univ.biUnion F_s
  have hAll_card : AllPts.card = h_step * A'_f.det.natAbs := by
    rw [Finset.card_biUnion (fun s₁ _ s₂ _ hne => hFs_disj s₁ s₂ hne)]
    simp [hFs_card]
  let L : ℕ := h_step * A'_f.det.natAbs
  let ePts : Fin L ≃ AllPts := (AllPts.equivFinOfCardEq hAll_card).symm
  let pts : Fin L → (Fin j → ℂ) := fun β => (ePts β).val
  have hpts_inj : Function.Injective pts := fun β₁ β₂ h => ePts.injective (Subtype.ext h)
  have hpts_mem_s : ∀ β : Fin L, ∃ s : Fin h_step, pts β ∈ F_s s := fun β => by
    have hmem := (ePts β).property
    rcases Finset.mem_biUnion.mp hmem with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  let sOf (β : Fin L) : Fin h_step := (hpts_mem_s β).choose
  have hpts_in_Fs : ∀ β : Fin L, pts β ∈ F_s (sOf β) := fun β => (hpts_mem_s β).choose_spec
  have hpts_nz : ∀ β a, pts β a ≠ 0 := fun β a => (hFs_prop (sOf β) (pts β) (hpts_in_Fs β)).1 a
  have hφ_eval : ∀ (β : Fin L) (f : LaurPoly r),
      laurEval (pts β) (hpts_nz β) (φ f) =
        laurEval (fun u => h₀ u * ψ (pts β) u)
          (fun u => mul_ne_zero (hh₀ u) (hψ_nz (sOf β) (pts β) (hpts_in_Fs β) u)) f := fun β f => by
    dsimp only [φ]
    change laurEval (pts β) (hpts_nz β) (laurMonomialHom A_f (laurTrans h₀ hh₀ f)) = _
    rw [laurEval_laurMonomialHom, laurEval_laurTrans]
  have hcoset_eval0 : ∀ (β : Fin L) (f : LaurPoly r),
      f ∈ q_s (sOf β) →
      laurEval (fun u => h₀ u * ψ (pts β) u)
        (fun u => mul_ne_zero (hh₀ u) (hψ_nz (sOf β) (pts β) (hpts_in_Fs β) u)) f = 0 := by
    intro β f hf
    rw [← hψ_coset (sOf β) (pts β) (hpts_in_Fs β)] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨m, hm, rfl⟩
      rw [map_sub, laurEval_single, laurEval_single, one_mul, sub_eq_zero]
      have h0 : (∏ u : Fin r, (h₀ u * ψ (pts β) u) ^ ((0 : Fin r → ℤ) u)) = 1 := by simp
      rw [h0, mul_one]
      simp_rw [mul_zpow, Finset.prod_mul_distrib, hh₀_H m hm, one_mul]
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; change laurEval _ _ (a * x) = 0; rw [map_mul, hx, mul_zero]
  have hvan0 : ∀ β a, laurEval (pts β) (hpts_nz β) (R a) = 0 := fun β a => by
    rw [hφ_eval]
    exact hcoset_eval0 β (G a) ((hG_prop (sOf β)).2 a [] hM (fun _ h => by cases h))
  -- Prove isolation at every `pts β` via `laurQuot_isMaximal_of_power_in_ideal`!
  have hisol : ∀ β : Fin L, ∀ 𝔮 : Ideal (LaurPoly j),
      𝔮.IsPrime → Ideal.span (Set.range R) ≤ 𝔮 →
      𝔮 ≤ laurPointIdeal (pts β) (hpts_nz β) → 𝔮 = laurPointIdeal (pts β) (hpts_nz β) := by
    intro β 𝔮 h𝔮_prime hR_le h𝔮_le
    let 𝔴 : Ideal (LaurPoly r) := 𝔮.comap φ.toRingHom
    haveI : 𝔴.IsPrime := Ideal.comap_isPrime φ.toRingHom 𝔮
    have hIG_le : I_G ≤ 𝔴 := by
      rw [Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      exact hR_le (Ideal.subset_span ⟨a, rfl⟩)
    obtain ⟨𝔯, h𝔯_min, h𝔯_le⟩ := Ideal.exists_minimalPrimes_le hIG_le
    have h𝔯_eq : 𝔯 = q_s (sOf β) := by
      by_contra hne
      have h𝔯_other : 𝔯 ∈ OtherG (sOf β) :=
        Finset.mem_erase.mpr ⟨hne, (Set.Finite.mem_toFinset hIG_fin).mpr h𝔯_min⟩
      have hg_in_w : (hex_otherG (sOf β) ⟨𝔯, h𝔯_other⟩).choose ∈ 𝔴 :=
        h𝔯_le (hex_otherG (sOf β) ⟨𝔯, h𝔯_other⟩).choose_spec.1
      have hg_eval0 : laurEval (fun u => h₀ u * ψ (pts β) u)
          (fun u => mul_ne_zero (hh₀ u) (hψ_nz (sOf β) (pts β) (hpts_in_Fs β) u))
          (hex_otherG (sOf β) ⟨𝔯, h𝔯_other⟩).choose = 0 := by
        rw [← hφ_eval β]
        exact h𝔮_le hg_in_w
      have hG_ne := hh₀_avoid (sOf β) ⟨pts β, hpts_in_Fs β⟩
      dsimp only [G_avoid] at hG_ne
      rw [map_prod] at hG_ne
      exact Finset.prod_ne_zero_iff.mp hG_ne ⟨𝔯, h𝔯_other⟩ (Finset.mem_univ _) hg_eval0
    have hqs_le_w : q_s (sOf β) ≤ 𝔴 := h𝔯_eq ▸ h𝔯_le
    -- Push `cosetIdeal Λ_H (xs (sOf β)) ≤ 𝔴` forward via `φ` to get `u^{A'_f b} - (pts β)^{A'_f b} ∈ 𝔮`!
    have hrow_mem : ∀ a : Fin j,
        AddMonoidAlgebra.single (A'_f a) (1 : ℂ) -
          AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ (A'_f a b)) ∈ 𝔮 := fun a => by
      have hm_Λ : B_H a ∈ Λ_H := by
        rw [hΛ_U]; exact Submodule.subset_span ⟨a, rfl⟩
      have hgen : AddMonoidAlgebra.single (B_H a) (1 : ℂ) -
          AddMonoidAlgebra.single 0 (c_s (sOf β) a) ∈ q_s (sOf β) :=
        Ideal.subset_span ⟨B_H a, hm_Λ, rfl⟩
      have hmem_q : φ (AddMonoidAlgebra.single (B_H a) (1 : ℂ) -
          AddMonoidAlgebra.single 0 (c_s (sOf β) a)) ∈ 𝔮 := hqs_le_w hgen
      have hφ_gen : φ (AddMonoidAlgebra.single (B_H a) (1 : ℂ) -
          AddMonoidAlgebra.single 0 (c_s (sOf β) a)) =
          AddMonoidAlgebra.single (A'_f a) (1 : ℂ) -
            AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ (A'_f a b)) := by
        dsimp only [φ]
        change laurMonomialHom A_f (laurTrans h₀ hh₀ (AddMonoidAlgebra.single (B_H a) (1 : ℂ) -
          AddMonoidAlgebra.single 0 (c_s (sOf β) a))) = _
        rw [map_sub, map_sub, laurTrans_apply, laurTrans_apply, laurTransHom_single, laurTransHom_single,
          laurMonomialHom_single, laurMonomialHom_single, one_mul, hh₀_H (B_H a) hm_Λ]
        have h0 : (∏ u : Fin r, (h₀ u) ^ ((0 : Fin r → ℤ) u)) = 1 := by simp
        rw [h0, mul_one, Matrix.zero_vecMul, (hFs_prop (sOf β) (pts β) (hpts_in_Fs β)).2 a]
        rfl
      rwa [hφ_gen] at hmem_q
    -- Any `ℤ`-linear combination `m = ∑ a, k a • A'_f a` satisfies `u^m - (pts β)^m ∈ 𝔮`!
    have hcomb_mem : ∀ k : Fin j → ℤ,
        AddMonoidAlgebra.single (k ᵥ* A'_f) (1 : ℂ) -
          AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ ((k ᵥ* A'_f) b)) ∈ 𝔮 := by
      intro k
      -- Prove the subgroup `{ m : Fin j → ℤ | single m 1 - single 0 (∏ b, (pts β b)^(m b)) ∈ 𝔮 }` is an additive subgroup!
      let S_mem : Set (Fin j → ℤ) :=
        { m | AddMonoidAlgebra.single m (1 : ℂ) -
            AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ (m b)) ∈ 𝔮 }
      have h0_mem : (0 : Fin j → ℤ) ∈ S_mem := by
        change AddMonoidAlgebra.single 0 (1 : ℂ) - AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ ((0 : Fin j → ℤ) b)) ∈ 𝔮
        simp
      have hadd_mem : ∀ {m₁ m₂}, m₁ ∈ S_mem → m₂ ∈ S_mem → m₁ + m₂ ∈ S_mem := by
        intro m₁ m₂ hm₁ hm₂
        change AddMonoidAlgebra.single (m₁ + m₂) (1 : ℂ) -
          AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ ((m₁ + m₂) b)) ∈ 𝔮
        have hid : AddMonoidAlgebra.single (m₁ + m₂) (1 : ℂ) -
            AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ ((m₁ + m₂) b)) =
            AddMonoidAlgebra.single m₁ (1 : ℂ) *
              (AddMonoidAlgebra.single m₂ (1 : ℂ) - AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ (m₂ b))) +
            AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ (m₂ b)) *
              (AddMonoidAlgebra.single m₁ (1 : ℂ) - AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ (m₁ b))) := by
          rw [mul_sub, mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
          simp only [add_zero, zero_add, mul_one, one_mul]
          have hprod : (∏ b : Fin j, (pts β b) ^ ((m₁ + m₂) b)) =
              (∏ b : Fin j, (pts β b) ^ (m₂ b)) * (∏ b : Fin j, (pts β b) ^ (m₁ b)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun b _ => by
              simp only [Pi.add_apply, zpow_add₀ (hpts_nz β b), mul_comm]
          rw [hprod]; ring
        rw [hid]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm₂) (Ideal.mul_mem_left _ _ hm₁)
      have hneg_mem : ∀ {m}, m ∈ S_mem → -m ∈ S_mem := by
        intro m hm
        change AddMonoidAlgebra.single (-m) (1 : ℂ) -
          AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ ((-m) b)) ∈ 𝔮
        have hid : AddMonoidAlgebra.single (-m) (1 : ℂ) -
            AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ ((-m) b)) =
            -(AddMonoidAlgebra.single (-m) (∏ b : Fin j, (pts β b) ^ ((-m) b)) *
              (AddMonoidAlgebra.single m (1 : ℂ) - AddMonoidAlgebra.single 0 (∏ b : Fin j, (pts β b) ^ (m b)))) := by
          rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
            neg_add_cancel, add_zero, mul_one, ← Finset.prod_mul_distrib]
          have h1 : ∀ b : Fin j, (pts β b) ^ ((-m) b) * (pts β b) ^ (m b) = 1 := fun b => by
            simp only [Pi.neg_apply, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (hpts_nz β b))]
          simp_rw [h1, Finset.prod_const_one]; ring
        rw [hid]
        exact 𝔮.neg_mem (Ideal.mul_mem_left _ _ hm)
      have hzsmul_mem : ∀ (e : ℤ) {m}, m ∈ S_mem → e • m ∈ S_mem := by
        intro e m hm
        have hnat : ∀ n : ℕ, (n : ℤ) • m ∈ S_mem := fun n => by
          induction n with
          | zero => simpa using h0_mem
          | succ n ih =>
            have : ((n + 1 : ℕ) : ℤ) • m = (n : ℤ) • m + m := by ext b; simp; ring
            rw [this]; exact hadd_mem ih hm
        rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
        · exact hnat n
        · rw [neg_smul]; exact hneg_mem (hnat n)
      have hsum_mem : ∀ (S : Finset (Fin j)), (∑ a ∈ S, k a • A'_f a) ∈ S_mem := fun S => by
        induction S using Finset.induction_on with
        | empty => simpa using h0_mem
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact hadd_mem (hzsmul_mem (k a) (hrow_mem a)) ih
      have hvec_eq : k ᵥ* A'_f = ∑ a : Fin j, k a • A'_f a := by
        ext b; simp [Matrix.vecMul, dotProduct]
      rw [hvec_eq]
      exact hsum_mem Finset.univ
    -- Multiply by `adjugate A'_f` to get `u_a^D - (pts β a)^D ∈ 𝔮` with `D = A'_f.det.natAbs ≥ 1`!
    let D : ℕ := A'_f.det.natAbs
    have hD_pos : 1 ≤ D := Int.natAbs_pos.mpr hA'_f_det_ne
    refine laurQuot_isMaximal_of_power_in_ideal hD_pos (pts β) (hpts_nz β) 𝔮 h𝔮_le fun a => ?_
    let M_adj : Matrix (Fin j) (Fin j) ℤ := if 0 ≤ A'_f.det then A'_f.adjugate else -A'_f.adjugate
    have hMadj_mul : M_adj * A'_f = (D : ℤ) • (1 : Matrix (Fin j) (Fin j) ℤ) := by
      dsimp only [M_adj, D]
      split_ifs with hnn
      · rw [Matrix.adjugate_mul, Int.natAbs_of_nonneg hnn]
      · rw [Matrix.neg_mul, Matrix.adjugate_mul, ← neg_smul]
        have : ((A'_f.det.natAbs : ℕ) : ℤ) = -A'_f.det := by omega
        rw [this]
    have hrow_eq : M_adj a ᵥ* A'_f = Pi.single a (D : ℤ) := by
      ext b
      have h := congrFun (congrFun hMadj_mul a) b
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at h
      change (∑ c : Fin j, M_adj a c * A'_f c b) = Pi.single (M := fun _ => ℤ) a (D : ℤ) b
      rw [h, Pi.single_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab, if_neg (Ne.symm hab)]
    have hmem := hcomb_mem (M_adj a)
    rw [hrow_eq] at hmem
    have hprod_single : (∏ b : Fin j, (pts β b) ^ (Pi.single (M := fun _ => ℤ) a (D : ℤ) b)) =
        (pts β a) ^ (D : ℤ) := by
      rw [Finset.prod_eq_single a]
      · simp
      · intro b _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    rwa [hprod_single] at hmem
  -- Step 9: Split into Case 1 (`b ∉ rowspace_ℂ(A')`, `isFull = true`) vs Case 2 (`b ∈ rowspace_ℂ(A')`, `isFull = false`)!
  let A'_C : Matrix (Fin j) (Fin n) ℂ := A'.map (Int.cast : ℤ → ℂ)
  let A'_fC : Matrix (Fin j) (Fin j) ℂ := A'_f.map (Int.cast : ℤ → ℂ)
  have hA'_fC_det : IsUnit A'_fC.det := by
    rw [isUnit_iff_ne_zero, show A'_fC.det = (A'_f.det : ℂ) from (RingHom.map_det (Int.castRingHom ℂ) A'_f).symm]
    exact Int.cast_ne_zero.mpr hA'_f_det_ne
  -- Helper: if `u : Fin j → ℂ` satisfies `∃ v ∈ bPerp, A'_C *ᵥ v = A'_fC *ᵥ u`, then `A_f *ᵥ u ∈ Wtilde + Λ_H⊥`!
  have hdecomp_of_lift : ∀ u : Fin j → ℂ,
      (∃ v : Fin n → ℂ, (∑ i : Fin n, (b i : ℂ) * v i = 0) ∧
        ∀ a : Fin j, (∑ i : Fin n, (A' a i : ℂ) * v i) = ∑ c : Fin j, (A'_f a c : ℂ) * u c) →
      ∃ w' ∈ Wtilde, ∃ h : Fin r → ℂ,
        (∀ m ∈ Λ_H, ∑ idx : Fin r, (m idx : ℂ) * h idx = 0) ∧
        (fun idx => ∑ c : Fin j, (A_f idx c : ℂ) * u c) = w' + h := by
    rintro u ⟨v, hv_b, hv_eq⟩
    let w' : Fin r → ℂ := A_C *ᵥ v
    have hw'_W : w' ∈ Wtilde := Submodule.mem_map_of_mem hv_b
    let h : Fin r → ℂ := (fun idx => ∑ c : Fin j, (A_f idx c : ℂ) * u c) - w'
    refine ⟨w', hw'_W, h, ?_, by ext idx; simp [h]⟩
    -- Show `∑ idx, (B_H a idx : ℂ) * h idx = 0` for all `a : Fin j`, hence for all `m ∈ Λ_H`!
    have hB_perp : ∀ a : Fin j, ∑ idx : Fin r, (B_H a idx : ℂ) * h idx = 0 := fun a => by
      have h1 : ∑ idx : Fin r, (B_H a idx : ℂ) * (∑ c : Fin j, (A_f idx c : ℂ) * u c) =
          ∑ c : Fin j, (A'_f a c : ℂ) * u c := by
        calc ∑ idx : Fin r, (B_H a idx : ℂ) * ∑ c : Fin j, (A_f idx c : ℂ) * u c
            = ∑ idx : Fin r, ∑ c : Fin j, (B_H a idx : ℂ) * (A_f idx c : ℂ) * u c := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = ∑ c : Fin j, ∑ idx : Fin r, (B_H a idx : ℂ) * (A_f idx c : ℂ) * u c := Finset.sum_comm
          _ = ∑ c : Fin j, (A'_f a c : ℂ) * u c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [← Finset.sum_mul]
              congr 1
              have hcell := congrFun (congrFun hBHAf a) c
              rw [← hcell]; simp [Matrix.mul_apply]
      have h2 : ∑ idx : Fin r, (B_H a idx : ℂ) * w' idx = ∑ i : Fin n, (A' a i : ℂ) * v i := by
        calc ∑ idx : Fin r, (B_H a idx : ℂ) * ∑ i : Fin n, (A idx i : ℂ) * v i
            = ∑ idx : Fin r, ∑ i : Fin n, (B_H a idx : ℂ) * (A idx i : ℂ) * v i := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin n, ∑ idx : Fin r, (B_H a idx : ℂ) * (A idx i : ℂ) * v i := Finset.sum_comm
          _ = ∑ i : Fin n, (A' a i : ℂ) * v i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_mul]
              congr 1; simp [A', Matrix.mul_apply]
      calc ∑ idx : Fin r, (B_H a idx : ℂ) * h idx
          = ∑ idx : Fin r, ((B_H a idx : ℂ) * (∑ c : Fin j, (A_f idx c : ℂ) * u c) -
              (B_H a idx : ℂ) * w' idx) := by
            refine Finset.sum_congr rfl fun idx _ => by simp [h, mul_sub]
        _ = (∑ idx : Fin r, (B_H a idx : ℂ) * (∑ c : Fin j, (A_f idx c : ℂ) * u c)) -
            (∑ idx : Fin r, (B_H a idx : ℂ) * w' idx) := Finset.sum_sub_distrib _ _
        _ = 0 := by rw [h1, h2, hv_eq a, sub_self]
    intro m hm
    rw [hΛ_U, Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c, rfl⟩ := hm
    calc ∑ idx : Fin r, (((∑ a : Fin j, c a • U (Fin.castLE hj_le_r a)) idx : ℤ) : ℂ) * h idx
        = ∑ idx : Fin r, ∑ a : Fin j, (c a : ℂ) * ((B_H a idx : ℂ) * h idx) := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by dsimp [B_H]; ring
      _ = ∑ a : Fin j, (c a : ℂ) * ∑ idx : Fin r, (B_H a idx : ℂ) * h idx := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun a _ => by rw [hB_perp a, mul_zero]
  -- Helper: Cauchy–Binet conversion from `weighted_zero_dim_bezout_laurent`!
  have hcb_convert : ∀ (t : ℕ),
      (L * ∏ a : Fin j, w_f a) * M ^ t ≤ 2 ^ j * D₀ ^ j →
      Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M : ℝ) ^ t ≤
        (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j := by
    intro t hbez
    have hbez_r : ((h_step : ℝ) * ((A'_f.det.natAbs : ℝ) * ∏ a : Fin j, (w_f a : ℝ))) * (M : ℝ) ^ t ≤
        (2 : ℝ) ^ j * (D₀ : ℝ) ^ j := by
      have h1 : (((L * ∏ a : Fin j, w_f a) * M ^ t : ℕ) : ℝ) ≤ ((2 ^ j * D₀ ^ j : ℕ) : ℝ) := by
        exact_mod_cast hbez
      dsimp only [L] at h1
      push_cast at h1
      linarith only [h1]
    have hsqrt_le : Real.sqrt (weightedCovolSq w A' : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) / 2) * ((A'_f.det.natAbs : ℝ) * ∏ a : Fin j, (w_f a : ℝ)) := by
      rw [hBw_covol]
      have hsq : (Bw * Bwᵀ).det ≤ ((2 : ℝ) ^ ((n : ℝ) / 2) *
          ((A'_f.det.natAbs : ℝ) * ∏ a : Fin j, (w_f a : ℝ))) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast]
        have habs_sq : ((A'_f.det.natAbs : ℝ) * ∏ a : Fin j, (w_f a : ℝ)) ^ 2 =
            (Bw.submatrix id f).det ^ 2 := by
          rw [hBw_sub_det, mul_pow, mul_pow]
          congr 1
          have hsq : ((A'_f.det.natAbs : ℕ) : ℤ) ^ 2 = A'_f.det ^ 2 := Int.natAbs_sq _
          have hsq_r := congrArg (Int.cast : ℤ → ℝ) hsq
          simpa only [Int.cast_pow, Int.cast_natCast] using hsq_r
        rw [habs_sq]
        exact hf_cb
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    calc Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M : ℝ) ^ t
        ≤ ((2 : ℝ) ^ ((n : ℝ) / 2) * ((A'_f.det.natAbs : ℝ) * ∏ a : Fin j, (w_f a : ℝ))) *
            (h_step : ℝ) * (M : ℝ) ^ t := by gcongr
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * (((h_step : ℝ) *
            ((A'_f.det.natAbs : ℝ) * ∏ a : Fin j, (w_f a : ℝ))) * (M : ℝ) ^ t) := by ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * ((2 : ℝ) ^ j * (D₀ : ℝ) ^ j) := by gcongr
      _ = (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, mul_assoc]
  -- Now branch on `∃ c : Fin j → ℂ, ∀ i, (b i : ℂ) = ∑ a, c a * (A' a i : ℂ)`!
  refine ⟨j, A', hj_pos, hj_le_r, hA'_rows, hA'_ind, ?_⟩
  by_cases hb_in : ∃ c : Fin j → ℂ, ∀ i : Fin n, (b i : ℂ) = ∑ a : Fin j, c a * (A' a i : ℂ)
  · -- **Case 2 (`b ∈ rowspace_ℚ(A')`, `isFull = false`)**!
    right
    obtain ⟨c, hc⟩ := hb_in
    refine ⟨rat_sol_of_complex_sol A' b f hA'_f_det_ne c hc, ?_⟩
    let d : Fin j → ℂ := c ᵥ* A'_fC
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hc0 : c = 0 := by
        have h1 := congrArg (· ᵥ* A'_fC⁻¹) hd0
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A'_fC hA'_fC_det, Matrix.vecMul_one,
          Matrix.zero_vecMul] at h1
        exact h1
      apply hb; ext i
      have hi := hc i
      rw [hc0] at hi
      simp at hi
      exact_mod_cast hi
    obtain ⟨A_mat, hA_mat_det, hA_mat_perp⟩ := exists_hyperplane_basis_matrix hj_pos d hd_ne
    have hbez := weighted_zero_dim_bezout_laurent hj_pos hM false w_f hw_f pts hpts_inj hpts_nz R
      hR_deg hvan0 hisol (fun β => ⟨A_mat, hA_mat_det, fun a α hα_deg hα_last => by
        have hlast0 : α ⟨j - 1, by omega⟩ = 0 := hα_last.resolve_left (by decide)
        rw [laurIterDeriv_eq_laurListDeriv]
        dsimp only [R, φ]
        change laurEval (pts β) (hpts_nz β)
          (laurListDeriv (listOfMultiIndex A_mat α) (laurMonomialHom A_f (laurTrans h₀ hh₀ (G a)))) = 0
        rw [laurListDeriv_laurMonomialHom, ← laurTrans_laurListDeriv_comm]
        rw [laurEval_laurMonomialHom, laurEval_laurTrans]
        refine hcoset_eval0 β _ ?_
        refine laurListDeriv_mem_cosetIdeal_of_sum_subspace Λ_H (xs (sOf β)) (hxs_nz (sOf β))
          Wtilde (G a) ((hG_prop (sOf β)).2 a) _ ?_ ?_
        · rw [List.length_map, listOfMultiIndex_length]; exact hα_deg
        · intro w' hw'
          rcases List.mem_map.mp hw' with ⟨u, hu, rfl⟩
          obtain ⟨k, hk_pos, rfl⟩ := listOfMultiIndex_mem A_mat α hu
          have hk_lt : k.val < j - 1 := by
            have hne : k ≠ ⟨j - 1, by omega⟩ := fun h => by rw [h, hlast0] at hk_pos; omega
            have hval : k.val ≠ j - 1 := fun h => hne (Fin.ext h)
            have := k.isLt; omega
          refine hdecomp_of_lift (fun x => A_mat x k) ?_
          -- Build `v : Fin n → ℂ` supported on `range f` by `v (f x) = A_mat x k`, else `0`!
          let v : Fin n → ℂ := fun i =>
            if h : ∃ x : Fin j, f x = i then A_mat h.choose k else 0
          refine ⟨v, ?_, ?_⟩
          · -- Show `∑ i, (b i : ℂ) * v i = 0`!
            have hsum_v : ∑ i : Fin n, (b i : ℂ) * v i = ∑ x : Fin j, (b (f x) : ℂ) * A_mat x k := by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
              · rw [Finset.sum_image (fun x₁ _ x₂ _ h => hf_sm.injective h)]
                refine Finset.sum_congr rfl fun x _ => ?_
                have hex : ∃ x' : Fin j, f x' = f x := ⟨x, rfl⟩
                dsimp only [v]
                rw [dif_pos hex, hf_sm.injective hex.choose_spec]
              · intro i _ hni
                have hnot : ¬ ∃ x : Fin j, f x = i := fun ⟨x, hx⟩ =>
                  hni (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
                dsimp only [v]; rw [dif_neg hnot, mul_zero]
            rw [hsum_v]
            have hbf : ∀ x : Fin j, (b (f x) : ℂ) = d x := fun x => by
              rw [hc (f x)]; rfl
            simp_rw [hbf]
            exact hA_mat_perp k hk_lt
          · intro x'
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
            · rw [Finset.sum_image (fun x₁ _ x₂ _ h => hf_sm.injective h)]
              refine Finset.sum_congr rfl fun x _ => ?_
              have hex : ∃ x'' : Fin j, f x'' = f x := ⟨x, rfl⟩
              dsimp only [v]
              rw [dif_pos hex, hf_sm.injective hex.choose_spec]; rfl
            · intro i _ hni
              have hnot : ¬ ∃ x : Fin j, f x = i := fun ⟨x, hx⟩ =>
                hni (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
              dsimp only [v]; rw [dif_neg hnot, mul_zero]⟩)
    exact hcb_convert (j - 1) hbez
  · -- **Case 1 (`b ∉ rowspace_ℂ(A')`, `isFull = true`)**!
    left
    -- Show `A'_C *ᵥ (bPerp) = ⊤` (surjective onto `Fin j → ℂ`)!
    have hsurj : ∀ y : Fin j → ℂ, ∃ v : Fin n → ℂ,
        (∑ i : Fin n, (b i : ℂ) * v i = 0) ∧ (∀ a : Fin j, ∑ i : Fin n, (A' a i : ℂ) * v i = y a) := by
      -- First find `v₀ ∈ ker(A'_C)` with `b · v₀ ≠ 0`!
      have hv₀_ex : ∃ v₀ : Fin n → ℂ, (∑ i : Fin n, (b i : ℂ) * v₀ i ≠ 0) ∧
          (∀ a : Fin j, ∑ i : Fin n, (A' a i : ℂ) * v₀ i = 0) := by
        -- Consider the `ℂ`-linear map `T : (Fin n → ℂ) →ₗ[ℂ] (Fin j → ℂ)` given by `A'_C.mulVecLin`,
        -- and linear functional `φ_b : (Fin n → ℂ) →ₗ[ℂ] ℂ` given by `v ↦ ∑ i, (b i : ℂ) * v i`!
        -- If `ker T ≤ ker φ_b`, then `φ_b` factors through `T`, hence `∃ c, ∀ i, b i = ∑ a, c a * A' a i`, contradicting `hb_in`!
        by_contra hall
        push Not at hall
        let T : (Fin n → ℂ) →ₗ[ℂ] (Fin j → ℂ) := A'_C.mulVecLin
        let φ_b : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
          { toFun := fun v => ∑ i : Fin n, (b i : ℂ) * v i
            map_add' := fun x y => by simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun s x => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
        -- Define right inverse `S : (Fin j → ℂ) →ₗ[ℂ] (Fin n → ℂ)` using `A'_fC⁻¹` on indices `f`!
        let Sfun (y : Fin j → ℂ) : Fin n → ℂ := fun i =>
          if h : ∃ x : Fin j, f x = i then (A'_fC⁻¹ *ᵥ y) h.choose else 0
        have hTS : ∀ y : Fin j → ℂ, T (Sfun y) = y := fun y => by
          ext a
          change (∑ i : Fin n, (A' a i : ℂ) * Sfun y i) = y a
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
          · rw [Finset.sum_image (fun x₁ _ x₂ _ h => hf_sm.injective h)]
            have h1 : ∑ x : Fin j, (A' a (f x) : ℂ) * Sfun y (f x) = (A'_fC *ᵥ (A'_fC⁻¹ *ᵥ y)) a := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have hex : ∃ x' : Fin j, f x' = f x := ⟨x, rfl⟩
              dsimp only [Sfun]
              rw [dif_pos hex, hf_sm.injective hex.choose_spec]; rfl
            rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A'_fC hA'_fC_det, Matrix.one_mulVec]
          · intro i _ hni
            have hnot : ¬ ∃ x : Fin j, f x = i := fun ⟨x, hx⟩ =>
              hni (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
            dsimp only [Sfun]; rw [dif_neg hnot, mul_zero]
        -- For every `v : Fin n → ℂ`, `v - Sfun (T v) ∈ ker T`, so `φ_b v = φ_b (Sfun (T v))`!
        have hfact : ∀ v : Fin n → ℂ, φ_b v = φ_b (Sfun (T v)) := fun v => by
          have hker : ∀ a : Fin j, ∑ i : Fin n, (A' a i : ℂ) * (v - Sfun (T v)) i = 0 := fun a => by
            have h1 : T (v - Sfun (T v)) = 0 := by
              rw [map_sub, hTS (T v), sub_self]
            exact congrFun h1 a
          have h0 : φ_b (v - Sfun (T v)) = 0 := by
            by_contra hne; exact (hall (v - Sfun (T v)) hne) |> fun ⟨a, ha⟩ => ha (hker a)
          rw [map_sub, sub_eq_zero] at h0
          exact h0
        -- Set `c a := φ_b (Sfun (Pi.single a 1))`!
        let c : Fin j → ℂ := fun a => φ_b (Sfun (Pi.single a (1 : ℂ)))
        apply hb_in
        refine ⟨c, fun i => ?_⟩
        have hpi := hfact (Pi.single i (1 : ℂ))
        have hlhs : φ_b (Pi.single i (1 : ℂ)) = (b i : ℂ) := by
          dsimp only [φ_b, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hTpi : T (Pi.single i (1 : ℂ)) = ∑ a : Fin j, (A' a i : ℂ) • Pi.single a (1 : ℂ) := by
          ext a
          simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A'_C, Matrix.map_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i (fun i' _ hne => by simp [Pi.single_eq_of_ne hne])
            (fun h => absurd (Finset.mem_univ i) h)]
          rw [Finset.sum_eq_single a (fun a' _ hne => by simp [Pi.single_eq_of_ne (Ne.symm hne)])
            (fun h => absurd (Finset.mem_univ a) h)]
          simp
        have hSlin : ∀ (S : Finset (Fin j)) (g : Fin j → (Fin j → ℂ)),
            Sfun (∑ a ∈ S, g a) = ∑ a ∈ S, Sfun (g a) := fun S g => by
          induction S using Finset.induction_on with
          | empty =>
            ext i'; simp only [Finset.sum_empty, Pi.zero_apply, Sfun, Matrix.mulVec_zero]
            split_ifs <;> rfl
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
            ext i'; simp only [Pi.add_apply, Sfun, Matrix.mulVec_add]
            split_ifs <;> simp
        have hSsmul : ∀ (s : ℂ) (y : Fin j → ℂ), Sfun (s • y) = s • Sfun y := fun s y => by
          ext i'; simp only [Pi.smul_apply, smul_eq_mul, Sfun, Matrix.mulVec_smul]
          split_ifs <;> simp
        rw [hlhs, hTpi, hSlin, map_sum] at hpi
        rw [hpi]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hSsmul, map_smul, smul_eq_mul, mul_comm]
      obtain ⟨v₀, hv₀_b, hv₀_A⟩ := hv₀_ex
      intro y
      -- Take particular solution `v₁` via `A'_fC⁻¹` on `range f`, then subtract `(b·v₁ / b·v₀) • v₀`!
      let v₁ : Fin n → ℂ := fun i =>
        if h : ∃ x : Fin j, f x = i then (A'_fC⁻¹ *ᵥ y) h.choose else 0
      have hv₁_A : ∀ a : Fin j, ∑ i : Fin n, (A' a i : ℂ) * v₁ i = y a := fun a => by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
        · rw [Finset.sum_image (fun x₁ _ x₂ _ h => hf_sm.injective h)]
          have h1 : ∑ x : Fin j, (A' a (f x) : ℂ) * v₁ (f x) = (A'_fC *ᵥ (A'_fC⁻¹ *ᵥ y)) a := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hex : ∃ x' : Fin j, f x' = f x := ⟨x, rfl⟩
            dsimp only [v₁]
            rw [dif_pos hex, hf_sm.injective hex.choose_spec]; rfl
          rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A'_fC hA'_fC_det, Matrix.one_mulVec]
        · intro i _ hni
          have hnot : ¬ ∃ x : Fin j, f x = i := fun ⟨x, hx⟩ =>
            hni (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
          dsimp only [v₁]; rw [dif_neg hnot, mul_zero]
      let lam_c : ℂ := (∑ i : Fin n, (b i : ℂ) * v₁ i) / (∑ i : Fin n, (b i : ℂ) * v₀ i)
      refine ⟨fun i => v₁ i - lam_c * v₀ i, ?_, ?_⟩
      · calc ∑ i : Fin n, (b i : ℂ) * (v₁ i - lam_c * v₀ i)
            = (∑ i : Fin n, (b i : ℂ) * v₁ i) - lam_c * (∑ i : Fin n, (b i : ℂ) * v₀ i) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by dsimp only [lam_c]; field_simp [hv₀_b]; ring
      · intro a
        calc ∑ i : Fin n, (A' a i : ℂ) * (v₁ i - lam_c * v₀ i)
            = (∑ i : Fin n, (A' a i : ℂ) * v₁ i) - lam_c * (∑ i : Fin n, (A' a i : ℂ) * v₀ i) := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun i _ => by ring
          _ = y a := by rw [hv₁_A a, hv₀_A a, mul_zero, sub_zero]
    have hbez := weighted_zero_dim_bezout_laurent hj_pos hM true w_f hw_f pts hpts_inj hpts_nz R
      hR_deg hvan0 hisol (fun β => ⟨(1 : Matrix (Fin j) (Fin j) ℂ), by simp, fun a α hα_deg _ => by
        rw [laurIterDeriv_eq_laurListDeriv]
        dsimp only [R, φ]
        change laurEval (pts β) (hpts_nz β)
          (laurListDeriv (listOfMultiIndex (1 : Matrix (Fin j) (Fin j) ℂ) α)
            (laurMonomialHom A_f (laurTrans h₀ hh₀ (G a)))) = 0
        rw [laurListDeriv_laurMonomialHom, ← laurTrans_laurListDeriv_comm]
        rw [laurEval_laurMonomialHom, laurEval_laurTrans]
        refine hcoset_eval0 β _ ?_
        refine laurListDeriv_mem_cosetIdeal_of_sum_subspace Λ_H (xs (sOf β)) (hxs_nz (sOf β))
          Wtilde (G a) ((hG_prop (sOf β)).2 a) _ ?_ ?_
        · rw [List.length_map, listOfMultiIndex_length]; exact hα_deg
        · intro w' hw'
          rcases List.mem_map.mp hw' with ⟨u, _, rfl⟩
          exact hdecomp_of_lift u (hsurj (A'_fC *ᵥ u))⟩)
    exact hcb_convert j hbez

end WeightedTorusMultiplicityEstimate

end AbcResearch
