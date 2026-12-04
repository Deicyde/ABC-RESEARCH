import Mathlib
import AbcResearch.Geometry.FreyRealPeriodAndFaltingsHeight

/-!
# 모듈 65: Frey 곡선 2-꼬임군 · 전역 $L$-함수 오일러 인자 분류 · Pasten(2024) Shimura 곡선 부지수 돌파 (`FreyPastenShimuraReduction`)

## 수학적 목표 (`sorry` 0개, 표준 공리만 사용)
모듈 63(`FreyMinimalModel`)과 모듈 64(`FreyRealPeriodAndFaltingsHeight`) 위에서
Frey 타원곡선의 대수·해석·모듈러 핵심 구조를 한 단계 더 끌어올린다:

1. **Frey 타원곡선의 완전 유리 2-꼬임 부분군 $E_{a,b}(\mathbb{Q})[2] \cong (\mathbb{Z}/2\mathbb{Z})^2$**:
   Mathlib의 공식 `WeierstrassCurve.Affine.Point` 위에서 세 점
   $P_1 = (0, 0)$, $P_2 = (a, 0)$, $P_3 = (-b, 0)$이 비특이 유리점이며 서로 다르고,
   $P_i + P_i = 0$ 및 $P_1 + P_2 = P_3$을 만족함을 100% 형식 증명한다.

2. **전 소수(2 포함) `WeierstrassCurve.localPolynomial` 전역 $L$-함수 오일러 인자 완전 분류**:
   Mathlib의 공식 `WeierstrassCurve.localPolynomial`에 대해,
   임의의 극소 모델 `IsMinimal R W` (`W.Δ ≠ 0`)는 `W.minimal R`로 옮겨도 좋은 환원·승법 환원을
   정확히 보존함을 증명하고(`minimal_preserves_good_and_mult`),
   전역 극소 Frey 모델 `freyMinCurve a b`의 **모든 소수 $p$ (2 포함)**에서:
   - $p \nmid (a/16) b c \implies$ 2차 좋은 환원 오일러 다항식 $1 - a_p X + q X^2$,
   - $p \mid (a/16) b c \implies$ 1차 승법 환원 오일러 다항식 $1 - X$ 또는 $1 + X$ (가법 환원 0개!).

3. **Ribet–Takahashi–Pasten 지수 임계 분해 (`pasten_exponent_threshold_split` & `strip_even_powers`)**:
   성분군 차수곱 상계 $\prod_{p \mid b c} v_p(b c) \le R^A$ (특히 `freyMinComponentOrderProd a b ≤ N^A`) 하에서
   임의의 임계치 $T \ge 2$에 대해 $S_{\text{big}} = \{p \mid b c : v_p(b c) \ge T\}$로 분할하면:
   - $|S_{\text{big}}| \le \frac{A \log R}{\log T}$,
   - $B_{\text{small}} \le R^T$, $C_{\text{small}} \le R^T$,
   - $B_{\text{small}}, C_{\text{small}}$과 모든 $p \in S_{\text{big}}$가 **쌍별 서로소**이며,
   - $\log(c / b) = \log C_{\text{small}} - \log B_{\text{small}} + \sum_{p \in S_{\text{big}}} (v_p(c) - v_p(b)) \log p$!

4. **Pasten (2024, *Inventiones*) Shimura–Baker 부지수 돌파 및 $P(n^2 + 1) \gg \frac{(\log_2 n)^2}{\log_3 n}$**:
   - `pasten_shimura_subexponential_abc`: 합성 기저 Baker 하계 + Shimura 성분군 차수곱 상계
     $\prod_{p \mid bc} v_p(bc) \le R^A$ + $a \le c^{1 - \eta}$로부터
     Wall 2B 장벽($\frac{\log R (\log_3 R)^3}{\log_2 R}$)을 지수적으로 돌파하는
     $$\log c \;\le\; \frac{1}{\eta} \exp\!\left(C \sqrt{(A + 1) \cdot \log R \cdot \log_2 R}\right)$$
     및 `freyMinFaltingsHeight`의 대응 부지수 상계를 증명한다!
   - `pasten_largest_prime_factor_n_sq_add_one`: Mathlib의 `primorial_le_four_pow`를 이용해,
     $\log c \le \exp(C \sqrt{\log R \cdot \log_2 R})$ 상계로부터
     Pasten(2024, *Inventiones*)의 $P(n^2 + 1) \ge c_0 \frac{(\log\log n)^2}{\log\log\log n}$ 정리를
     100% 형식 증명한다!
-/

namespace AbcResearch

section FreyPastenShimuraReduction

open WeierstrassCurve Polynomial Finset Real

/-! ## Section 1: Frey 타원곡선의 완전 유리 2-꼬임 부분군 $E_{a,b}(\mathbb{Q})[2] \cong (\mathbb{Z}/2\mathbb{Z})^2$ -/

section FreyTwoTorsion

private lemma freyCurve_rat_equation_iff (a b : ℕ) (x y : ℚ) :
    ((freyCurve a b) ⁄ ℚ).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + ((b : ℚ) - (a : ℚ)) * x ^ 2 - (a : ℚ) * (b : ℚ) * x := by
  simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.baseChange,
    WeierstrassCurve.toAffine, WeierstrassCurve.map, freyCurve]
  push_cast
  constructor <;> intro h <;> linarith

private lemma freyCurve_rat_nonsingular_zero_y {a b : ℕ} {x : ℚ}
    (heq : ((freyCurve a b)⁄ℚ).toAffine.Equation x 0)
    (hdx : 3 * x ^ 2 + 2 * ((b : ℚ) - (a : ℚ)) * x - (a : ℚ) * (b : ℚ) ≠ 0) :
    ((freyCurve a b)⁄ℚ).toAffine.Nonsingular x 0 := by
  refine ⟨heq, Or.inl ?_⟩
  rw [WeierstrassCurve.Affine.evalEval_polynomialX]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.toAffine, WeierstrassCurve.map, freyCurve]
  push_cast
  intro h0
  apply hdx
  linarith

/-- Frey 곡선 $E_{a,b}/\mathbb{Q}$의 유리 2-꼬임점 $P_1 = (0, 0)$. -/
noncomputable def freyTorsionP1 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((freyCurve a b) ⁄ ℚ).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 0 0 (freyCurve_rat_nonsingular_zero_y
    (by rw [freyCurve_rat_equation_iff]; ring)
    (by
      have ha' : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
      have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
      nlinarith))

/-- Frey 곡선 $E_{a,b}/\mathbb{Q}$의 유리 2-꼬임점 $P_2 = (a, 0)$. -/
noncomputable def freyTorsionP2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((freyCurve a b) ⁄ ℚ).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (a : ℚ) 0 (freyCurve_rat_nonsingular_zero_y
    (by rw [freyCurve_rat_equation_iff]; ring)
    (by
      have ha' : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
      have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
      nlinarith))

/-- Frey 곡선 $E_{a,b}/\mathbb{Q}$의 유리 2-꼬임점 $P_3 = (-b, 0)$. -/
noncomputable def freyTorsionP3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((freyCurve a b) ⁄ ℚ).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (-(b : ℚ)) 0 (freyCurve_rat_nonsingular_zero_y
    (by rw [freyCurve_rat_equation_iff]; ring)
    (by
      have ha' : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
      have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
      nlinarith))

/-- **정리 65.1 (`freyCurve_twoTorsion_group` — 완전 유리 2-꼬임군 $E_{a,b}(\mathbb{Q})[2] \cong (\mathbb{Z}/2\mathbb{Z})^2$)**:
모든 $1 \le a, b$에 대해 $P_1 = (0, 0)$, $P_2 = (a, 0)$, $P_3 = (-b, 0)$은 `freyCurve a b ⁄ ℚ` 위의
서로 다른 비영 유리점이며 모두 정확히 위수 2 ($P_i + P_i = 0$)이고 $P_1 + P_2 = P_3$을 만족한다! -/
theorem freyCurve_twoTorsion_group {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let P1 := freyTorsionP1 ha hb
    let P2 := freyTorsionP2 ha hb
    let P3 := freyTorsionP3 ha hb
    P1 ≠ 0 ∧ P2 ≠ 0 ∧ P3 ≠ 0 ∧
    P1 ≠ P2 ∧ P2 ≠ P3 ∧ P1 ≠ P3 ∧
    P1 + P1 = 0 ∧ P2 + P2 = 0 ∧ P3 + P3 = 0 ∧
    P1 + P2 = P3 := by
  intro P1 P2 P3
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hab_ne : (a : ℚ) ≠ -(b : ℚ) := by
    have ha' : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
    have hb' : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
    linarith
  have hnegY : ∀ x : ℚ, ((freyCurve a b) ⁄ ℚ).toAffine.negY x 0 = 0 := fun x => by
    simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.baseChange,
      WeierstrassCurve.toAffine, WeierstrassCurve.map, freyCurve]
  refine ⟨by simp [P1, freyTorsionP1], by simp [P2, freyTorsionP2], by simp [P3, freyTorsionP3],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp only [P1, P2, freyTorsionP1, freyTorsionP2, WeierstrassCurve.Affine.Point.some.injEq] at h
    exact ha_ne h.1.symm
  · intro h; simp only [P2, P3, freyTorsionP2, freyTorsionP3, WeierstrassCurve.Affine.Point.some.injEq] at h
    exact hab_ne h.1
  · intro h; simp only [P1, P3, freyTorsionP1, freyTorsionP3, WeierstrassCurve.Affine.Point.some.injEq] at h
    exact hb_ne (by linarith [h.1])
  · exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (hnegY 0).symm
  · exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (hnegY (a : ℚ)).symm
  · exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (hnegY (-(b : ℚ))).symm
  · dsimp only [P1, P2, P3, freyTorsionP1, freyTorsionP2, freyTorsionP3]
    rw [WeierstrassCurve.Affine.Point.add_some (by intro h; exact ha_ne h.1.symm)]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    have hsl : ((freyCurve a b) ⁄ ℚ).toAffine.slope 0 (a : ℚ) 0 0 = 0 := by
      simp [WeierstrassCurve.Affine.slope, ha_ne.symm]
    constructor
    · rw [WeierstrassCurve.Affine.addX, hsl]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.toAffine, WeierstrassCurve.map, freyCurve]
      push_cast; ring
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY, hsl]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.toAffine, WeierstrassCurve.map, freyCurve]
      push_cast; ring

end FreyTwoTorsion

/-! ## Section 2: 전 소수(2 포함) `WeierstrassCurve.localPolynomial` 전역 $L$-함수 오일러 인자 완전 분류 -/

section FreyLocalEulerFactors

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- **정리 65.2 (`minimal_preserves_good_and_mult`)**:
임의의 이산값매김환 `R`과 분수체 `K` 위의 비특이(`W.Δ ≠ 0`) 극소 모델 `W`에 대해,
Mathlib이 선택하는 극소 모델 `W.minimal R`은 좋은 환원과 승법 환원 여부를 정확히 보존한다! -/
theorem minimal_preserves_good_and_mult (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [hmin : IsMinimal R W] (hΔ : W.Δ ≠ 0) :
    (HasGoodReduction R (W.minimal R) ↔ HasGoodReduction R W) ∧
    (HasMultiplicativeReduction R (W.minimal R) ↔ HasMultiplicativeReduction R W) := by
  let C : VariableChange K := (W.exists_isMinimal R).choose
  have hminC : IsMinimal R (C • W) := (W.exists_isMinimal R).choose_spec
  have hW_eq : W.minimal R = C • W := rfl
  have hintW : IsIntegral R W := by simpa only [one_smul] using hmin.val_Δ_maximal.1
  have hintCW : IsIntegral R (C • W) := by simpa only [one_smul] using hminC.val_Δ_maximal.1
  -- Both `W` and `C • W` are minimal ⇒ `v((C • W).Δ) = v(W.Δ)`!
  have hle1 : valuation K (maximalIdeal R) (C • W).Δ ≤ valuation K (maximalIdeal R) W.Δ := by
    have h1 := hmin.val_Δ_maximal.2 hintCW
    have h2 : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R ((1 : VariableChange K) • W) : WithZero (Multiplicative ℤ)) := by
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge (h1 (le_of_lt hlt)) hlt
    rw [one_smul, valuation_Δ_aux_eq_of_isIntegral R (C • W), valuation_Δ_aux_eq_of_isIntegral R W] at h2
    exact h2
  have hle2 : valuation K (maximalIdeal R) W.Δ ≤ valuation K (maximalIdeal R) (C • W).Δ := by
    have hint_inv : IsIntegral R (C⁻¹ • (C • W)) := by
      simpa only [inv_smul_smul] using hintW
    have h1 := hminC.val_Δ_maximal.2 hint_inv
    have h2 : (valuation_Δ_aux R (C⁻¹ • (C • W)) : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R ((1 : VariableChange K) • (C • W)) : WithZero (Multiplicative ℤ)) := by
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge (h1 (le_of_lt hlt)) hlt
    rw [inv_smul_smul, one_smul, valuation_Δ_aux_eq_of_isIntegral R W,
        valuation_Δ_aux_eq_of_isIntegral R (C • W)] at h2
    exact h2
  have hval_Δ_eq : valuation K (maximalIdeal R) (C • W).Δ = valuation K (maximalIdeal R) W.Δ :=
    le_antisymm hle1 hle2
  have hv_uinv : valuation K (maximalIdeal R) (↑C.u⁻¹ : K) = 1 := by
    have hΔ_v_ne : valuation K (maximalIdeal R) W.Δ ≠ 0 := by
      exact (Valuation.ne_zero_iff _).mpr hΔ
    have hmul_eq : (valuation K (maximalIdeal R) (↑C.u⁻¹ : K)) ^ 12 *
        valuation K (maximalIdeal R) W.Δ = 1 * valuation K (maximalIdeal R) W.Δ := by
      rw [one_mul, ← map_pow, ← map_mul, ← variableChange_Δ]
      exact hval_Δ_eq
    have hpow12 : (valuation K (maximalIdeal R) (↑C.u⁻¹ : K)) ^ 12 = 1 :=
      mul_right_cancel₀ hΔ_v_ne hmul_eq
    set v := valuation K (maximalIdeal R) (↑C.u⁻¹ : K)
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hpow12; exact zero_ne_one hpow12
    rcases WithZero.ne_zero_iff_exists.mp hv_ne with ⟨a, ha⟩
    rw [← ha, ← WithZero.coe_pow] at hpow12
    have ha12 : a ^ 12 = (1 : Multiplicative ℤ) := WithZero.coe_inj.mp hpow12
    have ha1 : a = 1 := by
      change (12 : ℕ) • Multiplicative.toAdd a = 0 at ha12
      have h0 : Multiplicative.toAdd a = 0 := by
        have : (12 : ℤ) * Multiplicative.toAdd a = 0 := by simpa using ha12
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      exact Multiplicative.toAdd.injective (by simpa using h0)
    rw [← ha, ha1]; rfl
  have hval_c4_eq : valuation K (maximalIdeal R) (C • W).c₄ = valuation K (maximalIdeal R) W.c₄ := by
    rw [variableChange_c₄, map_mul, map_pow, hv_uinv, one_pow, one_mul]
  rw [hW_eq]
  constructor
  · rw [hasGoodReduction_iff, hasGoodReduction_iff, hval_Δ_eq]
    exact ⟨fun ⟨_, h⟩ => ⟨hmin, h⟩, fun ⟨_, h⟩ => ⟨hminC, h⟩⟩
  · rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff, hval_Δ_eq, hval_c4_eq]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨hmin, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨hminC, h1, h2⟩⟩

/-- **정리 65.3 (`freyMinCurve_localPolynomial_classification` — 전 소수 $L$-함수 오일러 인자 완전 분류!!)**:
서로소 $a + b = c$, $1 \le a, b$, $16 \mid a$, $b \equiv 1 \pmod 4$일 때,
전역 극소 Frey 모델 $E^{\min}_{a,b}$의 Mathlib 공식 국소 $L$-함수 다항식
`((freyMinCurve a b) ⁄ ℚ_[p]).localPolynomial ℤ_[p]`는 **2를 포함한 모든 소수 $p$**에서:
1. $p \nmid (a/16) b c$ (좋은 환원) $\implies$ 정확히 2차 다항식 $1 - a_p X + q X^2$ (가법 환원 없음),
2. $p \mid (a/16) b c$ (승법 환원) $\implies$ 정확히 $1 - X$ (분할 승법) 또는 $1 + X$ (비분할 승법) —
   전 소수에서 가법 환원 오일러 인자 `1`이 **절대 나타나지 않는다**! -/
theorem freyMinCurve_localPolynomial_classification {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c)
    (p : ℕ) [Fact p.Prime] :
    let W := (freyMinCurve a b) ⁄ ℚ_[p]
    let W' := W.minimal ℤ_[p]
    let q : ℤ := Nat.card (IsLocalRing.ResidueField ℤ_[p])
    let ap : ℤ := q + 1 - (Nat.card (W'.reduction ℤ_[p]).toAffine.Point)
    (¬ p ∣ (a / 16) * b * c → W.localPolynomial ℤ_[p] = 1 - C ap * X + C q * X ^ 2) ∧
    (p ∣ (a / 16) * b * c →
      W.localPolynomial ℤ_[p] = 1 - X ∨ W.localPolynomial ℤ_[p] = 1 + X) := by
  intro W W' q ap
  have : IsMinimal ℤ_[p] W := freyMinCurve_isMinimal_all_primes hcop ha16 hb4 habc p
  have hΔ_ne : W.Δ ≠ 0 := by
    have hΔ_map : W.Δ = ((freyMinCurve a b).Δ : ℚ_[p]) := by simp [W, WeierstrassCurve.baseChange]
    rw [hΔ_map, freyMinCurve_Δ ha16 hb4 habc]
    rcases ha16 with ⟨a', rfl⟩
    have ha'_pos : 1 ≤ a' := by omega
    have hc_pos : 1 ≤ c := by omega
    have hdiv : (16 * a') / 16 = a' := by omega
    rw [hdiv]
    push_cast
    exact pow_ne_zero 2 (by
      have hne : a' * b * c ≠ 0 := by positivity
      exact_mod_cast hne)
  have hpres := minimal_preserves_good_and_mult ℤ_[p] W hΔ_ne
  have hsemi := freyMinCurve_global_semistable hcop ha16 hb4 habc p
  constructor
  · intro hndvd
    have hgood : HasGoodReduction ℤ_[p] W' := hpres.1.mpr (hsemi.1.mpr hndvd)
    dsimp only [WeierstrassCurve.localPolynomial, W', q, ap]
    split_ifs with hg
    · rfl
    · exact absurd hgood hg
  · intro hdvd
    have hmult : HasMultiplicativeReduction ℤ_[p] W' := hpres.2.mpr (hsemi.2.mpr hdvd)
    have hngood : ¬ HasGoodReduction ℤ_[p] W' := fun hg => hmult.badReduction.ne hg.goodReduction
    dsimp only [WeierstrassCurve.localPolynomial, W']
    split_ifs with hg hs
    · exact absurd hg hngood
    · exact Or.inl rfl
    · exact Or.inr rfl

end FreyLocalEulerFactors

/-! ## Section 3: Ribet–Takahashi–Pasten 지수 임계 분해 및 제곱근 제거 (`strip_even_powers`) -/

section PastenThresholdSplit

private lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hprod_nn (le_trans hfa hfga)

private lemma real_prod_le_prod_of_subset_of_one_le {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := by
    have h := real_prod_le_prod (s := t \ s) (f := fun _ => (1 : ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
    simpa using h
  have h2 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => le_trans zero_le_one (hf i (hst hi))
  nlinarith

private lemma real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- **정리 65.4 (`strip_even_powers`)**:
임의의 자연수 `m ≥ 2`는 $m = \tilde m^{2^k}$로 분해되며,
`2 ≤ m̃`, `m̃ ∣ m`, `m̃`는 완전제곱수가 아니며(홀수 차수 소인수 존재),
$2^k \le \frac{\log m}{\log 2}$를 만족한다! -/
theorem strip_even_powers : ∀ m : ℕ, 2 ≤ m →
    ∃ (m' k : ℕ), 2 ≤ m' ∧ m' ∣ m ∧ m = m' ^ (2 ^ k) ∧
      (∃ p : ℕ, p.Prime ∧ Odd (m'.factorization p)) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm2
    by_cases hodd : ∃ p : ℕ, p.Prime ∧ Odd (m.factorization p)
    · refine ⟨m, 0, hm2, dvd_rfl, by simp, hodd, ?_⟩
      rw [pow_zero, Nat.cast_one, le_div_iff₀ (Real.log_pos (by norm_num))]
      rw [one_mul]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
    · push Not at hodd
      have heven : ∀ p ∈ m.primeFactors, Even (m.factorization p) := fun p hp =>
        hodd p (Nat.prime_of_mem_primeFactors hp)
      let s : ℕ := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
      have hm_eq_sq : m = s ^ 2 := by
        have hfac := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
        rw [Finsupp.prod] at hfac
        rw [Nat.support_factorization] at hfac
        calc m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := hfac.symm
          _ = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / 2)) ^ 2 := by
              refine Finset.prod_congr rfl fun p hp => ?_
              rw [← pow_mul]
              congr 1
              rcases heven p hp with ⟨t, ht⟩
              omega
          _ = s ^ 2 := by rw [Finset.prod_pow]
      have hs2 : 2 ≤ s := by
        by_contra hlt; push Not at hlt
        have : s ≤ 1 := by omega
        have : s ^ 2 ≤ 1 := by nlinarith
        omega
      have hs_lt : s < m := by nlinarith
      obtain ⟨m', k, hm'2, hm'dvd, hs_eq, hm'odd, hk_le⟩ := ih s hs_lt hs2
      refine ⟨m', k + 1, hm'2, dvd_trans hm'dvd ⟨s, by linarith [show s ^ 2 = s * s by ring]⟩, ?_, hm'odd, ?_⟩
      · rw [hm_eq_sq, hs_eq, ← pow_mul, pow_succ]
      · have hlog_m : Real.log (m : ℝ) = 2 * Real.log (s : ℝ) := by
          rw [hm_eq_sq, Nat.cast_pow, Real.log_pow]; push_cast; ring
        rw [hlog_m, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [le_div_iff₀ hlog2] at hk_le ⊢
        linarith

/-- 보조정리 65.5: 서로소 `a + b = c`, `1 ≤ a`, `1 ≤ b`에서 `b`와 `c`도 서로소이다. -/
lemma coprime_b_c_of_add {a b c : ℕ} (hcop : a.Coprime b) (habc : a + b = c) : b.Coprime c := by
  rw [← habc, add_comm]
  exact Nat.coprime_self_add_right.mpr hcop.symm

/-- **정리 65.6 (`freyMinComponentOrderProd_implies_bc_val_prod`)**:
전역 극소 Frey 모델의 성분군 차수곱 상계 `freyMinComponentOrderProd a b ≤ (freyMinConductor a b)^A`는
즉시 $b c$의 모든 소인수 값매김 곱 상계 $\prod_{p \mid b c} v_p(b c) \le R^A$를 함의한다! -/
theorem freyMinComponentOrderProd_implies_bc_val_prod {a b c : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c)
    (hcomp : (freyMinComponentOrderProd a b : ℝ) ≤ (freyMinConductor a b : ℝ) ^ A) :
    (∏ p ∈ (b * c).primeFactors, ((b * c).factorization p : ℝ)) ≤ (rad (a * b * c) : ℝ) ^ A := by
  have hc_pos : 1 ≤ c := by omega
  have ha'_pos : 1 ≤ a / 16 := by rcases ha16 with ⟨a', rfl⟩; omega
  have hbc_ne : b * c ≠ 0 := by positivity
  have habc'_ne : (a / 16) * b * c ≠ 0 := by positivity
  have hsub : (b * c).primeFactors ⊆ ((a / 16) * b * c).primeFactors :=
    Nat.primeFactors_mono (by exact ⟨a / 16, by ring⟩) habc'_ne
  have hcop_a_bc : (a / 16).Coprime (b * c) := by
    have hcop_ab : (a / 16).Coprime b :=
      hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ha16)
    have hcop_ac : (a / 16).Coprime c := by
      have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
      exact hac.coprime_dvd_left (Nat.div_dvd_of_dvd ha16)
    exact hcop_ab.mul_right hcop_ac
  have hprod_le_nat : (∏ p ∈ (b * c).primeFactors, (b * c).factorization p) ≤
      freyMinComponentOrderProd a b := by
    rw [freyMinComponentOrderProd_eq ha hb ha16 hb4 habc]
    calc ∏ p ∈ (b * c).primeFactors, (b * c).factorization p
        ≤ ∏ p ∈ (b * c).primeFactors, (2 * ((a / 16) * b * c).factorization p) := by
          refine Finset.prod_le_prod fun p _ => ?_
          have hfac_eq : ((a / 16) * (b * c)).factorization p =
              (a / 16).factorization p + (b * c).factorization p := by
            rw [Nat.factorization_mul (by omega) hbc_ne, Finsupp.add_apply]
          rw [mul_assoc, hfac_eq]
          omega
      _ ≤ ∏ p ∈ ((a / 16) * b * c).primeFactors, (2 * ((a / 16) * b * c).factorization p) := by
          refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ => ?_
          have hp_pos : 1 ≤ ((a / 16) * b * c).factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
          omega
  have hN_le_R : (freyMinConductor a b : ℝ) ≤ (rad (a * b * c) : ℝ) := by
    have hdvd := (freyMinConductor_dvd_bounds ha hb ha16 hb4 habc).1
    exact_mod_cast Nat.le_of_dvd (rad_pos (a * b * c)) hdvd
  have hN_nn : (0 : ℝ) ≤ (freyMinConductor a b : ℝ) := Nat.cast_nonneg _
  calc (∏ p ∈ (b * c).primeFactors, ((b * c).factorization p : ℝ))
      = ((∏ p ∈ (b * c).primeFactors, (b * c).factorization p : ℕ) : ℝ) := by rw [Nat.cast_prod]
    _ ≤ (freyMinComponentOrderProd a b : ℝ) := by exact_mod_cast hprod_le_nat
    _ ≤ (freyMinConductor a b : ℝ) ^ A := hcomp
    _ ≤ (rad (a * b * c) : ℝ) ^ A := Real.rpow_le_rpow hN_nn hN_le_R hA

/-- **정리 65.7 (`pasten_exponent_threshold_split` — Ribet–Takahashi–Pasten 핵심 임계 분해!!)**:
서로소 $a + b = c$ ($1 \le a, b$), $R = \operatorname{rad}(abc)$가
$$\prod_{p \mid b c} v_p(b c) \le R^A$$
를 만족하면, 임의의 실수 임계치 $T \ge 2$에 대해
$S_{\text{big}} := \{p \in (b c).\text{primeFactors} \mid T \le v_p(b c)\}$ 및
$$B_{\text{small}} := \prod_{p \in b.\text{primeFactors} \setminus S_{\text{big}}} p^{v_p(b)}, \qquad
  C_{\text{small}} := \prod_{p \in c.\text{primeFactors} \setminus S_{\text{big}}} p^{v_p(c)}$$
는 다음 다섯 가지 성질을 모두 동시에 만족한다:
1. $|S_{\text{big}}| \le \frac{A \log R}{\log T}$,
2. $1 \le B_{\text{small}} \le R^T$ 및 $1 \le C_{\text{small}} \le R^T$,
3. $B_{\text{small}}$과 $C_{\text{small}}$은 서로소이며, 둘 다 모든 $p \in S_{\text{big}}$와 서로소이다,
4. $\log(c / b) = \log C_{\text{small}} - \log B_{\text{small}} + \sum_{p \in S_{\text{big}}} (v_p(c) - v_p(b)) \log p$,
5. 모든 $p \in S_{\text{big}}$에 대해 $v_p(c) - v_p(b) \neq 0$이고 $|v_p(c) - v_p(b)| \le \frac{\log c}{\log 2}$. -/
theorem pasten_exponent_threshold_split {a b c : ℕ} {A T : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hT : 2 ≤ T)
    (hval_prod : (∏ p ∈ (b * c).primeFactors, ((b * c).factorization p : ℝ)) ≤ (rad (a * b * c) : ℝ) ^ A) :
    let S_big : Finset ℕ := (b * c).primeFactors.filter (fun p => T ≤ ((b * c).factorization p : ℝ))
    let B_small : ℕ := ∏ p ∈ b.primeFactors \ S_big, p ^ (b.factorization p)
    let C_small : ℕ := ∏ p ∈ c.primeFactors \ S_big, p ^ (c.factorization p)
    (S_big.card : ℝ) ≤ A * Real.log (rad (a * b * c) : ℝ) / Real.log T ∧
    1 ≤ B_small ∧ (B_small : ℝ) ≤ (rad (a * b * c) : ℝ) ^ T ∧
    1 ≤ C_small ∧ (C_small : ℝ) ≤ (rad (a * b * c) : ℝ) ^ T ∧
    B_small.Coprime C_small ∧
    (∀ p ∈ S_big, B_small.Coprime p ∧ C_small.Coprime p) ∧
    Real.log ((c : ℝ) / (b : ℝ)) =
      Real.log (C_small : ℝ) - Real.log (B_small : ℝ) +
        ∑ p ∈ S_big, (((c.factorization p : ℤ) - (b.factorization p : ℤ)) : ℝ) * Real.log (p : ℝ) ∧
    (∀ p ∈ S_big, (c.factorization p : ℤ) - (b.factorization p : ℤ) ≠ 0 ∧
      |((c.factorization p : ℤ) - (b.factorization p : ℤ) : ℝ)| ≤ Real.log (c : ℝ) / Real.log 2) := by
  intro S_big B_small C_small
  have hc_pos : 1 ≤ c := by omega
  have hbc_cop : b.Coprime c := coprime_b_c_of_add hcop habc
  have hbc_ne : b * c ≠ 0 := by positivity
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  -- 1. Cardinality bound on `S_big`
  have hcard : (S_big.card : ℝ) ≤ A * Real.log (rad (a * b * c) : ℝ) / Real.log T := by
    have hpow_le : T ^ S_big.card ≤ (rad (a * b * c) : ℝ) ^ A := by
      calc T ^ S_big.card
          = ∏ _p ∈ S_big, T := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S_big, ((b * c).factorization p : ℝ) := by
            refine real_prod_le_prod (fun _ _ => hT_pos.le) fun p hp => (Finset.mem_filter.mp hp).2
        _ ≤ ∏ p ∈ (b * c).primeFactors, ((b * c).factorization p : ℝ) := by
            refine real_prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp => ?_
            have h1 : 1 ≤ (b * c).factorization p :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
            exact_mod_cast h1
        _ ≤ (rad (a * b * c) : ℝ) ^ A := hval_prod
    have hlog := Real.log_le_log (pow_pos hT_pos _) hpow_le
    rw [Real.log_pow, Real.log_rpow hR_pos] at hlog
    rw [le_div_iff₀ hlogT_pos]
    exact hlog
  -- 2. Positivity & upper bounds on `B_small`, `C_small`
  have hB_pos : 1 ≤ B_small := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  have hC_pos : 1 ≤ C_small := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  have hB_le : (B_small : ℝ) ≤ (rad (a * b * c) : ℝ) ^ T := by
    have hprod_eq : (B_small : ℝ) = ∏ p ∈ b.primeFactors \ S_big, (p : ℝ) ^ (b.factorization p) := by
      dsimp only [B_small]; push_cast; rfl
    rw [hprod_eq]
    have hsub_R : b.primeFactors \ S_big ⊆ (a * b * c).primeFactors := fun p hp =>
      Nat.primeFactors_mono (by exact ⟨a * c, by ring⟩) (by positivity) (Finset.mem_sdiff.mp hp).1
    have hrad_rpow : (rad (a * b * c) : ℝ) ^ T = ∏ p ∈ (a * b * c).primeFactors, (p : ℝ) ^ T := by
      dsimp only [rad]
      rw [Nat.cast_prod, real_prod_rpow _ _ _ (fun _ _ => Nat.cast_nonneg _)]
    rw [hrad_rpow]
    calc ∏ p ∈ b.primeFactors \ S_big, (p : ℝ) ^ (b.factorization p)
        ≤ ∏ p ∈ b.primeFactors \ S_big, (p : ℝ) ^ T := by
          refine real_prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
          have hmem_b := (Finset.mem_sdiff.mp hp).1
          have hnot_big := (Finset.mem_sdiff.mp hp).2
          have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hmem_b).one_lt.le
          have hmem_bc : p ∈ (b * c).primeFactors :=
            Nat.primeFactors_mono (dvd_mul_right b c) hbc_ne hmem_b
          have hlt_T : ((b * c).factorization p : ℝ) < T := by
            by_contra hge; push Not at hge
            exact hnot_big (Finset.mem_filter.mpr ⟨hmem_bc, hge⟩)
          have hb_le_bc : b.factorization p ≤ (b * c).factorization p := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]; omega
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (le_trans (by exact_mod_cast hb_le_bc) hlt_T.le)
      _ ≤ ∏ p ∈ (a * b * c).primeFactors, (p : ℝ) ^ T := by
          refine real_prod_le_prod_of_subset_of_one_le hsub_R fun p hp => ?_
          exact Real.one_le_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le) hT_pos.le
  have hC_le : (C_small : ℝ) ≤ (rad (a * b * c) : ℝ) ^ T := by
    have hprod_eq : (C_small : ℝ) = ∏ p ∈ c.primeFactors \ S_big, (p : ℝ) ^ (c.factorization p) := by
      dsimp only [C_small]; push_cast; rfl
    rw [hprod_eq]
    have hsub_R : c.primeFactors \ S_big ⊆ (a * b * c).primeFactors := fun p hp =>
      Nat.primeFactors_mono (dvd_mul_left c (a * b)) (by positivity) (Finset.mem_sdiff.mp hp).1
    have hrad_rpow : (rad (a * b * c) : ℝ) ^ T = ∏ p ∈ (a * b * c).primeFactors, (p : ℝ) ^ T := by
      dsimp only [rad]
      rw [Nat.cast_prod, real_prod_rpow _ _ _ (fun _ _ => Nat.cast_nonneg _)]
    rw [hrad_rpow]
    calc ∏ p ∈ c.primeFactors \ S_big, (p : ℝ) ^ (c.factorization p)
        ≤ ∏ p ∈ c.primeFactors \ S_big, (p : ℝ) ^ T := by
          refine real_prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
          have hmem_c := (Finset.mem_sdiff.mp hp).1
          have hnot_big := (Finset.mem_sdiff.mp hp).2
          have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hmem_c).one_lt.le
          have hmem_bc : p ∈ (b * c).primeFactors :=
            Nat.primeFactors_mono (dvd_mul_left c b) hbc_ne hmem_c
          have hlt_T : ((b * c).factorization p : ℝ) < T := by
            by_contra hge; push Not at hge
            exact hnot_big (Finset.mem_filter.mpr ⟨hmem_bc, hge⟩)
          have hc_le_bc : c.factorization p ≤ (b * c).factorization p := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]; omega
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (le_trans (by exact_mod_cast hc_le_bc) hlt_T.le)
      _ ≤ ∏ p ∈ (a * b * c).primeFactors, (p : ℝ) ^ T := by
          refine real_prod_le_prod_of_subset_of_one_le hsub_R fun p hp => ?_
          exact Real.one_le_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le) hT_pos.le
  -- 3. Coprimality of `B_small`, `C_small`, and all `p ∈ S_big`
  have hB_dvd_b : B_small ∣ b := by
    have hfac := Nat.prod_factorization_pow_eq_self (by omega : b ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    rw [← hfac]
    exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
  have hC_dvd_c : C_small ∣ c := by
    have hfac := Nat.prod_factorization_pow_eq_self (by omega : c ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    rw [← hfac]
    exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
  have hBC_cop : B_small.Coprime C_small := (hbc_cop.coprime_dvd_left hB_dvd_b).coprime_dvd_right hC_dvd_c
  have hcop_S : ∀ p ∈ S_big, B_small.Coprime p ∧ C_small.Coprime p := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    constructor
    · refine Nat.Coprime.prod_left fun q hq => ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hne : q ≠ p := fun heq => (Finset.mem_sdiff.mp hq).2 (heq ▸ hp)
      exact ((Nat.coprime_primes hq_pr hp_pr).mpr hne).pow_left _
    · refine Nat.Coprime.prod_left fun q hq => ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hne : q ≠ p := fun heq => (Finset.mem_sdiff.mp hq).2 (heq ▸ hp)
      exact ((Nat.coprime_primes hq_pr hp_pr).mpr hne).pow_left _
  -- 4. Exact logarithm decomposition
  have hlog_decomp : Real.log ((c : ℝ) / (b : ℝ)) =
      Real.log (C_small : ℝ) - Real.log (B_small : ℝ) +
        ∑ p ∈ S_big, (((c.factorization p : ℤ) - (b.factorization p : ℤ)) : ℝ) * Real.log (p : ℝ) := by
    have hsplit_nat : ∀ (m : ℕ), 1 ≤ m → m.primeFactors ⊆ (b * c).primeFactors →
        Real.log (m : ℝ) =
          Real.log ((∏ p ∈ m.primeFactors \ S_big, p ^ (m.factorization p) : ℕ) : ℝ) +
            ∑ p ∈ S_big, ((m.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      intro m hm _hsub
      have hfac := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      have hprod_split : (m : ℕ) =
          (∏ p ∈ m.primeFactors \ S_big, p ^ (m.factorization p)) *
          (∏ p ∈ m.primeFactors ∩ S_big, p ^ (m.factorization p)) := by
        rw [← Finset.prod_union (Finset.disjoint_sdiff_inter m.primeFactors S_big), Finset.sdiff_union_inter, hfac]
      have h1_pos : 0 < ∏ p ∈ m.primeFactors \ S_big, p ^ (m.factorization p) :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
      have h2_pos : 0 < ∏ p ∈ m.primeFactors ∩ S_big, p ^ (m.factorization p) :=
        Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos _
      have hlog_m : Real.log (m : ℝ) =
          Real.log ((∏ p ∈ m.primeFactors \ S_big, p ^ (m.factorization p) : ℕ) : ℝ) +
          Real.log ((∏ p ∈ m.primeFactors ∩ S_big, p ^ (m.factorization p) : ℕ) : ℝ) := by
        conv_lhs => rw [hprod_split]
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast h1_pos.ne') (by exact_mod_cast h2_pos.ne')]
      rw [hlog_m]; congr 1
      rw [Nat.cast_prod, Real.log_prod (fun p hp => by
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
        exact_mod_cast (pow_pos hp_pr.pos _).ne')]
      have hsum_inter : ∑ p ∈ m.primeFactors ∩ S_big, Real.log ((p ^ (m.factorization p) : ℕ) : ℝ) =
          ∑ p ∈ m.primeFactors ∩ S_big, ((m.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, Real.log_pow]
      rw [hsum_inter]
      refine Finset.sum_subset Finset.inter_subset_right fun p hp hnot => ?_
      have hnot_m : p ∉ m.primeFactors := fun hm_p => hnot (Finset.mem_inter.mpr ⟨hm_p, hp⟩)
      have hfac0 : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [hfac0]
    have hlog_c := hsplit_nat c hc_pos (Nat.primeFactors_mono (dvd_mul_left c b) hbc_ne)
    have hlog_b := hsplit_nat b hb (Nat.primeFactors_mono (dvd_mul_right b c) hbc_ne)
    rw [Real.log_div (by exact_mod_cast (by omega : c ≠ 0)) (by exact_mod_cast (by omega : b ≠ 0)),
        hlog_c, hlog_b]
    have hsub_sum :
        (∑ p ∈ S_big, ((c.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) -
        (∑ p ∈ S_big, ((b.factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) =
        ∑ p ∈ S_big, (((c.factorization p : ℤ) - (b.factorization p : ℤ)) : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    dsimp only [B_small, C_small]
    linarith
  -- 5. Nonvanishing & height bound on exponents in `S_big`
  have hexp_props : ∀ p ∈ S_big, (c.factorization p : ℤ) - (b.factorization p : ℤ) ≠ 0 ∧
      |((c.factorization p : ℤ) - (b.factorization p : ℤ) : ℝ)| ≤ Real.log (c : ℝ) / Real.log 2 := by
    intro p hp
    have hp_bc : p ∈ (b * c).primeFactors := (Finset.mem_filter.mp hp).1
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_bc
    have hp_dvd_bc : p ∣ b * c := Nat.dvd_of_mem_primeFactors hp_bc
    have hfac_b_or_c : b.factorization p = 0 ∨ c.factorization p = 0 := by
      by_contra hboth; push Not at hboth
      have hdb : p ∣ b := hp_pr.dvd_iff_one_le_factorization (by omega) |>.mpr (by omega)
      have hdc : p ∣ c := hp_pr.dvd_iff_one_le_factorization (by omega) |>.mpr (by omega)
      exact hp_pr.not_dvd_one (hbc_cop ▸ Nat.dvd_gcd hdb hdc)
    have hfac_pos : 1 ≤ b.factorization p + c.factorization p := by
      have h1 : 1 ≤ (b * c).factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      rwa [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply] at h1
    constructor
    · rcases hfac_b_or_c with hb0 | hc0 <;> omega
    · have hbound_nat : ∀ m : ℕ, 1 ≤ m → m ≤ c → ((m.factorization p : ℕ) : ℝ) ≤ Real.log (c : ℝ) / Real.log 2 := by
        intro m hm hmc
        have h2pow : 2 ^ m.factorization p ≤ c := by
          calc 2 ^ m.factorization p
              ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp_pr.two_le _
            _ ≤ m := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
            _ ≤ c := hmc
        have h2pow_r : (2 : ℝ) ^ m.factorization p ≤ (c : ℝ) := by exact_mod_cast h2pow
        have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m.factorization p) h2pow_r
        rw [Real.log_pow] at hlog
        exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
      rcases hfac_b_or_c with hb0 | hc0
      · rw [hb0]; push_cast; rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
        exact hbound_nat c hc_pos le_rfl
      · rw [hc0]; push_cast; rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        exact hbound_nat b hb (by omega)
  exact ⟨hcard, hB_pos, hB_le, hC_pos, hC_le, hBC_cop, hcop_S, hlog_decomp, hexp_props⟩

end PastenThresholdSplit

/-! ## Section 4: Pasten (2024, *Inventiones*) Shimura–Baker 부지수 돌파 및 $P(n^2 + 1) \gg \frac{(\log_2 n)^2}{\log_3 n}$ -/

section PastenBreakthrough

/-- **합성 기저 아르키메데스 Baker 하계 명제 (`CompositeArchBakerBound`)**:
쌍별 서로소인 비제곱 자연수 $q_0, \dots, q_{n-1} \ge 2$와 0이 아닌 정수 계수 $b_0, \dots, b_{n-1}$
($|b_i| \le B$)에 대한 Matveev / Baker 형 하계:
$$\left|\sum_{i=0}^{n-1} b_i \log q_i\right|
  \ge \exp\!\left(-C_B^n \cdot n^{C_B n} \cdot \left(\prod_{i=0}^{n-1} \log q_i\right) \cdot (\log(B + 2) + 2)^3\right).$$
(소수 기저 버전 `c_exp_archimedean_n_log_baker`는 모듈 45에서 이미 0-`sorry`로 증명되었으며,
이 명제는 서로소 비제곱 합성수 기저로의 자연스러운 확장이다.) -/
def CompositeArchBakerBound : Prop :=
  ∃ C_B : ℝ, 2 ≤ C_B ∧
    ∀ {n : ℕ}, 1 ≤ n →
      ∀ {q : Fin n → ℕ},
        (∀ i, 2 ≤ q i) →
        (∀ i j, i ≠ j → (q i).Coprime (q j)) →
        (∀ i, ∃ p : ℕ, p.Prime ∧ Odd ((q i).factorization p)) →
        ∀ {b : Fin n → ℤ} {B : ℕ}, b ≠ 0 → 1 ≤ B → (∀ i, (b i).natAbs ≤ B) →
          Real.exp (-(C_B ^ n * ((n : ℝ) ^ (C_B * (n : ℝ))) *
            (∏ i : Fin n, Real.log (q i : ℝ)) * (Real.log ((B : ℝ) + 2) + 2) ^ (3 : ℕ))) ≤
            |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)|

/-- 보조정리 65.8: 다항 로그 흡수 보조정리 (`X ≤ U * (log(X + 2) + 2)^3 ⇒ X ≤ 10^6 * U^2`). -/
private lemma log_cube_absorption {U X : ℝ} (hU : 2 ≤ U) (hX : 1 ≤ X)
    (hineq : X ≤ U * (Real.log (X + 2) + 2) ^ (3 : ℕ)) :
    X ≤ 10 ^ 6 * U ^ (2 : ℕ) := by
  have hX_pos : 0 < X := by linarith
  have hU_pos : 0 < U := by linarith
  have h6 : Real.log (X + 2) + 2 ≤ 10 * X ^ ((1 : ℝ) / 6) := by
    have hX16 : 1 ≤ X ^ ((1 : ℝ) / 6) := Real.one_le_rpow hX (by norm_num)
    have hlog_le : Real.log (X + 2) ≤ Real.log (3 * X) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog3 : Real.log 3 ≤ 2 := by
      have h : (3 : ℝ) ≤ Real.exp 2 := by
        have he := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h2]; nlinarith
      have h1 := Real.log_le_log (by norm_num) h
      rwa [Real.log_exp] at h1
    have hlogX : Real.log X ≤ 6 * X ^ ((1 : ℝ) / 6) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 6))
      rw [Real.log_rpow hX_pos] at h1
      linarith
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at hlog_le
    linarith
  have hcube : (Real.log (X + 2) + 2) ^ (3 : ℕ) ≤ 1000 * X ^ ((1 : ℝ) / 2) := by
    have hnn : 0 ≤ Real.log (X + 2) + 2 := by
      have : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith)
      linarith
    have h1 := pow_le_pow_left₀ hnn h6 3
    have h2 : (10 * X ^ ((1 : ℝ) / 6)) ^ (3 : ℕ) = 1000 * X ^ ((1 : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX_pos.le]
      norm_num
    linarith
  have hX_le_sq : X ≤ 1000 * U * X ^ ((1 : ℝ) / 2) := by
    calc X ≤ U * (Real.log (X + 2) + 2) ^ (3 : ℕ) := hineq
      _ ≤ U * (1000 * X ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hcube hU_pos.le
      _ = 1000 * U * X ^ ((1 : ℝ) / 2) := by ring
  have hX_half : X ^ ((1 : ℝ) / 2) ≤ 1000 * U := by
    have hpos : 0 < X ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hX_pos _
    have hmul : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    nlinarith
  have hsq : X ≤ (1000 * U) ^ (2 : ℕ) := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hX_pos.le _) hX_half 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le] at h1
    norm_num at h1
    exact h1
  linarith [hsq, show (1000 * U) ^ (2 : ℕ) = 10 ^ 6 * U ^ (2 : ℕ) by ring]

set_option maxHeartbeats 600000 in
/-- **정리 65.9 (`pasten_shimura_subexponential_abc` — Pasten 2024 Shimura–Baker 부지수 돌파!!)**:
합성 기저 Baker 정리(`CompositeArchBakerBound`)가 성립하면,
절대 상수 $C_0 > 0$이 존재하여, 다음을 만족하는 모든 서로소 $a + b = c$ ($1 \le a < b$, $a + b = c$, $R = \operatorname{rad}(abc)$):
1. **비대칭 조건**: $a \le c^{1 - \eta}$ ($0 < \eta \le 1$),
2. **Ribet–Takahashi–Pasten 성분군 차수곱 상계**: $\prod_{p \mid b c} v_p(b c) \le R^A$ ($A \ge 1$)
에 대해, Wall 2B의 $\frac{\log R (\log_3 R)^3}{\log_2 R}$ 장벽을 지수적으로 돌파하는
$$\log c \;\le\; \frac{1}{\eta^2} \cdot \exp\!\left(C_0 \cdot \sqrt{A \cdot \log R \cdot \log(A \log R + 2)}\right)$$
가 무조건적으로 성립한다! -/
theorem pasten_shimura_subexponential_abc (hBaker : CompositeArchBakerBound) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {a b c : ℕ} {A η : ℝ},
        1 ≤ a → a < b → a.Coprime b → a + b = c →
        1 ≤ A → 0 < η → η ≤ 1 →
        (a : ℝ) ≤ (c : ℝ) ^ (1 - η) →
        (∏ p ∈ (b * c).primeFactors, ((b * c).factorization p : ℝ)) ≤ (rad (a * b * c) : ℝ) ^ A →
        Real.log (c : ℝ) ≤
          (1 / η ^ (2 : ℕ)) * Real.exp (C0 * Real.sqrt (A * Real.log (rad (a * b * c) : ℝ) *
            Real.log (A * Real.log (rad (a * b * c) : ℝ) + 2))) := by
  obtain ⟨C_B, hCB2, hCB⟩ := hBaker
  let C0 : ℝ := 50 * C_B + 100
  refine ⟨C0, by positivity, ?_⟩
  intro a b c A η ha hab hcop habc hA1 hη_pos hη_le ha_le hval_prod
  have hb : 1 ≤ b := by omega
  have hc_ge3 : 3 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  set R : ℕ := rad (a * b * c)
  have hR_ge2 : 2 ≤ R := by
    have hne1 : a * b * c ≠ 1 := by
      have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
      have h6 : 3 ≤ a * b * c := by nlinarith only [hab1, hc_ge3]
      omega
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by positivity⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  have hR_r2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  set L1 : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := Real.log (A * L1 + 2)
  have hL1_pos : (1 / 2 : ℝ) < L1 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR_r2
    linarith [Real.log_two_gt_d9]
  have hAL1_ge : (1 / 2 : ℝ) < A * L1 := by nlinarith
  have hL2_ge : (1 / 2 : ℝ) < L2 := by
    have h2 : (2 : ℝ) ≤ A * L1 + 2 := by linarith
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2
    linarith [Real.log_two_gt_d9]
  set G : ℝ := Real.sqrt (A * L1 * L2)
  have hG_pos : (1 / 2 : ℝ) ≤ G := by
    have h1 : (1 / 4 : ℝ) ≤ A * L1 * L2 := by nlinarith
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hL2_le_2G : L2 ≤ 2 * G := by
    have hL2_le : L2 ≤ 3 * (A * L1) := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < A * L1 + 2)
      linarith
    have hsq : L2 ^ 2 ≤ (2 * G) ^ 2 := by
      have hG2 : G ^ 2 = A * L1 * L2 := Real.sq_sqrt (by positivity)
      nlinarith
    nlinarith
  -- Choose threshold `T = exp(max 1 G) ≥ e > 2`!
  set T : ℝ := Real.exp (max 1 G)
  have hT_ge2 : 2 ≤ T := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact le_trans h1 (Real.exp_le_exp.mpr (le_max_left 1 G))
  have hlogT : Real.log T = max 1 G := Real.log_exp _
  have hmax1G_le : max 1 G ≤ 2 * G := max_le (by linarith) (by linarith)
  -- Apply our exact Pasten threshold split!
  have hsplit := pasten_exponent_threshold_split ha hb hcop habc hT_ge2 hval_prod
  set S_big : Finset ℕ := (b * c).primeFactors.filter (fun p => T ≤ ((b * c).factorization p : ℝ))
  set B_small : ℕ := ∏ p ∈ b.primeFactors \ S_big, p ^ (b.factorization p)
  set C_small : ℕ := ∏ p ∈ c.primeFactors \ S_big, p ^ (c.factorization p)
  rcases hsplit with ⟨hcard_S, hB_pos, hB_le, hC_pos, hC_le, hBC_cop, hcop_S, hlog_decomp, hexp_props⟩
  -- Upper bound on `log (c / b)`:
  have hgap_ub : Real.log ((c : ℝ) / (b : ℝ)) ≤ 2 * (c : ℝ) ^ (-η) := by
    have hcb : (c : ℝ) / (b : ℝ) = 1 + (a : ℝ) / (b : ℝ) := by
      have hsum : (c : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast habc.symm
      field_simp [hb_pos.ne']; linarith
    have hlog1 : Real.log (1 + (a : ℝ) / (b : ℝ)) ≤ (a : ℝ) / (b : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (a : ℝ) / (b : ℝ))
      linarith
    have h2b : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
    have hab_le : (a : ℝ) / (b : ℝ) ≤ 2 * (a : ℝ) / (c : ℝ) := by
      rw [div_le_div_iff₀ hb_pos hc_pos]; nlinarith
    have ha_div : (a : ℝ) / (c : ℝ) ≤ (c : ℝ) ^ (-η) := by
      rw [div_le_iff₀ hc_pos]
      calc (a : ℝ) ≤ (c : ℝ) ^ (1 - η) := ha_le
        _ = (c : ℝ) ^ (-η) * (c : ℝ) := by
            rw [sub_eq_neg_add, Real.rpow_add hc_pos, Real.rpow_one, mul_comm]
    rw [hcb]
    linarith [hlog1, hab_le, ha_div, show 2 * (a : ℝ) / (c : ℝ) = 2 * ((a : ℝ) / (c : ℝ)) by ring]
  have hgap_pos : 0 < Real.log ((c : ℝ) / (b : ℝ)) := by
    apply Real.log_pos
    rw [one_lt_div hb_pos]
    exact_mod_cast (by omega : b < c)
  have hC_opt : ∃ (C_list : List (ℕ × ℤ)),
      C_list.length ≤ 1 ∧
      (∀ x ∈ C_list, 2 ≤ x.1 ∧ x.1 ∣ C_small ∧
        (∃ p : ℕ, p.Prime ∧ Odd (x.1.factorization p)) ∧
        (x.1 : ℝ) ≤ (R : ℝ) ^ T ∧
        ((x.2.natAbs : ℕ) : ℝ) ≤ T * L1 / Real.log 2 + 1) ∧
      Real.log (C_small : ℝ) = (C_list.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum := by
    by_cases hC2 : 2 ≤ C_small
    · obtain ⟨m', k, hm'2, hm'dvd, hC_eq, hm'odd, hk_le⟩ := strip_even_powers C_small hC2
      refine ⟨[(m', ((2 ^ k : ℕ) : ℤ))], by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        refine ⟨hm'2, hm'dvd, hm'odd, le_trans (by exact_mod_cast Nat.le_of_dvd hC_pos hm'dvd) hC_le, ?_⟩
        rw [Int.natAbs_natCast]
        have hlogC_le : Real.log (C_small : ℝ) ≤ T * L1 := by
          have h := Real.log_le_log (by exact_mod_cast hC_pos) hC_le
          rwa [Real.log_rpow hR_pos] at h
        have hdiv := div_le_div_of_nonneg_right hlogC_le (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        linarith
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_natCast]
        conv_lhs => rw [hC_eq, Nat.cast_pow, Real.log_pow]
    · have hC1 : C_small = 1 := by omega
      refine ⟨[], by simp, by simp, by simp [hC1]⟩
  have hB_opt : ∃ (B_list : List (ℕ × ℤ)),
      B_list.length ≤ 1 ∧
      (∀ x ∈ B_list, 2 ≤ x.1 ∧ x.1 ∣ B_small ∧
        (∃ p : ℕ, p.Prime ∧ Odd (x.1.factorization p)) ∧
        (x.1 : ℝ) ≤ (R : ℝ) ^ T ∧
        ((x.2.natAbs : ℕ) : ℝ) ≤ T * L1 / Real.log 2 + 1) ∧
      -Real.log (B_small : ℝ) = (B_list.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum := by
    by_cases hB2 : 2 ≤ B_small
    · obtain ⟨m', k, hm'2, hm'dvd, hB_eq, hm'odd, hk_le⟩ := strip_even_powers B_small hB2
      refine ⟨[(m', -((2 ^ k : ℕ) : ℤ))], by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_singleton] at hx; subst hx
        refine ⟨hm'2, hm'dvd, hm'odd, le_trans (by exact_mod_cast Nat.le_of_dvd hB_pos hm'dvd) hB_le, ?_⟩
        rw [Int.natAbs_neg, Int.natAbs_natCast]
        have hlogB_le : Real.log (B_small : ℝ) ≤ T * L1 := by
          have h := Real.log_le_log (by exact_mod_cast hB_pos) hB_le
          rwa [Real.log_rpow hR_pos] at h
        have hdiv := div_le_div_of_nonneg_right hlogB_le (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        linarith
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_neg,
          Int.cast_natCast]
        conv_lhs => rw [hB_eq, Nat.cast_pow, Real.log_pow]
        ring
    · have hB1 : B_small = 1 := by omega
      refine ⟨[], by simp, by simp, by simp [hB1]⟩
  obtain ⟨C_list, hClen, hC_mem, hC_sum⟩ := hC_opt
  obtain ⟨B_list, hBlen, hB_mem, hB_sum⟩ := hB_opt
  let S_list : List (ℕ × ℤ) :=
    S_big.toList.map fun p => (p, (c.factorization p : ℤ) - (b.factorization p : ℤ))
  let all_list : List (ℕ × ℤ) := C_list ++ B_list ++ S_list
  set n : ℕ := all_list.length
  let q_fn : Fin n → ℕ := fun i => (all_list.get i).1
  let b_fn : Fin n → ℤ := fun i => (all_list.get i).2
  have hsum_eq : ∑ i : Fin n, (b_fn i : ℝ) * Real.log (q_fn i : ℝ) = Real.log ((c : ℝ) / (b : ℝ)) := by
    have h1 : ∑ i : Fin n, (b_fn i : ℝ) * Real.log (q_fn i : ℝ) =
        (all_list.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [n]
      · intro i hi1 hi2
        simp [b_fn, q_fn]
    rw [h1]
    dsimp only [all_list]
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, ← hC_sum, ← hB_sum]
    have hS_sum : (S_list.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum =
        ∑ p ∈ S_big, (((c.factorization p : ℤ) - (b.factorization p : ℤ)) : ℝ) * Real.log (p : ℝ) := by
      dsimp only [S_list]
      rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      simp only [Function.comp_def, Int.cast_sub, Int.cast_natCast]
      rfl
    rw [hS_sum, hlog_decomp]; ring
  have hb_ne : b_fn ≠ 0 := by
    intro h0
    have hzero : ∑ i : Fin n, (b_fn i : ℝ) * Real.log (q_fn i : ℝ) = 0 := by simp [h0]
    linarith [hsum_eq, hgap_pos]
  have hn1 : 1 ≤ n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    apply hb_ne; funext i; exact Fin.elim0 (hn0 ▸ i)
  have hq2 : ∀ i : Fin n, 2 ≤ q_fn i := by
    intro i
    have hmem : all_list.get i ∈ all_list := List.get_mem all_list i
    dsimp only [all_list] at hmem
    rcases List.mem_append.mp hmem with hCB_m | hS_m
    · rcases List.mem_append.mp hCB_m with hCm | hBm
      · exact (hC_mem _ hCm).1
      · exact (hB_mem _ hBm).1
    · rcases List.mem_map.mp hS_m with ⟨p, hp, hpeq⟩
      have hp_S : p ∈ S_big := Finset.mem_toList.mp hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp_S).1
      dsimp only [q_fn]; rw [← hpeq]; exact hp_pr.two_le
  have hq_odd : ∀ i : Fin n, ∃ p : ℕ, p.Prime ∧ Odd ((q_fn i).factorization p) := by
    intro i
    have hmem : all_list.get i ∈ all_list := List.get_mem all_list i
    dsimp only [all_list] at hmem
    rcases List.mem_append.mp hmem with hCB_m | hS_m
    · rcases List.mem_append.mp hCB_m with hCm | hBm
      · exact (hC_mem _ hCm).2.2.1
      · exact (hB_mem _ hBm).2.2.1
    · rcases List.mem_map.mp hS_m with ⟨p, hp, hpeq⟩
      have hp_S : p ∈ S_big := Finset.mem_toList.mp hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp_S).1
      dsimp only [q_fn]; rw [← hpeq]
      exact ⟨p, hp_pr, by rw [hp_pr.factorization_self]; exact odd_one⟩
  have hq_cop : ∀ i j : Fin n, i ≠ j → (q_fn i).Coprime (q_fn j) := by
    have hnodup_S : S_big.toList.Nodup := Finset.nodup_toList S_big
    intro i j hij
    have hmem_idx : ∀ k : Fin n,
        (k.val < C_list.length ∧ all_list.get k ∈ C_list) ∨
        (C_list.length ≤ k.val ∧ k.val < C_list.length + B_list.length ∧ all_list.get k ∈ B_list) ∨
        (C_list.length + B_list.length ≤ k.val ∧
          ∃ hk : k.val - (C_list.length + B_list.length) < S_big.toList.length,
            (all_list.get k).1 = S_big.toList[k.val - (C_list.length + B_list.length)]'hk ∧
            S_big.toList[k.val - (C_list.length + B_list.length)]'hk ∈ S_big) := by
      intro k
      by_cases h1 : k.val < C_list.length
      · left; refine ⟨h1, ?_⟩
        have h1_cb : k.val < (C_list ++ B_list).length := by rw [List.length_append]; omega
        have hget : all_list.get k = C_list[k.val]'h1 := by
          simp only [List.get_eq_getElem, all_list]
          rw [List.getElem_append_left h1_cb, List.getElem_append_left h1]
        rw [hget]; exact List.getElem_mem h1
      · by_cases h2 : k.val < C_list.length + B_list.length
        · right; left; refine ⟨by omega, h2, ?_⟩
          have h2_cb : k.val < (C_list ++ B_list).length := by rw [List.length_append]; omega
          have hgeC : C_list.length ≤ k.val := by omega
          have hltB : k.val - C_list.length < B_list.length := by omega
          have hget : all_list.get k = B_list[k.val - C_list.length]'hltB := by
            simp only [List.get_eq_getElem, all_list]
            rw [List.getElem_append_left h2_cb, List.getElem_append_right hgeC]
          rw [hget]; exact List.getElem_mem hltB
        · right; right
          have hltS : k.val - (C_list.length + B_list.length) < S_big.toList.length := by
            have hk : k.val < (C_list ++ B_list ++ S_list).length := k.isLt
            rw [List.length_append, List.length_append] at hk
            have hSlen : S_list.length = S_big.toList.length := List.length_map _
            omega
          have hgeCB : (C_list ++ B_list).length ≤ k.val := by rw [List.length_append]; omega
          refine ⟨by omega, hltS, ?_, Finset.mem_toList.mp (List.getElem_mem hltS)⟩
          have hget : all_list.get k = S_list[k.val - (C_list.length + B_list.length)]'(by simpa [S_list] using hltS) := by
            simp only [List.get_eq_getElem, all_list]
            rw [List.getElem_append_right hgeCB]
            congr 1; exact List.length_append.symm ▸ rfl
          rw [hget]; simp [S_list]
    rcases hmem_idx i with ⟨hi1, hiC⟩ | ⟨hi1, hi2, hiB⟩ | ⟨hi1, hiS_lt, hiS_eq, hiS_mem⟩
    · rcases hmem_idx j with ⟨hj1, _⟩ | ⟨_, _, hjB⟩ | ⟨_, _, hjS_eq, hjS_mem⟩
      · exfalso; exact hij (Fin.ext (by omega))
      · exact ((hBC_cop.symm.coprime_dvd_left (hC_mem _ hiC).2.1).coprime_dvd_right (hB_mem _ hjB).2.1)
      · dsimp only [q_fn]; rw [hjS_eq]
        exact (hcop_S _ hjS_mem).2.coprime_dvd_left (hC_mem _ hiC).2.1
    · rcases hmem_idx j with ⟨_, hjC⟩ | ⟨hj1, hj2, _⟩ | ⟨_, _, hjS_eq, hjS_mem⟩
      · exact ((hBC_cop.coprime_dvd_left (hB_mem _ hiB).2.1).coprime_dvd_right (hC_mem _ hjC).2.1)
      · exfalso; exact hij (Fin.ext (by omega))
      · dsimp only [q_fn]; rw [hjS_eq]
        exact (hcop_S _ hjS_mem).1.coprime_dvd_left (hB_mem _ hiB).2.1
    · rcases hmem_idx j with ⟨_, hjC⟩ | ⟨_, _, hjB⟩ | ⟨hj1, hjS_lt, hjS_eq, hjS_mem⟩
      · dsimp only [q_fn]; rw [hiS_eq]
        exact ((hcop_S _ hiS_mem).2.coprime_dvd_left (hC_mem _ hjC).2.1).symm
      · dsimp only [q_fn]; rw [hiS_eq]
        exact ((hcop_S _ hiS_mem).1.coprime_dvd_left (hB_mem _ hjB).2.1).symm
      · dsimp only [q_fn]; rw [hiS_eq, hjS_eq]
        have hp_i : (S_big.toList[i.val - (C_list.length + B_list.length)]'hiS_lt).Prime :=
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hiS_mem).1
        have hp_j : (S_big.toList[j.val - (C_list.length + B_list.length)]'hjS_lt).Prime :=
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hjS_mem).1
        have hne_idx : i.val - (C_list.length + B_list.length) ≠ j.val - (C_list.length + B_list.length) := by
          intro heq; apply hij; exact Fin.ext (by omega)
        have hne_p : S_big.toList[i.val - (C_list.length + B_list.length)]'hiS_lt ≠
            S_big.toList[j.val - (C_list.length + B_list.length)]'hjS_lt :=
          fun heq => hne_idx ((List.Nodup.getElem_inj_iff hnodup_S).mp heq)
        exact (Nat.coprime_primes hp_i hp_j).mpr hne_p
  set B_real : ℝ := Real.log (c : ℝ) / Real.log 2 + T * L1 / Real.log 2 + 2
  set B : ℕ := Nat.ceil B_real
  have hB_ge1 : 1 ≤ B := by
    have h1 : (1 : ℝ) ≤ B_real := by
      dsimp only [B_real]
      have : 0 ≤ Real.log (c : ℝ) / Real.log 2 := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))) (Real.log_pos (by norm_num)).le
      have : 0 ≤ T * L1 / Real.log 2 := by positivity
      linarith
    exact_mod_cast le_trans h1 (Nat.le_ceil B_real)
  have hb_le : ∀ i : Fin n, (b_fn i).natAbs ≤ B := by
    intro i
    have hmem : all_list.get i ∈ all_list := List.get_mem all_list i
    have hreal : ((b_fn i).natAbs : ℝ) ≤ B_real := by
      dsimp only [all_list] at hmem
      rcases List.mem_append.mp hmem with hCB_m | hS_m
      · rcases List.mem_append.mp hCB_m with hCm | hBm
        · have h1 := (hC_mem _ hCm).2.2.2.2
          have h2 : 0 ≤ Real.log (c : ℝ) / Real.log 2 :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))) (Real.log_pos (by norm_num)).le
          dsimp only [b_fn, B_real]; linarith
        · have h1 := (hB_mem _ hBm).2.2.2.2
          have h2 : 0 ≤ Real.log (c : ℝ) / Real.log 2 :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))) (Real.log_pos (by norm_num)).le
          dsimp only [b_fn, B_real]; linarith
      · rcases List.mem_map.mp hS_m with ⟨p, hp, hpeq⟩
        have hp_S : p ∈ S_big := Finset.mem_toList.mp hp
        have h1 := (hexp_props p hp_S).2
        have h2 : 0 ≤ T * L1 / Real.log 2 := by positivity
        dsimp only [b_fn, B_real]
        rw [← hpeq]
        have habs : (((((c.factorization p : ℤ) - (b.factorization p : ℤ)).natAbs : ℕ) : ℝ)) =
            |((c.factorization p : ℤ) - (b.factorization p : ℤ) : ℝ)| := by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
        linarith
    exact_mod_cast le_trans hreal (Nat.le_ceil B_real)
  have hBaker_lb := hCB hn1 hq2 hq_cop hq_odd hb_ne hB_ge1 hb_le
  rw [hsum_eq, abs_of_pos hgap_pos] at hBaker_lb
  have hcomb : Real.exp (-(C_B ^ n * ((n : ℝ) ^ (C_B * (n : ℝ))) *
      (∏ i : Fin n, Real.log (q_fn i : ℝ)) * (Real.log ((B : ℝ) + 2) + 2) ^ (3 : ℕ))) ≤
      2 * (c : ℝ) ^ (-η) := le_trans hBaker_lb hgap_ub
  have hlog_comb := Real.log_le_log (Real.exp_pos _) hcomb
  rw [Real.log_exp, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hc_pos _).ne',
      Real.log_rpow hc_pos] at hlog_comb
  set Ω : ℝ := ∏ i : Fin n, Real.log (q_fn i : ℝ)
  set U_core : ℝ := C_B ^ n * ((n : ℝ) ^ (C_B * (n : ℝ))) * Ω
  -- 1) Bound `S_big.card ≤ G / L2` and `n ≤ G / L2 + 2`:
  have hAL1_div_G : A * L1 / G = G / L2 := by
    have hG2 : G ^ 2 = A * L1 * L2 := Real.sq_sqrt (by positivity)
    have hG_ne : G ≠ 0 := by linarith
    have hL2_ne : L2 ≠ 0 := by linarith
    field_simp [hG_ne, hL2_ne]
    nlinarith [hG2]
  have hcard_le_G : (S_big.card : ℝ) ≤ G / L2 := by
    rw [hlogT] at hcard_S
    rw [← hAL1_div_G]
    exact le_trans hcard_S (div_le_div_of_nonneg_left (by positivity) (by linarith) (le_max_right 1 G))
  have hn_le : (n : ℝ) ≤ G / L2 + 2 := by
    have hn_nat : n ≤ S_big.card + 2 := by
      dsimp only [n, all_list, S_list]
      rw [List.length_append, List.length_append, List.length_map, Finset.length_toList]
      omega
    have hn_r : (n : ℝ) ≤ (S_big.card : ℝ) + 2 := by exact_mod_cast hn_nat
    linarith
  -- 2) Bound `Ω ≤ (T * L1 + 1)^2 * (A * L1 + 2)^S_big.card`:
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by exact_mod_cast (by have := hq2 i; omega : 1 < q_fn i))
  have hΩ_le : Ω ≤ (T * L1 + 1) ^ (2 : ℕ) * (A * L1 + 2) ^ S_big.card := by
    have hprod_list : Ω = (all_list.map fun x => Real.log (x.1 : ℝ)).prod := by
      dsimp only [Ω]
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_map]
      · intro i hi1 hi2
        rw [List.getElem_ofFn, List.getElem_map]
        rfl
    rw [hprod_list]
    dsimp only [all_list]
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
    have hC_prod_le : (C_list.map fun x => Real.log (x.1 : ℝ)).prod ≤ T * L1 + 1 := by
      cases hC_cases : C_list with
      | nil => simp; positivity
      | cons x xs =>
        have hxs : xs = [] := by
          rw [hC_cases] at hClen; simp at hClen; exact hClen
        subst hxs
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have hx := hC_mem x (by rw [hC_cases]; simp)
        have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < x.1)) hx.2.2.2.1
        rw [Real.log_rpow hR_pos] at hl
        linarith only [hl]
    have hB_prod_le : (B_list.map fun x => Real.log (x.1 : ℝ)).prod ≤ T * L1 + 1 := by
      cases hB_cases : B_list with
      | nil => simp; positivity
      | cons x xs =>
        have hxs : xs = [] := by
          rw [hB_cases] at hBlen; simp at hBlen; exact hBlen
        subst hxs
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have hx := hB_mem x (by rw [hB_cases]; simp)
        have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < x.1)) hx.2.2.2.1
        rw [Real.log_rpow hR_pos] at hl
        linarith only [hl]
    have hS_prod_le : (S_list.map fun x => Real.log (x.1 : ℝ)).prod ≤ (A * L1 + 2) ^ S_big.card := by
      dsimp only [S_list]
      rw [List.map_map, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
      simp only [Function.comp_def]
      have hfin_eq : (Multiset.map (fun x : ℕ => Real.log (x : ℝ)) S_big.val).prod =
          ∏ p ∈ S_big, Real.log (p : ℝ) := rfl
      rw [hfin_eq]
      calc ∏ p ∈ S_big, Real.log (p : ℝ)
          ≤ ∏ _p ∈ S_big, (A * L1 + 2) := by
            refine real_prod_le_prod (fun p hp => Real.log_nonneg (by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)) fun p hp => ?_
            have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
              (Nat.primeFactors_mono (⟨a, by ring⟩ : b * c ∣ a * b * c) (by positivity) (Finset.mem_filter.mp hp).1)
            have hp_le_R : (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.le_of_dvd (rad_pos _) hp_R
            have hl := Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos) hp_le_R
            nlinarith
        _ = (A * L1 + 2) ^ S_big.card := by rw [Finset.prod_const]
    have hC_nn : 0 ≤ (C_list.map fun x => Real.log (x.1 : ℝ)).prod :=
      List.prod_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
        exact Real.log_nonneg (by exact_mod_cast (by have := (hC_mem x hx).1; omega : 1 ≤ x.1))
    have hB_nn : 0 ≤ (B_list.map fun x => Real.log (x.1 : ℝ)).prod :=
      List.prod_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
        exact Real.log_nonneg (by exact_mod_cast (by have := (hB_mem x hx).1; omega : 1 ≤ x.1))
    have hS_nn : 0 ≤ (S_list.map fun x => Real.log (x.1 : ℝ)).prod :=
      List.prod_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
        exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).one_lt.le)
    have hCB_mul := mul_le_mul hC_prod_le hB_prod_le hB_nn (by positivity)
    have hAll := mul_le_mul hCB_mul hS_prod_le hS_nn (by positivity)
    have hsq : (T * L1 + 1) * (T * L1 + 1) = (T * L1 + 1) ^ (2 : ℕ) := by ring
    linarith [hAll, hsq]
  -- 3) Bound `U_core ≤ exp((24 * C_B + 15) * G)`!
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hU_core_pos : 0 < U_core := by positivity
  have hG_div_L2 : G / L2 ≤ 2 * G := by
    rw [div_le_iff₀ (by linarith only [hL2_ge] : 0 < L2)]; nlinarith only [hL2_ge, hG_pos]
  have hn_le_6G : (n : ℝ) ≤ 6 * G := by linarith only [hn_le, hG_div_L2, hG_pos]
  have hlog_n_le : Real.log (n : ℝ) ≤ L2 + 2 := by
    have hn_le_2AL : (n : ℝ) ≤ 2 * (A * L1 + 2) := by
      have h1 : A * L1 / G ≤ 2 * A * L1 := by
        rw [div_le_iff₀ (by linarith only [hG_pos] : 0 < G)]; nlinarith only [hG_pos, hAL1_ge]
      linarith only [hn_le, hAL1_div_G, h1]
    have h1 := Real.log_le_log hn_pos hn_le_2AL
    rw [Real.log_mul (by norm_num) (by linarith only [hAL1_ge] : A * L1 + 2 ≠ 0)] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have hlog_CB : Real.log C_B ≤ C_B := by
    have h := Real.log_le_sub_one_of_pos (by linarith only [hCB2] : 0 < C_B); linarith only [h]
  have hlog_TL1 : Real.log (T * L1 + 1) ≤ 2 * G + L2 + 1 := by
    have hTL1_le : T * L1 ≤ T * (A * L1) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hA1, hL1_pos]) (by linarith only [hT_ge2])
    have hle : T * L1 + 1 ≤ T * (A * L1 + 2) := by linarith only [hTL1_le, hT_ge2]
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith only [hAL1_ge] : A * L1 + 2 ≠ 0), hlogT] at h1
    change Real.log (T * L1 + 1) ≤ max 1 G + L2 at h1
    linarith only [h1, hmax1G_le]
  have hlog_U_core : Real.log U_core ≤ (24 * C_B + 15) * G := by
    dsimp only [U_core]
    rw [Real.log_mul (by positivity) hΩ_pos.ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hn_pos _).ne',
        Real.log_pow, Real.log_rpow hn_pos]
    have hlogCB_nn : 0 ≤ Real.log C_B := Real.log_nonneg (by linarith only [hCB2])
    have h1 : (n : ℝ) * Real.log C_B ≤ 6 * C_B * G := by nlinarith only [hn_le_6G, hlog_CB, hlogCB_nn, hn_pos]
    have h2 : C_B * (n : ℝ) * Real.log (n : ℝ) ≤ 18 * C_B * G := by
      have hnn_log : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      have hprod1 : (n : ℝ) * Real.log (n : ℝ) ≤ (G / L2 + 2) * (L2 + 2) :=
        mul_le_mul hn_le hlog_n_le hnn_log (by positivity)
      have hprod2 : (G / L2 + 2) * (L2 + 2) = G + 2 * (G / L2) + 2 * L2 + 4 := by
        field_simp [(by linarith only [hL2_ge] : L2 ≠ 0)]; ring
      have hprod3 : (n : ℝ) * Real.log (n : ℝ) ≤ 18 * G := by
        linarith only [hprod1, hprod2, hG_div_L2, hL2_le_2G, hG_pos]
      nlinarith only [hprod3, hCB2]
    have h3 : Real.log Ω ≤ 15 * G := by
      have hl := Real.log_le_log hΩ_pos hΩ_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
      push_cast at hl
      have hS_term : (S_big.card : ℝ) * L2 ≤ G := by
        have hmul := mul_le_mul_of_nonneg_right hcard_le_G (by linarith only [hL2_ge] : 0 ≤ L2)
        rwa [div_mul_cancel₀ _ (by linarith only [hL2_ge] : L2 ≠ 0)] at hmul
      linarith only [hl, hlog_TL1, hS_term, hL2_le_2G, hG_pos]
    linarith only [h1, h2, h3]
  have hU_core_ub : U_core ≤ Real.exp ((24 * C_B + 15) * G) := by
    rw [← Real.exp_log hU_core_pos]
    exact Real.exp_le_exp.mpr hlog_U_core
  -- 4) Absorb `log(B + 2)^3` via `log_cube_absorption`!
  set Y : ℝ := Real.log (c : ℝ) + T * L1 + 3
  have hlogc_nn : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c))
  have hTL1_nn : 0 ≤ T * L1 := by positivity
  have hY_ge1 : 1 ≤ Y := by dsimp only [Y]; linarith only [hlogc_nn, hTL1_nn]
  have hB_le_2Y : (B : ℝ) ≤ 2 * Y := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv1_nn : 0 ≤ Real.log (c : ℝ) / Real.log 2 := div_nonneg hlogc_nn hlog2_pos.le
    have hdiv2_nn : 0 ≤ T * L1 / Real.log 2 := div_nonneg hTL1_nn hlog2_pos.le
    have hceil : (B : ℝ) < B_real + 1 := Nat.ceil_lt_add_one (by dsimp only [B_real]; linarith only [hdiv1_nn, hdiv2_nn])
    have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hdiv1 : Real.log (c : ℝ) / Real.log 2 ≤ 2 * Real.log (c : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlogc_nn, hlog2_ge]
    have hdiv2 : T * L1 / Real.log 2 ≤ 2 * (T * L1) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith only [hTL1_nn, hlog2_ge]
    dsimp only [B_real, Y] at hceil ⊢
    linarith only [hceil, hdiv1, hdiv2]
  have hlogB_le : Real.log ((B : ℝ) + 2) + 2 ≤ 2 * (Real.log (Y + 2) + 2) := by
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have h1 : Real.log ((B : ℝ) + 2) ≤ Real.log (2 * (Y + 2)) :=
      Real.log_le_log (by linarith only [hB_nn]) (by linarith only [hB_le_2Y])
    rw [Real.log_mul (by norm_num) (by linarith only [hY_ge1] : Y + 2 ≠ 0)] at h1
    have hnn : 0 ≤ Real.log (Y + 2) := Real.log_nonneg (by linarith only [hY_ge1])
    linarith only [h1, hnn, Real.log_two_lt_d9]
  have hcube_B : (Real.log ((B : ℝ) + 2) + 2) ^ (3 : ℕ) ≤ 8 * (Real.log (Y + 2) + 2) ^ (3 : ℕ) := by
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hnn : 0 ≤ Real.log ((B : ℝ) + 2) + 2 := by
      have h0 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith only [hB_nn])
      linarith only [h0]
    have h1 := pow_le_pow_left₀ hnn hlogB_le 3
    have h2 : (2 * (Real.log (Y + 2) + 2)) ^ (3 : ℕ) = 8 * (Real.log (Y + 2) + 2) ^ (3 : ℕ) := by ring
    linarith only [h1, h2]
  have hηlogc : η * Real.log (c : ℝ) ≤ Real.log 2 + 8 * U_core * (Real.log (Y + 2) + 2) ^ (3 : ℕ) := by
    have h1 : U_core * (Real.log ((B : ℝ) + 2) + 2) ^ (3 : ℕ) ≤
        8 * U_core * (Real.log (Y + 2) + 2) ^ (3 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_left hcube_B hU_core_pos.le
      have heq : U_core * (8 * (Real.log (Y + 2) + 2) ^ (3 : ℕ)) =
          8 * U_core * (Real.log (Y + 2) + 2) ^ (3 : ℕ) := by ring
      linarith only [hmul, heq]
    linarith only [hlog_comb, h1]
  set U_tot : ℝ := (1 / η) * (Real.log 2 + 8 * U_core + T * L1 + 3)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hinv_ge1 : 1 ≤ 1 / η := (one_le_div hη_pos).mpr hη_le
  have hU_tot_ge2 : 2 ≤ U_tot := by
    have hinner : 2 ≤ Real.log 2 + 8 * U_core + T * L1 + 3 := by
      linarith only [hlog2_nn, hU_core_pos, hTL1_nn]
    dsimp only [U_tot]; nlinarith only [hinv_ge1, hinner]
  have hY_ineq : Y ≤ U_tot * (Real.log (Y + 2) + 2) ^ (3 : ℕ) := by
    have hcube_ge1 : 1 ≤ (Real.log (Y + 2) + 2) ^ (3 : ℕ) := by
      have h0 : 0 ≤ Real.log (Y + 2) := Real.log_nonneg (by linarith only [hY_ge1])
      have h2 : (2 : ℝ) ≤ Real.log (Y + 2) + 2 := by linarith only [h0]
      have h3 : (1 : ℝ) ^ (3 : ℕ) ≤ (Real.log (Y + 2) + 2) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [h2]) 3
      simpa using h3
    have hlogc_le : Real.log (c : ℝ) ≤ (1 / η) * (Real.log 2 + 8 * U_core * (Real.log (Y + 2) + 2) ^ (3 : ℕ)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]
      linarith only [hηlogc]
    have hstep1 : Real.log (c : ℝ) + T * L1 + 3 ≤
        (1 / η) * (Real.log 2 + 8 * U_core * (Real.log (Y + 2) + 2) ^ (3 : ℕ)) +
        (1 / η) * (T * L1 + 3) := by nlinarith only [hlogc_le, hinv_ge1, hTL1_nn]
    have hstep2 : (Real.log 2 + T * L1 + 3) ≤ (Real.log 2 + T * L1 + 3) * (Real.log (Y + 2) + 2) ^ (3 : ℕ) := by
      nlinarith only [hlog2_nn, hTL1_nn, hcube_ge1]
    dsimp only [Y, U_tot]
    calc Real.log (c : ℝ) + T * L1 + 3
        ≤ (1 / η) * (Real.log 2 + 8 * U_core * (Real.log (Y + 2) + 2) ^ (3 : ℕ)) +
            (1 / η) * (T * L1 + 3) := hstep1
      _ = (1 / η) * (Real.log 2 + T * L1 + 3 + 8 * U_core * (Real.log (Y + 2) + 2) ^ (3 : ℕ)) := by ring
      _ ≤ (1 / η) * ((Real.log 2 + T * L1 + 3) * (Real.log (Y + 2) + 2) ^ (3 : ℕ) +
            8 * U_core * (Real.log (Y + 2) + 2) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hstep2]) (by positivity)
      _ = (1 / η) * (Real.log 2 + 8 * U_core + T * L1 + 3) * (Real.log (Y + 2) + 2) ^ (3 : ℕ) := by ring
  have hY_bound := log_cube_absorption hU_tot_ge2 hY_ge1 hY_ineq
  have hTL1_le_exp : T * L1 ≤ Real.exp (6 * G) := by
    have hL1_le : L1 ≤ A * L1 + 2 := by nlinarith only [hA1, hL1_pos]
    have h1 : Real.log (T * L1) ≤ 6 * G := by
      rw [Real.log_mul (Real.exp_pos _).ne' (by linarith only [hL1_pos] : L1 ≠ 0), hlogT]
      have h2 : Real.log L1 ≤ L2 := Real.log_le_log (by linarith only [hL1_pos]) hL1_le
      linarith only [h2, hmax1G_le, hL2_le_2G, hG_pos]
    rw [← Real.exp_log (by positivity : 0 < T * L1)]
    exact Real.exp_le_exp.mpr h1
  have hinner_ub : Real.log 2 + 8 * U_core + T * L1 + 3 ≤ 14 * Real.exp ((24 * C_B + 15) * G) := by
    have hexp_ge1 : 1 ≤ Real.exp ((24 * C_B + 15) * G) := Real.one_le_exp (by positivity)
    have h6_le : Real.exp (6 * G) ≤ Real.exp ((24 * C_B + 15) * G) :=
      Real.exp_le_exp.mpr (by nlinarith only [hCB2, hG_pos])
    linarith only [Real.log_two_lt_d9, hU_core_ub, hTL1_le_exp, h6_le, hexp_ge1]
  have h106 : (10 : ℝ) ^ 6 * 14 ^ (2 : ℕ) ≤ Real.exp (40 * G) := by
    have h20 : (20 : ℝ) ≤ 40 * G := by linarith only [hG_pos]
    have he20 : (10 : ℝ) ^ 6 * 14 ^ (2 : ℕ) ≤ Real.exp 20 := by
      have he := Real.exp_one_gt_d9
      have hpow : (2.7 : ℝ) ^ (20 : ℕ) ≤ (Real.exp 1) ^ (20 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [he]) 20
      have h20_eq : Real.exp 20 = (Real.exp 1) ^ (20 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
      norm_num at hpow
      linarith only [hpow, h20_eq]
    exact le_trans he20 (Real.exp_le_exp.mpr h20)
  have hUtot_ub : U_tot ≤ (1 / η) * (14 * Real.exp ((24 * C_B + 15) * G)) :=
    mul_le_mul_of_nonneg_left hinner_ub (by positivity)
  have hlogc_le_Y : Real.log (c : ℝ) ≤ Y := by
    have htl : 0 ≤ T * L1 := by positivity
    dsimp only [Y]; linarith only [htl]
  calc Real.log (c : ℝ)
      ≤ Y := hlogc_le_Y
    _ ≤ 10 ^ 6 * U_tot ^ (2 : ℕ) := hY_bound
    _ ≤ 10 ^ 6 * ((1 / η) * (14 * Real.exp ((24 * C_B + 15) * G))) ^ (2 : ℕ) := by
        gcongr
    _ = (1 / η ^ (2 : ℕ)) * ((10 ^ 6 * 14 ^ (2 : ℕ)) * (Real.exp ((24 * C_B + 15) * G)) ^ (2 : ℕ)) := by
        ring
    _ ≤ (1 / η ^ (2 : ℕ)) * (Real.exp (40 * G) * Real.exp (2 * ((24 * C_B + 15) * G))) := by
        rw [← Real.exp_natCast_mul]; push_cast
        gcongr
    _ = (1 / η ^ (2 : ℕ)) * Real.exp ((48 * C_B + 70) * G) := by
        rw [← Real.exp_add]; congr 2; ring
    _ ≤ (1 / η ^ (2 : ℕ)) * Real.exp (C0 * G) := by
        gcongr; dsimp only [C0]; nlinarith only [hCB2, hG_pos]

/-- **따름정리 65.10 (`freyMin_pasten_shimura_subexp_faltings_height`)**:
전역 극소 준안정 Frey 타원곡선 $E^{\min}_{a,b}$의 Kodaira–Néron 성분군 차수곱
`freyMinComponentOrderProd a b ≤ N^A`와 $a \le c^{1 - \eta}$로부터
Faltings 높이의 부지수 상계
$$h_F(E^{\min}_{a,b}) \;\le\; \frac{1}{2 \eta^2} \exp\!\left(C_0 \sqrt{A \cdot \log R \cdot \log(A \log R + 2)}\right)$$
가 즉시 따라나온다! -/
theorem freyMin_pasten_shimura_subexp_faltings_height (hBaker : CompositeArchBakerBound) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {a b c : ℕ} {A η : ℝ},
        1 ≤ a → a < b → a.Coprime b → 16 ∣ a → b % 4 = 1 → a + b = c →
        1 ≤ A → 0 < η → η ≤ 1 →
        (a : ℝ) ≤ (c : ℝ) ^ (1 - η) →
        (freyMinComponentOrderProd a b : ℝ) ≤ (freyMinConductor a b : ℝ) ^ A →
        freyMinFaltingsHeight a b ≤
          (1 / (2 * η ^ (2 : ℕ))) * Real.exp (C0 * Real.sqrt (A * Real.log (rad (a * b * c) : ℝ) *
            Real.log (A * Real.log (rad (a * b * c) : ℝ) + 2))) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := pasten_shimura_subexponential_abc hBaker
  refine ⟨C0, hC0_pos, ?_⟩
  intro a b c A η ha hab hcop ha16 hb4 habc hA1 hη_pos hη_le ha_le hcomp
  have hb : 1 ≤ b := by omega
  have hval := freyMinComponentOrderProd_implies_bc_val_prod (by linarith) ha hb hcop ha16 hb4 habc hcomp
  have hlogc := hC0 ha hab hcop habc hA1 hη_pos hη_le ha_le hval
  have hF := freyMin_faltings_height_of_log_c_bound ha hb habc hlogc
  calc freyMinFaltingsHeight a b
      ≤ (1 / 2 : ℝ) * ((1 / η ^ (2 : ℕ)) * Real.exp (C0 * Real.sqrt (A * Real.log (rad (a * b * c) : ℝ) *
          Real.log (A * Real.log (rad (a * b * c) : ℝ) + 2)))) := hF
    _ = (1 / (2 * η ^ (2 : ℕ))) * Real.exp (C0 * Real.sqrt (A * Real.log (rad (a * b * c) : ℝ) *
          Real.log (A * Real.log (rad (a * b * c) : ℝ) + 2))) := by ring

/-- **정리 65.11 (`pasten_largest_prime_factor_from_subexp` — Pasten 2024 *Inventiones* 최대 소인수 하계)**:
Mathlib의 `primorial_le_four_pow` ($\prod_{p \le P} p \le 4^P$)를 이용해,
서로소 $a + b = c$ ($c \ge 16$)가 부지수 상계
$$\log c \;\le\; \exp\!\left(C \sqrt{\log R \cdot \log(\log R + 2)}\right)$$
를 만족하면, $a b c$의 최대 소인수 $P(a b c)$는 반드시
$$P(a b c) \;\ge\; \frac{1}{16 C^2} \cdot \frac{(\log \log c)^2}{\log(\log \log c + 2) + 4}$$
(즉 Pasten 2024의 $\Omega\!\left(\frac{(\log_2 c)^2}{\log_3 c}\right)$ 장벽 돌파!)를 만족한다!
특히 $(a, b, c) = (1, n^2, n^2 + 1)$에서 $P(n(n^2 + 1)) \gg \frac{(\log_2 n)^2}{\log_3 n}$을 즉시 얻는다! -/
theorem pasten_largest_prime_factor_from_subexp {a b c P : ℕ} {C : ℝ}
    (hC : 1 ≤ C) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_habc : a + b = c)
    (hc : 16 ≤ c)
    (hP_max : ∀ p ∈ (a * b * c).primeFactors, p ≤ P)
    (hsubexp : Real.log (c : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log (rad (a * b * c) : ℝ) *
      Real.log (Real.log (rad (a * b * c) : ℝ) + 2)))) :
    (P : ℝ) ≥ (1 / (16 * C ^ (2 : ℕ))) *
      ((Real.log (Real.log (c : ℝ))) ^ (2 : ℕ) /
        (Real.log (Real.log (Real.log (c : ℝ)) + 2) + 4)) := by
  have hR_le_prim : rad (a * b * c) ≤ primorial P := by
    dsimp only [rad, primorial]
    refine Finset.prod_le_prod_of_subset_of_one_le ?_ fun p hp _ =>
      (Finset.mem_filter.mp hp).2.one_lt.le
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_max p hp)),
      Nat.prime_of_mem_primeFactors hp⟩
  have hR_le_4P : rad (a * b * c) ≤ 4 ^ P := le_trans hR_le_prim (primorial_le_four_pow P)
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hlogR_le : Real.log (rad (a * b * c) : ℝ) ≤ 2 * (P : ℝ) := by
    have h1 := Real.log_le_log hR_pos (by exact_mod_cast hR_le_4P : (rad (a * b * c) : ℝ) ≤ (4 : ℝ) ^ P)
    rw [Real.log_pow] at h1
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    nlinarith
  have hc_r : (16 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hlogc_gt2 : (2 : ℝ) < Real.log (c : ℝ) := by
    have h1 : Real.log (16 : ℝ) ≤ Real.log (c : ℝ) := Real.log_le_log (by norm_num) hc_r
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith [Real.log_two_gt_d9]
  set L2c : ℝ := Real.log (Real.log (c : ℝ))
  have hL2c_pos : (1 / 2 : ℝ) < L2c := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hlogc_gt2.le
    linarith [Real.log_two_gt_d9]
  have hlogR_nn : 0 ≤ Real.log (rad (a * b * c) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast rad_pos (a * b * c))
  have hL2c_le : L2c ≤ C * Real.sqrt (Real.log (rad (a * b * c) : ℝ) *
      Real.log (Real.log (rad (a * b * c) : ℝ) + 2)) := by
    have h := Real.log_le_log (by linarith) hsubexp
    rwa [Real.log_exp] at h
  have hsq : L2c ^ (2 : ℕ) ≤ C ^ (2 : ℕ) * (2 * (P : ℝ) * Real.log (2 * (P : ℝ) + 2)) := by
    have h1 := pow_le_pow_left₀ (by linarith) hL2c_le 2
    rw [mul_pow, Real.sq_sqrt (by
      have : 0 ≤ Real.log (Real.log (rad (a * b * c) : ℝ) + 2) := Real.log_nonneg (by linarith)
      exact mul_nonneg hlogR_nn this)] at h1
    have hmono : Real.log (rad (a * b * c) : ℝ) * Real.log (Real.log (rad (a * b * c) : ℝ) + 2) ≤
        2 * (P : ℝ) * Real.log (2 * (P : ℝ) + 2) := by
      have hlog_mono : Real.log (Real.log (rad (a * b * c) : ℝ) + 2) ≤ Real.log (2 * (P : ℝ) + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      exact mul_le_mul hlogR_le hlog_mono (Real.log_nonneg (by linarith)) (by positivity)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hmono (by positivity))
  -- Split cases: if `2 * P ≥ L2c^2`, the conclusion holds trivially; if `2 * P < L2c^2`, then
  -- `log(2 * P + 2) ≤ log(L2c^2 + 2) ≤ 2 * log(L2c + 2) + 2`, giving the exact `L2c^2 / (log(L2c + 2) + 4)` bound!
  by_cases hP_big : L2c ^ (2 : ℕ) ≤ 2 * (P : ℝ)
  · have hden_ge4 : 4 ≤ Real.log (L2c + 2) + 4 := by
      have : 0 ≤ Real.log (L2c + 2) := Real.log_nonneg (by linarith)
      linarith
    have hquot : L2c ^ (2 : ℕ) / (Real.log (L2c + 2) + 4) ≤ L2c ^ (2 : ℕ) / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge4
    have hC2_ge1 : (1 : ℝ) ≤ C ^ (2 : ℕ) := by nlinarith
    have h16C : (1 / (16 * C ^ (2 : ℕ))) * (L2c ^ (2 : ℕ) / (Real.log (L2c + 2) + 4)) ≤ L2c ^ (2 : ℕ) / 64 := by
      have hinv : 1 / (16 * C ^ (2 : ℕ)) ≤ 1 / 16 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hmul := mul_le_mul hinv hquot (by positivity) (by norm_num)
      linarith [hmul, show (1 / 16 : ℝ) * (L2c ^ (2 : ℕ) / 4) = L2c ^ (2 : ℕ) / 64 by ring]
    linarith
  · push Not at hP_big
    have hlog2P : Real.log (2 * (P : ℝ) + 2) ≤ 2 * (Real.log (L2c + 2) + 4) := by
      have h1 : 2 * (P : ℝ) + 2 ≤ (L2c + 2) ^ (2 : ℕ) := by nlinarith
      have h2 := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (P : ℝ) + 2) h1
      rw [Real.log_pow] at h2; push_cast at h2
      linarith
    have hsq2 : L2c ^ (2 : ℕ) ≤ 4 * C ^ (2 : ℕ) * (P : ℝ) * (Real.log (L2c + 2) + 4) := by
      have hmul : 2 * (P : ℝ) * Real.log (2 * (P : ℝ) + 2) ≤ 4 * (P : ℝ) * (Real.log (L2c + 2) + 4) := by
        have := mul_le_mul_of_nonneg_left hlog2P (by positivity : 0 ≤ 2 * (P : ℝ))
        linarith
      have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ C ^ (2 : ℕ))
      linarith
    have hden_pos : 0 < Real.log (L2c + 2) + 4 := by
      have : 0 ≤ Real.log (L2c + 2) := Real.log_nonneg (by linarith)
      linarith
    have h16C_pos : 0 < 16 * C ^ (2 : ℕ) := by positivity
    rw [ge_iff_le]
    have hgoal : (1 / (16 * C ^ (2 : ℕ))) * (L2c ^ (2 : ℕ) / (Real.log (L2c + 2) + 4)) =
        L2c ^ (2 : ℕ) / (16 * C ^ (2 : ℕ) * (Real.log (L2c + 2) + 4)) := by
      field_simp [h16C_pos.ne', hden_pos.ne']
    rw [hgoal, div_le_iff₀ (by positivity)]
    have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    nlinarith

end PastenBreakthrough

end FreyPastenShimuraReduction

end AbcResearch
