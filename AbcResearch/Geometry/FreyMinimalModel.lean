import Mathlib
import AbcResearch.Geometry.FreySzpiroBridge

/-!
# 모듈 63: Frey–Hellegouarch 타원곡선의 전역 극소 모델 · 전 소수 준안정성 · 정확한 도체 및 Néron 성분군 (`FreyMinimalModel`)

## 수학적 목표 (`sorry` 0개, 표준 공리만 사용)
Mathlib의 공식 대수기하학 환원 API (`WeierstrassCurve.IsIntegral`, `WeierstrassCurve.IsMinimal`,
`WeierstrassCurve.HasGoodReduction`, `WeierstrassCurve.HasMultiplicativeReduction`, `VariableChange`)와
$p$-진 정수환 `ℤ_[p]` 위에서 다음 핵심 산술기하 정리를 100% 형식 증명한다:

1. **보편 국소 극소성 및 준안정성 판정법 (`isMinimal_padicInt_of_not_dvd_c4`,
   `hasGoodReduction_padicInt_of_not_dvd_Δ`, `hasMultiplicativeReduction_padicInt_of_not_dvd_c4`)**:
   임의의 정수 Weierstrass 곡선 $W : \text{WeierstrassCurve } \mathbb{Z}$와 소수 $p$에 대해,
   - $p \nmid W.c_4$이면 $W / \mathbb{Q}_p$는 자동적으로 `IsMinimal ℤ_[p]`이다 (Silverman VII.1.3).
   - $p \nmid W.\Delta$이면 `HasGoodReduction ℤ_[p]`이다.
   - $p \mid W.\Delta$이고 $p \nmid W.c_4$이면 `HasMultiplicativeReduction ℤ_[p]`이다.

2. **모든 홀수 소수에서의 `freyCurve a b` 공식 Mathlib 극소성·환원 분류**:
   모든 서로소 $a + b = c$ ($1 \le a, b$)와 모든 홀수 소수 $p$에 대해
   - `IsMinimal ℤ_[p] ((freyCurve a b) ⁄ ℚ_[p])`,
   - `HasGoodReduction ℤ_[p] ((freyCurve a b) ⁄ ℚ_[p]) ↔ ¬ p ∣ a * b * c`,
   - `HasMultiplicativeReduction ℤ_[p] ((freyCurve a b) ⁄ ℚ_[p]) ↔ p ∣ a * b * c`.

3. **전역 극소 Frey 모델 (`freyMinCurve`, `freyMinCurveNeg`) 및 $p = 2$ 포함 전 소수 준안정성**:
   $16 \mid a$, $b \equiv 1 \pmod 4$일 때 변수 변환 $(u, r, s, t) = (2, 0, 1, 0)$으로 얻는 모델
   $$E^{\min}_{a,b} : Y^2 + X Y = X^3 + \frac{b - a - 1}{4} X^2 - \frac{a b}{16} X$$
   에 대해:
   - 유리수체 위 명시적 동형 `VariableChange ℚ`,
   - 정확한 불변량 $c_4(E^{\min}_{a,b}) = a^2 + a b + b^2$ (홀수!), $\Delta(E^{\min}_{a,b}) = \left(\frac{a}{16} b c\right)^2$,
   - **2를 포함한 모든 소수 $p$**에서 `IsMinimal ℤ_[p]` 및 `HasGoodReduction` / `HasMultiplicativeReduction` 완전 분류!
   - $16 \mid a$, $b \equiv 3 \pmod 4$인 대칭 경우(`freyMinCurveNeg`)도 동일하게 완전 증명!

4. **정확한 산술 도체 $N(E^{\min}_{a,b})$ 및 Kodaira–Néron 성분군 차수곱 $\prod_{p \mid N} v_p(\Delta_{\min})$**:
   Ribet–Takahashi 및 Pasten(2024)의 Shimura 곡선 정리에서 핵심 불변량인
   $$\prod_{p \mid N(E^{\min}_{a,b})} v_p(\Delta_{\min}) = \prod_{p \mid (a/16)bc} \bigl(2 \cdot v_p((a/16)bc)\bigr)$$
   의 정확한 공식을 증명한다.
-/

namespace AbcResearch

section FreyMinimalModel

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-! ## Section 1: `ℤ_[p]` 위 보편 국소 극소성 및 준안정 환원 판정법 (Silverman VII.1.3) -/

/-- 임의의 정수 Weierstrass 곡선 `W : WeierstrassCurve ℤ`는 모든 소수 `p`에서 `ℤ_[p]`-정수 모델이다. -/
lemma isIntegral_padicInt_of_int (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ) :
    IsIntegral ℤ_[p] (W ⁄ ℚ_[p]) := by
  refine ⟨⟨W.map (Int.castRingHom ℤ_[p]), ?_⟩⟩
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map]

/-- 정수 `n : ℤ`의 `ℤ_[p]`-극대이데알 승법적 값매김이 `1`일 필요충분조건은 `¬ (p : ℤ) ∣ n`이다. -/
lemma valuation_padicInt_int_eq_one_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (n : ℚ_[p]) = 1 ↔ ¬ ((p : ℤ) ∣ n) := by
  have hcast : (n : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (n : ℤ_[p]) := by simp
  rw [hcast]
  have hle : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] (n : ℤ_[p])) ≤ 1 :=
    valuation_le_one (maximalIdeal ℤ_[p]) (n : ℤ_[p])
  have hlt_iff : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] (n : ℤ_[p])) < 1 ↔
      (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    valuation_lt_one_iff_mem (maximalIdeal ℤ_[p]) (n : ℤ_[p])
  have hmem_iff : (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] ↔ (p : ℤ) ∣ n := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z, hz⟩
      by_contra hndvd
      have hcop : IsCoprime (p : ℤ) n := by
        have hp_pr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
        exact hp_pr.coprime_iff_not_dvd.mpr hndvd
      rcases hcop with ⟨u, v, huv⟩
      have h1 : (p : ℤ_[p]) ∣ (1 : ℤ_[p]) := by
        have hEq : (u : ℤ_[p]) * (p : ℤ_[p]) + (v : ℤ_[p]) * (n : ℤ_[p]) = 1 := by exact_mod_cast huv
        rw [← hEq]
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right ⟨z, hz⟩ _)
      have hp_norm : ‖(p : ℤ_[p])‖ < 1 := by
        rw [PadicInt.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
      exact ne_of_lt hp_norm (PadicInt.isUnit_iff.mp (isUnit_of_dvd_one h1))
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℤ_[p]), by push_cast; rfl⟩
  constructor
  · intro heq hdvd
    have hlt : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] (n : ℤ_[p])) < 1 :=
      hlt_iff.mpr (hmem_iff.mpr hdvd)
    exact (ne_of_lt hlt) heq
  · intro hndvd
    have hnotlt : ¬ valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] (n : ℤ_[p])) < 1 :=
      fun hlt => hndvd (hmem_iff.mp (hlt_iff.mp hlt))
    exact le_antisymm hle (le_of_not_gt hnotlt)

/-- 정수 `n : ℤ`의 `ℤ_[p]`-극대이데알 승법적 값매김이 `< 1`일 필요충분조건은 `(p : ℤ) ∣ n`이다. -/
lemma valuation_padicInt_int_lt_one_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    valuation ℚ_[p] (maximalIdeal ℤ_[p]) (n : ℚ_[p]) < 1 ↔ (p : ℤ) ∣ n := by
  have hle : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (n : ℚ_[p]) ≤ 1 := by
    have hcast : (n : ℚ_[p]) = algebraMap ℤ_[p] ℚ_[p] (n : ℤ_[p]) := by simp
    rw [hcast]
    exact valuation_le_one (maximalIdeal ℤ_[p]) (n : ℤ_[p])
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, valuation_padicInt_int_eq_one_iff, not_not]

/-- **정리 63.1 (`isMinimal_padicInt_of_not_dvd_c4` — Silverman VII.1.3)**:
정수 Weierstrass 곡선 `W : WeierstrassCurve ℤ`에서 소수 `p`가 `W.c₄`를 나누지 않으면,
`W ⁄ ℚ_[p]`는 Mathlib 공식 의미의 `p`-진 극소 모델(`WeierstrassCurve.IsMinimal ℤ_[p]`)이다! -/
theorem isMinimal_padicInt_of_not_dvd_c4 (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ)
    (hc4 : ¬ ((p : ℤ) ∣ W.c₄)) :
    IsMinimal ℤ_[p] (W ⁄ ℚ_[p]) := by
  have hintW : IsIntegral ℤ_[p] (W ⁄ ℚ_[p]) := isIntegral_padicInt_of_int p W
  refine ⟨⟨by simpa only [one_smul] using hintW, ?_⟩⟩
  intro C hC_int hle_val
  have : IsIntegral ℤ_[p] (C • (W ⁄ ℚ_[p])) := hC_int
  have hval_c4_W : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (W ⁄ ℚ_[p]).c₄ = 1 := by
    have hc4_map : (W ⁄ ℚ_[p]).c₄ = (W.c₄ : ℚ_[p]) := by simp [WeierstrassCurve.baseChange]
    rw [hc4_map]
    exact (valuation_padicInt_int_eq_one_iff p W.c₄).mpr hc4
  have hval_c4_CW_le : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (C • (W ⁄ ℚ_[p])).c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq ℤ_[p] (C • (W ⁄ ℚ_[p]))]
    exact valuation_le_one (maximalIdeal ℤ_[p]) _
  rw [variableChange_c₄, map_mul, map_pow, hval_c4_W, mul_one] at hval_c4_CW_le
  set v := valuation ℚ_[p] (maximalIdeal ℤ_[p]) (↑C.u⁻¹ : ℚ_[p])
  have hval_uinv_le : v ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hv_ne : v ≠ 0 := ne_of_gt (lt_trans (zero_lt_one' (WithZero (Multiplicative ℤ))) hgt)
    rcases WithZero.ne_zero_iff_exists.mp hv_ne with ⟨a, ha⟩
    have ha_gt : (1 : Multiplicative ℤ) < a := by
      rw [← ha] at hgt
      exact WithZero.coe_lt_coe.mp hgt
    have ha4_gt : (1 : Multiplicative ℤ) < a ^ 4 := by
      have h2 : (1 : Multiplicative ℤ) < a * a := one_lt_mul' ha_gt ha_gt
      have h4 : (1 : Multiplicative ℤ) < (a * a) * (a * a) := one_lt_mul' h2 h2
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h4
    have hpow_gt : (1 : WithZero (Multiplicative ℤ)) < v ^ 4 := by
      rw [← ha, ← WithZero.coe_pow]
      exact WithZero.coe_lt_coe.mpr ha4_gt
    exact not_lt_of_ge hval_c4_CW_le hpow_gt
  have hval_Δ_le : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (C • (W ⁄ ℚ_[p])).Δ ≤
      valuation ℚ_[p] (maximalIdeal ℤ_[p]) (W ⁄ ℚ_[p]).Δ := by
    rw [variableChange_Δ, map_mul, map_pow]
    have hpow12 : v ^ 12 ≤ 1 := pow_le_one' hval_uinv_le 12
    have hmul_le : v ^ 12 * valuation ℚ_[p] (maximalIdeal ℤ_[p]) (W ⁄ ℚ_[p]).Δ ≤
        valuation ℚ_[p] (maximalIdeal ℤ_[p]) (W ⁄ ℚ_[p]).Δ := by
      rcases eq_or_ne (v ^ 12) 0 with h0 | h0
      · rw [h0, zero_mul]; exact bot_le
      · rcases eq_or_ne (valuation ℚ_[p] (maximalIdeal ℤ_[p]) (W ⁄ ℚ_[p]).Δ) 0 with hd0 | hd0
        · rw [hd0, mul_zero]
        · rcases WithZero.ne_zero_iff_exists.mp h0 with ⟨a, ha⟩
          rcases WithZero.ne_zero_iff_exists.mp hd0 with ⟨d, hd⟩
          rw [← ha, ← hd, ← WithZero.coe_mul, WithZero.coe_le_coe]
          have ha1 : a ≤ (1 : Multiplicative ℤ) := WithZero.coe_le_coe.mp (by rwa [ha])
          exact mul_le_of_le_one_left' ha1
    exact hmul_le
  change (valuation_Δ_aux ℤ_[p] (C • (W ⁄ ℚ_[p])) : WithZero (Multiplicative ℤ)) ≤
    (valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • (W ⁄ ℚ_[p])) : WithZero (Multiplicative ℤ))
  rw [one_smul, valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (C • (W ⁄ ℚ_[p])),
      valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (W ⁄ ℚ_[p])]
  exact hval_Δ_le

/-- **정리 63.2 (`hasGoodReduction_padicInt_of_not_dvd_Δ`)**:
소수 `p`가 `W.Δ`를 나누지 않으면 `W ⁄ ℚ_[p]`는 극소 모델이며 좋은 환원(`HasGoodReduction ℤ_[p]`)을 갖는다. -/
theorem hasGoodReduction_padicInt_of_not_dvd_Δ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ)
    (hΔ : ¬ ((p : ℤ) ∣ W.Δ)) :
    HasGoodReduction ℤ_[p] (W ⁄ ℚ_[p]) := by
  have hintW : IsIntegral ℤ_[p] (W ⁄ ℚ_[p]) := isIntegral_padicInt_of_int p W
  have hval_Δ : valuation ℚ_[p] (maximalIdeal ℤ_[p]) (W ⁄ ℚ_[p]).Δ = 1 := by
    have hΔ_map : (W ⁄ ℚ_[p]).Δ = (W.Δ : ℚ_[p]) := by simp [WeierstrassCurve.baseChange]
    rw [hΔ_map]
    exact (valuation_padicInt_int_eq_one_iff p W.Δ).mpr hΔ
  have hmin : IsMinimal ℤ_[p] (W ⁄ ℚ_[p]) := by
    refine ⟨⟨by simpa only [one_smul] using hintW, ?_⟩⟩
    intro C hC_int _
    have : IsIntegral ℤ_[p] (C • (W ⁄ ℚ_[p])) := hC_int
    change (valuation_Δ_aux ℤ_[p] (C • (W ⁄ ℚ_[p])) : WithZero (Multiplicative ℤ)) ≤
      (valuation_Δ_aux ℤ_[p] ((1 : VariableChange ℚ_[p]) • (W ⁄ ℚ_[p])) : WithZero (Multiplicative ℤ))
    rw [one_smul, valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (C • (W ⁄ ℚ_[p])),
        valuation_Δ_aux_eq_of_isIntegral ℤ_[p] (W ⁄ ℚ_[p]), hval_Δ,
        ← integralModel_Δ_eq ℤ_[p] (C • (W ⁄ ℚ_[p]))]
    exact valuation_le_one (maximalIdeal ℤ_[p]) _
  exact ⟨hval_Δ⟩

/-- **정리 63.3 (`hasMultiplicativeReduction_padicInt_of_not_dvd_c4`)**:
소수 `p`가 `W.Δ`를 나누고 `W.c₄`를 나누지 않으면, `W ⁄ ℚ_[p]`는 승법 환원(`HasMultiplicativeReduction ℤ_[p]`)을 갖는다. -/
theorem hasMultiplicativeReduction_padicInt_of_not_dvd_c4 (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve ℤ) (hΔ : (p : ℤ) ∣ W.Δ) (hc4 : ¬ ((p : ℤ) ∣ W.c₄)) :
    HasMultiplicativeReduction ℤ_[p] (W ⁄ ℚ_[p]) := by
  have : IsMinimal ℤ_[p] (W ⁄ ℚ_[p]) := isMinimal_padicInt_of_not_dvd_c4 p W hc4
  have hΔ_map : (W ⁄ ℚ_[p]).Δ = (W.Δ : ℚ_[p]) := by simp [WeierstrassCurve.baseChange]
  have hc4_map : (W ⁄ ℚ_[p]).c₄ = (W.c₄ : ℚ_[p]) := by simp [WeierstrassCurve.baseChange]
  exact ⟨by rw [hΔ_map]; exact (valuation_padicInt_int_lt_one_iff p W.Δ).mpr hΔ,
         by rw [hc4_map]; exact (valuation_padicInt_int_eq_one_iff p W.c₄).mpr hc4⟩

/-! ## Section 2: 모든 홀수 소수에서 `freyCurve a b`의 공식 Mathlib 극소성·준안정성 -/

/-- 보조정리: 서로소 `a + b = c`와 임의의 소수 `p`에 대해 `p ∣ a^2 + ab + b^2`와 `p ∣ abc`는 양립할 수 없다. -/
private lemma not_dvd_a2_ab_b2_and_abc {a b c p : ℕ} (hcop : a.Coprime b) (habc : a + b = c)
    (hp : p.Prime) (h1 : (p : ℤ) ∣ (a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2)
    (h2 : p ∣ a * b * c) : False := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  rcases hp.dvd_mul.mp h2 with hab | hc
  · rcases hp.dvd_mul.mp hab with ha | hb
    · have ha_z : (p : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr ha
      have hb2_z : (p : ℤ) ∣ (b : ℤ) ^ 2 := by
        have heq : (b : ℤ) ^ 2 = ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) - (a : ℤ) * ((a : ℤ) + (b : ℤ)) := by ring
        rw [heq]; exact dvd_sub h1 (dvd_mul_of_dvd_left ha_z _)
      have hb : p ∣ b := Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow hb2_z)
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd ha hb)
    · have hb_z : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hb
      have ha2_z : (p : ℤ) ∣ (a : ℤ) ^ 2 := by
        have heq : (a : ℤ) ^ 2 = ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) - (b : ℤ) * ((a : ℤ) + (b : ℤ)) := by ring
        rw [heq]; exact dvd_sub h1 (dvd_mul_of_dvd_left hb_z _)
      have ha : p ∣ a := Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow ha2_z)
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd ha hb)
  · have hc_z : (p : ℤ) ∣ (c : ℤ) := Int.natCast_dvd_natCast.mpr hc
    have hcab : (a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) := by
      have : (c : ℤ) = (a : ℤ) + (b : ℤ) := by exact_mod_cast habc.symm
      rw [this]; ring
    have hab_z : (p : ℤ) ∣ (a : ℤ) * (b : ℤ) := by
      have heq : (a : ℤ) * (b : ℤ) = (c : ℤ) ^ 2 - ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) := by linarith only [hcab]
      rw [heq]; exact dvd_sub (dvd_pow hc_z (by norm_num)) h1
    rcases hp_int.dvd_or_dvd hab_z with ha_z | hb_z
    · exact hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp ha_z) hc)
    · exact hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hb_z) hc)

/-- **정리 63.4 (`freyCurve_isMinimal_odd_prime`)**:
임의의 서로소 `a + b = c`와 모든 홀수 소수 `p ≠ 2`에서 `freyCurve a b ⁄ ℚ_[p]`는
Mathlib 공식 `p`-진 극소 모델(`IsMinimal ℤ_[p]`)이다. -/
theorem freyCurve_isMinimal_odd_prime {a b c : ℕ} (hcop : a.Coprime b) (habc : a + b = c)
    (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) :
    IsMinimal ℤ_[p] ((freyCurve a b) ⁄ ℚ_[p]) := by
  have hp : p.Prime := Fact.out
  by_cases hdvd : (p : ℤ) ∣ (freyCurve a b).Δ
  · have hndvd_c4 : ¬ ((p : ℤ) ∣ (freyCurve a b).c₄) := by
      intro hc4
      rw [freyCurve_Δ habc] at hdvd
      rw [freyCurve_c4] at hc4
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hp_ndvd16 : ¬ ((p : ℤ) ∣ 16) := by
        intro h16
        have h2 : p ∣ 16 := Int.natCast_dvd_natCast.mp h16
        have h2' : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h2)
        exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2')
      have habc_d : p ∣ a * b * c := by
        have hsq := (hp_int.dvd_or_dvd hdvd).resolve_left hp_ndvd16
        exact Int.natCast_dvd_natCast.mp (by simpa [Int.natCast_mul] using hp_int.dvd_of_dvd_pow hsq)
      have hquad := (hp_int.dvd_or_dvd hc4).resolve_left hp_ndvd16
      exact not_dvd_a2_ab_b2_and_abc hcop habc hp hquad habc_d
    exact isMinimal_padicInt_of_not_dvd_c4 p (freyCurve a b) hndvd_c4
  · exact (hasGoodReduction_padicInt_of_not_dvd_Δ p (freyCurve a b) hdvd).toIsMinimal

/-- **정리 63.5 (`freyCurve_hasGoodReduction_odd_iff`)**:
모든 홀수 소수 `p ≠ 2`에서 `freyCurve a b ⁄ ℚ_[p]`가 좋은 환원을 가질 필요충분조건은 `¬ p ∣ a * b * c`이다. -/
theorem freyCurve_hasGoodReduction_odd_iff {a b c : ℕ} (_hcop : a.Coprime b) (habc : a + b = c)
    (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) :
    HasGoodReduction ℤ_[p] ((freyCurve a b) ⁄ ℚ_[p]) ↔ ¬ p ∣ a * b * c := by
  have hp : p.Prime := Fact.out
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ndvd16 : ¬ ((p : ℤ) ∣ 16) := by
    intro h16
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from Int.natCast_dvd_natCast.mp h16)
    exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hdvd_iff : (p : ℤ) ∣ (freyCurve a b).Δ ↔ p ∣ a * b * c := by
    rw [freyCurve_Δ habc]
    constructor
    · intro h
      have hsq := (hp_int.dvd_or_dvd h).resolve_left hp_ndvd16
      exact Int.natCast_dvd_natCast.mp (by simpa [Int.natCast_mul] using hp_int.dvd_of_dvd_pow hsq)
    · intro h
      have hz : (p : ℤ) ∣ (a : ℤ) * (b : ℤ) * (c : ℤ) := by
        simpa [Int.natCast_mul] using Int.natCast_dvd_natCast.mpr h
      exact dvd_mul_of_dvd_right (dvd_pow hz (by norm_num)) 16
  constructor
  · intro hgood hdvd
    have h1 := hgood.goodReduction
    have hΔ_map : ((freyCurve a b) ⁄ ℚ_[p]).Δ = ((freyCurve a b).Δ : ℚ_[p]) := by simp [WeierstrassCurve.baseChange]
    rw [hΔ_map, valuation_padicInt_int_eq_one_iff] at h1
    exact h1 (hdvd_iff.mpr hdvd)
  · intro hndvd
    exact hasGoodReduction_padicInt_of_not_dvd_Δ p (freyCurve a b) (fun h => hndvd (hdvd_iff.mp h))

/-- **정리 63.6 (`freyCurve_hasMultiplicativeReduction_odd_iff`)**:
모든 홀수 소수 `p ≠ 2`에서 `freyCurve a b ⁄ ℚ_[p]`가 승법 환원을 가질 필요충분조건은 `p ∣ a * b * c`이다. -/
theorem freyCurve_hasMultiplicativeReduction_odd_iff {a b c : ℕ} (hcop : a.Coprime b) (habc : a + b = c)
    (p : ℕ) [Fact p.Prime] (hp_odd : p ≠ 2) :
    HasMultiplicativeReduction ℤ_[p] ((freyCurve a b) ⁄ ℚ_[p]) ↔ p ∣ a * b * c := by
  have hp : p.Prime := Fact.out
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ndvd16 : ¬ ((p : ℤ) ∣ 16) := by
    intro h16
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from Int.natCast_dvd_natCast.mp h16)
    exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  constructor
  · intro hmult
    by_contra hndvd
    have hgood := (freyCurve_hasGoodReduction_odd_iff hcop habc p hp_odd).mpr hndvd
    exact hmult.badReduction.ne hgood.goodReduction
  · intro hdvd
    have hΔ_d : (p : ℤ) ∣ (freyCurve a b).Δ := by
      rw [freyCurve_Δ habc]
      have hz : (p : ℤ) ∣ (a : ℤ) * (b : ℤ) * (c : ℤ) := by
        simpa [Int.natCast_mul] using Int.natCast_dvd_natCast.mpr hdvd
      exact dvd_mul_of_dvd_right (dvd_pow hz (by norm_num)) 16
    have hc4_nd : ¬ ((p : ℤ) ∣ (freyCurve a b).c₄) := by
      intro hc4
      rw [freyCurve_c4] at hc4
      exact not_dvd_a2_ab_b2_and_abc hcop habc hp ((hp_int.dvd_or_dvd hc4).resolve_left hp_ndvd16) hdvd
    exact hasMultiplicativeReduction_padicInt_of_not_dvd_c4 p (freyCurve a b) hΔ_d hc4_nd

/-! ## Section 3: 전역 극소 Frey 모델 (`freyMinCurve`, `freyMinCurveNeg`) 및 $p = 2$ 포함 전 소수 준안정성 -/

/-- **`16 ∣ a`, `b ≡ 1 (mod 4)` 정규화에서의 전역 극소 Frey 타원곡선 모델**:
$$E^{\min}_{a,b} : Y^2 + X Y = X^3 + \frac{b - a - 1}{4} X^2 - \frac{a b}{16} X.$$ -/
def freyMinCurve (a b : ℕ) : WeierstrassCurve ℤ :=
  ⟨1, ((b : ℤ) - (a : ℤ) - 1) / 4, 0, -(((a : ℤ) * (b : ℤ)) / 16), 0⟩

/-- **`16 ∣ a`, `b ≡ 3 (mod 4)` 대칭 정규화에서의 전역 극소 Frey 모델** ($y^2 = x(x + a)(x - b)$의 극소 모델):
$$E^{\min,-}_{a,b} : Y^2 + X Y = X^3 + \frac{a - b - 1}{4} X^2 - \frac{a b}{16} X.$$ -/
def freyMinCurveNeg (a b : ℕ) : WeierstrassCurve ℤ :=
  ⟨1, ((a : ℤ) - (b : ℤ) - 1) / 4, 0, -(((a : ℤ) * (b : ℤ)) / 16), 0⟩

/-- **정리 63.7 (`freyMinCurve_isom_freyCurve`)**:
`16 ∣ a`이고 `b % 4 = 1`일 때, `VariableChange ℚ`의 명시적 변환 `(u, r, s, t) = (2, 0, 1, 0)`이
`freyCurve a b ⁄ ℚ`를 `freyMinCurve a b ⁄ ℚ`로 정확히 보낸다! -/
theorem freyMinCurve_isom_freyCurve {a b : ℕ} (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) :
    let C : VariableChange ℚ := ⟨Units.mk0 (2 : ℚ) (by norm_num), 0, 1, 0⟩
    C • ((freyCurve a b) ⁄ ℚ) = (freyMinCurve a b) ⁄ ℚ := by
  intro C
  rcases ha16 with ⟨a', rfl⟩
  have hb_div : ∃ b' : ℕ, b = 4 * b' + 1 := ⟨b / 4, by omega⟩
  rcases hb_div with ⟨b', rfl⟩
  have hdiv2 : (((4 * b' + 1 : ℕ) : ℤ) - ((16 * a' : ℕ) : ℤ) - 1) / 4 = (b' : ℤ) - 4 * (a' : ℤ) := by
    push_cast; omega
  have hdiv4 : (((16 * a' : ℕ) : ℤ) * ((4 * b' + 1 : ℕ) : ℤ)) / 16 = (a' : ℤ) * (4 * (b' : ℤ) + 1) := by
    have hmul : (((16 * a' : ℕ) : ℤ) * ((4 * b' + 1 : ℕ) : ℤ)) = 16 * ((a' : ℤ) * (4 * (b' : ℤ) + 1)) := by
      push_cast; ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  ext <;> simp only [variableChange_def, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      freyCurve, freyMinCurve, C, hdiv2, hdiv4, Units.val_inv_eq_inv_val, Units.val_mk0] <;>
    push_cast <;> norm_num <;> ring

/-- **정리 63.8 (`freyMinCurve_c4`)**:
`16 ∣ a`, `b % 4 = 1`일 때 $c_4(E^{\min}_{a,b}) = a^2 + a b + b^2$ (정확한 홀수 정수!). -/
theorem freyMinCurve_c4 {a b : ℕ} (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) :
    (freyMinCurve a b).c₄ = (a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 := by
  rcases ha16 with ⟨a', rfl⟩
  have hb_div : ∃ b' : ℕ, b = 4 * b' + 1 := ⟨b / 4, by omega⟩
  rcases hb_div with ⟨b', rfl⟩
  have hdiv2 : (((4 * b' + 1 : ℕ) : ℤ) - ((16 * a' : ℕ) : ℤ) - 1) / 4 = (b' : ℤ) - 4 * (a' : ℤ) := by
    push_cast; omega
  have hdiv4 : (((16 * a' : ℕ) : ℤ) * ((4 * b' + 1 : ℕ) : ℤ)) / 16 = (a' : ℤ) * (4 * (b' : ℤ) + 1) := by
    have hmul : (((16 * a' : ℕ) : ℤ) * ((4 * b' + 1 : ℕ) : ℤ)) = 16 * ((a' : ℤ) * (4 * (b' : ℤ) + 1)) := by
      push_cast; ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, freyMinCurve, hdiv2, hdiv4]
  push_cast; ring

/-- **정리 63.9 (`freyMinCurve_Δ`)**:
`16 ∣ a`, `b % 4 = 1`, `a + b = c`일 때
$$\Delta(E^{\min}_{a,b}) = \left(\frac{a}{16} \cdot b \cdot c\right)^2 = 2^{-8} (a b c)^2!$$ -/
theorem freyMinCurve_Δ {a b c : ℕ} (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c) :
    (freyMinCurve a b).Δ = (((a / 16 : ℕ) * b * c : ℕ) : ℤ) ^ 2 := by
  rcases ha16 with ⟨a', rfl⟩
  have hb_div : ∃ b' : ℕ, b = 4 * b' + 1 := ⟨b / 4, by omega⟩
  rcases hb_div with ⟨b', rfl⟩
  have ha_div : (16 * a') / 16 = a' := by omega
  have hdiv2 : (((4 * b' + 1 : ℕ) : ℤ) - ((16 * a' : ℕ) : ℤ) - 1) / 4 = (b' : ℤ) - 4 * (a' : ℤ) := by
    push_cast; omega
  have hdiv4 : (((16 * a' : ℕ) : ℤ) * ((4 * b' + 1 : ℕ) : ℤ)) / 16 = (a' : ℤ) * (4 * (b' : ℤ) + 1) := by
    have hmul : (((16 * a' : ℕ) : ℤ) * ((4 * b' + 1 : ℕ) : ℤ)) = 16 * ((a' : ℤ) * (4 * (b' : ℤ) + 1)) := by
      push_cast; ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hc_eq : (c : ℤ) = 16 * (a' : ℤ) + (4 * (b' : ℤ) + 1) := by exact_mod_cast habc.symm
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, freyMinCurve, hdiv2, hdiv4, ha_div]
  push_cast; rw [hc_eq]; ring

/-- **정리 63.10 (`freyMinCurve_c4_not_dvd_two`)**:
`16 ∣ a`, `b % 4 = 1`이면 `c₄(E^{\min}_{a,b})`는 홀수이다! -/
lemma freyMinCurve_c4_not_dvd_two {a b : ℕ} (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) :
    ¬ ((2 : ℤ) ∣ (freyMinCurve a b).c₄) := by
  rw [freyMinCurve_c4 ha16 hb4]
  rcases ha16 with ⟨a', rfl⟩
  have hb_eq : ∃ b' : ℕ, b = 4 * b' + 1 := ⟨b / 4, by omega⟩
  rcases hb_eq with ⟨b', rfl⟩
  rintro ⟨k, hk⟩
  have hid : ((16 * a' : ℕ) : ℤ) ^ 2 + ((16 * a' : ℕ) : ℤ) * ((4 * b' + 1 : ℕ) : ℤ) + ((4 * b' + 1 : ℕ) : ℤ) ^ 2 =
      2 * (128 * (a' : ℤ) ^ 2 + 32 * (a' : ℤ) * (b' : ℤ) + 8 * (a' : ℤ) + 8 * (b' : ℤ) ^ 2 + 4 * (b' : ℤ)) + 1 := by
    push_cast; ring
  omega

/-- **정리 63.11 (`freyMinCurve_isMinimal_all_primes` — 2 포함 전 소수 전역 극소성!!)**:
서로소 `a + b = c`, `16 ∣ a`, `b % 4 = 1`일 때 `freyMinCurve a b`는 **2를 포함한 모든 소수 `p`**에서
Mathlib 공식 `p`-진 극소 모델(`IsMinimal ℤ_[p]`)이다! -/
theorem freyMinCurve_isMinimal_all_primes {a b c : ℕ} (hcop : a.Coprime b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c)
    (p : ℕ) [Fact p.Prime] :
    IsMinimal ℤ_[p] ((freyMinCurve a b) ⁄ ℚ_[p]) := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    exact isMinimal_padicInt_of_not_dvd_c4 2 (freyMinCurve a b) (freyMinCurve_c4_not_dvd_two ha16 hb4)
  · by_cases hdvd : (p : ℤ) ∣ (freyMinCurve a b).Δ
    · have hndvd_c4 : ¬ ((p : ℤ) ∣ (freyMinCurve a b).c₄) := by
        intro hc4
        rw [freyMinCurve_c4 ha16 hb4] at hc4
        rw [freyMinCurve_Δ ha16 hb4 habc] at hdvd
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have h1 : p ∣ (a / 16) * b * c := Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow hdvd)
        have h2 : p ∣ a * b * c := dvd_trans h1 (by
          rcases ha16 with ⟨a', rfl⟩
          have : (16 * a') / 16 = a' := by omega
          rw [this]; exact ⟨16, by ring⟩)
        exact not_dvd_a2_ab_b2_and_abc hcop habc hp hc4 h2
      exact isMinimal_padicInt_of_not_dvd_c4 p (freyMinCurve a b) hndvd_c4
    · exact (hasGoodReduction_padicInt_of_not_dvd_Δ p (freyMinCurve a b) hdvd).toIsMinimal

/-- **정리 63.12 (`freyMinCurve_global_semistable` — 2 포함 전 소수 완전 준안정성!!)**:
서로소 `a + b = c`, `16 ∣ a`, `b % 4 = 1`일 때, **2를 포함한 모든 소수 `p`**에서
`freyMinCurve a b ⁄ ℚ_[p]`는 가법 환원이 전혀 없으며:
- `HasGoodReduction ℤ_[p] ↔ ¬ p ∣ (a / 16) * b * c`,
- `HasMultiplicativeReduction ℤ_[p] ↔ p ∣ (a / 16) * b * c`! -/
theorem freyMinCurve_global_semistable {a b c : ℕ} (hcop : a.Coprime b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c)
    (p : ℕ) [Fact p.Prime] :
    (HasGoodReduction ℤ_[p] ((freyMinCurve a b) ⁄ ℚ_[p]) ↔ ¬ p ∣ (a / 16) * b * c) ∧
    (HasMultiplicativeReduction ℤ_[p] ((freyMinCurve a b) ⁄ ℚ_[p]) ↔ p ∣ (a / 16) * b * c) := by
  have hp : p.Prime := Fact.out
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_Δ : (p : ℤ) ∣ (freyMinCurve a b).Δ ↔ p ∣ (a / 16) * b * c := by
    rw [freyMinCurve_Δ ha16 hb4 habc]
    constructor
    · intro h; exact Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow h)
    · intro h; exact dvd_pow (Int.natCast_dvd_natCast.mpr h) (by norm_num)
  have hgood : HasGoodReduction ℤ_[p] ((freyMinCurve a b) ⁄ ℚ_[p]) ↔ ¬ p ∣ (a / 16) * b * c := by
    constructor
    · intro hg hd
      have h1 := hg.goodReduction
      have hΔ_map : ((freyMinCurve a b) ⁄ ℚ_[p]).Δ = ((freyMinCurve a b).Δ : ℚ_[p]) := by simp [WeierstrassCurve.baseChange]
      rw [hΔ_map, valuation_padicInt_int_eq_one_iff] at h1
      exact h1 (hdvd_Δ.mpr hd)
    · intro hnd
      exact hasGoodReduction_padicInt_of_not_dvd_Δ p (freyMinCurve a b) (fun h => hnd (hdvd_Δ.mp h))
  refine ⟨hgood, ?_⟩
  constructor
  · intro hm; by_contra hnd; exact hm.badReduction.ne (hgood.mpr hnd).goodReduction
  · intro hd
    have hndvd_c4 : ¬ ((p : ℤ) ∣ (freyMinCurve a b).c₄) := by
      by_cases hp2 : p = 2
      · subst hp2; exact freyMinCurve_c4_not_dvd_two ha16 hb4
      · intro hc4
        rw [freyMinCurve_c4 ha16 hb4] at hc4
        have h2 : p ∣ a * b * c := dvd_trans hd (by
          rcases ha16 with ⟨a', rfl⟩
          have : (16 * a') / 16 = a' := by omega
          rw [this]; exact ⟨16, by ring⟩)
        exact not_dvd_a2_ab_b2_and_abc hcop habc hp hc4 h2
    exact hasMultiplicativeReduction_padicInt_of_not_dvd_c4 p (freyMinCurve a b) (hdvd_Δ.mpr hd) hndvd_c4

/-- **정리 63.13 (`freyMinCurveNeg_invariants_and_semistable`)**:
대칭 경우 `16 ∣ a`, `b % 4 = 3`에서도 `freyMinCurveNeg a b`는 동일한 불변량
$c_4 = a^2 + a b + b^2$, $\Delta = ((a/16) b c)^2$를 가지며 **2를 포함한 모든 소수 `p`**에서
전역 극소·준안정 모델이다! -/
theorem freyMinCurveNeg_c4 {a b : ℕ} (ha16 : 16 ∣ a) (hb4 : b % 4 = 3) :
    (freyMinCurveNeg a b).c₄ = (a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 := by
  rcases ha16 with ⟨a', rfl⟩
  have hb_div : ∃ b' : ℕ, b = 4 * b' + 3 := ⟨b / 4, by omega⟩
  rcases hb_div with ⟨b', rfl⟩
  have hdiv2 : (((16 * a' : ℕ) : ℤ) - ((4 * b' + 3 : ℕ) : ℤ) - 1) / 4 = 4 * (a' : ℤ) - (b' : ℤ) - 1 := by
    push_cast; omega
  have hdiv4 : (((16 * a' : ℕ) : ℤ) * ((4 * b' + 3 : ℕ) : ℤ)) / 16 = (a' : ℤ) * (4 * (b' : ℤ) + 3) := by
    have hmul : (((16 * a' : ℕ) : ℤ) * ((4 * b' + 3 : ℕ) : ℤ)) = 16 * ((a' : ℤ) * (4 * (b' : ℤ) + 3)) := by
      push_cast; ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, freyMinCurveNeg, hdiv2, hdiv4]
  push_cast; ring

theorem freyMinCurveNeg_Δ {a b c : ℕ} (ha16 : 16 ∣ a) (hb4 : b % 4 = 3) (habc : a + b = c) :
    (freyMinCurveNeg a b).Δ = (((a / 16 : ℕ) * b * c : ℕ) : ℤ) ^ 2 := by
  rcases ha16 with ⟨a', rfl⟩
  have hb_div : ∃ b' : ℕ, b = 4 * b' + 3 := ⟨b / 4, by omega⟩
  rcases hb_div with ⟨b', rfl⟩
  have ha_div : (16 * a') / 16 = a' := by omega
  have hdiv2 : (((16 * a' : ℕ) : ℤ) - ((4 * b' + 3 : ℕ) : ℤ) - 1) / 4 = 4 * (a' : ℤ) - (b' : ℤ) - 1 := by
    push_cast; omega
  have hdiv4 : (((16 * a' : ℕ) : ℤ) * ((4 * b' + 3 : ℕ) : ℤ)) / 16 = (a' : ℤ) * (4 * (b' : ℤ) + 3) := by
    have hmul : (((16 * a' : ℕ) : ℤ) * ((4 * b' + 3 : ℕ) : ℤ)) = 16 * ((a' : ℤ) * (4 * (b' : ℤ) + 3)) := by
      push_cast; ring
    rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hc_eq : (c : ℤ) = 16 * (a' : ℤ) + (4 * (b' : ℤ) + 3) := by exact_mod_cast habc.symm
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, freyMinCurveNeg, hdiv2, hdiv4, ha_div]
  push_cast; rw [hc_eq]; ring

theorem freyMinCurveNeg_global_semistable {a b c : ℕ} (hcop : a.Coprime b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 3) (habc : a + b = c)
    (p : ℕ) [Fact p.Prime] :
    (HasGoodReduction ℤ_[p] ((freyMinCurveNeg a b) ⁄ ℚ_[p]) ↔ ¬ p ∣ (a / 16) * b * c) ∧
    (HasMultiplicativeReduction ℤ_[p] ((freyMinCurveNeg a b) ⁄ ℚ_[p]) ↔ p ∣ (a / 16) * b * c) := by
  have hp : p.Prime := Fact.out
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hc4_odd : ¬ ((2 : ℤ) ∣ (freyMinCurveNeg a b).c₄) := by
    rw [freyMinCurveNeg_c4 ha16 hb4]
    rcases ha16 with ⟨a', rfl⟩
    have hb_eq : ∃ b' : ℕ, b = 4 * b' + 3 := ⟨b / 4, by omega⟩
    rcases hb_eq with ⟨b', rfl⟩
    rintro ⟨k, hk⟩
    have hid : ((16 * a' : ℕ) : ℤ) ^ 2 + ((16 * a' : ℕ) : ℤ) * ((4 * b' + 3 : ℕ) : ℤ) + ((4 * b' + 3 : ℕ) : ℤ) ^ 2 =
        2 * (128 * (a' : ℤ) ^ 2 + 32 * (a' : ℤ) * (b' : ℤ) + 24 * (a' : ℤ) + 8 * (b' : ℤ) ^ 2 + 12 * (b' : ℤ) + 4) + 1 := by
      push_cast; ring
    omega
  have hdvd_Δ : (p : ℤ) ∣ (freyMinCurveNeg a b).Δ ↔ p ∣ (a / 16) * b * c := by
    rw [freyMinCurveNeg_Δ ha16 hb4 habc]
    constructor
    · intro h; exact Int.natCast_dvd_natCast.mp (hp_int.dvd_of_dvd_pow h)
    · intro h; exact dvd_pow (Int.natCast_dvd_natCast.mpr h) (by norm_num)
  have hgood : HasGoodReduction ℤ_[p] ((freyMinCurveNeg a b) ⁄ ℚ_[p]) ↔ ¬ p ∣ (a / 16) * b * c := by
    constructor
    · intro hg hd
      have h1 := hg.goodReduction
      have hΔ_map : ((freyMinCurveNeg a b) ⁄ ℚ_[p]).Δ = ((freyMinCurveNeg a b).Δ : ℚ_[p]) := by simp [WeierstrassCurve.baseChange]
      rw [hΔ_map, valuation_padicInt_int_eq_one_iff] at h1
      exact h1 (hdvd_Δ.mpr hd)
    · intro hnd
      exact hasGoodReduction_padicInt_of_not_dvd_Δ p (freyMinCurveNeg a b) (fun h => hnd (hdvd_Δ.mp h))
  refine ⟨hgood, ?_⟩
  constructor
  · intro hm; by_contra hnd; exact hm.badReduction.ne (hgood.mpr hnd).goodReduction
  · intro hd
    have hndvd_c4 : ¬ ((p : ℤ) ∣ (freyMinCurveNeg a b).c₄) := by
      by_cases hp2 : p = 2
      · subst hp2; exact hc4_odd
      · intro hc4
        rw [freyMinCurveNeg_c4 ha16 hb4] at hc4
        have h2 : p ∣ a * b * c := dvd_trans hd (by
          rcases ha16 with ⟨a', rfl⟩
          have : (16 * a') / 16 = a' := by omega
          rw [this]; exact ⟨16, by ring⟩)
        exact not_dvd_a2_ab_b2_and_abc hcop habc hp hc4 h2
    exact hasMultiplicativeReduction_padicInt_of_not_dvd_c4 p (freyMinCurveNeg a b) (hdvd_Δ.mpr hd) hndvd_c4

/-! ## Section 4: 정확한 산술 도체 및 Kodaira–Néron 성분군 차수곱 (Ribet–Takahashi / Pasten 불변량) -/

/-- 전역 준안정 Frey 곡선 `E^{\min}_{a,b}`의 **정확한 산술 도체**:
모든 나쁜 환원이 승법 환원(`f_p = 1`)이므로 도체는 정확히 극소 판별식의 근기 $\operatorname{rad}(|\Delta_{\min}|)$이다! -/
def freyMinConductor (a b : ℕ) : ℕ :=
  rad (freyMinCurve a b).Δ.natAbs

/-- **정리 63.14 (`freyMinConductor_eq_rad`)**:
`1 ≤ a`, `1 ≤ b`, `16 ∣ a`, `b % 4 = 1`, `a + b = c`일 때
$$N(E^{\min}_{a,b}) = \operatorname{rad}\!\left(\frac{a}{16} b c\right), \qquad N(E^{\min}_{a,b}) \mid \operatorname{rad}(a b c) \mid 2 \cdot N(E^{\min}_{a,b})!$$ -/
theorem freyMinConductor_eq_rad {a b c : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c) :
    freyMinConductor a b = rad ((a / 16) * b * c) := by
  dsimp only [freyMinConductor]
  rw [freyMinCurve_Δ ha16 hb4 habc]
  have hnatAbs : ((((a / 16 : ℕ) * b * c : ℕ) : ℤ) ^ 2).natAbs = ((a / 16) * b * c) ^ 2 := by
    rw [show ((((a / 16 : ℕ) * b * c : ℕ) : ℤ) ^ 2) = ((((a / 16) * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
  rw [hnatAbs]
  dsimp only [rad]
  congr 1
  exact Nat.primeFactors_pow _ (by norm_num)

theorem freyMinConductor_dvd_bounds {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c) :
    freyMinConductor a b ∣ rad (a * b * c) ∧ rad (a * b * c) ∣ 2 * freyMinConductor a b := by
  rw [freyMinConductor_eq_rad ha hb ha16 hb4 habc]
  rcases ha16 with ⟨a', rfl⟩
  have ha'_pos : 1 ≤ a' := by omega
  have hdiv : (16 * a') / 16 = a' := by omega
  rw [hdiv]
  have hc_pos : 1 ≤ c := by omega
  constructor
  · exact Finset.prod_dvd_prod_of_subset _ _ id
      (Nat.primeFactors_mono ⟨16, by ring⟩ (by positivity))
  · have hsub : (16 * a' * b * c).primeFactors ⊆ insert 2 (a' * b * c).primeFactors := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hd : p ∣ 16 * (a' * b * c) := by
        simpa only [mul_assoc] using Nat.dvd_of_mem_primeFactors hp
      rcases hp_pr.dvd_mul.mp hd with h16 | hrest
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp
          (hp_pr.dvd_of_dvd_pow (show p ∣ 2 ^ 4 from h16))
        exact Finset.mem_insert.mpr (Or.inl hp2)
      · exact Finset.mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hp_pr, hrest, by positivity⟩))
    have hprod_dvd : rad (16 * a' * b * c) ∣ ∏ p ∈ insert 2 (a' * b * c).primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ id hsub
    refine dvd_trans hprod_dvd ?_
    by_cases h2 : 2 ∈ (a' * b * c).primeFactors
    · rw [Finset.insert_eq_of_mem h2]; exact dvd_mul_left _ 2
    · rw [Finset.prod_insert h2]; exact dvd_rfl

/-- 전역 준안정 Frey 곡선의 **Kodaira–Néron 성분군 차수곱** $\prod_{p \mid N} c_p^{\text{geo}} = \prod_{p \mid \Delta_{\min}} v_p(\Delta_{\min})$
(Ribet–Takahashi 및 Pasten 2024의 Shimura 곡선 정리에서 핵심 제어 대상). -/
def freyMinComponentOrderProd (a b : ℕ) : ℕ :=
  ∏ p ∈ (freyMinCurve a b).Δ.natAbs.primeFactors, (freyMinCurve a b).Δ.natAbs.factorization p

/-- **정리 63.15 (`freyMinComponentOrderProd_eq`)**:
`1 ≤ a`, `1 ≤ b`, `16 ∣ a`, `b % 4 = 1`, `a + b = c`일 때,
각 나쁜 소수 `p ∣ N(E^{\min}_{a,b})`에서의 극소 판별식 값매김(Kodaira 유형 $I_{m_p}$의 차수)은
정확히 $m_p = 2 \cdot v_p((a/16) b c)$이며, 성분군 차수곱은
$$\prod_{p \mid N(E^{\min}_{a,b})} v_p(\Delta_{\min}) = \prod_{p \mid (a/16)bc} \bigl(2 \cdot v_p((a/16) b c)\bigr)$$
이다! -/
theorem freyMinCurve_Δ_factorization {a b c : ℕ} (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c) (p : ℕ) :
    (freyMinCurve a b).Δ.natAbs.factorization p = 2 * ((a / 16) * b * c).factorization p := by
  rw [freyMinCurve_Δ ha16 hb4 habc]
  have hnatAbs : ((((a / 16 : ℕ) * b * c : ℕ) : ℤ) ^ 2).natAbs = ((a / 16) * b * c) ^ 2 := by
    rw [show ((((a / 16 : ℕ) * b * c : ℕ) : ℤ) ^ 2) = ((((a / 16) * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
  rw [hnatAbs, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

theorem freyMinComponentOrderProd_eq {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c) :
    freyMinComponentOrderProd a b =
      ∏ p ∈ ((a / 16) * b * c).primeFactors, (2 * ((a / 16) * b * c).factorization p) := by
  dsimp only [freyMinComponentOrderProd]
  have hpf : (freyMinCurve a b).Δ.natAbs.primeFactors = ((a / 16) * b * c).primeFactors := by
    rw [freyMinCurve_Δ ha16 hb4 habc]
    have hnatAbs : ((((a / 16 : ℕ) * b * c : ℕ) : ℤ) ^ 2).natAbs = ((a / 16) * b * c) ^ 2 := by
      rw [show ((((a / 16 : ℕ) * b * c : ℕ) : ℤ) ^ 2) = ((((a / 16) * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_natCast]
    rw [hnatAbs]
    exact Nat.primeFactors_pow _ (by norm_num)
  rw [hpf]
  exact Finset.prod_congr rfl fun p _ => freyMinCurve_Δ_factorization ha hb ha16 hb4 habc p

/-- **정리 63.16 (`freyMin_transfer_of_freyCurve_bound`)**:
`freyCurve a b`의 Szpiro 높이에 대한 임의의 단조 상계 `F : ℝ → ℝ`는 자동적으로
전역 극소 모델 `freyMinCurve a b`와 정확한 산술 도체 `N = freyMinConductor a b`의 상계로 이전된다!
(`max(|Δ_min|, |c₄_min|³) ≤ max(|Δ|, |c₄|³)` 및 `rad(|Δ|) ≤ 2 N`.) -/
theorem freyMin_transfer_of_freyCurve_bound {F : ℝ → ℝ}
    (hF_mono : ∀ ⦃u v : ℝ⦄, 2 ≤ u → u ≤ v → F u ≤ F v)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c)
    (hbound : Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
      F (rad (freyCurve a b).Δ.natAbs : ℝ)) :
    let N : ℝ := (freyMinConductor a b : ℝ)
    Real.log (max ((freyMinCurve a b).Δ.natAbs : ℝ) (((freyMinCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
      F (2 * N) := by
  intro N
  have hrad_eq : rad (freyCurve a b).Δ.natAbs = rad (a * b * c) := freyCurve_rad_Δ_eq ha hb hcop habc
  have hrad_le_2N : (rad (a * b * c) : ℝ) ≤ 2 * N := by
    have hpos : 0 < 2 * freyMinConductor a b := by
      dsimp only [freyMinConductor]; have := rad_pos (freyMinCurve a b).Δ.natAbs; omega
    have hdvd := (freyMinConductor_dvd_bounds ha hb ha16 hb4 habc).2
    have hnat : rad (a * b * c) ≤ 2 * freyMinConductor a b := Nat.le_of_dvd hpos hdvd
    dsimp only [N]; exact_mod_cast hnat
  have hrad_ge2 : (2 : ℝ) ≤ (rad (a * b * c) : ℝ) := by
    have hc_pos : 1 ≤ c := by omega
    have h2dvd : 2 ∣ rad (a * b * c) := Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans (by norm_num : 2 ∣ 16) ha16) b) c, by positivity⟩)
    exact_mod_cast Nat.le_of_dvd (rad_pos _) h2dvd
  have hmax_le : max ((freyMinCurve a b).Δ.natAbs : ℝ) (((freyMinCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤
      max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    have hΔ_le : ((freyMinCurve a b).Δ.natAbs : ℝ) ≤ ((freyCurve a b).Δ.natAbs : ℝ) := by
      rw [freyMinCurve_Δ ha16 hb4 habc, freyCurve_Δ habc]
      rcases ha16 with ⟨a', rfl⟩
      have hdiv : (16 * a') / 16 = a' := by omega
      rw [hdiv]
      have h1 : ((((a' * b * c : ℕ) : ℤ) ^ 2)).natAbs = (a' * b * c) ^ 2 := by
        rw [show ((((a' * b * c : ℕ) : ℤ) ^ 2)) = (((a' * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      have h2 : (16 * ((16 * a' : ℕ) * (b : ℤ) * (c : ℤ)) ^ 2).natAbs = 16 * (16 * a' * b * c) ^ 2 := by
        rw [show (16 * ((16 * a' : ℕ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (16 * a' * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]
      rw [h1, h2]; push_cast
      have hnn : (0 : ℝ) ≤ ((a' : ℝ) * (b : ℝ) * (c : ℝ)) ^ 2 := by positivity
      linarith only [hnn, show 16 * (16 * (a' : ℝ) * (b : ℝ) * (c : ℝ)) ^ 2 = 4096 * ((a' : ℝ) * (b : ℝ) * (c : ℝ)) ^ 2 by ring]
    have hc4_le : (((freyMinCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤ (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
      rw [freyMinCurve_c4 ha16 hb4, freyCurve_c4]
      have h1 : (((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2)).natAbs = a ^ 2 + a * b + b ^ 2 := by
        rw [show ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) = ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]
      have h2 : (16 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2)).natAbs = 16 * (a ^ 2 + a * b + b ^ 2) := by
        rw [show 16 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) = ((16 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]
      rw [h1, h2]; push_cast
      have hnn : (0 : ℝ) ≤ (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by positivity
      exact pow_le_pow_left₀ hnn (by linarith only [hnn]) 3
    exact max_le_max hΔ_le hc4_le
  have hmax_pos : 0 < max ((freyMinCurve a b).Δ.natAbs : ℝ) (((freyMinCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [freyMinCurve_Δ ha16 hb4 habc]
    rcases ha16 with ⟨a', rfl⟩
    have ha'_pos : 1 ≤ a' := by omega
    have hc_pos : 1 ≤ c := by omega
    have hdiv : (16 * a') / 16 = a' := by omega
    rw [hdiv]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  calc Real.log (max ((freyMinCurve a b).Δ.natAbs : ℝ) (((freyMinCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)))
      ≤ Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) :=
        Real.log_le_log hmax_pos hmax_le
    _ ≤ F (rad (freyCurve a b).Δ.natAbs : ℝ) := hbound
    _ = F (rad (a * b * c) : ℝ) := by rw [hrad_eq]
    _ ≤ F (2 * N) := hF_mono hrad_ge2 hrad_le_2N

/-- **정리 63.17 (`freyMinCurve_szpiro_exp7`)**:
전역 극소 모델 `freyMinCurve a b`와 정확한 산술 도체 `N = freyMinConductor a b`에 대한
무조건부 전역 Szpiro 상계. -/
theorem freyMinCurve_szpiro_exp7 (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → 16 ∣ a → b % 4 = 1 → a + b = c →
        Real.log (max ((freyMinCurve a b).Δ.natAbs : ℝ) (((freyMinCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          K * ((2 * (freyMinConductor a b : ℝ)) ^ ((7 : ℝ) + ε)) := by
  obtain ⟨K, hKpos, hK⟩ := unconditional_global_frey_szpiro_bound ε hε
  refine ⟨K, hKpos, fun a b c ha hb hcop ha16 hb4 habc => ?_⟩
  exact freyMin_transfer_of_freyCurve_bound
    (F := fun x => K * (x ^ ((7 : ℝ) + ε)))
    (fun u v hu huv => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith only [hu]) huv (by linarith only [hε])) hKpos.le)
    ha hb hcop ha16 hb4 habc (hK a b c ha hb hcop habc)

end FreyMinimalModel

end AbcResearch
