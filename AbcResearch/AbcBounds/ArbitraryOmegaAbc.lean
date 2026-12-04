import Mathlib
import AbcResearch.Core.InvAut
import AbcResearch.Baker.ArchimedeanNLogBaker
import AbcResearch.Baker.PadicNLogBaker

/-!
# 모듈 27: 임의 차원 효과적 $S$-단원 정리(Mahler) 및 임의 $\omega(ab) \le k$ 전역 변하는-근기 abc 정리 (`ArbitraryOmegaAbc`)

## 핵심 돌파구 (100% 무조건부, `sorry` 0개, 표준 공리만 사용)
Module 25 (`ArchimedeanNLogBaker`, Besicovitch-반감 임의 차원 Baker 정리)와
Module 26 (`PadicNLogBaker`, 순수 유리다항식 배가 외삽 임의 차원 $p$-진 Baker 정리)을 결합하여,
기존 $|S| \le 3$ 및 $\omega(ab) \le 2$의 천장을 완전히 부수고 **임의의 유한 차원**으로 도약한다:

1. **`effective_s_unit_equation_all_finite_S` (임의 유한 소수 집합 $S$에 대한 효과적 Mahler / 고정-근기 abc 정리)**:
   임의의 유한 소수 집합 $S$ (크기 $|S| \in \mathbb{N}$ 제한 없음!)에 대해 상수 $C(S) \in \mathbb{N}$이 존재하여,
   `a + b = c`, `Nat.Coprime a b`, `(a * b * c).primeFactors ⊆ S`를 만족하는 **모든** 삼중쌍이 $c \le C(S)$를 만족한다!

2. **`global_varying_core_arbitrary_omega_ab_abc` (임의 고정 $k = \omega(ab)$ 전역 변하는-근기 abc 정리)**:
   임의의 $k \ge 1$과 $\varepsilon > 0$에 대해 전역 상수 $K(k, \varepsilon) > 0$이 존재하여,
   **모든** 서로소 $a + b = c$ ($1 \le a, b$)에서 $\omega(ab) \le k$이기만 하면 ($\omega(c)$는 무한히 커져도 무관, 소수들도 전부 변해도 무관!):
   $$\log c \le K \cdot \operatorname{rad}(abc)^{6 m^2 + 3 m + \varepsilon} \qquad (m = \max(k, 2))!$$

3. **`sharp_archimedean_n_prime_gap_abc` (임의 차원 $k \ge 2$ 최적 선형 $\Omega^1$ 아르키메데스 간격 정리)**:
   서로소 $a + b = c$에서 $\omega(bc) \le k$ ($\omega(a)$ 무제한!)이면
   $\log(c / a)$가 $\Omega(bc) = \prod_{q \mid bc} \log q$에 대해 **최적 선형 차수 $\Omega^1$**로 상계된다!
-/

namespace AbcResearch

open Finset

/-! ## 1. 임의 차수 범용 다항로그 부트스트랩 보조정리 (`bootstrap_rpow_polylog_gen`) -/

private lemma real_log_le_rpow_div_gen {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith only [h1]

/-- **범용 임의 차수 부트스트랩 보조정리**:
임의의 `α > 0`, `C ≥ 1`, `D : ℕ`, `ε > 0`에 대해 상수 `K > 0`이 존재하여,
모든 `R ≥ 2`, `Y > 0`에 대해
  `Y ≤ C * R^α * (log R + 2)^D * (log(Y + 4) + log R + 6)^D`
이면 `Y ≤ K * R^(α + ε)`! -/
theorem bootstrap_rpow_polylog_gen {α C ε : ℝ} {D : ℕ}
    (hα : 0 < α) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R Y : ℝ), 2 ≤ R → 0 < Y →
      Y ≤ C * R ^ α * (Real.log R + 2) ^ D * (Real.log (Y + 4) + Real.log R + 6) ^ D →
      Y ≤ K * R ^ (α + ε) := by
  set D' : ℕ := max D 1
  have hD'_pos : 1 ≤ D' := le_max_right D 1
  have hD_le : D ≤ D' := le_max_left D 1
  have hD'_rpos : (0 : ℝ) < (D' : ℝ) := by exact_mod_cast hD'_pos
  set δ : ℝ := ε / (2 * (D' : ℝ))
  have hδ : 0 < δ := by positivity
  set K₁ : ℝ := C * (α + 4) ^ D' * (1 / δ + 2) ^ (2 * D')
  set η : ℝ := 1 / (4 * (D' : ℝ) * (α + 1))
  have hη : 0 < η := by positivity
  set M₂ : ℝ := C * (2 / η + 8) ^ (2 * D')
  have hM₂_ge1 : 1 ≤ M₂ := by
    have h1 : (8 : ℝ) ≤ 2 / η + 8 := by linarith [show 0 < 2 / η by positivity]
    have h2 : (1 : ℝ) ≤ (2 / η + 8) ^ (2 * D') := one_le_pow₀ (by linarith only [h1])
    dsimp [M₂]; nlinarith only [hC, h2]
  set K₂ : ℝ := M₂ ^ (2 * (α + 1))
  have hK₁_pos : 0 < K₁ := by positivity
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁_pos (le_max_left _ _), fun R Y hR hY hineq => ?_⟩
  have hR_pos : 0 < R := by linarith only [hR]
  have hR_ge1 : (1 : ℝ) ≤ R := by linarith only [hR]
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge1
  have hlogR2_ge1 : (1 : ℝ) ≤ Real.log R + 2 := by linarith only [hlogR_nn]
  have hlogY_nn : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith only [hY])
  have hsum_ge1 : (1 : ℝ) ≤ Real.log (Y + 4) + Real.log R + 6 := by linarith only [hlogY_nn, hlogR_nn]
  -- 먼저 D → D' 로 지수 올리기!
  have hineq' : Y ≤ C * R ^ α * (Real.log R + 2) ^ D' * (Real.log (Y + 4) + Real.log R + 6) ^ D' := by
    have hp1 : (Real.log R + 2) ^ D ≤ (Real.log R + 2) ^ D' := pow_le_pow_right₀ hlogR2_ge1 hD_le
    have hp2 : (Real.log (Y + 4) + Real.log R + 6) ^ D ≤ (Real.log (Y + 4) + Real.log R + 6) ^ D' :=
      pow_le_pow_right₀ hsum_ge1 hD_le
    have hm1 := mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ C * R ^ α)
    have hm2 := mul_le_mul hm1 hp2 (by positivity) (by positivity)
    exact le_trans hineq hm2
  by_cases hY_le : Y ≤ R ^ (α + 1)
  · -- Case 1: Y ≤ R^(α + 1)
    have hRα1_ge2 : (2 : ℝ) ≤ R ^ (α + 1) := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hR (by norm_num)
        _ ≤ R ^ (α + 1) := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hα])
    have hY4 : Y + 4 ≤ 3 * R ^ (α + 1) := by linarith only [hY_le, hRα1_ge2]
    have hlogY : Real.log (Y + 4) ≤ (α + 1) * Real.log R + 2 := by
      have h1 := Real.log_le_log (by linarith only [hY] : 0 < Y + 4) hY4
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hR_pos _).ne',
          Real.log_rpow hR_pos] at h1
      have hl3 : Real.log (3 : ℝ) < 2 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
        rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
      linarith only [h1, hl3]
    have hsum_le : Real.log (Y + 4) + Real.log R + 6 ≤ (α + 4) * (Real.log R + 2) := by
      nlinarith only [hlogY, hα, hlogR_nn]
    have hpow_sum : (Real.log (Y + 4) + Real.log R + 6) ^ D' ≤ (α + 4) ^ D' * (Real.log R + 2) ^ D' := by
      calc _ ≤ ((α + 4) * (Real.log R + 2)) ^ D' := pow_le_pow_left₀ (by linarith only [hsum_ge1]) hsum_le D'
        _ = (α + 4) ^ D' * (Real.log R + 2) ^ D' := mul_pow _ _ D'
    have hlog_rpow : Real.log R + 2 ≤ (1 / δ + 2) * R ^ δ := by
      have h1 := real_log_le_rpow_div_gen hδ hR_pos
      have hRδ_ge1 : 1 ≤ R ^ δ := Real.one_le_rpow hR_ge1 hδ.le
      rw [div_eq_mul_inv] at h1
      calc Real.log R + 2 ≤ R ^ δ * δ⁻¹ + 2 * R ^ δ := by linarith only [h1, hRδ_ge1]
        _ = (1 / δ + 2) * R ^ δ := by ring
    have hpow2D : (Real.log R + 2) ^ (2 * D') ≤ (1 / δ + 2) ^ (2 * D') * R ^ ε := by
      calc (Real.log R + 2) ^ (2 * D')
          ≤ ((1 / δ + 2) * R ^ δ) ^ (2 * D') := pow_le_pow_left₀ (by linarith only [hlogR2_ge1]) hlog_rpow (2 * D')
        _ = (1 / δ + 2) ^ (2 * D') * (R ^ δ) ^ (2 * D') := mul_pow _ _ (2 * D')
        _ = (1 / δ + 2) ^ (2 * D') * R ^ ε := by
            congr 1
            rw [← Real.rpow_natCast (R ^ δ) (2 * D'), ← Real.rpow_mul hR_pos.le]
            congr 1; dsimp only [δ]; push_cast
            field_simp [hD'_rpos.ne']
    have hY_K1 : Y ≤ K₁ * R ^ (α + ε) := by
      calc Y ≤ C * R ^ α * (Real.log R + 2) ^ D' * ((α + 4) ^ D' * (Real.log R + 2) ^ D') :=
            le_trans hineq' (mul_le_mul_of_nonneg_left hpow_sum (by positivity))
        _ = C * (α + 4) ^ D' * R ^ α * (Real.log R + 2) ^ (2 * D') := by rw [two_mul, pow_add]; ring
        _ ≤ C * (α + 4) ^ D' * R ^ α * ((1 / δ + 2) ^ (2 * D') * R ^ ε) :=
            mul_le_mul_of_nonneg_left hpow2D (by positivity)
        _ = K₁ * (R ^ α * R ^ ε) := by dsimp only [K₁]; ring
        _ = K₁ * R ^ (α + ε) := by rw [← Real.rpow_add hR_pos]
    exact le_trans hY_K1 (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (Real.rpow_pos_of_pos hR_pos _).le)
  · -- Case 2: R^(α + 1) < Y ⇒ Y^(1 / (2*(α+1))) ≤ M₂ ⇒ Y ≤ K₂ ≤ K₂ * R^(α + ε)!
    push Not at hY_le
    have hRα1_ge2 : (2 : ℝ) ≤ R ^ (α + 1) := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hR (by norm_num)
        _ ≤ R ^ (α + 1) := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hα])
    have hY_ge2 : (2 : ℝ) ≤ Y := by linarith only [hY_le, hRα1_ge2]
    have hR_le_Y : R ≤ Y := by
      have hR_le : R ≤ R ^ (α + 1) := by
        calc R = R ^ (1 : ℝ) := (Real.rpow_one R).symm
          _ ≤ R ^ (α + 1) := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hα])
      linarith only [hR_le, hY_le]
    have hRα_le : R ^ α ≤ Y ^ (α / (α + 1)) := by
      have h1 : R ^ α = (R ^ (α + 1)) ^ (α / (α + 1)) := by
        rw [← Real.rpow_mul hR_pos.le]; congr 1
        have hne : α + 1 ≠ 0 := by linarith only [hα]
        field_simp [hne]
      rw [h1]
      exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hR_pos _).le hY_le.le (by positivity)
    have hlogR_le_Y : Real.log R + 2 ≤ (2 / η + 8) * Y ^ η := by
      have h1 := real_log_le_rpow_div_gen hη hY
      have hYη_ge1 : 1 ≤ Y ^ η := Real.one_le_rpow (by linarith only [hY_ge2]) hη.le
      have hlR : Real.log R ≤ Real.log Y := Real.log_le_log hR_pos hR_le_Y
      rw [div_eq_mul_inv] at h1
      have hpos_η : 0 < η⁻¹ := inv_pos.mpr hη
      have hstep : Y ^ η * η⁻¹ + 2 * Y ^ η ≤ (2 / η + 8) * Y ^ η := by
        have hpos_Yη : 0 ≤ Y ^ η := (Real.rpow_pos_of_pos hY η).le
        have hcoeff : η⁻¹ + 2 ≤ 2 / η + 8 := by rw [div_eq_mul_inv]; linarith only [hpos_η]
        nlinarith only [hcoeff, hpos_Yη]
      linarith only [hlR, h1, hYη_ge1, hstep]
    have hsum_le_Y : Real.log (Y + 4) + Real.log R + 6 ≤ (2 / η + 8) * Y ^ η := by
      have hY4 : Y + 4 ≤ 3 * Y := by linarith only [hY_ge2]
      have hlY4 : Real.log (Y + 4) ≤ Real.log Y + 2 := by
        have h1 := Real.log_le_log (by linarith only [hY] : 0 < Y + 4) hY4
        rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hY.ne'] at h1
        have hl3 : Real.log (3 : ℝ) < 2 := by
          have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
          rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
        linarith only [h1, hl3]
      have hlR : Real.log R ≤ Real.log Y := Real.log_le_log hR_pos hR_le_Y
      have h1 := real_log_le_rpow_div_gen hη hY
      have hYη_ge1 : 1 ≤ Y ^ η := Real.one_le_rpow (by linarith only [hY_ge2]) hη.le
      rw [div_eq_mul_inv] at h1
      calc Real.log (Y + 4) + Real.log R + 6
          ≤ 2 * Real.log Y + 8 := by linarith only [hlY4, hlR]
        _ ≤ 2 * (Y ^ η * η⁻¹) + 8 * Y ^ η := by linarith only [h1, hYη_ge1]
        _ = (2 / η + 8) * Y ^ η := by ring
    have hpow_prod : (Real.log R + 2) ^ D' * (Real.log (Y + 4) + Real.log R + 6) ^ D' ≤
        (2 / η + 8) ^ (2 * D') * Y ^ (1 / (2 * (α + 1))) := by
      have hp1 : (Real.log R + 2) ^ D' ≤ ((2 / η + 8) * Y ^ η) ^ D' :=
        pow_le_pow_left₀ (by linarith only [hlogR2_ge1]) hlogR_le_Y D'
      have hp2 : (Real.log (Y + 4) + Real.log R + 6) ^ D' ≤ ((2 / η + 8) * Y ^ η) ^ D' :=
        pow_le_pow_left₀ (by linarith only [hsum_ge1]) hsum_le_Y D'
      calc (Real.log R + 2) ^ D' * (Real.log (Y + 4) + Real.log R + 6) ^ D'
          ≤ ((2 / η + 8) * Y ^ η) ^ D' * ((2 / η + 8) * Y ^ η) ^ D' :=
            mul_le_mul hp1 hp2 (by positivity) (by positivity)
        _ = ((2 / η + 8) * Y ^ η) ^ (2 * D') := by rw [two_mul, pow_add]
        _ = (2 / η + 8) ^ (2 * D') * (Y ^ η) ^ (2 * D') := mul_pow _ _ (2 * D')
        _ = (2 / η + 8) ^ (2 * D') * Y ^ (1 / (2 * (α + 1))) := by
            congr 1
            rw [← Real.rpow_natCast (Y ^ η) (2 * D'), ← Real.rpow_mul hY.le]
            congr 1; dsimp only [η]; push_cast
            have hα1 : α + 1 ≠ 0 := by linarith only [hα]
            field_simp [hD'_rpos.ne', hα1]; ring
    have hY_pow_le : Y ≤ M₂ * Y ^ (1 - 1 / (2 * (α + 1))) := by
      have hexp : α / (α + 1) + 1 / (2 * (α + 1)) = 1 - 1 / (2 * (α + 1)) := by
        have hα1 : α + 1 ≠ 0 := by linarith only [hα]
        field_simp [hα1]; ring
      calc Y ≤ C * R ^ α * ((Real.log R + 2) ^ D' * (Real.log (Y + 4) + Real.log R + 6) ^ D') := by
            linarith only [hineq']
        _ ≤ C * Y ^ (α / (α + 1)) * ((2 / η + 8) ^ (2 * D') * Y ^ (1 / (2 * (α + 1)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hRα_le (by positivity)) hpow_prod (by positivity) (by positivity)
        _ = M₂ * (Y ^ (α / (α + 1)) * Y ^ (1 / (2 * (α + 1)))) := by dsimp only [M₂]; ring
        _ = M₂ * Y ^ (1 - 1 / (2 * (α + 1))) := by rw [← Real.rpow_add hY, hexp]
    have hY_root : Y ^ (1 / (2 * (α + 1))) ≤ M₂ := by
      have hpos_r : 0 < Y ^ (1 - 1 / (2 * (α + 1))) := Real.rpow_pos_of_pos hY _
      have hdiv : Y / Y ^ (1 - 1 / (2 * (α + 1))) ≤ M₂ := (div_le_iff₀ hpos_r).mpr hY_pow_le
      have heq : Y / Y ^ (1 - 1 / (2 * (α + 1))) = Y ^ (1 / (2 * (α + 1))) := by
        conv_lhs => arg 1; rw [← Real.rpow_one Y]
        rw [← Real.rpow_sub hY]; congr 1; ring
      rwa [heq] at hdiv
    have hY_le_K2 : Y ≤ K₂ := by
      have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hY _).le hY_root (by positivity : 0 ≤ 2 * (α + 1))
      rw [← Real.rpow_mul hY.le] at h1
      have hmul : 1 / (2 * (α + 1)) * (2 * (α + 1)) = 1 := by
        have : 2 * (α + 1) ≠ 0 := by linarith only [hα]
        field_simp [this]
      rw [hmul, Real.rpow_one] at h1
      exact h1
    have hRαε_ge1 : (1 : ℝ) ≤ R ^ (α + ε) := Real.one_le_rpow hR_ge1 (by linarith only [hα, hε])
    have hK2_pos : 0 ≤ K₂ := Real.rpow_nonneg (by linarith only [hM₂_ge1]) _
    calc Y ≤ K₂ := hY_le_K2
      _ ≤ K₂ * R ^ (α + ε) := by nlinarith only [hK2_pos, hRαε_ge1]
      _ ≤ max K₁ K₂ * R ^ (α + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (Real.rpow_pos_of_pos hR_pos _).le

/-! ## 2. 소인수분해·근기 연결 보조정리 -/

/-- `S`가 `m.primeFactors`를 포함할 때 `m = ∏ p ∈ S, p ^ (m.factorization p)`! -/
private lemma eq_prod_prime_pow_factorization {m : ℕ} (hm : 0 < m) {S : Finset ℕ}
    (hsub : m.primeFactors ⊆ S) :
    m = ∏ p ∈ S, p ^ (m.factorization p) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization m] at hfac
  conv_lhs => rw [← hfac]
  exact Finset.prod_subset hsub fun p _ hp_not => by
    have h0 : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization m])
    rw [h0, pow_zero]

/-- `Real.log (c : ℝ) = ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * Real.log (p : ℝ)`! -/
private lemma log_eq_sum_multiplicity_log {c : ℕ} (hc : 0 < c) :
    Real.log (c : ℝ) = ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * Real.log (p : ℝ) := by
  have hfac := eq_prod_prime_pow_factorization hc (Finset.Subset.refl _)
  conv_lhs => rw [hfac]
  rw [Nat.cast_prod, Real.log_prod fun p hp => by
    have hp_pos : 0 < p := Nat.pos_of_mem_primeFactors hp
    exact Nat.cast_ne_zero (R := ℝ).mpr (pow_ne_zero _ hp_pos.ne')]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.cast_pow, Real.log_pow, Nat.factorization_def c hpr]

/-- `c ≥ 1`의 모든 소수 `p`에 대해 `c.factorization p ≤ Nat.log 2 c`! -/
private lemma factorization_le_log2 {m c : ℕ} (hm : 0 < m) (hmc : m ≤ c) (p : ℕ) :
    m.factorization p ≤ Nat.log 2 c := by
  by_cases h0 : m.factorization p = 0
  · omega
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors
      (by rwa [← Nat.support_factorization m, Finsupp.mem_support_iff])
    have hdvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
    have hle : p ^ m.factorization p ≤ c := le_trans (Nat.le_of_dvd hm hdvd) hmc
    have h2pow : 2 ^ m.factorization p ≤ c :=
      le_trans (Nat.pow_le_pow_left hp.two_le _) hle
    exact Nat.le_log_of_pow_le (by norm_num) h2pow

/-- `S`에 속하지 않는 보조 소수를 추가하여 크기 `≥ 2`인 소수 튜플 만들기:
임의의 소수 `p`와 `q₀ ≠ p`에 대해 `{2, 3, 5}` 중 `p`와 `q₀` 모두와 다른 소수가 존재한다! -/
private lemma exists_small_aux_prime (p q₀ : ℕ) :
    ∃ q₁ : ℕ, q₁.Prime ∧ q₁ ≠ p ∧ q₁ ≠ q₀ ∧ q₁ ≤ 5 := by
  by_cases h2 : 2 ≠ p ∧ 2 ≠ q₀
  · exact ⟨2, Nat.prime_two, h2.1, h2.2, by norm_num⟩
  · by_cases h3 : 3 ≠ p ∧ 3 ≠ q₀
    · exact ⟨3, Nat.prime_three, h3.1, h3.2, by norm_num⟩
    · refine ⟨5, Nat.prime_five, ?_, ?_, by norm_num⟩ <;> omega

/-- 임의의 서로소 `a + b = c` (`1 ≤ a, b`, `a ≠ b`)와 `p ∈ c.primeFactors`에 대해,
`S_ab = (a * b).primeFactors`를 크기 `n = max S_ab.card 2`인 서로 다른 소수 튜플 `q : Fin n → ℕ`
(모두 `¬ p ∣ q i`, 추가 소수는 `≤ 5`!)으로 확장하여 `a = ∏ q_i^{u_i}`, `b = ∏ q_i^{v_i}`로 표현! -/
private lemma exists_padded_prime_tuple {a b c p : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) (hab : a + b = c)
    (hne : a ≠ b) (hp : p ∈ c.primeFactors) :
    let S_ab := (a * b).primeFactors
    let n := max S_ab.card 2
    ∃ (q : Fin n → ℕ) (u v : Fin n → ℕ),
      Function.Injective q ∧
      (∀ i, (q i).Prime) ∧
      (∀ i, ¬ p ∣ q i) ∧
      (∀ i, q i ∈ S_ab ∨ q i ≤ 5) ∧
      (a = ∏ i : Fin n, q i ^ (u i)) ∧
      (b = ∏ i : Fin n, q i ^ (v i)) ∧
      (∀ i, u i ≤ max 1 (Nat.log 2 c)) ∧
      (∀ i, v i ≤ max 1 (Nat.log 2 c)) := by
  intro S_ab n
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd_c : p ∣ c := Nat.dvd_of_mem_primeFactors hp
  have hcop_ac : Nat.Coprime a c := by
    rw [← hab]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : Nat.Coprime b c := by
    rw [← hab, add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
  have hp_ndvd_ab : ¬ p ∣ a * b := by
    intro h
    rcases hp_prime.dvd_mul.mp h with hpa | hpb
    · exact hp_prime.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hpa hp_dvd_c)
    · exact hp_prime.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hpb hp_dvd_c)
  -- a ≠ b 이고 a, b ≥ 1 ⇒ a * b ≥ 2 ⇒ S_ab.Nonempty!
  have hab_ge2 : 2 ≤ a * b := by
    by_contra hlt
    have h1 : a * b = 1 := by nlinarith only [ha, hb, hlt]
    have ha1 : a = 1 := (mul_eq_one.mp h1).1
    have hb1 : b = 1 := (mul_eq_one.mp h1).2
    exact hne (ha1.trans hb1.symm)
  have hS_ne : S_ab.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hS_sub_a : a.primeFactors ⊆ S_ab := Nat.primeFactors_mono (dvd_mul_right a b) (by positivity)
  have hS_sub_b : b.primeFactors ⊆ S_ab := Nat.primeFactors_mono (dvd_mul_left b a) (by positivity)
  -- S_ab 의 크기가 ≥ 2 인지 = 1 인지로 분기!
  by_cases hcard : 2 ≤ S_ab.card
  · have hn_eq : n = S_ab.card := max_eq_left hcard
    let e : Fin n ≃ S_ab := (Fintype.equivFinOfCardEq (by simp [hn_eq])).symm
    let q : Fin n → ℕ := fun i => (e i).val
    let u : Fin n → ℕ := fun i => a.factorization (q i)
    let v : Fin n → ℕ := fun i => b.factorization (q i)
    refine ⟨q, u, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ heq; exact e.injective (Subtype.ext heq)
    · intro i; exact Nat.prime_of_mem_primeFactors (e i).property
    · intro i hdvd
      have hqi_p : (q i).Prime := Nat.prime_of_mem_primeFactors (e i).property
      have heq_p : p = q i := (Nat.prime_dvd_prime_iff_eq hp_prime hqi_p).mp hdvd
      exact hp_ndvd_ab (heq_p ▸ Nat.dvd_of_mem_primeFactors (e i).property)
    · intro i; exact Or.inl (e i).property
    · rw [eq_prod_prime_pow_factorization ha hS_sub_a]
      rw [← Finset.prod_coe_sort S_ab (fun x => x ^ a.factorization x)]
      exact (Equiv.prod_comp e (fun x : S_ab => x.val ^ a.factorization x.val)).symm
    · rw [eq_prod_prime_pow_factorization hb hS_sub_b]
      rw [← Finset.prod_coe_sort S_ab (fun x => x ^ b.factorization x)]
      exact (Equiv.prod_comp e (fun x : S_ab => x.val ^ b.factorization x.val)).symm
    · intro i; exact le_trans (factorization_le_log2 ha (by omega) _) (le_max_right 1 _)
    · intro i; exact le_trans (factorization_le_log2 hb (by omega) _) (le_max_right 1 _)
  · -- S_ab.card = 1: 유일한 소수 q₀ 에 보조 소수 q₁ ≤ 5 추가!
    have hcard1 : S_ab.card = 1 := by
      have := hS_ne.card_pos; omega
    obtain ⟨q₀, hS_eq⟩ := Finset.card_eq_one.mp hcard1
    have hq₀_mem : q₀ ∈ S_ab := by rw [hS_eq]; exact Finset.mem_singleton_self q₀
    have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
    have hq₀_ndvd : ¬ p ∣ q₀ := fun hdvd => by
      have heq := (Nat.prime_dvd_prime_iff_eq hp_prime hq₀_prime).mp hdvd
      exact hp_ndvd_ab (heq ▸ Nat.dvd_of_mem_primeFactors hq₀_mem)
    obtain ⟨q₁, hq₁_prime, hq₁_ne_p, hq₁_ne_q₀, hq₁_le5⟩ := exists_small_aux_prime p q₀
    have hq₁_ndvd : ¬ p ∣ q₁ := fun hdvd =>
      hq₁_ne_p ((Nat.prime_dvd_prime_iff_eq hp_prime hq₁_prime).mp hdvd).symm
    have hn_eq : n = 2 := by dsimp only [n]; omega
    let e2 : Fin n ≃ Fin 2 := finCongr hn_eq
    let q : Fin n → ℕ := fun i => if (e2 i).val = 0 then q₀ else q₁
    let u : Fin n → ℕ := fun i => if (e2 i).val = 0 then a.factorization q₀ else 0
    let v : Fin n → ℕ := fun i => if (e2 i).val = 0 then b.factorization q₀ else 0
    refine ⟨q, u, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ heq
      apply e2.injective; apply Fin.ext
      dsimp only [q] at heq
      have h1 := (e2 i₁).isLt; have h2 := (e2 i₂).isLt
      split_ifs at heq with ha1 ha2
      · omega
      · exact absurd heq hq₁_ne_q₀.symm
      · exact absurd heq hq₁_ne_q₀
      · omega
    · intro i; dsimp only [q]; split_ifs <;> assumption
    · intro i; dsimp only [q]; split_ifs <;> assumption
    · intro i; dsimp only [q]; split_ifs
      · exact Or.inl hq₀_mem
      · exact Or.inr hq₁_le5
    · rw [eq_prod_prime_pow_factorization ha hS_sub_a, hS_eq, Finset.prod_singleton]
      rw [← Equiv.prod_comp e2.symm (fun i => q i ^ u i)]
      simp only [q, u, Equiv.apply_symm_apply, Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
        ↓reduceIte, one_ne_zero, pow_zero, mul_one]
    · rw [eq_prod_prime_pow_factorization hb hS_sub_b, hS_eq, Finset.prod_singleton]
      rw [← Equiv.prod_comp e2.symm (fun i => q i ^ v i)]
      simp only [q, v, Equiv.apply_symm_apply, Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
        ↓reduceIte, one_ne_zero, pow_zero, mul_one]
    · intro i; dsimp only [u]; split_ifs
      · exact le_trans (factorization_le_log2 ha (by omega) _) (le_max_right 1 _)
      · exact Nat.zero_le _
    · intro i; dsimp only [v]; split_ifs
      · exact le_trans (factorization_le_log2 hb (by omega) _) (le_max_right 1 _)
      · exact Nat.zero_le _

/-! ## 4. 정리 27.2: 임의 고정 $k = \omega(ab)$ 전역 변하는-근기 abc 정리 -/

set_option maxHeartbeats 600000 in
-- large algebraic proof assembling arbitrary-n p-adic Baker bounds and polylog bootstrap
/-- **정리 27.2 (임의 고정 $k = \omega(ab)$ 전역 변하는-근기 abc 정리)**:
임의의 `k ≥ 1`과 `ε > 0`에 대해 전역 상수 `K > 0`이 존재하여,
**모든** 서로소 `a + b = c` (`1 ≤ a, b`)에서 `(a * b).primeFactors.card ≤ k`이기만 하면
(`c`의 소인수 개수 `ω(c)`는 무제한, 모든 소수가 자유롭게 변해도 무관!):
$$\log c \le K \cdot \operatorname{rad}(abc)^{6 m^2 + 3 m + \varepsilon} \qquad (m = \max(k, 2))!$$ -/
theorem global_varying_core_arbitrary_omega_ab_abc (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
      (a * b).primeFactors.card ≤ k →
      Real.log (c : ℝ) ≤
        K * (rad (a * b * c) : ℝ) ^ ((6 * (max k 2) * (max k 2) + 3 * (max k 2) : ℝ) + ε) := by
  set m : ℕ := max k 2
  have hm_ge2 : 2 ≤ m := le_max_right k 2
  set α : ℝ := ((6 * m * m + 3 * m : ℕ) : ℝ)
  have hα_pos : 0 < α := by
    have : 0 < 6 * m * m + 3 * m := by nlinarith only [hm_ge2]
    dsimp only [α]; exact_mod_cast this
  set D : ℕ := 2 * m * m + 5 * m + 6
  set D_tot : ℕ := m * (2 * m + 1) + D + 1
  -- 부트스트랩 상수 C_glob: 오직 m 에만 의존!
  set C_base : ℝ := (2 : ℝ) ^ (22 * m * m + 80 * m) * (m : ℝ) ^ (8 * m * m + 14 * m)
  set C_glob : ℝ := (C_base + 10) * (6 * (m : ℝ) + 12) ^ D * (6 : ℝ) ^ (m * (2 * m + 1) + 1) + 10
  have hC_ge1 : 1 ≤ C_glob := by
    have : (0 : ℝ) ≤ (C_base + 10) * (6 * (m : ℝ) + 12) ^ D * (6 : ℝ) ^ (m * (2 * m + 1) + 1) := by
      dsimp [C_base]; positivity
    dsimp [C_glob]; linarith only [this]
  obtain ⟨K, hK_pos, hboot⟩ := bootstrap_rpow_polylog_gen (α := α) (C := C_glob) (D := D_tot) (ε := ε)
    hα_pos hC_ge1 hε
  refine ⟨max K 2, lt_of_lt_of_le hK_pos (le_max_left K 2), fun a b c ha hb hcop hab hcard => ?_⟩
  set R : ℕ := rad (a * b * c)
  have habc_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hR_ge2 : 2 ≤ R := by
    have hc2 : 2 ≤ c := by omega
    have hab1 : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
    have hne : (a * b * c).primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr (by nlinarith only [hab1, hc2])
    rcases hne with ⟨p, hp⟩
    have hpdvd : p ∣ R := Finset.dvd_prod_of_mem _ hp
    exact le_trans (Nat.prime_of_mem_primeFactors hp).two_le (Nat.le_of_dvd (rad_pos _) hpdvd)
  have hR_r2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by linarith only [hR_r2])
  by_cases hceq : a = b
  · have ha1 : a = 1 := Nat.gcd_self a ▸ (hceq ▸ hcop)
    have hc2 : c = 2 := by omega
    rw [hc2]
    have h1 : Real.log (2 : ℝ) ≤ 2 := by linarith only [Real.log_two_lt_d9]
    have h2 : (1 : ℝ) ≤ (R : ℝ) ^ (α + ε) := Real.one_le_rpow (by linarith only [hR_r2]) (by linarith only [hα_pos, hε])
    have h3 : (2 : ℝ) ≤ max K 2 := le_max_right K 2
    have hα_cast : ((6 * m * m + 3 * m : ℝ) + ε) = α + ε := by dsimp [α]; push_cast; ring
    rw [hα_cast]; push_cast; nlinarith only [h1, h2, h3]
  · have hc_ge3 : 3 ≤ c := by omega
    have hc_pos : 0 < c := by omega
    have hlogc_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
    set B : ℕ := max 1 (Nat.log 2 c)
    have hB_ge1 : 1 ≤ B := le_max_left 1 _
    have h2B_le : ((2 * B : ℕ) : ℝ) + 2 ≤ 4 * (Real.log (c : ℝ) + 4) := by
      have hlog2_le : (Nat.log 2 c : ℝ) ≤ 2 * Real.log (c : ℝ) := by
        have hpow : (2 : ℝ) ^ Nat.log 2 c ≤ (c : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 hc_pos.ne'
        have hl := Real.log_le_log (pow_pos (by norm_num) _) hpow
        rw [Real.log_pow] at hl
        have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
        nlinarith only [hl, hl2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 c)]
      have hB_le : (B : ℝ) ≤ 2 * Real.log (c : ℝ) + 1 := by
        dsimp only [B]
        rcases le_total 1 (Nat.log 2 c) with h | h
        · rw [max_eq_right h]; linarith only [hlog2_le]
        · rw [max_eq_left h]; push_cast; linarith only [hlogc_pos]
      push_cast; linarith only [hB_le]
    -- 각 p ∈ c.primeFactors 에 대해 v_p(c) ≤ (C_base + 10) * R^α * (6*(log R + 2))^(m*(2m+1)) * ((6m+12)*(log(log c + 4) + log R + 6))^D!
    have hvp_bound : ∀ p ∈ c.primeFactors,
        (multiplicity p c : ℝ) ≤ (C_base + 10) * (R : ℝ) ^ α *
          (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) *
          ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_in_abc : p ∈ (a * b * c).primeFactors :=
        Nat.primeFactors_mono (dvd_mul_left c (a * b)) habc_pos.ne' hp
      have hp_le_R : (p : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (rad_pos _) (Finset.dvd_prod_of_mem _ hp_in_abc)
      set n := max (a * b).primeFactors.card 2
      obtain ⟨q, u, v, hinj, hq_prime, hq_ndvd, hq_src, ha_eq, hb_eq, hu_le, hv_le⟩ :=
        exists_padded_prime_tuple ha hb hcop hab hceq hp
      have hn_ge2 : 2 ≤ n := le_max_right _ _
      have hn_le_m : n ≤ m := max_le_max_right 2 hcard
      have hne_prod : (∏ i : Fin n, q i ^ (u i)) ≠ ∏ i : Fin n, q i ^ (v i) := by
        dsimp only [n]; rw [← ha_eq, ← hb_eq]; exact hceq
      have hbaker := padic_n_log_baker_sum hn_ge2 hp_prime hinj hq_prime hq_ndvd hB_ge1 hu_le hv_le hne_prod
      rw [← ha_eq, ← hb_eq, hab] at hbaker
      set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
      set Ω_Q : ℝ := ((padicExp p : ℕ) : ℝ) ^ n * Ω
      have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
        Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) (hq_prime i).two_le)
      have hΩ_Q_pos : 0 < Ω_Q := mul_pos (pow_pos (by exact_mod_cast padicExp_pos hp_prime) n) hΩ_pos
      -- 각 q i ≤ max R 5 ≤ 5 * R ⇒ log(q i) ≤ log R + log 5 ≤ 6 * (log R + 2)!
      have hΩ_le : Ω ≤ (6 * (Real.log (R : ℝ) + 2)) ^ m := by
        have h1 : Ω ≤ (6 * (Real.log (R : ℝ) + 2)) ^ n := by
          dsimp only [Ω]
          calc ∏ i : Fin n, Real.log (q i : ℝ)
              ≤ ∏ _i : Fin n, (6 * (Real.log (R : ℝ) + 2)) := by
                refine Finset.prod_le_prod₀ (fun i _ => Real.log_nonneg (by exact_mod_cast (hq_prime i).one_le)) fun i _ => ?_
                have hqi_le : (q i : ℝ) ≤ 5 * (R : ℝ) := by
                  rcases hq_src i with hmem | h5
                  · have hmem_abc : q i ∈ (a * b * c).primeFactors :=
                      Nat.primeFactors_mono (dvd_mul_right (a * b) c) habc_pos.ne' hmem
                    have hle_R : q i ≤ R := Nat.le_of_dvd (rad_pos _) (Finset.dvd_prod_of_mem _ hmem_abc)
                    have hr : (q i : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle_R
                    linarith only [hr, hR_r2]
                  · have hr : (q i : ℝ) ≤ 5 := by exact_mod_cast h5
                    linarith only [hr, hR_r2]
                have hl := Real.log_le_log (by exact_mod_cast (hq_prime i).pos) hqi_le
                rw [Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) (by linarith only [hR_r2])] at hl
                have hl5 : Real.log (5 : ℝ) ≤ 3 := by
                  have h := Real.log_le_log (by norm_num) (by norm_num : (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ))
                  rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
                linarith only [hl, hl5, hlogR_nn]
            _ = (6 * (Real.log (R : ℝ) + 2)) ^ n := by simp
        exact le_trans h1 (pow_le_pow_right₀ (by linarith only [hlogR_nn]) hn_le_m)
      have hΩ_Q_le : Ω_Q ≤ (R : ℝ) ^ (3 * m) * (6 * (Real.log (R : ℝ) + 2)) ^ m := by
        have hep_le : ((padicExp p : ℕ) : ℝ) ^ n ≤ (R : ℝ) ^ (3 * m) := by
          have h1 : ((padicExp p : ℕ) : ℝ) ≤ (R : ℝ) ^ 3 := by
            calc ((padicExp p : ℕ) : ℝ) ≤ ((p ^ 3 : ℕ) : ℝ) := by exact_mod_cast padicExp_le_cube hp_prime
              _ = (p : ℝ) ^ 3 := by push_cast; rfl
              _ ≤ (R : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_R 3
          calc ((padicExp p : ℕ) : ℝ) ^ n ≤ ((R : ℝ) ^ 3) ^ n := pow_le_pow_left₀ (by positivity) h1 n
            _ = (R : ℝ) ^ (3 * n) := (pow_mul _ 3 n).symm
            _ ≤ (R : ℝ) ^ (3 * m) := pow_le_pow_right₀ (by linarith only [hR_r2]) (by omega)
        exact mul_le_mul hep_le hΩ_le hΩ_pos.le (by positivity)
      -- log(Ω_Q + 2) ≤ (6*m + 4) * (log R + 2)!
      have hlogΩQ : Real.log (Ω_Q + 2) ≤ (6 * (m : ℝ) + 4) * (Real.log (R : ℝ) + 2) := by
        have h6_le_R : 6 * (Real.log (R : ℝ) + 2) ≤ 18 * (R : ℝ) := by
          have h1 : Real.log (R : ℝ) ≤ (R : ℝ) := by
            have := Real.log_le_sub_one_of_pos (by linarith only [hR_r2] : (0 : ℝ) < (R : ℝ)); linarith only [this]
          linarith only [h1, hR_r2]
        have hΩQ_ub : Ω_Q + 2 ≤ 2 * (18 : ℝ) ^ m * (R : ℝ) ^ (4 * m) := by
          have h1 : (6 * (Real.log (R : ℝ) + 2)) ^ m ≤ (18 : ℝ) ^ m * (R : ℝ) ^ m := by
            calc (6 * (Real.log (R : ℝ) + 2)) ^ m ≤ (18 * (R : ℝ)) ^ m :=
                  pow_le_pow_left₀ (by positivity) h6_le_R m
              _ = (18 : ℝ) ^ m * (R : ℝ) ^ m := mul_pow _ _ m
          have h2 : (R : ℝ) ^ (3 * m) * ((18 : ℝ) ^ m * (R : ℝ) ^ m) = (18 : ℝ) ^ m * (R : ℝ) ^ (4 * m) := by
            have : (R : ℝ) ^ (3 * m) * (R : ℝ) ^ m = (R : ℝ) ^ (4 * m) := by rw [← pow_add]; congr 1; omega
            calc _ = (18 : ℝ) ^ m * ((R : ℝ) ^ (3 * m) * (R : ℝ) ^ m) := by ring
              _ = _ := by rw [this]
          have h3 : Ω_Q ≤ (18 : ℝ) ^ m * (R : ℝ) ^ (4 * m) := by
            calc Ω_Q ≤ (R : ℝ) ^ (3 * m) * (6 * (Real.log (R : ℝ) + 2)) ^ m := hΩ_Q_le
              _ ≤ (R : ℝ) ^ (3 * m) * ((18 : ℝ) ^ m * (R : ℝ) ^ m) := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = (18 : ℝ) ^ m * (R : ℝ) ^ (4 * m) := h2
          have hge2 : (2 : ℝ) ≤ (18 : ℝ) ^ m * (R : ℝ) ^ (4 * m) := by
            have ha : (2 : ℝ) ≤ (18 : ℝ) ^ m := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 18) (by omega : 1 ≤ m))
            have hb : (1 : ℝ) ≤ (R : ℝ) ^ (4 * m) := one_le_pow₀ (by linarith only [hR_r2])
            nlinarith only [ha, hb]
          linarith only [h3, hge2]
        have hl := Real.log_le_log (by linarith only [hΩ_Q_pos]) hΩQ_ub
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow] at hl
        have hl2 : Real.log (2 : ℝ) ≤ 1 := by linarith only [Real.log_two_lt_d9]
        have hl18 : Real.log (18 : ℝ) ≤ 5 := by
          have h := Real.log_le_log (by norm_num) (by norm_num : (18 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ))
          rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
        have hm18 : (m : ℝ) * Real.log (18 : ℝ) ≤ 5 * (m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hl18 (Nat.cast_nonneg m)
          linarith only [this]
        push_cast at hl
        nlinarith only [hl, hl2, hm18, hlogR_nn, Nat.cast_nonneg (α := ℝ) m]
      -- W_loc ≤ (6*m + 12) * (log(log c + 4) + log R + 6)!
      set W_loc : ℝ := Real.log (((2 * B : ℕ) : ℝ) + 2) + Real.log (Ω_Q + 2) + 4
      have hlog2B : Real.log (((2 * B : ℕ) : ℝ) + 2) ≤ Real.log (Real.log (c : ℝ) + 4) + 2 := by
        have h1 := Real.log_le_log (by positivity) h2B_le
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by linarith only [hlogc_pos])] at h1
        have hl4 : Real.log (4 : ℝ) ≤ 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
        linarith only [h1, hl4]
      have hW_le : W_loc ≤ (6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6) := by
        have hlY_nn : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith only [hlogc_pos])
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        dsimp only [W_loc]
        nlinarith only [hlog2B, hlogΩQ, hlY_nn, hlogR_nn, hm_nn]
      -- padicBakerNLogExpr + tail ≤ (C_base + 10) * R^α * ...
      have hexpr_le : padicBakerNLogExpr p q (2 * B) ≤
          C_base * (R : ℝ) ^ α * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) *
            ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D := by
        unfold padicBakerNLogExpr; dsimp only
        have hp1 : (2 : ℝ) ^ (22 * n * n + 80 * n) ≤ (2 : ℝ) ^ (22 * m * m + 80 * m) :=
          pow_le_pow_right₀ (by norm_num) (by nlinarith only [hn_le_m])
        have hp2 : (n : ℝ) ^ (8 * n * n + 14 * n) ≤ (m : ℝ) ^ (8 * m * m + 14 * m) := by
          calc (n : ℝ) ^ (8 * n * n + 14 * n) ≤ (m : ℝ) ^ (8 * n * n + 14 * n) :=
                pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le_m) _
            _ ≤ (m : ℝ) ^ (8 * m * m + 14 * m) :=
                pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by nlinarith only [hn_le_m])
        have hOm_ub_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ (3 * m) * (6 * (Real.log (R : ℝ) + 2)) ^ m := by
          have h1 : (1 : ℝ) ≤ (R : ℝ) ^ (3 * m) := one_le_pow₀ (by linarith only [hR_r2])
          have h2 : (1 : ℝ) ≤ (6 * (Real.log (R : ℝ) + 2)) ^ m := one_le_pow₀ (by linarith only [hlogR_nn])
          nlinarith only [h1, h2]
        have hp3 : Ω_Q ^ (2 * n + 1) ≤ (R : ℝ) ^ α * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) := by
          calc Ω_Q ^ (2 * n + 1)
              ≤ ((R : ℝ) ^ (3 * m) * (6 * (Real.log (R : ℝ) + 2)) ^ m) ^ (2 * n + 1) :=
                pow_le_pow_left₀ hΩ_Q_pos.le hΩ_Q_le _
            _ ≤ ((R : ℝ) ^ (3 * m) * (6 * (Real.log (R : ℝ) + 2)) ^ m) ^ (2 * m + 1) :=
                pow_le_pow_right₀ hOm_ub_ge1 (by omega)
            _ = (R : ℝ) ^ (3 * m * (2 * m + 1)) * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) := by
                rw [mul_pow, ← pow_mul, ← pow_mul]
            _ = (R : ℝ) ^ α * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) := by
                congr 1; rw [← Real.rpow_natCast]; congr 1
                dsimp only [α]; push_cast; ring
        have hW_ge1 : (1 : ℝ) ≤ W_loc := by
          have h1 : 0 ≤ Real.log (((2 * B : ℕ) : ℝ) + 2) :=
            Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2 * B)])
          have h2 : 0 ≤ Real.log (Ω_Q + 2) := Real.log_nonneg (by linarith only [hΩ_Q_pos])
          dsimp [W_loc]; linarith only [h1, h2]
        have hp4 : W_loc ^ (2 * n * n + 5 * n + 6) ≤
            ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D := by
          calc W_loc ^ (2 * n * n + 5 * n + 6) ≤ W_loc ^ D :=
                pow_le_pow_right₀ hW_ge1 (by dsimp [D]; nlinarith only [hn_le_m])
            _ ≤ _ := pow_le_pow_left₀ (by linarith only [hW_ge1]) hW_le D
        have h12 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
        have h123 := mul_le_mul h12 hp3 (by positivity) (by positivity)
        have h1234 := mul_le_mul h123 hp4 (by positivity) (by positivity)
        have heq_rhs : (2 : ℝ) ^ (22 * m * m + 80 * m) * (m : ℝ) ^ (8 * m * m + 14 * m) *
            ((R : ℝ) ^ α * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1))) *
            ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D =
            C_base * (R : ℝ) ^ α * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) *
            ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D := by
          dsimp only [C_base]; ring
        linarith only [h1234, heq_rhs]
      have htail : 2 * Real.log (((2 * B : ℕ) : ℝ) + 2) + 2 ≤
          10 * (R : ℝ) ^ α * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) *
            ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D := by
        have h1 : (1 : ℝ) ≤ (R : ℝ) ^ α := Real.one_le_rpow (by linarith only [hR_r2]) hα_pos.le
        have h2 : (1 : ℝ) ≤ (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) := one_le_pow₀ (by linarith only [hlogR_nn])
        have h12 : (1 : ℝ) ≤ (R : ℝ) ^ α * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) := by nlinarith only [h1, h2]
        have hlY_nn : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith only [hlogc_pos])
        have hB1 : (1 : ℝ) ≤ (6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6) := by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith only [this, hlY_nn, hlogR_nn]
        have hBpow : (6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6) ≤
            ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D := by
          calc _ = ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ (1 : ℕ) := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ hB1 (by dsimp [D]; omega)
        have hlin : 2 * Real.log (((2 * B : ℕ) : ℝ) + 2) + 2 ≤
            10 * ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) := by
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith only [hlog2B, hlY_nn, hlogR_nn, this]
        nlinarith only [h12, hBpow, hlin, hB1]
      have hcomb : (C_base + 10) * (R : ℝ) ^ α * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) *
            ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D =
          C_base * (R : ℝ) ^ α * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) *
            ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D +
          10 * (R : ℝ) ^ α * (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) *
            ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D := by ring
      linarith only [hbaker, hexpr_le, htail, hcomb]
    -- 합산: ∑_{p ∈ c.primeFactors} log p = log(rad c) ≤ log R ≤ log R + 2!
    have hsum_log : ∑ p ∈ c.primeFactors, Real.log (p : ℝ) ≤ Real.log (R : ℝ) + 2 := by
      have h1 : ∑ p ∈ c.primeFactors, Real.log (p : ℝ) = Real.log ((∏ p ∈ c.primeFactors, p : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne']
      rw [h1]
      have hsub : c.primeFactors ⊆ (a * b * c).primeFactors :=
        Nat.primeFactors_mono (dvd_mul_left c (a * b)) habc_pos.ne'
      have hprod_le : ∏ p ∈ c.primeFactors, p ≤ R :=
        Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
      have hpos : (0 : ℝ) < ((∏ p ∈ c.primeFactors, p : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp
      linarith only [Real.log_le_log hpos
        (by exact_mod_cast hprod_le : ((∏ p ∈ c.primeFactors, p : ℕ) : ℝ) ≤ (R : ℝ))]
    have hlogc_ineq : Real.log (c : ℝ) ≤
        C_glob * (R : ℝ) ^ α * (Real.log (R : ℝ) + 2) ^ D_tot *
          (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6) ^ D_tot := by
      conv_lhs => rw [log_eq_sum_multiplicity_log hc_pos]
      set F : ℝ := (C_base + 10) * (R : ℝ) ^ α *
        (6 * (Real.log (R : ℝ) + 2)) ^ (m * (2 * m + 1)) *
        ((6 * (m : ℝ) + 12) * (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6)) ^ D
      have hF_nn : 0 ≤ F := by
        dsimp only [F, C_base]
        have hlY : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith only [hlogc_pos])
        positivity
      calc ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ c.primeFactors, F * Real.log (p : ℝ) :=
            Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hvp_bound p hp)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
        _ = F * ∑ p ∈ c.primeFactors, Real.log (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ F * (Real.log (R : ℝ) + 2) := mul_le_mul_of_nonneg_left hsum_log hF_nn
        _ ≤ C_glob * (R : ℝ) ^ α * (Real.log (R : ℝ) + 2) ^ D_tot *
              (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6) ^ D_tot := by
            have hpow1 : (Real.log (R : ℝ) + 2) ^ (m * (2 * m + 1)) * (Real.log (R : ℝ) + 2) ≤
                (Real.log (R : ℝ) + 2) ^ D_tot := by
              rw [← pow_succ]
              exact pow_le_pow_right₀ (by linarith only [hlogR_nn]) (by dsimp [D_tot]; omega)
            have hpow2 : (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6) ^ D ≤
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6) ^ D_tot := by
              have hlY : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith only [hlogc_pos])
              exact pow_le_pow_right₀ (by linarith only [hlY, hlogR_nn]) (by dsimp [D_tot]; omega)
            have h6pow : (6 : ℝ) ^ (m * (2 * m + 1)) ≤ (6 : ℝ) ^ (m * (2 * m + 1) + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
            have hrew : F * (Real.log (R : ℝ) + 2) =
                ((C_base + 10) * (6 * (m : ℝ) + 12) ^ D * (6 : ℝ) ^ (m * (2 * m + 1))) *
                (R : ℝ) ^ α *
                ((Real.log (R : ℝ) + 2) ^ (m * (2 * m + 1)) * (Real.log (R : ℝ) + 2)) *
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (R : ℝ) + 6) ^ D := by
              dsimp only [F]; rw [mul_pow, mul_pow]; ring
            rw [hrew]
            have hcoeff : (C_base + 10) * (6 * (m : ℝ) + 12) ^ D * (6 : ℝ) ^ (m * (2 * m + 1)) ≤ C_glob := by
              have h1 := mul_le_mul_of_nonneg_left h6pow
                (by dsimp [C_base]; positivity : 0 ≤ (C_base + 10) * (6 * (m : ℝ) + 12) ^ D)
              dsimp only [C_glob]; linarith only [h1]
            have hm1 := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_pos_of_pos (by linarith only [hR_r2]) α).le
            have hm2 := mul_le_mul hm1 hpow1 (by positivity) (by positivity)
            have hlY : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith only [hlogc_pos])
            exact mul_le_mul hm2 hpow2 (by positivity) (by positivity)
    have hres := hboot (R : ℝ) (Real.log (c : ℝ)) hR_r2 hlogc_pos hlogc_ineq
    have hα_cast : ((6 * m * m + 3 * m : ℝ) + ε) = α + ε := by dsimp [α]; push_cast; ring
    rw [hα_cast]
    exact le_trans hres (mul_le_mul_of_nonneg_right (le_max_left K 2)
      (Real.rpow_pos_of_pos (by linarith only [hR_r2]) _).le)


/-! ## 4.5 정리 27.1: 임의 유한 소수 집합 $S$에 대한 효과적 Mahler / 고정-근기 abc 정리 -/

/-- **정리 27.1 (임의 유한 소수 집합 $S$에 대한 효과적 $S$-단원 정리 / Mahler 정리)**:
임의의 유한 소수 집합 `S : Finset ℕ` (크기 제한 없음!)에 대해 상수 `C : ℕ`이 존재하여,
`a + b = c`, `Nat.Coprime a b`, `1 ≤ a`, `1 ≤ b`, `(a * b * c).primeFactors ⊆ S`인
**모든** 삼중쌍 `(a, b, c)`가 `c ≤ C`를 만족한다! -/
theorem effective_s_unit_equation_all_finite_S (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ C : ℕ, ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
      (∀ p ∈ (a * b * c).primeFactors, p ∈ S) → c ≤ C := by
  set k : ℕ := max S.card 1
  have hk : 1 ≤ k := le_max_right _ _
  obtain ⟨K, hK_pos, hglob⟩ := global_varying_core_arbitrary_omega_ab_abc k hk 1 (by norm_num)
  set R_S : ℕ := max 1 (∏ p ∈ S, p)
  set E : ℝ := ((6 * (max k 2) * (max k 2) + 3 * (max k 2) : ℝ) + 1)
  refine ⟨Nat.ceil (Real.exp (K * (R_S : ℝ) ^ E)), fun a b c ha hb hcop hab hsub => ?_⟩
  have habc_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hsub_ab : (a * b).primeFactors ⊆ S := fun p hp =>
    hsub p (Nat.primeFactors_mono (dvd_mul_right (a * b) c) habc_pos.ne' hp)
  have hcard_ab : (a * b).primeFactors.card ≤ k :=
    le_trans (Finset.card_le_card hsub_ab) (le_max_left _ 1)
  have hlogc := hglob a b c ha hb hcop hab hcard_ab
  have hrad_le : rad (a * b * c) ≤ R_S := by
    have hprod_S_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).pos
    have hdvd : (∏ p ∈ (a * b * c).primeFactors, p) ∣ (∏ p ∈ S, p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact le_trans (Nat.le_of_dvd hprod_S_pos hdvd) (le_max_right 1 _)
  have hE_nn : 0 ≤ E := by
    dsimp only [E]; positivity
  have hpow_le : (rad (a * b * c) : ℝ) ^ E ≤ (R_S : ℝ) ^ E :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_le) hE_nn
  have hlog_le : Real.log (c : ℝ) ≤ K * (R_S : ℝ) ^ E :=
    le_trans hlogc (mul_le_mul_of_nonneg_left hpow_le hK_pos.le)
  have hc_pos : 0 < c := by omega
  have hc_le_exp : (c : ℝ) ≤ Real.exp (K * (R_S : ℝ) ^ E) := by
    have h1 := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (by exact_mod_cast hc_pos)] at h1
  exact_mod_cast le_trans hc_le_exp (Nat.le_ceil _)
/-! ## 5. 정리 27.3: 임의 차원 $k \ge 2$ 최적 선형 $\Omega^1$ 아르키메데스 간격 정리 -/

/-- **정리 27.3 (임의 차원 $k \ge 2$ 최적 선형 $\Omega^1$ 아르키메데스 `abc` 간격 정리)**:
서로소 `a + b = c` (`1 ≤ a, b`)에서 `bc`의 소인수 집합이 서로 다른 소수 튜플 `q : Fin n → ℕ` (`2 ≤ n`)에
포함될 때 (`a`의 소인수 개수 `ω(a)`는 무제한!):
$$\log\!\left(\frac{c}{a}\right)
  \le \mathrm{bakerNLogExpr}\, q\, (\max(1, \lfloor \log_2 c \rfloor)) + \log 2!$$
여기서 `bakerNLogExpr q B`는 $\Omega = \prod_{i=0}^{n-1} \log q_i$에 대해 **최적 선형 차수 $\Omega^1$**을 갖는다! -/
theorem sharp_archimedean_n_prime_gap_abc {n : ℕ} (hn : 2 ≤ n)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = c)
    (hsub : (b * c).primeFactors ⊆ Finset.univ.image q) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ bakerNLogExpr q (max 1 (Nat.log 2 c)) := by
  have hc_pos : 0 < c := by omega
  set B : ℕ := max 1 (Nat.log 2 c)
  have hB_ge1 : 1 ≤ B := le_max_left 1 _
  have hsub_b : b.primeFactors ⊆ Finset.univ.image q :=
    Finset.Subset.trans (Nat.primeFactors_mono (dvd_mul_right b c) (by positivity)) hsub
  have hsub_c : c.primeFactors ⊆ Finset.univ.image q :=
    Finset.Subset.trans (Nat.primeFactors_mono (dvd_mul_left c b) (by positivity)) hsub
  let u : Fin n → ℕ := fun i => c.factorization (q i)
  let v : Fin n → ℕ := fun i => b.factorization (q i)
  have hc_eq : c = ∏ i : Fin n, q i ^ (u i) := by
    rw [eq_prod_prime_pow_factorization hc_pos hsub_c, Finset.prod_image (fun i _ j _ h => hinj h)]
  have hb_eq : b = ∏ i : Fin n, q i ^ (v i) := by
    rw [eq_prod_prime_pow_factorization hb hsub_b, Finset.prod_image (fun i _ j _ h => hinj h)]
  have hu_le : ∀ i, u i ≤ B := fun i => le_trans (factorization_le_log2 hc_pos le_rfl _) (le_max_right 1 _)
  have hv_le : ∀ i, v i ≤ B := fun i => le_trans (factorization_le_log2 hb (by omega) _) (le_max_right 1 _)
  have hlt : (∏ i : Fin n, q i ^ (v i)) < ∏ i : Fin n, q i ^ (u i) := by
    rw [← hb_eq, ← hc_eq]; omega
  have hgap := effective_n_prime_s_unit_gap hn hinj hprime hB_ge1 hu_le hv_le hlt
  rw [← hb_eq, ← hc_eq] at hgap
  have hdiff : (c : ℝ) - (b : ℝ) = (a : ℝ) := by
    have : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast hab
    linarith only [this]
  rw [hdiff] at hgap
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiv : (b : ℝ) / (a : ℝ) ≤ Real.exp (bakerNLogExpr q B) := by
    rw [div_le_iff₀ ha_pos]
    have hmul := mul_le_mul_of_nonneg_right hgap (Real.exp_pos (bakerNLogExpr q B)).le
    have hcan : (b : ℝ) * Real.exp (-bakerNLogExpr q B) * Real.exp (bakerNLogExpr q B) = (b : ℝ) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith only [hmul, hcan]
  have hl := Real.log_le_log (div_pos hb_pos ha_pos) hdiv
  rwa [Real.log_exp] at hl

end AbcResearch
