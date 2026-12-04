import AbcResearch.Baker.PadicTwoLogBound
import AbcResearch.Baker.ArchimedeanTwoLogBound
import AbcResearch.Baker.ReducedLatticePadicTwoLog
import AbcResearch.Baker.GlobalOneLogBound
import AbcResearch.Core.MultivariatePadicEngine

/-!
# SublinearThreePrimeAbc: 무조건부 Sub-linear `rad(abc)^(1/3 + ε)` (Stewart–Yu 지수!) 및 Pillai 효과적 상계

## 핵심 성과 (100% 무조건부, `sorry` 0개, 표준 공리만 사용)
Module 22 (`ArchimedeanTwoLogBound`, 실수 테일러 행렬식 엔진)와
Module 23 (`ReducedLatticePadicTwoLog`, 2D 원샷 가우스 격자 환원을 통한 선형 `p¹` `p`-진 2-로그 정리)을 결합하여,
마침내 **`rad(abc)¹` 장벽을 정면으로 뚫고 아래로 내려가는** sub-linear 변하는-근기 `abc` 정리를 증명한다:

1. **`global_three_prime_power_stewart_yu_abc` (Stewart–Yu 1991/2001 지수 `1/3 + ε` 달성!)**:
   임의의 `ε > 0`에 대해 전역 상수 `K > 0`이 존재하여,
   **모든** 서로 다른 변하는 소수 `p₁, p₂, p₃`와 모든 지수 `u₁, u₂, u₃ ≥ 1` (`p₁^u₁ + p₂^u₂ = p₃^u₃`)에 대해:
     `log (p₃^u₃) ≤ K · rad(p₁^u₁ · p₂^u₂ · p₃^u₃)^(1/3 + ε)`!
   (핵심 전략: `p_* = min(p₁, p₂, p₃) ≤ (p₁ p₂ p₃)^(1/3) = rad(abc)^(1/3)`!
    - `p_* = p₃`이면 `reduced_padic_two_log_bound_sum`으로 직접 `log c ≪ p₃ · polylog ≪ rad^(1/3) · polylog`,
    - `p_* = p₁` (또는 `p₂`)이면 `reduced_padic_two_log_bound_diff`로 `log a ≪ rad^(1/3) · polylog`를 얻고,
      `effective_pillai_distance_bound`로 `log b ≤ log a + archTwoLogExpr ≪ rad^(1/3) · polylog`를 닫는다!)

2. **`sharp_varying_core_two_prime_power_abc` (임의의 두 항이 소수 거듭제곱이면 `rad(abc)^(1 + ε)`!)**:
   임의의 `ε > 0`에 대해 전역 상수 `K > 0`이 존재하여,
   `a + b = c` (`a.Coprime b`, `1 ≤ a, b`)이고 세 항 `a, b, c` 중 **어느 두 항이든** 소인수가 1개 이하이면
   (나머지 한 항은 소인수가 아무리 많아도 무관!):
     `log c ≤ K · rad(a · b · c)^(1 + ε)`!
   (Module 20의 `rad^(2 + ε)`를 `rad^(1 + ε)`로 절반 절감하고, `ω(ac) ≤ 2`와 `ω(bc) ≤ 2`까지 대칭 확장!)

3. **`global_catalan_two_prime_sublinear_abc` (`p₁^u₁ + 1 = p₂^u₂`에 대한 `rad^(1/2 + ε)`!)**:
   임의의 `ε > 0`에 대해 전역 상수 `K > 0`이 존재하여,
   모든 소수 `p₁, p₂`와 `u₁, u₂ ≥ 1` (`p₁^u₁ + 1 = p₂^u₂`)에 대해:
     `log (p₂^u₂) ≤ K · rad(p₁^u₁ · p₂^u₂)^(1/2 + ε)`!

4. **`effective_pillai_log_bound` & `effective_pillai_exponent_bound`**:
   서로소 `q₁, q₂ ≥ 2`와 임의의 `k ≥ 1`에 대해 `q₁^b₁ = q₂^b₂ + k`의 지수 `max b₁ b₂`에 대한
   명시적 효과적 상계 (Baker–Tijdeman 효과적 Pillai 정리의 2-밑 버전!).
-/

namespace AbcResearch

open Finset

/-! ## 1. 범용 다항로그 부트스트랩 보조정리 (`bootstrap_rpow_polylog`) -/

private lemma real_log_le_rpow_div' {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith only [h1]

/-- **범용 부트스트랩 보조정리**:
임의의 `α > 0`, `C ≥ 1`, `ε > 0`에 대해 상수 `K > 0`이 존재하여,
모든 `R ≥ 2`, `Y > 0`에 대해
  `Y ≤ C * R^α * (log R + 2)^4 * (log(Y + 4) + log R + 6)^6`
이면 `Y ≤ K * R^(α + ε)`! -/
theorem bootstrap_rpow_polylog {α C ε : ℝ} (hα : 0 < α) (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R Y : ℝ), 2 ≤ R → 0 < Y →
      Y ≤ C * R ^ α * (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 →
      Y ≤ K * R ^ (α + ε) := by
  set δ : ℝ := ε / 10
  have hδ : 0 < δ := by positivity
  set K₁ : ℝ := C * (α + 4) ^ 6 * (1 / δ + 2) ^ 10
  set η : ℝ := 1 / (20 * (α + 1))
  have hη : 0 < η := by positivity
  set M₂ : ℝ := C * (2 / η + 8) ^ 10
  have hM₂_ge1 : 1 ≤ M₂ := by
    have h1 : (8 : ℝ) ≤ 2 / η + 8 := by
      have hpos : 0 < 2 / η := by positivity
      linarith only [hpos]
    have h2 : (1 : ℝ) ≤ (2 / η + 8) ^ 10 := one_le_pow₀ (by linarith only [h1])
    dsimp [M₂]; nlinarith only [hC, h2]
  set K₂ : ℝ := M₂ ^ (2 * (α + 1))
  have hK₁_pos : 0 < K₁ := by positivity
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁_pos (le_max_left _ _), fun R Y hR hY hineq => ?_⟩
  have hR_pos : 0 < R := by linarith only [hR]
  have hR_ge1 : (1 : ℝ) ≤ R := by linarith only [hR]
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge1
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
    have hsum_nn : 0 ≤ Real.log (Y + 4) + Real.log R + 6 := by
      have : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith only [hY])
      linarith only [this, hlogR_nn]
    have hpow6 : (Real.log (Y + 4) + Real.log R + 6) ^ 6 ≤ (α + 4) ^ 6 * (Real.log R + 2) ^ 6 := by
      calc _ ≤ ((α + 4) * (Real.log R + 2)) ^ 6 := pow_le_pow_left₀ hsum_nn hsum_le 6
        _ = (α + 4) ^ 6 * (Real.log R + 2) ^ 6 := by ring
    have hlog_rpow : Real.log R + 2 ≤ (1 / δ + 2) * R ^ δ := by
      have h1 := real_log_le_rpow_div' hδ hR_pos
      have hRδ_ge1 : (1 : ℝ) ≤ R ^ δ := Real.one_le_rpow hR_ge1 hδ.le
      calc Real.log R + 2 ≤ R ^ δ / δ + 2 * R ^ δ := by linarith only [h1, hRδ_ge1]
        _ = (1 / δ + 2) * R ^ δ := by ring
    have hpow10 : (Real.log R + 2) ^ 10 ≤ (1 / δ + 2) ^ 10 * R ^ ε := by
      have h1 := pow_le_pow_left₀ (by linarith only [hlogR_nn] : 0 ≤ Real.log R + 2) hlog_rpow 10
      have hrp : (R ^ δ) ^ (10 : ℕ) = R ^ ε := by
        rw [← Real.rpow_natCast (R ^ δ) 10, ← Real.rpow_mul hR_pos.le]
        congr 1; dsimp [δ]; ring
      calc _ ≤ ((1 / δ + 2) * R ^ δ) ^ 10 := h1
        _ = (1 / δ + 2) ^ 10 * (R ^ δ) ^ (10 : ℕ) := by ring
        _ = (1 / δ + 2) ^ 10 * R ^ ε := by rw [hrp]
    have hR_add : R ^ α * R ^ ε = R ^ (α + ε) := (Real.rpow_add hR_pos α ε).symm
    calc
      Y ≤ C * R ^ α * (Real.log R + 2) ^ 4 * ((α + 4) ^ 6 * (Real.log R + 2) ^ 6) :=
          le_trans hineq (mul_le_mul_of_nonneg_left hpow6 (by positivity))
      _ = C * (α + 4) ^ 6 * R ^ α * (Real.log R + 2) ^ 10 := by ring
      _ ≤ C * (α + 4) ^ 6 * R ^ α * ((1 / δ + 2) ^ 10 * R ^ ε) :=
          mul_le_mul_of_nonneg_left hpow10 (by positivity)
      _ = K₁ * (R ^ α * R ^ ε) := by dsimp [K₁]; ring
      _ = K₁ * R ^ (α + ε) := by rw [hR_add]
      _ ≤ max K₁ K₂ * R ^ (α + ε) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hR_pos _).le
  · -- Case 2: Y > R^(α + 1) ≥ 2 ⇒ Y ≤ K₂ ≤ max K₁ K₂ * R^(α + ε)!
    push Not at hY_le
    have hRα1_ge2 : (2 : ℝ) ≤ R ^ (α + 1) := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hR (by norm_num)
        _ ≤ R ^ (α + 1) := Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hα])
    have hY_gt2 : (2 : ℝ) < Y := lt_of_le_of_lt hRα1_ge2 hY_le
    have hY_ge1 : (1 : ℝ) ≤ Y := by linarith only [hY_gt2]
    have hR_le_Y : R ≤ Y ^ (1 / (α + 1)) := by
      have h1 : (R ^ (α + 1)) ^ (1 / (α + 1)) ≤ Y ^ (1 / (α + 1)) :=
        Real.rpow_le_rpow (Real.rpow_pos_of_pos hR_pos _).le hY_le.le (by positivity)
      rw [← Real.rpow_mul hR_pos.le, mul_one_div_cancel (by linarith only [hα]), Real.rpow_one] at h1
      exact h1
    have hRα_le : R ^ α ≤ Y ^ (α / (α + 1)) := by
      calc R ^ α ≤ (Y ^ (1 / (α + 1))) ^ α := Real.rpow_le_rpow hR_pos.le hR_le_Y hα.le
        _ = Y ^ (1 / (α + 1) * α) := (Real.rpow_mul hY.le _ _).symm
        _ = Y ^ (α / (α + 1)) := by congr 1; ring
    have hlogR_le_Y : Real.log R ≤ Real.log Y := by
      have h1 := Real.log_le_log hR_pos hR_le_Y
      rw [Real.log_rpow hY] at h1
      have hdiv_le1 : 1 / (α + 1) ≤ 1 := (div_le_one (by linarith only [hα])).mpr (by linarith only [hα])
      have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY_ge1
      have h2 : 1 / (α + 1) * Real.log Y ≤ 1 * Real.log Y :=
        mul_le_mul_of_nonneg_right hdiv_le1 hlogY_nn
      linarith only [h1, h2]
    have hlogY4 : Real.log (Y + 4) ≤ Real.log Y + 2 := by
      have h1 := Real.log_le_log (by linarith only [hY] : 0 < Y + 4) (by linarith only [hY_gt2] : Y + 4 ≤ 3 * Y)
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hY.ne'] at h1
      have hl3 : Real.log (3 : ℝ) < 2 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
        rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
      linarith only [h1, hl3]
    have hYη_ge1 : (1 : ℝ) ≤ Y ^ η := Real.one_le_rpow hY_ge1 hη.le
    have hlogY_η := real_log_le_rpow_div' hη hY
    have hfac1 : Real.log R + 2 ≤ (2 / η + 8) * Y ^ η := by
      have h1 : Real.log R + 2 ≤ Y ^ η / η + 2 * Y ^ η := by linarith only [hlogR_le_Y, hlogY_η, hYη_ge1]
      have h2 : 0 ≤ Y ^ η / η := by positivity
      calc Real.log R + 2 ≤ Y ^ η / η + 2 * Y ^ η := h1
        _ ≤ 2 * (Y ^ η / η) + 8 * Y ^ η := by linarith only [h2, hYη_ge1]
        _ = (2 / η + 8) * Y ^ η := by ring
    have hfac2 : Real.log (Y + 4) + Real.log R + 6 ≤ (2 / η + 8) * Y ^ η := by
      have h1 : Real.log (Y + 4) + Real.log R + 6 ≤ 2 * (Y ^ η / η) + 8 * Y ^ η := by
        linarith only [hlogY4, hlogR_le_Y, hlogY_η, hYη_ge1]
      calc _ ≤ 2 * (Y ^ η / η) + 8 * Y ^ η := h1
        _ = (2 / η + 8) * Y ^ η := by ring
    have hpow4 : (Real.log R + 2) ^ 4 ≤ (2 / η + 8) ^ 4 * (Y ^ η) ^ (4 : ℕ) := by
      calc _ ≤ ((2 / η + 8) * Y ^ η) ^ 4 := pow_le_pow_left₀ (by linarith only [hlogR_nn]) hfac1 4
        _ = (2 / η + 8) ^ 4 * (Y ^ η) ^ (4 : ℕ) := by ring
    have hpow6 : (Real.log (Y + 4) + Real.log R + 6) ^ 6 ≤ (2 / η + 8) ^ 6 * (Y ^ η) ^ (6 : ℕ) := by
      have hnn : 0 ≤ Real.log (Y + 4) + Real.log R + 6 := by
        have : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith only [hY])
        linarith only [this, hlogR_nn]
      calc _ ≤ ((2 / η + 8) * Y ^ η) ^ 6 := pow_le_pow_left₀ hnn hfac2 6
        _ = (2 / η + 8) ^ 6 * (Y ^ η) ^ (6 : ℕ) := by ring
    have hY10η : (Y ^ η) ^ (4 : ℕ) * (Y ^ η) ^ (6 : ℕ) = Y ^ (1 / (2 * (α + 1))) := by
      rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hY.le]
      congr 1; dsimp [η]; field_simp; ring
    have hY_ineq : Y ≤ M₂ * Y ^ (1 - 1 / (2 * (α + 1))) := by
      have hstep : Y ≤ C * Y ^ (α / (α + 1)) * ((2 / η + 8) ^ 4 * (Y ^ η) ^ (4 : ℕ)) *
          ((2 / η + 8) ^ 6 * (Y ^ η) ^ (6 : ℕ)) := by
        have h1 : C * R ^ α ≤ C * Y ^ (α / (α + 1)) :=
          mul_le_mul_of_nonneg_left hRα_le (by linarith only [hC])
        have h2 := mul_le_mul h1 hpow4 (by positivity) (by positivity)
        have h3 := mul_le_mul h2 hpow6 (by positivity) (by positivity)
        exact le_trans hineq h3
      have hexp_eq : Y ^ (α / (α + 1)) * Y ^ (1 / (2 * (α + 1))) = Y ^ (1 - 1 / (2 * (α + 1))) := by
        rw [← Real.rpow_add hY]
        congr 1; field_simp; ring
      calc
        Y ≤ C * Y ^ (α / (α + 1)) * ((2 / η + 8) ^ 4 * (Y ^ η) ^ (4 : ℕ)) *
            ((2 / η + 8) ^ 6 * (Y ^ η) ^ (6 : ℕ)) := hstep
        _ = M₂ * (Y ^ (α / (α + 1)) * ((Y ^ η) ^ (4 : ℕ) * (Y ^ η) ^ (6 : ℕ))) := by dsimp [M₂]; ring
        _ = M₂ * Y ^ (1 - 1 / (2 * (α + 1))) := by rw [hY10η, hexp_eq]
    -- Y^(1 / (2*(α+1))) ≤ M₂ ⇒ Y ≤ M₂^(2*(α+1)) = K₂!
    have hY_root : Y ^ (1 / (2 * (α + 1))) ≤ M₂ := by
      have hsplit : Y = Y ^ (1 / (2 * (α + 1))) * Y ^ (1 - 1 / (2 * (α + 1))) := by
        rw [← Real.rpow_add hY]; ring_nf; exact (Real.rpow_one Y).symm
      conv_lhs at hY_ineq => rw [hsplit]
      exact le_of_mul_le_mul_right hY_ineq (Real.rpow_pos_of_pos hY _)
    have hY_le_K2 : Y ≤ K₂ := by
      have h1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hY _).le hY_root (by positivity : 0 ≤ 2 * (α + 1))
      rw [← Real.rpow_mul hY.le, one_div_mul_cancel (by linarith only [hα] : 2 * (α + 1) ≠ 0),
          Real.rpow_one] at h1
      exact h1
    have hR_rpow_ge1 : (1 : ℝ) ≤ R ^ (α + ε) := Real.one_le_rpow hR_ge1 (by linarith only [hα, hε])
    calc
      Y ≤ K₂ := hY_le_K2
      _ ≤ max K₁ K₂ := le_max_right _ _
      _ = max K₁ K₂ * 1 := (mul_one _).symm
      _ ≤ max K₁ K₂ * R ^ (α + ε) :=
          mul_le_mul_of_nonneg_left hR_rpow_ge1 (le_trans hK₁_pos.le (le_max_left _ _))

/-! ## 2. 공통 보조정리: 소수 거듭제곱 지수 상계 및 `archTwoLogExpr` 단순화 -/

/-- `p^u ≤ c` (`p ≥ 2`) 이면 `(u : ℝ) ≤ 2 * Real.log (c : ℝ)`. -/
private lemma exponent_le_two_mul_log {p u c : ℕ} (hp : 2 ≤ p) (hle : p ^ u ≤ c) :
    (u : ℝ) ≤ 2 * Real.log (c : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by
    have : 0 < c := lt_of_lt_of_le (pow_pos (by omega : 0 < p) u) hle
    exact_mod_cast this
  have h1 : ((p : ℝ) ^ u) ≤ (c : ℝ) := by exact_mod_cast hle
  have hlog := Real.log_le_log (pow_pos (by exact_mod_cast (by omega : 0 < p)) u) h1
  rw [Real.log_pow] at hlog
  have hlp : (1 / 2 : ℝ) < Real.log (p : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp))
  have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  nlinarith only [hlog, hlp, hu_nn]

/-- `archTwoLogExpr q₁ q₂ B`를 `R ≥ max q₁ q₂`, `(B : ℝ) ≤ 2 * Y` (`Y > 0`)로 단순 상계. -/
private lemma archTwoLogExpr_le_polylog {q₁ q₂ B : ℕ} {R Y : ℝ}
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hR_ge2 : 2 ≤ R) (hY_pos : 0 < Y)
    (hq₁_le : (q₁ : ℝ) ≤ R) (hq₂_le : (q₂ : ℝ) ≤ R) (hB_le : (B : ℝ) ≤ 2 * Y) :
    archTwoLogExpr q₁ q₂ B ≤
      (10000000000000000000 : ℝ) * (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
  unfold archTwoLogExpr
  have hR_pos : 0 < R := by linarith only [hR_ge2]
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith only [hR_ge2])
  have hl1_nn : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₁))
  have hl2_nn : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₂))
  have hl1_le : Real.log (q₁ : ℝ) ≤ Real.log R := Real.log_le_log (by exact_mod_cast (by omega : 0 < q₁)) hq₁_le
  have hl2_le : Real.log (q₂ : ℝ) ≤ Real.log R := Real.log_le_log (by exact_mod_cast (by omega : 0 < q₂)) hq₂_le
  have hsq1 : (Real.log (q₁ : ℝ)) ^ 2 ≤ (Real.log R + 2) ^ 2 :=
    pow_le_pow_left₀ hl1_nn (by linarith only [hl1_le]) 2
  have hsq2 : (Real.log (q₂ : ℝ)) ^ 2 ≤ (Real.log R + 2) ^ 2 :=
    pow_le_pow_left₀ hl2_nn (by linarith only [hl2_le]) 2
  have h4 : (Real.log (q₁ : ℝ)) ^ 2 * (Real.log (q₂ : ℝ)) ^ 2 ≤ (Real.log R + 2) ^ 4 := by
    calc _ ≤ (Real.log R + 2) ^ 2 * (Real.log R + 2) ^ 2 := mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)
      _ = (Real.log R + 2) ^ 4 := by ring
  have hlogB : Real.log ((B : ℝ) + 2) ≤ Real.log (Y + 4) + 1 := by
    have hle : (B : ℝ) + 2 ≤ 2 * (Y + 4) := by linarith only [hB_le, hY_pos]
    have h1 := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) B] : 0 < (B : ℝ) + 2) hle
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith only [hY_pos])] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have hlog_l1 : Real.log (Real.log (q₁ : ℝ) + 2) ≤ Real.log R + 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith only [hl1_nn] : 0 < Real.log (q₁ : ℝ) + 2)
    linarith only [h1, hl1_le]
  have hlog_l2 : Real.log (Real.log (q₂ : ℝ) + 2) ≤ Real.log R + 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith only [hl2_nn] : 0 < Real.log (q₂ : ℝ) + 2)
    linarith only [h1, hl2_le]
  have hinner : Real.log ((B : ℝ) + 2) + Real.log (Real.log (q₁ : ℝ) + 2) +
      Real.log (Real.log (q₂ : ℝ) + 2) + 5 ≤ 2 * (Real.log (Y + 4) + Real.log R + 6) := by
    have hlogY_nn : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith only [hY_pos])
    linarith only [hlogB, hlog_l1, hlog_l2, hlogY_nn, hlogR_nn]
  have hinner_nn : 0 ≤ Real.log ((B : ℝ) + 2) + Real.log (Real.log (q₁ : ℝ) + 2) +
      Real.log (Real.log (q₂ : ℝ) + 2) + 5 := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have h2 : 0 ≤ Real.log (Real.log (q₁ : ℝ) + 2) := Real.log_nonneg (by linarith only [hl1_nn])
    have h3 : 0 ≤ Real.log (Real.log (q₂ : ℝ) + 2) := Real.log_nonneg (by linarith only [hl2_nn])
    linarith only [h1, h2, h3]
  have hpow6 : (Real.log ((B : ℝ) + 2) + Real.log (Real.log (q₁ : ℝ) + 2) +
      Real.log (Real.log (q₂ : ℝ) + 2) + 5) ^ 6 ≤ 64 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
    calc _ ≤ (2 * (Real.log (Y + 4) + Real.log R + 6)) ^ 6 := pow_le_pow_left₀ hinner_nn hinner 6
      _ = 64 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by ring
  have hmul := mul_le_mul h4 hpow6 (by positivity) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 80000000000000000)
  have hrhs_nn : 0 ≤ (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by positivity
  linarith only [h1, hrhs_nn]

/-- `reduced_padic_two_log_bound_sq` 의 우변을 `p * (log R + 2)^4 * (log(Y + 4) + log R + 6)^6` 로 단순 상계. -/
private lemma reduced_padic_rhs_le_polylog {p q₁ q₂ B : ℕ} {R Y : ℝ}
    (hp : p.Prime) (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hR_ge2 : 2 ≤ R) (hY_pos : 0 < Y)
    (hp_le : (p : ℝ) ≤ R) (hq₁_le : (q₁ : ℝ) ≤ R) (hq₂_le : (q₂ : ℝ) ≤ R) (hB_le : (B : ℝ) ≤ 2 * Y) :
    (300000000 : ℝ) * (p : ℝ) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) *
        (Real.log ((B : ℝ) + 2) + Real.log (p : ℝ) +
          Real.log (Real.log (q₁ : ℝ) + 2) + Real.log (Real.log (q₂ : ℝ) + 2) + 6) ^ 3 ≤
      (10000000000 : ℝ) * (p : ℝ) * (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith only [hR_ge2])
  have hl1_nn : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₁))
  have hl2_nn : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₂))
  have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hl1_le : Real.log (q₁ : ℝ) ≤ Real.log R := Real.log_le_log (by exact_mod_cast (by omega : 0 < q₁)) hq₁_le
  have hl2_le : Real.log (q₂ : ℝ) ≤ Real.log R := Real.log_le_log (by exact_mod_cast (by omega : 0 < q₂)) hq₂_le
  have hlp_le : Real.log (p : ℝ) ≤ Real.log R := Real.log_le_log (by exact_mod_cast hp.pos) hp_le
  have hll_le : Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) ≤ (Real.log R + 2) ^ 4 := by
    have h1 : Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) ≤ (Real.log R + 2) ^ 2 := by
      have ha : Real.log (q₁ : ℝ) ≤ Real.log R + 2 := by linarith only [hl1_le]
      have hb : Real.log (q₂ : ℝ) ≤ Real.log R + 2 := by linarith only [hl2_le]
      nlinarith only [hl1_nn, hl2_nn, ha, hb]
    have h2 : (1 : ℝ) ≤ (Real.log R + 2) ^ 2 := by nlinarith only [hlogR_nn]
    nlinarith only [h1, h2]
  have hlogB : Real.log ((B : ℝ) + 2) ≤ Real.log (Y + 4) + 1 := by
    have hle : (B : ℝ) + 2 ≤ 2 * (Y + 4) := by linarith only [hB_le, hY_pos]
    have h1 := Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) B] : 0 < (B : ℝ) + 2) hle
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith only [hY_pos])] at h1
    linarith only [h1, Real.log_two_lt_d9]
  have hlog_l1 : Real.log (Real.log (q₁ : ℝ) + 2) ≤ Real.log R + 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith only [hl1_nn] : 0 < Real.log (q₁ : ℝ) + 2)
    linarith only [h1, hl1_le]
  have hlog_l2 : Real.log (Real.log (q₂ : ℝ) + 2) ≤ Real.log R + 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith only [hl2_nn] : 0 < Real.log (q₂ : ℝ) + 2)
    linarith only [h1, hl2_le]
  have hlogY_nn : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith only [hY_pos])
  have hinner : Real.log ((B : ℝ) + 2) + Real.log (p : ℝ) +
      Real.log (Real.log (q₁ : ℝ) + 2) + Real.log (Real.log (q₂ : ℝ) + 2) + 6 ≤
      3 * (Real.log (Y + 4) + Real.log R + 6) := by
    linarith only [hlogB, hlp_le, hlog_l1, hlog_l2, hlogY_nn, hlogR_nn]
  have hinner_nn : 0 ≤ Real.log ((B : ℝ) + 2) + Real.log (p : ℝ) +
      Real.log (Real.log (q₁ : ℝ) + 2) + Real.log (Real.log (q₂ : ℝ) + 2) + 6 := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have h2 : 0 ≤ Real.log (Real.log (q₁ : ℝ) + 2) := Real.log_nonneg (by linarith only [hl1_nn])
    have h3 : 0 ≤ Real.log (Real.log (q₂ : ℝ) + 2) := Real.log_nonneg (by linarith only [hl2_nn])
    linarith only [h1, hlp_nn, h2, h3]
  have hcube : (Real.log ((B : ℝ) + 2) + Real.log (p : ℝ) +
      Real.log (Real.log (q₁ : ℝ) + 2) + Real.log (Real.log (q₂ : ℝ) + 2) + 6) ^ 3 ≤
      27 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
    have h1 : (Real.log (Y + 4) + Real.log R + 6) ^ 3 ≤ (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
      have hge1 : (1 : ℝ) ≤ Real.log (Y + 4) + Real.log R + 6 := by linarith only [hlogY_nn, hlogR_nn]
      have h3 : (1 : ℝ) ≤ (Real.log (Y + 4) + Real.log R + 6) ^ 3 := one_le_pow₀ hge1
      have h6 : (Real.log (Y + 4) + Real.log R + 6) ^ 6 =
          (Real.log (Y + 4) + Real.log R + 6) ^ 3 * (Real.log (Y + 4) + Real.log R + 6) ^ 3 := by ring
      rw [h6]; nlinarith only [h3]
    have h2 := pow_le_pow_left₀ hinner_nn hinner 3
    have h3 : (3 * (Real.log (Y + 4) + Real.log R + 6)) ^ 3 =
        27 * (Real.log (Y + 4) + Real.log R + 6) ^ 3 := by ring
    linarith only [h1, h2, h3]
  have hmul := mul_le_mul hll_le hcube (by positivity) (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (300000000 : ℝ) * (p : ℝ))
  have hrhs_nn : 0 ≤ (p : ℝ) * (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by positivity
  linarith only [h1, hrhs_nn]

/-! ## 3. 정리 24.1: 무조건부 Stewart–Yu `rad(abc)^(1/3 + ε)` 정리 (3소수 거듭제곱 삼중쌍!) -/

/-- `rad(p₁^u₁ * p₂^u₂ * p₃^u₃) = p₁ * p₂ * p₃` (서로 다른 세 소수, `uᵢ ≥ 1`). -/
private lemma rad_three_prime_powers {p₁ p₂ p₃ u₁ u₂ u₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hu₃ : 1 ≤ u₃) :
    rad (p₁ ^ u₁ * p₂ ^ u₂ * p₃ ^ u₃) = p₁ * p₂ * p₃ := by
  have hpf : (p₁ ^ u₁ * p₂ ^ u₂ * p₃ ^ u₃).primeFactors = {p₁, p₂, p₃} := by
    rw [Nat.primeFactors_mul (Nat.mul_pos (pow_pos hp₁.pos _) (pow_pos hp₂.pos _)).ne' (pow_pos hp₃.pos _).ne',
        Nat.primeFactors_mul (pow_pos hp₁.pos _).ne' (pow_pos hp₂.pos _).ne',
        Nat.primeFactors_pow _ (by omega), Nat.primeFactors_pow _ (by omega), Nat.primeFactors_pow _ (by omega),
        hp₁.primeFactors, hp₂.primeFactors, hp₃.primeFactors]
    ext q; simp [or_assoc]
  unfold rad
  rw [hpf, Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]), Finset.prod_singleton]
  ring

/-- **정리 24.1 (무조건부 Stewart–Yu `rad(abc)^(1/3 + ε)` 정리 — 3소수 거듭제곱 삼중쌍!)**:
임의의 `ε > 0`에 대해 전역 상수 `K > 0`이 존재하여,
**모든** 서로 다른 변하는 소수 `p₁, p₂, p₃`와 **모든** 지수 `u₁, u₂, u₃ ≥ 1` (`p₁^u₁ + p₂^u₂ = p₃^u₃`)에 대해:
  `Real.log ((p₃ ^ u₃ : ℕ) : ℝ) ≤ K * ((rad (p₁ ^ u₁ * p₂ ^ u₂ * p₃ ^ u₃) : ℕ) : ℝ) ^ ((1 / 3 : ℝ) + ε)`!

`rad(abc)¹` 선형 장벽을 정면 돌파하여 **1/3 지수**에 도달한 무조건부 전역 변하는-근기 정리이다! -/
theorem global_three_prime_power_stewart_yu_abc (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p₁ p₂ p₃ u₁ u₂ u₃ : ℕ),
      p₁.Prime → p₂.Prime → p₃.Prime →
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      1 ≤ u₁ → 1 ≤ u₂ → 1 ≤ u₃ →
      p₁ ^ u₁ + p₂ ^ u₂ = p₃ ^ u₃ →
      Real.log ((p₃ ^ u₃ : ℕ) : ℝ) ≤
        K * ((rad (p₁ ^ u₁ * p₂ ^ u₂ * p₃ ^ u₃) : ℕ) : ℝ) ^ ((1 / 3 : ℝ) + ε) := by
  rcases bootstrap_rpow_polylog (α := (1 / 3 : ℝ)) (C := (100000000000000000000 : ℝ))
    (by norm_num) (by norm_num) hε with ⟨K, hK_pos, hboot⟩
  refine ⟨K, hK_pos, fun p₁ p₂ p₃ u₁ u₂ u₃ hp₁ hp₂ hp₃ h12 h13 h23 hu₁ hu₂ hu₃ heq => ?_⟩
  set R_nat : ℕ := rad (p₁ ^ u₁ * p₂ ^ u₂ * p₃ ^ u₃)
  have hR_eq : R_nat = p₁ * p₂ * p₃ := rad_three_prime_powers hp₁ hp₂ hp₃ h12 h13 h23 hu₁ hu₂ hu₃
  have hp₁_le_R_nat : p₁ ≤ R_nat := by
    rw [hR_eq]
    have h23_ge : 1 ≤ p₂ * p₃ := Nat.mul_pos hp₂.pos hp₃.pos
    calc p₁ = p₁ * 1 := (mul_one p₁).symm
      _ ≤ p₁ * (p₂ * p₃) := Nat.mul_le_mul_left p₁ h23_ge
      _ = p₁ * p₂ * p₃ := by ring
  have hp₂_le_R_nat : p₂ ≤ R_nat := by
    rw [hR_eq]
    have h13_ge : 1 ≤ p₁ * p₃ := Nat.mul_pos hp₁.pos hp₃.pos
    calc p₂ = p₂ * 1 := (mul_one p₂).symm
      _ ≤ p₂ * (p₁ * p₃) := Nat.mul_le_mul_left p₂ h13_ge
      _ = p₁ * p₂ * p₃ := by ring
  have hp₃_le_R_nat : p₃ ≤ R_nat := by
    rw [hR_eq]
    have h12_ge : 1 ≤ p₁ * p₂ := Nat.mul_pos hp₁.pos hp₂.pos
    calc p₃ = 1 * p₃ := (one_mul p₃).symm
      _ ≤ (p₁ * p₂) * p₃ := Nat.mul_le_mul_right p₃ h12_ge
  have hR_ge2 : (2 : ℝ) ≤ (R_nat : ℝ) := by
    have : 2 ≤ R_nat := le_trans hp₁.two_le hp₁_le_R_nat
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < (R_nat : ℝ) := by linarith only [hR_ge2]
  have hp₁_le_R : (p₁ : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast hp₁_le_R_nat
  have hp₂_le_R : (p₂ : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast hp₂_le_R_nat
  have hp₃_le_R : (p₃ : ℝ) ≤ (R_nat : ℝ) := by exact_mod_cast hp₃_le_R_nat
  set c : ℕ := p₃ ^ u₃
  set Y : ℝ := Real.log (c : ℝ)
  have hc_ge2 : 2 ≤ c := le_trans hp₃.two_le (Nat.le_self_pow (by omega) p₃)
  have hY_pos : 0 < Y := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  set B : ℕ := max u₁ (max u₂ u₃)
  have hB_le : (B : ℝ) ≤ 2 * Y := by
    have hu₁_le : (u₁ : ℝ) ≤ 2 * Y := exponent_le_two_mul_log hp₁.two_le (by omega : p₁ ^ u₁ ≤ c)
    have hu₂_le : (u₂ : ℝ) ≤ 2 * Y := exponent_le_two_mul_log hp₂.two_le (by omega : p₂ ^ u₂ ≤ c)
    have hu₃_le : (u₃ : ℝ) ≤ 2 * Y := exponent_le_two_mul_log hp₃.two_le le_rfl
    have : (B : ℝ) = max (u₁ : ℝ) (max (u₂ : ℝ) (u₃ : ℝ)) := by dsimp [B]; push_cast; rfl
    rw [this]; exact max_le hu₁_le (max_le hu₂_le hu₃_le)
  -- R^(1/3) ≥ 1, 그리고 min(p₁, p₂, p₃) ≤ R^(1/3)!
  have hR13_ge1 : (1 : ℝ) ≤ (R_nat : ℝ) ^ ((1 / 3 : ℝ)) :=
    Real.one_le_rpow (by linarith only [hR_ge2]) (by norm_num)
  have hmin_cube : ∀ p : ℕ, p ≤ p₁ → p ≤ p₂ → p ≤ p₃ → (p : ℝ) ≤ (R_nat : ℝ) ^ ((1 / 3 : ℝ)) := by
    intro p h1 h2 h3
    have hcube : (p : ℝ) ^ (3 : ℕ) ≤ (R_nat : ℝ) := by
      rw [hR_eq]
      have hnat : p ^ 3 ≤ p₁ * p₂ * p₃ := by
        calc p ^ 3 = p * p * p := by ring
          _ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      exact_mod_cast hnat
    have hpow := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg p)] at hpow
    norm_num at hpow; exact hpow
  -- 대칭 보조정리: p_a ≤ R^(1/3) 이고 p_a^u_a + p_b^u_b = p_c^u_c 이면 Y ≤ 1e20 * R^(1/3) * polylog!
  have hside_case : ∀ (pa pb pc ua ub uc : ℕ),
      pa.Prime → pb.Prime → pc.Prime →
      pa ≠ pb → pa ≠ pc → pb ≠ pc →
      1 ≤ ua → 1 ≤ ub → 1 ≤ uc →
      pa ^ ua + pb ^ ub = pc ^ uc →
      pc ^ uc = c →
      (pa : ℝ) ≤ (R_nat : ℝ) ^ ((1 / 3 : ℝ)) →
      (pa : ℝ) ≤ (R_nat : ℝ) → (pb : ℝ) ≤ (R_nat : ℝ) → (pc : ℝ) ≤ (R_nat : ℝ) →
      ua ≤ B → ub ≤ B → uc ≤ B →
      Y ≤ (100000000000000000000 : ℝ) * (R_nat : ℝ) ^ ((1 / 3 : ℝ)) *
          (Real.log (R_nat : ℝ) + 2) ^ 4 * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6 := by
    intro pa pb pc ua ub uc hpa hpb hpc hab hac hbc hua hub huc hsum hceq hpa_13 hpaR hpbR hpcR huaB hubB hucB
    -- 1) p_a-진 2-로그로 log(pa^ua) 상계!
    have hcong_pa : (pa : ℤ) ^ ua ∣ (pc : ℤ) ^ uc - (pb : ℤ) ^ ub := by
      refine ⟨1, ?_⟩
      have hz : (pa : ℤ) ^ ua + (pb : ℤ) ^ ub = (pc : ℤ) ^ uc := by exact_mod_cast hsum
      linarith only [hz]
    have hcop_cb : pc.Coprime pb := (hpc.coprime_iff_not_dvd.mpr (fun h => hbc.symm ((hpb.dvd_iff_eq hpc.ne_one).mp h).symm))
    have hnd_ac : ¬ pa ∣ pc := fun h => hac ((hpc.dvd_iff_eq hpa.ne_one).mp h).symm
    have hnd_ab : ¬ pa ∣ pb := fun h => hab ((hpb.dvd_iff_eq hpa.ne_one).mp h).symm
    have hpadic := reduced_padic_two_log_bound_diff hpa hpc.two_le hpb.two_le hcop_cb hnd_ac hnd_ab
      (by omega) (by omega) hucB hubB hcong_pa
    have hpadic_simple := le_trans hpadic
      (reduced_padic_rhs_le_polylog hpa hpc.two_le hpb.two_le hR_ge2 hY_pos hpaR hpcR hpbR hB_le)
    have hloga_eq : Real.log ((pa ^ ua : ℕ) : ℝ) = (ua : ℝ) * Real.log (pa : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    -- 2) 아르키메데스 2-로그 (effective_pillai_distance_bound) 로 log(pb^ub) ≤ log(pa^ua) + archTwoLogExpr!
    have hlt_bc : pb ^ ub < pc ^ uc := by
      have : 0 < pa ^ ua := pow_pos hpa.pos ua
      omega
    have harch := effective_pillai_distance_bound hpc.two_le hpb.two_le hcop_cb
      (by omega) (by omega) hucB hubB hlt_bc
    have hdiff_eq : pc ^ uc - pb ^ ub = pa ^ ua := by omega
    rw [hdiff_eq] at harch
    have hlogb_le : Real.log ((pb ^ ub : ℕ) : ℝ) ≤
        Real.log ((pa ^ ua : ℕ) : ℝ) + archTwoLogExpr pc pb B := by
      have hpos_b : (0 : ℝ) < ((pb ^ ub : ℕ) : ℝ) := by exact_mod_cast pow_pos hpb.pos ub
      have h1 := Real.log_le_log (mul_pos hpos_b (Real.exp_pos _)) harch
      rw [Real.log_mul hpos_b.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith only [h1]
    have harch_simple := archTwoLogExpr_le_polylog hpc.two_le hpb.two_le hR_ge2 hY_pos hpcR hpbR hB_le
    -- 3) c = pa^ua + pb^ub ≤ 2 * max(pa^ua, pb^ub) ⇒ Y ≤ log 2 + log(pa^ua) + archTwoLogExpr!
    have hY_le_sum : Y ≤ 1 + Real.log ((pa ^ ua : ℕ) : ℝ) + archTwoLogExpr pc pb B := by
      have hc_le : (c : ℝ) ≤ 2 * max ((pa ^ ua : ℕ) : ℝ) ((pb ^ ub : ℕ) : ℝ) := by
        rw [← hceq, ← hsum]; push_cast
        have h1 := le_max_left ((pa : ℝ) ^ ua) ((pb : ℝ) ^ ub)
        have h2 := le_max_right ((pa : ℝ) ^ ua) ((pb : ℝ) ^ ub)
        linarith only [h1, h2]
      have hpos_c : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have hmax_pos : (0 : ℝ) < max ((pa ^ ua : ℕ) : ℝ) ((pb ^ ub : ℕ) : ℝ) :=
        lt_of_lt_of_le (by exact_mod_cast pow_pos hpa.pos ua) (le_max_left _ _)
      have hl := Real.log_le_log hpos_c hc_le
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hmax_pos.ne'] at hl
      have hl2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      have harch_nn : 0 ≤ archTwoLogExpr pc pb B := by
        unfold archTwoLogExpr
        have h1 : 0 ≤ Real.log (pc : ℝ) := Real.log_nonneg (by exact_mod_cast hpc.one_le)
        have h2 : 0 ≤ Real.log (pb : ℝ) := Real.log_nonneg (by exact_mod_cast hpb.one_le)
        have h3 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
        have h4 : 0 ≤ Real.log (Real.log (pc : ℝ) + 2) := Real.log_nonneg (by linarith only [h1])
        have h5 : 0 ≤ Real.log (Real.log (pb : ℝ) + 2) := Real.log_nonneg (by linarith only [h2])
        positivity
      have hlog_max : Real.log (max ((pa ^ ua : ℕ) : ℝ) ((pb ^ ub : ℕ) : ℝ)) ≤
          Real.log ((pa ^ ua : ℕ) : ℝ) + archTwoLogExpr pc pb B := by
        rcases le_total ((pa ^ ua : ℕ) : ℝ) ((pb ^ ub : ℕ) : ℝ) with h | h
        · rw [max_eq_right h]; exact hlogb_le
        · rw [max_eq_left h]; linarith only [harch_nn]
      dsimp [Y]; linarith only [hl, hl2, hlog_max]
    -- 4) 결합 (pa ≤ R^(1/3) 및 1 ≤ R^(1/3))!
    set Plog : ℝ := (Real.log (R_nat : ℝ) + 2) ^ 4 * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6
    have hPlog_ge1 : (1 : ℝ) ≤ Plog := by
      have hlogR_nn : 0 ≤ Real.log (R_nat : ℝ) := Real.log_nonneg (by linarith only [hR_ge2])
      have hlogY_nn : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith only [hY_pos])
      have h1 : (1 : ℝ) ≤ (Real.log (R_nat : ℝ) + 2) ^ 4 := one_le_pow₀ (by linarith only [hlogR_nn])
      have h2 : (1 : ℝ) ≤ (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6 :=
        one_le_pow₀ (by linarith only [hlogY_nn, hlogR_nn])
      dsimp [Plog]; nlinarith only [h1, h2]
    have hPlog_nn : 0 ≤ Plog := by linarith only [hPlog_ge1]
    have h1_le : (1 : ℝ) ≤ (R_nat : ℝ) ^ ((1 / 3 : ℝ)) * Plog := by nlinarith only [hR13_ge1, hPlog_ge1]
    have hpadic_13 : Real.log ((pa ^ ua : ℕ) : ℝ) ≤
        (10000000000 : ℝ) * (R_nat : ℝ) ^ ((1 / 3 : ℝ)) * Plog := by
      rw [hloga_eq]
      have hmul := mul_le_mul_of_nonneg_right hpa_13 (by positivity : (0 : ℝ) ≤ (10000000000 : ℝ) * Plog)
      linarith only [hpadic_simple, hmul]
    have harch_13 : archTwoLogExpr pc pb B ≤
        (10000000000000000000 : ℝ) * (R_nat : ℝ) ^ ((1 / 3 : ℝ)) * Plog := by
      have hmul := mul_le_mul_of_nonneg_right hR13_ge1 (by positivity : (0 : ℝ) ≤ (10000000000000000000 : ℝ) * Plog)
      linarith only [harch_simple, hmul]
    have hrhs_nn : 0 ≤ (R_nat : ℝ) ^ ((1 / 3 : ℝ)) * Plog := by positivity
    dsimp only [Plog] at h1_le hpadic_13 harch_13 hrhs_nn
    linarith only [hY_le_sum, h1_le, hpadic_13, harch_13, hrhs_nn]
  -- 이제 min(p₁, p₂, p₃) 에 따른 3분기!
  have hineq : Y ≤ (100000000000000000000 : ℝ) * (R_nat : ℝ) ^ ((1 / 3 : ℝ)) *
      (Real.log (R_nat : ℝ) + 2) ^ 4 * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6 := by
    by_cases h1 : p₁ ≤ p₂ ∧ p₁ ≤ p₃
    · exact hside_case p₁ p₂ p₃ u₁ u₂ u₃ hp₁ hp₂ hp₃ h12 h13 h23 hu₁ hu₂ hu₃ heq rfl
        (hmin_cube p₁ le_rfl h1.1 h1.2) hp₁_le_R hp₂_le_R hp₃_le_R
        (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    · by_cases h2 : p₂ ≤ p₁ ∧ p₂ ≤ p₃
      · exact hside_case p₂ p₁ p₃ u₂ u₁ u₃ hp₂ hp₁ hp₃ h12.symm h23 h13 hu₂ hu₁ hu₃
          (by omega) rfl
          (hmin_cube p₂ h2.1 le_rfl h2.2) hp₂_le_R hp₁_le_R hp₃_le_R
          (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))
      · -- p₃ ≤ p₁ ∧ p₃ ≤ p₂ ⇒ reduced_padic_two_log_bound_sum 으로 직접 Y 상계!
        have hp₃_min : p₃ ≤ p₁ ∧ p₃ ≤ p₂ := by omega
        have hp₃_13 : (p₃ : ℝ) ≤ (R_nat : ℝ) ^ ((1 / 3 : ℝ)) :=
          hmin_cube p₃ hp₃_min.1 hp₃_min.2 le_rfl
        have hcong_p3 : (p₃ : ℤ) ^ u₃ ∣ (p₁ : ℤ) ^ u₁ + (p₂ : ℤ) ^ u₂ := by
          refine ⟨1, ?_⟩
          have hz : (p₁ : ℤ) ^ u₁ + (p₂ : ℤ) ^ u₂ = (p₃ : ℤ) ^ u₃ := by exact_mod_cast heq
          linarith only [hz]
        have hcop_12 : p₁.Coprime p₂ :=
          hp₁.coprime_iff_not_dvd.mpr (fun h => h12 ((hp₂.dvd_iff_eq hp₁.ne_one).mp h).symm)
        have hnd_31 : ¬ p₃ ∣ p₁ := fun h => h13.symm ((hp₁.dvd_iff_eq hp₃.ne_one).mp h).symm
        have hnd_32 : ¬ p₃ ∣ p₂ := fun h => h23.symm ((hp₂.dvd_iff_eq hp₃.ne_one).mp h).symm
        have hpadic := reduced_padic_two_log_bound_sum (B := B) hp₃ hp₁.two_le hp₂.two_le hcop_12 hnd_31 hnd_32
          (by omega) (by omega) (show u₁ ≤ B from le_max_left _ _)
          (show u₂ ≤ B from le_trans (le_max_left _ _) (le_max_right _ _)) hcong_p3
        have hsimple := le_trans hpadic
          (reduced_padic_rhs_le_polylog hp₃ hp₁.two_le hp₂.two_le hR_ge2 hY_pos hp₃_le_R hp₁_le_R hp₂_le_R hB_le)
        have hY_eq : Y = (u₃ : ℝ) * Real.log (p₃ : ℝ) := by
          dsimp [Y, c]; rw [Nat.cast_pow, Real.log_pow]
        conv_lhs => rw [hY_eq]
        have hPlog_nn : 0 ≤ (Real.log (R_nat : ℝ) + 2) ^ 4 * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6 := by
          positivity
        have h1 := mul_le_mul_of_nonneg_right hp₃_13 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000000000) hPlog_nn)
        have hrhs_nn : 0 ≤ (R_nat : ℝ) ^ ((1 / 3 : ℝ)) *
            ((Real.log (R_nat : ℝ) + 2) ^ 4 * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6) := by positivity
        linarith only [hsimple, h1, hrhs_nn]
  exact hboot (R_nat : ℝ) Y hR_ge2 hY_pos hineq

/-! ## 4. 정리 24.2: 임의의 두 항이 소수 거듭제곱인 모든 변하는 삼중쌍에서 `rad(abc)^(1 + ε)`! -/

/-- `x.primeFactors.card ≤ 1` (`1 ≤ x`)이면 `x = 1`이거나 `∃ p u, p.Prime ∧ 1 ≤ u ∧ x = p^u`. -/
private lemma eq_one_or_prime_pow_of_card_le_one {x : ℕ} (hx : 1 ≤ x)
    (hcard : x.primeFactors.card ≤ 1) :
    x = 1 ∨ ∃ p u : ℕ, p.Prime ∧ 1 ≤ u ∧ x = p ^ u := by
  by_cases h1 : x = 1
  · exact Or.inl h1
  · right
    have hgt1 : 1 < x := by omega
    have hne : x.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hgt1
    have hcard1 : x.primeFactors.card = 1 := by
      have hpos : 0 < x.primeFactors.card := Finset.card_pos.mpr hne
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨p, hp_set⟩
    have hp_mem : p ∈ x.primeFactors := by rw [hp_set]; exact Finset.mem_singleton_self p
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : x ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hp_set, Finset.prod_singleton] at hprod
    have hu_pos : 1 ≤ x.factorization p := by
      have hdvd : p ∣ x := Nat.dvd_of_mem_primeFactors hp_mem
      have : 0 < x.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hdvd
      omega
    exact ⟨p, x.factorization p, hp, hu_pos, hprod.symm⟩

/-- `log n = ∑_{p ∈ n.primeFactors} n.factorization p * log p` (`1 ≤ n`). -/
private lemma log_nat_eq_sum_factorization {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  conv_lhs => rw [← hprod]
  rw [Finsupp.prod, Nat.support_factorization]
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- `∑_{p ∈ n.primeFactors} p ≤ rad n` (`1 ≤ n`). -/
private lemma sum_primeFactors_le_rad' {n : ℕ} (_hn : 1 ≤ n) :
    (∑ p ∈ n.primeFactors, (p : ℝ)) ≤ (rad n : ℝ) := by
  have hnat : ∑ p ∈ n.primeFactors, p ≤ rad n :=
    sum_primeFactors_le_rad n
  rw [← Nat.cast_sum]
  exact_mod_cast hnat

/-- 핵심 보조: `q₁^u₁ ± q₂^u₂ = m` (`q₁, q₂` 서로소 소수, `1 ≤ u₁, u₂`, `1 ≤ m`)이면
`log m ≤ 10^10 * rad(m) * (log R + 2)^4 * (log(Y + 4) + log R + 6)^6`! -/
private lemma log_sum_or_diff_two_prime_pow_le {p₁ p₂ u₁ u₂ m B : ℕ} {R Y : ℝ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (h12 : p₁ ≠ p₂)
    (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (hm : 1 ≤ m)
    (hcop1 : p₁.Coprime m) (hcop2 : p₂.Coprime m)
    (heq : m = p₁ ^ u₁ + p₂ ^ u₂ ∨ p₁ ^ u₁ = p₂ ^ u₂ + m)
    (hR_ge2 : 2 ≤ R) (hY_pos : 0 < Y)
    (hm_rad_le : (rad m : ℝ) ≤ R) (hp₁_le : (p₁ : ℝ) ≤ R) (hp₂_le : (p₂ : ℝ) ≤ R)
    (hu₁B : u₁ ≤ B) (hu₂B : u₂ ≤ B) (hB_le : (B : ℝ) ≤ 2 * Y) :
    Real.log (m : ℝ) ≤
      (10000000000 : ℝ) * (rad m : ℝ) *
        (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
  rw [log_nat_eq_sum_factorization hm]
  set Plog : ℝ := (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6
  have hterm : ∀ p ∈ m.primeFactors,
      (m.factorization p : ℝ) * Real.log (p : ℝ) ≤ (10000000000 : ℝ) * (p : ℝ) * Plog := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have hnd1 : ¬ p ∣ p₁ := fun h => hp.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd h hp_dvd_m)
    have hnd2 : ¬ p ∣ p₂ := fun h => hp.not_dvd_one (hcop2.gcd_eq_one ▸ Nat.dvd_gcd h hp_dvd_m)
    have hcop12 : p₁.Coprime p₂ :=
      hp₁.coprime_iff_not_dvd.mpr (fun h => h12 ((hp₂.dvd_iff_eq hp₁.ne_one).mp h).symm)
    have hord : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
    have hp_le_rad : (p : ℝ) ≤ (rad m : ℝ) := by
      have : p ∣ rad m := Finset.dvd_prod_of_mem _ hp_mem
      have hrad_pos : 0 < rad m := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
      exact_mod_cast Nat.le_of_dvd hrad_pos this
    have hp_le_R : (p : ℝ) ≤ R := le_trans hp_le_rad hm_rad_le
    rcases heq with hsum | hdiff
    · have hcong : (p : ℤ) ^ (m.factorization p) ∣ (p₁ : ℤ) ^ u₁ + (p₂ : ℤ) ^ u₂ := by
        have h1 : (p : ℤ) ^ (m.factorization p) ∣ (m : ℤ) := by exact_mod_cast hord
        have hsum_z : (m : ℤ) = (p₁ : ℤ) ^ u₁ + (p₂ : ℤ) ^ u₂ := by exact_mod_cast hsum
        rwa [hsum_z] at h1
      have hb := reduced_padic_two_log_bound_sum hp hp₁.two_le hp₂.two_le hcop12 hnd1 hnd2
        (by omega) (by omega) hu₁B hu₂B hcong
      have hstep := le_trans hb
        (reduced_padic_rhs_le_polylog hp hp₁.two_le hp₂.two_le hR_ge2 hY_pos hp_le_R hp₁_le hp₂_le hB_le)
      have hrew : (10000000000 : ℝ) * (p : ℝ) * (Real.log R + 2) ^ 4 *
          (Real.log (Y + 4) + Real.log R + 6) ^ 6 = (10000000000 : ℝ) * (p : ℝ) * Plog := by
        dsimp [Plog]; ring
      rwa [hrew] at hstep
    · have hcong : (p : ℤ) ^ (m.factorization p) ∣ (p₁ : ℤ) ^ u₁ - (p₂ : ℤ) ^ u₂ := by
        have h1 : (p : ℤ) ^ (m.factorization p) ∣ (m : ℤ) := by exact_mod_cast hord
        have hsub : (m : ℤ) = (p₁ : ℤ) ^ u₁ - (p₂ : ℤ) ^ u₂ := by
          have hz : (p₁ : ℤ) ^ u₁ = (p₂ : ℤ) ^ u₂ + (m : ℤ) := by exact_mod_cast hdiff
          linarith only [hz]
        rwa [hsub] at h1
      have hb := reduced_padic_two_log_bound_diff hp hp₁.two_le hp₂.two_le hcop12 hnd1 hnd2
        (by omega) (by omega) hu₁B hu₂B hcong
      have hstep := le_trans hb
        (reduced_padic_rhs_le_polylog hp hp₁.two_le hp₂.two_le hR_ge2 hY_pos hp_le_R hp₁_le hp₂_le hB_le)
      have hrew : (10000000000 : ℝ) * (p : ℝ) * (Real.log R + 2) ^ 4 *
          (Real.log (Y + 4) + Real.log R + 6) ^ 6 = (10000000000 : ℝ) * (p : ℝ) * Plog := by
        dsimp [Plog]; ring
      rwa [hrew] at hstep
  have hsum_le : ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (10000000000 : ℝ) * (rad m : ℝ) * Plog := by
    calc
      ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ m.primeFactors, (10000000000 : ℝ) * (p : ℝ) * Plog := Finset.sum_le_sum hterm
      _ = (10000000000 : ℝ) * (∑ p ∈ m.primeFactors, (p : ℝ)) * Plog := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (10000000000 : ℝ) * (rad m : ℝ) * Plog := by
          have hsum := sum_primeFactors_le_rad' hm
          have hPlog_nn : 0 ≤ Plog := by positivity
          have h1 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 10000000000)
          exact mul_le_mul_of_nonneg_right h1 hPlog_nn
  have hrew : (10000000000 : ℝ) * (rad m : ℝ) * Plog =
      (10000000000 : ℝ) * (rad m : ℝ) *
        (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
    dsimp [Plog]; ring
  rwa [hrew] at hsum_le

/-- **정리 24.2 (임의의 두 항이 소수 거듭제곱인 모든 변하는 삼중쌍의 `rad(abc)^(1 + ε)` 정리!)**:
임의의 `ε > 0`에 대해 전역 상수 `K > 0`이 존재하여,
`a + b = c` (`a.Coprime b`, `1 ≤ a, b`)이고 세 항 `a, b, c` 중 **어느 두 항이든** 소인수 개수가 1 이하이면
(즉 `ω(ab) ≤ 2` 또는 `ω(ac) ≤ 2` 또는 `ω(bc) ≤ 2`, 나머지 한 항은 소인수 개수 무제한!):
  `Real.log (c : ℝ) ≤ K * ((rad (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) + ε)`!

Module 20의 `rad^(2 + ε)` 지수를 **절반인 `rad^(1 + ε)`**으로 절감하고, 세 항 중 임의의 두 항으로 대칭 확장하였다! -/
theorem sharp_varying_core_two_prime_power_abc (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b c : ℕ),
      1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      ((a.primeFactors.card ≤ 1 ∧ b.primeFactors.card ≤ 1) ∨
       (a.primeFactors.card ≤ 1 ∧ c.primeFactors.card ≤ 1) ∨
       (b.primeFactors.card ≤ 1 ∧ c.primeFactors.card ≤ 1)) →
      Real.log (c : ℝ) ≤ K * ((rad (a * b * c) : ℕ) : ℝ) ^ ((1 : ℝ) + ε) := by
  rcases bootstrap_rpow_polylog (α := (1 : ℝ)) (C := (100000000000000000000 : ℝ))
    (by norm_num) (by norm_num) hε with ⟨K0, hK0_pos, hboot⟩
  -- 1-소수 거듭제곱(a=1 또는 b=1) 케이스를 위해 global_varying_core_omega1_abc 와 결합!
  rcases global_varying_core_omega1_abc ε hε with ⟨K1, hK1_pos, h1log⟩
  refine ⟨max K0 K1, lt_of_lt_of_le hK0_pos (le_max_left _ _), fun a b c ha hb hcop hab hcond => ?_⟩
  have hc_ge2 : 2 ≤ c := by omega
  have hrad_pos : 0 < rad (a * b * c) :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hR_ge2 : (2 : ℝ) ≤ (rad (a * b * c) : ℝ) := by
    have hpf_c : c.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    rcases hpf_c with ⟨q, hq⟩
    have hq_mem : q ∈ (a * b * c).primeFactors := by
      rw [Nat.primeFactors_mul (Nat.mul_pos (by omega) (by omega)).ne' (by omega)]
      exact Finset.mem_union_right _ hq
    have hq_dvd : q ∣ rad (a * b * c) := Finset.dvd_prod_of_mem _ hq_mem
    have : 2 ≤ rad (a * b * c) := le_trans (Nat.prime_of_mem_primeFactors hq).two_le (Nat.le_of_dvd hrad_pos hq_dvd)
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by linarith only [hR_ge2]
  have hY_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  -- rad(x) ≤ rad(a*b*c) 헬퍼
  have hrad_dvd_all : ∀ x : ℕ, 1 ≤ x → x ∣ a * b * c → (rad x : ℝ) ≤ (rad (a * b * c) : ℝ) := by
    intro x hx hdvd
    have hsub : x.primeFactors ⊆ (a * b * c).primeFactors :=
      Nat.primeFactors_mono hdvd (by positivity)
    have hnat : rad x ∣ rad (a * b * c) := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact_mod_cast Nat.le_of_dvd hrad_pos hnat
  have hprime_le_R : ∀ p : ℕ, p.Prime → p ∣ a * b * c → (p : ℝ) ≤ (rad (a * b * c) : ℝ) := by
    intro p hp hdvd
    have hmem : p ∈ (a * b * c).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by positivity⟩
    exact_mod_cast Nat.le_of_dvd hrad_pos (Finset.dvd_prod_of_mem _ hmem)
  -- a = 1 또는 b = 1 이면 global_varying_core_omega1_abc (또는 c = 2) 로 즉시 종료!
  by_cases ha1 : a = 1
  · subst ha1
    have h1 : b.primeFactors.card ≤ 1 ∨ c.primeFactors.card ≤ 1 := by
      rcases hcond with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl h
    rcases h1 with hb1 | hc1
    · have hbound := h1log 1 b c le_rfl hb hab hcop (by simpa using hb1)
      exact le_trans hbound (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hR_pos _).le)
    · -- 1 + b = c = p^u ⇒ b = p^u - 1! GlobalOneLogBound: u ≤ 260 * rad(p^u - 1) = 260 * rad(b)!
      rcases eq_one_or_prime_pow_of_card_le_one (by omega : 1 ≤ c) hc1 with hc_eq1 | ⟨p, u, hp, hu, hceq⟩
      · omega
      · have hord_bound : Real.log (c : ℝ) ≤ (100000000000000000000 : ℝ) * (rad (1 * b * c) : ℝ) ^ (1 : ℝ) *
            (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 4 *
            (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (1 * b * c) : ℝ) + 6) ^ 6 := by
          -- 1 + b = p^u ⇒ b = p^u - 1^u, global_one_log_exponent_linear_bound: u ≤ 260 * rad(p^u - 1)!
          have hlin := global_one_log_exponent_linear_bound (Nat.coprime_one_right p)
            (by norm_num : 1 ≤ 1) hp.one_lt (by omega : 0 < u)
          have hsub_eq : p ^ u - 1 ^ u = b := by rw [one_pow]; omega
          rw [hsub_eq] at hlin
          have hradb : (rad b : ℝ) ≤ (rad (1 * b * c) : ℝ) := hrad_dvd_all b hb (by exact ⟨c, by ring⟩)
          have hp_le : (p : ℝ) ≤ (rad (1 * b * c) : ℝ) := hprime_le_R p hp (by
            have : p ∣ c := by rw [hceq]; exact dvd_pow_self p (by omega)
            exact dvd_mul_of_dvd_right this _)
          have hlogc : Real.log (c : ℝ) = (u : ℝ) * Real.log (p : ℝ) := by
            rw [hceq, Nat.cast_pow, Real.log_pow]
          have hlp_le : Real.log (p : ℝ) ≤ Real.log (rad (1 * b * c) : ℝ) + 2 := by
            have := Real.log_le_log (by exact_mod_cast hp.pos) hp_le
            linarith only [this]
          have hu_r : (u : ℝ) ≤ 260 * (rad (1 * b * c) : ℝ) := by
            have h1 : (u : ℝ) ≤ 260 * (rad b : ℝ) := by exact_mod_cast hlin
            linarith only [h1, hradb]
          have hlogR_nn : 0 ≤ Real.log (rad (1 * b * c) : ℝ) := Real.log_nonneg (by linarith only [hR_ge2])
          have hlogY_nn : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith only [hY_pos])
          have hP1 : (Real.log (rad (1 * b * c) : ℝ) + 2) ≤ (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 4 := by
            have hge1 : (1 : ℝ) ≤ Real.log (rad (1 * b * c) : ℝ) + 2 := by linarith only [hlogR_nn]
            have h3 : (1 : ℝ) ≤ (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 3 := one_le_pow₀ hge1
            have h4 : (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 4 =
                (Real.log (rad (1 * b * c) : ℝ) + 2) * (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 3 := by ring
            rw [h4]; nlinarith only [hge1, h3]
          have hP2 : (1 : ℝ) ≤ (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (1 * b * c) : ℝ) + 6) ^ 6 :=
            one_le_pow₀ (by linarith only [hlogY_nn, hlogR_nn])
          conv_lhs => rw [hlogc]
          rw [Real.rpow_one]
          have hmul := mul_le_mul hu_r (le_trans hlp_le hP1) (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
          have hmul2 := mul_le_mul_of_nonneg_left hP2 (by positivity : 0 ≤ 260 * (rad (1 * b * c) : ℝ) * (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 4)
          rw [mul_one] at hmul2
          have hpos : 0 ≤ (rad (1 * b * c) : ℝ) * (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 4 *
              (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (1 * b * c) : ℝ) + 6) ^ 6 := by positivity
          calc (u : ℝ) * Real.log (p : ℝ)
              ≤ 260 * (rad (1 * b * c) : ℝ) * (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 4 := hmul
            _ ≤ 260 * (rad (1 * b * c) : ℝ) * (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 4 *
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (1 * b * c) : ℝ) + 6) ^ 6 := hmul2
            _ = 260 * ((rad (1 * b * c) : ℝ) * (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 4 *
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (1 * b * c) : ℝ) + 6) ^ 6) := by ring
            _ ≤ 100000000000000000000 * ((rad (1 * b * c) : ℝ) * (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 4 *
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (1 * b * c) : ℝ) + 6) ^ 6) :=
                mul_le_mul_of_nonneg_right (by norm_num) hpos
            _ = (100000000000000000000 : ℝ) * (rad (1 * b * c) : ℝ) *
                (Real.log (rad (1 * b * c) : ℝ) + 2) ^ 4 *
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (1 * b * c) : ℝ) + 6) ^ 6 := by ring
        exact le_trans (hboot _ _ hR_ge2 hY_pos hord_bound)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hR_pos _).le)
  by_cases hb1 : b = 1
  · subst hb1
    have h1 : a.primeFactors.card ≤ 1 ∨ c.primeFactors.card ≤ 1 := by
      rcases hcond with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
    rcases h1 with ha1' | hc1
    · have hbound := h1log a 1 c ha le_rfl hab hcop (by simpa using ha1')
      exact le_trans hbound (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hR_pos _).le)
    · rcases eq_one_or_prime_pow_of_card_le_one (by omega : 1 ≤ c) hc1 with hc_eq1 | ⟨p, u, hp, hu, hceq⟩
      · omega
      · have hord_bound : Real.log (c : ℝ) ≤ (100000000000000000000 : ℝ) * (rad (a * 1 * c) : ℝ) ^ (1 : ℝ) *
            (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 4 *
            (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (a * 1 * c) : ℝ) + 6) ^ 6 := by
          have hlin := global_one_log_exponent_linear_bound (Nat.coprime_one_right p)
            (by norm_num : 1 ≤ 1) hp.one_lt (by omega : 0 < u)
          have hsub_eq : p ^ u - 1 ^ u = a := by rw [one_pow]; omega
          rw [hsub_eq] at hlin
          have hrada : (rad a : ℝ) ≤ (rad (a * 1 * c) : ℝ) := hrad_dvd_all a ha (by exact ⟨c, by ring⟩)
          have hp_le : (p : ℝ) ≤ (rad (a * 1 * c) : ℝ) := hprime_le_R p hp (by
            have : p ∣ c := by rw [hceq]; exact dvd_pow_self p (by omega)
            exact dvd_mul_of_dvd_right this _)
          have hlogc : Real.log (c : ℝ) = (u : ℝ) * Real.log (p : ℝ) := by
            rw [hceq, Nat.cast_pow, Real.log_pow]
          have hlp_le : Real.log (p : ℝ) ≤ Real.log (rad (a * 1 * c) : ℝ) + 2 := by
            have := Real.log_le_log (by exact_mod_cast hp.pos) hp_le
            linarith only [this]
          have hu_r : (u : ℝ) ≤ 260 * (rad (a * 1 * c) : ℝ) := by
            have h1 : (u : ℝ) ≤ 260 * (rad a : ℝ) := by exact_mod_cast hlin
            linarith only [h1, hrada]
          have hlogR_nn : 0 ≤ Real.log (rad (a * 1 * c) : ℝ) := Real.log_nonneg (by linarith only [hR_ge2])
          have hlogY_nn : 0 ≤ Real.log (Real.log (c : ℝ) + 4) := Real.log_nonneg (by linarith only [hY_pos])
          have hP1 : (Real.log (rad (a * 1 * c) : ℝ) + 2) ≤ (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 4 := by
            have hge1 : (1 : ℝ) ≤ Real.log (rad (a * 1 * c) : ℝ) + 2 := by linarith only [hlogR_nn]
            have h3 : (1 : ℝ) ≤ (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 3 := one_le_pow₀ hge1
            have h4 : (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 4 =
                (Real.log (rad (a * 1 * c) : ℝ) + 2) * (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 3 := by ring
            rw [h4]; nlinarith only [hge1, h3]
          have hP2 : (1 : ℝ) ≤ (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (a * 1 * c) : ℝ) + 6) ^ 6 :=
            one_le_pow₀ (by linarith only [hlogY_nn, hlogR_nn])
          conv_lhs => rw [hlogc]
          rw [Real.rpow_one]
          have hmul := mul_le_mul hu_r (le_trans hlp_le hP1) (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
          have hmul2 := mul_le_mul_of_nonneg_left hP2 (by positivity : 0 ≤ 260 * (rad (a * 1 * c) : ℝ) * (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 4)
          rw [mul_one] at hmul2
          have hpos : 0 ≤ (rad (a * 1 * c) : ℝ) * (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 4 *
              (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (a * 1 * c) : ℝ) + 6) ^ 6 := by positivity
          calc (u : ℝ) * Real.log (p : ℝ)
              ≤ 260 * (rad (a * 1 * c) : ℝ) * (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 4 := hmul
            _ ≤ 260 * (rad (a * 1 * c) : ℝ) * (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 4 *
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (a * 1 * c) : ℝ) + 6) ^ 6 := hmul2
            _ = 260 * ((rad (a * 1 * c) : ℝ) * (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 4 *
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (a * 1 * c) : ℝ) + 6) ^ 6) := by ring
            _ ≤ 100000000000000000000 * ((rad (a * 1 * c) : ℝ) * (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 4 *
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (a * 1 * c) : ℝ) + 6) ^ 6) :=
                mul_le_mul_of_nonneg_right (by norm_num) hpos
            _ = (100000000000000000000 : ℝ) * (rad (a * 1 * c) : ℝ) *
                (Real.log (rad (a * 1 * c) : ℝ) + 2) ^ 4 *
                (Real.log (Real.log (c : ℝ) + 4) + Real.log (rad (a * 1 * c) : ℝ) + 6) ^ 6 := by ring
        exact le_trans (hboot _ _ hR_ge2 hY_pos hord_bound)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hR_pos _).le)
  -- 이제 2 ≤ a, 2 ≤ b, 2 ≤ c!
  set R : ℝ := (rad (a * b * c) : ℝ)
  set Y : ℝ := Real.log (c : ℝ)
  have hcop_ac : a.Coprime c := by rw [← hab]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← hab, add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
  -- 공통 대칭 보조정리: x + m = z (x = p₁^u₁, z = p₃^u₃, 2 ≤ m, x.Coprime m, z.Coprime m)
  -- ⇒ Y = log z ≤ 1e20 * R^1 * (log R + 2)^4 * (log(Y + 4) + log R + 6)^6!
  have hdiff_case : ∀ (x m z : ℕ), 2 ≤ x → 2 ≤ m → x + m = z → z = c →
      x.Coprime m → x ∣ a * b * c → m ∣ a * b * c → z ∣ a * b * c →
      x.primeFactors.card ≤ 1 → z.primeFactors.card ≤ 1 →
      Y ≤ (100000000000000000000 : ℝ) * R ^ (1 : ℝ) *
        (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
    intro x m z hx hm hxm hzc hcop_xm hx_dvd hm_dvd hz_dvd hcx hcz
    rcases eq_one_or_prime_pow_of_card_le_one (by omega) hcx with h | ⟨p₁, u₁, hp₁, hu₁, hxeq⟩
    · omega
    rcases eq_one_or_prime_pow_of_card_le_one (by omega) hcz with h | ⟨p₃, u₃, hp₃, hu₃, hzeq⟩
    · omega
    have hcop_xz : x.Coprime z := by rw [← hxm]; exact Nat.coprime_self_add_right.mpr hcop_xm
    have hcop_mz : m.Coprime z := by rw [← hxm, add_comm]; exact Nat.coprime_self_add_right.mpr hcop_xm.symm
    have h13 : p₁ ≠ p₃ := by
      intro heq_p; subst heq_p
      have h1 : p₁ ∣ x := by rw [hxeq]; exact dvd_pow_self p₁ (by omega)
      have h2 : p₁ ∣ z := by rw [hzeq]; exact dvd_pow_self p₁ (by omega)
      exact hp₁.not_dvd_one (hcop_xz.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
    have hcop_p1_m : p₁.Coprime m :=
      hp₁.coprime_iff_not_dvd.mpr fun h => hp₁.not_dvd_one
        (hcop_xm.gcd_eq_one ▸ Nat.dvd_gcd (by rw [hxeq]; exact dvd_pow_self p₁ (by omega)) h)
    have hcop_p3_m : p₃.Coprime m :=
      hp₃.coprime_iff_not_dvd.mpr fun h => hp₃.not_dvd_one
        (hcop_mz.gcd_eq_one ▸ Nat.dvd_gcd h (by rw [hzeq]; exact dvd_pow_self p₃ (by omega)))
    have hp₁_R : (p₁ : ℝ) ≤ R := hprime_le_R p₁ hp₁ (dvd_trans (by rw [hxeq]; exact dvd_pow_self p₁ (by omega)) hx_dvd)
    have hp₃_R : (p₃ : ℝ) ≤ R := hprime_le_R p₃ hp₃ (dvd_trans (by rw [hzeq]; exact dvd_pow_self p₃ (by omega)) hz_dvd)
    have hradm_R : (rad m : ℝ) ≤ R := hrad_dvd_all m (by omega) hm_dvd
    set B := max u₁ u₃
    have hB_le : (B : ℝ) ≤ 2 * Y := by
      have h1 : (u₁ : ℝ) ≤ 2 * Y := exponent_le_two_mul_log hp₁.two_le (by rw [← hxeq]; omega)
      have h3 : (u₃ : ℝ) ≤ 2 * Y := exponent_le_two_mul_log hp₃.two_le (by rw [← hzeq, hzc])
      have : (B : ℝ) = max (u₁ : ℝ) (u₃ : ℝ) := by dsimp [B]; push_cast; rfl
      rw [this]; exact max_le h1 h3
    -- 1) log m ≤ 10^10 * rad m * Plog ≤ 10^10 * R * Plog!
    have hlogm := log_sum_or_diff_two_prime_pow_le hp₃ hp₁ h13.symm hu₃ hu₁ (by omega : 1 ≤ m)
      hcop_p3_m hcop_p1_m (Or.inr (by rw [← hzeq, ← hxeq]; omega))
      hR_ge2 hY_pos hradm_R hp₃_R hp₁_R (le_max_right _ _) (le_max_left _ _) hB_le
    -- 2) effective_pillai_distance_bound on p₃^u₃ - p₁^u₁ = m ⇒ log x ≤ log m + archTwoLogExpr!
    have hcop_31 : p₃.Coprime p₁ :=
      hp₃.coprime_iff_not_dvd.mpr fun h => h13 ((hp₁.dvd_iff_eq hp₃.ne_one).mp h)
    have hlt_13 : p₁ ^ u₁ < p₃ ^ u₃ := by rw [← hxeq, ← hzeq]; omega
    have harch := effective_pillai_distance_bound hp₃.two_le hp₁.two_le hcop_31
      (by omega) (by omega) (le_max_right _ _) (le_max_left _ _) hlt_13
    have hsub_m : p₃ ^ u₃ - p₁ ^ u₁ = m := by rw [← hzeq, ← hxeq]; omega
    rw [hsub_m] at harch
    have hlogx_le : Real.log (x : ℝ) ≤ Real.log (m : ℝ) + archTwoLogExpr p₃ p₁ B := by
      have hpos_x : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      rw [← hxeq] at harch
      have h1 := Real.log_le_log (mul_pos hpos_x (Real.exp_pos _)) harch
      rw [Real.log_mul hpos_x.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith only [h1]
    have harch_simple := archTwoLogExpr_le_polylog hp₃.two_le hp₁.two_le hR_ge2 hY_pos hp₃_R hp₁_R hB_le
    -- 3) z = x + m ≤ 2 * max x m ⇒ Y ≤ 1 + log m + archTwoLogExpr!
    have hY_le_sum : Y ≤ 1 + Real.log (m : ℝ) + archTwoLogExpr p₃ p₁ B := by
      have hz_le : (c : ℝ) ≤ 2 * max (x : ℝ) (m : ℝ) := by
        rw [← hzc, ← hxm]; push_cast
        linarith only [le_max_left (x : ℝ) (m : ℝ), le_max_right (x : ℝ) (m : ℝ)]
      have hpos_c : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have hmax_pos : (0 : ℝ) < max (x : ℝ) (m : ℝ) :=
        lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < x)) (le_max_left _ _)
      have hl := Real.log_le_log hpos_c hz_le
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hmax_pos.ne'] at hl
      have hl2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      have harch_nn : 0 ≤ archTwoLogExpr p₃ p₁ B := by
        unfold archTwoLogExpr
        have h1 : 0 ≤ Real.log (p₃ : ℝ) := Real.log_nonneg (by exact_mod_cast hp₃.one_le)
        have h2 : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hp₁.one_le)
        have h3 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
        have h4 : 0 ≤ Real.log (Real.log (p₃ : ℝ) + 2) := Real.log_nonneg (by linarith only [h1])
        have h5 : 0 ≤ Real.log (Real.log (p₁ : ℝ) + 2) := Real.log_nonneg (by linarith only [h2])
        positivity
      have hlog_max : Real.log (max (x : ℝ) (m : ℝ)) ≤ Real.log (m : ℝ) + archTwoLogExpr p₃ p₁ B := by
        rcases le_total (x : ℝ) (m : ℝ) with h | h
        · rw [max_eq_right h]; linarith only [harch_nn]
        · rw [max_eq_left h]; exact hlogx_le
      dsimp [Y]; linarith only [hl, hl2, hlog_max]
    set Plog : ℝ := (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6
    have hPlog_ge1 : (1 : ℝ) ≤ Plog := by
      have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith only [hR_ge2])
      have hlogY_nn : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith only [hY_pos])
      have h1 : (1 : ℝ) ≤ (Real.log R + 2) ^ 4 := one_le_pow₀ (by linarith only [hlogR_nn])
      have h2 : (1 : ℝ) ≤ (Real.log (Y + 4) + Real.log R + 6) ^ 6 := one_le_pow₀ (by linarith only [hlogY_nn, hlogR_nn])
      dsimp [Plog]; nlinarith only [h1, h2]
    have hPlog_nn : 0 ≤ Plog := by linarith only [hPlog_ge1]
    have hR_ge1 : (1 : ℝ) ≤ R := by linarith only [hR_ge2]
    have h1_le : (1 : ℝ) ≤ R * Plog := by nlinarith only [hR_ge1, hPlog_ge1]
    have hlogm_R : Real.log (m : ℝ) ≤ (10000000000 : ℝ) * R * Plog := by
      have := mul_le_mul_of_nonneg_right hradm_R (by positivity : 0 ≤ (10000000000 : ℝ) * Plog)
      linarith only [hlogm, this]
    have harch_R : archTwoLogExpr p₃ p₁ B ≤ (10000000000000000000 : ℝ) * R * Plog := by
      have := mul_le_mul_of_nonneg_right hR_ge1 (by positivity : 0 ≤ (10000000000000000000 : ℝ) * Plog)
      linarith only [harch_simple, this]
    rw [Real.rpow_one]
    have hrhs_nn : 0 ≤ R * Plog := by positivity
    dsimp only [Plog] at h1_le hlogm_R harch_R hrhs_nn
    linarith only [hY_le_sum, h1_le, hlogm_R, harch_R, hrhs_nn]
  -- 3가지 조건 분기!
  have hineq : Y ≤ (100000000000000000000 : ℝ) * R ^ (1 : ℝ) *
      (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
    rcases hcond with ⟨hca, hcb⟩ | ⟨hca, hcc⟩ | ⟨hcb, hcc⟩
    · -- ω(a) ≤ 1, ω(b) ≤ 1 ⇒ log c ≤ 10^10 * rad c * Plog!
      rcases eq_one_or_prime_pow_of_card_le_one ha hca with h | ⟨p₁, u₁, hp₁, hu₁, haeq⟩
      · omega
      rcases eq_one_or_prime_pow_of_card_le_one hb hcb with h | ⟨p₂, u₂, hp₂, hu₂, hbeq⟩
      · omega
      have h12 : p₁ ≠ p₂ := by
        intro heq_p; subst heq_p
        have h1 : p₁ ∣ a := by rw [haeq]; exact dvd_pow_self p₁ (by omega)
        have h2 : p₁ ∣ b := by rw [hbeq]; exact dvd_pow_self p₁ (by omega)
        exact hp₁.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
      have hcop_p1_c : p₁.Coprime c :=
        hp₁.coprime_iff_not_dvd.mpr fun h => hp₁.not_dvd_one
          (hcop_ac.gcd_eq_one ▸ Nat.dvd_gcd (by rw [haeq]; exact dvd_pow_self p₁ (by omega)) h)
      have hcop_p2_c : p₂.Coprime c :=
        hp₂.coprime_iff_not_dvd.mpr fun h => hp₂.not_dvd_one
          (hcop_bc.gcd_eq_one ▸ Nat.dvd_gcd (by rw [hbeq]; exact dvd_pow_self p₂ (by omega)) h)
      have hp₁_R : (p₁ : ℝ) ≤ R := hprime_le_R p₁ hp₁
        (dvd_trans (show p₁ ∣ a by rw [haeq]; exact dvd_pow_self p₁ (by omega)) ⟨b * c, by ring⟩)
      have hp₂_R : (p₂ : ℝ) ≤ R := hprime_le_R p₂ hp₂
        (dvd_trans (show p₂ ∣ b by rw [hbeq]; exact dvd_pow_self p₂ (by omega)) ⟨a * c, by ring⟩)
      have hradc_R : (rad c : ℝ) ≤ R := hrad_dvd_all c (by omega) ⟨a * b, by ring⟩
      set B := max u₁ u₂
      have hB_le : (B : ℝ) ≤ 2 * Y := by
        have h1 : (u₁ : ℝ) ≤ 2 * Y := exponent_le_two_mul_log hp₁.two_le (by rw [← haeq]; omega)
        have h2 : (u₂ : ℝ) ≤ 2 * Y := exponent_le_two_mul_log hp₂.two_le (by rw [← hbeq]; omega)
        have : (B : ℝ) = max (u₁ : ℝ) (u₂ : ℝ) := by dsimp [B]; push_cast; rfl
        rw [this]; exact max_le h1 h2
      have hlogc := log_sum_or_diff_two_prime_pow_le hp₁ hp₂ h12 hu₁ hu₂ (by omega : 1 ≤ c)
        hcop_p1_c hcop_p2_c (Or.inl (by rw [← haeq, ← hbeq]; omega))
        hR_ge2 hY_pos hradc_R hp₁_R hp₂_R (le_max_left _ _) (le_max_right _ _) hB_le
      rw [Real.rpow_one]
      have hPlog_nn : 0 ≤ (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by positivity
      have h1 := mul_le_mul_of_nonneg_right hradc_R (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10000000000) hPlog_nn)
      have hrhs_nn : 0 ≤ R * ((Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6) := by positivity
      dsimp [Y] at hlogc ⊢
      linarith only [hlogc, h1, hrhs_nn]
    · exact hdiff_case a b c (by omega) (by omega) hab rfl hcop ⟨b * c, by ring⟩ ⟨a * c, by ring⟩ ⟨a * b, by ring⟩ hca hcc
    · exact hdiff_case b a c (by omega) (by omega) (by omega) rfl hcop.symm ⟨a * c, by ring⟩ ⟨b * c, by ring⟩ ⟨a * b, by ring⟩ hcb hcc
  exact le_trans (hboot R Y hR_ge2 hY_pos hineq)
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hR_pos _).le)

/-! ## 5. 정리 24.3: `p₁^u₁ + 1 = p₂^u₂` (카탈랑형 2소수 방정식)의 Sub-linear `rad^(1/2 + ε)` 정리! -/

/-- **정리 24.3 (무조건부 `rad^(1/2 + ε)` 카탈랑형 2소수 정리)**:
임의의 `ε > 0`에 대해 전역 상수 `K > 0`이 존재하여,
**모든** 변하는 소수 `p₁, p₂`와 모든 지수 `u₁, u₂ ≥ 1` (`p₁^u₁ + 1 = p₂^u₂`)에 대해:
  `Real.log ((p₂ ^ u₂ : ℕ) : ℝ) ≤ K * ((rad (p₁ ^ u₁ * p₂ ^ u₂) : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε)`!

(`min(p₁, p₂) ≤ (p₁ p₂)^(1/2)` + `GlobalOneLogBound` LTE + `ArchimedeanTwoLogBound`!) -/
theorem global_catalan_two_prime_sublinear_abc (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p₁ p₂ u₁ u₂ : ℕ),
      p₁.Prime → p₂.Prime → 1 ≤ u₁ → 1 ≤ u₂ →
      p₁ ^ u₁ + 1 = p₂ ^ u₂ →
      Real.log ((p₂ ^ u₂ : ℕ) : ℝ) ≤
        K * ((rad (p₁ ^ u₁ * p₂ ^ u₂) : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
  rcases bootstrap_rpow_polylog (α := (1 / 2 : ℝ)) (C := (100000000000000000000 : ℝ))
    (by norm_num) (by norm_num) hε with ⟨K, hK_pos, hboot⟩
  refine ⟨K, hK_pos, fun p₁ p₂ u₁ u₂ hp₁ hp₂ hu₁ hu₂ heq => ?_⟩
  have h12 : p₁ ≠ p₂ := by
    intro h; subst h
    have h1 : p₁ ∣ p₁ ^ u₁ := dvd_pow_self p₁ (by omega)
    have h2 : p₁ ∣ p₁ ^ u₂ := dvd_pow_self p₁ (by omega)
    have h3 : p₁ ∣ 1 := by
      have := Nat.dvd_sub h2 h1
      have hsub : p₁ ^ u₂ - p₁ ^ u₁ = 1 := by omega
      rwa [hsub] at this
    exact hp₁.not_dvd_one h3
  set R_nat : ℕ := rad (p₁ ^ u₁ * p₂ ^ u₂)
  have hR_eq : R_nat = p₁ * p₂ := by
    have hpf : (p₁ ^ u₁ * p₂ ^ u₂).primeFactors = {p₁, p₂} := by
      rw [Nat.primeFactors_mul (pow_pos hp₁.pos _).ne' (pow_pos hp₂.pos _).ne',
          Nat.primeFactors_pow _ (by omega), Nat.primeFactors_pow _ (by omega),
          hp₁.primeFactors, hp₂.primeFactors]
      ext q; simp
    change ∏ q ∈ (p₁ ^ u₁ * p₂ ^ u₂).primeFactors, q = p₁ * p₂
    rw [hpf, Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
  have hR_ge2 : (2 : ℝ) ≤ (R_nat : ℝ) := by
    rw [hR_eq]; exact_mod_cast (by nlinarith [hp₁.two_le, hp₂.two_le] : 2 ≤ p₁ * p₂)
  set c : ℕ := p₂ ^ u₂
  set Y : ℝ := Real.log (c : ℝ)
  have hc_ge2 : 2 ≤ c := le_trans hp₂.two_le (Nat.le_self_pow (by omega) p₂)
  have hY_pos : 0 < Y := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  have hR12_ge1 : (1 : ℝ) ≤ (R_nat : ℝ) ^ ((1 / 2 : ℝ)) :=
    Real.one_le_rpow (by linarith only [hR_ge2]) (by norm_num)
  have hp₁_le_R : (p₁ : ℝ) ≤ (R_nat : ℝ) := by
    rw [hR_eq]; exact_mod_cast (by nlinarith [hp₂.two_le] : p₁ ≤ p₁ * p₂)
  have hp₂_le_R : (p₂ : ℝ) ≤ (R_nat : ℝ) := by
    rw [hR_eq]; exact_mod_cast (by nlinarith [hp₁.two_le] : p₂ ≤ p₁ * p₂)
  -- min(p₁, p₂) ≤ R^(1/2)!
  -- 만약 p₁ ≤ p₂: p₁^u₁ = p₂^u₂ - 1^u₂ ⇒ ordProj_pow_sub_pow_le(p₁, p₂, 1, u₂)
  --   ⇒ p₁^u₁ ≤ 8 * p₁ * u₂ * p₂^{p₁} ⇒ u₁ log p₁ ≤ p₁ log p₂ + log(8 p₁ u₂)!
  --   그리고 c = p₁^u₁ + 1 ≤ 2 * p₁^u₁ ⇒ Y ≤ log 2 + u₁ log p₁!
  -- 만약 p₂ ≤ p₁: p₂^u₂ ∣ p₁^(2 u₁) - 1^(2 u₁) ⇒ ordProj_pow_sub_pow_le(p₂, p₁, 1, 2 u₁)
  --   ⇒ p₂^u₂ ≤ 8 * p₂ * (2 u₁) * p₁^{p₂} ⇒ Y ≤ p₂ log p₁ + log(16 p₂ u₁)!
  -- 두 경우 모두 LTE 단독으로 Y ≤ R^(1/2) * log R + log(16 R * 2 Y) 로 끝난다!!
  have hineq : Y ≤ (100000000000000000000 : ℝ) * (R_nat : ℝ) ^ ((1 / 2 : ℝ)) *
      (Real.log (R_nat : ℝ) + 2) ^ 4 * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6 := by
    have hlogR_nn : 0 ≤ Real.log (R_nat : ℝ) := Real.log_nonneg (by linarith only [hR_ge2])
    have hlogY_nn : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith only [hY_pos])
    have hmin_sq : ∀ p : ℕ, p ≤ p₁ → p ≤ p₂ → (p : ℝ) ≤ (R_nat : ℝ) ^ ((1 / 2 : ℝ)) := by
      intro p h1 h2
      have hsq : (p : ℝ) ^ (2 : ℕ) ≤ (R_nat : ℝ) := by
        rw [hR_eq]
        exact_mod_cast (show p ^ 2 ≤ p₁ * p₂ by nlinarith only [h1, h2])
      have hpow := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg p)] at hpow
      norm_num at hpow; exact hpow
    have hstep_lte : ∀ (p q u v : ℕ), p.Prime → q.Prime → 1 ≤ u → 1 ≤ v →
        (p : ℝ) ≤ (R_nat : ℝ) ^ ((1 / 2 : ℝ)) → (p : ℝ) ≤ (R_nat : ℝ) → (q : ℝ) ≤ (R_nat : ℝ) →
        p ^ u ∣ q ^ v - 1 ^ v → (v : ℝ) ≤ 4 * Y →
        Real.log ((p ^ u : ℕ) : ℝ) ≤
          10 * (R_nat : ℝ) ^ ((1 / 2 : ℝ)) * (Real.log (R_nat : ℝ) + 2) *
            (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) := by
      intro p q u v hp hq hu hv hp12 hpR hqR hdvd hvY
      have hord := ordProj_pow_sub_pow_le hp (Nat.coprime_one_right q) hq.one_lt (by omega : 0 < v)
      have hpu_le : p ^ u ≤ p ^ (q ^ v - 1 ^ v).factorization p := by
        have hpos_sub : 0 < q ^ v - 1 ^ v := by
          have : 1 < q ^ v := one_lt_pow₀ hq.one_lt (by omega)
          rw [one_pow]; omega
        have hfac : u ≤ (q ^ v - 1 ^ v).factorization p :=
          (hp.pow_dvd_iff_le_factorization hpos_sub.ne').mp hdvd
        exact Nat.pow_le_pow_right hp.pos hfac
      have hle_nat : p ^ u ≤ 8 * p * v * q ^ p := by
        have h1 : p ^ u ≤ q ^ p * v := le_trans hpu_le hord
        have h8p : 1 ≤ 8 * p := by have := hp.pos; omega
        calc p ^ u ≤ q ^ p * v := h1
          _ = 1 * (v * q ^ p) := by ring
          _ ≤ (8 * p) * (v * q ^ p) := Nat.mul_le_mul_right _ h8p
          _ = 8 * p * v * q ^ p := by ring
      have hreal : ((p ^ u : ℕ) : ℝ) ≤ 8 * (p : ℝ) * (v : ℝ) * (q : ℝ) ^ p := by exact_mod_cast hle_nat
      have hlog := Real.log_le_log (by exact_mod_cast pow_pos hp.pos u) hreal
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hv_pos_r : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
      have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
      have h8_pos : (0 : ℝ) < 8 := by norm_num
      rw [Real.log_mul (mul_pos (mul_pos h8_pos hp_pos_r) hv_pos_r).ne' (pow_pos hq_pos_r _).ne',
          Real.log_mul (mul_pos h8_pos hp_pos_r).ne' hv_pos_r.ne',
          Real.log_mul h8_pos.ne' hp_pos_r.ne', Real.log_pow] at hlog
      have hl8 : Real.log (8 : ℝ) < 3 := by
        have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [this, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
      have hlp : Real.log (p : ℝ) ≤ Real.log (R_nat : ℝ) := Real.log_le_log hp_pos_r hpR
      have hlq : Real.log (q : ℝ) ≤ Real.log (R_nat : ℝ) := Real.log_le_log hq_pos_r hqR
      have hlv : Real.log (v : ℝ) ≤ Real.log (Y + 4) + 2 := by
        have h1 := Real.log_le_log hv_pos_r (by linarith only [hvY, hY_pos] : (v : ℝ) ≤ 4 * (Y + 4))
        rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by linarith only [hY_pos])] at h1
        have hl4 : Real.log (4 : ℝ) < 2 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
        linarith only [h1, hl4]
      have hp_lq : (p : ℝ) * Real.log (q : ℝ) ≤ (R_nat : ℝ) ^ ((1 / 2 : ℝ)) * (Real.log (R_nat : ℝ) + 2) :=
        mul_le_mul hp12 (by linarith only [hlq]) (Real.log_nonneg (by exact_mod_cast hq.one_le)) (by positivity)
      have hA : (R_nat : ℝ) ^ ((1 / 2 : ℝ)) * (Real.log (R_nat : ℝ) + 2) ≥ 1 := by nlinarith only [hR12_ge1, hlogR_nn]
      have hB : Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6 ≥ 1 := by linarith only [hlogY_nn, hlogR_nn]
      have hrest : 3 + Real.log (p : ℝ) + Real.log (v : ℝ) ≤ Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6 := by
        linarith only [hlp, hlv]
      nlinarith only [hlog, hl8, hp_lq, hA, hB, hrest]
    have hP_lift : 1 + 10 * (R_nat : ℝ) ^ ((1 / 2 : ℝ)) * (Real.log (R_nat : ℝ) + 2) *
        (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ≤
        (100000000000000000000 : ℝ) * (R_nat : ℝ) ^ ((1 / 2 : ℝ)) *
          (Real.log (R_nat : ℝ) + 2) ^ 4 * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6 := by
      have hA1 : (1 : ℝ) ≤ Real.log (R_nat : ℝ) + 2 := by linarith only [hlogR_nn]
      have hB1 : (1 : ℝ) ≤ Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6 := by linarith only [hlogY_nn, hlogR_nn]
      have hA4 : Real.log (R_nat : ℝ) + 2 ≤ (Real.log (R_nat : ℝ) + 2) ^ 4 := by
        have h3 : (1 : ℝ) ≤ (Real.log (R_nat : ℝ) + 2) ^ 3 := one_le_pow₀ hA1
        have h4 : (Real.log (R_nat : ℝ) + 2) ^ 4 = (Real.log (R_nat : ℝ) + 2) * (Real.log (R_nat : ℝ) + 2) ^ 3 := by ring
        rw [h4]; nlinarith only [hA1, h3]
      have hB6 : Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6 ≤ (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6 := by
        have h5 : (1 : ℝ) ≤ (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 5 := one_le_pow₀ hB1
        have h6 : (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6 =
            (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 5 := by ring
        rw [h6]; nlinarith only [hB1, h5]
      have hprod1 : (Real.log (R_nat : ℝ) + 2) * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ≤
          (Real.log (R_nat : ℝ) + 2) ^ 4 * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6 :=
        mul_le_mul hA4 hB6 (by positivity) (by positivity)
      have hprod_ge1 : (1 : ℝ) ≤ (Real.log (R_nat : ℝ) + 2) ^ 4 * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6 := by
        nlinarith only [hA1, hB1, hprod1]
      have h1 : (1 : ℝ) ≤ (R_nat : ℝ) ^ ((1 / 2 : ℝ)) *
          ((Real.log (R_nat : ℝ) + 2) ^ 4 * (Real.log (Y + 4) + Real.log (R_nat : ℝ) + 6) ^ 6) := by
        nlinarith only [hR12_ge1, hprod_ge1]
      have h2 := mul_le_mul_of_nonneg_left hprod1 (by positivity : 0 ≤ (R_nat : ℝ) ^ ((1 / 2 : ℝ)))
      linarith only [h1, h2]
    rcases le_total p₁ p₂ with hle12 | hle21
    · -- p₁ ≤ p₂: p₁^u₁ = p₂^u₂ - 1^u₂!
      have hdvd : p₁ ^ u₁ ∣ p₂ ^ u₂ - 1 ^ u₂ := by rw [one_pow]; exact ⟨1, by omega⟩
      have hu2_Y : (u₂ : ℝ) ≤ 4 * Y := by
        have := exponent_le_two_mul_log hp₂.two_le (le_rfl : p₂ ^ u₂ ≤ c)
        linarith only [this, hY_pos]
      have h1 := hstep_lte p₁ p₂ u₁ u₂ hp₁ hp₂ hu₁ hu₂ (hmin_sq p₁ le_rfl hle12) hp₁_le_R hp₂_le_R hdvd hu2_Y
      -- c = p₁^u₁ + 1 ≤ 2 * p₁^u₁ ⇒ Y ≤ 1 + log(p₁^u₁)
      have hY_le : Y ≤ 1 + Real.log ((p₁ ^ u₁ : ℕ) : ℝ) := by
        have hc_le : (c : ℝ) ≤ 2 * ((p₁ ^ u₁ : ℕ) : ℝ) := by
          rw [← heq]; push_cast
          have : (1 : ℝ) ≤ (p₁ : ℝ) ^ u₁ := one_le_pow₀ (by exact_mod_cast hp₁.one_le)
          linarith only [this]
        have hl := Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) hc_le
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by exact_mod_cast (pow_pos hp₁.pos u₁).ne')] at hl
        have hl2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
        dsimp [Y]; linarith only [hl, hl2]
      linarith only [hY_le, h1, hP_lift]
    · -- p₂ ≤ p₁: p₂^u₂ ∣ p₁^(2*u₁) - 1^(2*u₁)!
      have hdvd : p₂ ^ u₂ ∣ p₁ ^ (2 * u₁) - 1 ^ (2 * u₁) := by
        rw [one_pow]
        have hpos1 : 1 ≤ p₁ ^ u₁ := pow_pos hp₁.pos u₁
        have hfac : p₁ ^ (2 * u₁) - 1 = (p₁ ^ u₁ + 1) * (p₁ ^ u₁ - 1) := by
          zify [hpos1, (show 1 ≤ p₁ ^ (2 * u₁) from pow_pos hp₁.pos _)]
          rw [mul_comm 2 u₁, pow_mul]; ring
        rw [hfac, heq]; exact dvd_mul_right _ _
      have h2u1_Y : ((2 * u₁ : ℕ) : ℝ) ≤ 4 * Y := by
        have := exponent_le_two_mul_log hp₁.two_le (by omega : p₁ ^ u₁ ≤ c)
        push_cast; linarith only [this]
      have h1 := hstep_lte p₂ p₁ u₂ (2 * u₁) hp₂ hp₁ hu₂ (by omega) (hmin_sq p₂ hle21 le_rfl)
        hp₂_le_R hp₁_le_R hdvd h2u1_Y
      dsimp only [Y, c] at h1 ⊢
      linarith only [h1, hP_lift]
  exact hboot (R_nat : ℝ) Y hR_ge2 hY_pos hineq

/-! ## 6. 정리 24.4: 무조건부 효과적 Pillai 지수 상계 (`effective_pillai_exponent_bound`) -/

/-- **정리 24.4 (무조건부 효과적 Pillai 지수 상계)**:
서로소 `q₁, q₂ ≥ 2`와 임의의 `k ≥ 1`에 대해 `q₁^b₁ = q₂^b₂ + k` (`1 ≤ b₁, b₂`)이면
`b₁, b₂` 모두 `(q₁, q₂, k)`에만 의존하는 명시적 상계로 유계이다! -/
theorem effective_pillai_exponent_bound {q₁ q₂ k : ℕ}
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hcop_q : q₁.Coprime q₂) (hk : 1 ≤ k) :
    ∃ M : ℝ, 0 < M ∧ ∀ b₁ b₂ : ℕ, 1 ≤ b₁ → 1 ≤ b₂ → q₁ ^ b₁ = q₂ ^ b₂ + k →
      (max b₁ b₂ : ℝ) ≤ M := by
  set R : ℝ := max (max (q₁ : ℝ) (q₂ : ℝ)) ((k : ℝ) + 2)
  have hR_ge2 : (2 : ℝ) ≤ R := by
    have : (2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
  rcases bootstrap_rpow_polylog (α := (1 : ℝ)) (C := (100000000000000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1) with ⟨K, hK_pos, hboot⟩
  refine ⟨2 * K * R ^ (2 : ℝ), by positivity, fun b₁ b₂ hb₁ hb₂ heq => ?_⟩
  set c : ℕ := q₁ ^ b₁
  set Y : ℝ := Real.log (c : ℝ)
  have hc_ge2 : 2 ≤ c := le_trans hq₁ (Nat.le_self_pow (by omega) q₁)
  have hY_pos : 0 < Y := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  set B : ℕ := max b₁ b₂
  have hB_le : (B : ℝ) ≤ 2 * Y := by
    have h1 : (b₁ : ℝ) ≤ 2 * Y := exponent_le_two_mul_log hq₁ le_rfl
    have h2 : (b₂ : ℝ) ≤ 2 * Y := exponent_le_two_mul_log hq₂ (by omega : q₂ ^ b₂ ≤ c)
    have : (B : ℝ) = max (b₁ : ℝ) (b₂ : ℝ) := by dsimp [B]; push_cast; rfl
    rw [this]; exact max_le h1 h2
  have hlt : q₂ ^ b₂ < q₁ ^ b₁ := by omega
  have harch := effective_pillai_distance_bound hq₁ hq₂ hcop_q
    (by omega) (by omega) (le_max_left _ _) (le_max_right _ _) hlt
  have hsub_k : q₁ ^ b₁ - q₂ ^ b₂ = k := by omega
  rw [hsub_k] at harch
  have hlogb_le : Real.log ((q₂ ^ b₂ : ℕ) : ℝ) ≤ Real.log (k : ℝ) + archTwoLogExpr q₁ q₂ B := by
    have hpos2 : (0 : ℝ) < ((q₂ ^ b₂ : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < q₂) b₂
    have h1 := Real.log_le_log (mul_pos hpos2 (Real.exp_pos _)) harch
    rw [Real.log_mul hpos2.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith only [h1]
  have hq₁_R : (q₁ : ℝ) ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hq₂_R : (q₂ : ℝ) ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_R : (k : ℝ) ≤ R := le_trans (by linarith) (le_max_right _ _)
  have harch_simple := archTwoLogExpr_le_polylog hq₁ hq₂ hR_ge2 hY_pos hq₁_R hq₂_R hB_le
  have hY_le_sum : Y ≤ 1 + Real.log (k : ℝ) + archTwoLogExpr q₁ q₂ B := by
    have hc_le : (c : ℝ) ≤ 2 * max ((q₂ ^ b₂ : ℕ) : ℝ) (k : ℝ) := by
      rw [heq]; push_cast
      linarith only [le_max_left ((q₂ : ℝ) ^ b₂) (k : ℝ), le_max_right ((q₂ : ℝ) ^ b₂) (k : ℝ)]
    have hpos_c : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hmax_pos : (0 : ℝ) < max ((q₂ ^ b₂ : ℕ) : ℝ) (k : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast hk) (le_max_right _ _)
    have hl := Real.log_le_log hpos_c hc_le
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hmax_pos.ne'] at hl
    have hl2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have harch_nn : 0 ≤ archTwoLogExpr q₁ q₂ B := by
      unfold archTwoLogExpr
      have h1 : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₁))
      have h2 : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₂))
      have h3 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
      have h4 : 0 ≤ Real.log (Real.log (q₁ : ℝ) + 2) := Real.log_nonneg (by linarith only [h1])
      have h5 : 0 ≤ Real.log (Real.log (q₂ : ℝ) + 2) := Real.log_nonneg (by linarith only [h2])
      positivity
    have hlog_max : Real.log (max ((q₂ ^ b₂ : ℕ) : ℝ) (k : ℝ)) ≤ Real.log (k : ℝ) + archTwoLogExpr q₁ q₂ B := by
      rcases le_total ((q₂ ^ b₂ : ℕ) : ℝ) (k : ℝ) with h | h
      · rw [max_eq_right h]; linarith only [harch_nn]
      · rw [max_eq_left h]; exact hlogb_le
    dsimp [Y]; linarith only [hl, hl2, hlog_max]
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log R := Real.log_le_log (by exact_mod_cast hk) hk_R
  set Plog : ℝ := (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith only [hR_ge2])
  have hlogY_nn : 0 ≤ Real.log (Y + 4) := Real.log_nonneg (by linarith only [hY_pos])
  have hPlog_ge : Real.log R + 2 ≤ Plog := by
    have hA1 : (1 : ℝ) ≤ Real.log R + 2 := by linarith only [hlogR_nn]
    have hA4 : Real.log R + 2 ≤ (Real.log R + 2) ^ 4 := by
      have h3 : (1 : ℝ) ≤ (Real.log R + 2) ^ 3 := one_le_pow₀ hA1
      have h4 : (Real.log R + 2) ^ 4 = (Real.log R + 2) * (Real.log R + 2) ^ 3 := by ring
      rw [h4]; nlinarith only [hA1, h3]
    have hB6 : (1 : ℝ) ≤ (Real.log (Y + 4) + Real.log R + 6) ^ 6 := one_le_pow₀ (by linarith only [hlogY_nn, hlogR_nn])
    dsimp [Plog]; nlinarith only [hA1, hA4, hB6]
  have hR_ge1 : (1 : ℝ) ≤ R := by linarith only [hR_ge2]
  have hPlog_nn : 0 ≤ Plog := by linarith only [hPlog_ge, hlogR_nn]
  have hineq : Y ≤ (100000000000000000000 : ℝ) * R ^ (1 : ℝ) * Plog := by
    rw [Real.rpow_one]
    have h1 : 1 + Real.log (k : ℝ) ≤ R * Plog := by
      have : 1 + Real.log (k : ℝ) ≤ Plog := by linarith only [hlogk_le, hPlog_ge]
      nlinarith only [this, hR_ge1, hPlog_nn]
    have h2 : archTwoLogExpr q₁ q₂ B ≤ (10000000000000000000 : ℝ) * R * Plog := by
      have := mul_le_mul_of_nonneg_right hR_ge1 (by positivity : 0 ≤ (10000000000000000000 : ℝ) * Plog)
      linarith only [harch_simple, this]
    have hrhs_nn : 0 ≤ R * Plog := by positivity
    linarith only [hY_le_sum, h1, h2, hrhs_nn]
  have hineq' : Y ≤ (100000000000000000000 : ℝ) * R ^ (1 : ℝ) *
      (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
    have hrew : (100000000000000000000 : ℝ) * R ^ (1 : ℝ) * Plog =
        (100000000000000000000 : ℝ) * R ^ (1 : ℝ) *
          (Real.log R + 2) ^ 4 * (Real.log (Y + 4) + Real.log R + 6) ^ 6 := by
      dsimp [Plog]; ring
    rwa [hrew] at hineq
  have hY_ub : Y ≤ K * R ^ (2 : ℝ) := by
    have h := hboot R Y hR_ge2 hY_pos hineq'
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rwa [h11] at h
  have hB_eq : (max (b₁ : ℝ) (b₂ : ℝ)) = (B : ℝ) := by dsimp [B]; rw [Nat.cast_max]
  rw [hB_eq]; linarith only [hB_le, hY_ub]

end AbcResearch
