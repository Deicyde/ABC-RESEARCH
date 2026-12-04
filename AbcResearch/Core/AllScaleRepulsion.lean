import AbcResearch.Pade.AllDegreePade
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# 모듈 15: 전 차수 미분 론스키안 및 전 스케일(All-Scale) 공유 코어 반발 정리 (`AllScaleRepulsion.lean`)

`PadeRepulsion.lean`(1차)과 `PadeDegree2.lean`(2차)의 유한 반경 천장을 완전히 부수고,
**모든 차수 `r ∈ ℕ`, 모든 지수 `n ≥ 2`, 그리고 유계 없는 모든 스케일 `v₂ → ∞`** 에 걸쳐 작동하는
효과적 전-스케일 공유 코어 반발 정리(Effective All-Scale Shared-Core Repulsion)를
적분이나 복소해석 없이 순수 대수 미분 론스키안 + 평균값 정리만으로 완전 형식화한다.

## 핵심 돌파구
1. **전 차수 미분-이동 항등식 (`padeHat_deriv_identity`, `padeP_deriv_identity`)**:
   모든 `β ∈ ℚ`, `r ∈ ℕ`에 대해
   `X * (1 - X) * P_r'(β; X) = -(2r + 1) * (P_{r+1}(β; X) - P_r(β; X)) - ((3r + 1 + β) / 2) * X * P_r(β; X)`.
2. **전 차수 미분 론스키안 정확 항등식 (`pade_diff_wronskian_all_deg`)**:
   `(1 - X) * (P_r' * Q_r - P_r * Q_r') + α * P_r * Q_r = (2r + 1) * κ_r(α) * X^(2r)`.
3. **전 차수 평균값 오차 상계 (`pade_approx_error_all_deg`)**:
   `f_r(t) = P_r(t) / (Q_r(t) * (1 - t)^α)`의 도함수가 정확히
   `((2r + 1) * κ_r(α) * t^(2r)) / ((1 - t)^(1 + α) * Q_r(t)^2) > 0`임을 이용하여
   평균값 정리 한 번으로 모든 `r ∈ ℕ`, `0 < z ≤ 1/2`에 대해
   `0 < P_r(z) - (1 - z)^α * Q_r(z) ≤ (2r + 1) * κ_r(α) * z^(2r + 1) / (1 - z)^(2r + 1)`.
4. **전 차수 공유 코어 마스터 반발 부등식 (`all_deg_shared_core_master`)**:
   임의의 공유 코어 `n`-제곱 삼중쌍 쌍 `(a₁, U v₁^n, W w₁^n)`, `(a₂, U v₂^n, W w₂^n)`과
   임의의 차수 `r ∈ ℕ`에 대해 `d ∈ {r, r + 1}`이 존재하여
   `1 ≤ 2 * (2d + 1) * (4 n^2 / 3)^d * a₁^(2d+1) * w₁ * v₂ / c₁^(d+1) + (4 n^2)^d * c₁^d * w₁ * a₂ / (n U v₂^(n-1))`.
5. **전 스케일 무한 반경 멱법칙 반발 정리 (`all_scale_shared_core_power_repulsion`)**:
   `ρ := 3 c₁ / (8 n^2 a₁^2) > 1`이고 `4 n^2 c₁ ≤ ρ^θ`이면,
   **유한 반경 제한 없이 모든 `v₂ ≥ 1` (`v₂ → ∞`)** 에 대해
   `a₂ ≥ C(a₁, c₁, U, W, n, θ) * v₂^(n - 1 - θ)` (단 `θ < n - 1`이면 `v₂ → ∞`에 따라 `a₂`가 멱법칙으로 무한 발산!).
-/

open Nat Finset Polynomial

namespace AbcResearch

/-! ## 1. 전 차수 미분-이동 항등식 및 미분 론스키안 -/

private lemma choose_two_mul_step_q (r : ℕ) :
    ((r : ℚ) + 1) * ((2 * (r + 1)).choose (r + 1) : ℚ) =
      2 * (2 * (r : ℚ) + 1) * ((2 * r).choose r : ℚ) := by
  have hnat : (r + 1) * (2 * (r + 1)).choose (r + 1) = 2 * (2 * r + 1) * (2 * r).choose r := by
    have hf1 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * (r + 1) by omega)
    have hf2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
    have hsub1 : 2 * (r + 1) - (r + 1) = r + 1 := by omega
    have hsub2 : 2 * r - r = r := by omega
    rw [hsub1] at hf1; rw [hsub2] at hf2
    have hfac : (2 * (r + 1)).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
      have : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; ring
    have hfac_r : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
    have hmul : ((r + 1) * (2 * (r + 1)).choose (r + 1)) * ((r + 1) * r.factorial * r.factorial) =
        (2 * (2 * r + 1) * (2 * r).choose r) * ((r + 1) * r.factorial * r.factorial) := by
      calc
        ((r + 1) * (2 * (r + 1)).choose (r + 1)) * ((r + 1) * r.factorial * r.factorial)
            = (2 * (r + 1)).choose (r + 1) * ((r + 1) * r.factorial) * ((r + 1) * r.factorial) := by ring
        _ = (2 * (r + 1)).choose (r + 1) * (r + 1).factorial * (r + 1).factorial := by rw [← hfac_r]
        _ = (2 * (r + 1)).factorial := hf1
        _ = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := hfac
        _ = (2 * r + 2) * (2 * r + 1) * ((2 * r).choose r * r.factorial * r.factorial) := by rw [← hf2]
        _ = (2 * (2 * r + 1) * (2 * r).choose r) * ((r + 1) * r.factorial * r.factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos r) (Nat.factorial_pos r)) (Nat.factorial_pos r)) hmul
  exact_mod_cast hnat

/-- **정리 15.1A (`padeHat`의 정확한 1계 미분-이동 항등식)**:
모든 `β ∈ ℚ`, `r ∈ ℕ`에 대해
`2 * X * (1 - X) * (padeHat β r)' = -(r + 1) * padeHat β (r + 1) + 2*(2r + 1) * padeHat β r - (3r + 1 + β) * X * padeHat β r`. -/
theorem padeHat_deriv_identity (β : ℚ) (r : ℕ) :
    Polynomial.C (2 : ℚ) * Polynomial.X * (1 - Polynomial.X) * (padeHat β r).derivative =
      -Polynomial.C ((r : ℚ) + 1) * padeHat β (r + 1) +
      Polynomial.C (2 * (2 * (r : ℚ) + 1)) * padeHat β r -
      Polynomial.C (3 * (r : ℚ) + 1 + β) * Polynomial.X * padeHat β r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- r = 0 직접 계산
    have h0 : padeHat β 0 = 1 := by
      ext k; rw [padeHat_coeff_eq]
      rcases k with _ | k <;> simp [genBinom, Polynomial.coeff_one]
    have h1 : padeHat β 1 = Polynomial.C 2 - Polynomial.C (1 + β) * Polynomial.X := by
      ext k; rw [padeHat_coeff_eq]
      rcases k with _ | _ | k
      · simp [genBinom]
      · simp [genBinom]
      · have hnot : ¬ (k + 2 ≤ 1) := by omega
        rw [if_neg hnot]
        simp [Polynomial.coeff_X, Polynomial.coeff_one]
    rw [h0, h1, Polynomial.derivative_one]
    simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, mul_one, Polynomial.C_1]
    ring
  · ext k
    -- 양변 X^k 계수 전개
    have hlhs : (Polynomial.C (2 : ℚ) * Polynomial.X * (1 - Polynomial.X) *
        (padeHat β r).derivative).coeff k =
        if k = 0 then 0
        else 2 * (k : ℚ) * (padeHat β r).coeff k -
          2 * ((k - 1 : ℕ) : ℚ) * (padeHat β r).coeff (k - 1) := by
      have hrew : Polynomial.C (2 : ℚ) * Polynomial.X * (1 - Polynomial.X) *
          (padeHat β r).derivative =
          Polynomial.C (2 : ℚ) * (Polynomial.X * (padeHat β r).derivative -
            Polynomial.X ^ 2 * (padeHat β r).derivative) := by ring
      rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_sub]
      rcases k with _ | m
      · simp [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul']
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
          Nat.add_sub_cancel, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        rcases m with _ | m'
        · simp [Polynomial.coeff_X_pow_mul']
        · have h2le : 2 ≤ m' + 2 := by omega
          rw [Polynomial.coeff_X_pow_mul', if_pos h2le, show m' + 2 - 2 = m' by omega,
            Polynomial.coeff_derivative]
          push_cast; ring
    have hrhs : (-Polynomial.C ((r : ℚ) + 1) * padeHat β (r + 1) +
        Polynomial.C (2 * (2 * (r : ℚ) + 1)) * padeHat β r -
        Polynomial.C (3 * (r : ℚ) + 1 + β) * Polynomial.X * padeHat β r).coeff k =
        -((r : ℚ) + 1) * (padeHat β (r + 1)).coeff k +
        2 * (2 * (r : ℚ) + 1) * (padeHat β r).coeff k -
        (3 * (r : ℚ) + 1 + β) * (if k = 0 then 0 else (padeHat β r).coeff (k - 1)) := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, neg_mul, Polynomial.coeff_neg,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        mul_assoc (Polynomial.C (3 * (r : ℚ) + 1 + β)), Polynomial.coeff_C_mul]
      rcases k with _ | m
      · simp [Polynomial.coeff_X_mul]; ring
      · simp [Polynomial.coeff_X_mul]; ring
    rw [hlhs, hrhs]
    rcases k with _ | m
    · -- k = 0
      simp only [ite_true, mul_zero, sub_zero, padeHat_coeff_eq, Nat.zero_le, Nat.sub_zero,
        genBinom, Finset.range_zero, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one,
        div_one, pow_zero, mul_one]
      linear_combination choose_two_mul_step_q r
    · -- k = m + 1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      by_cases hmr : m ≤ r
      · -- 주 영역: 0 ≤ m ≤ r (즉 1 ≤ k ≤ r + 1)
        have h2r_m_pos : (0 : ℚ) < 2 * (r : ℚ) - (m : ℚ) := by
          have : (m : ℚ) ≤ (r : ℚ) := Nat.cast_le.mpr hmr
          have : (1 : ℚ) ≤ (r : ℚ) := Nat.cast_le.mpr hr
          linarith
        have hden_ne : ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) ≠ 0 :=
          mul_ne_zero (by positivity) h2r_m_pos.ne'
        apply mul_left_cancel₀ hden_ne
        set C₀ : ℚ := ((2 * r - m).choose r : ℚ)
        set G₀ : ℚ := genBinom ((r : ℚ) + β) m
        set sgn : ℚ := (-1 : ℚ) ^ m
        have hpow1 : (-1 : ℚ) ^ (m + 1) = -sgn := by dsimp [sgn]; rw [pow_succ]; ring
        -- 계수 관계식 4개
        have hg1 : ((m : ℚ) + 1) * genBinom ((r : ℚ) + β) (m + 1) =
            ((r : ℚ) + β - (m : ℚ)) * G₀ := genBinom_mul_succ ((r : ℚ) + β) m
        have hg2 : ((m : ℚ) + 1) * genBinom (((r + 1 : ℕ) : ℚ) + β) (m + 1) =
            ((r : ℚ) + 1 + β) * G₀ := by
          have hadd : (((r + 1 : ℕ) : ℚ) + β) = ((r : ℚ) + β) + 1 := by push_cast; ring
          rw [hadd, genBinom_succ_left]
          linear_combination genBinom_mul_succ ((r : ℚ) + β) m
        have hB1 : ((r : ℚ) + 1) * ((2 * (r + 1) - (m + 1)).choose (r + 1) : ℚ) =
            (2 * (r : ℚ) + 1 - (m : ℚ)) * C₀ := by
          have hnat : (r + 1) * (2 * r - m + 1).choose (r + 1) = (2 * r - m + 1) * (2 * r - m).choose r := by
            have := Nat.add_one_mul_choose_eq (2 * r - m) r
            linarith
          have heq : 2 * (r + 1) - (m + 1) = 2 * r - m + 1 := by omega
          have hsub : ((2 * r - m : ℕ) : ℚ) = 2 * (r : ℚ) - (m : ℚ) := by
            rw [Nat.cast_sub (by omega : m ≤ 2 * r)]; push_cast; ring
          rw [heq]
          have hq : ((r + 1 : ℕ) : ℚ) * ((2 * r - m + 1).choose (r + 1) : ℚ) =
              ((2 * r - m + 1 : ℕ) : ℚ) * ((2 * r - m).choose r : ℚ) := by exact_mod_cast hnat
          push_cast at hq
          rw [hsub] at hq
          dsimp [C₀]; linarith
        have hB2 : (2 * (r : ℚ) - (m : ℚ)) * ((2 * r - (m + 1)).choose r : ℚ) =
            ((r : ℚ) - (m : ℚ)) * C₀ := by
          have hnat : (2 * r - m) * (2 * r - (m + 1)).choose r = (r - m) * (2 * r - m).choose r := by
            have h1 := Nat.choose_succ_right_eq (2 * r - m) r
            -- Use (n) * C(n-1, r) = (n - r) * C(n, r) for n = 2*r - m ≥ 1!
            have hn_eq : 2 * r - m = (2 * r - (m + 1)) + 1 := by omega
            have hsym1 := Nat.add_one_mul_choose_eq (2 * r - (m + 1)) (r - m - 1)
            -- Even simpler: direct factorial identity!
            by_cases hmeq : m = r
            · subst hmeq
              have h0 : (2 * m - (m + 1)).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
              simp [h0]
            · have hlt : m < r := by omega
              have hle1 : r ≤ 2 * r - (m + 1) := by omega
              have hle2 : r ≤ 2 * r - m := by omega
              have hf1 := Nat.choose_mul_factorial_mul_factorial hle1
              have hf2 := Nat.choose_mul_factorial_mul_factorial hle2
              have hs1 : 2 * r - (m + 1) - r = r - m - 1 := by omega
              have hs2 : 2 * r - m - r = r - m := by omega
              rw [hs1] at hf1; rw [hs2] at hf2
              have hfac_n : (2 * r - m).factorial = (2 * r - m) * (2 * r - (m + 1)).factorial := by
                have h := Nat.factorial_succ (2 * r - (m + 1))
                rwa [← hn_eq] at h
              have hfac_d : (r - m).factorial = (r - m) * (r - m - 1).factorial := by
                have hd_eq : r - m = (r - m - 1) + 1 := by omega
                have h := Nat.factorial_succ (r - m - 1)
                rwa [← hd_eq] at h
              have hmul : ((2 * r - m) * (2 * r - (m + 1)).choose r) * (r.factorial * (r - m - 1).factorial) =
                  ((r - m) * (2 * r - m).choose r) * (r.factorial * (r - m - 1).factorial) := by
                calc
                  ((2 * r - m) * (2 * r - (m + 1)).choose r) * (r.factorial * (r - m - 1).factorial)
                      = (2 * r - m) * ((2 * r - (m + 1)).choose r * r.factorial * (r - m - 1).factorial) := by ring
                  _ = (2 * r - m) * (2 * r - (m + 1)).factorial := by rw [hf1]
                  _ = (2 * r - m).factorial := hfac_n.symm
                  _ = (2 * r - m).choose r * r.factorial * (r - m).factorial := hf2.symm
                  _ = (2 * r - m).choose r * r.factorial * ((r - m) * (r - m - 1).factorial) := by rw [hfac_d]
                  _ = ((r - m) * (2 * r - m).choose r) * (r.factorial * (r - m - 1).factorial) := by ring
              exact Nat.eq_of_mul_eq_mul_right
                (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (r - m - 1))) hmul
          have hsub1 : ((2 * r - m : ℕ) : ℚ) = 2 * (r : ℚ) - (m : ℚ) := by
            rw [Nat.cast_sub (by omega : m ≤ 2 * r)]; push_cast; ring
          have hsub2 : ((r - m : ℕ) : ℚ) = (r : ℚ) - (m : ℚ) := Nat.cast_sub hmr
          have hq : ((2 * r - m : ℕ) : ℚ) * ((2 * r - (m + 1)).choose r : ℚ) =
              ((r - m : ℕ) : ℚ) * ((2 * r - m).choose r : ℚ) := by exact_mod_cast hnat
          rw [hsub1, hsub2] at hq
          exact hq
        -- padeHat 계수 전개 및 m = r 통합
        simp only [padeHat_coeff_eq, show m + 1 ≤ r + 1 by omega, hmr, ite_true]
        have hmid_val : (if m + 1 ≤ r then
            ((2 * r - (m + 1)).choose r : ℚ) * genBinom ((r : ℚ) + β) (m + 1) * (-1 : ℚ) ^ (m + 1)
          else 0) =
            ((2 * r - (m + 1)).choose r : ℚ) * genBinom ((r : ℚ) + β) (m + 1) * (-1 : ℚ) ^ (m + 1) := by
          split_ifs with h
          · rfl
          · have hmeq : m = r := by omega
            subst hmeq
            have h0 : (2 * m - (m + 1)).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [h0]
        rw [hmid_val, hpow1]
        -- 각 항을 C₀ * G₀ * sgn 의 다항식으로 정리
        have hP_m1 : ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
            (((2 * r - (m + 1)).choose r : ℚ) * genBinom ((r : ℚ) + β) (m + 1) * -sgn) =
            -((r : ℚ) - (m : ℚ)) * ((r : ℚ) + β - (m : ℚ)) * C₀ * G₀ * sgn := by
          have hstep : ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
              (((2 * r - (m + 1)).choose r : ℚ) * genBinom ((r : ℚ) + β) (m + 1) * -sgn) =
              -((2 * (r : ℚ) - (m : ℚ)) * ((2 * r - (m + 1)).choose r : ℚ)) *
              (((m : ℚ) + 1) * genBinom ((r : ℚ) + β) (m + 1)) * sgn := by ring
          rw [hstep, hB2, hg1]; ring
        have hP_next : ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
            (((r : ℚ) + 1) * (((2 * (r + 1) - (m + 1)).choose (r + 1) : ℚ) *
              genBinom (((r + 1 : ℕ) : ℚ) + β) (m + 1) * -sgn)) =
            -(2 * (r : ℚ) - (m : ℚ)) * (2 * (r : ℚ) + 1 - (m : ℚ)) *
              ((r : ℚ) + 1 + β) * C₀ * G₀ * sgn := by
          have hstep : ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
              (((r : ℚ) + 1) * (((2 * (r + 1) - (m + 1)).choose (r + 1) : ℚ) *
                genBinom (((r + 1 : ℕ) : ℚ) + β) (m + 1) * -sgn)) =
              -(2 * (r : ℚ) - (m : ℚ)) *
              (((r : ℚ) + 1) * ((2 * (r + 1) - (m + 1)).choose (r + 1) : ℚ)) *
              (((m : ℚ) + 1) * genBinom (((r + 1 : ℕ) : ℚ) + β) (m + 1)) * sgn := by ring
          rw [hstep, hB1, hg2]; ring
        have hLHS_exp : ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
            (2 * ((m + 1 : ℕ) : ℚ) *
              (((2 * r - (m + 1)).choose r : ℚ) * genBinom ((r : ℚ) + β) (m + 1) * -sgn) -
              2 * (m : ℚ) * (C₀ * G₀ * sgn)) =
            2 * ((m : ℚ) + 1) *
              (((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
                (((2 * r - (m + 1)).choose r : ℚ) * genBinom ((r : ℚ) + β) (m + 1) * -sgn)) -
            2 * (m : ℚ) * ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) * C₀ * G₀ * sgn := by
          push_cast; ring
        have hRHS_exp : ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
            (-((r : ℚ) + 1) *
              (((2 * (r + 1) - (m + 1)).choose (r + 1) : ℚ) *
                genBinom (((r + 1 : ℕ) : ℚ) + β) (m + 1) * -sgn) +
              2 * (2 * (r : ℚ) + 1) *
                (((2 * r - (m + 1)).choose r : ℚ) * genBinom ((r : ℚ) + β) (m + 1) * -sgn) -
              (3 * (r : ℚ) + 1 + β) * (C₀ * G₀ * sgn)) =
            -(((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
              (((r : ℚ) + 1) * (((2 * (r + 1) - (m + 1)).choose (r + 1) : ℚ) *
                genBinom (((r + 1 : ℕ) : ℚ) + β) (m + 1) * -sgn))) +
            2 * (2 * (r : ℚ) + 1) *
              (((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
                (((2 * r - (m + 1)).choose r : ℚ) * genBinom ((r : ℚ) + β) (m + 1) * -sgn)) -
            (3 * (r : ℚ) + 1 + β) * ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) * C₀ * G₀ * sgn := by
          ring
        change ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
            (2 * ((m + 1 : ℕ) : ℚ) *
              (((2 * r - (m + 1)).choose r : ℚ) * genBinom ((r : ℚ) + β) (m + 1) * -sgn) -
              2 * (m : ℚ) * (C₀ * G₀ * sgn)) =
          ((m : ℚ) + 1) * (2 * (r : ℚ) - (m : ℚ)) *
            (-((r : ℚ) + 1) *
              (((2 * (r + 1) - (m + 1)).choose (r + 1) : ℚ) *
                genBinom (((r + 1 : ℕ) : ℚ) + β) (m + 1) * -sgn) +
              2 * (2 * (r : ℚ) + 1) *
                (((2 * r - (m + 1)).choose r : ℚ) * genBinom ((r : ℚ) + β) (m + 1) * -sgn) -
              (3 * (r : ℚ) + 1 + β) * (C₀ * G₀ * sgn))
        rw [hLHS_exp, hRHS_exp, hP_m1, hP_next]
        ring
      · -- m > r: 모든 항이 0!
        have h1 : ¬ (m + 1 ≤ r + 1) := by omega
        have h2 : ¬ (m + 1 ≤ r) := by omega
        simp [padeHat_coeff_eq, h1, h2, hmr]

/-- **정리 15.1B (`padeP`의 1계 미분-이동 항등식)**:
`X * (1 - X) * P_r'(β; X) = -(2r + 1) * (P_{r+1} - P_r) - ((3r + 1 + β)/2) * X * P_r`. -/
theorem padeP_deriv_identity (β : ℚ) (r : ℕ) :
    Polynomial.X * (1 - Polynomial.X) * (padeP β r).derivative =
      -Polynomial.C (2 * (r : ℚ) + 1) * (padeP β (r + 1) - padeP β r) -
      Polynomial.C ((3 * (r : ℚ) + 1 + β) / 2) * Polynomial.X * padeP β r := by
  have hch_pos : (0 : ℚ) < ((2 * r).choose r : ℚ) := by
    exact_mod_cast Nat.choose_pos (show r ≤ 2 * r by omega)
  have h2c_ne : Polynomial.C (2 * ((2 * r).choose r : ℚ)) ≠ (0 : Polynomial ℚ) :=
    Polynomial.C_ne_zero.mpr (mul_ne_zero (by norm_num) hch_pos.ne')
  apply mul_left_cancel₀ h2c_ne
  have hid := padeHat_deriv_identity β r
  rw [padeHat_eq_choose_mul_padeP, padeHat_eq_choose_mul_padeP, Polynomial.derivative_C_mul] at hid
  have hstep := choose_two_mul_step_q r
  have hL : Polynomial.C (2 * ((2 * r).choose r : ℚ)) *
      (Polynomial.X * (1 - Polynomial.X) * (padeP β r).derivative) =
      Polynomial.C (2 : ℚ) * Polynomial.X * (1 - Polynomial.X) *
        (Polynomial.C ((2 * r).choose r : ℚ) * (padeP β r).derivative) := by
    simp only [Polynomial.C_mul]; ring
  rw [hL, hid]
  have hR1 : -Polynomial.C ((r : ℚ) + 1) *
      (Polynomial.C ((2 * (r + 1)).choose (r + 1) : ℚ) * padeP β (r + 1)) =
      -Polynomial.C (2 * (2 * (r : ℚ) + 1) * ((2 * r).choose r : ℚ)) * padeP β (r + 1) := by
    rw [← mul_assoc, neg_mul, ← Polynomial.C_mul, hstep, neg_mul]
  rw [hR1]
  have h2half : Polynomial.C (2 * ((2 * r).choose r : ℚ)) *
      Polynomial.C ((3 * (r : ℚ) + 1 + β) / 2) =
      Polynomial.C ((3 * (r : ℚ) + 1 + β) * ((2 * r).choose r : ℚ)) := by
    rw [← Polynomial.C_mul]; congr 1; ring
  have hRHS_rew :
      Polynomial.C (2 * ((2 * r).choose r : ℚ)) *
        (-Polynomial.C (2 * (r : ℚ) + 1) * (padeP β (r + 1) - padeP β r) -
          Polynomial.C ((3 * (r : ℚ) + 1 + β) / 2) * Polynomial.X * padeP β r) =
      -Polynomial.C (2 * ((2 * r).choose r : ℚ)) * Polynomial.C (2 * (r : ℚ) + 1) *
          (padeP β (r + 1) - padeP β r) -
        (Polynomial.C (2 * ((2 * r).choose r : ℚ)) *
          Polynomial.C ((3 * (r : ℚ) + 1 + β) / 2)) * Polynomial.X * padeP β r := by ring
  rw [hRHS_rew, h2half]
  simp only [Polynomial.C_mul]
  ring

/-- **정리 15.2 (전 차수 `r ∈ ℕ` 파데 미분 론스키안 정확 항등식)**:
모든 `α ∈ ℚ`, `r ∈ ℕ`에 대해
`(1 - X) * (P_r' * Q_r - P_r * Q_r') + α * P_r * Q_r = (2r + 1) * κ_r(α) * X^(2r)`! -/
theorem pade_diff_wronskian_all_deg (α : ℚ) (r : ℕ) :
    (1 - Polynomial.X) * ((padeP α r).derivative * padeQ α r -
        padeP α r * (padeQ α r).derivative) +
      Polynomial.C α * padeP α r * padeQ α r =
      Polynomial.C ((2 * (r : ℚ) + 1) * padeKappa α r) * Polynomial.X ^ (2 * r) := by
  have hX_ne : (Polynomial.X : Polynomial ℚ) ≠ 0 := Polynomial.X_ne_zero
  apply mul_left_cancel₀ hX_ne
  have hP := padeP_deriv_identity α r
  have hQ : Polynomial.X * (1 - Polynomial.X) * (padeQ α r).derivative =
      -Polynomial.C (2 * (r : ℚ) + 1) * (padeQ α (r + 1) - padeQ α r) -
      Polynomial.C ((3 * (r : ℚ) + 1 - α) / 2) * Polynomial.X * padeQ α r := by
    have h := padeP_deriv_identity (-α) r
    rw [← padeQ_eq_padeP_neg, ← padeQ_eq_padeP_neg] at h
    convert h using 3; ring
  have hW := pade_wronskian_all_deg α r
  have hL : Polynomial.X * ((1 - Polynomial.X) *
      ((padeP α r).derivative * padeQ α r - padeP α r * (padeQ α r).derivative) +
        Polynomial.C α * padeP α r * padeQ α r) =
      (Polynomial.X * (1 - Polynomial.X) * (padeP α r).derivative) * padeQ α r -
      padeP α r * (Polynomial.X * (1 - Polynomial.X) * (padeQ α r).derivative) +
      Polynomial.C α * Polynomial.X * padeP α r * padeQ α r := by ring
  rw [hL, hP, hQ]
  have hdiff : Polynomial.C ((3 * (r : ℚ) + 1 - α) / 2) - Polynomial.C ((3 * (r : ℚ) + 1 + α) / 2) +
      Polynomial.C α = 0 := by
    rw [← map_sub, ← map_add]
    have : (3 * (r : ℚ) + 1 - α) / 2 - (3 * (r : ℚ) + 1 + α) / 2 + α = 0 := by ring
    rw [this, map_zero]
  have hcomb :
      (-Polynomial.C (2 * (r : ℚ) + 1) * (padeP α (r + 1) - padeP α r) -
          Polynomial.C ((3 * (r : ℚ) + 1 + α) / 2) * Polynomial.X * padeP α r) * padeQ α r -
        padeP α r * (-Polynomial.C (2 * (r : ℚ) + 1) * (padeQ α (r + 1) - padeQ α r) -
          Polynomial.C ((3 * (r : ℚ) + 1 - α) / 2) * Polynomial.X * padeQ α r) +
        Polynomial.C α * Polynomial.X * padeP α r * padeQ α r =
      Polynomial.C (2 * (r : ℚ) + 1) *
        (padeP α r * padeQ α (r + 1) - padeP α (r + 1) * padeQ α r) +
      (Polynomial.C ((3 * (r : ℚ) + 1 - α) / 2) - Polynomial.C ((3 * (r : ℚ) + 1 + α) / 2) +
          Polynomial.C α) * Polynomial.X * padeP α r * padeQ α r := by ring
  rw [hcomb, hdiff, zero_mul, zero_mul, zero_mul, add_zero, hW]
  rw [Polynomial.C_mul, pow_succ]
  ring

/-! ## 2. 실수 구간 `[0, 1/2]`에서의 전 차수 `Q_r` 하계/상계 및 `κ_r` 기하 감쇠 -/

lemma padeRecCoeff_le {α : ℚ} (hα0 : 0 < α) (r : ℕ) :
    padeRecCoeff α (r + 1) ≤ 1 / 12 := by
  unfold padeRecCoeff
  have hr1 : (1 : ℚ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
  have hden : (0 : ℚ) < 4 * (2 * ((r + 1 : ℕ) : ℚ) - 1) * (2 * ((r + 1 : ℕ) : ℚ) + 1) := by
    nlinarith
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 12)]
  nlinarith

lemma padeKappa_le {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    padeKappa α r ≤ α / 12 ^ r := by
  induction r with
  | zero => simp [padeKappa]
  | succ k ih =>
    unfold padeKappa
    have h1 := padeRecCoeff_le hα0 k
    have h2 : 0 ≤ padeKappa α k := (padeKappa_pos hα0 hα1 k).le
    have hmul : padeRecCoeff α (k + 1) * padeKappa α k ≤ (1 / 12) * (α / 12 ^ k) :=
      mul_le_mul h1 ih h2 (by norm_num)
    calc
      padeRecCoeff α (k + 1) * padeKappa α k ≤ (1 / 12) * (α / 12 ^ k) := hmul
      _ = α / 12 ^ (k + 1) := by rw [pow_succ]; ring

/-- 실수에서의 파데 다항식 평가 `Q_r(α; t)`의 하계 `(1 - t)^r` 및 단계 부등식 (`0 ≤ t ≤ 1/2`). -/
theorem padeQ_real_bounds {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∀ r : ℕ,
      (1 - t) ^ r ≤ ((padeQ α r).map (Rat.castHom ℝ)).eval t ∧
      ((padeQ α (r + 1)).map (Rat.castHom ℝ)).eval t ≥
        (1 - t) * ((padeQ α r).map (Rat.castHom ℝ)).eval t := by
  have hα0R : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
  have hα1R : (α : ℝ) < 1 := by exact_mod_cast hα1
  intro r
  induction r with
  | zero =>
    have hQ0 : ((padeQ α 0).map (Rat.castHom ℝ)).eval t = 1 := by simp [padeQ]
    have hQ1 : ((padeQ α 1).map (Rat.castHom ℝ)).eval t = 1 - ((1 - (α : ℝ)) / 2) * t := by
      simp [padeQ]
    rw [hQ0, hQ1, pow_zero]
    exact ⟨le_rfl, by nlinarith⟩
  | succ k ih =>
    rcases ih with ⟨hlow, hstep⟩
    have hQ_pos : 0 < ((padeQ α k).map (Rat.castHom ℝ)).eval t :=
      lt_of_lt_of_le (pow_pos (by linarith) k) hlow
    have hQ1_low : (1 - t) ^ (k + 1) ≤ ((padeQ α (k + 1)).map (Rat.castHom ℝ)).eval t := by
      rw [_root_.pow_succ']
      calc
        (1 - t) * (1 - t) ^ k ≤ (1 - t) * ((padeQ α k).map (Rat.castHom ℝ)).eval t :=
          mul_le_mul_of_nonneg_left hlow (by linarith)
        _ ≤ ((padeQ α (k + 1)).map (Rat.castHom ℝ)).eval t := hstep
    have hQ1_pos : 0 < ((padeQ α (k + 1)).map (Rat.castHom ℝ)).eval t :=
      lt_of_lt_of_le (pow_pos (by linarith) (k + 1)) hQ1_low
    have hrec_eval : ((padeQ α (k + 2)).map (Rat.castHom ℝ)).eval t =
        (1 - t / 2) * ((padeQ α (k + 1)).map (Rat.castHom ℝ)).eval t -
        (padeRecCoeff α (k + 1) : ℝ) * t ^ 2 * ((padeQ α k).map (Rat.castHom ℝ)).eval t := by
      change (((1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) * padeQ α (k + 1) -
          Polynomial.C (padeRecCoeff α (k + 1)) * Polynomial.X ^ 2 * padeQ α k).map
            (Rat.castHom ℝ)).eval t = _
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_pow, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
        eq_ratCast]
      push_cast; ring
    have hc_le : (padeRecCoeff α (k + 1) : ℝ) ≤ (1 / 12 : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).mpr (padeRecCoeff_le hα0 k)
    refine ⟨hQ1_low, ?_⟩
    rw [hrec_eval]
    have hmul_step : (1 - t) * ((1 - t / 2) * ((padeQ α (k + 1)).map (Rat.castHom ℝ)).eval t -
        (padeRecCoeff α (k + 1) : ℝ) * t ^ 2 * ((padeQ α k).map (Rat.castHom ℝ)).eval t) ≥
        (1 - t) * ((1 - t) * ((padeQ α (k + 1)).map (Rat.castHom ℝ)).eval t) := by
      have h1 : (padeRecCoeff α (k + 1) : ℝ) * t ^ 2 * ((1 - t) * ((padeQ α k).map (Rat.castHom ℝ)).eval t) ≤
          (1 / 12) * t ^ 2 * ((padeQ α (k + 1)).map (Rat.castHom ℝ)).eval t := by
        have ha : (padeRecCoeff α (k + 1) : ℝ) * t ^ 2 ≤ (1 / 12) * t ^ 2 :=
          mul_le_mul_of_nonneg_right hc_le (sq_nonneg t)
        have hc0 : 0 ≤ (1 - t) * ((padeQ α k).map (Rat.castHom ℝ)).eval t :=
          mul_nonneg (by linarith) hQ_pos.le
        exact mul_le_mul ha hstep hc0 (by positivity)
      have hquad : (1 - t) * (1 - t) ≤ (1 - t) * (1 - t / 2) - (1 / 12) * t ^ 2 := by nlinarith
      have hq := mul_le_mul_of_nonneg_right hquad hQ1_pos.le
      linarith
    exact le_of_mul_le_mul_left hmul_step (by linarith)

/-- 깔끔한 `Q_r(α; t) ≤ 1` 상계 (모든 `r ∈ ℕ`, `0 ≤ t ≤ 1/2`). -/
theorem padeQ_real_le_one {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∀ r : ℕ, ((padeQ α r).map (Rat.castHom ℝ)).eval t ≤ 1 := by
  have hα0R : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
  have hα1R : (α : ℝ) < 1 := by exact_mod_cast hα1
  intro r
  induction r using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [padeQ]
    · simp [padeQ]; nlinarith
    · have hrec_eval : ((padeQ α (k + 2)).map (Rat.castHom ℝ)).eval t =
          (1 - t / 2) * ((padeQ α (k + 1)).map (Rat.castHom ℝ)).eval t -
          (padeRecCoeff α (k + 1) : ℝ) * t ^ 2 * ((padeQ α k).map (Rat.castHom ℝ)).eval t := by
        change (((1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) * padeQ α (k + 1) -
            Polynomial.C (padeRecCoeff α (k + 1)) * Polynomial.X ^ 2 * padeQ α k).map
              (Rat.castHom ℝ)).eval t = _
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_C,
          Polynomial.map_X, Polynomial.map_pow, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
          eq_ratCast]
        push_cast; ring
      rw [hrec_eval]
      have h1 : ((padeQ α (k + 1)).map (Rat.castHom ℝ)).eval t ≤ 1 := ih (k + 1) (by omega)
      have h0 : 0 ≤ ((padeQ α k).map (Rat.castHom ℝ)).eval t :=
        le_trans (pow_nonneg (by linarith) k) (padeQ_real_bounds hα0 hα1 ht0 ht1 k).1
      have hc : (0 : ℝ) ≤ (padeRecCoeff α (k + 1) : ℝ) := by
        exact_mod_cast (padeRecCoeff_pos hα0 hα1 k).le
      have hsub : 0 ≤ (padeRecCoeff α (k + 1) : ℝ) * t ^ 2 *
          ((padeQ α k).map (Rat.castHom ℝ)).eval t := by positivity
      nlinarith

/-! ## 3. 전 차수 평균값 파데 근사 오차 정리 -/

/-- **정리 15.3 (전 차수 `r ∈ ℕ` 파데 근사 오차 상계 — 평균값 정리 증명)**:
`0 < α < 1`, `0 < z ≤ 1/2`, 모든 `r ∈ ℕ`에 대해
`0 < P_r(α; z) - (1 - z)^α * Q_r(α; z) ≤ (2r + 1) * κ_r(α) * z^(2r+1) / (1 - z)^(2r+1)`. -/
theorem pade_approx_error_all_deg {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z ≤ 1 / 2) (r : ℕ) :
    0 < ((padeP α r).map (Rat.castHom ℝ)).eval z -
        (1 - z) ^ (α : ℝ) * ((padeQ α r).map (Rat.castHom ℝ)).eval z ∧
    ((padeP α r).map (Rat.castHom ℝ)).eval z -
        (1 - z) ^ (α : ℝ) * ((padeQ α r).map (Rat.castHom ℝ)).eval z ≤
      ((2 * (r : ℝ) + 1) * (padeKappa α r : ℝ) * z ^ (2 * r + 1)) / (1 - z) ^ (2 * r + 1) := by
  set Pℝ : Polynomial ℝ := (padeP α r).map (Rat.castHom ℝ)
  set Qℝ : Polynomial ℝ := (padeQ α r).map (Rat.castHom ℝ)
  set f : ℝ → ℝ := fun t => Pℝ.eval t / (Qℝ.eval t * (1 - t) ^ (α : ℝ))
  set f' : ℝ → ℝ := fun t =>
    ((2 * (r : ℝ) + 1) * (padeKappa α r : ℝ) * t ^ (2 * r)) /
      ((1 - t) ^ (1 + (α : ℝ)) * (Qℝ.eval t) ^ 2)
  -- 각 t ∈ [0, z] 에서 Qℝ.eval t > 0, 1 - t > 0, 그리고 HasDerivAt f (f' t) t
  have hQ_pos_on : ∀ t ∈ Set.Icc 0 z, 0 < Qℝ.eval t := fun t ht =>
    lt_of_lt_of_le (pow_pos (by linarith [ht.2]) r)
      (padeQ_real_bounds hα0 hα1 ht.1 (le_trans ht.2 hz1) r).1
  have hderiv : ∀ t ∈ Set.Icc 0 z, HasDerivAt f (f' t) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have hQt : 0 < Qℝ.eval t := hQ_pos_on t ht
    have hrpow_pos : 0 < (1 - t) ^ (α : ℝ) := Real.rpow_pos_of_pos h1mt _
    have hden_ne : Qℝ.eval t * (1 - t) ^ (α : ℝ) ≠ 0 := mul_ne_zero hQt.ne' hrpow_pos.ne'
    have hdP : HasDerivAt (fun x => Pℝ.eval x) (Pℝ.derivative.eval t) t := Pℝ.hasDerivAt t
    have hdQ : HasDerivAt (fun x => Qℝ.eval x) (Qℝ.derivative.eval t) t := Qℝ.hasDerivAt t
    have hd1mt : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have hdRpow : HasDerivAt (fun x : ℝ => (1 - x) ^ (α : ℝ))
        ((α : ℝ) * (1 - t) ^ ((α : ℝ) - 1) * (-1)) t := by
      convert hd1mt.rpow_const (Or.inl h1mt.ne') using 1
      ring
    have hdDen := hdQ.mul hdRpow
    have hdiv := hdP.div hdDen hden_ne
    -- 미분 론스키안 항등식을 ℝ 로 사상!
    have hW := congrArg (fun p => (p.map (Rat.castHom ℝ)).eval t) (pade_diff_wronskian_all_deg α r)
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow, ← Polynomial.derivative_map,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, eq_ratCast] at hW
    push_cast at hW
    -- hdiv 의 도함수 식이 f' t 와 정확히 같음을 보임!
    convert hdiv using 1
    have hrpow_split1 : (1 - t) ^ (1 + (α : ℝ)) = (1 - t) * (1 - t) ^ (α : ℝ) := by
      rw [Real.rpow_add h1mt, Real.rpow_one]
    have hrpow_s2 : (1 - t) * (1 - t) ^ ((α : ℝ) - 1) = (1 - t) ^ (α : ℝ) := by
      have h := Real.rpow_add h1mt 1 ((α : ℝ) - 1)
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1; ring
    have hnum_eq :
        (1 - t) * (Pℝ.derivative.eval t * (Qℝ.eval t * (1 - t) ^ (α : ℝ)) -
          Pℝ.eval t * (Qℝ.derivative.eval t * (1 - t) ^ (α : ℝ) +
            Qℝ.eval t * ((α : ℝ) * (1 - t) ^ ((α : ℝ) - 1) * -1))) =
        (1 - t) ^ (α : ℝ) *
          ((1 - t) * (Pℝ.derivative.eval t * Qℝ.eval t - Pℝ.eval t * Qℝ.derivative.eval t) +
            (α : ℝ) * Pℝ.eval t * Qℝ.eval t) := by
      calc
        (1 - t) * (Pℝ.derivative.eval t * (Qℝ.eval t * (1 - t) ^ (α : ℝ)) -
            Pℝ.eval t * (Qℝ.derivative.eval t * (1 - t) ^ (α : ℝ) +
              Qℝ.eval t * ((α : ℝ) * (1 - t) ^ ((α : ℝ) - 1) * -1)))
            = (1 - t) ^ (α : ℝ) * (1 - t) *
                (Pℝ.derivative.eval t * Qℝ.eval t - Pℝ.eval t * Qℝ.derivative.eval t) +
              ((1 - t) * (1 - t) ^ ((α : ℝ) - 1)) * ((α : ℝ) * Pℝ.eval t * Qℝ.eval t) := by ring
        _ = (1 - t) ^ (α : ℝ) * (1 - t) *
              (Pℝ.derivative.eval t * Qℝ.eval t - Pℝ.eval t * Qℝ.derivative.eval t) +
            (1 - t) ^ (α : ℝ) * ((α : ℝ) * Pℝ.eval t * Qℝ.eval t) := by rw [hrpow_s2]
        _ = (1 - t) ^ (α : ℝ) *
              ((1 - t) * (Pℝ.derivative.eval t * Qℝ.eval t - Pℝ.eval t * Qℝ.derivative.eval t) +
                (α : ℝ) * Pℝ.eval t * Qℝ.eval t) := by ring
    dsimp [f']
    rw [hrpow_split1]
    have hden_ne1 : (1 - t) * (1 - t) ^ (α : ℝ) * Qℝ.eval t ^ 2 ≠ 0 := by positivity
    have hden_ne2 : (Qℝ.eval t * (1 - t) ^ (α : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hden_ne
    rw [div_eq_div_iff hden_ne1 hden_ne2]
    calc
      (2 * (r : ℝ) + 1) * (padeKappa α r : ℝ) * t ^ (2 * r) * (Qℝ.eval t * (1 - t) ^ (α : ℝ)) ^ 2
          = ((1 - t) ^ (α : ℝ) * ((2 * (r : ℝ) + 1) * (padeKappa α r : ℝ) * t ^ (2 * r))) *
              ((1 - t) ^ (α : ℝ) * Qℝ.eval t ^ 2) := by ring
      _ = ((1 - t) ^ (α : ℝ) *
              ((1 - t) * (Pℝ.derivative.eval t * Qℝ.eval t - Pℝ.eval t * Qℝ.derivative.eval t) +
                (α : ℝ) * Pℝ.eval t * Qℝ.eval t)) *
            ((1 - t) ^ (α : ℝ) * Qℝ.eval t ^ 2) := by rw [← hW]
      _ = ((1 - t) * (Pℝ.derivative.eval t * (Qℝ.eval t * (1 - t) ^ (α : ℝ)) -
              Pℝ.eval t * (Qℝ.derivative.eval t * (1 - t) ^ (α : ℝ) +
                Qℝ.eval t * ((α : ℝ) * (1 - t) ^ ((α : ℝ) - 1) * -1)))) *
            ((1 - t) ^ (α : ℝ) * Qℝ.eval t ^ 2) := by rw [← hnum_eq]
      _ = (Pℝ.derivative.eval t * (Qℝ.eval t * (1 - t) ^ (α : ℝ)) -
            Pℝ.eval t * (Qℝ.derivative.eval t * (1 - t) ^ (α : ℝ) +
              Qℝ.eval t * ((α : ℝ) * (1 - t) ^ ((α : ℝ) - 1) * -1))) *
          ((1 - t) * (1 - t) ^ (α : ℝ) * Qℝ.eval t ^ 2) := by ring
  -- 평균값 정리 적용!
  have hcont : ContinuousOn f (Set.Icc 0 z) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff_open : ∀ t ∈ Set.Ioo 0 z, HasDerivAt f (f' t) t := fun t ht =>
    hderiv t ⟨ht.1.le, ht.2.le⟩
  rcases exists_hasDerivAt_eq_slope f f' hz0 hcont hdiff_open with ⟨c, hc, hslope⟩
  -- f(0) = 1
  have hf0 : f 0 = 1 := by
    have hP0 : (padeP α r).eval 0 = 1 := by
      have hhat := padeHat_eq_choose_mul_padeP α r
      have h0 : (padeHat α r).eval 0 = ((2 * r).choose r : ℚ) := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, padeHat_coeff_eq]
        simp [genBinom]
      have hev := congrArg (Polynomial.eval 0) hhat
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hev
      rw [h0] at hev
      have hch_ne : ((2 * r).choose r : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show r ≤ 2 * r by omega)).ne'
      exact mul_left_cancel₀ hch_ne (by linarith)
    have hQ0 : (padeQ α r).eval 0 = 1 := by
      rw [padeQ_eq_padeP_neg]
      have hhat := padeHat_eq_choose_mul_padeP (-α) r
      have h0 : (padeHat (-α) r).eval 0 = ((2 * r).choose r : ℚ) := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, padeHat_coeff_eq]
        simp [genBinom]
      have hev := congrArg (Polynomial.eval 0) hhat
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hev
      rw [h0] at hev
      have hch_ne : ((2 * r).choose r : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show r ≤ 2 * r by omega)).ne'
      exact mul_left_cancel₀ hch_ne (by linarith)
    dsimp [f, Pℝ, Qℝ]
    have hP0R : ((padeP α r).map (Rat.castHom ℝ)).eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      rw [← Polynomial.coeff_zero_eq_eval_zero] at hP0
      simpa using congrArg (Rat.cast : ℚ → ℝ) hP0
    have hQ0R : ((padeQ α r).map (Rat.castHom ℝ)).eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
      rw [← Polynomial.coeff_zero_eq_eval_zero] at hQ0
      simpa using congrArg (Rat.cast : ℚ → ℝ) hQ0
    rw [hP0R, hQ0R]
    simp
  -- f(z) - 1 = z * f'(c)
  have hfz : f z - 1 = z * f' c := by
    rw [hf0, sub_zero] at hslope
    have h := (div_eq_iff hz0.ne').mp hslope.symm
    linarith
  have hQz_pos : 0 < Qℝ.eval z := hQ_pos_on z ⟨hz0.le, le_rfl⟩
  have hQz_le1 : Qℝ.eval z ≤ 1 := padeQ_real_le_one hα0 hα1 hz0.le hz1 r
  have h1mz_pos : 0 < 1 - z := by linarith
  have hrpow_z_pos : 0 < (1 - z) ^ (α : ℝ) := Real.rpow_pos_of_pos h1mz_pos _
  have herr_eq : Pℝ.eval z - (1 - z) ^ (α : ℝ) * Qℝ.eval z =
      Qℝ.eval z * (1 - z) ^ (α : ℝ) * (f z - 1) := by
    dsimp [f]
    have hden : Qℝ.eval z * (1 - z) ^ (α : ℝ) ≠ 0 := mul_ne_zero hQz_pos.ne' hrpow_z_pos.ne'
    field_simp [hden]
  have hkap_pos : (0 : ℝ) < (padeKappa α r : ℝ) := by exact_mod_cast padeKappa_pos hα0 hα1 r
  have hfc_pos : 0 < f' c := by
    dsimp [f']
    have h1mc : 0 < 1 - c := by linarith [hc.2]
    have hQc : 0 < Qℝ.eval c := hQ_pos_on c ⟨hc.1.le, hc.2.le⟩
    have hc_pow : 0 < c ^ (2 * r) := pow_pos hc.1 (2 * r)
    positivity
  constructor
  · rw [herr_eq, hfz]
    positivity
  · rw [herr_eq, hfz]
    -- f'(c) ≤ (2r+1) * κ_r * z^(2r) / ((1 - z)^(1+α) * (1 - z)^(2r))
    have h1mc_ge : 1 - z ≤ 1 - c := by linarith [hc.2]
    have hQc_ge : (1 - z) ^ r ≤ Qℝ.eval c :=
      le_trans (pow_le_pow_left₀ h1mz_pos.le h1mc_ge r)
        (padeQ_real_bounds hα0 hα1 hc.1.le (le_trans hc.2.le hz1) r).1
    have hQc_sq : (1 - z) ^ (2 * r) ≤ (Qℝ.eval c) ^ 2 := by
      have h := pow_le_pow_left₀ (pow_nonneg h1mz_pos.le r) hQc_ge 2
      simpa [← pow_mul, mul_comm] using h
    have hrpow_ge : (1 - z) ^ (1 + (α : ℝ)) ≤ (1 - c) ^ (1 + (α : ℝ)) :=
      Real.rpow_le_rpow h1mz_pos.le h1mc_ge (by
        have : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
        linarith)
    have hden_ge : (1 - z) ^ (1 + (α : ℝ)) * (1 - z) ^ (2 * r) ≤
        (1 - c) ^ (1 + (α : ℝ)) * (Qℝ.eval c) ^ 2 :=
      mul_le_mul hrpow_ge hQc_sq (pow_nonneg h1mz_pos.le _)
        (Real.rpow_nonneg (by linarith [hc.2]) _)
    have hnum_le : (2 * (r : ℝ) + 1) * (padeKappa α r : ℝ) * c ^ (2 * r) ≤
        (2 * (r : ℝ) + 1) * (padeKappa α r : ℝ) * z ^ (2 * r) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.1.le hc.2.le (2 * r)) (by positivity)
    have hfc_le : f' c ≤ ((2 * (r : ℝ) + 1) * (padeKappa α r : ℝ) * z ^ (2 * r)) /
        ((1 - z) ^ (1 + (α : ℝ)) * (1 - z) ^ (2 * r)) := by
      dsimp [f']
      exact div_le_div₀ (by positivity) hnum_le
        (mul_pos (Real.rpow_pos_of_pos h1mz_pos _) (pow_pos h1mz_pos _)) hden_ge
    have hstep1 : Qℝ.eval z * (1 - z) ^ (α : ℝ) * (z * f' c) ≤
        1 * (1 - z) ^ (α : ℝ) * (z * (((2 * (r : ℝ) + 1) * (padeKappa α r : ℝ) * z ^ (2 * r)) /
          ((1 - z) ^ (1 + (α : ℝ)) * (1 - z) ^ (2 * r)))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right hQz_le1 hrpow_z_pos.le)
        (mul_le_mul_of_nonneg_left hfc_le hz0.le) (by positivity) (by positivity)
    have hsimp : 1 * (1 - z) ^ (α : ℝ) * (z * (((2 * (r : ℝ) + 1) * (padeKappa α r : ℝ) * z ^ (2 * r)) /
          ((1 - z) ^ (1 + (α : ℝ)) * (1 - z) ^ (2 * r)))) =
        ((2 * (r : ℝ) + 1) * (padeKappa α r : ℝ) * z ^ (2 * r + 1)) / (1 - z) ^ (2 * r + 1) := by
      rw [Real.rpow_add h1mz_pos, Real.rpow_one, pow_succ, pow_succ]
      have h1 : (1 - z) ^ (α : ℝ) ≠ 0 := hrpow_z_pos.ne'
      have h2 : (1 - z) ≠ 0 := h1mz_pos.ne'
      have h3 : (1 - z) ^ (2 * r) ≠ 0 := (pow_pos h1mz_pos _).ne'
      field_simp [h1, h2, h3]
    linarith

/-! ## 4. 전 차수 `n`-제곱 공유 코어 마스터 반발 부등식 및 전 스케일 멱법칙 반발 -/

private lemma choose_two_mul_le_four_pow (r : ℕ) : (2 * r).choose r ≤ 4 ^ r := by
  have h1 : (2 * r).choose r ≤ ∑ j ∈ Finset.range (2 * r + 1), (2 * r).choose j :=
    Finset.single_le_sum (f := fun j => (2 * r).choose j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at h1
  simpa [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using h1

private lemma padeHat_eval_scaled_isInt {n : ℕ} (hn : 0 < n) (s : ℤ) (d a₁ c₁ : ℕ) (hc₁ : 0 < c₁) :
    ∃ z : ℤ, ((n : ℚ) ^ (2 * d)) * ((c₁ : ℚ) ^ d) *
      (padeHat ((s : ℚ) / (n : ℚ)) d).eval ((a₁ : ℚ) / (c₁ : ℚ)) = (z : ℚ) := by
  unfold padeHat
  rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
  simp only [Polynomial.coe_evalRingHom]
  have hterm : ∀ j ∈ Finset.range (d + 1), ∃ zj : ℤ,
      ((n : ℚ) ^ (2 * d)) * ((c₁ : ℚ) ^ d) *
        (Polynomial.C (((2 * d - j).choose d : ℚ) * genBinom ((d : ℚ) + (s : ℚ) / (n : ℚ)) j *
          (-1 : ℚ) ^ j) * Polynomial.X ^ j).eval ((a₁ : ℚ) / (c₁ : ℚ)) = (zj : ℚ) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases pow_n_mul_genBinom_isInt hn d j s with ⟨z₀, hz₀⟩
    refine ⟨((2 * d - j).choose d : ℤ) * (-1 : ℤ) ^ j * (n : ℤ) ^ (2 * (d - j)) * z₀ *
      (a₁ : ℤ) ^ j * (c₁ : ℤ) ^ (d - j), ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hc₁Q : (c₁ : ℚ) ≠ 0 := by exact_mod_cast hc₁.ne'
    have hpow_n : (n : ℚ) ^ (2 * d) = (n : ℚ) ^ (2 * (d - j)) * (n : ℚ) ^ (2 * j) := by
      rw [← pow_add]; congr 1; omega
    have hpow_c : (c₁ : ℚ) ^ d = (c₁ : ℚ) ^ (d - j) * (c₁ : ℚ) ^ j := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_n, hpow_c, div_pow]
    push_cast
    rw [← hz₀]
    field_simp [hc₁Q]
  choose f hf using hterm
  refine ⟨∑ j ∈ (Finset.range (d + 1)).attach, f j.1 j.2, ?_⟩
  rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (d + 1))]
  refine Finset.sum_congr rfl fun j _ => hf j.1 j.2

/-- **정리 15.4 (전 차수 `r ∈ ℕ`, 임의의 `n ≥ 2` 공유 코어 마스터 반발 부등식)**:
공유 코어 `n`-제곱 삼중쌍 쌍
  `a₁ + U * v₁^n = W * w₁^n` (`c₁ := W * w₁^n`, `2 * a₁ ≤ c₁`),
  `a₂ + U * v₂^n = W * w₂^n`
과 **임의의 차수 `r ∈ ℕ`** 에 대해, `d = r` 또는 `d = r + 1` 중 적어도 하나에서
  `1 ≤ 2 * (2d + 1) * (4 * n^2 / 3)^d * (a₁^(2d+1) * w₁ * v₂ / c₁^(d+1)) + (4 * n^2)^d * (c₁^d * w₁ * a₂ / (n * U * v₂^(n-1)))`! -/
theorem all_deg_shared_core_master
    {n a₁ a₂ U W v₁ v₂ w₁ w₂ : ℕ}
    (hn : 2 ≤ n) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hU : 0 < U) (hW : 0 < W)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (h1 : a₁ + U * v₁ ^ n = W * w₁ ^ n)
    (h2 : a₂ + U * v₂ ^ n = W * w₂ ^ n)
    (hsmall : 2 * a₁ ≤ W * w₁ ^ n)
    (r : ℕ) :
    ∃ d : ℕ, (d = r ∨ d = r + 1) ∧
      (1 : ℝ) ≤
        2 * (2 * (d : ℝ) + 1) * ((4 * (n : ℝ) ^ 2 / 3) ^ d) *
          (((a₁ : ℝ) ^ (2 * d + 1) * (w₁ : ℝ) * (v₂ : ℝ)) / ((W * w₁ ^ n : ℕ) : ℝ) ^ (d + 1)) +
        ((4 * (n : ℝ) ^ 2) ^ d) *
          ((((W * w₁ ^ n : ℕ) : ℝ) ^ d * (w₁ : ℝ) * (a₂ : ℝ)) /
            ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ (n - 1))) := by
  set c₁ : ℕ := W * w₁ ^ n
  have hc₁_pos : 0 < c₁ := Nat.mul_pos hW (pow_pos hw₁ n)
  have hn_pos : 0 < n := by omega
  set α : ℚ := (1 : ℚ) / (n : ℚ)
  have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by exact_mod_cast hn_pos)]
    exact_mod_cast hn
  set zQ : ℚ := (a₁ : ℚ) / (c₁ : ℚ)
  set yQ : ℚ := ((v₁ : ℚ) * (w₂ : ℚ)) / ((w₁ : ℚ) * (v₂ : ℚ))
  have hzQ_ne : zQ ≠ 0 := div_ne_zero (by exact_mod_cast ha₁.ne') (by exact_mod_cast hc₁_pos.ne')
  -- 전 차수 론스키안 비소멸로 d ∈ {r, r+1} 선택!
  have hnbz := padeHat_not_both_zero hα0 hα1 r hzQ_ne yQ
  suffices hchoice : ∀ d : ℕ,
      (padeHat α d).eval zQ - yQ * (padeHat (-α) d).eval zQ ≠ 0 →
      (1 : ℝ) ≤
        2 * (2 * (d : ℝ) + 1) * ((4 * (n : ℝ) ^ 2 / 3) ^ d) *
          (((a₁ : ℝ) ^ (2 * d + 1) * (w₁ : ℝ) * (v₂ : ℝ)) / (c₁ : ℝ) ^ (d + 1)) +
        ((4 * (n : ℝ) ^ 2) ^ d) *
          (((c₁ : ℝ) ^ d * (w₁ : ℝ) * (a₂ : ℝ)) /
            ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ (n - 1))) by
    rcases hnbz with h0 | h1'
    · exact ⟨r, Or.inl rfl, hchoice r h0⟩
    · exact ⟨r + 1, Or.inr rfl, hchoice (r + 1) h1'⟩
  intro d hΔ_ne
  set ΔQ : ℚ := (padeHat α d).eval zQ - yQ * (padeHat (-α) d).eval zQ
  -- 1. 정수화 하계: 1 ≤ (n^(2d) * c₁^d * w₁ * v₂) * |Δ|
  have hM_pos : (0 : ℝ) < (n : ℝ) ^ (2 * d) * (c₁ : ℝ) ^ d * (w₁ : ℝ) * (v₂ : ℝ) := by positivity
  have hInt : ∃ Z : ℤ, ((n : ℚ) ^ (2 * d)) * ((c₁ : ℚ) ^ d) * (w₁ : ℚ) * (v₂ : ℚ) * ΔQ = (Z : ℚ) := by
    rcases padeHat_eval_scaled_isInt hn_pos 1 d a₁ c₁ hc₁_pos with ⟨zP, hzP⟩
    rcases padeHat_eval_scaled_isInt hn_pos (-1) d a₁ c₁ hc₁_pos with ⟨zQ', hzQ'⟩
    have hα_pos : ((1 : ℤ) : ℚ) / (n : ℚ) = α := by simp [α]
    have hα_neg : ((-1 : ℤ) : ℚ) / (n : ℚ) = -α := by simp [α]; ring
    rw [hα_pos] at hzP; rw [hα_neg] at hzQ'
    refine ⟨(w₁ : ℤ) * (v₂ : ℤ) * zP - (v₁ : ℤ) * (w₂ : ℤ) * zQ', ?_⟩
    dsimp [ΔQ, zQ, yQ]
    have hw₁Q : (w₁ : ℚ) ≠ 0 := by exact_mod_cast hw₁.ne'
    have hv₂Q : (v₂ : ℚ) ≠ 0 := by exact_mod_cast hv₂.ne'
    push_cast
    rw [← hzP, ← hzQ']
    field_simp [hw₁Q, hv₂Q]
  rcases hInt with ⟨Z, hZ⟩
  have hZ_ne : Z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hZ
    have hMQ_ne : ((n : ℚ) ^ (2 * d)) * ((c₁ : ℚ) ^ d) * (w₁ : ℚ) * (v₂ : ℚ) ≠ 0 := by positivity
    exact hΔ_ne ((mul_eq_zero.mp hZ).resolve_left hMQ_ne)
  have h1_le_absZ : (1 : ℝ) ≤ |(Z : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ_ne
    exact_mod_cast h1
  have hZ_real : ((n : ℝ) ^ (2 * d) * (c₁ : ℝ) ^ d * (w₁ : ℝ) * (v₂ : ℝ)) * (ΔQ : ℝ) = (Z : ℝ) := by
    exact_mod_cast hZ
  have hlower : (1 : ℝ) ≤ (n : ℝ) ^ (2 * d) * (c₁ : ℝ) ^ d * (w₁ : ℝ) * (v₂ : ℝ) * |(ΔQ : ℝ)| := by
    rw [← abs_of_pos hM_pos, ← abs_mul, hZ_real]
    exact h1_le_absZ
  -- 2. 실수 삼각부등식 상계: |Δ| ≤ |P̂_d(z) - ξ Q̂_d(z)| + |y - ξ| * |Q̂_d(z)|
  set zR : ℝ := (a₁ : ℝ) / (c₁ : ℝ)
  set yR : ℝ := ((v₁ : ℝ) * (w₂ : ℝ)) / ((w₁ : ℝ) * (v₂ : ℝ))
  have hz0 : 0 < zR := by dsimp [zR]; positivity
  have hz1 : zR ≤ 1 / 2 := by
    dsimp [zR]
    rw [div_le_div_iff₀ (by exact_mod_cast hc₁_pos) (by norm_num)]
    have hsm : (2 : ℝ) * (a₁ : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hsmall
    linarith
  have h1mz_pos : 0 < 1 - zR := by linarith
  set ξ : ℝ := (1 - zR) ^ (α : ℝ)
  have hξ_pos : 0 < ξ := Real.rpow_pos_of_pos h1mz_pos _
  have hξ_lt1 : ξ < 1 := Real.rpow_lt_one h1mz_pos.le (by linarith) (by exact_mod_cast hα0)
  have hξ_pow : ξ ^ n = 1 - zR := by
    dsimp [ξ, α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1mz_pos.le]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hmul1 : (((1 : ℚ) / (n : ℚ) : ℚ) : ℝ) * (n : ℝ) = 1 := by
      push_cast; field_simp [hnR]
    rw [hmul1, Real.rpow_one]
  have h1mz_eq : 1 - zR = ((U : ℝ) * (v₁ : ℝ) ^ n) / (c₁ : ℝ) := by
    dsimp [zR]
    have hc₁R : (c₁ : ℝ) ≠ 0 := by exact_mod_cast hc₁_pos.ne'
    have h1R : (a₁ : ℝ) + (U : ℝ) * (v₁ : ℝ) ^ n = (c₁ : ℝ) := by exact_mod_cast h1
    field_simp [hc₁R]
    linarith
  -- y^n - ξ^n = (ξ^n * a₂) / (U * v₂^n) > 0 ⇒ 0 < y - ξ ≤ a₂ / (n * U * v₂^n)
  have hy_sub_ξ : 0 < yR - ξ ∧ yR - ξ ≤ (a₂ : ℝ) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ n) := by
    have hyn_sub : yR ^ n - ξ ^ n = ξ ^ n * (a₂ : ℝ) / ((U : ℝ) * (v₂ : ℝ) ^ n) := by
      rw [hξ_pow, h1mz_eq]
      dsimp [yR, c₁]
      have h2R : (a₂ : ℝ) + (U : ℝ) * (v₂ : ℝ) ^ n = (W : ℝ) * (w₂ : ℝ) ^ n := by exact_mod_cast h2
      have hUR : (U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
      have hWR : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
      have hw₁R : (w₁ : ℝ) ≠ 0 := by exact_mod_cast hw₁.ne'
      have hv₂R : (v₂ : ℝ) ≠ 0 := by exact_mod_cast hv₂.ne'
      push_cast
      rw [div_pow, mul_pow, mul_pow]
      field_simp [hUR, hWR, hw₁R, hv₂R]
      linarith [h2R]
    have hy_gt_ξ : ξ < yR := by
      by_contra hle
      push Not at hle
      have hpow_le : yR ^ n ≤ ξ ^ n := pow_le_pow_left₀ (by dsimp [yR]; positivity) hle n
      have hpos : 0 < ξ ^ n * (a₂ : ℝ) / ((U : ℝ) * (v₂ : ℝ) ^ n) := by positivity
      linarith
    have hfactor : yR ^ n - ξ ^ n ≥ (yR - ξ) * ((n : ℝ) * ξ ^ (n - 1)) := by
      rw [← geom_sum₂_mul yR ξ n, mul_comm]
      have hgeom : (n : ℝ) * ξ ^ (n - 1) ≤ ∑ i ∈ Finset.range n, yR ^ i * ξ ^ (n - 1 - i) := by
        have hconst : (n : ℝ) * ξ ^ (n - 1) = ∑ _i ∈ Finset.range n, ξ ^ (n - 1) := by
          simp
        rw [hconst]
        refine Finset.sum_le_sum fun i hi => ?_
        have hin : i < n := Finset.mem_range.mp hi
        have hpow_ge : ξ ^ i ≤ yR ^ i := pow_le_pow_left₀ hξ_pos.le hy_gt_ξ.le i
        calc
          ξ ^ (n - 1) = ξ ^ i * ξ ^ (n - 1 - i) := by rw [← pow_add]; congr 1; omega
          _ ≤ yR ^ i * ξ ^ (n - 1 - i) := mul_le_mul_of_nonneg_right hpow_ge (pow_nonneg hξ_pos.le _)
      exact mul_le_mul_of_nonneg_left hgeom (by linarith)
    refine ⟨by linarith, ?_⟩
    have hden_pos : 0 < (n : ℝ) * ξ ^ (n - 1) := by positivity
    have hle1 : yR - ξ ≤ (ξ ^ n * (a₂ : ℝ) / ((U : ℝ) * (v₂ : ℝ) ^ n)) / ((n : ℝ) * ξ ^ (n - 1)) := by
      rw [le_div_iff₀ hden_pos, ← hyn_sub]
      exact hfactor
    have hsimp : (ξ ^ n * (a₂ : ℝ) / ((U : ℝ) * (v₂ : ℝ) ^ n)) / ((n : ℝ) * ξ ^ (n - 1)) =
        ξ * ((a₂ : ℝ) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ n)) := by
      have hpow_split : ξ ^ n = ξ * ξ ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, _root_.pow_succ']
      rw [hpow_split]
      have hξm : ξ ^ (n - 1) ≠ 0 := (pow_pos hξ_pos _).ne'
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have hUR : (U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
      have hv₂R : (v₂ : ℝ) ^ n ≠ 0 := (pow_pos (by exact_mod_cast hv₂) n).ne'
      field_simp [hξm, hnR, hUR, hv₂R]
    rw [hsimp] at hle1
    have hlt2 : ξ * ((a₂ : ℝ) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ n)) ≤
        1 * ((a₂ : ℝ) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ n)) :=
      mul_le_mul_of_nonneg_right hξ_lt1.le (by positivity)
    linarith
  -- ΔQ 의 실수 표현을 padeP, padeQ 로 전환!
  set Pℝ := (padeP α d).map (Rat.castHom ℝ)
  set Qℝ := (padeQ α d).map (Rat.castHom ℝ)
  have hΔR : (ΔQ : ℝ) = ((2 * d).choose d : ℝ) * (Pℝ.eval zR - yR * Qℝ.eval zR) := by
    dsimp [ΔQ]
    rw [padeHat_eq_choose_mul_padeP, padeHat_neg_eq_choose_mul_padeQ]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    have hz_cast : (Rat.castHom ℝ) zQ = zR := by
      dsimp [zQ, zR]; simp
    have hPz : (((padeP α d).eval zQ : ℚ) : ℝ) = Pℝ.eval zR := by
      dsimp [Pℝ]
      rw [← hz_cast, Polynomial.eval_map_apply]
      rfl
    have hQz : (((padeQ α d).eval zQ : ℚ) : ℝ) = Qℝ.eval zR := by
      dsimp [Qℝ]
      rw [← hz_cast, Polynomial.eval_map_apply]
      rfl
    push_cast
    rw [hPz, hQz]
    dsimp [yQ, yR]
    push_cast; ring
  have hch_le : ((2 * d).choose d : ℝ) ≤ (4 : ℝ) ^ d := by
    exact_mod_cast choose_two_mul_le_four_pow d
  have herr := pade_approx_error_all_deg hα0 hα1 hz0 hz1 d
  have hQz_nn : 0 ≤ Qℝ.eval zR := (padeQ_real_bounds hα0 hα1 hz0.le hz1 d).1.trans' (pow_nonneg h1mz_pos.le d)
  have hQz_le1 : Qℝ.eval zR ≤ 1 := padeQ_real_le_one hα0 hα1 hz0.le hz1 d
  have hkap_le : (padeKappa α d : ℝ) ≤ 1 / (12 : ℝ) ^ d := by
    have h1 : (padeKappa α d : ℝ) ≤ (α : ℝ) / (12 : ℝ) ^ d := by
      exact_mod_cast padeKappa_le hα0 hα1 d
    have h2 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
    exact le_trans h1 (div_le_div_of_nonneg_right h2 (by positivity))
  -- |(ΔQ : ℝ)| ≤ 4^d * (|P(z) - ξ Q(z)| + (y - ξ) * Q(z))
  have hΔ_abs : |(ΔQ : ℝ)| ≤
      (4 : ℝ) ^ d * (((2 * (d : ℝ) + 1) * (1 / (12 : ℝ) ^ d) * zR ^ (2 * d + 1)) /
        (1 / 2 : ℝ) ^ (2 * d + 1)) +
      (4 : ℝ) ^ d * ((a₂ : ℝ) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ n)) := by
    rw [hΔR, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * d).choose d : ℝ))]
    have htri : |Pℝ.eval zR - yR * Qℝ.eval zR| ≤
        |Pℝ.eval zR - ξ * Qℝ.eval zR| + |(ξ - yR) * Qℝ.eval zR| := by
      have : Pℝ.eval zR - yR * Qℝ.eval zR = (Pℝ.eval zR - ξ * Qℝ.eval zR) + (ξ - yR) * Qℝ.eval zR := by ring
      rw [this]; exact abs_add_le _ _
    have hterm1 : |Pℝ.eval zR - ξ * Qℝ.eval zR| ≤
        ((2 * (d : ℝ) + 1) * (1 / (12 : ℝ) ^ d) * zR ^ (2 * d + 1)) / (1 / 2 : ℝ) ^ (2 * d + 1) := by
      rw [abs_of_pos herr.1]
      have hnum : (2 * (d : ℝ) + 1) * (padeKappa α d : ℝ) * zR ^ (2 * d + 1) ≤
          (2 * (d : ℝ) + 1) * (1 / (12 : ℝ) ^ d) * zR ^ (2 * d + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkap_le (by positivity)) (pow_nonneg hz0.le _)
      have hden : (1 / 2 : ℝ) ^ (2 * d + 1) ≤ (1 - zR) ^ (2 * d + 1) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) _
      exact le_trans herr.2 (div_le_div₀ (by positivity) hnum (by positivity) hden)
    have hterm2 : |(ξ - yR) * Qℝ.eval zR| ≤ (a₂ : ℝ) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ n) := by
      rw [abs_mul, abs_sub_comm, abs_of_pos hy_sub_ξ.1, abs_of_nonneg hQz_nn]
      calc
        (yR - ξ) * Qℝ.eval zR ≤ (yR - ξ) * 1 := mul_le_mul_of_nonneg_left hQz_le1 hy_sub_ξ.1.le
        _ = yR - ξ := mul_one _
        _ ≤ (a₂ : ℝ) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ n) := hy_sub_ξ.2
    have hsum : |Pℝ.eval zR - yR * Qℝ.eval zR| ≤
        ((2 * (d : ℝ) + 1) * (1 / (12 : ℝ) ^ d) * zR ^ (2 * d + 1)) / (1 / 2 : ℝ) ^ (2 * d + 1) +
        (a₂ : ℝ) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ n) := by linarith
    have hmul := mul_le_mul hch_le hsum (abs_nonneg _) (by positivity)
    linarith
  -- 3. 하계와 상계 결합 및 정리!
  have hcomb := le_trans hlower (mul_le_mul_of_nonneg_left hΔ_abs hM_pos.le)
  have hT1_eq :
      (n : ℝ) ^ (2 * d) * (c₁ : ℝ) ^ d * (w₁ : ℝ) * (v₂ : ℝ) *
        ((4 : ℝ) ^ d * (((2 * (d : ℝ) + 1) * (1 / (12 : ℝ) ^ d) * zR ^ (2 * d + 1)) /
          (1 / 2 : ℝ) ^ (2 * d + 1))) =
      2 * (2 * (d : ℝ) + 1) * ((4 * (n : ℝ) ^ 2 / 3) ^ d) *
        (((a₁ : ℝ) ^ (2 * d + 1) * (w₁ : ℝ) * (v₂ : ℝ)) / (c₁ : ℝ) ^ (d + 1)) := by
    dsimp [zR]
    have hc₁R : (c₁ : ℝ) ≠ 0 := by exact_mod_cast hc₁_pos.ne'
    have hpow_n : (n : ℝ) ^ (2 * d) = ((n : ℝ) ^ 2) ^ d := by rw [← pow_mul]
    have hpow_half : (1 / 2 : ℝ) ^ (2 * d + 1) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ d := by
      rw [pow_succ, pow_mul]; norm_num; ring
    have hpow_c : (c₁ : ℝ) ^ (2 * d + 1) = (c₁ : ℝ) ^ d * (c₁ : ℝ) ^ (d + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [div_pow, hpow_n, hpow_half, hpow_c, div_pow, div_pow, mul_pow]
    have h12 : (12 : ℝ) ^ d = (4 : ℝ) ^ d * (3 : ℝ) ^ d := by
      rw [← mul_pow]; norm_num
    rw [h12]
    have h3ne : (3 : ℝ) ^ d ≠ 0 := by positivity
    have h4ne : (4 : ℝ) ^ d ≠ 0 := by positivity
    have hcd : (c₁ : ℝ) ^ d ≠ 0 := by positivity
    have hcd1 : (c₁ : ℝ) ^ (d + 1) ≠ 0 := by positivity
    rw [one_pow]
    field_simp [h3ne, h4ne, hcd, hcd1]
  have hT2_eq :
      (n : ℝ) ^ (2 * d) * (c₁ : ℝ) ^ d * (w₁ : ℝ) * (v₂ : ℝ) *
        ((4 : ℝ) ^ d * ((a₂ : ℝ) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ n))) =
      ((4 * (n : ℝ) ^ 2) ^ d) *
        (((c₁ : ℝ) ^ d * (w₁ : ℝ) * (a₂ : ℝ)) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ (n - 1))) := by
    have hpow_n : (n : ℝ) ^ (2 * d) = ((n : ℝ) ^ 2) ^ d := by rw [← pow_mul]
    have hpow_v : (v₂ : ℝ) ^ n = (v₂ : ℝ) * (v₂ : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, _root_.pow_succ']
    rw [hpow_n, hpow_v, mul_pow]
    have hv₂R : (v₂ : ℝ) ≠ 0 := by exact_mod_cast hv₂.ne'
    have hvm : (v₂ : ℝ) ^ (n - 1) ≠ 0 := (pow_pos (by exact_mod_cast hv₂) _).ne'
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hUR : (U : ℝ) ≠ 0 := by exact_mod_cast hU.ne'
    field_simp [hv₂R, hvm, hnR, hUR]
  rw [mul_add, hT1_eq, hT2_eq] at hcomb
  exact hcomb

private lemma two_mul_add_one_le_two_pow_succ (d : ℕ) : (2 * (d : ℝ) + 1) ≤ (2 : ℝ) ^ (d + 1) := by
  induction d with
  | zero => norm_num
  | succ k ih =>
    have hpow : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast
    linarith

/-- **정리 15.5 (전 스케일 무한 반경 멱법칙 공유 코어 반발 정리)**:
`n ≥ 2`인 공유 코어 `n`-제곱 삼중쌍 `(a₁, U v₁^n, W w₁^n)`이
`ρ := 3 * c₁ / (8 * n^2 * a₁^2) > 1` 및 `4 * n^2 * c₁ ≤ ρ ^ θ` (`θ ≥ 0`)를 만족하면,
**반경 제한 없이 모든 공유 코어 삼중쌍 `(a₂, U v₂^n, W w₂^n)` (`v₂ ≥ 1`, `v₂ → ∞`)** 에 대해
명시적 전-스케일 멱법칙 하계
  `a₂ ≥ (n * U / (2 * (4 * n^2 * c₁) * w₁ * (ρ * max 1 (8 * a₁ * w₁ * v₂ / c₁))^θ)) * v₂^(n - 1)`
가 성립한다!
특히 `θ < n - 1`이면 `v₂ → ∞`에 따라 `a₂ ≥ C * v₂^(n - 1 - θ) → ∞` (무한 반경 반발)! -/
theorem all_scale_shared_core_power_repulsion
    {n a₁ a₂ U W v₁ v₂ w₁ w₂ : ℕ} {θ : ℝ}
    (hn : 2 ≤ n) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hU : 0 < U) (hW : 0 < W)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (h1 : a₁ + U * v₁ ^ n = W * w₁ ^ n)
    (h2 : a₂ + U * v₂ ^ n = W * w₂ ^ n)
    (hsmall : 2 * a₁ ≤ W * w₁ ^ n)
    (hρ_gt : (1 : ℝ) < (3 * ((W * w₁ ^ n : ℕ) : ℝ)) / (8 * (n : ℝ) ^ 2 * (a₁ : ℝ) ^ 2))
    (hθ0 : 0 ≤ θ)
    (hθ_bound : 4 * (n : ℝ) ^ 2 * ((W * w₁ ^ n : ℕ) : ℝ) ≤
      ((3 * ((W * w₁ ^ n : ℕ) : ℝ)) / (8 * (n : ℝ) ^ 2 * (a₁ : ℝ) ^ 2)) ^ θ) :
    (n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ (n - 1) ≤
      2 * (4 * (n : ℝ) ^ 2 * ((W * w₁ ^ n : ℕ) : ℝ)) * (w₁ : ℝ) *
        (((3 * ((W * w₁ ^ n : ℕ) : ℝ)) / (8 * (n : ℝ) ^ 2 * (a₁ : ℝ) ^ 2)) *
          max 1 (8 * (a₁ : ℝ) * (w₁ : ℝ) * (v₂ : ℝ) / ((W * w₁ ^ n : ℕ) : ℝ))) ^ θ *
        (a₂ : ℝ) := by
  set c₁ : ℕ := W * w₁ ^ n
  have hc₁_pos : 0 < c₁ := Nat.mul_pos hW (pow_pos hw₁ n)
  set ρ : ℝ := (3 * (c₁ : ℝ)) / (8 * (n : ℝ) ^ 2 * (a₁ : ℝ) ^ 2)
  set T : ℝ := 8 * (a₁ : ℝ) * (w₁ : ℝ) * (v₂ : ℝ) / (c₁ : ℝ)
  have hρ_pos : 0 < ρ := by linarith
  have hT_pos : 0 < T := by dsimp [T]; positivity
  -- ρ > 1 이므로 ρ^r ≥ T 인 최소 자연수 r 을 선택!
  have hex : ∃ r : ℕ, T ≤ ρ ^ r :=
    ((tendsto_pow_atTop_atTop_of_one_lt hρ_gt).eventually_ge_atTop T).exists
  classical
  set r : ℕ := Nat.find hex
  have hr_ge : T ≤ ρ ^ r := Nat.find_spec hex
  have hr_le : ρ ^ r ≤ ρ * max 1 T := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hr0, pow_zero]
      have h1 : (1 : ℝ) ≤ max 1 T := le_max_left 1 T
      nlinarith
    · have hlt : ρ ^ (r - 1) < T := by
        by_contra hge
        push Not at hge
        have hfind := Nat.find_min hex (show r - 1 < r by omega)
        exact hfind hge
      have hpow : ρ ^ r = ρ * ρ ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, _root_.pow_succ']
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (le_trans hlt.le (le_max_right 1 T)) hρ_pos.le
  -- 이제 차수 r 에서 마스터 반발 부등식 호출!
  rcases all_deg_shared_core_master hn ha₁ ha₂ hU hW hv₁ hv₂ hw₁ hw₂ h1 h2 hsmall r with
    ⟨d, hd_or, hmaster⟩
  have hdr : r ≤ d := by rcases hd_or with rfl | rfl <;> omega
  have hdr1 : d ≤ r + 1 := by rcases hd_or with rfl | rfl <;> omega
  -- 첫 번째 항 ≤ 1/2 증명!
  have hterm1_le :
      2 * (2 * (d : ℝ) + 1) * ((4 * (n : ℝ) ^ 2 / 3) ^ d) *
        (((a₁ : ℝ) ^ (2 * d + 1) * (w₁ : ℝ) * (v₂ : ℝ)) / (c₁ : ℝ) ^ (d + 1)) ≤ 1 / 2 := by
    have h2d := two_mul_add_one_le_two_pow_succ d
    have hrew :
        2 * (2 : ℝ) ^ (d + 1) * ((4 * (n : ℝ) ^ 2 / 3) ^ d) *
          (((a₁ : ℝ) ^ (2 * d + 1) * (w₁ : ℝ) * (v₂ : ℝ)) / (c₁ : ℝ) ^ (d + 1)) =
        (T / 2) / ρ ^ d := by
      dsimp [T, ρ]
      have ha₁R : (a₁ : ℝ) ≠ 0 := by exact_mod_cast ha₁.ne'
      have hc₁R : (c₁ : ℝ) ≠ 0 := by exact_mod_cast hc₁_pos.ne'
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hpow_a : (a₁ : ℝ) ^ (2 * d + 1) = (a₁ : ℝ) * ((a₁ : ℝ) ^ 2) ^ d := by
        rw [pow_succ, pow_mul]; ring
      have hpow_c : (c₁ : ℝ) ^ (d + 1) = (c₁ : ℝ) * (c₁ : ℝ) ^ d := by rw [pow_succ]; ring
      have hpow_2 : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by rw [pow_succ]; ring
      rw [hpow_a, hpow_c, hpow_2, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      have h8 : (8 : ℝ) ^ d = (2 : ℝ) ^ d * (4 : ℝ) ^ d := by rw [← mul_pow]; norm_num
      rw [h8]
      have h3ne : (3 : ℝ) ^ d ≠ 0 := by positivity
      have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
      have h4ne : (4 : ℝ) ^ d ≠ 0 := by positivity
      have hn2ne : ((n : ℝ) ^ 2) ^ d ≠ 0 := by positivity
      have ha2ne : ((a₁ : ℝ) ^ 2) ^ d ≠ 0 := by positivity
      have hcdne : (c₁ : ℝ) ^ d ≠ 0 := by positivity
      field_simp [h3ne, h2ne, h4ne, hn2ne, ha2ne, hcdne, hc₁R, ha₁R]
      norm_num
    have hstep1 :
        2 * (2 * (d : ℝ) + 1) * ((4 * (n : ℝ) ^ 2 / 3) ^ d) *
          (((a₁ : ℝ) ^ (2 * d + 1) * (w₁ : ℝ) * (v₂ : ℝ)) / (c₁ : ℝ) ^ (d + 1)) ≤
        2 * (2 : ℝ) ^ (d + 1) * ((4 * (n : ℝ) ^ 2 / 3) ^ d) *
          (((a₁ : ℝ) ^ (2 * d + 1) * (w₁ : ℝ) * (v₂ : ℝ)) / (c₁ : ℝ) ^ (d + 1)) := by
      gcongr
    rw [hrew] at hstep1
    have hρd_ge : T ≤ ρ ^ d := le_trans hr_ge (pow_le_pow_right₀ hρ_gt.le hdr)
    have hdiv_le : (T / 2) / ρ ^ d ≤ 1 / 2 := by
      rw [div_le_iff₀ (pow_pos hρ_pos d)]
      linarith
    exact le_trans hstep1 hdiv_le
  -- 따라서 두 번째 항 ≥ 1/2!
  have hterm2_ge :
      (1 / 2 : ℝ) ≤ ((4 * (n : ℝ) ^ 2) ^ d) *
        (((c₁ : ℝ) ^ d * (w₁ : ℝ) * (a₂ : ℝ)) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ (n - 1))) := by
    linarith
  -- (4 * n^2 * c₁)^d ≤ (4 * n^2 * c₁)^(r + 1) = (4 * n^2 * c₁) * (4 * n^2 * c₁)^r
  -- ≤ (4 * n^2 * c₁) * (ρ^r)^θ ≤ (4 * n^2 * c₁) * (ρ * max 1 T)^θ!
  set B : ℝ := 4 * (n : ℝ) ^ 2 * (c₁ : ℝ)
  have hB_ge1 : (1 : ℝ) ≤ B := by
    dsimp [B]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h2 : (1 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁_pos
    nlinarith
  have hBd_le : B ^ d ≤ B * (ρ * max 1 T) ^ θ := by
    have h1 : B ^ d ≤ B ^ (r + 1) := pow_le_pow_right₀ hB_ge1 hdr1
    have h2 : B ^ (r + 1) = B * B ^ r := by rw [_root_.pow_succ']
    have h3 : B ^ r ≤ (ρ ^ θ) ^ r := pow_le_pow_left₀ (by linarith) hθ_bound r
    have h4 : (ρ ^ θ) ^ r = (ρ ^ r) ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le, mul_comm, Real.rpow_mul hρ_pos.le,
        Real.rpow_natCast]
    have h5 : (ρ ^ r) ^ θ ≤ (ρ * max 1 T) ^ θ :=
      Real.rpow_le_rpow (pow_nonneg hρ_pos.le r) hr_le hθ0
    calc
      B ^ d ≤ B * B ^ r := h2 ▸ h1
      _ ≤ B * (ρ * max 1 T) ^ θ := mul_le_mul_of_nonneg_left (le_trans (h4 ▸ h3) h5) (by linarith)
  have hden_pos : (0 : ℝ) < (n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ (n - 1) := by positivity
  have hterm2_rew :
      ((4 * (n : ℝ) ^ 2) ^ d) *
        (((c₁ : ℝ) ^ d * (w₁ : ℝ) * (a₂ : ℝ)) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ (n - 1))) =
      (B ^ d * (w₁ : ℝ) * (a₂ : ℝ)) / ((n : ℝ) * (U : ℝ) * (v₂ : ℝ) ^ (n - 1)) := by
    dsimp [B]; rw [mul_pow]; ring
  rw [hterm2_rew, le_div_iff₀ hden_pos] at hterm2_ge
  have hmul_le : B ^ d * (w₁ : ℝ) * (a₂ : ℝ) ≤
      B * (ρ * max 1 T) ^ θ * (w₁ : ℝ) * (a₂ : ℝ) := by
    have : B ^ d * ((w₁ : ℝ) * (a₂ : ℝ)) ≤ (B * (ρ * max 1 T) ^ θ) * ((w₁ : ℝ) * (a₂ : ℝ)) :=
      mul_le_mul_of_nonneg_right hBd_le (by positivity)
    linarith
  linarith

end AbcResearch
