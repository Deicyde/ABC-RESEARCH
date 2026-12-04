import Mathlib
import AbcResearch.AbcBounds.SubexponentialAbc

/-!
# 모듈 61: 무조건적 전역 명시적 부다항식 `abc` 정리 (`SubpolynomialAbc`)

이 모듈은 모듈 60(`SubexponentialAbc`: $\forall \varepsilon > 0,\ \log c \le C_\varepsilon R^\varepsilon$)을
**모든 $\varepsilon > 0$보다 동시에 엄격히 강한 단일 명시적 함수**로 강화하여, 절대 상수 $C > 0$가 존재해
모든 서로소 자연수 $a + b = c$ ($R = \operatorname{rad}(a b c)$)에서
$$\log c \le \exp\!\left(C \cdot \log R \cdot \sqrt{\frac{\log_3 R}{\log_2 R}}\right)
  = R^{C \sqrt{\frac{\log\log\log R}{\log\log R}}}$$
가 성립함을 **완전히 무조건적으로** (`sorry`, `admit`, 커스텀 `axiom` 0개) 증명한다!
-/

namespace AbcResearch

open Nat Finset

section SubpolynomialAbc

/-- 모든 $x \in \mathbb{R}$에서 양수($\ge \log 3 > 1$)인 이중 로그 $\log_2 x := \log(\max(3, \log x))$. -/
noncomputable def log2R (x : ℝ) : ℝ := Real.log (max 3 (Real.log x))

/-- 모든 $x \in \mathbb{R}$에서 양수($\ge \log 3 > 1$)인 삼중 로그 $\log_3 x := \log(\max(3, \log_2 x))$. -/
noncomputable def log3R (x : ℝ) : ℝ := Real.log (max 3 (log2R x))

/-! ## Section 1: 명시적 부다항식 Baker 앞계수, 아르키메데스 간격 및 평활부 상계 -/

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_lt_one : Real.log 2 < (1 : ℝ) := by
  have h : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h1 := Real.log_lt_log (by norm_num) h
  rwa [Real.log_exp] at h1

private lemma log2R_gt_one (x : ℝ) : 1 < log2R x :=
  lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (le_max_left 3 _))

private lemma log3R_gt_one (x : ℝ) : 1 < log3R x :=
  lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) (le_max_left 3 _))

private lemma log_le_half_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith only [h1, log_two_lt_one]

private lemma log_le_sqrt_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := log_le_half_self hs_pos
  rw [Real.log_sqrt hx.le] at h1
  linarith only [h1]

private lemma log3R_le_log2R (x : ℝ) : log3R x ≤ log2R x := by
  dsimp only [log3R]
  by_cases h : log2R x ≤ 3
  · rw [max_eq_left h]
    exact Real.log_le_log (by norm_num) (le_max_left 3 _)
  · push Not at h
    rw [max_eq_right h.le]
    exact le_trans (log_le_half_self (by linarith only [h])) (by linarith only [h])

private lemma nat_pos_of_three_le_log {R : ℕ} (hL3 : 3 ≤ Real.log (R : ℝ)) : 2 ≤ R := by
  by_contra hlt; push Not at hlt
  have hle : Real.log (R : ℝ) ≤ 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : R ≤ 1) with rfl | rfl <;> simp
  linarith only [hle, hL3]

/-- 10줄 초등 소인수 개수 상계: $L = \log R \ge 3$이고 $\operatorname{rad}(m) \le R$이면
$\omega(m) \le \frac{4 \log R}{\log_2 R}$! -/
private lemma card_primeFactors_le_four_log_div_log2 {m R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hrad : rad m ≤ R) :
    (m.primeFactors.card : ℝ) ≤ 4 * Real.log (R : ℝ) / log2R (R : ℝ) := by
  set n : ℕ := m.primeFactors.card
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one (R : ℝ)
  have hR2 : 2 ≤ R := nat_pos_of_three_le_log hL3
  by_contra hgt; push Not at hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hgt
  have hL2_le_sqrt : L2 ≤ Real.sqrt L := by rw [hL2_eq]; exact log_le_sqrt_self hL_pos
  have hne_ge : Real.sqrt L ≤ (n : ℝ) / Real.exp 1 := by
    have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h1 : L / L2 ≤ (n : ℝ) / Real.exp 1 := by
      rw [div_le_div_iff₀ (by linarith only [hL2_gt1]) (Real.exp_pos 1)]
      have hmul : 4 * L < (n : ℝ) * L2 := (div_lt_iff₀ (by linarith only [hL2_gt1])).mp hgt
      have h2 : L * Real.exp 1 ≤ 4 * L := by nlinarith only [he4, hL_pos]
      linarith only [h2, hmul]
    have h2 : Real.sqrt L ≤ L / L2 := by
      rw [le_div_iff₀ (by linarith only [hL2_gt1])]
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      nlinarith only [hL2_le_sqrt, hsq, Real.sqrt_nonneg L]
    exact le_trans h2 h1
  have hn_fact : n.factorial ≤ R :=
    le_trans (card_fact_le_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp) hrad
  have hpow_le : ((n : ℝ) / Real.exp 1) ^ n ≤ (R : ℝ) := by
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
    calc (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) := nat_pow_self_le_exp_mul_fact n
      _ ≤ Real.exp (n : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hn_fact) (Real.exp_pos _).le
      _ = (R : ℝ) * Real.exp (n : ℝ) := by ring
  have hlog_le : (n : ℝ) * Real.log ((n : ℝ) / Real.exp 1) ≤ L := by
    have h1 := Real.log_le_log (pow_pos (div_pos hn_pos (Real.exp_pos 1)) n) hpow_le
    rwa [Real.log_pow] at h1
  have hlog_ge : L2 / 2 ≤ Real.log ((n : ℝ) / Real.exp 1) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hL_pos) hne_ge
    rwa [Real.log_sqrt hL_pos.le, ← hL2_eq] at h1
  have hprod_gt : 2 * L < (n : ℝ) * (L2 / 2) := by
    have hmul : 4 * L < (n : ℝ) * L2 := (div_lt_iff₀ (by linarith only [hL2_gt1])).mp hgt
    linarith only [hmul]
  have hprod_le : (n : ℝ) * (L2 / 2) ≤ (n : ℝ) * Real.log ((n : ℝ) / Real.exp 1) :=
    mul_le_mul_of_nonneg_left hlog_ge hn_pos.le
  linarith only [hprod_gt, hprod_le, hlog_le, hL_pos]

/-- **정리 61.1 (`c_exp_baker_prefactor_subpoly` — 명시적 부다항식 Baker 앞계수 상계)**:
$\log R \ge 3$이고 $\operatorname{rad}(m) \le R$이면, `CExp` Baker 앞계수는 상수 $K$ 없이
$$(2 : \mathbb{R})^{450 n + 130} (\log(n + 2))^{4 n} \prod_{p \mid m} \log p
  \le \exp\!\left(2000 \cdot \frac{\log R \cdot \log_3 R}{\log_2 R}\right)$$
로 유계된다! -/
theorem c_exp_baker_prefactor_subpoly {m R : ℕ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hrad : rad m ≤ R) :
    let n := m.primeFactors.card
    (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
      (∏ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤
      Real.exp (2000 * (Real.log (R : ℝ) * log3R (R : ℝ) / log2R (R : ℝ))) := by
  intro n
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  set L3 : ℝ := log3R (R : ℝ)
  set E_sub : ℝ := L * L3 / L2
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one (R : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one (R : ℝ)
  have hE_pos : 0 < E_sub := by dsimp only [E_sub]; positivity
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hn_le : (n : ℝ) ≤ 4 * (L / L2) := by
    have := card_primeFactors_le_four_log_div_log2 hL3 hrad
    linarith only [this, show 4 * L / L2 = 4 * (L / L2) by ring]
  have hL_div_L2_ge1 : 1 ≤ L / L2 := by
    rw [one_le_div (by linarith only [hL2_gt1])]
    have h1 : L2 ≤ L / 2 := by rw [hL2_eq]; exact log_le_half_self hL_pos
    linarith only [h1, hL3]
  have hLdiv_le_E : L / L2 ≤ E_sub := by
    have h1 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
    linarith only [h1, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
  have hf1 : (2 : ℝ) ^ (450 * n + 130) ≤ Real.exp (1930 * E_sub) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]; push_cast
    have h1 : (450 * (n : ℝ) + 130) * Real.log 2 ≤ 450 * (n : ℝ) + 130 :=
      mul_le_of_le_one_right (by positivity) log_two_lt_one.le
    linarith only [h1, hn_le, hL_div_L2_ge1, hLdiv_le_E]
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hf2 : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤ Real.exp (32 * E_sub) := by
    rw [← Real.log_le_iff_le_exp (pow_pos hlogn_pos _), Real.log_pow]; push_cast
    have hn2_le : (n : ℝ) + 2 ≤ L ^ (3 : ℕ) := by
      have hn4L : (n : ℝ) ≤ 4 * L := by
        calc (n : ℝ) ≤ 4 * (L / L2) := hn_le
          _ ≤ 4 * L := mul_le_mul_of_nonneg_left (div_le_self hL_pos.le hL2_gt1.le) (by norm_num)
      have hLsq : 9 ≤ L ^ 2 := by nlinarith only [hL3]
      have hLcu : 9 * L ≤ L ^ (3 : ℕ) := by nlinarith only [hLsq, hL_pos]
      linarith only [hn4L, hL3, hLcu]
    have hlog_n2 : Real.log ((n : ℝ) + 2) ≤ (max 3 L2) ^ (2 : ℕ) := by
      have h1 := Real.log_le_log (by positivity) hn2_le
      rw [Real.log_pow, Nat.cast_ofNat, ← hL2_eq] at h1
      have hm3 : 3 ≤ max 3 L2 := le_max_left _ _
      have hmL : L2 ≤ max 3 L2 := le_max_right _ _
      nlinarith only [h1, hm3, hmL]
    have hloglog : Real.log (Real.log ((n : ℝ) + 2)) ≤ 2 * L3 := by
      have h1 := Real.log_le_log hlogn_pos hlog_n2
      rw [Real.log_pow, Nat.cast_ofNat] at h1; exact h1
    calc 4 * (n : ℝ) * Real.log (Real.log ((n : ℝ) + 2))
        ≤ 4 * (n : ℝ) * (2 * L3) := mul_le_mul_of_nonneg_left hloglog (by positivity)
      _ ≤ 4 * (4 * (L / L2)) * (2 * L3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le (by norm_num)) (by positivity)
      _ = 32 * E_sub := by dsimp only [E_sub]; ring
  have hf3 : (∏ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤ Real.exp (5 * E_sub) := by
    have hprod_pos : 0 < ∏ p ∈ m.primeFactors, Real.log (p : ℝ) :=
      Finset.prod_pos fun p hp => Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
    rw [← Real.log_le_iff_le_exp hprod_pos,
        Real.log_prod (fun p hp => (Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)).ne')]
    have hterm : ∀ p ∈ m.primeFactors, Real.log (Real.log (p : ℝ)) ≤ L3 + Real.log (p : ℝ) / L2 := fun p hp => by
      have hlp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlp_pos (by linarith only [hL2_gt1]))
      rw [Real.log_div hlp_pos.ne' (by linarith only [hL2_gt1] : L2 ≠ 0)] at h1
      have hL2_le_L3 : Real.log L2 ≤ L3 := Real.log_le_log (by linarith only [hL2_gt1]) (le_max_right 3 L2)
      linarith only [h1, hL2_le_L3]
    have hsum_logp : ∑ p ∈ m.primeFactors, Real.log (p : ℝ) ≤ L := by
      rw [← Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos).ne')]
      have hcast : ∏ p ∈ m.primeFactors, (p : ℝ) = (rad m : ℝ) := by dsimp only [rad]; push_cast; rfl
      rw [hcast]
      exact Real.log_le_log (by exact_mod_cast rad_pos m) (by exact_mod_cast hrad)
    calc ∑ p ∈ m.primeFactors, Real.log (Real.log (p : ℝ))
        ≤ ∑ p ∈ m.primeFactors, (L3 + Real.log (p : ℝ) / L2) := Finset.sum_le_sum hterm
      _ = (n : ℝ) * L3 + (∑ p ∈ m.primeFactors, Real.log (p : ℝ)) / L2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      _ ≤ (4 * (L / L2)) * L3 + L / L2 :=
          add_le_add (mul_le_mul_of_nonneg_right hn_le (by positivity))
            (div_le_div_of_nonneg_right hsum_logp (by linarith only [hL2_gt1]))
      _ = 4 * E_sub + L / L2 := by dsimp only [E_sub]; ring
      _ ≤ 5 * E_sub := by linarith only [hLdiv_le_E]
  calc (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (∏ p ∈ m.primeFactors, Real.log (p : ℝ))
      ≤ Real.exp (1930 * E_sub) * Real.exp (32 * E_sub) * Real.exp (5 * E_sub) := by
        refine mul_le_mul (mul_le_mul hf1 hf2 (pow_nonneg hlogn_pos.le _) (Real.exp_pos _).le) hf3
          (Finset.prod_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
          (by positivity)
    _ = Real.exp (1967 * E_sub) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2000 * E_sub) := Real.exp_le_exp.mpr (by linarith only [hE_pos])

private lemma baker_W_cube_subpoly {R p B n : ℕ} {M Ω : ℝ}
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hM : 2 ≤ M) (hpR : p ≤ R)
    (hΩ_pos : 0 < Ω) (hΩ_le : Ω ≤ Real.exp (2000 * (Real.log (R : ℝ) * log3R (R : ℝ) / log2R (R : ℝ))))
    (hB_le : (B : ℝ) ≤ 4 * M) (hn_le : (n : ℝ) ≤ 4 * Real.log (R : ℝ) / log2R (R : ℝ)) :
    (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 ≤
      Real.exp (30 * (Real.log (R : ℝ) * log3R (R : ℝ) / log2R (R : ℝ))) * (Real.log (M + 2)) ^ 3 := by
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  set L3 : ℝ := log3R (R : ℝ)
  set E_sub : ℝ := L * L3 / L2
  have hR2 : 2 ≤ R := nat_pos_of_three_le_log hL3
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one (R : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one (R : ℝ)
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]
  have hlogM_ge1 : 1 ≤ Real.log (M + 2) := by
    have h4 : Real.exp 1 ≤ M + 2 := le_trans Real.exp_one_lt_d9.le (by linarith only [hM])
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have hΩ_le_R : Ω ≤ Real.exp (2000 * L) := by
    refine le_trans hΩ_le (Real.exp_le_exp.mpr ?_)
    have h32 : L3 / L2 ≤ 1 := (div_le_one (by linarith only [hL2_gt1])).mpr (log3R_le_log2R (R : ℝ))
    have h1 := mul_le_mul_of_nonneg_left h32 (show (0 : ℝ) ≤ 2000 * L by positivity)
    linarith only [h1, show 2000 * L * (L3 / L2) = 2000 * E_sub by dsimp only [E_sub]; ring]
  have hprod_le : (p : ℝ) * Ω * (B : ℝ) + 2 ≤ Real.exp (2001 * L) * (M + 2) ^ 3 := by
    have hp_exp : (p : ℝ) ≤ Real.exp L := by rw [Real.exp_log hR_pos]; exact_mod_cast hpR
    have h1 : (p : ℝ) * Ω ≤ Real.exp (2001 * L) := by
      calc (p : ℝ) * Ω ≤ Real.exp L * Real.exp (2000 * L) := mul_le_mul hp_exp hΩ_le_R hΩ_pos.le (Real.exp_pos _).le
        _ = Real.exp (2001 * L) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : (p : ℝ) * Ω * (B : ℝ) ≤ Real.exp (2001 * L) * (4 * M) :=
      mul_le_mul h1 hB_le (Nat.cast_nonneg B) (Real.exp_pos _).le
    have h3 : 4 * M + 2 ≤ (M + 2) ^ 3 := by
      have hM2 : 4 ≤ M ^ 2 := by nlinarith only [hM]
      nlinarith only [hM, hM2]
    have h4 : (1 : ℝ) ≤ Real.exp (2001 * L) := Real.one_le_exp (by positivity)
    have h5 : Real.exp (2001 * L) * (4 * M) + 2 ≤ Real.exp (2001 * L) * (4 * M + 2) := by linarith only [h4]
    have h6 : Real.exp (2001 * L) * (4 * M + 2) ≤ Real.exp (2001 * L) * (M + 2) ^ 3 :=
      mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    linarith only [h2, h5, h6]
  have hlog_prod : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) ≤ 2001 * L + 3 * Real.log (M + 2) := by
    have h1 := Real.log_le_log (by positivity) hprod_le
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h1
    push_cast at h1; exact h1
  have hn_le_4L : (n : ℝ) ≤ 4 * L := le_trans hn_le (div_le_self (by positivity) hL2_gt1.le)
  have hbase : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 ≤ 2010 * L * Real.log (M + 2) := by
    have h1 : Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2 ≤ 2005 * L + 5 * Real.log (M + 2) := by
      linarith only [hlog_prod, hn_le_4L, hlogM_ge1]
    nlinarith only [h1, hL3, hlogM_ge1]
  have hlog_arg_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
    have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
    exact Real.log_nonneg (by linarith only [hnn])
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) hbase 3
  rw [mul_pow] at hpow
  have hcoef : (2010 * L) ^ 3 ≤ Real.exp (30 * E_sub) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_mul (by norm_num) hL_pos.ne']
    push_cast
    have hlog2010 : Real.log (2010 : ℝ) ≤ 8 := by
      have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have h8 : (2010 : ℝ) ≤ Real.exp 8 := by
        calc (2010 : ℝ) ≤ (2.7 : ℝ) ^ 8 := by norm_num
          _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he27 8
          _ = Real.exp 8 := by rw [← Real.exp_natCast_mul]; norm_num
      have := Real.log_le_log (by norm_num) h8; rwa [Real.log_exp] at this
    have hL2_le_E : L2 ≤ E_sub := by
      have hsq : L2 ≤ Real.sqrt L := by rw [hL2_eq]; exact log_le_sqrt_self hL_pos
      have h1 : L2 * L2 ≤ L := by
        have h := mul_le_mul hsq hsq (by linarith only [hL2_gt1]) (Real.sqrt_nonneg L)
        rwa [Real.mul_self_sqrt hL_pos.le] at h
      have h2 : L2 ≤ L / L2 := (le_div_iff₀ (by linarith only [hL2_gt1])).mpr h1
      have h3 : L / L2 ≤ E_sub := by
        have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
        linarith only [this, show L / L2 * L3 = E_sub by dsimp only [E_sub]; ring]
      exact le_trans h2 h3
    rw [← hL2_eq]
    linarith only [hlog2010, hL2_le_E, hL2_gt1]
  exact le_trans hpow (mul_le_mul_of_nonneg_right hcoef (pow_nonneg (by linarith only [hlogM_ge1]) 3))

/-- **정리 61.2 (`c_exp_arch_gap_subpoly` — 명시적 부다항식 아르키메데스 간격 상계)**:
$\log R \ge 3$이고 서로소 $1 \le a \le b$, $a + b = c$, $\operatorname{rad}(b c) \le R$이면:
$$\log c - \log a \le \exp\!\left(2100 \cdot \frac{\log R \cdot \log_3 R}{\log_2 R}\right) \cdot \bigl(\log(\max 2\ (\log c) + 2)\bigr)^3.$$ -/
theorem c_exp_arch_gap_subpoly {a b c R : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b) (_hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (R : ℝ)) (hrad_bc : rad (b * c) ≤ R) :
    Real.log (c : ℝ) - Real.log (a : ℝ) ≤
      Real.exp (2100 * (Real.log (R : ℝ) * log3R (R : ℝ) / log2R (R : ℝ))) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
  have hc2 : 2 ≤ c := by omega
  have hR2 : 2 ≤ R := nat_pos_of_three_le_log hL3
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  set L3 : ℝ := log3R (R : ℝ)
  set E_sub : ℝ := L * L3 / L2
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one (R : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one (R : ℝ)
  have hM_bd : 2 ≤ max 2 (Real.log (c : ℝ)) := le_max_left 2 _
  have hlogM_ge1 : 1 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) := by
    have h4 : Real.exp 1 ≤ max 2 (Real.log (c : ℝ)) + 2 := by linarith only [hM_bd, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  set S := (b * c).primeFactors
  let n : ℕ := S.card
  have hn1 : 1 ≤ n := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpdvd b, by positivity⟩⟩
  let e : Fin n ≃ {p // p ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q : Fin n → ℕ := fun i => (e i).val
  have hq_prime : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).property
  have hq_inj : Function.Injective q := fun i j hij => e.injective (Subtype.ext hij)
  let bv : Fin n → ℤ := fun i => (c.factorization (q i) : ℤ) - (b.factorization (q i) : ℤ)
  have hsum_eq : ∑ i : Fin n, (bv i : ℝ) * Real.log (q i : ℝ) = Real.log (c : ℝ) - Real.log (b : ℝ) := by
    have hsub_c : c.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left c b) (by positivity)
    have hsub_b : b.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right b c) (by positivity)
    have hlog_sub : ∀ (x : ℕ), 1 ≤ x → x.primeFactors ⊆ S →
        Real.log (x : ℝ) = ∑ i : Fin n, (x.factorization (q i) : ℝ) * Real.log (q i : ℝ) := fun x hx hsub => by
      rw [log_eq_sum_factorization_mul_log hx]
      have h1 : ∑ p ∈ x.primeFactors, (x.factorization p : ℝ) * Real.log (p : ℝ) =
          ∑ p ∈ S, (x.factorization p : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_subset hsub fun p _ hp => ?_
        have h0 : x.factorization p = 0 := by
          by_contra hne
          have hmem : p ∈ x.factorization.support := Finsupp.mem_support_iff.mpr hne
          rw [Nat.support_factorization] at hmem; exact hp hmem
        simp [h0]
      rw [h1]
      calc ∑ p ∈ S, (x.factorization p : ℝ) * Real.log (p : ℝ)
          = ∑ p : {p // p ∈ S}, (x.factorization p.val : ℝ) * Real.log (p.val : ℝ) :=
            (Finset.sum_coe_sort S (fun p => (x.factorization p : ℝ) * Real.log (p : ℝ))).symm
        _ = ∑ i : Fin n, (x.factorization (q i) : ℝ) * Real.log (q i : ℝ) :=
            (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    rw [hlog_sub c (by omega) hsub_c, hlog_sub b hb hsub_b, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [bv]; push_cast; ring
  have hbv_ne : bv ≠ 0 := by
    intro h0
    have hzero : ∑ i : Fin n, (bv i : ℝ) * Real.log (q i : ℝ) = 0 := by simp [h0]
    rw [hsum_eq] at hzero
    have hlt : Real.log (b : ℝ) < Real.log (c : ℝ) :=
      Real.log_lt_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b < c))
    linarith only [hzero, hlt]
  have hbak := c_exp_archimedean_n_log_baker hn1 hq_prime hq_inj hbv_ne
  dsimp only at hbak
  rw [hsum_eq, abs_of_pos (sub_pos.mpr (Real.log_lt_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b < c))))] at hbak
  have hgap_ub : Real.log (c : ℝ) - Real.log (b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < c)) (Nat.cast_pos.mpr (by omega : 0 < b)))
    rw [Real.log_div (by exact_mod_cast (by omega : c ≠ 0)) (by exact_mod_cast (by omega : b ≠ 0))] at h1
    have h2 : (c : ℝ) / (b : ℝ) - 1 = (a : ℝ) / (b : ℝ) := by
      have hc_eq : (c : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast habc.symm
      rw [hc_eq]; field_simp [(by exact_mod_cast (by omega : b ≠ 0) : (b : ℝ) ≠ 0)]; ring
    linarith only [h1, h2]
  set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  set B_nat : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (bv i).natAbs)
  have hlog_ba : Real.log (b : ℝ) - Real.log (a : ℝ) ≤
      (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω *
        (Real.log (Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
    have hle := le_trans hbak hgap_ub
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp, Real.log_div (by exact_mod_cast (by omega : a ≠ 0)) (by exact_mod_cast (by omega : b ≠ 0))] at hlog
    linarith only [hlog]
  have hlog_cb : Real.log (c : ℝ) - Real.log (b : ℝ) ≤ 1 :=
    le_trans hgap_ub ((div_le_one (Nat.cast_pos.mpr (by omega : 0 < b))).mpr (by exact_mod_cast hab))
  have hΩ_eq : Ω = ∏ p ∈ S, Real.log (p : ℝ) := by
    dsimp only [Ω]
    calc ∏ i : Fin n, Real.log ((e i).val : ℝ) = ∏ p : {p // p ∈ S}, Real.log (p.val : ℝ) :=
          Fintype.prod_equiv e _ _ fun _ => rfl
      _ = ∏ p ∈ S, Real.log (p : ℝ) := Finset.prod_coe_sort S (fun p => Real.log (p : ℝ))
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by exact_mod_cast (hq_prime i).one_lt)
  have hpre : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤ Real.exp (2000 * E_sub) := by
    rw [hΩ_eq]; exact c_exp_baker_prefactor_subpoly hL3 hrad_bc
  have hΩ_le : Ω ≤ Real.exp (2000 * E_sub) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      one_le_pow₀ (le_trans one_lt_log_three.le (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2))))
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by nlinarith only [h1, h2]
    nlinarith only [hpre, h12, hΩ_pos]
  have hB_le : (B_nat : ℝ) ≤ 4 * max 2 (Real.log (c : ℝ)) := by
    have hsup : ∀ i : Fin n, ((bv i).natAbs : ℝ) ≤ 4 * max 2 (Real.log (c : ℝ)) := fun i => by
      have hqi2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hq_prime i).two_le
      have hlogqi : (1 : ℝ) / 2 ≤ Real.log (q i : ℝ) := by
        have he05 : Real.exp (0.5 : ℝ) ≤ 2 := by
          have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
          have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          nlinarith only [hsq, he3, Real.exp_pos (0.5 : ℝ)]
        have := Real.log_le_log (Real.exp_pos 0.5) (le_trans he05 hqi2); rw [Real.log_exp] at this; linarith only [this]
      have hfc : (c.factorization (q i) : ℝ) ≤ 2 * Real.log (c : ℝ) := by
        have h1 := Real.log_le_log (pow_pos (by exact_mod_cast (hq_prime i).pos) _)
          (by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.ordProj_dvd c (q i)) : (q i : ℝ) ^ c.factorization (q i) ≤ (c : ℝ))
        rw [Real.log_pow] at h1; nlinarith only [h1, hlogqi]
      have hfb : (b.factorization (q i) : ℝ) ≤ 2 * Real.log (c : ℝ) := by
        have h1 := Real.log_le_log (pow_pos (by exact_mod_cast (hq_prime i).pos) _)
          (by exact_mod_cast le_trans (Nat.le_of_dvd hb (Nat.ordProj_dvd b (q i))) (by omega : b ≤ c) :
            (q i : ℝ) ^ b.factorization (q i) ≤ (c : ℝ))
        rw [Real.log_pow] at h1; nlinarith only [h1, hlogqi]
      have habs : ((bv i).natAbs : ℝ) ≤ (c.factorization (q i) : ℝ) + (b.factorization (q i) : ℝ) := by
        have h1 : ((bv i).natAbs : ℝ) = |(bv i : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1]; dsimp only [bv]; push_cast
        exact le_trans (abs_sub _ _) (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])
      have hle_m : Real.log (c : ℝ) ≤ max 2 (Real.log (c : ℝ)) := le_max_right _ _
      linarith only [habs, hfc, hfb, hle_m]
    rcases max_choice 1 (Finset.univ.sup fun i : Fin n => (bv i).natAbs) with h | h
    · rw [show B_nat = 1 from h]; push_cast; linarith only [hM_bd]
    · rw [show B_nat = Finset.univ.sup fun i : Fin n => (bv i).natAbs from h]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn1⟩⟩)
        (fun i : Fin n => (bv i).natAbs)
      rw [hi]; exact hsup i
  have hW_cube := baker_W_cube_subpoly (p := 1) (B := B_nat) (n := n) (M := max 2 (Real.log (c : ℝ))) (Ω := Ω)
    hL3 hM_bd (by omega) hΩ_pos hΩ_le hB_le (card_primeFactors_le_four_log_div_log2 hL3 hrad_bc)
  simp only [Nat.cast_one, one_mul] at hW_cube
  have hW_nn : 0 ≤ (Real.log (Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
    have hnn : (0 : ℝ) ≤ Ω * (B_nat : ℝ) := by positivity
    have h1 : 0 ≤ Real.log (Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith only [hnn])
    positivity
  have hcomb : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω *
      (Real.log (Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ 3 ≤
      Real.exp (2030 * E_sub) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
    calc _ ≤ Real.exp (2000 * E_sub) * (Real.exp (30 * E_sub) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3) :=
          mul_le_mul hpre hW_cube hW_nn (Real.exp_pos _).le
      _ = Real.exp (2030 * E_sub) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have h1_le : (1 : ℝ) + Real.exp (2030 * E_sub) ≤ Real.exp (2100 * E_sub) := by
    have hE_ge1 : 1 ≤ E_sub := by
      have h1 : 1 ≤ L / L2 := by
        rw [one_le_div (by linarith only [hL2_gt1])]
        have h2 : L2 ≤ L / 2 := by dsimp only [L2, log2R, L]; rw [max_eq_right hL3]; exact log_le_half_self hL_pos
        linarith only [h2, hL3]
      have h2 := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
      linarith only [h1, h2, show L / L2 * L3 = E_sub by dsimp only [E_sub]; ring]
    have h2e : 2 ≤ Real.exp (70 * E_sub) := by
      have := Real.add_one_le_exp (70 * E_sub); linarith only [this, hE_ge1]
    have h1e : (1 : ℝ) ≤ Real.exp (2030 * E_sub) := Real.one_le_exp (by linarith only [hE_ge1])
    have hmul : 2 * Real.exp (2030 * E_sub) ≤ Real.exp (2100 * E_sub) := by
      calc 2 * Real.exp (2030 * E_sub)
          ≤ Real.exp (70 * E_sub) * Real.exp (2030 * E_sub) := mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
        _ = Real.exp (2100 * E_sub) := by rw [← Real.exp_add]; congr 1; ring
    linarith only [h1e, hmul]
  have hlogM3 : (1 : ℝ) ≤ (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := one_le_pow₀ hlogM_ge1
  have htot : Real.log (c : ℝ) - Real.log (a : ℝ) ≤
      (1 + Real.exp (2030 * E_sub)) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
    have h1 : Real.log (c : ℝ) - Real.log (a : ℝ) = (Real.log (c : ℝ) - Real.log (b : ℝ)) + (Real.log (b : ℝ) - Real.log (a : ℝ)) := by ring
    linarith only [h1, hlog_cb, hlog_ba, hcomb, hlogM3]
  exact le_trans htot (mul_le_mul_of_nonneg_right h1_le (by linarith only [hlogM3]))

/-- **정리 61.3 (`c_exp_padic_per_prime_subpoly` — 명시적 부다항식 개별 소수 $p$-진 상계)**:
$\log R \ge 3$이고 서로소 $x \pm y = z$ ($x, y \le M_{\text{val}}$, $\operatorname{rad}(xy), \operatorname{rad}(z) \le R$)의 소인수 $p \mid z$에 대해:
$$v_p(z) \log p \le \exp\!\left(2100 \cdot \frac{\log R \cdot \log_3 R}{\log_2 R}\right) \cdot p \cdot \bigl(\log(\max 2\ (\log M_{\text{val}}) + 2)\bigr)^3.$$ -/
theorem c_exp_padic_per_prime_subpoly {x y z R M_val p : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hM2 : 2 ≤ M_val)
    (hL3 : 3 ≤ Real.log (R : ℝ))
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrad_xy : rad (x * y) ≤ R) (hrad_z : rad z ≤ R)
    (hxM : x ≤ M_val) (hyM : y ≤ M_val)
    (hrel : (x : ℤ) + (y : ℤ) = (z : ℤ) ∨ (x : ℤ) - (y : ℤ) = (z : ℤ) ∨ (y : ℤ) - (x : ℤ) = (z : ℤ))
    (hp_mem : p ∈ z.primeFactors) :
    (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      Real.exp (2100 * (Real.log (R : ℝ) * log3R (R : ℝ) / log2R (R : ℝ))) * (p : ℝ) *
        (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_le_R : p ≤ R := le_trans (Nat.le_of_dvd (rad_pos z) (Finset.dvd_prod_of_mem id hp_mem)) hrad_z
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  set L3 : ℝ := log3R (R : ℝ)
  set E_sub : ℝ := L * L3 / L2
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one (R : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one (R : ℝ)
  have hE_pos : 0 < E_sub := by dsimp only [E_sub]; positivity
  have hM_bd : 2 ≤ max 2 (Real.log (M_val : ℝ)) := le_max_left 2 _
  have hlogM_ge1 : 1 ≤ Real.log (max 2 (Real.log (M_val : ℝ)) + 2) := by
    have h4 : Real.exp 1 ≤ max 2 (Real.log (M_val : ℝ)) + 2 := by linarith only [hM_bd, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  set S := (x * y).primeFactors
  by_cases hS0 : S.card = 0
  · have hxy1 : x * y = 1 := by
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hmem : q ∈ S := Nat.mem_primeFactors.mpr ⟨hq, hqd, by positivity⟩
      have := Finset.card_pos.mpr ⟨q, hmem⟩; omega
    have hx1 : x = 1 := Nat.eq_one_of_mul_eq_one_right hxy1
    have hy1 : y = 1 := Nat.eq_one_of_mul_eq_one_left hxy1
    have hz2 : z ≤ 2 := by omega
    have hpm : p ^ z.factorization p ≤ 2 := le_trans (Nat.le_of_dvd hz (Nat.ordProj_dvd z p)) hz2
    have hlog_le : (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log 2 := by
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) (by exact_mod_cast hpm : (p : ℝ) ^ z.factorization p ≤ 2)
      rwa [Real.log_pow] at h1
    have h1 : (1 : ℝ) ≤ Real.exp (2100 * E_sub) := Real.one_le_exp (by positivity)
    have h2 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
    have h3 : (1 : ℝ) ≤ (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := one_le_pow₀ hlogM_ge1
    have h12 : (1 : ℝ) ≤ Real.exp (2100 * E_sub) * (p : ℝ) := by nlinarith only [h1, h2]
    have h4 : (1 : ℝ) ≤ Real.exp (2100 * E_sub) * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by
      nlinarith only [h12, h3]
    linarith only [hlog_le, log_two_lt_one, h4]
  let n : ℕ := S.card
  have hn1 : 1 ≤ n := by omega
  let e : Fin n ≃ {q // q ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q : Fin n → ℕ := fun i => (e i).val
  have hq_prime : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).property
  have hq_inj : Function.Injective q := fun i j hij => e.injective (Subtype.ext hij)
  have hq_ne_p : ∀ i, q i ≠ p := fun i heq => by
    have hq_dvd : q i ∣ x * y := Nat.dvd_of_mem_primeFactors (e i).property
    rw [heq] at hq_dvd
    rcases hp.dvd_mul.mp hq_dvd with hdx | hdy
    · exact hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hdx hp_dvd_z)
    · exact hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hdy hp_dvd_z)
  let u : Fin n → ℕ := fun i => x.factorization (q i)
  let v : Fin n → ℕ := fun i => y.factorization (q i)
  have hsub_x : x.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right x y) (by positivity)
  have hsub_y : y.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left y x) (by positivity)
  have hprod_sub : ∀ (w : ℕ), 1 ≤ w → w.primeFactors ⊆ S →
      (w : ℤ) = ∏ i : Fin n, (q i : ℤ) ^ (w.factorization (q i)) := fun w hw hsub => by
    have h1 : w = ∏ r ∈ w.primeFactors, r ^ w.factorization r := (Nat.prod_factorization_pow_eq_self (by omega)).symm
    have h2 : (∏ r ∈ w.primeFactors, r ^ w.factorization r) = ∏ r ∈ S, r ^ w.factorization r := by
      refine Finset.prod_subset hsub fun r _ hr => ?_
      have h0 : w.factorization r = 0 := by
        by_contra hne
        have hmem : r ∈ w.factorization.support := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hmem; exact hr hmem
      simp [h0]
    conv_lhs => rw [h1, h2]
    rw [Nat.cast_prod]
    calc ∏ r ∈ S, ((r ^ w.factorization r : ℕ) : ℤ)
        = ∏ r : {r // r ∈ S}, ((r.val ^ w.factorization r.val : ℕ) : ℤ) :=
          (Finset.prod_coe_sort S (fun r => ((r ^ w.factorization r : ℕ) : ℤ))).symm
      _ = ∏ i : Fin n, ((q i ^ w.factorization (q i) : ℕ) : ℤ) := (Fintype.prod_equiv e _ _ fun _ => rfl).symm
      _ = ∏ i : Fin n, (q i : ℤ) ^ (w.factorization (q i)) := by
          refine Finset.prod_congr rfl fun i _ => by rw [Nat.cast_pow]
  have hx_prod : (x : ℤ) = ∏ i : Fin n, (q i : ℤ) ^ (u i) := hprod_sub x hx hsub_x
  have hy_prod : (y : ℤ) = ∏ i : Fin n, (q i : ℤ) ^ (v i) := hprod_sub y hy hsub_y
  have huv_ne : u ≠ v := by
    intro h0
    have hxy_eq : x = y := by
      have : (x : ℤ) = (y : ℤ) := by rw [hx_prod, hy_prod, h0]
      exact_mod_cast this
    have hx1 : x = 1 := by
      have h := hcop_xy; rw [← hxy_eq] at h; simpa [Nat.Coprime] using h
    have hy1 : y = 1 := by omega
    have hS_emp : S = ∅ := by dsimp only [S]; rw [hx1, hy1]; simp
    exact hS0 (by rw [hS_emp]; simp)
  have hq_ndvd_p : ∀ i, ¬ p ∣ q i := fun i hd =>
    hq_ne_p i ((Nat.prime_dvd_prime_iff_eq hp (hq_prime i)).mp hd).symm
  set V : ℕ := z.factorization p
  have hpm_dvd_z : ((p : ℤ) ^ V) ∣ (z : ℤ) := by exact_mod_cast Nat.ordProj_dvd z p
  set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  set B_nat : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
  have hV_bd : (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
        (Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
    rcases hrel with hadd | hsub1 | hsub2
    · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [← hx_prod, ← hy_prod, hadd]; exact hpm_dvd_z
      exact c_exp_padic_n_log_baker_sum hn1 hp hq_prime hq_inj hq_ndvd_p hdvd
    · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [← hx_prod, ← hy_prod, hsub1]; exact hpm_dvd_z
      have h1 := c_exp_padic_n_log_baker hn1 hp hq_prime hq_inj hq_ndvd_p huv_ne hdvd
      have hpow2 : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast (hq_prime i).one_lt.le)
      have hlogn_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
        pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))) _
      have hW_nn : 0 ≤ (Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
        have harg : (1 : ℝ) ≤ (p : ℝ) * Ω * (B_nat : ℝ) + 2 := by
          have : 0 ≤ (p : ℝ) * Ω * (B_nat : ℝ) := by positivity
          linarith only [this]
        have := Real.log_nonneg harg; positivity
      exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow2 hlogn_nn) (Nat.cast_nonneg p)) hΩ_nn) hW_nn)
    · have hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [← hx_prod, ← hy_prod]
        have hneg : (x : ℤ) - (y : ℤ) = -(z : ℤ) := by omega
        rw [hneg]; exact dvd_neg.mpr hpm_dvd_z
      have h1 := c_exp_padic_n_log_baker hn1 hp hq_prime hq_inj hq_ndvd_p huv_ne hdvd
      have hpow2 : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast (hq_prime i).one_lt.le)
      have hlogn_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
        pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))) _
      have hW_nn : 0 ≤ (Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
        have harg : (1 : ℝ) ≤ (p : ℝ) * Ω * (B_nat : ℝ) + 2 := by
          have : 0 ≤ (p : ℝ) * Ω * (B_nat : ℝ) := by positivity
          linarith only [this]
        have := Real.log_nonneg harg; positivity
      exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow2 hlogn_nn) (Nat.cast_nonneg p)) hΩ_nn) hW_nn)
  have hΩ_eq : Ω = ∏ r ∈ S, Real.log (r : ℝ) := by
    dsimp only [Ω]
    calc ∏ i : Fin n, Real.log ((e i).val : ℝ) = ∏ r : {r // r ∈ S}, Real.log (r.val : ℝ) :=
          Fintype.prod_equiv e _ _ fun _ => rfl
      _ = ∏ r ∈ S, Real.log (r : ℝ) := Finset.prod_coe_sort S (fun r => Real.log (r : ℝ))
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by exact_mod_cast (hq_prime i).one_lt)
  have hpre_raw : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤ Real.exp (2000 * E_sub) := by
    rw [hΩ_eq]; exact c_exp_baker_prefactor_subpoly hL3 hrad_xy
  have hpre : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤ Real.exp (2000 * E_sub) := by
    have hpow2 : (2 : ℝ) ^ (255 * n + 105) ≤ (2 : ℝ) ^ (450 * n + 130) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlogn_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      pow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))) _
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow2 hlogn_nn) hΩ_pos.le) hpre_raw
  have hΩ_le : Ω ≤ Real.exp (2000 * E_sub) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
      one_le_pow₀ (le_trans one_lt_log_three.le (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n + 2))))
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) := by nlinarith only [h1, h2]
    nlinarith only [hpre_raw, h12, hΩ_pos]
  have hB_le : (B_nat : ℝ) ≤ 4 * max 2 (Real.log (M_val : ℝ)) := by
    have hsup : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 4 * max 2 (Real.log (M_val : ℝ)) := fun i => by
      have hqi2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hq_prime i).two_le
      have hlogqi : (1 : ℝ) / 2 ≤ Real.log (q i : ℝ) := by
        have he05 : Real.exp (0.5 : ℝ) ≤ 2 := by
          have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
          have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          nlinarith only [hsq, he3, Real.exp_pos (0.5 : ℝ)]
        have := Real.log_le_log (Real.exp_pos 0.5) (le_trans he05 hqi2); rw [Real.log_exp] at this; linarith only [this]
      have hfu : (u i : ℝ) ≤ 2 * Real.log (M_val : ℝ) := by
        have h1 := Real.log_le_log (pow_pos (by exact_mod_cast (hq_prime i).pos) _)
          (by exact_mod_cast le_trans (Nat.le_of_dvd hx (Nat.ordProj_dvd x (q i))) hxM : (q i : ℝ) ^ u i ≤ (M_val : ℝ))
        rw [Real.log_pow] at h1; nlinarith only [h1, hlogqi]
      have hfv : (v i : ℝ) ≤ 2 * Real.log (M_val : ℝ) := by
        have h1 := Real.log_le_log (pow_pos (by exact_mod_cast (hq_prime i).pos) _)
          (by exact_mod_cast le_trans (Nat.le_of_dvd hy (Nat.ordProj_dvd y (q i))) hyM : (q i : ℝ) ^ v i ≤ (M_val : ℝ))
        rw [Real.log_pow] at h1; nlinarith only [h1, hlogqi]
      have habs : (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ (u i : ℝ) + (v i : ℝ) := by
        have hnat : ((u i : ℤ) - (v i : ℤ)).natAbs ≤ u i + v i := by omega
        exact_mod_cast hnat
      have hle_m : Real.log (M_val : ℝ) ≤ max 2 (Real.log (M_val : ℝ)) := le_max_right _ _
      linarith only [habs, hfu, hfv, hle_m]
    rcases max_choice 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs) with h | h
    · rw [show B_nat = 1 from h]; push_cast; linarith only [hM_bd]
    · rw [show B_nat = Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs from h]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn1⟩⟩)
        (fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
      rw [hi]; exact hsup i
  have hW_cube := baker_W_cube_subpoly (p := p) (B := B_nat) (n := n) (M := max 2 (Real.log (M_val : ℝ))) (Ω := Ω)
    hL3 hM_bd hp_le_R hΩ_pos hΩ_le hB_le (card_primeFactors_le_four_log_div_log2 hL3 hrad_xy)
  have hrew : (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
        (Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ 3 =
      ((2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
        (Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ 3 * (p : ℝ) := by ring
  rw [hrew] at hV_bd
  have hW_nn : 0 ≤ (Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
    have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B_nat : ℝ) := by positivity
    have h1 : 0 ≤ Real.log ((p : ℝ) * Ω * (B_nat : ℝ) + 2) := Real.log_nonneg (by linarith only [hnn])
    positivity
  calc (V : ℝ) * Real.log (p : ℝ)
      ≤ Real.exp (2000 * E_sub) *
          (Real.exp (30 * E_sub) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3) * (p : ℝ) :=
        le_trans hV_bd (mul_le_mul_of_nonneg_right (mul_le_mul hpre hW_cube hW_nn (Real.exp_pos _).le) (Nat.cast_nonneg p))
    _ = Real.exp (2030 * E_sub) * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by
        rw [show Real.exp (2000 * E_sub) * (Real.exp (30 * E_sub) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3) * (p : ℝ) =
            (Real.exp (2000 * E_sub) * Real.exp (30 * E_sub)) * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 by ring,
            ← Real.exp_add, show 2000 * E_sub + 30 * E_sub = 2030 * E_sub by ring]
    _ ≤ Real.exp (2100 * E_sub) * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by
        have hle : Real.exp (2030 * E_sub) ≤ Real.exp (2100 * E_sub) := Real.exp_le_exp.mpr (by linarith only [hE_pos])
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg p)) (pow_nonneg (by linarith only [hlogM_ge1]) 3)

/-- **정리 61.4 (`c_exp_smooth_part_subpoly` — 명시적 부다항식 평활부 상계)**:
서로소 $a + b = c$, $R = \operatorname{rad}(a b c)$에서 $\log R \ge 3$이면, 임의의 $Q \ge 0$에 대해:
$$\sum_{\substack{p \mid a b c \\ p \le Q}} v_p(a b c) \log p
  \le \exp\!\left(2110 \cdot \frac{\log R \cdot \log_3 R}{\log_2 R}\right) \cdot Q \cdot
    \bigl(\log(\max 2\ (\log c) + 2)\bigr)^3.$$ -/
theorem c_exp_smooth_part_subpoly {a b c : ℕ} {Q : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hL3 : 3 ≤ Real.log (rad (a * b * c) : ℝ)) (hQ : 0 ≤ Q) :
    (∑ p ∈ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q),
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)) ≤
      Real.exp (2110 * (Real.log (rad (a * b * c) : ℝ) * log3R (rad (a * b * c) : ℝ) / log2R (rad (a * b * c) : ℝ))) *
        Q * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
  set R : ℕ := rad (a * b * c)
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  set L3 : ℝ := log3R (R : ℝ)
  set E_sub : ℝ := L * L3 / L2
  have hc2 : 2 ≤ c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hL_pos : 0 < L := by linarith only [hL3]
  have hL2_gt1 : 1 < L2 := log2R_gt_one (R : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one (R : ℝ)
  have hE_pos : 0 < E_sub := by dsimp only [E_sub]; positivity
  have hper : ∀ p ∈ (a * b * c).primeFactors,
      ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ) ≤
        Real.exp (2100 * E_sub) * (p : ℝ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := fun p hp_mem => by
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ a * b * c := Nat.dvd_of_mem_primeFactors hp_mem
    rcases hp.dvd_mul.mp hpdvd with hp_ab | hp_c
    · rcases hp.dvd_mul.mp hp_ab with hp_a | hp_b
      · have hp_nb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_a h)
        have hp_nc : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hp_a h)
        have hfeq : (a * b * c).factorization p = a.factorization p := by
          rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hp_nb, Nat.factorization_eq_zero_of_not_dvd hp_nc]
        rw [hfeq]
        exact c_exp_padic_per_prime_subpoly (x := c) (y := b) (z := a) (R := R) (M_val := c) (p := p)
          (by omega) hb ha hc2 hL3 hcop_bc.symm hcop_ac.symm hcop.symm
          (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
            (Nat.primeFactors_mono ⟨a, by ring⟩ (by positivity))))
          (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
            (Nat.primeFactors_mono ⟨b * c, by ring⟩ (by positivity))))
          le_rfl (by omega) (Or.inr (Or.inl (by omega))) (Nat.mem_primeFactors.mpr ⟨hp, hp_a, by omega⟩)
      · have hp_na : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_b)
        have hp_nc : ¬ p ∣ c := fun h => hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hp_b h)
        have hfeq : (a * b * c).factorization p = b.factorization p := by
          rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nc]
        rw [hfeq]
        exact c_exp_padic_per_prime_subpoly (x := c) (y := a) (z := b) (R := R) (M_val := c) (p := p)
          (by omega) ha hb hc2 hL3 hcop_ac.symm hcop_bc.symm hcop
          (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
            (Nat.primeFactors_mono ⟨b, by ring⟩ (by positivity))))
          (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
            (Nat.primeFactors_mono ⟨a * c, by ring⟩ (by positivity))))
          le_rfl (by omega) (Or.inr (Or.inl (by omega))) (Nat.mem_primeFactors.mpr ⟨hp, hp_b, by omega⟩)
    · have hp_na : ¬ p ∣ a := fun h => hp.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hp_c)
      have hp_nb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hp_c)
      have hfeq : (a * b * c).factorization p = c.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nb]
      rw [hfeq]
      exact c_exp_padic_per_prime_subpoly (x := a) (y := b) (z := c) (R := R) (M_val := c) (p := p)
        ha hb (by omega) hc2 hL3 hcop hcop_ac hcop_bc
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨c, by ring⟩ (by positivity))))
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨a * b, by ring⟩ (by positivity))))
        (by omega) (by omega) (Or.inl (by omega)) (Nat.mem_primeFactors.mpr ⟨hp, hp_c, by omega⟩)
  have hcard_le : (((a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q)).card : ℝ) ≤ Real.exp (10 * E_sub) := by
    have h1 : (((a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q)).card : ℝ) ≤ ((a * b * c).primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have h2 : ((a * b * c).primeFactors.card : ℝ) ≤ 4 * (L / L2) := by
      have := card_primeFactors_le_four_log_div_log2 hL3 le_rfl
      linarith only [this, show 4 * L / L2 = 4 * (L / L2) by ring]
    have hLdiv_le_E : L / L2 ≤ E_sub := by
      have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
      linarith only [this, show (L / L2) * L3 = E_sub by dsimp only [E_sub]; ring]
    have h3 : 4 * (L / L2) ≤ 10 * E_sub := by linarith only [hLdiv_le_E, hE_pos]
    exact le_trans (le_trans (le_trans h1 h2) h3) (le_trans (by linarith) (Real.add_one_le_exp _))
  have hlogM_nn : 0 ≤ (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
    have h2 : (2 : ℝ) ≤ max 2 (Real.log (c : ℝ)) := le_max_left 2 _
    have := Real.log_nonneg (show (1 : ℝ) ≤ max 2 (Real.log (c : ℝ)) + 2 by linarith only [h2])
    positivity
  calc ∑ p ∈ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q),
        ((a * b * c).factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ _p ∈ (a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q),
        (Real.exp (2100 * E_sub) * Q * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_pf : p ∈ (a * b * c).primeFactors := (Finset.mem_filter.mp hp).1
        have hpQ : (p : ℝ) ≤ Q := (Finset.mem_filter.mp hp).2
        exact le_trans (hper p hp_pf)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpQ (Real.exp_pos _).le) hlogM_nn)
    _ = (((a * b * c).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Q)).card : ℝ) *
        (Real.exp (2100 * E_sub) * Q * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (10 * E_sub) * (Real.exp (2100 * E_sub) * Q * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = Real.exp (2110 * E_sub) * Q * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
        rw [show Real.exp (10 * E_sub) * (Real.exp (2100 * E_sub) * Q * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3) =
            (Real.exp (10 * E_sub) * Real.exp (2100 * E_sub)) * Q * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 by ring,
            ← Real.exp_add, show 10 * E_sub + 2100 * E_sub = 2110 * E_sub by ring]

/-! ## Section 2: 가중 비둘기집 기반 동적 소거 보조정리 (`kill_at_weighted_prime_subpoly`) -/

private lemma card_large_primes_le_subpoly {S : Finset ℕ} {R : ℕ} {α : ℝ}
    (hR : (2 : ℝ) ≤ (R : ℝ)) (hα : 0 < α)
    (hprod : ∏ q ∈ S, q ≤ R) (hbig : ∀ q ∈ S, (R : ℝ) ^ α < (q : ℝ)) :
    (S.card : ℝ) * α ≤ 1 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR])
  have h1 : ((R : ℝ) ^ α) ^ S.card ≤ (R : ℝ) := by
    calc ((R : ℝ) ^ α) ^ S.card
        = ∏ _q ∈ S, (R : ℝ) ^ α := by simp
      _ ≤ ∏ q ∈ S, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q hq => (hbig q hq).le
      _ = ((∏ q ∈ S, q : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (R : ℝ) := by exact_mod_cast hprod
  have h2 := Real.log_le_log (pow_pos (Real.rpow_pos_of_pos hR_pos α) S.card) h1
  rw [Real.log_pow, Real.log_rpow hR_pos] at h2
  nlinarith only [h2, hlogR_pos]

set_option maxHeartbeats 1600000 in
/-- **핵심 보조정리 61.5 (`kill_at_weighted_prime_subpoly` — 가중 비둘기집 소수 소거)**:
가중 비둘기집으로 선택된 우세 소인수 $p \mid z$ ($\frac{\log p}{\log R} \le \frac{2}{5} \gamma_p$, $p > R^{\varepsilon/8}$)에
$\tau = \min(\frac{1}{2}, \frac{\varepsilon}{2 \gamma_p})$와 차원 $r = O(\varepsilon^{-2})$을 적용해 모순을 도출한다! -/
private lemma kill_at_weighted_prime_subpoly
    {x y z R p : ℕ} {ε H : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (hR_eq : R = rad (x * y * z))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hH_pos : 0 < H)
    (hx_le_H : Real.log (x : ℝ) ≤ H) (hy_le_H : Real.log (y : ℝ) ≤ H) (hz_le_H : Real.log (z : ℝ) ≤ H)
    (hgap_x : H - Real.log (x : ℝ) ≤ (R : ℝ) ^ (ε / 16))
    (hgap_y : H - Real.log (y : ℝ) ≤ (R : ℝ) ^ (ε / 16))
    (hsmooth : ∑ q ∈ (x * y * z).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
        ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R : ℝ) ^ (ε / 4))
    (hp_mem : p ∈ z.primeFactors)
    (hp_big : (R : ℝ) ^ (ε / 8) < (p : ℝ))
    (hp_weighted : Real.log (p : ℝ) / Real.log (R : ℝ) ≤ (2 / 5) * (((z.factorization p : ℝ) * Real.log (p : ℝ)) / H))
    (hH_big : (R : ℝ) ^ ε < H)
    (hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    (hR_thresh :
      let γ : ℝ := ((z.factorization p : ℝ) * Real.log (p : ℝ)) / H
      let τ : ℝ := min (1 / 2) (ε / (2 * γ))
      let δ : ℝ := (τ / 5) * γ
      let K : ℕ := ⌈40 / τ⌉₊
      let η : ℝ := τ / 80
      let M_bud : ℝ := (τ * γ) / 200
      let r : ℕ := max 2 ⌈64 * (K : ℝ) / (δ / 2)⌉₊
      let M_fejer : ℕ := 32 * r ^ 2
      let B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      let C_eX : ℝ := 32 * (K : ℝ) / (ε * γ)
      let C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
      let C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
      max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) ∧
      30 / M_bud ≤ (R : ℝ) ^ (ε / 12) ∧
      (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) ∧
      (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε ∧
      (10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε ∧
      (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) ∧
      C_pig ≤ (R : ℝ) ^ (ε / 30) ∧
      (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) ∧
      C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) ∧
      H ≤ (R : ℝ)) :
    False := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_ge2]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_ge2])
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set m : ℕ := z.factorization p
  have hm_pos : 1 ≤ m := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  set γ : ℝ := ((m : ℝ) * Real.log (p : ℝ)) / H
  have hlogp_ge : (ε / 8) * Real.log (R : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hp_big
    rw [Real.log_rpow hR_pos] at h1; exact h1.le
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log (R : ℝ) := by
    have hp_dvd_R : p ∣ R := by
      rw [hR_eq]
      exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr
        ⟨hp, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp_mem) (x * y), by positivity⟩)
    exact Real.log_le_log hp_rpos (by exact_mod_cast Nat.le_of_dvd (by rw [hR_eq]; exact rad_pos _) hp_dvd_R)
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hlogp_ge
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]; rw [div_le_one hH_pos]
    have hpm_le_z : p ^ m ≤ z := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p)
    have h1 := Real.log_le_log (pow_pos hp_rpos m) (by exact_mod_cast hpm_le_z : (p : ℝ) ^ m ≤ (z : ℝ))
    rw [Real.log_pow] at h1; exact le_trans h1 hz_le_H
  have hγ_ge : (5 / 16) * ε ≤ γ := by
    have h1 : ε / 8 ≤ Real.log (p : ℝ) / Real.log (R : ℝ) := (le_div_iff₀ hlogR_pos).mpr hlogp_ge
    have h2 : ε / 8 ≤ (2 / 5) * γ := le_trans h1 hp_weighted
    linarith only [h2]
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  set τ : ℝ := min (1 / 2) (ε / (2 * γ))
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_le_frac : τ ≤ ε / (2 * γ) := min_le_right _ _
  have hτ_ge_eps2 : ε / 2 ≤ τ := by
    refine le_min (by linarith only [hε_le]) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hγ_le1, hε_pos]
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge_eps2
  set δ : ℝ := (τ / 5) * γ
  set K : ℕ := ⌈40 / τ⌉₊
  set η : ℝ := τ / 80
  set M_bud : ℝ := (τ * γ) / 200
  set r : ℕ := max 2 ⌈64 * (K : ℝ) / (δ / 2)⌉₊
  set M_fejer : ℕ := 32 * r ^ 2
  set B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 32 * (K : ℝ) / (ε * γ)
  set C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
  set C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
  rcases hR_thresh with ⟨hR_log_big, hRt1, hRt2, hRt3, hRt4, hRt5, hRt6, hRt7, hRt8, hR_H_le⟩
  change max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) at hR_log_big
  change 30 / M_bud ≤ (R : ℝ) ^ (ε / 12) at hRt1
  change (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) at hRt2
  change (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε at hRt3
  change (10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε at hRt4
  change C_pig ≤ (R : ℝ) ^ (ε / 30) at hRt6
  change (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) at hRt7
  change C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) at hRt8
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; nlinarith only [hτ_le_half, hτ_pos, hγ_le1, hγ_pos]
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 160 := by dsimp only [η]; linarith only [hτ_le_half]
  have hMbud_pos : 0 < M_bud := by positivity
  have hr_ge2 : 2 ≤ r := le_max_left _ _
  have hr_ge1 : 1 ≤ r := by omega
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_ge1
  have hB_pos : 1 ≤ B_const := le_max_left _ _
  have hK_ge_real : 40 / τ ≤ (K : ℝ) := Nat.le_ceil _
  have hK_ge80 : (80 : ℝ) ≤ (K : ℝ) := by
    have h1 : (80 : ℝ) ≤ 40 / τ := by rw [le_div_iff₀ hτ_pos]; linarith only [hτ_le_half]
    exact le_trans h1 hK_ge_real
  have hK_pos : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by linarith only [hK_ge80]
    exact_mod_cast h1
  have hCNK_ge1 : 1 ≤ C_NK := by dsimp only [C_NK]; linarith [pow_nonneg (show (0 : ℝ) ≤ 16 * (r : ℝ) / η by positivity) r]
  have hlogR_ge_1000 : 1000 / ε ≤ Real.log (R : ℝ) := le_trans (le_max_left _ _) hR_log_big
  have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) := by
    have : (1 : ℝ) ≤ 1000 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
    linarith only [hlogR_ge_1000, this]
  have hp_tau_le_R5 : (p : ℝ) ^ τ ≤ (R : ℝ) ^ (ε / 5) := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hp_rpos τ) (Real.rpow_pos_of_pos hR_pos _),
        Real.log_rpow hp_rpos, Real.log_rpow hR_pos]
    have hlogp_wt : Real.log (p : ℝ) ≤ (2 / 5) * γ * Real.log (R : ℝ) := (div_le_iff₀ hlogR_pos).mp hp_weighted
    calc τ * Real.log (p : ℝ)
        ≤ (ε / (2 * γ)) * ((2 / 5) * γ * Real.log (R : ℝ)) :=
          mul_le_mul hτ_le_frac hlogp_wt hlogp_pos.le (by positivity)
      _ = (ε / 5) * Real.log (R : ℝ) := by field_simp [hγ_pos.ne']
  have hm_ge_raw : γ * H / Real.log (R : ℝ) ≤ (m : ℝ) := by
    have h1 : γ * H = (m : ℝ) * Real.log (p : ℝ) := by dsimp only [γ]; field_simp [hH_pos.ne']
    rw [div_le_iff₀ hlogR_pos]
    exact le_trans h1.le (mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg m))
  have hm_le_raw : (m : ℝ) ≤ (8 / ε) * (H / Real.log (R : ℝ)) := by
    have h1 : (m : ℝ) * ((ε / 8) * Real.log (R : ℝ)) ≤ H :=
      le_trans (mul_le_mul_of_nonneg_left hlogp_ge (Nat.cast_nonneg m)) ((div_le_one hH_pos).mp hγ_le1)
    have h3 : (m : ℝ) ≤ H / ((ε / 8) * Real.log (R : ℝ)) := (le_div_iff₀ (by positivity)).mpr h1
    have h4 : H / ((ε / 8) * Real.log (R : ℝ)) = (8 / ε) * (H / Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hlogR_pos.ne']
    linarith only [h3, h4]
  have hm_big : 10 ^ 7 * (K : ℝ) * (r : ℝ) / η ≤ (m : ℝ) := by
    have h1 : (10 ^ 7 * (K : ℝ) * (r : ℝ) / η) * Real.log (R : ℝ) =
        γ * ((10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ)) := by
      field_simp [hγ_pos.ne', hη_pos.ne']
    have h2 : (10 ^ 7 * (K : ℝ) * (r : ℝ) / η) * Real.log (R : ℝ) ≤ γ * H := by
      rw [h1]; exact mul_le_mul_of_nonneg_left (le_trans hRt4 hH_big.le) hγ_pos.le
    exact le_trans ((le_div_iff₀ hlogR_pos).mpr h2) hm_ge_raw
  -- Split `x`, `y` into smooth (`≤ R^(ε/8)`) and large (`> R^(ε/8)`) primes:
  set Px : Finset ℕ := x.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  set Py : Finset ℕ := y.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  have hdisj_xy : Disjoint x.primeFactors y.primeFactors := by
    rw [Finset.disjoint_left]; intro q hqx hqy
    exact (Nat.prime_of_mem_primeFactors hqx).not_dvd_one
      (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqx) (Nat.dvd_of_mem_primeFactors hqy))
  have hdisj_Pxy : Disjoint Px Py := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  set Pxy : Finset ℕ := Px ∪ Py
  set a₀ : ℕ := ∏ q ∈ x.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)), q ^ x.factorization q
  set b₀ : ℕ := ∏ q ∈ y.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)), q ^ y.factorization q
  have ha0_pos : 1 ≤ a₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hb0_pos : 1 ≤ b₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hx_fact : a₀ * (∏ q ∈ Px, q ^ x.factorization q) = x := by
    dsimp only [a₀, Px]
    have hnot : x.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ)) =
        x.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)) := by
      ext q; simp only [Finset.mem_filter, not_le]
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (by omega : 0 < x))
  have hy_fact : b₀ * (∏ q ∈ Py, q ^ y.factorization q) = y := by
    dsimp only [b₀, Py]
    have hnot : y.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ)) =
        y.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)) := by
      ext q; simp only [Finset.mem_filter, not_le]
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (by omega : 0 < y))
  have hp_ndvd_x : ¬ p ∣ x := fun hd => hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_y : ¬ p ∣ y := fun hd => hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_a0 : ¬ p ∣ a₀ := fun hd => hp_ndvd_x (dvd_trans hd ⟨_, hx_fact.symm⟩)
  have hp_ndvd_b0 : ¬ p ∣ b₀ := fun hd => hp_ndvd_y (dvd_trans hd ⟨_, hy_fact.symm⟩)
  have hlog_a0b0_le : Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ (R : ℝ) ^ (ε / 4) := by
    set Sx := x.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    set Sy := y.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    set Sabc := (x * y * z).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    have hloga0 : Real.log (a₀ : ℝ) = ∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [a₀]; push_cast
      rw [Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    have hlogb0 : Real.log (b₀ : ℝ) = ∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [b₀]; push_cast
      rw [Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)), hloga0, hlogb0]
    have hSx_sub : Sx ⊆ Sabc := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqx, hqle⟩
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) hqx, hqle⟩
    have hSy_sub : Sy ⊆ Sabc := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqy, hqle⟩
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) hqy, hqle⟩
    have hdisj_Sxy : Disjoint Sx Sy := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_le : (∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ)) ≤
        ∑ q ∈ Sabc, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) := by
      have h1 : ∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Sx, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr ⟨y * z, by ring⟩ q)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
      have h2 : ∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr ⟨x * z, by ring⟩ q)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
      calc _ ≤ (∑ q ∈ Sx, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ)) +
              (∑ q ∈ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ)) := by linarith only [h1, h2]
        _ = ∑ q ∈ Sx ∪ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) := (Finset.sum_union hdisj_Sxy).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSx_sub hSy_sub) fun q hq _ =>
            mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
    exact le_trans hsum_le hsmooth
  have hPxy_prod_le : ∏ q ∈ Pxy, q ≤ R := by
    rw [hR_eq]
    have hsub : Pxy ⊆ (x * y * z).primeFactors := Finset.union_subset
      (fun q hq => Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
      (fun q hq => Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
    exact Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  have hPxy_card_le : (Pxy.card : ℝ) ≤ 8 / ε := by
    have h1 := card_large_primes_le_subpoly hR_ge2 (by positivity : (0 : ℝ) < ε / 8) hPxy_prod_le
      (fun q hq => by rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).2)
    rw [le_div_iff₀ hε_pos]; linarith only [h1]
  have hPxy_sum_big : H ≤ ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
    have hlogx : Real.log (x : ℝ) = Real.log (a₀ : ℝ) + ∑ q ∈ Px, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
      conv_lhs => rw [← hx_fact]
      push_cast
      rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0))
            (Finset.prod_pos fun q hq => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne',
          Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      congr 1; refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    have hlogy : Real.log (y : ℝ) = Real.log (b₀ : ℝ) + ∑ q ∈ Py, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
      conv_lhs => rw [← hy_fact]
      push_cast
      rw [Real.log_mul (by exact_mod_cast (by omega : b₀ ≠ 0))
            (Finset.prod_pos fun q hq => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne',
          Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      congr 1; refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    have hlog_xy : Real.log (x : ℝ) + Real.log (y : ℝ) =
        Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
      rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)),
          hlogx, hlogy, Finset.sum_union hdisj_Pxy]
      have hPx_eq : ∑ q ∈ Px, (x.factorization q : ℝ) * Real.log (q : ℝ) =
          ∑ q ∈ Px, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqy : y.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hd)
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]
      have hPy_eq : ∑ q ∈ Py, (y.factorization q : ℝ) * Real.log (q : ℝ) =
          ∑ q ∈ Py, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqx : x.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]
      rw [hPx_eq, hPy_eq]; ring
    have herr_le : 2 * (R : ℝ) ^ (ε / 16) + (R : ℝ) ^ (ε / 4) ≤ H := by
      have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have hmb : M_bud ≤ 1 := by dsimp only [M_bud]; nlinarith only [hτ_le_half, hτ_pos, hγ_le1, hγ_pos]
      have h3le : (3 : ℝ) ≤ (R : ℝ) ^ (ε / 12) := le_trans (by
        have : (1 : ℝ) ≤ 10 / M_bud := (one_le_div hMbud_pos).mpr (by linarith only [hmb])
        linarith only [this, show 30 / M_bud = 3 * (10 / M_bud) by ring]) hRt1
      have h3 : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ ε := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      calc 2 * (R : ℝ) ^ (ε / 16) + (R : ℝ) ^ (ε / 4)
          ≤ 3 * (R : ℝ) ^ (ε / 4) := by linarith only [h1]
        _ ≤ (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right h3le (by positivity)
        _ ≤ (R : ℝ) ^ ε := h3
        _ ≤ H := hH_big.le
    linarith only [hlog_xy, hgap_x, hgap_y, hlog_a0b0_le, herr_le]
  have hPxy_ne : Pxy.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hPxy_sum_big; linarith only [hPxy_sum_big, hH_pos]
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    Finset.exists_max_image Pxy (fun q => ((x * y).factorization q : ℝ) * Real.log (q : ℝ)) hPxy_ne
  have hq₀_big : (ε / 8) * H ≤ ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by
    have hsum_le : ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (Pxy.card : ℝ) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
      calc _ ≤ ∑ _q ∈ Pxy, (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) :=
            Finset.sum_le_sum fun q hq => hq₀_max q hq
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := le_trans hPxy_sum_big (le_trans hsum_le (mul_le_mul_of_nonneg_right hPxy_card_le
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        have hq0p : q₀.Prime := by
          rcases Finset.mem_union.mp hq₀_mem with h | h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
        exact_mod_cast hq0p.one_lt.le)))))
    have h1 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ ε / 8 by positivity)
    have h2 : (ε / 8) * ((8 / ε) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ))) =
        ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by field_simp [hε_pos.ne']
    linarith only [h1, h2]
  set s : ℕ := Pxy.card
  have hs_pos : 1 ≤ s := Finset.card_pos.mpr hPxy_ne
  have hs_le_ceil : s - 1 ≤ ⌈8 / ε⌉₊ := by
    have h1 : (s : ℝ) ≤ (⌈8 / ε⌉₊ : ℝ) := le_trans hPxy_card_le (Nat.le_ceil _)
    have h2 : s ≤ ⌈8 / ε⌉₊ := by exact_mod_cast h1
    omega
  set Pxy_rest : Finset ℕ := Pxy.erase q₀
  have hrest_card : Pxy_rest.card = s - 1 := Finset.card_erase_of_mem hq₀_mem
  let emb_rest : Fin (s - 1) ≃ {q // q ∈ Pxy_rest} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
  let q_fn : Fin s → ℕ := fun k => if hk : k.val = 0 then q₀ else (emb_rest ⟨k.val - 1, by omega⟩).val
  have hq0_eq : q_fn ⟨0, hs_pos⟩ = q₀ := by simp [q_fn]
  have hq_mem : ∀ k : Fin s, q_fn k ∈ Pxy := fun k => by
    dsimp only [q_fn]; split_ifs with hk
    · exact hq₀_mem
    · exact Finset.mem_of_mem_erase (emb_rest ⟨k.val - 1, by omega⟩).property
  have hq_inj : Function.Injective q_fn := fun k₁ k₂ h => by
    dsimp only [q_fn] at h
    split_ifs at h with h1 h2
    · exact Fin.ext (by omega)
    · exfalso; exact (Finset.mem_erase.mp (emb_rest ⟨k₂.val - 1, by omega⟩).property).1 h.symm
    · exfalso; exact (Finset.mem_erase.mp (emb_rest ⟨k₁.val - 1, by omega⟩).property).1 h
    · have heq := emb_rest.injective (Subtype.ext h)
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
  have hq_surj : Finset.univ.image q_fn = Pxy := by
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩; exact hq_mem k
    · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
  have hq_prime : ∀ k : Fin s, (q_fn k).Prime := fun k => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hq_ne_p : ∀ k : Fin s, q_fn k ≠ p := fun k heq => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact hp_ndvd_x (heq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    · exact hp_ndvd_y (heq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  let σ_fn : Fin s → ℤ := fun k => if q_fn k ∈ Px then 1 else -1
  have hσ_fn : ∀ k : Fin s, σ_fn k = 1 ∨ σ_fn k = -1 := fun k => by dsimp only [σ_fn]; split_ifs <;> simp
  let e_fn : Fin s → ℕ := fun k => (x * y).factorization (q_fn k)
  have he_pos : ∀ k : Fin s, 1 ≤ e_fn k := fun k => by
    dsimp only [e_fn]
    refine Nat.Prime.factorization_pos_of_dvd (hq_prime k) (by positivity) ?_
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) y
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) x
  have hq0_big_R : (R : ℝ) ^ (ε / 8) < (q₀ : ℝ) := by
    rcases Finset.mem_union.mp hq₀_mem with h | h <;> exact (Finset.mem_filter.mp h).2
  have hlog_q0_ge : (ε / 8) * Real.log (R : ℝ) ≤ Real.log (q₀ : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hq0_big_R
    rw [Real.log_rpow hR_pos] at h1; exact h1.le
  have hlog_q0_le : Real.log (q₀ : ℝ) ≤ Real.log (R : ℝ) := by
    have hq0_dvd : q₀ ∣ R := by
      have h1 : q₀ ∣ ∏ q ∈ Pxy, q := Finset.dvd_prod_of_mem id hq₀_mem
      have hsub : Pxy ⊆ (x * y * z).primeFactors := Finset.union_subset
        (fun q hq => Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
        (fun q hq => Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
      exact dvd_trans h1 (by rw [hR_eq]; exact Finset.prod_dvd_prod_of_subset _ _ id hsub)
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    exact Real.log_le_log (by exact_mod_cast hq0p.pos) (by exact_mod_cast Nat.le_of_dvd (by rw [hR_eq]; exact rad_pos _) hq0_dvd)
  set e₀ : ℕ := e_fn ⟨0, hs_pos⟩
  have he0_pos : 1 ≤ e₀ := he_pos ⟨0, hs_pos⟩
  have he0_big : (ε / 8) * H / Real.log (R : ℝ) ≤ (e₀ : ℝ) := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    rw [he0_eq, div_le_iff₀ hlogR_pos]
    exact le_trans hq₀_big (mul_le_mul_of_nonneg_left hlog_q0_le (Nat.cast_nonneg _))
  have he0_le : (e₀ : ℝ) ≤ (16 / ε) * (H / Real.log (R : ℝ)) := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    have hpow_le : q₀ ^ e₀ ≤ x * y := by
      rw [he0_eq]; exact Nat.le_of_dvd (by positivity) (Nat.ordProj_dvd (x * y) q₀)
    have hlog_le : (e₀ : ℝ) * Real.log (q₀ : ℝ) ≤ 2 * H := by
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hq0p.pos) e₀)
        (by exact_mod_cast hpow_le : (q₀ : ℝ) ^ e₀ ≤ ((x * y : ℕ) : ℝ))
      rw [Real.log_pow, Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))] at h1
      linarith only [h1, hx_le_H, hy_le_H]
    have h2 : (e₀ : ℝ) * ((ε / 8) * Real.log (R : ℝ)) ≤ 2 * H :=
      le_trans (mul_le_mul_of_nonneg_left hlog_q0_ge (Nat.cast_nonneg e₀)) hlog_le
    have h3 : (e₀ : ℝ) ≤ (2 * H) / ((ε / 8) * Real.log (R : ℝ)) := (le_div_iff₀ (by positivity)).mpr h2
    have h4 : (2 * H) / ((ε / 8) * Real.log (R : ℝ)) = (16 / ε) * (H / Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hlogR_pos.ne']; ring
    linarith only [h3, h4]
  set D₁ : ℕ := max 1 ⌈η * (m : ℝ) / 4⌉₊
  have hD1_pos : 1 ≤ D₁ := le_max_left _ _
  set D₀ : ℕ := m + D₁
  set D_tot : ℕ := D₀ + D₁
  have hD1_ge_2r : 2 * (r : ℝ) ≤ (D₁ : ℝ) := by
    have h1 : η * (m : ℝ) / 4 ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈η * (m : ℝ) / 4⌉₊)
    have h2 : 250 * (r : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      nlinarith only [hm1, hsimp, hK_ge80, hr_rpos]
    linarith only [h1, h2, hr_rpos]
  have hD1_le : (D₁ : ℝ) ≤ η * (m : ℝ) / 2 := by
    have h2 : (1 : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      nlinarith only [hm1, hsimp, hK_ge80, hr1]
    have hceil_ge1 : 1 ≤ ⌈η * (m : ℝ) / 4⌉₊ := by exact_mod_cast le_trans h2 (Nat.le_ceil _)
    rw [show D₁ = ⌈η * (m : ℝ) / 4⌉₊ from max_eq_right hceil_ge1]
    have h1 : (⌈η * (m : ℝ) / 4⌉₊ : ℝ) ≤ η * (m : ℝ) / 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hDtot_le : (D_tot : ℝ) ≤ (1 + η) * (m : ℝ) := by dsimp only [D_tot, D₀]; push_cast; linarith only [hD1_le]
  set X : ℕ := D_tot / K
  have hX_ge_1e6 : 10 ^ 6 ≤ X := by
    have hDtot_ge : (10 ^ 6 : ℝ) * (K : ℝ) ≤ (D_tot : ℝ) := by
      have hm1 : (10 ^ 6 : ℝ) * (K : ℝ) ≤ (m : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
        have hmul : (10 ^ 6 : ℝ) * (K : ℝ) ≤ 10 ^ 7 * (K : ℝ) * (r : ℝ) / η := by
          rw [le_div_iff₀ hη_pos]; nlinarith only [hK_ge80, hr1, hη_pos, hη_le]
        exact le_trans hmul hm_big
      have hle : (m : ℝ) ≤ (D_tot : ℝ) := by
        dsimp only [D_tot, D₀]; push_cast
        have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg D₁
        linarith only [hD1_nn]
      exact le_trans hm1 hle
    have hnat : 10 ^ 6 * K ≤ D_tot := by exact_mod_cast hDtot_ge
    exact (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr hnat
  have hX_ge_div2K : (γ / (2 * (K : ℝ))) * (H / Real.log (R : ℝ)) ≤ (X : ℝ) := by
    have hdiv_add : D_tot ≤ K * X + K := by
      have h1 := Nat.div_add_mod D_tot K
      have h2 := Nat.mod_lt D_tot (by omega : 0 < K)
      change K * X + D_tot % K = D_tot at h1
      omega
    have hr1 : (D_tot : ℝ) ≤ (K : ℝ) * (X : ℝ) + (K : ℝ) := by exact_mod_cast hdiv_add
    have hK_le : (K : ℝ) ≤ (K : ℝ) * (X : ℝ) := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      nlinarith only [hK_ge80, hX1]
    have hD_le_2KX : (D_tot : ℝ) ≤ 2 * (K : ℝ) * (X : ℝ) := by linarith only [hr1, hK_le]
    have hm_le_D : (m : ℝ) ≤ (D_tot : ℝ) := by
      dsimp only [D_tot, D₀]; push_cast
      have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg D₁
      linarith only [hD1_nn]
    have h1 : γ * (H / Real.log (R : ℝ)) ≤ 2 * (K : ℝ) * (X : ℝ) := by
      calc γ * (H / Real.log (R : ℝ)) = γ * H / Real.log (R : ℝ) := by ring
        _ ≤ (m : ℝ) := hm_ge_raw
        _ ≤ (D_tot : ℝ) := hm_le_D
        _ ≤ 2 * (K : ℝ) * (X : ℝ) := hD_le_2KX
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
    have hsimp : (2 * (K : ℝ) * (X : ℝ)) / (2 * (K : ℝ)) = (X : ℝ) := by
      have hK_ne : (K : ℝ) ≠ 0 := by linarith only [hK_ge80]
      field_simp [hK_ne]
    linarith only [h2, hsimp, show γ * (H / Real.log (R : ℝ)) / (2 * (K : ℝ)) =
      (γ / (2 * (K : ℝ))) * (H / Real.log (R : ℝ)) by ring]
  have he0_le_CeX : (e₀ : ℝ) ≤ C_eX * (X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hX_ge_div2K (show (0 : ℝ) ≤ C_eX by positivity)
    have hsimp : C_eX * ((γ / (2 * (K : ℝ))) * (H / Real.log (R : ℝ))) = (16 / ε) * (H / Real.log (R : ℝ)) := by
      have hK_ne : (K : ℝ) ≠ 0 := by linarith only [hK_ge80]
      dsimp only [C_eX]; field_simp [hK_ne, hε_pos.ne', hγ_pos.ne']; ring
    linarith only [he0_le, h1, hsimp]
  set Q : ℕ := ⌊(p : ℝ) ^ (1 - τ)⌋₊
  have hp_pow_tau : (8 : ℝ) ≤ (p : ℝ) ^ τ := by
    have h1 : (R : ℝ) ^ (ε ^ 2 / 16) = ((R : ℝ) ^ (ε / 8)) ^ (ε / 2) := by
      rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
    have h2 : ((R : ℝ) ^ (ε / 8)) ^ (ε / 2) ≤ (p : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hp_big.le (by positivity)
    have h3 : (p : ℝ) ^ (ε / 2) ≤ (p : ℝ) ^ τ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hτ_ge_eps2
    linarith only [hRt5, h1, h2, h3]
  have hp_pow_main : (8 : ℝ) ≤ (p : ℝ) ^ (1 - τ) := by
    have h1 : (p : ℝ) ^ τ ≤ (p : ℝ) ^ (1 - τ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith only [hτ_le_half])
    exact le_trans hp_pow_tau h1
  have hQ_ge7 : 7 ≤ Q := by
    have h1 : (7 : ℝ) ≤ (p : ℝ) ^ (1 - τ) - 1 := by linarith only [hp_pow_main]
    have h2 : (p : ℝ) ^ (1 - τ) - 1 < (Q : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - τ)); linarith only [this]
    exact_mod_cast (lt_of_le_of_lt h1 h2).le
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_le_rpow : (Q : ℝ) ≤ (p : ℝ) ^ (1 - τ) := Nat.floor_le (by positivity)
  have hQ_lt_p : Q < p := by
    have hprod : (p : ℝ) ^ (1 - τ) * (p : ℝ) ^ τ = (p : ℝ) := by rw [← Real.rpow_add hp_rpos]; simp
    exact_mod_cast (by nlinarith only [hQ_le_rpow, hprod, hp_pow_tau, hp_pow_main] : (Q : ℝ) < (p : ℝ))
  have hlogQ_le : Real.log (Q : ℝ) ≤ (1 - τ) * Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_le_rpow
    rwa [Real.log_rpow hp_rpos] at h1
  set N_fib : ℕ := ⌈(R : ℝ) ^ (ε / 10)⌉₊
  have hNfib_pos : 1 ≤ N_fib := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hNfib_le : (N_fib : ℝ) ≤ 2 * (R : ℝ) ^ (ε / 10) := by
    have h1 : (N_fib : ℝ) ≤ (R : ℝ) ^ (ε / 10) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    linarith only [h1, h2]
  set U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)⌉₊ + 2
  have hU_le_R3 : (U_cnt : ℝ) ≤ (R : ℝ) ^ (ε / 3) := by
    have h1 : (U_cnt : ℝ) ≤ 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 3 := by
      dsimp only [U_cnt]; push_cast
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) by positivity)).le
      linarith only [this]
    have hpow_add : (R : ℝ) ^ (ε / 10) * (R : ℝ) ^ (ε / 5) = (R : ℝ) ^ (3 * ε / 10) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have hpow_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ (3 * ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    have h2 : 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) ≤
        64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (R : ℝ) ^ (3 * ε / 10) := by
      calc 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)
          ≤ 32 * (2 * (R : ℝ) ^ (ε / 10)) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) := by
            have hnn : 0 ≤ (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) := by positivity
            nlinarith only [hNfib_le, hnn]
        _ = 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * ((R : ℝ) ^ (ε / 10) * (R : ℝ) ^ (ε / 5)) := by ring
        _ = 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (R : ℝ) ^ (3 * ε / 10) := by rw [hpow_add]
    have h3 : (U_cnt : ℝ) ≤ C_pig * (R : ℝ) ^ (3 * ε / 10) := by
      dsimp only [C_pig]; nlinarith only [h1, h2, hpow_ge1]
    calc (U_cnt : ℝ) ≤ C_pig * (R : ℝ) ^ (3 * ε / 10) := h3
      _ ≤ (R : ℝ) ^ (ε / 30) * (R : ℝ) ^ (3 * ε / 10) := mul_le_mul_of_nonneg_right hRt6 (by positivity)
      _ = (R : ℝ) ^ (ε / 3) := by rw [← Real.rpow_add hR_pos]; congr 1; ring
  have hpigeon : N_fib * ((p - 1) * B_const ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2) := by
    have hQ4 : (p : ℝ) ^ (1 - τ) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have hnat : Q ≤ 4 * ((Q - Q / 2 + 1) / 2) := by omega
      have hr1 : (Q : ℝ) ≤ 4 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hQ_gt : (p : ℝ) ^ (1 - τ) / 2 ≤ (Q : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - τ)); linarith only [hlt, hp_pow_main]
      linarith only [hQ_gt, hr1]
    have hp_le : (p : ℝ) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (R : ℝ) ^ (ε / 5) := by
      have hprod : (p : ℝ) = (p : ℝ) ^ (1 - τ) * (p : ℝ) ^ τ := by rw [← Real.rpow_add hp_rpos]; simp
      rw [hprod]; exact mul_le_mul hQ4 hp_tau_le_R5 (by positivity) (by positivity)
    have hB_mono : (B_const : ℝ) ^ (s - 1) ≤ (B_const : ℝ) ^ (⌈8 / ε⌉₊) :=
      pow_le_pow_right₀ (by exact_mod_cast hB_pos) hs_le_ceil
    have hU_gt : 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) < (U_cnt : ℝ) := by
      dsimp only [U_cnt]; push_cast
      have := Nat.le_ceil (32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊))
      linarith only [this]
    have hQdiv_pos : (0 : ℝ) < (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have : 1 ≤ (Q - Q / 2 + 1) / 2 := by omega
      exact_mod_cast this
    have hr_lt : ((N_fib * ((p - 1) * B_const ^ (s - 1)) : ℕ) : ℝ) < ((U_cnt * ((Q - Q / 2 + 1) / 2) : ℕ) : ℝ) := by
      push_cast
      have hpm1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      calc (N_fib : ℝ) * (((p - 1 : ℕ) : ℝ) * (B_const : ℝ) ^ (s - 1))
          ≤ (N_fib : ℝ) * ((p : ℝ) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpm1 hB_mono (by positivity) (by positivity)) (Nat.cast_nonneg _)
        _ ≤ (N_fib : ℝ) * ((8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (R : ℝ) ^ (ε / 5)) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_le (by positivity)) (Nat.cast_nonneg _)
        _ = (8 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by ring
        _ ≤ (32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
            have hnn : 0 ≤ (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by positivity
            linarith only [hnn]
        _ < (U_cnt : ℝ) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hU_gt hQdiv_pos
    exact_mod_cast hr_lt
  obtain ⟨H_fib, d₀, v_fib, d_fib, hHfib_ne, hHfib_card, hHfib_sub, hd0_lo, hd0_hi, hd_Icc_fib,
      _hv_k0_fib, hbuck_fib, hβ_fib⟩ :=
    exists_collision_fiber_subexp hs_pos hp hq_prime hq_inj hq_ne_p hσ_fn he_pos
      hB_pos hQ_ge2 hQ_lt_p hNfib_pos hpigeon
  have hMU_lt : 2 * M_fejer * U_cnt < e₀ := by
    have h1 : (2 * (M_fejer : ℝ)) * ((8 / ε) * Real.log (R : ℝ)) < (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 < (16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) := by positivity
      linarith only [hRt7, hpos]
    have h2 : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have h3 : (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ)) < H := by
      calc (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ))
          = ((2 * (M_fejer : ℝ)) * ((8 / ε) * Real.log (R : ℝ))) * (U_cnt : ℝ) := by ring
        _ < (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) := by
            have hU_pos : (0 : ℝ) < (U_cnt : ℝ) := by dsimp only [U_cnt]; positivity
            calc _ < (R : ℝ) ^ (ε / 6) * (U_cnt : ℝ) := mul_lt_mul_of_pos_right h1 hU_pos
              _ ≤ (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) := mul_le_mul_of_nonneg_left hU_le_R3 (by positivity)
        _ ≤ (R : ℝ) ^ ε := h2
        _ < H := hH_big
    have h4 : (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) < (ε / 8) * H / Real.log (R : ℝ) := by
      rw [lt_div_iff₀ hlogR_pos]
      have hmul := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < ε / 8 by positivity)
      have hsimp : (ε / 8) * ((2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ))) =
          (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * Real.log (R : ℝ) := by field_simp [hε_pos.ne']
      linarith only [hmul, hsimp]
    have h5 : ((2 * M_fejer * U_cnt : ℕ) : ℝ) < (e₀ : ℝ) := by push_cast; exact lt_of_lt_of_le h4 he0_big
    exact_mod_cast h5
  have hN_big_fejer :
      64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ) <
      (H_fib.card : ℝ) * (X : ℝ) := by
    have hH_le_U : H_fib.card ≤ U_cnt := by
      have hsub : H_fib ⊆ Finset.Icc 1 U_cnt := fun h hh => Finset.mem_Icc.mpr (hHfib_sub h hh)
      calc H_fib.card ≤ (Finset.Icc 1 U_cnt).card := Finset.card_le_card hsub
        _ = U_cnt := by rw [Nat.card_Icc]; omega
    have hlogH_le : Real.log (H_fib.card : ℝ) ≤ Real.log (R : ℝ) := by
      have hle_R : (H_fib.card : ℝ) ≤ (R : ℝ) := by
        calc (H_fib.card : ℝ) ≤ (U_cnt : ℝ) := by exact_mod_cast hH_le_U
          _ ≤ (R : ℝ) ^ (ε / 3) := hU_le_R3
          _ ≤ (R : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_le])
          _ = (R : ℝ) := Real.rpow_one _
      exact Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hHfib_ne) hle_R
    have hlogX_le : Real.log (X : ℝ) ≤ Real.log (R : ℝ) := by
      have hX_le_R : (X : ℝ) ≤ (R : ℝ) := by
        have hX_le_D : (X : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast Nat.div_le_self D_tot K
        have hD_le_2m : (D_tot : ℝ) ≤ 2 * (m : ℝ) := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith only [hDtot_le, hη_le, hm_nn]
        have h16_le : 16 / ε ≤ Real.log (R : ℝ) := by
          have h16 : 16 / ε ≤ 1000 / ε := div_le_div_of_nonneg_right (by norm_num) hε_pos.le
          linarith only [hlogR_ge_1000, h16]
        have h2m_le : 2 * (m : ℝ) ≤ H := by
          calc 2 * (m : ℝ) ≤ 2 * ((8 / ε) * (H / Real.log (R : ℝ))) := mul_le_mul_of_nonneg_left hm_le_raw (by norm_num)
            _ = ((16 / ε) / Real.log (R : ℝ)) * H := by ring
            _ ≤ 1 * H := mul_le_mul_of_nonneg_right ((div_le_one hlogR_pos).mpr h16_le) hH_pos.le
            _ = H := one_mul _
        linarith only [hX_le_D, hD_le_2m, h2m_le, hR_H_le]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) hX_le_R
    have h2logH : 2 + Real.log (H_fib.card : ℝ) ≤ 3 * Real.log (R : ℝ) := by linarith only [hlogH_le, hlogR_ge1]
    have hX_rpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hinner : (X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ)) ≤
        (1 + 12 * C_eX) * Real.log (R : ℝ) * (X : ℝ) := by
      have h1 : 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ)) ≤ 4 * (C_eX * (X : ℝ)) * (3 * Real.log (R : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he0_le_CeX (by norm_num)) h2logH
          (by have := Real.log_nonneg (show (1 : ℝ) ≤ (H_fib.card : ℝ) by exact_mod_cast Finset.card_pos.mpr hHfib_ne); linarith only [this])
          (by positivity)
      have h2 : (X : ℝ) ≤ Real.log (R : ℝ) * (X : ℝ) := by nlinarith only [hlogR_ge1, hX_rpos]
      linarith only [h1, h2, show 4 * (C_eX * (X : ℝ)) * (3 * Real.log (R : ℝ)) = 12 * C_eX * Real.log (R : ℝ) * (X : ℝ) by ring]
    have hH_ge_R10 : (R : ℝ) ^ (ε / 10) ≤ (H_fib.card : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hHfib_card)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc 64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ)
        ≤ 64 * (M_fejer : ℝ) ^ 2 * ((1 + 12 * C_eX) * Real.log (R : ℝ) * (X : ℝ)) * Real.log (R : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinner (by positivity)) hlogX_le hlogX_nn (by positivity)
      _ = (C_fejer * (Real.log (R : ℝ)) ^ 2) * (X : ℝ) := by dsimp only [C_fejer]; ring
      _ < (R : ℝ) ^ (ε / 10) * (X : ℝ) := mul_lt_mul_of_pos_right hRt8 hX_rpos
      _ ≤ (H_fib.card : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hH_ge_R10 hX_rpos.le
  obtain ⟨q_aux, hqaux_mem, hqaux_hit⟩ :=
    exists_prime_hit_all_buckets hr_ge2 he0_pos hX_ge_1e6 H_fib hHfib_ne hHfib_sub hMU_lt hN_big_fejer
  have hqaux_pr : q_aux.Prime := (Finset.mem_filter.mp hqaux_mem).2
  have hqaux_Icc : X / 16 + 1 ≤ q_aux ∧ q_aux ≤ X := Finset.mem_Icc.mp (Finset.mem_filter.mp hqaux_mem).1
  choose h_sel hh_sel_mem hh_sel_lo hh_sel_hi using hqaux_hit
  set L : ℕ := D_tot + q_aux + 1
  have hL_ge2 : 2 ≤ L := by omega
  have hξ_max_le_R2 : (U_cnt : ℝ) / (e₀ : ℝ) ≤ (R : ℝ) ^ (-(ε / 2)) := by
    have h1 : (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 ≤ (2 * (M_fejer : ℝ) + 16 / (ε * δ)) * (8 / ε) * Real.log (R : ℝ) := by positivity
      linarith only [hRt7, hpos]
    have hpow : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) = (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    rw [div_le_iff₀ he0_rpos]
    have h2 : (U_cnt : ℝ) ≤ (R : ℝ) ^ (-(ε / 2)) * ((ε / 8) * H / Real.log (R : ℝ)) := by
      rw [show (R : ℝ) ^ (-(ε / 2)) * ((ε / 8) * H / Real.log (R : ℝ)) =
          ((R : ℝ) ^ (-(ε / 2)) * H) / ((8 / ε) * Real.log (R : ℝ)) by field_simp [hε_pos.ne', hlogR_pos.ne'],
          le_div_iff₀ (by positivity)]
      calc (U_cnt : ℝ) * ((8 / ε) * Real.log (R : ℝ))
          ≤ (R : ℝ) ^ (ε / 3) * (R : ℝ) ^ (ε / 6) := mul_le_mul hU_le_R3 h1 (by positivity) (by positivity)
        _ = (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε := by linarith only [hpow]
        _ ≤ (R : ℝ) ^ (-(ε / 2)) * H := mul_le_mul_of_nonneg_left hH_big.le (by positivity)
    exact le_trans h2 (mul_le_mul_of_nonneg_left he0_big (by positivity))
  have hξ_max_le_δhalf : (U_cnt : ℝ) / (e₀ : ℝ) ≤ δ / 2 := by
    have h1 : (2 / δ) * ((8 / ε) * Real.log (R : ℝ)) ≤ (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 ≤ (2 * (M_fejer : ℝ) + 1) * (8 / ε) * Real.log (R : ℝ) := by positivity
      have h2le : 2 / δ ≤ 16 / (ε * δ) := by
        rw [div_le_div_iff₀ hδ_pos (by positivity)]
        have : 2 * ε ≤ 16 := by linarith only [hε_le]
        nlinarith only [this, hδ_pos]
      have h3 : (2 / δ) * ((8 / ε) * Real.log (R : ℝ)) ≤ (16 / (ε * δ)) * ((8 / ε) * Real.log (R : ℝ)) :=
        mul_le_mul_of_nonneg_right h2le (by positivity)
      linarith only [hRt7, hpos, h3]
    have hpow : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    rw [div_le_iff₀ he0_rpos]
    have h2 : (U_cnt : ℝ) ≤ (δ / 2) * ((ε / 8) * H / Real.log (R : ℝ)) := by
      rw [show (δ / 2) * ((ε / 8) * H / Real.log (R : ℝ)) =
          H / ((2 / δ) * ((8 / ε) * Real.log (R : ℝ))) by field_simp [hδ_pos.ne', hε_pos.ne', hlogR_pos.ne'],
          le_div_iff₀ (by positivity)]
      calc (U_cnt : ℝ) * ((2 / δ) * ((8 / ε) * Real.log (R : ℝ)))
          ≤ (R : ℝ) ^ (ε / 3) * (R : ℝ) ^ (ε / 6) := mul_le_mul hU_le_R3 h1 (by positivity) (by positivity)
        _ ≤ (R : ℝ) ^ ε := by linarith only [hpow]
        _ ≤ H := hH_big.le
    exact le_trans h2 (mul_le_mul_of_nonneg_left he0_big (by positivity))
  have hpoly_zf :
      let ξ : Fin r → ℝ := fun t => (h_sel t : ℝ) / (e₀ : ℝ)
      ∀ P : MvPolynomial (Fin r) ℚ, P ≠ 0 → P.totalDegree < (m + D₁) + D₁ →
        ∃ j ∈ simplexR r (L - 1),
          Int.fract (∑ t : Fin r, ξ t * (j t : ℝ)) ≤ δ - ξ ⟨0, hr_ge1⟩ ∧
          MvPolynomial.eval (fun t => (j t : ℚ)) P ≠ 0 := by
    intro ξ P hP0 hPdeg
    have hL1 : L - 1 = D_tot + q_aux := by dsimp only [L]; omega
    rw [hL1]
    set δ' : ℝ := δ - ξ ⟨0, hr_ge1⟩
    set Δ : ℝ := 2 / (r : ℝ)
    have hξ0_le : ξ ⟨0, hr_ge1⟩ ≤ δ / 2 := by
      have hle : ξ ⟨0, hr_ge1⟩ ≤ (U_cnt : ℝ) / (e₀ : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (hHfib_sub _ (hh_sel_mem ⟨0, hr_ge1⟩)).2) (Nat.cast_nonneg _)
      exact le_trans hle hξ_max_le_δhalf
    have hδ'_ge : δ / 2 ≤ δ' := by dsimp only [δ']; linarith only [hξ0_le]
    have hδ'_lt1 : δ' < 1 := by
      have hξ0_pos : 0 < ξ ⟨0, hr_ge1⟩ :=
        div_pos (by exact_mod_cast (hHfib_sub _ (hh_sel_mem ⟨0, hr_ge1⟩)).1) (by exact_mod_cast he0_pos)
      dsimp only [δ']; linarith only [hδ_lt1, hξ0_pos]
    have hdiv_le : (D_tot - 1) / q_aux + 1 ≤ 16 * K := by
      have h16q : X + 1 ≤ 16 * q_aux := by omega
      have hD_lt : D_tot < K * (X + 1) := by
        have h1 := Nat.div_add_mod D_tot K
        have h2 := Nat.mod_lt D_tot (by omega : 0 < K)
        change K * X + D_tot % K = D_tot at h1
        have hmul : K * (X + 1) = K * X + K := by ring
        omega
      have hD_lt_16Kq : D_tot < 16 * K * q_aux := by
        calc D_tot < K * (X + 1) := hD_lt
          _ ≤ K * (16 * q_aux) := Nat.mul_le_mul_left K h16q
          _ = 16 * K * q_aux := by ring
      have hq_div_lt : (D_tot - 1) / q_aux < 16 * K :=
        (Nat.div_lt_iff_lt_mul hqaux_pr.pos).mpr (lt_trans (by omega : D_tot - 1 < D_tot) hD_lt_16Kq)
      omega
    have hMΔ_le : ((((D_tot - 1) / q_aux + 1 : ℕ) : ℝ)) * Δ ≤ δ' := by
      have hr_ge_ceil : 64 * (K : ℝ) / (δ / 2) ≤ (r : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 2 ⌈64 * (K : ℝ) / (δ / 2)⌉₊))
      have h1 : (16 * (K : ℝ)) * (2 / (r : ℝ)) ≤ δ / 2 := by
        rw [show (16 * (K : ℝ)) * (2 / (r : ℝ)) = 32 * (K : ℝ) / (r : ℝ) by ring, div_le_iff₀ hr_rpos]
        have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < δ / 2)).mp hr_ge_ceil
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        linarith only [h2, hK_nn]
      have hdiv_r : ((((D_tot - 1) / q_aux + 1 : ℕ) : ℝ)) ≤ 16 * (K : ℝ) := by exact_mod_cast hdiv_le
      calc ((((D_tot - 1) / q_aux + 1 : ℕ) : ℝ)) * Δ
          ≤ (16 * (K : ℝ)) * (2 / (r : ℝ)) := mul_le_mul_of_nonneg_right hdiv_r (by positivity)
        _ ≤ δ / 2 := h1
        _ ≤ δ' := hδ'_ge
    have hqξ_eq : ∀ t : Fin r, (q_aux : ℝ) * ξ t = (q_aux : ℝ) * (h_sel t : ℝ) / (e₀ : ℝ) := fun t => by
      dsimp only [ξ]; ring
    exact unimodular_lucas_simplex_zero_free hr_ge1 (by dsimp only [D_tot, D₀]; omega : 1 ≤ D_tot) hqaux_pr
      ξ δ' Δ hδ'_lt1
      (fun t ht => by
        rw [hqξ_eq, hqξ_eq]
        have h1 := hh_sel_hi t; have h2 := hh_sel_lo ⟨t.1 + 1, ht⟩
        dsimp only at h1 h2; push_cast at h2; linarith only [h1, h2])
      (by
        rw [hqξ_eq]; have hhi := hh_sel_hi ⟨0, hr_ge1⟩
        simp only [Nat.cast_zero, zero_add] at hhi; dsimp only [Δ]
        have h12 : 1 / (r : ℝ) ≤ 2 / (r : ℝ) := div_le_div_of_nonneg_right (by norm_num) hr_rpos.le
        linarith only [hhi, h12])
      (fun t ht => by
        rw [hqξ_eq, hqξ_eq]
        have h1 := hh_sel_lo t; have h2 := hh_sel_hi ⟨t.1 + 1, ht⟩
        dsimp only at h1 h2; push_cast at h2; dsimp only [Δ]
        have hdiff : ((t.1 : ℝ) + 1 + 1) / (r : ℝ) - (t.1 : ℝ) / (r : ℝ) = 2 / (r : ℝ) := by ring
        linarith only [h1, h2, hdiff])
      (by
        rw [hqξ_eq]; have h1 := hh_sel_lo ⟨r - 1, by omega⟩; dsimp only at h1
        have hrsub : (((r - 1 : ℕ) : ℝ)) / (r : ℝ) = 1 - 1 / (r : ℝ) := by
          rw [Nat.cast_sub hr_ge1, Nat.cast_one, sub_div, div_self hr_rpos.ne']
        rw [hrsub] at h1; dsimp only [Δ]
        have : 1 / (r : ℝ) ≤ 2 / (r : ℝ) := div_le_div_of_nonneg_right (by norm_num) hr_rpos.le
        linarith only [h1, this])
      hMΔ_le P hP0 hPdeg
  set s_α : ℤ := if x + y = z then -1 else 1
  have hs_α : s_α = 1 ∨ s_α = -1 := by dsimp only [s_α]; split_ifs <;> simp
  have hα_val_eq :
      (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
      (s_α : ℚ) * ((x : ℚ) / (y : ℚ)) := by
    have hprod_split : (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
        ((∏ q ∈ Px, q ^ x.factorization q : ℕ) : ℚ) / ((∏ q ∈ Py, q ^ y.factorization q : ℕ) : ℚ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => q_fn k ∈ Px)]
      have hp1 : (∏ k ∈ Finset.univ.filter (fun k : Fin s => q_fn k ∈ Px), (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
          ((∏ q ∈ Px, q ^ x.factorization q : ℕ) : ℚ) := by
        have himg : (Finset.univ.filter (fun k : Fin s => q_fn k ∈ Px)).image q_fn = Px := by
          ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact hk
          · intro hq
            have hq_Pxy : q ∈ Pxy := Finset.mem_union_left Py hq
            rw [← hq_surj] at hq_Pxy
            rcases Finset.mem_image.mp hq_Pxy with ⟨k, _, rfl⟩
            exact ⟨k, hq, rfl⟩
        conv_rhs => rw [← himg]
        rw [Finset.prod_image (fun a _ b _ h => hq_inj h), Nat.cast_prod]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hpx : q_fn k ∈ Px := (Finset.mem_filter.mp hk).2
        have hσ1 : σ_fn k = 1 := by dsimp only [σ_fn]; simp [hpx]
        have hqy : y.factorization (q_fn k) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpx).1) hd)
        have heq : e_fn k = x.factorization (q_fn k) := by
          dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]
        rw [hσ1, one_mul, zpow_natCast, heq]; push_cast; rfl
      have hp2 : (∏ k ∈ Finset.univ.filter (fun k : Fin s => ¬ q_fn k ∈ Px), (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
          (((∏ q ∈ Py, q ^ y.factorization q : ℕ) : ℚ))⁻¹ := by
        have himg : (Finset.univ.filter (fun k : Fin s => ¬ q_fn k ∈ Px)).image q_fn = Py := by
          ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact (Finset.mem_union.mp (hq_mem k)).resolve_left hk
          · intro hq
            have hq_Pxy : q ∈ Pxy := Finset.mem_union_right Px hq
            rw [← hq_surj] at hq_Pxy
            rcases Finset.mem_image.mp hq_Pxy with ⟨k, _, rfl⟩
            exact ⟨k, Finset.disjoint_right.mp hdisj_Pxy hq, rfl⟩
        conv_rhs => rw [← himg]
        rw [Finset.prod_image (fun a _ b _ h => hq_inj h), Nat.cast_prod, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hnpx : q_fn k ∉ Px := (Finset.mem_filter.mp hk).2
        have hpy : q_fn k ∈ Py := (Finset.mem_union.mp (hq_mem k)).resolve_left hnpx
        have hσm : σ_fn k = -1 := by dsimp only [σ_fn]; simp [hnpx]
        have hqx : x.factorization (q_fn k) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpy).1))
        have heq : e_fn k = y.factorization (q_fn k) := by
          dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]
        rw [hσm, neg_one_mul, _root_.zpow_neg, zpow_natCast, heq]; push_cast; rfl
      rw [hp1, hp2, div_eq_mul_inv]
    rw [hprod_split]
    have hx_q : (x : ℚ) = (a₀ : ℚ) * ((∏ q ∈ Px, q ^ x.factorization q : ℕ) : ℚ) := by exact_mod_cast hx_fact.symm
    have hy_q : (y : ℚ) = (b₀ : ℚ) * ((∏ q ∈ Py, q ^ y.factorization q : ℕ) : ℚ) := by exact_mod_cast hy_fact.symm
    rw [hx_q, hy_q]; ring
  have hα_cong : QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) - 1) := by
    rw [hα_val_eq]
    have hpm_dvd_z : p ^ m ∣ z := Nat.ordProj_dvd z p
    rcases hpm_dvd_z with ⟨z_q, hz_q⟩
    have hy_ne0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases hrel with hxy_z | hyz_x
    · have hs_eq : s_α = -1 := by dsimp only [s_α]; simp [hxy_z]
      refine ⟨-(z_q : ℤ), y, hp_ndvd_y, by omega, ?_⟩
      rw [hs_eq]; push_cast
      have hnum : -(x : ℚ) - (y : ℚ) = -(z : ℚ) := by exact_mod_cast (by omega : -(x : ℤ) - (y : ℤ) = -(z : ℤ))
      have hz_cast : (z : ℚ) = (p : ℚ) ^ m * (z_q : ℚ) := by exact_mod_cast hz_q
      field_simp [hy_ne0]; linarith only [hnum, hz_cast]
    · have hne : ¬ (x + y = z) := by omega
      have hs_eq : s_α = 1 := by dsimp only [s_α]; simp [hne]
      refine ⟨(z_q : ℤ), y, hp_ndvd_y, by omega, ?_⟩
      rw [hs_eq]; push_cast
      have hnum : (x : ℚ) - (y : ℚ) = (z : ℚ) := by exact_mod_cast (by omega : (x : ℤ) - (y : ℤ) = (z : ℤ))
      have hz_cast : (z : ℚ) = (p : ℚ) ^ m * (z_q : ℚ) := by exact_mod_cast hz_q
      field_simp [hy_ne0]; linarith only [hnum, hz_cast]
  refine sheared_r_dim_contradiction_given_tuple hr_ge1 hs_pos hp hq_prime hq_ne_p hσ_fn he_pos
    ha0_pos hb0_pos hp_ndvd_a0 hp_ndvd_b0 hs_α hm_pos hD1_pos hL_ge2 hB_pos hQ_ge2
    hd0_lo hd0_hi (fun t => hd_Icc_fib (h_sel t) (hh_sel_mem t))
    (fun t => (hHfib_sub (h_sel t) (hh_sel_mem t)).1)
    (fun t => (hHfib_sub (h_sel t) (hh_sel_mem t)).2)
    (fun t k => hbuck_fib (h_sel t) (hh_sel_mem t) k)
    (fun t => hβ_fib (h_sel t) (hh_sel_mem t))
    hδ_pos hδ_lt1 hpoly_zf hα_cong ?_
  dsimp only
  set K₀ : ℕ := (simplexR r D₀).card
  set K₁ : ℕ := (simplexR r D₁).card
  set N : ℕ := K₀ + K₁
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast card_simplexR_pos (r := r) hD1_pos
  have hL_le_sharp : (L : ℝ) ≤ (1 + τ / 20) * (m : ℝ) := by
    have hq_le_DK : (q_aux : ℝ) ≤ (D_tot : ℝ) / (K : ℝ) := by
      have h1 : q_aux ≤ D_tot / K := hqaux_Icc.2
      have h2 : K * q_aux ≤ D_tot := le_trans (Nat.mul_le_mul_left K h1) (Nat.mul_div_le D_tot K)
      rw [le_div_iff₀ (by exact_mod_cast hK_pos : (0 : ℝ) < (K : ℝ))]
      have h3 : (K : ℝ) * (q_aux : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast h2
      linarith only [h3]
    have hq_le_tau : (q_aux : ℝ) ≤ (τ / 40) * (D_tot : ℝ) := by
      calc (q_aux : ℝ) ≤ (D_tot : ℝ) / (K : ℝ) := hq_le_DK
        _ ≤ (D_tot : ℝ) / (40 / τ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hK_ge_real
        _ = (τ / 40) * (D_tot : ℝ) := by field_simp [hτ_pos.ne']
    have h1_le_m : (1 : ℝ) ≤ (τ / 100) * (m : ℝ) := by
      have hm1 : (100 / τ) ≤ (m : ℝ) := by
        have h100 : 100 / τ ≤ 10 ^ 7 * (K : ℝ) * (r : ℝ) / η := by
          rw [div_le_div_iff₀ hτ_pos hη_pos]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
          have hKr : (80 : ℝ) ≤ (K : ℝ) * (r : ℝ) := by nlinarith only [hK_ge80, hr1]
          dsimp only [η]; nlinarith only [hKr, hτ_pos]
        exact le_trans h100 hm_big
      have h2 := mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ τ / 100 by positivity)
      have h3 : (τ / 100) * (100 / τ) = 1 := by field_simp [hτ_pos.ne']
      linarith only [h2, h3]
    have hL_r : (L : ℝ) = (D_tot : ℝ) + (q_aux : ℝ) + 1 := by dsimp only [L]; push_cast; ring
    have hD_prod : (1 + τ / 40) * (1 + η) ≤ 1 + 4 * τ / 100 := by
      dsimp only [η]; nlinarith only [hτ_pos, hτ_le_half]
    calc (L : ℝ) = (D_tot : ℝ) + (q_aux : ℝ) + 1 := hL_r
      _ ≤ (1 + τ / 40) * (D_tot : ℝ) + (τ / 100) * (m : ℝ) := by linarith only [hq_le_tau, h1_le_m]
      _ ≤ (1 + τ / 40) * ((1 + η) * (m : ℝ)) + (τ / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hDtot_le (show (0 : ℝ) ≤ 1 + τ / 40 by positivity)]
      _ ≤ (1 + 4 * τ / 100) * (m : ℝ) + (τ / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hD_prod (Nat.cast_nonneg (α := ℝ) m)]
      _ = (1 + τ / 20) * (m : ℝ) := by ring
  have hL_le_2m : (L : ℝ) ≤ 2 * (m : ℝ) := by
    have : 1 + τ / 20 ≤ 2 := by linarith only [hτ_le_half]
    exact le_trans hL_le_sharp (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg m))
  have hNK1_le : (N : ℝ) / (K₁ : ℝ) ≤ C_NK := by
    have hD0_le : (D₀ : ℝ) ≤ 2 * (m : ℝ) := by
      dsimp only [D₀]; push_cast
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hD1_le, hη_le, hm_nn]
    have hK0_le : (K₀ : ℝ) ≤ (2 * (m : ℝ)) ^ r := by
      have h1 : (K₀ : ℝ) ≤ (D₀ : ℝ) ^ r := by exact_mod_cast card_simplexR_le_pow r D₀
      exact le_trans h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hD0_le r)
    have hK1_ge : ((η / (8 * (r : ℝ))) * (m : ℝ)) ^ r ≤ (K₁ : ℝ) := by
      have h1 := card_simplexR_ge_div_pow (r := r) (D := D₁) hr_ge1
      have hdiv_ge : (η / (8 * (r : ℝ))) * (m : ℝ) ≤ ((D₁ / r : ℕ) : ℝ) := by
        have hnat : D₁ ≤ r * (D₁ / r) + r := by
          have := Nat.div_add_mod D₁ r; have := Nat.mod_lt D₁ (by omega : 0 < r); omega
        have hr1 : (D₁ : ℝ) ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hnat
        have h2 : (D₁ : ℝ) / 2 ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) := by linarith only [hr1, hD1_ge_2r]
        have h3 : η * (m : ℝ) / 4 ≤ (D₁ : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈η * (m : ℝ) / 4⌉₊)
        have h4 : η * (m : ℝ) / 8 ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) := by linarith only [h2, h3]
        rw [show (η / (8 * (r : ℝ))) * (m : ℝ) = (η * (m : ℝ) / 8) / (r : ℝ) by ring, div_le_iff₀ hr_rpos]
        linarith only [h4]
      exact le_trans (pow_le_pow_left₀ (by positivity) hdiv_ge r) (by exact_mod_cast h1)
    have hK0_div : (K₀ : ℝ) / (K₁ : ℝ) ≤ (16 * (r : ℝ) / η) ^ r := by
      rw [div_le_iff₀ hK1_pos]
      have hpow_mul : (16 * (r : ℝ) / η) ^ r * ((η / (8 * (r : ℝ))) * (m : ℝ)) ^ r = (2 * (m : ℝ)) ^ r := by
        rw [← mul_pow]; congr 1; field_simp [hη_pos.ne', hr_rpos.ne']; ring
      calc (K₀ : ℝ) ≤ (2 * (m : ℝ)) ^ r := hK0_le
        _ = (16 * (r : ℝ) / η) ^ r * ((η / (8 * (r : ℝ))) * (m : ℝ)) ^ r := hpow_mul.symm
        _ ≤ (16 * (r : ℝ) / η) ^ r * (K₁ : ℝ) := mul_le_mul_of_nonneg_left hK1_ge (by positivity)
    have hN_div : (N : ℝ) / (K₁ : ℝ) = 1 + (K₀ : ℝ) / (K₁ : ℝ) := by
      dsimp only [N]; push_cast; rw [add_div, div_self hK1_pos.ne']; ring
    rw [hN_div]; dsimp only [C_NK]; linarith only [hK0_div]
  rw [show (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) = (K₁ : ℝ) * (γ * H) by
    dsimp only [γ]; field_simp [hH_pos.ne']]
  suffices hdiv_goal :
      ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) + ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 +
      (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
              (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
      δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
      δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
      (L : ℝ) * Real.log (Q : ℝ) < γ * H by
    have hmul := mul_lt_mul_of_pos_left hdiv_goal hK1_pos
    have hlhs_eq : (K₁ : ℝ) * (((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) + ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 +
        (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
                (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
        δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
        δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
        (L : ℝ) * Real.log (Q : ℝ)) =
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 +
        (K₁ : ℝ) * ((((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
          δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
                  (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
          δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
          δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
          (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
          (L : ℝ) * Real.log (Q : ℝ)) := by field_simp [hK1_pos.ne']; ring
    linarith only [hmul, hlhs_eq]
  have hmaxW_le : max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
      (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ H := by
    refine max_le ?_ ?_
    · have hle_x : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ Real.log (x : ℝ) := by
        have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), q_fn k ∈ Px ∧ e_fn k = x.factorization (q_fn k) := fun k hk => by
          have hσ1 : σ_fn k = 1 := (Finset.mem_filter.mp hk).2
          have hpx : q_fn k ∈ Px := by dsimp only [σ_fn] at hσ1; split_ifs at hσ1 with h; exact h
          have hqy : y.factorization (q_fn k) = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpx).1) hd)
          exact ⟨hpx, by dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]⟩
        have hsum_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤
            ∑ q ∈ x.primeFactors, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
          have himg : (∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = 1)).image q_fn, (x.factorization q : ℝ) * Real.log (q : ℝ)) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (x.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
            Finset.sum_image (fun a _ b _ h => hq_inj h)
          calc _ = ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (x.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
                Finset.sum_congr rfl fun k hk => by rw [(h1 k hk).2]
            _ = ∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = 1)).image q_fn, (x.factorization q : ℝ) * Real.log (q : ℝ) := himg.symm
            _ ≤ ∑ q ∈ x.primeFactors, (x.factorization q : ℝ) * Real.log (q : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun q hq => by rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp (h1 k hk).1).1)
                  (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)))
        rwa [← log_eq_sum_factorization_mul_log (by omega : 0 < x)] at hsum_eq
      exact le_trans hle_x hx_le_H
    · have hle_y : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ Real.log (y : ℝ) := by
        have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), q_fn k ∈ Py ∧ e_fn k = y.factorization (q_fn k) := fun k hk => by
          have hσm : σ_fn k = -1 := (Finset.mem_filter.mp hk).2
          have hnpx : q_fn k ∉ Px := by dsimp only [σ_fn] at hσm; split_ifs at hσm with h; exact h
          have hpy : q_fn k ∈ Py := (Finset.mem_union.mp (hq_mem k)).resolve_left hnpx
          have hqx : x.factorization (q_fn k) = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hd =>
              (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpy).1))
          exact ⟨hpy, by dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]⟩
        have hsum_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤
            ∑ q ∈ y.primeFactors, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
          have himg : (∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = -1)).image q_fn, (y.factorization q : ℝ) * Real.log (q : ℝ)) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (y.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
            Finset.sum_image (fun a _ b _ h => hq_inj h)
          calc _ = ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (y.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
                Finset.sum_congr rfl fun k hk => by rw [(h1 k hk).2]
            _ = ∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = -1)).image q_fn, (y.factorization q : ℝ) * Real.log (q : ℝ) := himg.symm
            _ ≤ ∑ q ∈ y.primeFactors, (y.factorization q : ℝ) * Real.log (q : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun q hq => by rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp (h1 k hk).1).1)
                  (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)))
        rwa [← log_eq_sum_factorization_mul_log (by omega : 0 < y)] at hsum_eq
      exact le_trans hle_y hy_le_H
  have hmargin : 10 * M_bud * H ≤ (γ - δ) * H - (L : ℝ) * Real.log (Q : ℝ) := by
    have hmp_eq : (m : ℝ) * Real.log (p : ℝ) = γ * H := by dsimp only [γ]; field_simp [hH_pos.ne']
    have hLlogQ_le : (L : ℝ) * Real.log (Q : ℝ) ≤ (1 + τ / 20) * (1 - τ) * (γ * H) := by
      calc (L : ℝ) * Real.log (Q : ℝ)
          ≤ ((1 + τ / 20) * (m : ℝ)) * ((1 - τ) * Real.log (p : ℝ)) :=
            mul_le_mul hL_le_sharp hlogQ_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))) (by positivity)
        _ = (1 + τ / 20) * (1 - τ) * ((m : ℝ) * Real.log (p : ℝ)) := by ring
        _ = (1 + τ / 20) * (1 - τ) * (γ * H) := by rw [hmp_eq]
    have hcoeff : 10 * M_bud ≤ (1 - τ / 5 - (1 + τ / 20) * (1 - τ)) * γ := by
      have h1 : (3 / 4) * τ ≤ 1 - τ / 5 - (1 + τ / 20) * (1 - τ) := by nlinarith only [hτ_pos]
      dsimp only [M_bud]; nlinarith only [h1, hτ_pos, hγ_pos]
    have h1 := mul_le_mul_of_nonneg_right hcoeff hH_pos.le
    dsimp only [δ]
    nlinarith only [h1, hLlogQ_le, hH_pos, hγ_pos]
  have herr1 : ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) ≤ M_bud * H := by
    have hlogN_le : Real.log (N : ℝ) ≤ (2 * (r : ℝ) + 2) * Real.log (R : ℝ) := by
      have hN_le2 : (N : ℝ) ≤ (R : ℝ) ^ (2 * r + 2) := by
        have hD1m_r : (D₁ : ℝ) ≤ (m : ℝ) := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith only [hD1_le, hη_le, hm_nn]
        have hD1m : D₁ ≤ m := by exact_mod_cast hD1m_r
        have hK0_le : K₀ ≤ (2 * m) ^ r := le_trans (card_simplexR_le_pow r D₀) (Nat.pow_le_pow_left (by dsimp only [D₀]; omega) r)
        have hK1_le : K₁ ≤ (2 * m) ^ r := le_trans (card_simplexR_le_pow r D₁) (Nat.pow_le_pow_left (by omega) r)
        have hm_le_R : (m : ℝ) ≤ (R : ℝ) := by
          have h1 : (m : ℝ) * Real.log (p : ℝ) ≤ H := (div_le_one hH_pos).mp hγ_le1
          have hlp1 : 1 ≤ Real.log (p : ℝ) := by
            have h1' := mul_le_mul_of_nonneg_left hlogR_ge_1000 (show (0 : ℝ) ≤ ε / 8 by positivity)
            have h2' : (ε / 8) * (1000 / ε) = 125 := by field_simp [hε_pos.ne']; norm_num
            linarith only [hlogp_ge, h1', h2']
          nlinarith only [h1, hlp1, hR_H_le]
        have hN_r : (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := by exact_mod_cast (by dsimp only [N]; omega : N ≤ 2 * (2 * m) ^ r)
        calc (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := hN_r
          _ ≤ (R : ℝ) * ((R : ℝ) ^ 2) ^ r :=
              mul_le_mul hR_ge2 (pow_le_pow_left₀ (by positivity) (by nlinarith only [hm_le_R, hR_ge2]) r) (by positivity) hR_pos.le
          _ = (R : ℝ) ^ (2 * r + 1) := by rw [← pow_mul]; ring
          _ ≤ (R : ℝ) ^ (2 * r + 2) := pow_le_pow_right₀ (by linarith only [hR_ge2]) (by omega)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by
        have : 1 ≤ N := by dsimp only [N]; have := card_simplexR_pos (r := r) hD1_pos; omega
        exact_mod_cast this
      have h1 := Real.log_le_log hN_pos hN_le2
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := by dsimp only [N]; have := card_simplexR_pos (r := r) hD1_pos; omega
      exact_mod_cast this
    calc ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ)
        ≤ C_NK * ((2 * (r : ℝ) + 2) * Real.log (R : ℝ)) :=
          mul_le_mul hNK1_le hlogN_le (Real.log_nonneg hN_ge1) (by linarith only [hCNK_ge1])
      _ ≤ (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) := by
          have : C_NK * (2 * (r : ℝ) + 2) ≤ 2 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1]
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this hlogR_pos.le
      _ ≤ M_bud * (R : ℝ) ^ ε := (div_le_iff₀ hMbud_pos).mp hRt3 |>.trans (by ring_nf; rfl)
      _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le
  have herr2 : ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 ≤ M_bud * H := by
    have hlog2_le1 : Real.log 2 ≤ 1 := log_two_lt_one.le
    have hlogR_ge : C_NK * 16 / (ε * M_bud) ≤ Real.log (R : ℝ) := le_trans (le_max_right _ _) hR_log_big
    calc ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2
        ≤ C_NK * (2 * ((8 / ε) * (H / Real.log (R : ℝ)))) * 1 := by
          refine mul_le_mul ?_ hlog2_le1 (Real.log_nonneg (by norm_num)) (by positivity)
          exact mul_le_mul hNK1_le (le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num)))
            (Nat.cast_nonneg L) (by linarith only [hCNK_ge1])
      _ = (C_NK * 16 / (ε * Real.log (R : ℝ))) * H := by ring
      _ ≤ M_bud * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
          rw [div_le_iff₀ (mul_pos hε_pos hlogR_pos)]
          have h1 := (div_le_iff₀ (mul_pos hε_pos hMbud_pos)).mp hlogR_ge
          linarith only [h1]
  have herr3 : (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ M_bud * H := by
    have hlog_a0b0_nn : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by nlinarith only [ha0_pos, hb0_pos] : 1 ≤ a₀ * b₀))
    have hL_H : (L : ℝ) ≤ (16 / ε) * H := by
      calc (L : ℝ) ≤ 2 * ((8 / ε) * (H / Real.log (R : ℝ))) :=
            le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num))
        _ = (16 / ε) * (H / Real.log (R : ℝ)) := by ring
        _ ≤ (16 / ε) * H := mul_le_mul_of_nonneg_left (div_le_self hH_pos.le hlogR_ge1) (by positivity)
    have hξL_le : ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) ≤ (16 / ε) * (R : ℝ) ^ (-(ε / 2)) * H := by
      calc ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ)
          ≤ (R : ℝ) ^ (-(ε / 2)) * ((16 / ε) * H) := mul_le_mul hξ_max_le_R2 hL_H (Nat.cast_nonneg L) (by positivity)
        _ = (16 / ε) * (R : ℝ) ^ (-(ε / 2)) * H := by ring
    have h1_le_H : 1 + δ ≤ 3 * (R : ℝ) ^ (-(ε / 2)) * H := by
      have hpow : (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε = (R : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      have hge1 : 1 ≤ (R : ℝ) ^ (ε / 2) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
      have hle : 1 ≤ (R : ℝ) ^ (-(ε / 2)) * H := by
        calc (1 : ℝ) ≤ (R : ℝ) ^ (ε / 2) := hge1
          _ = (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε := hpow.symm
          _ ≤ (R : ℝ) ^ (-(ε / 2)) * H := mul_le_mul_of_nonneg_left hH_big.le (by positivity)
      linarith only [hle, hδ_lt1]
    have hpow_comb : (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ (ε / 4) = ((R : ℝ) ^ (ε / 4))⁻¹ := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_neg hR_pos.le]; congr 1; ring
    calc (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
        = (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + (1 + δ)) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
      _ ≤ ((16 / ε + 3) * (R : ℝ) ^ (-(ε / 2)) * H) * (R : ℝ) ^ (ε / 4) :=
          mul_le_mul (by linarith only [hξL_le, h1_le_H]) hlog_a0b0_le hlog_a0b0_nn (by positivity)
      _ = ((16 / ε + 3) * ((R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ (ε / 4))) * H := by ring
      _ = ((16 / ε + 3) / (R : ℝ) ^ (ε / 4)) * H := by rw [hpow_comb, div_eq_mul_inv (16 / ε + 3)]
      _ ≤ M_bud * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
          have h1 := (div_le_iff₀ hMbud_pos).mp hRt2; linarith only [h1]
  have herr4 : δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| ≤ M_bud * H := by
    have hα_r_eq : (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))) = (x : ℝ) / (y : ℝ) := by
      have hq_cast := congrArg (Rat.cast : ℚ → ℝ) hα_val_eq
      push_cast at hq_cast
      have hs_ne : (s_α : ℝ) ≠ 0 := by rcases hs_α with h | h <;> rw [h] <;> norm_num
      have h1 : (s_α : ℝ) * ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)))) =
          (s_α : ℝ) * ((x : ℝ) / (y : ℝ)) := by linear_combination hq_cast
      exact mul_left_cancel₀ hs_ne h1
    rw [hα_r_eq, Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))]
    have habs_le : |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ (R : ℝ) ^ (ε / 16) := by
      rw [abs_le]; constructor <;> linarith only [hx_le_H, hy_le_H, hgap_x, hgap_y]
    have hpow_le : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    calc δ * |Real.log (x : ℝ) - Real.log (y : ℝ)|
        ≤ 1 * (R : ℝ) ^ (ε / 16) := mul_le_mul hδ_lt1.le habs_le (abs_nonneg _) (by norm_num)
      _ ≤ (M_bud * (R : ℝ) ^ (ε / 12)) * (R : ℝ) ^ (ε / 16) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 30 ≤ M_bud * (R : ℝ) ^ (ε / 12) := by
            have := (div_le_iff₀ hMbud_pos).mp hRt1; linarith only [this]
          linarith only [h1]
      _ = M_bud * ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16)) := by ring
      _ ≤ M_bud * (R : ℝ) ^ ε := mul_le_mul_of_nonneg_left hpow_le hMbud_pos.le
      _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le
  have herr5 : (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ 2 * M_bud * H := by
    have hWall_le : ∑ k : Fin s, Real.log (q_fn k : ℝ) ≤ Real.log (R : ℝ) := by
      have hpos_q : ∀ k ∈ (Finset.univ : Finset (Fin s)), (q_fn k : ℝ) ≠ 0 := fun k _ =>
        (Nat.cast_pos.mpr (hq_prime k).pos).ne'
      rw [← Real.log_prod hpos_q]
      have hprod_eq : ∏ k : Fin s, (q_fn k : ℝ) = ((∏ q ∈ Pxy, q : ℕ) : ℝ) := by
        rw [← hq_surj, Nat.cast_prod, Finset.prod_image (fun a _ b _ h => hq_inj h)]
      rw [hprod_eq]
      exact Real.log_le_log (by exact_mod_cast Finset.prod_pos fun q hq =>
        (by rcases Finset.mem_union.mp hq with h | h <;> exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos))
        (by exact_mod_cast hPxy_prod_le)
    have hWall_nn : 0 ≤ ∑ k : Fin s, Real.log (q_fn k : ℝ) :=
      Finset.sum_nonneg fun k _ => Real.log_nonneg (by exact_mod_cast (hq_prime k).one_lt.le)
    have hB_big : 32 / (ε * M_bud) ≤ (B_const : ℝ) := by
      have h1 : 64 / (ε * M_bud) ≤ (B_const : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 1 (⌈64 / (ε * M_bud)⌉₊ + 1)))
      have h32 : 32 / (ε * M_bud) ≤ 64 / (ε * M_bud) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, h32]
    have hterm1 : (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ M_bud * H := by
      calc (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ))
          ≤ (2 * (2 * ((8 / ε) * (H / Real.log (R : ℝ)))) / (B_const : ℝ)) * Real.log (R : ℝ) := by
            refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num))) (by norm_num)) (by positivity))
              hWall_le hWall_nn (by positivity)
        _ = (32 / (ε * (B_const : ℝ))) * H := by
            field_simp [hlogR_pos.ne', hε_pos.ne', (show (0 : ℝ) < (B_const : ℝ) by exact_mod_cast hB_pos).ne']; ring
        _ ≤ M_bud * H := by
            refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
            have hB_rpos : (0 : ℝ) < (B_const : ℝ) := by exact_mod_cast hB_pos
            rw [div_le_iff₀ (mul_pos hε_pos hB_rpos)]
            have h1 := (div_le_iff₀ (mul_pos hε_pos hMbud_pos)).mp hB_big
            linarith only [h1]
    have hterm2 : Real.log (R : ℝ) ≤ M_bud * H := by
      have h1 : (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * (R : ℝ) ^ ε := by
        have h1' := (div_le_iff₀ hMbud_pos).mp hRt3; linarith only [h1']
      have h2 : Real.log (R : ℝ) ≤ (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) := by
        have : 1 ≤ 2 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1, hr_rpos]
        nlinarith only [this, hlogR_pos]
      exact le_trans (le_trans h2 h1) (mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le)
    linarith only [hterm1, hterm2, hWall_le]
  have hδW_le : δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
      (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ δ * H :=
    mul_le_mul_of_nonneg_left hmaxW_le hδ_pos.le
  nlinarith only [hδW_le, hmargin, herr1, herr2, herr3, herr4, herr5, hMbud_pos, hH_pos]

/-! ## Section 3: 무조건적 전역 명시적 부다항식 `abc` 및 Frey–Szpiro 정리 -/

private lemma log_le_four_rpow_quarter {u : ℝ} (hu : 0 < u) : Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ((1 : ℝ) / 4))
  rw [Real.log_rpow hu] at h1
  linarith only [h1]

set_option maxHeartbeats 1200000 in
/-- **주 정리 61.1 (`unconditional_global_subpolynomial_abc` — 무조건적 전역 명시적 부다항식 `abc` 정리!!)**:
절대 상수 $C > 0$가 존재하여, 모든 서로소 자연수 $a + b = c$ ($R = \operatorname{rad}(a b c)$)에서
$$\log c \le \exp\!\left(C \cdot \log R \cdot \sqrt{\frac{\log_3 R}{\log_2 R}}\right)
  = R^{C \sqrt{\frac{\log\log\log R}{\log\log R}}}$$
가 성립한다! (임의의 고정 $\varepsilon > 0$에 대한 $C_\varepsilon R^\varepsilon$보다 **동시에 엄격히 강한** 단일 명시적 상계!) -/
theorem unconditional_global_subpolynomial_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log (rad (a * b * c) : ℝ) *
            Real.sqrt (log3R (rad (a * b * c) : ℝ) / log2R (rad (a * b * c) : ℝ))) := by
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_global_subexponential_abc (1 / 2) (by norm_num)
  set R0_real : ℝ := max (K0 ^ 2 + 1) (Real.exp (Real.exp ((10 : ℝ) ^ 16)))
  set R0 : ℕ := max 2 (⌈R0_real⌉₊ + 1)
  set C_small : ℝ := Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) * (Real.log (max 3 (Real.log (R0 : ℝ)))) / Real.log 2
  set C_tot : ℝ := max 2000 (C_small + 1)
  have hC_ge2000 : (2000 : ℝ) ≤ C_tot := le_max_left _ _
  refine ⟨C_tot, by linarith only [hC_ge2000], ?_⟩
  intro a b c_nat ha hb hcop habc
  set R : ℕ := rad (a * b * c_nat)
  have hc1 : 1 ≤ c_nat := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c_nat ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  set L3 : ℝ := log3R (R : ℝ)
  have hL_ge_log2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hR_r
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL_ge_log2
  have hL2_gt1 : 1 < L2 := log2R_gt_one (R : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one (R : ℝ)
  by_cases hR_small : R ≤ R0
  · have h1 := hK0 a b c_nat ha hb hcop habc
    have hRle : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R0 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow hR_pos.le (by exact_mod_cast hR_small) (by norm_num)
    have hlogc_le : Real.log (c_nat : ℝ) ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2 := by
      have h2 := mul_le_mul_of_nonneg_left hRle hK0_pos.le
      linarith only [h1, h2]
    have hL2_le : L2 ≤ Real.log (max 3 (Real.log (R0 : ℝ))) := by
      dsimp only [L2, log2R]
      refine Real.log_le_log (by norm_num) (max_le (le_max_left _ _) ?_)
      exact le_trans (Real.log_le_log hR_pos (by exact_mod_cast hR_small)) (le_max_right _ _)
    have hsqrt_ge : 1 / L2 ≤ Real.sqrt (L3 / L2) := by
      have hsq : (1 / L2) ^ 2 ≤ L3 / L2 := by
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by linarith only [hL2_gt1])]
        nlinarith only [hL2_gt1, hL3_gt1]
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hexp_ge : Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) ≤ C_tot * L * Real.sqrt (L3 / L2) := by
      have hCsm : C_small ≤ C_tot := le_trans (by linarith) (le_max_right _ _)
      have hKR0_nn : (0 : ℝ) ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      have hlog_nn : 0 ≤ Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) :=
        Real.log_nonneg (by linarith only [hKR0_nn])
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2)
          = (Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) / Real.log 2) * L :=
            mul_le_mul_of_nonneg_left hL_ge_log2 (by positivity)
        _ = (Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) * L2 / Real.log 2) * (L * (1 / L2)) := by
            field_simp [(by linarith only [hL2_gt1] : L2 ≠ 0), hlog2_pos.ne']
        _ ≤ C_small * (L * Real.sqrt (L3 / L2)) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hsqrt_ge hL_pos.le) (by positivity)
              (div_nonneg (mul_nonneg hlog_nn (Real.log_nonneg (le_trans (by norm_num) (le_max_left 3 _)))) hlog2_pos.le)
            dsimp only [C_small]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2_le hlog_nn) hlog2_pos.le
        _ ≤ C_tot * (L * Real.sqrt (L3 / L2)) := mul_le_mul_of_nonneg_right hCsm (by positivity)
        _ = C_tot * L * Real.sqrt (L3 / L2) := by ring
    calc Real.log (c_nat : ℝ) ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2 := hlogc_le
      _ = Real.exp (Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2)) := by
          have hKR0_nn : (0 : ℝ) ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
          exact (Real.exp_log (by linarith only [hKR0_nn])).symm
      _ ≤ Real.exp (C_tot * L * Real.sqrt (L3 / L2)) := Real.exp_le_exp.mpr hexp_ge
  -- Large `R > R0`: set dynamic `ε := 2000 * sqrt(L3 / L2)` and kill!
  push Not at hR_small
  have hR_gt_real : R0_real < (R : ℝ) := by
    have h1 : (R0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_small
    have h2 : R0_real ≤ (⌈R0_real⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈R0_real⌉₊ : ℝ) + 1 ≤ (R0 : ℝ) := by exact_mod_cast le_max_right 2 (⌈R0_real⌉₊ + 1)
    linarith only [h1, h2, h3]
  have hL2_ge : (10 : ℝ) ^ 16 ≤ L2 := by
    have h1 : Real.exp (Real.exp ((10 : ℝ) ^ 16)) ≤ (R : ℝ) := le_trans (le_max_right _ _) hR_gt_real.le
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
    have hL_ge3 : 3 ≤ L := le_trans (by
      have := Real.add_one_le_exp ((10 : ℝ) ^ 16); linarith only [this]) h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
    dsimp only [L2, log2R]; rw [max_eq_right hL_ge3]; exact h3
  have hL_ge_exp16 : Real.exp ((10 : ℝ) ^ 16) ≤ L := by
    have h1 : Real.exp (Real.exp ((10 : ℝ) ^ 16)) ≤ (R : ℝ) := le_trans (le_max_right _ _) hR_gt_real.le
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_ge3 : 3 ≤ L := le_trans (by have := Real.add_one_le_exp ((10 : ℝ) ^ 16); linarith only [this]) hL_ge_exp16
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL_ge3]
  have hL3_eq : L3 = Real.log L2 := by
    dsimp only [L3, log3R]; rw [max_eq_right (by linarith only [hL2_ge] : 3 ≤ L2)]
  have hlogc_le_R : Real.log (c_nat : ℝ) ≤ (R : ℝ) := by
    have h1 := hK0 a b c_nat ha hb hcop habc
    have hK0_sq : K0 ^ 2 ≤ (R : ℝ) := by
      have hle : K0 ^ 2 + 1 ≤ R0_real := le_max_left _ _
      linarith only [hle, hR_gt_real]
    have hK0_le : K0 ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := by
      have hroot := Real.rpow_le_rpow (by positivity) hK0_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast K0 2, ← Real.rpow_mul hK0_pos.le] at hroot
      simpa only [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using hroot
    calc Real.log (c_nat : ℝ) ≤ K0 * (R : ℝ) ^ ((1 : ℝ) / 2) := h1
      _ ≤ (R : ℝ) ^ ((1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hK0_le (by positivity)
      _ = (R : ℝ) := by rw [← Real.rpow_add hR_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
  set ε : ℝ := 2000 * Real.sqrt (L3 / L2)
  have hε_pos : 0 < ε := by positivity
  -- Key ratio bound: `L3 / L2 ≤ 4 / 10^12`, hence `ε ≤ 4 / 10^3 ≤ 1 / 10`!
  have hL3_div_L2_le : L3 / L2 ≤ 4 / (10 : ℝ) ^ 12 := by
    have h1 : L3 ≤ 4 * L2 ^ ((1 : ℝ) / 4) := by rw [hL3_eq]; exact log_le_four_rpow_quarter (by linarith only [hL2_ge])
    have hpow : L2 ^ ((1 : ℝ) / 4) * L2 ^ ((3 : ℝ) / 4) = L2 := by
      rw [← Real.rpow_add (by linarith only [hL2_ge] : 0 < L2)]; norm_num
    have h34 : (10 : ℝ) ^ 12 ≤ L2 ^ ((3 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow (by positivity) hL2_ge (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have h10 : ((10 : ℝ) ^ 16) ^ ((3 : ℝ) / 4) = (10 : ℝ) ^ 12 := by
        rw [← Real.rpow_natCast (10 : ℝ) 16, ← Real.rpow_mul (by norm_num),
            show ((16 : ℕ) : ℝ) * ((3 : ℝ) / 4) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [h, h10]
    rw [div_le_div_iff₀ (by linarith only [hL2_ge]) (by positivity)]
    calc L3 * (10 : ℝ) ^ 12 ≤ (4 * L2 ^ ((1 : ℝ) / 4)) * L2 ^ ((3 : ℝ) / 4) :=
          mul_le_mul h1 h34 (by positivity) (by positivity)
      _ = 4 * (L2 ^ ((1 : ℝ) / 4) * L2 ^ ((3 : ℝ) / 4)) := by ring
      _ = 4 * L2 := by rw [hpow]
  have hsqrt_le : Real.sqrt (L3 / L2) ≤ 2 / (10 : ℝ) ^ 6 := by
    have h1 := Real.sqrt_le_sqrt hL3_div_L2_le
    have h2 : Real.sqrt (4 / (10 : ℝ) ^ 12) = 2 / (10 : ℝ) ^ 6 := by
      rw [show (4 : ℝ) / (10 : ℝ) ^ 12 = (2 / (10 : ℝ) ^ 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [h1, h2]
  have hε_le : ε ≤ 1 / 10 := by dsimp only [ε]; linarith only [hsqrt_le]
  have hε_ge_inv_sqrt : 2000 / Real.sqrt L2 ≤ ε := by
    have h1 : 1 / L2 ≤ L3 / L2 := div_le_div_of_nonneg_right hL3_gt1.le (by linarith only [hL2_ge])
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one] at h2
    dsimp only [ε]
    rw [show (2000 : ℝ) / Real.sqrt L2 = 2000 * (1 / Real.sqrt L2) by ring]
    linarith only [h2]
  -- Core comparison: `exp(2200 * L * L3 / L2) ≤ R^(ε / 100)`!
  set E_sub : ℝ := L * L3 / L2
  have hE_le_eps : 2200 * E_sub ≤ (ε / 100) * L := by
    have hsq : L3 / L2 = Real.sqrt (L3 / L2) * Real.sqrt (L3 / L2) := (Real.mul_self_sqrt (by positivity)).symm
    have h1 : 2200 * (L3 / L2) ≤ 20 * Real.sqrt (L3 / L2) := by
      conv_lhs => rw [hsq]
      have hnn : 0 ≤ Real.sqrt (L3 / L2) := Real.sqrt_nonneg _
      have h22 : 2200 * Real.sqrt (L3 / L2) ≤ 20 := by linarith only [hsqrt_le]
      have hmul := mul_le_mul_of_nonneg_right h22 hnn
      linarith only [hmul]
    have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
    dsimp only [E_sub, ε]
    rw [show 2200 * (L * L3 / L2) = 2200 * (L3 / L2) * L by ring,
        show (2000 * Real.sqrt (L3 / L2) / 100) * L = 20 * Real.sqrt (L3 / L2) * L by ring]
    exact h2
  have hlogM_cube_le : (Real.log (max 2 (Real.log (c_nat : ℝ)) + 2)) ^ 3 ≤ Real.exp (10 * E_sub) := by
    have hmax_le : max 2 (Real.log (c_nat : ℝ)) + 2 ≤ (R : ℝ) ^ (2 : ℕ) := by
      have hRsq : (R : ℝ) + 2 ≤ (R : ℝ) ^ (2 : ℕ) := by nlinarith only [hR_r]
      have h2R : (2 : ℝ) ≤ (R : ℝ) := hR_r
      have h1 : max 2 (Real.log (c_nat : ℝ)) ≤ (R : ℝ) := max_le h2R hlogc_le_R
      linarith only [h1, hRsq]
    have hlog_le : Real.log (max 2 (Real.log (c_nat : ℝ)) + 2) ≤ 2 * L := by
      have h2 : (2 : ℝ) ≤ max 2 (Real.log (c_nat : ℝ)) := le_max_left 2 _
      have h1 := Real.log_le_log (by linarith only [h2]) hmax_le
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog_nn : 0 ≤ Real.log (max 2 (Real.log (c_nat : ℝ)) + 2) := by
      have h2 : (2 : ℝ) ≤ max 2 (Real.log (c_nat : ℝ)) := le_max_left 2 _
      exact Real.log_nonneg (by linarith only [h2])
    have hpow := pow_le_pow_left₀ hlog_nn hlog_le 3
    have h8L3 : (2 * L) ^ 3 ≤ Real.exp (10 * E_sub) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_mul (by norm_num) hL_pos.ne']
      push_cast; rw [← hL2_eq]
      have hL2_le_E : L2 ≤ E_sub := by
        have hsq : L2 ≤ Real.sqrt L := by rw [hL2_eq]; exact log_le_sqrt_self hL_pos
        have h1 : L2 * L2 ≤ L := by
          have h := mul_le_mul hsq hsq (by linarith only [hL2_gt1]) (Real.sqrt_nonneg L)
          rwa [Real.mul_self_sqrt hL_pos.le] at h
        have h2 : L2 ≤ L / L2 := (le_div_iff₀ (by linarith only [hL2_gt1])).mpr h1
        have h3 : L / L2 ≤ E_sub := by
          have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
          linarith only [this, show L / L2 * L3 = E_sub by dsimp only [E_sub]; ring]
        exact le_trans h2 h3
      linarith only [log_two_lt_one, hL2_le_E, hL2_gt1]
    exact le_trans hpow h8L3
  have hexp_le_R100 : Real.exp (2200 * E_sub) ≤ (R : ℝ) ^ (ε / 100) := by
    rw [Real.rpow_def_of_pos hR_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hE_le_eps])
  -- Prove contradiction if `Real.log c > exp(C_tot * L * sqrt(L3/L2))`!
  by_contra hnot; push Not at hnot
  set H : ℝ := Real.log (c_nat : ℝ)
  have hH_big : (R : ℝ) ^ ε < H := by
    have hRε : (R : ℝ) ^ ε ≤ Real.exp (C_tot * L * Real.sqrt (L3 / L2)) := by
      rw [Real.rpow_def_of_pos hR_pos]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [ε]
      have hnn : 0 ≤ L * Real.sqrt (L3 / L2) := by positivity
      nlinarith only [hC_ge2000, hnn]
    exact lt_of_le_of_lt hRε hnot
  have hH_pos : 0 < H := lt_trans (Real.rpow_pos_of_pos hR_pos _) hH_big
  have hcop_ac : a.Coprime c_nat := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c_nat := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  -- Archimedean gaps `H - log a ≤ R^(ε/16)` and `H - log b ≤ R^(ε/16)` directly from `c_exp_arch_gap_subpoly`!
  have hgap_ab : H - Real.log (a : ℝ) ≤ (R : ℝ) ^ (ε / 16) ∧ H - Real.log (b : ℝ) ≤ (R : ℝ) ^ (ε / 16) := by
    have hR100_16 : (R : ℝ) ^ (ε / 100) ≤ (R : ℝ) ^ (ε / 16) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
    have hE_pos : 0 < E_sub := by dsimp only [E_sub]; positivity
    have hgap_of_le : ∀ {u v : ℕ}, 1 ≤ u → 1 ≤ v → u ≤ v → u.Coprime v → u + v = c_nat →
        rad (v * c_nat) ≤ R → H - Real.log (u : ℝ) ≤ (R : ℝ) ^ (ε / 16) ∧ H - Real.log (v : ℝ) ≤ (R : ℝ) ^ (ε / 16) := by
      intro u v hu hv huv hcop_uv huvc hrad_vc
      have h1 := c_exp_arch_gap_subpoly hu hv huv hcop_uv huvc hL_ge3 hrad_vc
      have h2 : H - Real.log (u : ℝ) ≤ Real.exp (2110 * E_sub) := by
        calc H - Real.log (u : ℝ)
            ≤ Real.exp (2100 * E_sub) * (Real.log (max 2 H + 2)) ^ 3 := h1
          _ ≤ Real.exp (2100 * E_sub) * Real.exp (10 * E_sub) := mul_le_mul_of_nonneg_left hlogM_cube_le (Real.exp_pos _).le
          _ = Real.exp (2110 * E_sub) := by rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (2110 * E_sub) ≤ (R : ℝ) ^ (ε / 16) :=
        le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) (le_trans hexp_le_R100 hR100_16)
      have hu_le_v : Real.log (u : ℝ) ≤ Real.log (v : ℝ) := Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huv)
      exact ⟨le_trans h2 h3, by linarith only [h2, h3, hu_le_v]⟩
    rcases le_total a b with hab | hba
    · exact hgap_of_le ha hb hab hcop habc
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨a, by ring⟩ (by positivity))))
    · have h := hgap_of_le hb ha hba hcop.symm (by omega)
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨b, by ring⟩ (by positivity))))
      exact ⟨h.2, h.1⟩
  have hgap_a' : H - Real.log (a : ℝ) ≤ (R : ℝ) ^ (ε / 16) := hgap_ab.1
  have hgap_b' : H - Real.log (b : ℝ) ≤ (R : ℝ) ^ (ε / 16) := hgap_ab.2
  have hgap_c' : H - Real.log (c_nat : ℝ) ≤ (R : ℝ) ^ (ε / 16) := by rw [sub_self]; positivity
  -- Smooth part `≤ R^(ε/4)` directly from `c_exp_smooth_part_subpoly`!
  have hsmooth : ∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
      ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R : ℝ) ^ (ε / 4) := by
    have h1 := c_exp_smooth_part_subpoly ha hb hcop habc hL_ge3 (show (0 : ℝ) ≤ (R : ℝ) ^ (ε / 8) by positivity)
    have hE_pos : 0 < E_sub := by dsimp only [E_sub]; positivity
    calc _ ≤ Real.exp (2110 * E_sub) * (R : ℝ) ^ (ε / 8) * Real.exp (10 * E_sub) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hlogM_cube_le (by positivity))
      _ = Real.exp (2120 * E_sub) * (R : ℝ) ^ (ε / 8) := by
          rw [show Real.exp (2110 * E_sub) * (R : ℝ) ^ (ε / 8) * Real.exp (10 * E_sub) =
              (Real.exp (2110 * E_sub) * Real.exp (10 * E_sub)) * (R : ℝ) ^ (ε / 8) by ring,
              ← Real.exp_add, show 2110 * E_sub + 10 * E_sub = 2120 * E_sub by ring]
      _ ≤ (R : ℝ) ^ (ε / 100) * (R : ℝ) ^ (ε / 8) :=
          mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) hexp_le_R100) (by positivity)
      _ ≤ (R : ℝ) ^ (ε / 4) := by
          rw [← Real.rpow_add hR_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
  -- Weighted Pigeonhole on `P_big`: `∃ p ∈ P_big, log p / log R ≤ (2 / 5) * γ_fn p`!
  set P_big : Finset ℕ := (a * b * c_nat).primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  let γ_fn : ℕ → ℝ := fun q => (((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H
  -- Useful universal size bound: `R^(ε/100) ≥ exp(L^(3/4))` (actually `ε * L ≥ L^(3/4)` since `L2 ≤ 4 L^(1/4)`!)
  have hεL_ge : 1000 * L ^ ((3 : ℝ) / 4) ≤ ε * L := by
    have hL2_le : L2 ≤ 4 * L ^ ((1 : ℝ) / 4) := by rw [hL2_eq]; exact log_le_four_rpow_quarter hL_pos
    have hsqrt_L2 : Real.sqrt L2 ≤ 2 * L ^ ((1 : ℝ) / 8) := by
      have h1 := Real.sqrt_le_sqrt hL2_le
      have h2 : Real.sqrt (4 * L ^ ((1 : ℝ) / 4)) = 2 * L ^ ((1 : ℝ) / 8) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hL_pos.le]; norm_num
      linarith only [h1, h2]
    have hpow_split : L ^ ((7 : ℝ) / 8) * L ^ ((1 : ℝ) / 8) = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have h1 : 1000 * L ^ ((7 : ℝ) / 8) ≤ (2000 / Real.sqrt L2) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr (by linarith only [hL2_ge]))]
      calc 1000 * L ^ ((7 : ℝ) / 8) * Real.sqrt L2
          ≤ 1000 * L ^ ((7 : ℝ) / 8) * (2 * L ^ ((1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left hsqrt_L2 (by positivity)
        _ = 2000 * (L ^ ((7 : ℝ) / 8) * L ^ ((1 : ℝ) / 8)) := by ring
        _ = 2000 * L := by rw [hpow_split]
    have h2 : L ^ ((3 : ℝ) / 4) ≤ L ^ ((7 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) (le_trans h1 (mul_le_mul_of_nonneg_right hε_ge_inv_sqrt hL_pos.le))
  have hsum_Pbig_ge : (5 : ℝ) / 2 ≤ ∑ q ∈ P_big, γ_fn q := by
    have hlog_abc : Real.log ((a * b * c_nat : ℕ) : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c_nat : ℝ) := by
      push_cast
      rw [Real.log_mul (mul_pos (by exact_mod_cast ha) (by exact_mod_cast hb)).ne' (by exact_mod_cast hc1 : (0 : ℝ) < (c_nat : ℝ)).ne',
          Real.log_mul (by exact_mod_cast ha : (0 : ℝ) < (a : ℝ)).ne' (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ)).ne']
    have hsum_all : Real.log ((a * b * c_nat : ℕ) : ℝ) =
        (∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
          ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) hc1)]
      have hnot : P_big = (a * b * c_nat).primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)) := by
        ext q; simp only [P_big, Finset.mem_filter, not_le]
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    have herr : 2 * (R : ℝ) ^ (ε / 16) + (R : ℝ) ^ (ε / 4) ≤ (1 / 2) * H := by
      have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
      have h6_le : (6 : ℝ) ≤ (R : ℝ) ^ (3 * ε / 4) := by
        rw [Real.rpow_def_of_pos hR_pos]
        have h34 : (6 : ℝ) ≤ (3 / 4) * (ε * L) := by
          have hL34 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
          linarith only [hεL_ge, hL34]
        have h34' : (6 : ℝ) ≤ L * (3 * ε / 4) + 1 := by
          rw [show L * (3 * ε / 4) = (3 / 4) * (ε * L) by ring]; linarith only [h34]
        exact le_trans h34' (Real.add_one_le_exp (L * (3 * ε / 4)))
      have hpow : (R : ℝ) ^ (3 * ε / 4) * (R : ℝ) ^ (ε / 4) = (R : ℝ) ^ ε := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      calc 2 * (R : ℝ) ^ (ε / 16) + (R : ℝ) ^ (ε / 4)
          ≤ (1 / 2) * (6 * (R : ℝ) ^ (ε / 4)) := by linarith only [h1]
        _ ≤ (1 / 2) * ((R : ℝ) ^ (3 * ε / 4) * (R : ℝ) ^ (ε / 4)) := by
            nlinarith only [h6_le, Real.rpow_pos_of_pos hR_pos (ε / 4)]
        _ = (1 / 2) * (R : ℝ) ^ ε := by rw [hpow]
        _ ≤ (1 / 2) * H := by linarith only [hH_big]
    have hsum_H : ((5 : ℝ) / 2) * H ≤ ∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) := by
      linarith only [hlog_abc, hsum_all, hgap_a', hgap_b', hsmooth, herr]
    have hdiv : ∑ q ∈ P_big, γ_fn q = (∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H := by
      dsimp only [γ_fn]; rw [Finset.sum_div]
    rw [hdiv, le_div_iff₀ hH_pos]; exact hsum_H
  have hex_weighted : ∃ p ∈ P_big, Real.log (p : ℝ) / L ≤ (2 / 5) * γ_fn p := by
    by_contra hnone; push Not at hnone
    have hsum_x_le : ∑ q ∈ P_big, (Real.log (q : ℝ) / L) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hL_pos]
      have hpos_q : ∀ q ∈ P_big, (q : ℝ) ≠ 0 := fun q hq =>
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne'
      rw [← Real.log_prod hpos_q]
      have hprod_le : ∏ q ∈ P_big, q ≤ R :=
        Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      exact Real.log_le_log (Finset.prod_pos fun q hq =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le)
    have hPbig_ne : P_big.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_Pbig_ge; linarith only [hsum_Pbig_ge]
    have hstrict : ∑ q ∈ P_big, ((2 / 5) * γ_fn q) < ∑ q ∈ P_big, (Real.log (q : ℝ) / L) :=
      Finset.sum_lt_sum_of_nonempty hPbig_ne hnone
    rw [← Finset.mul_sum] at hstrict
    linarith only [hsum_Pbig_ge, hstrict, hsum_x_le]
  obtain ⟨p, hp_big_mem, hp_wt⟩ := hex_weighted
  have hp_pf : p ∈ (a * b * c_nat).primeFactors := (Finset.mem_filter.mp hp_big_mem).1
  have hp_big : (R : ℝ) ^ (ε / 8) < (p : ℝ) := (Finset.mem_filter.mp hp_big_mem).2
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  -- Verify ALL 10 dynamic thresholds for `p` using `hL2_ge : 10^16 ≤ L2`!
  set γ_p : ℝ := γ_fn p
  have hγp_le1 : γ_p ≤ 1 := by
    dsimp only [γ_p, γ_fn]; rw [div_le_one hH_pos]
    have hpdvd : p ∣ a * b * c_nat := Nat.dvd_of_mem_primeFactors hp_pf
    rcases hp_pr.dvd_mul.mp hpdvd with hab_d | hc_d
    · rcases hp_pr.dvd_mul.mp hab_d with ha_d | hb_d
      · have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d h)
        have hnc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd ha_d h)
        have heq : (a * b * c_nat).factorization p = a.factorization p := by
          rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnc]
        rw [heq]
        have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
          (by exact_mod_cast Nat.le_of_dvd ha (Nat.ordProj_dvd a p) : (p : ℝ) ^ a.factorization p ≤ (a : ℝ))
        rw [Real.log_pow] at h1
        exact le_trans h1 (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat)))
      · have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hb_d)
        have hnc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hb_d h)
        have heq : (a * b * c_nat).factorization p = b.factorization p := by
          rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnc]
        rw [heq]
        have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
          (by exact_mod_cast Nat.le_of_dvd hb (Nat.ordProj_dvd b p) : (p : ℝ) ^ b.factorization p ≤ (b : ℝ))
        rw [Real.log_pow] at h1
        exact le_trans h1 (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat)))
    · have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hc_d)
      have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hc_d)
      have heq : (a * b * c_nat).factorization p = c_nat.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
      rw [heq]
      have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
        (by exact_mod_cast Nat.le_of_dvd hc1 (Nat.ordProj_dvd c_nat p) : (p : ℝ) ^ c_nat.factorization p ≤ (c_nat : ℝ))
      rwa [Real.log_pow] at h1
  have hγp_ge : (5 / 16) * ε ≤ γ_p := by
    have hlogp_ge : (ε / 8) * L ≤ Real.log (p : ℝ) := by
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hp_big
      rw [Real.log_rpow hR_pos] at h1; exact h1.le
    have h1 : ε / 8 ≤ Real.log (p : ℝ) / L := (le_div_iff₀ hL_pos).mpr hlogp_ge
    linarith only [le_trans h1 hp_wt]
  have hγp_pos : 0 < γ_p := lt_of_lt_of_le (by positivity) hγp_ge
  set τ : ℝ := min (1 / 2) (ε / (2 * γ_p))
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_ge_eps2 : ε / 2 ≤ τ := le_min (by linarith only [hε_le])
    (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hγp_le1, hε_pos])
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge_eps2
  have hτ2γ_ge : ε ^ 2 / 4 ≤ τ ^ 2 * γ_p := by
    by_cases hcase : ε / (2 * γ_p) ≤ 1 / 2
    · rw [show τ = ε / (2 * γ_p) from min_eq_right hcase]
      have hrew : (ε / (2 * γ_p)) ^ 2 * γ_p = ε ^ 2 / (4 * γ_p) := by field_simp [hγp_pos.ne']; ring
      rw [hrew, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hγp_le1, sq_nonneg ε]
    · push Not at hcase
      rw [show τ = 1 / 2 from min_eq_left hcase.le]
      nlinarith only [hγp_ge, hε_pos, hε_le]
  set δ : ℝ := (τ / 5) * γ_p
  set K : ℕ := ⌈40 / τ⌉₊
  set η : ℝ := τ / 80
  set M_bud : ℝ := (τ * γ_p) / 200
  set r : ℕ := max 2 ⌈64 * (K : ℝ) / (δ / 2)⌉₊
  set M_fejer : ℕ := 32 * r ^ 2
  set B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 32 * (K : ℝ) / (ε * γ_p)
  set C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
  set C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
  -- Explicit upper bounds in terms of `ε` and `L2`:
  have hK_le : (K : ℝ) ≤ 41 / τ := by
    have h1 : (K : ℝ) ≤ 40 / τ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ 1 / τ := (one_le_div hτ_pos).mpr (by linarith only [hτ_le_half])
    linarith only [h1, h2, show 40 / τ + 1 / τ = 41 / τ by ring]
  have hr_le : (r : ℝ) ≤ 110000 / ε ^ 2 := by
    have hfrac_le : 64 * (K : ℝ) / (δ / 2) ≤ 105000 / ε ^ 2 := by
      have h1 : 64 * (K : ℝ) / (δ / 2) ≤ 64 * (41 / τ) / ((τ / 5) * γ_p / 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le (by norm_num)) (by dsimp only [δ]; positivity)
      have h2 : 64 * (41 / τ) / ((τ / 5) * γ_p / 2) = 26240 / (τ ^ 2 * γ_p) := by
        field_simp [hτ_pos.ne', hγp_pos.ne']; ring
      have h3 : 26240 / (τ ^ 2 * γ_p) ≤ 26240 / (ε ^ 2 / 4) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hτ2γ_ge
      have h4 : 26240 / (ε ^ 2 / 4) = 104960 / ε ^ 2 := by field_simp [hε_pos.ne']; ring
      have h5 : 104960 / ε ^ 2 ≤ 105000 / ε ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, h2, h3, h4, h5]
    have h2_le : (2 : ℝ) ≤ 110000 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hε_le, hε_pos]
    have hceil_le : (⌈64 * (K : ℝ) / (δ / 2)⌉₊ : ℝ) ≤ 110000 / ε ^ 2 := by
      have h1 := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 64 * (K : ℝ) / (δ / 2) by dsimp only [δ]; positivity)).le
      have h100 : (1 : ℝ) ≤ 5000 / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith only [hε_le, hε_pos]
      linarith only [h1, hfrac_le, h100, show 105000 / ε ^ 2 + 5000 / ε ^ 2 = 110000 / ε ^ 2 by ring]
    rcases max_choice 2 ⌈64 * (K : ℝ) / (δ / 2)⌉₊ with h | h
    · rw [show r = 2 from h]; push_cast; exact h2_le
    · rw [show r = ⌈64 * (K : ℝ) / (δ / 2)⌉₊ from h]; exact hceil_le
  have h1000_le_sqrt : 1000 / ε ≤ Real.sqrt L2 := by
    have h1 : 1000 / ε = (1 / 2) * Real.sqrt (L2 / L3) := by
      dsimp only [ε]
      rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
      field_simp [(Real.sqrt_pos.mpr (by linarith only [hL2_ge])).ne', (Real.sqrt_pos.mpr (by linarith only [hL3_gt1])).ne']
      ring
    have h2 : L2 / L3 ≤ L2 := div_le_self (by linarith only [hL2_ge]) hL3_gt1.le
    have h3 := Real.sqrt_le_sqrt h2
    linarith only [h1, h3, Real.sqrt_nonneg L2]
  have hCNK_le : C_NK ≤ 2 * L ^ ((1 : ℝ) / 10) := by
    have hbase_le : 16 * (r : ℝ) / η ≤ (1000 / ε) ^ (3 : ℕ) := by
      have hη_ge : ε / 160 ≤ η := by dsimp only [η]; linarith only [hτ_ge_eps2]
      calc 16 * (r : ℝ) / η
          ≤ 16 * (110000 / ε ^ 2) / (ε / 160) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr_le (by norm_num)) (by positivity) hη_ge
        _ = 281600000 / ε ^ 3 := by field_simp [hε_pos.ne']; ring
        _ ≤ 10 ^ 9 / ε ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ = (1000 / ε) ^ (3 : ℕ) := by ring
    have hbase_pos : 0 < 16 * (r : ℝ) / η := by
      have hr_p : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      dsimp only [η]; positivity
    have hlog_base : Real.log (16 * (r : ℝ) / η) ≤ (3 / 2) * L3 := by
      have h1 := Real.log_le_log hbase_pos hbase_le
      rw [Real.log_pow, Nat.cast_ofNat] at h1
      have h2 := Real.log_le_log (by positivity) h1000_le_sqrt
      rw [Real.log_sqrt (by linarith only [hL2_ge]), ← hL3_eq] at h2
      linarith only [h1, h2]
    have hpow_le : (16 * (r : ℝ) / η) ^ r ≤ L ^ ((1 : ℝ) / 10) := by
      rw [← Real.log_le_log_iff (pow_pos hbase_pos r) (Real.rpow_pos_of_pos hL_pos _),
          Real.log_pow, Real.log_rpow hL_pos, ← hL2_eq]
      have hε2_eq : ε ^ 2 = 4000000 * (L3 / L2) := by
        dsimp only [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hr_L2 : (r : ℝ) ≤ (11 / 400) * (L2 / L3) := by
        calc (r : ℝ) ≤ 110000 / ε ^ 2 := hr_le
          _ = 110000 / (4000000 * (L3 / L2)) := by rw [hε2_eq]
          _ = (11 / 400) * (L2 / L3) := by field_simp [(by linarith only [hL2_ge] : L2 ≠ 0), (by linarith only [hL3_gt1] : L3 ≠ 0)]; ring
      calc (r : ℝ) * Real.log (16 * (r : ℝ) / η)
          ≤ ((11 / 400) * (L2 / L3)) * ((3 / 2) * L3) := by
            by_cases hln : 0 ≤ Real.log (16 * (r : ℝ) / η)
            · exact mul_le_mul hr_L2 hlog_base hln (by positivity)
            · push Not at hln
              exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hln.le) (by positivity)
        _ = (33 / 800) * L2 := by field_simp [(by linarith only [hL3_gt1] : L3 ≠ 0)]; ring
        _ ≤ (1 / 10) * L2 := by linarith only [hL2_ge]
    have hL10_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 10) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
    dsimp only [C_NK]; linarith only [hpow_le, hL10_ge1]
  have hinv_eps_le : 1 / ε ≤ L2 := by
    have h1 : 1 / ε ≤ 1000 / ε := div_le_div_of_nonneg_right (by norm_num) hε_pos.le
    have h2 : Real.sqrt L2 ≤ L2 := by
      have := Real.sqrt_le_sqrt (show L2 ≤ L2 ^ 2 by nlinarith only [hL2_ge])
      rwa [Real.sqrt_sq (by linarith only [hL2_ge])] at this
    exact le_trans (le_trans h1 h1000_le_sqrt) h2
  have hL2_le_L10 : L2 ≤ L ^ ((1 : ℝ) / 10) := by
    have h1 : Real.log (L ^ ((1 : ℝ) / 10)) ≤ L ^ ((1 : ℝ) / 10) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos _)
    rw [Real.log_rpow hL_pos, ← hL2_eq] at h1
    -- Even simpler: `L2 / 10 ≤ L^(1/10)`, and we need `L2 ≤ L^(1/10)`: use `L^(1/20)`!
    have h2 : Real.log (L ^ ((1 : ℝ) / 20)) ≤ L ^ ((1 : ℝ) / 20) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos _)) (by linarith)
    rw [Real.log_rpow hL_pos, ← hL2_eq] at h2
    have h20 : (20 : ℝ) ≤ L ^ ((1 : ℝ) / 20) := by
      have hL20 : (20 : ℝ) ^ 20 ≤ L := by
        have h3 : (20 : ℝ) ^ 20 ≤ Real.exp ((10 : ℝ) ^ 16) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 16) 3
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          norm_num at hsum ⊢
          linarith only [hsum]
        exact le_trans h3 hL_ge_exp16
      have h4 := Real.rpow_le_rpow (by positivity) hL20 (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast (20 : ℝ) 20, ← Real.rpow_mul (by norm_num),
          show ((20 : ℕ) : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one] at h4
      exact h4
    calc L2 ≤ 20 * L ^ ((1 : ℝ) / 20) := by linarith only [h2]
      _ ≤ L ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 20) := mul_le_mul_of_nonneg_right h20 (by positivity)
      _ = L ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hL_pos]; norm_num
  have hMbud_ge : ε ^ 2 / 6400 ≤ M_bud := by dsimp only [M_bud]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
  have hδ_ge : ε ^ 2 / 32 ≤ δ := by dsimp only [δ]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
  have hL_pow_le_R : ∀ (c_exp : ℝ), 0 < c_exp → (1 : ℝ) / 100 ≤ c_exp →
      L ^ (30 : ℕ) ≤ (R : ℝ) ^ (c_exp * ε) := fun c_exp hc_pos hc_ge => by
    rw [← Real.log_le_log_iff (pow_pos hL_pos 30) (Real.rpow_pos_of_pos hR_pos _),
        Real.log_pow, Nat.cast_ofNat, ← hL2_eq, Real.log_rpow hR_pos]
    have hL34_ge : 30 * L2 ≤ (1 / 100) * (1000 * L ^ ((3 : ℝ) / 4)) := by
      have h1 : L2 ≤ L ^ ((1 : ℝ) / 10) := hL2_le_L10
      have h2 : L ^ ((1 : ℝ) / 10) * 3 ≤ L ^ ((3 : ℝ) / 4) := by
        have h3 : (3 : ℝ) ≤ L ^ ((13 : ℝ) / 20) := by
          have hL1 : (3 : ℝ) ≤ L ^ ((1 : ℝ) / 10) := le_trans (by linarith only [hL2_ge]) hL2_le_L10
          have hmono : L ^ ((1 : ℝ) / 10) ≤ L ^ ((13 : ℝ) / 20) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
          exact le_trans hL1 hmono
        have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 10))
        rw [← Real.rpow_add hL_pos, show (1 : ℝ) / 10 + 13 / 20 = 3 / 4 by norm_num] at hmul
        linarith only [hmul]
      nlinarith only [h1, h2]
    have h3 : (1 / 100) * (ε * L) ≤ (c_exp * ε) * L := by
      have hnn : 0 ≤ ε * L := by positivity
      nlinarith only [hc_ge, hnn]
    linarith only [hL34_ge, hεL_ge, h3]
  -- Assemble all 10 thresholds!
  have h10_thresh :
      max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) ∧
      30 / M_bud ≤ (R : ℝ) ^ (ε / 12) ∧
      (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) ∧
      (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε ∧
      (10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ_p)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε ∧
      (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) ∧
      C_pig ≤ (R : ℝ) ^ (ε / 30) ∧
      (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) ∧
      C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) ∧
      H ≤ (R : ℝ) := by
    have hL_ge_L2 : L2 ≤ L := le_trans hL2_le_L10 (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 1)) (by rw [Real.rpow_one]))
    have hinv_eps_L10 : 1 / ε ≤ L ^ ((1 : ℝ) / 10) := le_trans hinv_eps_le hL2_le_L10
    have h10_16_le_L10 : (10 : ℝ) ^ 16 ≤ L ^ ((1 : ℝ) / 10) := le_trans hL2_ge hL2_le_L10
    have hL10_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 10) := by linarith only [h10_16_le_L10]
    have hL10_pow : ∀ k : ℕ, (L ^ ((1 : ℝ) / 10)) ^ k ≤ L ^ k := fun k =>
      pow_le_pow_left₀ (by positivity) (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 1)) (by rw [Real.rpow_one])) k
    have hinv_Mbud : 1 / M_bud ≤ L := by
      have h1 : 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := by
        rw [div_le_iff₀ (by dsimp only [M_bud]; positivity)]
        have h2 : 6400 * (1 / ε) ^ 2 * (ε ^ 2 / 6400) = 1 := by field_simp [hε_pos.ne']
        have h3 := mul_le_mul_of_nonneg_left hMbud_ge (show (0 : ℝ) ≤ 6400 * (1 / ε) ^ 2 by positivity)
        linarith only [h2, h3]
      calc 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := h1
        _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 2 :=
            mul_le_mul (by linarith only [h10_16_le_L10]) (pow_le_pow_left₀ (by positivity) hinv_eps_L10 2) (by positivity) (by positivity)
        _ = L ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hr_L : (r : ℝ) ≤ L := by
      calc (r : ℝ) ≤ 110000 * (1 / ε) ^ 2 := by rw [show 110000 * (1 / ε) ^ 2 = 110000 / ε ^ 2 by ring]; exact hr_le
        _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 2 :=
            mul_le_mul (by linarith only [h10_16_le_L10]) (pow_le_pow_left₀ (by positivity) hinv_eps_L10 2) (by positivity) (by positivity)
        _ = L ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hK_L : (K : ℝ) ≤ L := by
      calc (K : ℝ) ≤ 41 / τ := hK_le
        _ ≤ 82 * (1 / ε) := by
            rw [show 82 * (1 / ε) = 41 / (ε / 2) by ring]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hτ_ge_eps2
        _ ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
            mul_le_mul (by linarith only [h10_16_le_L10]) hinv_eps_L10 (by positivity) (by positivity)
        _ = L ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have h1 : max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ L := by
      refine max_le (le_trans h1000_le_sqrt (le_trans (by
        have := Real.sqrt_le_sqrt (show L2 ≤ L2 ^ 2 by nlinarith only [hL2_ge])
        rwa [Real.sqrt_sq (by linarith only [hL2_ge])] at this) hL_ge_L2)) ?_
      have hM : 1 / M_bud ≤ 6400 * (L ^ ((1 : ℝ) / 10)) ^ 2 := by
        have h1' : 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := by
          rw [div_le_iff₀ (by dsimp only [M_bud]; positivity)]
          have h2' : 6400 * (1 / ε) ^ 2 * (ε ^ 2 / 6400) = 1 := by field_simp [hε_pos.ne']
          have h3' := mul_le_mul_of_nonneg_left hMbud_ge (show (0 : ℝ) ≤ 6400 * (1 / ε) ^ 2 by positivity)
          linarith only [h2', h3']
        exact le_trans h1' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_eps_L10 2) (by norm_num))
      calc C_NK * 16 / (ε * M_bud)
          = C_NK * 16 * (1 / ε) * (1 / M_bud) := by ring
        _ ≤ (2 * L ^ ((1 : ℝ) / 10)) * 16 * L ^ ((1 : ℝ) / 10) * (6400 * (L ^ ((1 : ℝ) / 10)) ^ 2) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hCNK_le (by norm_num)) hinv_eps_L10 (by positivity) (by positivity))
              hM (by dsimp only [M_bud]; positivity) (by positivity)
        _ = 204800 * (L ^ ((1 : ℝ) / 10)) ^ 4 := by ring
        _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [h10_16_le_L10]) (by positivity)
        _ = L ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 4, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hL_le_L30 : ∀ k : ℕ, k ≤ 30 → L ^ k ≤ L ^ (30 : ℕ) := fun k hk => pow_le_pow_right₀ (by linarith only [hL_ge3]) hk
    have h2 : 30 / M_bud ≤ (R : ℝ) ^ (ε / 12) := by
      have hle : 30 / M_bud ≤ L ^ (30 : ℕ) := by
        calc 30 / M_bud = 30 * (1 / M_bud) := by ring
          _ ≤ L * L := mul_le_mul (by linarith only [hL_ge_exp16, Real.add_one_le_exp ((10 : ℝ) ^ 16)]) hinv_Mbud (by dsimp only [M_bud]; positivity) hL_pos.le
          _ = L ^ 2 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 2 (by omega)
      exact le_trans hle (by simpa only [show (1 / 12 : ℝ) * ε = ε / 12 by ring] using hL_pow_le_R (1 / 12) (by norm_num) (by norm_num))
    have h3 : (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) := by
      have hle : (16 / ε + 3) / M_bud ≤ L ^ (30 : ℕ) := by
        have h16 : 16 / ε + 3 ≤ L ^ 2 := by
          have : 16 * (1 / ε) + 3 ≤ 19 * L := by
            have := le_trans hinv_eps_le hL_ge_L2; linarith only [this, hL_ge3]
          have h19 : (19 : ℝ) ≤ L := by linarith only [hL_ge_exp16, Real.add_one_le_exp ((10 : ℝ) ^ 16)]
          nlinarith only [this, h19, hL_pos, show 16 / ε = 16 * (1 / ε) by ring]
        calc (16 / ε + 3) / M_bud = (16 / ε + 3) * (1 / M_bud) := by ring
          _ ≤ L ^ 2 * L := mul_le_mul h16 hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
          _ = L ^ 3 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 3 (by omega)
      exact le_trans hle (by simpa only [show (1 / 4 : ℝ) * ε = ε / 4 by ring] using hL_pow_le_R (1 / 4) (by norm_num) (by norm_num))
    have h4 : (2 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud ≤ (R : ℝ) ^ ε := by
      have hle : (2 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud ≤ L ^ (30 : ℕ) := by
        have hCNK_L : C_NK ≤ 2 * L := le_trans hCNK_le (mul_le_mul_of_nonneg_left (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 1)) (by rw [Real.rpow_one])) (by norm_num))
        have hfac : 2 * C_NK * ((r : ℝ) + 2) + 2 ≤ 10 * L ^ 2 := by
          have hr2 : (r : ℝ) + 2 ≤ 2 * L := by linarith only [hr_L, hL_ge3]
          nlinarith only [hCNK_L, hr2, hL_ge3]
        calc (2 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud
            = (2 * C_NK * ((r : ℝ) + 2) + 2) * L * (1 / M_bud) := by ring
          _ ≤ (10 * L ^ 2) * L * L := mul_le_mul (mul_le_mul_of_nonneg_right hfac hL_pos.le) hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
          _ ≤ L * L ^ 2 * L * L := by
              have h10L : (10 : ℝ) ≤ L := by linarith only [hL_ge_exp16, Real.add_one_le_exp ((10 : ℝ) ^ 16)]
              nlinarith only [h10L, pow_pos hL_pos 4, show (10 * L ^ 2) * L * L = 10 * L ^ 4 by ring, show L * L ^ 2 * L * L = L * L ^ 4 by ring]
          _ = L ^ 5 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 5 (by omega)
      exact le_trans hle (by simpa only [one_mul] using hL_pow_le_R 1 (by norm_num) (by norm_num))
    have h5 : (10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ_p)) * L ≤ (R : ℝ) ^ ε := by
      have hle : (10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ_p)) * L ≤ L ^ (30 : ℕ) := by
        have hinv_ηγ : 1 / (η * γ_p) ≤ 1000 * L ^ 2 := by
          have h1 : ε ^ 2 / 600 ≤ η * γ_p := by dsimp only [η]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
          rw [div_le_iff₀ (by dsimp only [η]; positivity)]
          have h2 : 1000 * L ^ 2 * (ε ^ 2 / 600) ≥ 1 := by
            have hL_ge_inve : 1 / ε ≤ L := le_trans hinv_eps_le hL_ge_L2
            have hL2e2 : 1 ≤ L ^ 2 * ε ^ 2 := by
              have hsq := pow_le_pow_left₀ (by positivity) hL_ge_inve 2
              have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
              have hsimp : (1 / ε) ^ 2 * ε ^ 2 = 1 := by field_simp [hε_pos.ne']
              linarith only [hm, hsimp]
            nlinarith only [hL2e2]
          nlinarith only [h1, h2, pow_pos hL_pos 2]
        have h107 : (10 : ℝ) ^ 7 ≤ L := by linarith only [hL_ge_exp16, Real.add_one_le_exp ((10 : ℝ) ^ 16)]
        have h1000L : (1000 : ℝ) ≤ L := by linarith only [h107]
        calc (10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ_p)) * L
            = 10 ^ 7 * (K : ℝ) * (r : ℝ) * (1 / (η * γ_p)) * L := by ring
          _ ≤ L * L * L * (L * L ^ 2) * L := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul h107 hK_L (Nat.cast_nonneg _) hL_pos.le)
                hr_L (Nat.cast_nonneg _) (by positivity)) (le_trans hinv_ηγ (mul_le_mul_of_nonneg_right h1000L (by positivity)))
                (by dsimp only [η]; positivity) (by positivity)) hL_pos.le
          _ = L ^ 7 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 7 (by omega)
      exact le_trans hle (by simpa only [one_mul] using hL_pow_le_R 1 (by norm_num) (by norm_num))
    have h6 : (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) := by
      rw [Real.rpow_def_of_pos hR_pos]
      have hε2L : (8 : ℝ) ≤ L * (ε ^ 2 / 16) := by
        have h1 : 4000000 / L2 ≤ ε ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hε_ge_inv_sqrt 2
          rw [div_pow, Real.sq_sqrt (by linarith only [hL2_ge])] at hsq; norm_num at hsq; exact hsq
        have h2 : L / L2 ≥ L ^ ((9 : ℝ) / 10) := by
          rw [ge_iff_le, le_div_iff₀ (by linarith only [hL2_ge])]
          calc L ^ ((9 : ℝ) / 10) * L2 ≤ L ^ ((9 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) := mul_le_mul_of_nonneg_left hL2_le_L10 (by positivity)
            _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
        have h3 : (1 : ℝ) ≤ L ^ ((9 : ℝ) / 10) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
        have h4 : L * (4000000 / L2 / 16) ≤ L * (ε ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by norm_num)) hL_pos.le
        nlinarith only [h2, h3, h4, show L * (4000000 / L2 / 16) = 250000 * (L / L2) by ring]
      exact le_trans hε2L (le_trans (by linarith) (Real.add_one_le_exp _))
    have h7 : C_pig ≤ (R : ℝ) ^ (ε / 30) := by
      have hB_le : (B_const : ℝ) ≤ L ^ 2 := by
        have h64 : 64 / (ε * M_bud) + 2 ≤ L ^ 2 := by
          have h1 : 64 / (ε * M_bud) = 64 * (1 / ε) * (1 / M_bud) := by ring
          have h64_le : 64 * (1 / ε) ≤ L ^ ((1 : ℝ) / 5) := by
            calc 64 * (1 / ε) ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
                  mul_le_mul (by linarith only [h10_16_le_L10]) hinv_eps_L10 (by positivity) (by positivity)
              _ = L ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hL_pos]; norm_num
          have h2 : 64 * (1 / ε) * (1 / M_bud) ≤ (1 / 2) * L ^ 2 := by
            have hL15 : L ^ ((1 : ℝ) / 5) ≤ (1 / 2) * L := by
              have h3 : (2 : ℝ) ≤ L ^ ((4 : ℝ) / 5) := by
                have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 4 / 5)
                linarith only [this, h10_16_le_L10]
              have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 5))
              rw [← Real.rpow_add hL_pos, show (1 : ℝ) / 5 + 4 / 5 = 1 by norm_num, Real.rpow_one] at h4
              linarith only [h4]
            calc 64 * (1 / ε) * (1 / M_bud) ≤ ((1 / 2) * L) * L := mul_le_mul (le_trans h64_le hL15) hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
              _ = (1 / 2) * L ^ 2 := by ring
          nlinarith only [h1, h2, hL_ge3]
        rcases max_choice 1 (⌈64 / (ε * M_bud)⌉₊ + 1) with h | h
        · rw [show B_const = 1 from h]; push_cast; nlinarith only [hL_ge3]
        · rw [show B_const = ⌈64 / (ε * M_bud)⌉₊ + 1 from h]; push_cast
          have hcl := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 64 / (ε * M_bud) by dsimp only [M_bud]; positivity)).le
          linarith only [hcl, h64]
      have hceil_le : ((⌈8 / ε⌉₊ : ℕ) : ℝ) ≤ 9 / ε := by
        have h1 := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 / ε by positivity)).le
        have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
        linarith only [h1, h2, show 8 / ε + 1 / ε = 9 / ε by ring]
      have hlog_Cpig : Real.log C_pig ≤ (ε / 30) * L := by
        have hB1 : (1 : ℝ) ≤ (B_const : ℝ) ^ (⌈8 / ε⌉₊) := one_le_pow₀ (by exact_mod_cast le_max_left 1 _)
        have hC_le : C_pig ≤ 74 * (L ^ 2) ^ (⌈8 / ε⌉₊) := by
          dsimp only [C_pig]
          have hpow := pow_le_pow_left₀ (Nat.cast_nonneg B_const) hB_le (⌈8 / ε⌉₊)
          linarith only [hB1, hpow]
        have h1 := Real.log_le_log (by dsimp only [C_pig]; positivity) hC_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_ofNat, ← hL2_eq] at h1
        have hlog74 : Real.log 74 ≤ 5 := by
          have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
            simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
          have h5' : (74 : ℝ) ≤ Real.exp 5 := by
            calc (74 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
              _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he27 5
              _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
          have := Real.log_le_log (by norm_num) h5'; rwa [Real.log_exp] at this
        have hprod : (⌈8 / ε⌉₊ : ℝ) * (2 * L2) ≤ 18 * L2 ^ 2 := by
          calc (⌈8 / ε⌉₊ : ℝ) * (2 * L2) ≤ (9 / ε) * (2 * L2) := mul_le_mul_of_nonneg_right hceil_le (by positivity)
            _ = 18 * (1 / ε) * L2 := by ring
            _ ≤ 18 * L2 * L2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_eps_le (by norm_num)) (by positivity)
            _ = 18 * L2 ^ 2 := by ring
        have h18 : 5 + 18 * L2 ^ 2 ≤ (1 / 30) * (1000 * L ^ ((3 : ℝ) / 4)) := by
          have hL2sq : L2 ^ 2 ≤ L ^ ((1 : ℝ) / 5) := by
            have hsq := pow_le_pow_left₀ (by positivity) hL2_le_L10 2
            rwa [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le,
                show ((1 : ℝ) / 10) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num] at hsq
          have hmono : L ^ ((1 : ℝ) / 5) ≤ L ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
          have hL34_ge1 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
          linarith only [hL2sq, hmono, hL34_ge1]
        linarith only [h1, hlog74, hprod, h18, hεL_ge]
      rw [Real.rpow_def_of_pos hR_pos]
      calc C_pig = Real.exp (Real.log C_pig) := (Real.exp_log (by dsimp only [C_pig]; positivity)).symm
        _ ≤ Real.exp (L * (ε / 30)) := Real.exp_le_exp.mpr (by linarith only [hlog_Cpig])
    have h8 : (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L ≤ (R : ℝ) ^ (ε / 6) := by
      have hle : (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L ≤ L ^ (30 : ℕ) := by
        have hMf : (M_fejer : ℝ) ≤ 32 * L ^ 2 := by
          dsimp only [M_fejer]; push_cast
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr_L 2) (by norm_num)
        have h16δ : 16 / (ε * δ) ≤ L ^ 4 := by
          have h1 : 16 / (ε * δ) ≤ 512 * (1 / ε) ^ 3 := by
            rw [div_le_iff₀ (by dsimp only [δ]; positivity)]
            have h2 : 512 * (1 / ε) ^ 3 * (ε * (ε ^ 2 / 32)) = 16 := by field_simp [hε_pos.ne']; ring
            have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_ge hε_pos.le) (show (0 : ℝ) ≤ 512 * (1 / ε) ^ 3 by positivity)
            linarith only [h2, h3]
          calc 16 / (ε * δ) ≤ 512 * (1 / ε) ^ 3 := h1
            _ ≤ L * L ^ 3 := mul_le_mul (by linarith only [hL_ge_exp16, Real.add_one_le_exp ((10 : ℝ) ^ 16)])
                (pow_le_pow_left₀ (by positivity) (le_trans hinv_eps_le hL_ge_L2) 3) (by positivity) hL_pos.le
            _ = L ^ 4 := by ring
        have hbr : 2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1 ≤ L ^ 5 := by
          have hL4 : 64 * L ^ 2 + 1 ≤ L ^ 4 := by
            have h65 : (65 : ℝ) ≤ L ^ 2 := by
              have h1e := Real.add_one_le_exp ((10 : ℝ) ^ 16)
              nlinarith only [hL_ge_exp16, h1e, hL_ge3]
            nlinarith only [h65, pow_pos hL_pos 2, hL_ge3]
          have h2L4 : 2 * L ^ 4 ≤ L ^ 5 := by nlinarith only [hL_ge3, pow_pos hL_pos 4]
          linarith only [hMf, h16δ, hL4, h2L4]
        have h8e : 8 / ε ≤ L ^ 2 := by
          have : 8 / ε = 8 * (1 / ε) := by ring
          have h8L : (8 : ℝ) ≤ L := by linarith only [hL_ge_exp16, Real.add_one_le_exp ((10 : ℝ) ^ 16)]
          rw [this]; calc 8 * (1 / ε) ≤ L * L := mul_le_mul h8L (le_trans hinv_eps_le hL_ge_L2) (by positivity) hL_pos.le
            _ = L ^ 2 := by ring
        calc (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L
            ≤ L ^ 5 * L ^ 2 * L := mul_le_mul_of_nonneg_right (mul_le_mul hbr h8e (by positivity) (by positivity)) hL_pos.le
          _ = L ^ 8 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 8 (by omega)
      exact le_trans hle (by simpa only [show (1 / 6 : ℝ) * ε = ε / 6 by ring] using hL_pow_le_R (1 / 6) (by norm_num) (by norm_num))
    have h9 : C_fejer * L ^ 2 < (R : ℝ) ^ (ε / 10) := by
      have hle : C_fejer * L ^ 2 < L ^ (30 : ℕ) := by
        have hMf : (M_fejer : ℝ) ≤ L ^ 3 := by
          dsimp only [M_fejer]; push_cast
          have h32L : (32 : ℝ) ≤ L := by linarith only [hL_ge_exp16, Real.add_one_le_exp ((10 : ℝ) ^ 16)]
          calc 32 * (r : ℝ) ^ 2 ≤ L * L ^ 2 := mul_le_mul h32L (pow_le_pow_left₀ (Nat.cast_nonneg _) hr_L 2) (by positivity) hL_pos.le
            _ = L ^ 3 := by ring
        have hCeX : C_eX ≤ L ^ 4 := by
          have h1 : C_eX ≤ 110 * (K : ℝ) * (1 / ε) ^ 2 := by
            dsimp only [C_eX]
            rw [div_le_iff₀ (by positivity)]
            have h2 : 110 * (K : ℝ) * (1 / ε) ^ 2 * (ε * ((5 / 16) * ε)) = (550 / 16) * (K : ℝ) := by field_simp [hε_pos.ne']; ring
            have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγp_ge hε_pos.le) (show (0 : ℝ) ≤ 110 * (K : ℝ) * (1 / ε) ^ 2 by positivity)
            have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
            linarith only [h2, h3, hKnn]
          have h110L : (110 : ℝ) ≤ L := by linarith only [hL_ge_exp16, Real.add_one_le_exp ((10 : ℝ) ^ 16)]
          calc C_eX ≤ 110 * (K : ℝ) * (1 / ε) ^ 2 := h1
            _ ≤ L * L * L ^ 2 := mul_le_mul (mul_le_mul h110L hK_L (Nat.cast_nonneg _) hL_pos.le)
                (pow_le_pow_left₀ (by positivity) (le_trans hinv_eps_le hL_ge_L2) 2) (by positivity) (by positivity)
            _ = L ^ 4 := by ring
        have h12 : 1 + 12 * C_eX ≤ L ^ 5 := by
          have h13 : (13 : ℝ) ≤ L := by linarith only [hL_ge_exp16, Real.add_one_le_exp ((10 : ℝ) ^ 16)]
          have h1L : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL_ge3])
          have h13L : 13 * L ^ 4 ≤ L ^ 5 := by nlinarith only [h13, pow_pos hL_pos 4]
          linarith only [hCeX, h1L, h13L]
        have h64L : (64 : ℝ) ≤ L := by linarith only [hL_ge_exp16, Real.add_one_le_exp ((10 : ℝ) ^ 16)]
        have hCf_le : C_fejer * L ^ 2 ≤ L ^ 14 := by
          dsimp only [C_fejer]
          calc 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX) * L ^ 2
              ≤ L * (L ^ 3) ^ 2 * L ^ 5 * L ^ 2 := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h64L
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) hMf 2) (by positivity) hL_pos.le) h12 (by dsimp only [C_eX]; positivity) (by positivity)) (by positivity)
            _ = L ^ 14 := by ring
        have hlt : L ^ 14 < L ^ (30 : ℕ) := pow_lt_pow_right₀ (by linarith only [hL_ge3]) (by omega)
        exact lt_of_le_of_lt hCf_le hlt
      exact lt_of_lt_of_le hle (by simpa only [show (1 / 10 : ℝ) * ε = ε / 10 by ring] using hL_pow_le_R (1 / 10) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hlogc_le_R⟩
  -- Dispatch `p` to whichever of `a`, `b`, `c_nat` it divides!
  have hlog_a_le : Real.log (a : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat))
  have hlog_b_le : Real.log (b : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat))
  have hp_dvd_abc : p ∣ a * b * c_nat := Nat.dvd_of_mem_primeFactors hp_pf
  rcases hp_pr.dvd_mul.mp hp_dvd_abc with hp_ab | hp_c
  · rcases hp_pr.dvd_mul.mp hp_ab with hp_a | hp_b
    · have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_a h)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hp_a h)
      have hfact_eq : (a * b * c_nat).factorization p = a.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_nb, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_p = ((a.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * b * a = a * b * c_nat := by ring
      exact kill_at_weighted_prime_subpoly hc1 hb ha hcop_bc.symm hcop_ac.symm hcop.symm
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos
        le_rfl hlog_b_le hlog_a_le hgap_c' hgap_b' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_a, by omega⟩) hp_big (by rwa [← hγ_eq]) hH_big hR_r
        (by rw [← hγ_eq]; exact h10_thresh)
    · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_b)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hp_b h)
      have hfact_eq : (a * b * c_nat).factorization p = b.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_p = ((b.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * a * b = a * b * c_nat := by ring
      exact kill_at_weighted_prime_subpoly hc1 ha hb hcop_ac.symm hcop_bc.symm hcop
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos
        le_rfl hlog_a_le hlog_b_le hgap_c' hgap_a' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_b, by omega⟩) hp_big (by rwa [← hγ_eq]) hH_big hR_r
        (by rw [← hγ_eq]; exact h10_thresh)
  · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hp_c)
    have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hp_c)
    have hfact_eq : (a * b * c_nat).factorization p = c_nat.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
      simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nb]
    have hγ_eq : γ_p = ((c_nat.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
    exact kill_at_weighted_prime_subpoly ha hb hc1 hcop hcop_ac hcop_bc
      (Or.inl habc) rfl hε_pos hε_le hH_pos
      hlog_a_le hlog_b_le le_rfl hgap_a' hgap_b' hsmooth
      (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_c, by omega⟩) hp_big (by rwa [← hγ_eq]) hH_big hR_r
      (by rw [← hγ_eq]; exact h10_thresh)

/-- **주 정리 61.2 (`unconditional_global_subpolynomial_frey_szpiro` — 명시적 부다항식 Frey–Szpiro 정리!!)**:
절대 상수 $C > 0$가 존재하여, 모든 서로소 $a + b = c$의 Frey 타원곡선에서
$$\log \max(|\Delta(E_{a,b})|, |c_4(E_{a,b})|^3) \le
  \exp\!\left(C \cdot \log N \cdot \sqrt{\frac{\log_3 N}{\log_2 N}}\right)$$
($N = \operatorname{rad}(\Delta(E_{a,b}))$)이 성립한다! -/
theorem unconditional_global_subpolynomial_frey_szpiro :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let N : ℝ := (rad (freyCurve a b).Δ.natAbs : ℝ)
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          Real.exp (C * Real.log N * Real.sqrt (log3R N / log2R N)) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_subpolynomial_abc
  -- `6 * exp(C0 * X) + 14 ≤ 20 * exp(C0 * X) = exp(C0 * X + log 20) ≤ exp((C0 + 10) * X)` since `X ≥ log 2 / log 3`?
  -- Better: absorb `log 20 ≤ 4` cleanly by multiplying `C` via `X` lower bound for `R ≥ 2`!
  -- Actually `log(2) * sqrt(log3R / log2R)` can be small for huge `R`, wait: for large `R`, `log R * sqrt(L3/L2) ≥ L^(3/4) ≥ 4`!
  -- Even simpler: for ALL `R ≥ 2`, `Real.log (R : ℝ) * Real.sqrt (log3R R / log2R R) ≥ Real.log 2 * (1 / Real.log 3)`?
  -- Wait: `L * sqrt(L3 / L2) ≥ L / sqrt(L2) ≥ L / sqrt(L) = sqrt(L) ≥ sqrt(log 2) ≥ 0.8` FOR ALL `R ≥ 2`!!
  refine ⟨C0 + 10, by linarith only [hC0_pos], ?_⟩
  intro a b c ha hb hcop habc N
  have hmain := hC0 a b c ha hb hcop habc
  have hN_eq : N = (rad (a * b * c) : ℝ) := by dsimp only [N]; rw [freyCurve_rad_Δ_eq ha hb hcop habc]
  rw [hN_eq]
  set R : ℕ := rad (a * b * c)
  have hc1 : 1 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hΔ_le : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (6 : ℕ) := by
    have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
      rw [freyCurve_Δ habc]
      rw [show (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [hΔ_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have h1 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (c : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)) (Nat.cast_nonneg c)
      linarith only [this, show (c : ℝ) * (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 3 by ring]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2, show ((c : ℝ) ^ 3) ^ 2 = (c : ℝ) ^ 6 by ring]
  have hc4_le : (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤ 110592 * (c : ℝ) ^ (6 : ℕ) := by
    have hc4_eq : (freyCurve a b).c₄.natAbs = 16 * (a ^ 2 + a * b + b ^ 2) := by
      rw [freyCurve_c4]
      rw [show (16 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2)) = ((16 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [hc4_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have h1 : (a : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 2
    have h2 : (b : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le 2
    have h3 : (a : ℝ) * (b : ℝ) ≤ (c : ℝ) ^ 2 := by
      have := mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)
      linarith only [this, show (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 2 by ring]
    have hbase : 16 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) ≤ 48 * (c : ℝ) ^ 2 := by linarith only [h1, h2, h3]
    have h4 := pow_le_pow_left₀ (by positivity) hbase 3
    linarith only [h4, show (48 * (c : ℝ) ^ 2) ^ 3 = 110592 * (c : ℝ) ^ 6 by ring]
  have hmax_le : max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤
      110592 * (c : ℝ) ^ (6 : ℕ) := by
    refine max_le ?_ hc4_le
    have hnn : (0 : ℝ) ≤ (c : ℝ) ^ (6 : ℕ) := by positivity
    linarith only [hΔ_le, hnn]
  have hmax_pos : 0 < max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [freyCurve_Δ habc]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  have hlog_max := Real.log_le_log hmax_pos hmax_le
  rw [Real.log_mul (by norm_num) (pow_pos (by exact_mod_cast (by omega : 0 < c)) 6).ne',
      Real.log_pow, Nat.cast_ofNat] at hlog_max
  have hlog110k : Real.log (110592 : ℝ) ≤ 14 := by
    have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
    have h14 : (110592 : ℝ) ≤ Real.exp 14 := by
      calc (110592 : ℝ) ≤ (2.7 : ℝ) ^ 14 := by norm_num
        _ ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) he27 14
        _ = Real.exp 14 := by rw [← Real.exp_natCast_mul]; norm_num
    have := Real.log_le_log (by norm_num) h14; rwa [Real.log_exp] at this
  set X_R : ℝ := Real.log (R : ℝ) * Real.sqrt (log3R (R : ℝ) / log2R (R : ℝ))
  have hXR_ge : (1 : ℝ) / 3 ≤ X_R := by
    set L : ℝ := Real.log (R : ℝ)
    set L2 : ℝ := log2R (R : ℝ)
    set L3 : ℝ := log3R (R : ℝ)
    have hL_ge : (1 : ℝ) / 2 ≤ L := by
      have he05 : Real.exp (0.5 : ℝ) ≤ 2 := by
        have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        nlinarith only [hsq, he3, Real.exp_pos (0.5 : ℝ)]
      have := Real.log_le_log (Real.exp_pos 0.5) (le_trans he05 hR_r); rw [Real.log_exp] at this; linarith only [this]
    have hL2_gt1 : 1 < L2 := log2R_gt_one (R : ℝ)
    have hL3_gt1 : 1 < L3 := log3R_gt_one (R : ℝ)
    have hL2_le_2L : L2 ≤ 2 * L := by
      dsimp only [L2, log2R]
      by_cases h : L ≤ 3
      · rw [max_eq_left h]
        have hlog3_le : Real.log 3 ≤ 1.15 := by
          have he : (3 : ℝ) ≤ Real.exp (1.15 : ℝ) := by
            have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.15) 5
            simp [Finset.sum_range_succ, Nat.factorial] at h1; norm_num at h1; linarith only [h1]
          have := Real.log_le_log (by norm_num) he; rwa [Real.log_exp] at this
        -- Actually `log 3 ≤ 1.15` vs `2 * (1/2) = 1`, let's use `log 2 ≥ 0.69` so `2 * L ≥ 1.38 > 1.15`!
        have hL69 : (69 : ℝ) / 100 ≤ L := by
          have := Real.log_two_gt_d9
          have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hR_r
          linarith only [this, h2]
        linarith only [hlog3_le, hL69]
      · push Not at h; rw [max_eq_right h.le]; exact le_trans (log_le_half_self (by linarith only [h])) (by linarith only [h])
    have hL2_le_L2 : L2 ≤ 4 * L ^ 2 := by nlinarith only [hL2_le_2L, hL_ge]
    have hsq : ((1 : ℝ) / 3) ^ 2 ≤ L ^ 2 * (L3 / L2) := by
      rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hL2_gt1])]
      have h1 : (1 / 9 : ℝ) * (4 * L ^ 2) ≤ L ^ 2 * L3 := by nlinarith only [hL3_gt1, sq_nonneg L]
      nlinarith only [hL2_le_L2, h1]
    have h2 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num), Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq (by linarith only [hL_ge])] at h2
    exact h2
  have h20_le : 20 ≤ Real.exp (10 * X_R) := by
    have h1 : (10 : ℝ) / 3 ≤ 10 * X_R := by linarith only [hXR_ge]
    have h2 : (20 : ℝ) ≤ Real.exp ((10 : ℝ) / 3) := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 3) 6
      simp [Finset.sum_range_succ, Nat.factorial] at h3; norm_num at h3; linarith only [h3]
    exact le_trans h2 (Real.exp_le_exp.mpr h1)
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (C0 * X_R) := Real.one_le_exp (by nlinarith only [hC0_pos, hXR_ge])
  have hmain' : Real.log (c : ℝ) ≤ Real.exp (C0 * X_R) := by
    simpa only [X_R, mul_assoc] using hmain
  calc Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)))
      ≤ 14 + 6 * Real.log (c : ℝ) := by linarith only [hlog_max, hlog110k]
    _ ≤ 14 + 6 * Real.exp (C0 * X_R) := by linarith only [hmain']
    _ ≤ 20 * Real.exp (C0 * X_R) := by linarith only [h1_le_exp]
    _ ≤ Real.exp (10 * X_R) * Real.exp (C0 * X_R) := mul_le_mul_of_nonneg_right h20_le (Real.exp_pos _).le
    _ = Real.exp ((C0 + 10) * Real.log (R : ℝ) * Real.sqrt (log3R (R : ℝ) / log2R (R : ℝ))) := by
        rw [← Real.exp_add]; congr 1; dsimp only [X_R]; ring

end SubpolynomialAbc

end AbcResearch
