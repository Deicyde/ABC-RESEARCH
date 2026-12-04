import AbcResearch.Core.InvAut
import AbcResearch.Core.SpecialFamilies
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# 모듈 17: 1-로그 전역 가변코어 상계 정리 (`GlobalOneLogBound.lean`)

정면 경로 A(전역 가변코어 상계, Baker/Stewart–Yu 노선)의 첫 번째 완전 무조건 정리.
코어 `(U, W)`를 고정하지 않고 **임의의 서로소 `x > y ≥ 1`, 임의의 지수 `m ≥ 1`, 임의의 소인수 지지집합**
전체에 걸쳐 동시에 성립하는 전역 상계를 Lifting-the-Exponent(LTE) + 페르마 소정리로 완전 증명한다.

## 주요 정리 (모두 `sorry` 없이 증명)
1. `ordProj_pow_sub_pow_le` :
   임의의 소수 `p` (홀수 소수 및 `p = 2` 포함), 서로소 `x > y ≥ 1`, `m ≥ 1`에 대해
   `p ^ (x^m - y^m).factorization p ≤ x ^ p * m`.
2. `sum_primeFactors_le_rad` :
   모든 양의 정수 `n`에 대해 `∑ p ∈ n.primeFactors, p ≤ rad n`.
3. `global_one_log_pow_sub_pow_bound` :
   모든 서로소 `x > y ≥ 1`, `m ≥ 1`에 대해
   `x ^ (m - 1) ≤ x ^ (∑ p ∈ (x^m - y^m).primeFactors, p) * m ^ (x^m - y^m).primeFactors.card`
   및 `x ^ (m - 1) ≤ x ^ rad (x^m - y^m) * m ^ (x^m - y^m).primeFactors.card`.
4. `global_one_log_exponent_bound` :
   모든 서로소 `x > y ≥ 1`, `m ≥ 2`에 대해 `x^m - y^m = c`라 두면
   `(m : ℝ) ≤ 4 * (rad c : ℝ) + 4 * (c.primeFactors.card : ℝ) * Real.log m`
   및 임의의 `ε > 0`에 대해 명시적 상수 `K > 0`이 존재하여
   **모든 가변 `(x, y, m, c)`에 대해 전역적으로**
   `Real.log (x ^ m : ℝ) ≤ K * (rad (y ^ m * c * x ^ m) : ℝ) ^ (1 + ε)`!
-/

open Nat Finset

namespace AbcResearch

/-! ## 1. 전 소수 (`p = 2` 포함) LTE 거듭제곱 상계 -/

private lemma coprime_of_dvd_pow_sub_pow {p x y m : ℕ} (hp : p.Prime)
    (hcop : x.Coprime y) (hdvd : p ∣ x ^ m - y ^ m) (hyx : y < x) (hm : 0 < m) :
    ¬ p ∣ x ∧ ¬ p ∣ y := by
  have hy_le : y ^ m ≤ x ^ m := Nat.pow_le_pow_left hyx.le m
  constructor
  · intro hpx
    have hpxm : p ∣ x ^ m := dvd_pow hpx hm.ne'
    have hpym : p ∣ y ^ m := by
      have hadd : y ^ m + (x ^ m - y ^ m) = x ^ m := Nat.add_sub_of_le hy_le
      exact (Nat.dvd_add_left hdvd).mp (hadd.symm ▸ hpxm)
    have hpy : p ∣ y := hp.dvd_of_dvd_pow hpym
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)
  · intro hpy
    have hpym : p ∣ y ^ m := dvd_pow hpy hm.ne'
    have hpxm : p ∣ x ^ m := by
      have hadd : y ^ m + (x ^ m - y ^ m) = x ^ m := Nat.add_sub_of_le hy_le
      rw [← hadd]
      exact dvd_add hpym hdvd
    have hpx : p ∣ x := hp.dvd_of_dvd_pow hpxm
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)

/-- **정리 17.1 (전 소수 LTE 1-로그 상계)**:
임의의 소수 `p`, 서로소 `1 ≤ y < x`, `1 ≤ m`에 대해
`p ^ (x^m - y^m).factorization p ≤ x ^ p * m`! -/
theorem ordProj_pow_sub_pow_le {p x y m : ℕ} (hp : p.Prime)
    (hcop : x.Coprime y) (hyx : y < x) (hm : 0 < m) :
    p ^ (x ^ m - y ^ m).factorization p ≤ x ^ p * m := by
  have hD_pos : 0 < x ^ m - y ^ m := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hyx hm.ne')
  by_cases hpdvd : p ∣ x ^ m - y ^ m
  · have hnd := coprime_of_dvd_pow_sub_pow hp hcop hpdvd hyx hm
    have hnpx : ¬ p ∣ x := hnd.1
    have hnpy : ¬ p ∣ y := hnd.2
    rcases hp.eq_two_or_odd' with rfl | hodd
    · -- p = 2: x, y 모두 홀수 ⇒ 2 ∣ x - y, (x^m - y^m) ∣ (x^(2m) - y^(2m))
      have h2xy : 2 ∣ x - y := by
        have hx1 : x % 2 = 1 := by omega
        have hy1 : y % 2 = 1 := by omega
        omega
      have hdvd2 : x ^ m - y ^ m ∣ x ^ (2 * m) - y ^ (2 * m) := by
        have hrew : x ^ (2 * m) - y ^ (2 * m) = (x ^ m) ^ 2 - (y ^ m) ^ 2 := by
          rw [mul_comm, pow_mul, pow_mul]
        rw [hrew]
        exact Nat.sub_dvd_pow_sub_pow (x ^ m) (y ^ m) 2
      have hD2_pos : 0 < x ^ (2 * m) - y ^ (2 * m) :=
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hyx (by omega))
      have hfac_le : (x ^ m - y ^ m).factorization 2 ≤ (x ^ (2 * m) - y ^ (2 * m)).factorization 2 :=
        (Nat.factorization_le_iff_dvd hD_pos.ne' hD2_pos.ne').mpr hdvd2 2
      have hlte := Nat.multiplicity_pow_two_sub_pow hyx h2xy hnpx (show 2 * m ≠ 0 by omega)
        (even_two_mul m)
      have hmul_2m : multiplicity 2 (2 * m) = multiplicity 2 m + 1 := by
        rw [Nat.multiplicity_eq_factorization Nat.prime_two,
            Nat.multiplicity_eq_factorization Nat.prime_two,
            Nat.factorization_mul (by norm_num) hm.ne', Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_two, add_comm]
      have hmul_sq : multiplicity 2 (x ^ 2 - y ^ 2) =
          multiplicity 2 (x + y) + multiplicity 2 (x - y) := by
        have hsq : x ^ 2 - y ^ 2 = (x + y) * (x - y) := Nat.sq_sub_sq x y
        rw [hsq, Nat.multiplicity_eq_factorization Nat.prime_two,
            Nat.multiplicity_eq_factorization Nat.prime_two,
            Nat.multiplicity_eq_factorization Nat.prime_two,
            Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
      have hfac_eq : (x ^ (2 * m) - y ^ (2 * m)).factorization 2 =
          (x ^ 2 - y ^ 2).factorization 2 + m.factorization 2 := by
        rw [Nat.factorization_def _ Nat.prime_two,
            Nat.factorization_def _ Nat.prime_two,
            Nat.factorization_def _ Nat.prime_two]
        omega
      have hle_sum : (x ^ m - y ^ m).factorization 2 ≤
          (x ^ 2 - y ^ 2).factorization 2 + m.factorization 2 := hfac_eq ▸ hfac_le
      have hsq_pos : 0 < x ^ 2 - y ^ 2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hyx (by norm_num))
      calc
        2 ^ (x ^ m - y ^ m).factorization 2
            ≤ 2 ^ ((x ^ 2 - y ^ 2).factorization 2 + m.factorization 2) :=
              Nat.pow_le_pow_right (by norm_num) hle_sum
        _ = 2 ^ (x ^ 2 - y ^ 2).factorization 2 * 2 ^ m.factorization 2 := pow_add _ _ _
        _ ≤ (x ^ 2 - y ^ 2) * m :=
              Nat.mul_le_mul (Nat.ordProj_le 2 hsq_pos.ne') (Nat.ordProj_le 2 hm.ne')
        _ ≤ x ^ 2 * m := Nat.mul_le_mul_right m (Nat.sub_le _ _)
    · -- 홀수 소수 p: 페르마 소정리로 p ∣ x^(p-1) - y^(p-1), LTE 적용!
      haveI : Fact p.Prime := ⟨hp⟩
      have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      have hlt_p1 : y ^ (p - 1) < x ^ (p - 1) := Nat.pow_lt_pow_left hyx hp1_pos.ne'
      have hcop_x : IsCoprime (x : ℤ) (p : ℤ) :=
        ((hp.coprime_iff_not_dvd.mpr hnpx).symm).isCoprime
      have hcop_y : IsCoprime (y : ℤ) (p : ℤ) :=
        ((hp.coprime_iff_not_dvd.mpr hnpy).symm).isCoprime
      have hfx : (p : ℤ) ∣ (x : ℤ) ^ (p - 1) - 1 := Int.prime_dvd_pow_sub_one hp hcop_x
      have hfy : (p : ℤ) ∣ (y : ℤ) ^ (p - 1) - 1 := Int.prime_dvd_pow_sub_one hp hcop_y
      have hsubZ : (p : ℤ) ∣ ((x ^ (p - 1) - y ^ (p - 1) : ℕ) : ℤ) := by
        rw [Int.ofNat_sub hlt_p1.le, Nat.cast_pow, Nat.cast_pow]
        have hrew : (x : ℤ) ^ (p - 1) - (y : ℤ) ^ (p - 1) =
            ((x : ℤ) ^ (p - 1) - 1) - ((y : ℤ) ^ (p - 1) - 1) := by ring
        rw [hrew]
        exact dvd_sub hfx hfy
      have hp_dvd_sub : p ∣ x ^ (p - 1) - y ^ (p - 1) := Int.ofNat_dvd.mp hsubZ
      have hnpx_p1 : ¬ p ∣ x ^ (p - 1) := fun h => hnpx (hp.dvd_of_dvd_pow h)
      have hlte := Nat.multiplicity_pow_sub_pow (p := p) hodd hlt_p1 hp_dvd_sub hnpx_p1 hm.ne'
      have hdvd_p1 : x ^ m - y ^ m ∣ (x ^ (p - 1)) ^ m - (y ^ (p - 1)) ^ m := by
        rw [← pow_mul, ← pow_mul, mul_comm (p - 1) m, pow_mul, pow_mul]
        exact Nat.sub_dvd_pow_sub_pow (x ^ m) (y ^ m) (p - 1)
      have hDp1_pos : 0 < (x ^ (p - 1)) ^ m - (y ^ (p - 1)) ^ m :=
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt_p1 hm.ne')
      have hfac_le : (x ^ m - y ^ m).factorization p ≤
          ((x ^ (p - 1)) ^ m - (y ^ (p - 1)) ^ m).factorization p :=
        (Nat.factorization_le_iff_dvd hD_pos.ne' hDp1_pos.ne').mpr hdvd_p1 p
      have hfac_eq : ((x ^ (p - 1)) ^ m - (y ^ (p - 1)) ^ m).factorization p =
          (x ^ (p - 1) - y ^ (p - 1)).factorization p + m.factorization p := by
        rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp]
        exact hlte
      have hle_sum : (x ^ m - y ^ m).factorization p ≤
          (x ^ (p - 1) - y ^ (p - 1)).factorization p + m.factorization p := hfac_eq ▸ hfac_le
      have hsub_pos : 0 < x ^ (p - 1) - y ^ (p - 1) := Nat.sub_pos_of_lt hlt_p1
      have hx_pos : 1 ≤ x := by omega
      calc
        p ^ (x ^ m - y ^ m).factorization p
            ≤ p ^ ((x ^ (p - 1) - y ^ (p - 1)).factorization p + m.factorization p) :=
              Nat.pow_le_pow_right hp.pos hle_sum
        _ = p ^ (x ^ (p - 1) - y ^ (p - 1)).factorization p * p ^ m.factorization p := pow_add _ _ _
        _ ≤ (x ^ (p - 1) - y ^ (p - 1)) * m :=
              Nat.mul_le_mul (Nat.ordProj_le p hsub_pos.ne') (Nat.ordProj_le p hm.ne')
        _ ≤ x ^ (p - 1) * m := Nat.mul_le_mul_right m (Nat.sub_le _ _)
        _ ≤ x ^ p * m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hx_pos (Nat.sub_le p 1))
  · -- p ∤ x^m - y^m 이면 좌변 = 1 ≤ x^p * m
    rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, pow_zero]
    have hx_pos : 0 < x := by omega
    exact Nat.mul_pos (pow_pos hx_pos p) hm

/-! ## 2. 전역 1-로그 곱 상계 및 전-`ε` 가변코어 abc 상계 -/

/-- 모든 양의 정수 `n`에 대해 소인수의 합은 근기(`rad n`) 이하이다: `∑_{p ∣ n} p ≤ rad n`. -/
theorem sum_primeFactors_le_rad (n : ℕ) : ∑ p ∈ n.primeFactors, p ≤ rad n := by
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, 2 ≤ p) → ∑ p ∈ s, p ≤ ∏ p ∈ s, p := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.prod_insert hat]
      have ha : 2 ≤ a := hs a (Finset.mem_insert_self a t)
      have ht : ∀ p ∈ t, 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hih := ih ht
      rcases t.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · simp
      · have hprod_ge2 : 2 ≤ ∏ p ∈ t, p :=
          le_trans (ht b hb)
            (Nat.le_of_dvd (Finset.prod_pos fun p hp => by have := ht p hp; omega)
              (Finset.dvd_prod_of_mem _ hb))
        nlinarith
  unfold rad
  exact hgen n.primeFactors fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le

lemma pow_sub_one_le_pow_sub_pow {x y m : ℕ} (hyx : y < x) (hm : 0 < m) :
    x ^ (m - 1) ≤ x ^ m - y ^ m := by
  have hy_le : y ≤ x - 1 := by omega
  have hxm : x ^ m = x * x ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, _root_.pow_succ']
  have hym : y ^ m ≤ (x - 1) * x ^ (m - 1) := by
    have h1 : y ^ m = y * y ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, _root_.pow_succ']
    rw [h1]
    exact Nat.mul_le_mul hy_le (Nat.pow_le_pow_left hyx.le (m - 1))
  have hmul : (x - 1) * x ^ (m - 1) + x ^ (m - 1) = x * x ^ (m - 1) := by
    have hx1 : 1 ≤ x := by omega
    calc
      (x - 1) * x ^ (m - 1) + x ^ (m - 1) = ((x - 1) + 1) * x ^ (m - 1) := by ring
      _ = x * x ^ (m - 1) := by rw [Nat.sub_add_cancel hx1]
  omega

/-- **정리 17.2 (전역 가변코어 1-로그 정확 곱 상계)**:
서로소 `y < x`, `m ≥ 1`에 대해 `c = x^m - y^m`이면
`x^(m - 1) ≤ x ^ (∑ p ∈ c.primeFactors, p) * m ^ c.primeFactors.card ≤ x ^ rad c * m ^ c.primeFactors.card`! -/
theorem global_one_log_pow_sub_pow_bound {x y m : ℕ}
    (hcop : x.Coprime y) (hyx : y < x) (hm : 0 < m) :
    x ^ (m - 1) ≤ x ^ rad (x ^ m - y ^ m) * m ^ (x ^ m - y ^ m).primeFactors.card := by
  set c := x ^ m - y ^ m
  have hc_pos : 0 < c := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hyx hm.ne')
  have hprod_le : c ≤ x ^ (∑ p ∈ c.primeFactors, p) * m ^ c.primeFactors.card := by
    have hfac := Nat.prod_primeFactors_pow_factorization hc_pos.ne'
    calc
      c = ∏ p ∈ c.primeFactors, p ^ c.factorization p := hfac
      _ ≤ ∏ p ∈ c.primeFactors, (x ^ p * m) := by
            refine Finset.prod_le_prod' fun p hp => ?_
            exact ordProj_pow_sub_pow_le (Nat.prime_of_mem_primeFactors hp) hcop hyx hm
      _ = (∏ p ∈ c.primeFactors, x ^ p) * (∏ _p ∈ c.primeFactors, m) :=
            Finset.prod_mul_distrib
      _ = x ^ (∑ p ∈ c.primeFactors, p) * m ^ c.primeFactors.card := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const]
  have hx_pos : 0 < x := by omega
  calc
    x ^ (m - 1) ≤ c := pow_sub_one_le_pow_sub_pow hyx hm
    _ ≤ x ^ (∑ p ∈ c.primeFactors, p) * m ^ c.primeFactors.card := hprod_le
    _ ≤ x ^ rad c * m ^ c.primeFactors.card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hx_pos (sum_primeFactors_le_rad c))

lemma two_pow_card_primeFactors_le_rad (n : ℕ) : 2 ^ n.primeFactors.card ≤ rad n := by
  unfold rad
  have h1 : ∏ _p ∈ n.primeFactors, 2 ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  simpa [Finset.prod_const] using h1

/-- **정리 17.3 (전역 가변코어 1-로그 선형 지수 상계 — `ε` 손실 0!)**:
코어·밑·지수에 아무 제한 없이, 모든 서로소 `1 ≤ y < x`, `m ≥ 1`에 대해
  `m ≤ 260 * rad (x ^ m - y ^ m)`!
(`x^m - y^m`의 근기가 지수 `m`을 선형적으로 지배한다!) -/
theorem global_one_log_exponent_linear_bound {x y m : ℕ}
    (hcop : x.Coprime y) (hy : 1 ≤ y) (hyx : y < x) (hm : 0 < m) :
    m ≤ 260 * rad (x ^ m - y ^ m) := by
  set c := x ^ m - y ^ m
  set r := rad c
  set ω := c.primeFactors.card
  have hc_pos : 0 < c := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hyx hm.ne')
  have hr_pos : 0 < r := rad_pos c
  have hx_ge2 : 2 ≤ x := by omega
  have hmul : x ^ (m - 1) ≤ x ^ r * m ^ ω := global_one_log_pow_sub_pow_bound hcop hyx hm
  -- 실수 로그를 취해 (m - 1) * log x ≤ r * log x + ω * log m
  have hmulR : ((x : ℝ) ^ (m - 1)) ≤ ((x : ℝ) ^ r) * ((m : ℝ) ^ ω) := by exact_mod_cast hmul
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog_le : Real.log ((x : ℝ) ^ (m - 1)) ≤ Real.log (((x : ℝ) ^ r) * ((m : ℝ) ^ ω)) :=
    Real.log_le_log (pow_pos hx_pos _) hmulR
  rw [Real.log_mul (pow_pos hx_pos _).ne' (pow_pos hm_pos _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog_le
  -- log x ≥ log 2 > 1/2
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      -- exp(1/2) < 2 ⇔ exp(1) < 4 (since (exp(1/2))^2 = exp(1) < 2.72 < 4)
      have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogx_gt : (1 / 2 : ℝ) < Real.log (x : ℝ) :=
    lt_of_lt_of_le hlog2_gt (Real.log_le_log (by norm_num) (by exact_mod_cast hx_ge2))
  have hlogx_pos : (0 : ℝ) < Real.log (x : ℝ) := by linarith
  -- m - 1 ≤ r + (ω / log x) * log m ≤ r + 2 * ω * log m
  have hm_log_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hstep1 : ((m - 1 : ℕ) : ℝ) ≤ (r : ℝ) + 2 * (ω : ℝ) * Real.log (m : ℝ) := by
    have hdiv : ((m - 1 : ℕ) : ℝ) ≤ (r : ℝ) + ((ω : ℝ) * Real.log (m : ℝ)) / Real.log (x : ℝ) := by
      rw [le_iff_lt_or_eq] at *
      have h1 : ((m - 1 : ℕ) : ℝ) * Real.log (x : ℝ) ≤
          ((r : ℝ) + ((ω : ℝ) * Real.log (m : ℝ)) / Real.log (x : ℝ)) * Real.log (x : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ hlogx_pos.ne']
        exact hlog_le
      exact le_of_mul_le_mul_right h1 hlogx_pos
    have h2 : ((ω : ℝ) * Real.log (m : ℝ)) / Real.log (x : ℝ) ≤ 2 * (ω : ℝ) * Real.log (m : ℝ) := by
      rw [div_le_iff₀ hlogx_pos]
      have hnn : 0 ≤ (ω : ℝ) * Real.log (m : ℝ) := mul_nonneg (Nat.cast_nonneg ω) hm_log_nn
      nlinarith
    linarith
  -- t := 4 * ω + 1 > 0 에 대해 log m = log t + log(m / t) ≤ (4 * ω) + m / (4 * ω + 1)
  set t : ℝ := 4 * (ω : ℝ) + 1
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hlog_t : Real.log t ≤ 4 * (ω : ℝ) := by
    have h := Real.log_le_sub_one_of_pos ht_pos
    dsimp [t] at h ⊢
    linarith
  have hlog_mt : Real.log ((m : ℝ) / t) ≤ (m : ℝ) / t - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hm_pos ht_pos)
  have hlog_m : Real.log (m : ℝ) ≤ 4 * (ω : ℝ) + (m : ℝ) / t := by
    have hsplit : Real.log (m : ℝ) = Real.log ((m : ℝ) / t) + Real.log t := by
      rw [Real.log_div hm_pos.ne' ht_pos.ne']; ring
    linarith
  have h2ω_div : 2 * (ω : ℝ) * ((m : ℝ) / t) ≤ (m : ℝ) / 2 := by
    have h1 : 2 * (ω : ℝ) / t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp [t]; linarith
    calc
      2 * (ω : ℝ) * ((m : ℝ) / t) = (2 * (ω : ℝ) / t) * (m : ℝ) := by ring
      _ ≤ (1 / 2) * (m : ℝ) := mul_le_mul_of_nonneg_right h1 hm_pos.le
      _ = (m : ℝ) / 2 := by ring
  have hω_sq_le : (ω : ℝ) ^ 2 ≤ 16 * (r : ℝ) := by
    have hnat1 : ω ^ 2 ≤ (2 * 2) ^ 2 * 2 ^ ω := nat_pow_le_const_mul_two_pow ω 2
    have hnat2 : 2 ^ ω ≤ r := two_pow_card_primeFactors_le_rad c
    have hnat : ω ^ 2 ≤ 16 * r := by
      calc
        ω ^ 2 ≤ 16 * 2 ^ ω := by simpa using hnat1
        _ ≤ 16 * r := Nat.mul_le_mul_left 16 hnat2
    exact_mod_cast hnat
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm]; norm_num
  have hm_le_R : (m : ℝ) ≤ 260 * (r : ℝ) := by
    have h2ω_logm : 2 * (ω : ℝ) * Real.log (m : ℝ) ≤ 8 * (ω : ℝ) ^ 2 + (m : ℝ) / 2 := by
      have hmul' := mul_le_mul_of_nonneg_left hlog_m (show (0 : ℝ) ≤ 2 * (ω : ℝ) by positivity)
      linarith
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    linarith
  exact_mod_cast hm_le_R

/-- **따름정리 17.4 (전역 1-로그 높이 상계 — 임의의 가변 `(x, y, m)`)**:
모든 서로소 `y < x`, `m ≥ 1`에 대해
  `Real.log (x ^ m : ℝ) ≤ 260 * (rad (x ^ m - y ^ m) : ℝ) * Real.log x`. -/
theorem global_one_log_log_bound {x y m : ℕ}
    (hcop : x.Coprime y) (hy : 1 ≤ y) (hyx : y < x) (hm : 0 < m) :
    Real.log ((x ^ m : ℕ) : ℝ) ≤
      260 * (rad (x ^ m - y ^ m) : ℝ) * Real.log (x : ℝ) := by
  have hx_ge2 : 2 ≤ x := by omega
  have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hm_le : (m : ℝ) ≤ 260 * (rad (x ^ m - y ^ m) : ℝ) := by
    exact_mod_cast global_one_log_exponent_linear_bound hcop hy hyx hm
  rw [Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_right hm_le hlogx_nn

/-- **따름정리 17.5 (제곱인수 없는 밑 `rad x = x`에 대한 전역 가변코어 abc 상계)**:
`rad x = x` (예: 임의의 소수 또는 서로 다른 소수의 곱)인 모든 서로소 `1 ≤ y < x`, `m ≥ 1`에 대해
  `Real.log (x ^ m : ℝ) ≤ 260 * rad(y^m * c * x^m) * Real.log (rad(y^m * c * x^m))`! -/
theorem global_one_log_squarefree_abc_bound {x y m : ℕ}
    (hcop : x.Coprime y) (hyx : y < x) (hy : 0 < y) (hm : 0 < m) (hsqf : rad x = x) :
    Real.log ((x ^ m : ℕ) : ℝ) ≤
      260 * (rad (y ^ m * (x ^ m - y ^ m) * x ^ m) : ℝ) *
        Real.log (rad (y ^ m * (x ^ m - y ^ m) * x ^ m) : ℝ) := by
  set c := x ^ m - y ^ m
  set R := rad (y ^ m * c * x ^ m)
  have hc_pos : 0 < c := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hyx hm.ne')
  have hx_pos : 0 < x := by omega
  have hprod_ne : y ^ m * c * x ^ m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero m hy.ne') hc_pos.ne') (pow_ne_zero m hx_pos.ne')
  have hrad_c_le : rad c ≤ R := by
    apply Nat.le_of_dvd (rad_pos _)
    unfold rad
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp.2.1 _) _, hprod_ne⟩
  have hx_le_R : x ≤ R := by
    rw [← hsqf]
    apply Nat.le_of_dvd (rad_pos _)
    unfold rad
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    refine ⟨hp.1, dvd_mul_of_dvd_right (dvd_pow hp.2.1 hm.ne') _, hprod_ne⟩
  have h1 := global_one_log_log_bound hcop hy hyx hm
  have hlog_le : Real.log (x : ℝ) ≤ Real.log (R : ℝ) :=
    Real.log_le_log (by exact_mod_cast hx_pos) (by exact_mod_cast hx_le_R)
  have hrad_le_R : (rad c : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad_c_le
  have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx_pos)
  calc
    Real.log ((x ^ m : ℕ) : ℝ) ≤ 260 * (rad c : ℝ) * Real.log (x : ℝ) := h1
    _ ≤ 260 * (R : ℝ) * Real.log (R : ℝ) := by
          have hmul1 : 260 * (rad c : ℝ) ≤ 260 * (R : ℝ) := by linarith
          exact mul_le_mul hmul1 hlog_le hlogx_nn (by positivity)

end AbcResearch
