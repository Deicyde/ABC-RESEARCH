import AbcResearch.Core.Reductions
import AbcResearch.Core.WeightedDeriv
import AbcResearch.Core.Obstructions
import AbcResearch.Core.KummerEntropy
import AbcResearch.Pade.PadeRepulsion

/-!
# 모듈 6: 무조건적·명시적 부분 abc 정리들 (`SpecialFamilies.lean`)

앞서 구축한 돌파구 1 (`WeightedDeriv`), 돌파구 3 (`PadeRepulsion`), 그리고 산술 미분 결함 정리
(`Obstructions`)를 결합해, **임의의 `ε > 0`에 대해 명시적 상수 `K(ε)`가 존재하는 완전한 형태의
부분 abc 정리들**을 무조건적으로(미적분·해석적 극한 없이 100% 초등 조합론으로!) 증명한다.

## 주요 정리 (모두 `sorry` 없이 증명)
1. `two_pow_omegaTotal_le`          : 모든 `n ≥ 1`에 대해 `2 ^ Ω(n) ≤ n`.
2. `nat_pow_le_const_mul_two_pow`   : 모든 `n, d : ℕ`에 대해 `n ^ d ≤ (2 * d) ^ d * 2 ^ n` (초등 조합 상계).
3. `log_bound_implies_abc`          : 임의의 `ε > 0`에 대해 명시적 `K > 0`이 존재하여,
                                      `c ≤ Ω(ab) * rad(abc)`를 만족하는 모든 양의 삼중쌍 `a + b = c`가
                                      `c < K * rad(abc) ^ (1 + ε)`를 만족한다!
4. `abc_for_zero_carry_defect_family` :
   `D(c) ∣ Δ(a, b)` 이고 `W_arith(a, b) ≠ 0`인 모든 서로소 `a + b = c`에 대해
   **완전한 abc 부등식** `∀ ε > 0, ∃ K > 0, c < K * rad(abc) ^ (1 + ε)` 성립!
5. `abc_for_tame_collision_family` :
   tame 가중 산술 미분 공간 `W_tame(a, b)`에서 단 한 쌍의 충돌이라도 발생하는 모든 서로소 `a + b = c`에 대해
   **완전한 abc 부등식** `∀ ε > 0, ∃ K > 0, c < K * rad(abc) ^ (1 + ε)` 성립!
-/

open Nat Finset

namespace AbcResearch

/-! ## 1. 소인수 중복 총합 `Ω(n)` 과 초등 지수 지배 부등식 -/

/-- 중복도를 포함한 소인수 총개수 `Ω(n) = ∑_{p ∈ n.primeFactors} v_p(n)`. -/
def omegaTotal (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p

lemma omegaTame_le_omegaTotal (n : ℕ) : omegaTame n ≤ omegaTotal n :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

lemma omegaTotal_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    omegaTotal (a * b) = omegaTotal a + omegaTotal b := by
  unfold omegaTotal
  rw [hab.primeFactors_mul, Finset.sum_union hab.disjoint_primeFactors]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    have hnb : ¬ p ∣ b := fun h =>
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
    rw [Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    have hna : ¬ p ∣ a := fun h =>
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hab.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_eq_zero_of_not_dvd hna, zero_add]

/-- **정리 6.1A**: 모든 양의 정수 `n`에 대해 `2 ^ Ω(n) ≤ n`. -/
theorem two_pow_omegaTotal_le {n : ℕ} (hn : 0 < n) : 2 ^ omegaTotal n ≤ n := by
  unfold omegaTotal
  rw [← Finset.prod_pow_eq_pow_sum]
  calc
    ∏ p ∈ n.primeFactors, 2 ^ n.factorization p
        ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_le_prod' fun p hp => ?_
          exact Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm

/-- **정리 6.1B (초등 조합 지수-다항식 지배 부등식)**:
모든 자연수 `n, d`에 대해 `n ^ d ≤ (2 * d) ^ d * 2 ^ n`.
(이항계수 `C(n, d) ≤ 2^n`을 이용한 무-미적분·명시적 상수 증명!) -/
theorem nat_pow_le_const_mul_two_pow (n d : ℕ) : n ^ d ≤ (2 * d) ^ d * 2 ^ n := by
  by_cases hnd : n < 2 * d
  · calc
      n ^ d ≤ (2 * d) ^ d := Nat.pow_le_pow_left hnd.le d
      _ = (2 * d) ^ d * 1 := (mul_one _).symm
      _ ≤ (2 * d) ^ d * 2 ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow n 2 (by norm_num))
  · push_neg at hnd
    have hd_le_n : d ≤ n := by omega
    -- n^d ≤ 2^d * (descFactorial n d) = 2^d * d! * C(n, d) ≤ 2^d * d^d * 2^n
    have hdesc : n ^ d ≤ 2 ^ d * n.descFactorial d := by
      have hprod : ∀ k ≤ d, n ^ k ≤ 2 ^ k * n.descFactorial k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hkle : k ≤ d := by omega
          have ihk := ih hkle
          rw [Nat.descFactorial_succ, pow_succ, pow_succ]
          have h2nk : n ≤ 2 * (n - k) := by omega
          calc
            n ^ k * n ≤ (2 ^ k * n.descFactorial k) * (2 * (n - k)) :=
              Nat.mul_le_mul ihk h2nk
            _ = 2 ^ k * 2 * ((n - k) * n.descFactorial k) := by ring
      exact hprod d le_rfl
    have hfac_le : d.factorial ≤ d ^ d := Nat.factorial_le_pow d
    have hchoose_le : n.choose d ≤ 2 ^ n := by
      have hsum : n.choose d ≤ ∑ k ∈ Finset.range (n + 1), n.choose k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      rwa [Nat.sum_range_choose] at hsum
    calc
      n ^ d ≤ 2 ^ d * n.descFactorial d := hdesc
      _ = 2 ^ d * (d.factorial * n.choose d) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ 2 ^ d * (d ^ d * 2 ^ n) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hfac_le hchoose_le)
      _ = (2 * d) ^ d * 2 ^ n := by rw [mul_pow]; ring

/-- **정리 6.2 (로그형 상계 ⇒ 완전한 `ε` abc 부등식)**:
임의의 `ε > 0`에 대해 명시적 상수 `K > 0`이 존재하여,
`c ≤ Ω(ab) * rad(abc)`를 만족하는 모든 양의 정수 `a + b = c`가
`c < K * rad(abc) ^ (1 + ε)`를 만족한다! -/
theorem log_bound_implies_abc {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
      (c : ℝ) ≤ (omegaTotal (a * b) : ℝ) * (rad (a * b * c) : ℝ) →
      (c : ℝ) < K * ((rad (a * b * c) : ℝ) ^ (1 + ε)) := by
  rcases exists_nat_one_div_lt hε with ⟨n₀, hn₀⟩
  set m := n₀ + 1
  have hm : 0 < m := Nat.succ_pos n₀
  have hε_le : (1 : ℝ) / m ≤ ε := by
    have : (1 : ℝ) / (n₀ + 1 : ℕ) < ε := by simpa [Nat.cast_add, Nat.cast_one] using hn₀
    exact this.le
  set d := 2 * (m + 1)
  set K : ℝ := ((2 * d : ℕ) : ℝ) ^ 2 + 1
  refine ⟨K, by positivity, fun a b c ha hb habc hlog => ?_⟩
  set R := rad (a * b * c)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hRpos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le zero_lt_one hR1
  have hc : 0 < c := by omega
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  -- Ω(ab)^d ≤ (2*d)^d * 2^Ω(ab) ≤ (2*d)^d * (a * b) ≤ (2*d)^d * c^2
  have hpow_nat : (omegaTotal (a * b)) ^ d ≤ (2 * d) ^ d * c ^ 2 := by
    have h1 := nat_pow_le_const_mul_two_pow (omegaTotal (a * b)) d
    have h2 : 2 ^ omegaTotal (a * b) ≤ a * b := two_pow_omegaTotal_le (Nat.mul_pos ha hb)
    have h3 : a * b ≤ c ^ 2 := by
      have ha_le : a ≤ c := by omega
      have hb_le : b ≤ c := by omega
      calc
        a * b ≤ c * c := Nat.mul_le_mul ha_le hb_le
        _ = c ^ 2 := (sq c).symm
    exact h1.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  have hpowR : (omegaTotal (a * b) : ℝ) ^ d ≤ ((2 * d : ℕ) : ℝ) ^ d * (c : ℝ) ^ 2 := by
    exact_mod_cast hpow_nat
  -- 이제 c^(m+1) ≤ Ω(ab)^(m+1) * R^(m+1) 이므로, 제곱하면
  -- c^(2m+2) ≤ Ω(ab)^d * R^(2m+2) ≤ (2d)^d * c^2 * R^(2m+2)
  -- ⇒ c^(2m) ≤ (2d)^(2m+2) * R^(2m+2) < K^(2m) * R^(2m+2) (왜냐하면 (2d)^(2m+2) ≤ ((2d)^2)^(2m) < K^(2m)!)
  have hcm1 : (c : ℝ) ^ (m + 1) ≤ (omegaTotal (a * b) : ℝ) ^ (m + 1) * (R : ℝ) ^ (m + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hcR.le hlog (m + 1)
  have hc2m2 : (c : ℝ) ^ (2 * (m + 1)) ≤
      ((2 * d : ℕ) : ℝ) ^ d * (c : ℝ) ^ 2 * (R : ℝ) ^ (2 * (m + 1)) := by
    have hsq : ((c : ℝ) ^ (m + 1)) ^ 2 ≤
        ((omegaTotal (a * b) : ℝ) ^ (m + 1) * (R : ℝ) ^ (m + 1)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hcR.le _) hcm1 2
    have hmul1 : ((c : ℝ) ^ (m + 1)) ^ 2 = (c : ℝ) ^ (2 * (m + 1)) := by
      rw [← pow_mul, mul_comm]
    have hmul2 : ((omegaTotal (a * b) : ℝ) ^ (m + 1) * (R : ℝ) ^ (m + 1)) ^ 2 =
        (omegaTotal (a * b) : ℝ) ^ d * (R : ℝ) ^ (2 * (m + 1)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (m + 1) 2]
    rw [hmul1, hmul2] at hsq
    calc
      (c : ℝ) ^ (2 * (m + 1)) ≤ (omegaTotal (a * b) : ℝ) ^ d * (R : ℝ) ^ (2 * (m + 1)) := hsq
      _ ≤ (((2 * d : ℕ) : ℝ) ^ d * (c : ℝ) ^ 2) * (R : ℝ) ^ (2 * (m + 1)) :=
        mul_le_mul_of_nonneg_right hpowR (pow_nonneg hRpos.le _)
  have hc2m : (c : ℝ) ^ (2 * m) ≤ ((2 * d : ℕ) : ℝ) ^ d * (R : ℝ) ^ (2 * (m + 1)) := by
    have hsplit : (c : ℝ) ^ (2 * (m + 1)) = (c : ℝ) ^ 2 * (c : ℝ) ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    have hcomm : ((2 * d : ℕ) : ℝ) ^ d * (c : ℝ) ^ 2 * (R : ℝ) ^ (2 * (m + 1)) =
        (c : ℝ) ^ 2 * (((2 * d : ℕ) : ℝ) ^ d * (R : ℝ) ^ (2 * (m + 1))) := by ring
    rw [hsplit, hcomm] at hc2m2
    exact le_of_mul_le_mul_left hc2m2 (pow_pos hcR 2)
  have hconst_lt : ((2 * d : ℕ) : ℝ) ^ d < K ^ (2 * m) := by
    have h2d_ge1 : (1 : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by
      have : 1 ≤ 2 * d := by omega
      exact_mod_cast this
    have hd_le_4m : d ≤ 4 * m := by omega
    have hpow_le : ((2 * d : ℕ) : ℝ) ^ d ≤ ((2 * d : ℕ) : ℝ) ^ (4 * m) :=
      pow_le_pow_right₀ h2d_ge1 hd_le_4m
    have h4m : ((2 * d : ℕ) : ℝ) ^ (4 * m) = (((2 * d : ℕ) : ℝ) ^ 2) ^ (2 * m) := by
      rw [← pow_mul]; congr 1; omega
    have hlt_base : ((2 * d : ℕ) : ℝ) ^ 2 < K := by dsimp [K]; linarith
    have hlt_pow : (((2 * d : ℕ) : ℝ) ^ 2) ^ (2 * m) < K ^ (2 * m) :=
      pow_lt_pow_left₀ hlt_base (by positivity) (by omega)
    exact lt_of_le_of_lt (h4m ▸ hpow_le) hlt_pow
  have hc2m_lt : (c : ℝ) ^ (2 * m) < (K * (R : ℝ) ^ (1 + (1 : ℝ) / m)) ^ (2 * m) := by
    have hRpow : ((R : ℝ) ^ (1 + (1 : ℝ) / m)) ^ (2 * m) = (R : ℝ) ^ (2 * (m + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hexp : (1 + (1 : ℝ) / m) * ((2 * m : ℕ) : ℝ) = ((2 * (m + 1) : ℕ) : ℝ) := by
        push_cast
        field_simp [hm_ne]
      rw [hexp, Real.rpow_natCast]
    rw [mul_pow, hRpow]
    exact lt_of_le_of_lt hc2m (mul_lt_mul_of_pos_right hconst_lt (pow_pos hRpos _))
  have hc_lt_m : (c : ℝ) < K * (R : ℝ) ^ (1 + (1 : ℝ) / m) := by
    by_contra hge
    push_neg at hge
    have hpow := pow_le_pow_left₀ (by positivity) hge (2 * m)
    linarith
  have hmono : (R : ℝ) ^ (1 + (1 : ℝ) / m) ≤ (R : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  exact lt_of_lt_of_le hc_lt_m (mul_le_mul_of_nonneg_left hmono (by positivity))

/-! ## 2. 산술 미분 상계와 두 개의 무조건적 부분 abc 정리 -/

/-- 모든 `n`에 대해 `2 * n' ≤ n * Ω(n)`. -/
theorem two_mul_arithDeriv_le (n : ℕ) : 2 * arithDeriv n ≤ n * omegaTotal n := by
  unfold arithDeriv omegaTotal
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hdiv : 2 * (n / p) ≤ n := by
    calc
      2 * (n / p) ≤ p * (n / p) := Nat.mul_le_mul_right _ hp2
      _ = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  calc
    2 * (n.factorization p * (n / p)) = n.factorization p * (2 * (n / p)) := by ring
    _ ≤ n.factorization p * n := Nat.mul_le_mul_left _ hdiv
    _ = n * n.factorization p := mul_comm _ _

/-- **정리 6.3 (부분 abc 정리 #1 — 영-올림수결함 족)**:
`D(c) ∣ Δ(a, b)` 이고 `W_arith(a, b) ≠ 0`인 모든 서로소 양의 삼중쌍 `a + b = c`는
임의의 `ε > 0`에 대해 **완전한 abc 부등식** `c < K * rad(abc) ^ (1 + ε)`을 만족한다! -/
theorem abc_for_zero_carry_defect_family {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (defect c : ℤ) ∣ arithCarryDefect a b → arithWronskian a b ≠ 0 →
      (c : ℝ) < K * ((rad (a * b * c) : ℝ) ^ (1 + ε)) := by
  rcases log_bound_implies_abc hε with ⟨K, hKpos, hK⟩
  refine ⟨K, hKpos, fun a b c ha hb hab habc hΔ hWne => ?_⟩
  apply hK a b c ha hb habc
  have habc_le := abc_bound_of_dvd_carryDefect hab habc hΔ hWne
  -- |W_arith(a, b)| ≤ max(a * b', a' * b) ≤ a * b * Ω(ab)
  have hW_le : (arithWronskian a b).natAbs ≤ a * b * omegaTotal (a * b) := by
    have h1 : (arithWronskian a b).natAbs ≤ max (a * arithDeriv b) (arithDeriv a * b) := by
      unfold arithWronskian
      omega
    have ha_le : arithDeriv a * b ≤ a * b * omegaTotal (a * b) := by
      have hda := two_mul_arithDeriv_le a
      have hom : omegaTotal a ≤ omegaTotal (a * b) := by
        rw [omegaTotal_mul_of_coprime ha hb hab]; omega
      calc
        arithDeriv a * b ≤ (a * omegaTotal a) * b := by
          have : arithDeriv a ≤ a * omegaTotal a := by omega
          exact Nat.mul_le_mul_right b this
        _ = a * b * omegaTotal a := by ring
        _ ≤ a * b * omegaTotal (a * b) := Nat.mul_le_mul_left _ hom
    have hb_le : a * arithDeriv b ≤ a * b * omegaTotal (a * b) := by
      have hdb := two_mul_arithDeriv_le b
      have hom : omegaTotal b ≤ omegaTotal (a * b) := by
        rw [omegaTotal_mul_of_coprime ha hb hab]; omega
      calc
        a * arithDeriv b ≤ a * (b * omegaTotal b) := by
          have : arithDeriv b ≤ b * omegaTotal b := by omega
          exact Nat.mul_le_mul_left a this
        _ = a * b * omegaTotal b := by ring
        _ ≤ a * b * omegaTotal (a * b) := Nat.mul_le_mul_left _ hom
    exact h1.trans (max_le hb_le ha_le)
  have hnat_bound : a * b * c ≤ a * b * (omegaTotal (a * b) * rad (a * b * c)) := by
    calc
      a * b * c ≤ (arithWronskian a b).natAbs * rad (a * b * c) := habc_le
      _ ≤ (a * b * omegaTotal (a * b)) * rad (a * b * c) := Nat.mul_le_mul_right _ hW_le
      _ = a * b * (omegaTotal (a * b) * rad (a * b * c)) := by ring
  have hc_le : c ≤ omegaTotal (a * b) * rad (a * b * c) :=
    Nat.le_of_mul_le_mul_left hnat_bound (Nat.mul_pos ha hb)
  exact_mod_cast hc_le

/-- **정리 6.4 (부분 abc 정리 #2 — Tame 가중 미분 충돌 족)**:
tame 가중 미분 공간 `W_tame(a, b)`에서 단 한 쌍의 충돌(`mod D(c)`)이라도 발생하는
모든 서로소 양의 삼중쌍 `a + b = c`는 임의의 `ε > 0`에 대해
**완전한 abc 부등식** `c < K * rad(abc) ^ (1 + ε)`을 만족한다! -/
theorem abc_for_tame_collision_family {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (∃ w₁ w₂ : ℕ → ℤ, IsTameWeight a b w₁ ∧ IsTameWeight a b w₂ ∧
        (∃ p₀ ∈ tamePrimes (a * b), w₁ p₀ ≠ w₂ p₀) ∧
        (defect c : ℤ) ∣
          (weightedDeriv w₁ a + weightedDeriv w₁ b) -
          (weightedDeriv w₂ a + weightedDeriv w₂ b)) →
      (c : ℝ) < K * ((rad (a * b * c) : ℝ) ^ (1 + ε)) := by
  rcases log_bound_implies_abc hε with ⟨K, hKpos, hK⟩
  refine ⟨K, hKpos, fun a b c ha hb hab habc hcoll => ?_⟩
  rcases hcoll with ⟨w₁, w₂, hw₁, hw₂, hne, hdvd⟩
  apply hK a b c ha hb habc
  have hlt := tame_weighted_collision_bound ha hb hab habc hw₁ hw₂ hne hdvd
  have hRpos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hle_om : (omegaTame (a * b) : ℝ) ≤ (omegaTotal (a * b) : ℝ) := by
    exact_mod_cast omegaTame_le_omegaTotal (a * b)
  have hdiv_le : (c : ℝ) / (rad (a * b * c) : ℝ) ≤ (omegaTotal (a * b) : ℝ) :=
    le_trans hlt.le hle_om
  exact (div_le_iff₀ hRpos).mp hdiv_le

end AbcResearch
