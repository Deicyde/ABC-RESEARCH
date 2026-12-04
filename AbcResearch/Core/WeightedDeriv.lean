import AbcResearch.Core.CarryLattice

/-!
# 모듈 2: 돌파구 1 — 가중 산술 미분 공간의 단사성-충돌 이분법 및 고차 `k`-결함 쌍대 (`WeightedDeriv.lean`)

단일 Lagarias 산술 미분 `n'`을 소수 가중치 함수 공간 `w : ℕ → ℤ`로 확장한 가중 라이프니츠 미분
`d_w(n) = ∑_{p ∈ n.primeFactors} w(p) * v_p(n) * (n / p)`을 도입한다.

## 핵심 돌파구: 부분분수 극점 분리를 통한 자명선 함정 원천 차단
2차원 격자 비둘기집에서는 충돌이 자명선 `a * y = b * x`에 갇혔지만,
가중치 범위를 `|w(p)| < p` (tame 소수 `p ∤ v_p(ab)`)로 제한하면,
`p`-진 평가의 극점 분리(partial-fraction pole separation)에 의해
**어떤 비자명한 가중치 함수 `w`도 절대 자명선 `a * d_w(b) = b * d_w(a)`에 빠지지 않는다!**

## 주요 정리 (모두 `sorry` 없이 증명)
1. `defect_dvd_weightedDeriv`          : 임의의 가중치 `w`에 대해 `D(n) ∣ d_w(n)`.
2. `weightedWronskian_ne_zero_of_tame` : tame 범위 `|w(p)| < p`, `w ≠ 0` ⇒ `a * d_w(b) ≠ b * d_w(a)`.
3. `tame_weighted_collision_bound`     : 두 서로 다른 tame 가중치 함수가 `mod D(c)`에서 충돌하면
                                         즉시 `c / rad(abc) < Ω_tame(a * b)`.
4. `high_ratio_forces_tame_injective`  : 대우 — `Ω_tame(a * b) ≤ c / rad(abc)`이면
                                         `Φ_{a,b} : W_tame → ZMod (D(c))`는 100% 단사(injective)!
5. `defectK_mul_radK` & `carryLatticeK_lower_bound` :
   고차 `k`-결함 `D_k(n) * R_k(n) = n`, `R_k(n) ≤ rad(n)^k`, 및 `k`-차 격자 하계.
-/

open Nat Finset

namespace AbcResearch

/-! ## 1. 가중 산술 미분과 `D(n)` 나누어떨어짐 -/

/-- 소수 가중치 함수 `w : ℕ → ℤ`에 대한 가중 산술 미분 `d_w(n)`. -/
def weightedDeriv (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, w p * (n.factorization p : ℤ) * ((n / p : ℕ) : ℤ)

lemma weightedDeriv_sub (w₁ w₂ : ℕ → ℤ) (n : ℕ) :
    weightedDeriv (fun p => w₁ p - w₂ p) n = weightedDeriv w₁ n - weightedDeriv w₂ n := by
  unfold weightedDeriv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **정리 2.1**: 임의의 가중치 함수 `w : ℕ → ℤ`에 대해 `D(n) ∣ d_w(n)`. -/
theorem defect_dvd_weightedDeriv (w : ℕ → ℤ) (n : ℕ) : (defect n : ℤ) ∣ weightedDeriv w n := by
  by_cases hn : n = 0
  · subst hn
    simp [weightedDeriv, defect]
  unfold weightedDeriv
  refine Finset.dvd_sum fun p hp => ?_
  have hp_dvd_rad : p ∣ rad n := Finset.dvd_prod_of_mem id hp
  have hdef_dvd_div : defect n ∣ n / p := by
    rcases hp_dvd_rad with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have hp_pos : 0 < p := Nat.pos_of_mem_primeFactors hp
    apply Nat.eq_of_mul_eq_mul_left hp_pos
    calc
      p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
      _ = defect n * rad n := (defect_mul_rad n).symm
      _ = defect n * (p * r) := by rw [hr]
      _ = p * (defect n * r) := by ring
  exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hdef_dvd_div) _

/-! ## 2. 부분분수 극점 분리: 자명선 함정 원천 차단 -/

/-- 핵심 국소 보조정리: `p₀ ∈ n.primeFactors`가 `p₀ ∤ v_{p₀}(n)`이고 `|w p₀| < p₀`, `w p₀ ≠ 0`이면
`p₀ ^ v_{p₀}(n)`은 절대 `d_w(n)`을 나눌 수 없다. -/
lemma not_pow_fac_dvd_weightedDeriv {w : ℕ → ℤ} {n p₀ : ℕ}
    (hp₀ : p₀ ∈ n.primeFactors) (htame : ¬ p₀ ∣ n.factorization p₀)
    (hw_ne : w p₀ ≠ 0) (hw_lt : |w p₀| < (p₀ : ℤ)) :
    ¬ ((p₀ ^ n.factorization p₀ : ℕ) : ℤ) ∣ weightedDeriv w n := by
  have hprime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
  have hn_ne : n ≠ 0 := (Nat.mem_primeFactors.mp hp₀).2.2
  set e := n.factorization p₀
  have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hprime hn_ne
    (Nat.dvd_of_mem_primeFactors hp₀)
  have hpe_dvd : p₀ ^ e ∣ n := Nat.ordProj_dvd n p₀
  intro hdvd_sum
  -- p ≠ p₀ 인 모든 항은 p₀^e 로 나누어떨어진다
  have hother : ∀ p ∈ n.primeFactors.erase p₀,
      ((p₀ ^ e : ℕ) : ℤ) ∣ w p * (n.factorization p : ℤ) * ((n / p : ℕ) : ℤ) := by
    intro p hp
    have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hp_ne : p ≠ p₀ := Finset.ne_of_mem_erase hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hcop : (p₀ ^ e).Coprime p :=
      ((Nat.coprime_primes hprime hp_prime).mpr hp_ne.symm).pow_left e
    have hmul_dvd : p₀ ^ e ∣ p * (n / p) := by
      rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp_mem)]
    have hdiv_dvd : p₀ ^ e ∣ n / p := hcop.dvd_of_dvd_mul_left hmul_dvd
    exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hdiv_dvd) _
  have hsum_erase : ((p₀ ^ e : ℕ) : ℤ) ∣
      ∑ p ∈ n.primeFactors.erase p₀, w p * (n.factorization p : ℤ) * ((n / p : ℕ) : ℤ) :=
    Finset.dvd_sum hother
  have hsplit : weightedDeriv w n =
      w p₀ * (e : ℤ) * ((n / p₀ : ℕ) : ℤ) +
        ∑ p ∈ n.primeFactors.erase p₀, w p * (n.factorization p : ℤ) * ((n / p : ℕ) : ℤ) := by
    unfold weightedDeriv
    exact (Finset.add_sum_erase _ _ hp₀).symm
  rw [hsplit] at hdvd_sum
  have hterm_dvd : ((p₀ ^ e : ℕ) : ℤ) ∣ w p₀ * (e : ℤ) * ((n / p₀ : ℕ) : ℤ) :=
    (dvd_add_left hsum_erase).mp hdvd_sum
  -- n = p₀ ^ e * m (p₀ ∤ m) 이므로 n / p₀ = p₀ ^ (e - 1) * m
  set m := n / p₀ ^ e
  have hm_eq : n = p₀ ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
  have hm_notdvd : ¬ p₀ ∣ m := Nat.not_dvd_ordCompl hprime hn_ne
  have hdiv_eq : n / p₀ = p₀ ^ (e - 1) * m := by
    apply Nat.eq_of_mul_eq_mul_left hprime.pos
    have h1 : p₀ * (n / p₀) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp₀)
    have h2 : p₀ * (p₀ ^ (e - 1) * m) = p₀ ^ e * m := by
      have he1 : e - 1 + 1 = e := Nat.sub_add_cancel he_pos
      calc
        p₀ * (p₀ ^ (e - 1) * m) = (p₀ ^ (e - 1) * p₀) * m := by ring
        _ = p₀ ^ (e - 1 + 1) * m := by rw [← pow_succ]
        _ = p₀ ^ e * m := by rw [he1]
    rw [h1, h2, hm_eq]
  rw [hdiv_eq] at hterm_dvd
  have hpow_split : (p₀ ^ e : ℕ) = p₀ ^ (e - 1) * p₀ := by
    have he1 : e - 1 + 1 = e := Nat.sub_add_cancel he_pos
    calc
      p₀ ^ e = p₀ ^ (e - 1 + 1) := by rw [he1]
      _ = p₀ ^ (e - 1) * p₀ := pow_succ p₀ (e - 1)
  rw [hpow_split] at hterm_dvd
  push_cast at hterm_dvd
  have hpos_z : (p₀ : ℤ) ^ (e - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hprime.ne_zero)
  have hp₀_dvd_prod : (p₀ : ℤ) ∣ w p₀ * (e : ℤ) * (m : ℤ) := by
    rcases hterm_dvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ hpos_z
    calc
      (p₀ : ℤ) ^ (e - 1) * (w p₀ * (e : ℤ) * (m : ℤ))
          = w p₀ * (e : ℤ) * ((p₀ : ℤ) ^ (e - 1) * (m : ℤ)) := by ring
      _ = (p₀ : ℤ) ^ (e - 1) * (p₀ : ℤ) * q := hq
      _ = (p₀ : ℤ) ^ (e - 1) * ((p₀ : ℤ) * q) := by ring
  have hprime_z : Prime (p₀ : ℤ) := Nat.prime_iff_prime_int.mp hprime
  have hnot_m : ¬ (p₀ : ℤ) ∣ (m : ℤ) := by
    intro h
    exact hm_notdvd (Int.ofNat_dvd.mp h)
  have hnot_e : ¬ (p₀ : ℤ) ∣ (e : ℤ) := by
    intro h
    exact htame (Int.ofNat_dvd.mp h)
  have hp₀_dvd_we : (p₀ : ℤ) ∣ w p₀ * (e : ℤ) :=
    (hprime_z.dvd_or_dvd hp₀_dvd_prod).resolve_right hnot_m
  have hp₀_dvd_w : (p₀ : ℤ) ∣ w p₀ :=
    (hprime_z.dvd_or_dvd hp₀_dvd_we).resolve_right hnot_e
  have hp₀_le_abs : (p₀ : ℤ) ≤ |w p₀| := by
    have hnat : p₀ ∣ (w p₀).natAbs := Int.ofNat_dvd_left.mp hp₀_dvd_w
    have hpos_abs : 0 < (w p₀).natAbs := Int.natAbs_pos.mpr hw_ne
    have hle_nat : p₀ ≤ (w p₀).natAbs := Nat.le_of_dvd hpos_abs hnat
    have hcast : ((w p₀).natAbs : ℤ) = |w p₀| := Int.natCast_natAbs (w p₀)
    omega
  omega

/-- **정리 2.2 (부분분수 극점 분리 — 자명선 원천 차단)**:
서로소 양의 정수 `a, b`에 대해, 가중치 `w : ℕ → ℤ`가 `ab`의 소인수들 위에서
`|w(p)| < p`이고, `w(p) ≠ 0`인 모든 소수에서 tame (`p ∤ v_p(ab)`)이며,
적어도 한 소수 `p₀ ∣ ab`에서 `w(p₀) ≠ 0`이면,
가중 론스키안 `a * d_w(b) - b * d_w(a)`는 **절대 0이 될 수 없다**. -/
theorem weightedWronskian_ne_zero_of_tame {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) {w : ℕ → ℤ}
    (hw_lt : ∀ p ∈ (a * b).primeFactors, |w p| < (p : ℤ))
    (hw_tame : ∀ p ∈ (a * b).primeFactors, w p ≠ 0 → ¬ p ∣ (a * b).factorization p)
    (hw_ne : ∃ p₀ ∈ (a * b).primeFactors, w p₀ ≠ 0) :
    (a : ℤ) * weightedDeriv w b ≠ (b : ℤ) * weightedDeriv w a := by
  intro heq
  rcases hw_ne with ⟨p₀, hp₀_ab, hw₀⟩
  have hlt₀ : |w p₀| < (p₀ : ℤ) := hw_lt p₀ hp₀_ab
  have htame₀ : ¬ p₀ ∣ (a * b).factorization p₀ := hw_tame p₀ hp₀_ab hw₀
  rw [hab.primeFactors_mul] at hp₀_ab
  rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply] at htame₀
  rcases Finset.mem_union.mp hp₀_ab with hp₀_a | hp₀_b
  · have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_a
    have hnot_b : ¬ p₀ ∣ b := by
      intro hdb
      exact hp₀_prime.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp₀_a) hdb)
    have hfb0 : b.factorization p₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_b
    rw [hfb0, add_zero] at htame₀
    have hpe_dvd_a : ((p₀ ^ a.factorization p₀ : ℕ) : ℤ) ∣ (a : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.ordProj_dvd a p₀)
    have hpe_dvd_rhs : ((p₀ ^ a.factorization p₀ : ℕ) : ℤ) ∣ (b : ℤ) * weightedDeriv w a := by
      rw [← heq]
      exact dvd_mul_of_dvd_left hpe_dvd_a _
    have hcop_b : IsCoprime ((p₀ ^ a.factorization p₀ : ℕ) : ℤ) (b : ℤ) := by
      have : (p₀ ^ a.factorization p₀).Coprime b :=
        (hp₀_prime.coprime_iff_not_dvd.mpr hnot_b).pow_left _
      exact this.isCoprime
    have hpe_dvd_da : ((p₀ ^ a.factorization p₀ : ℕ) : ℤ) ∣ weightedDeriv w a :=
      hcop_b.dvd_of_dvd_mul_left hpe_dvd_rhs
    exact not_pow_fac_dvd_weightedDeriv hp₀_a htame₀ hw₀ hlt₀ hpe_dvd_da
  · have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_b
    have hnot_a : ¬ p₀ ∣ a := by
      intro hda
      exact hp₀_prime.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hda (Nat.dvd_of_mem_primeFactors hp₀_b))
    have hfa0 : a.factorization p₀ = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_a
    rw [hfa0, zero_add] at htame₀
    have hpe_dvd_b : ((p₀ ^ b.factorization p₀ : ℕ) : ℤ) ∣ (b : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.ordProj_dvd b p₀)
    have hpe_dvd_lhs : ((p₀ ^ b.factorization p₀ : ℕ) : ℤ) ∣ (a : ℤ) * weightedDeriv w b := by
      rw [heq]
      exact dvd_mul_of_dvd_left hpe_dvd_b _
    have hcop_a : IsCoprime ((p₀ ^ b.factorization p₀ : ℕ) : ℤ) (a : ℤ) := by
      have : (p₀ ^ b.factorization p₀).Coprime a :=
        (hp₀_prime.coprime_iff_not_dvd.mpr hnot_a).pow_left _
      exact this.isCoprime
    have hpe_dvd_db : ((p₀ ^ b.factorization p₀ : ℕ) : ℤ) ∣ weightedDeriv w b :=
      hcop_a.dvd_of_dvd_mul_left hpe_dvd_lhs
    exact not_pow_fac_dvd_weightedDeriv hp₀_b htame₀ hw₀ hlt₀ hpe_dvd_db

/-! ## 3. Tame 가중치 함수 공간과 단사성-충돌 이분법 -/

/-- `n`의 tame 소인수 집합: `p ∣ n`이고 `p ∤ v_p(n)`. -/
def tamePrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => ¬ p ∣ n.factorization p

/-- `n`의 tame 소인수 지수 총합 `Ω_tame(n) = ∑_{p ∈ tamePrimes n} v_p(n)`. -/
def omegaTame (n : ℕ) : ℕ :=
  ∑ p ∈ tamePrimes n, n.factorization p

/-- 가중 미분의 기울기 상계: `|w(p)| < p`이고 tame 소수에만 지지되면
`|d_w(n) / n| ≤ ∑_{p ∈ tamePrimes n} ((p - 1)/p) * v_p(n) ≤ Ω_tame(n)` (비자명 시 엄격 `<`). -/
lemma abs_weightedDeriv_div_le {w : ℕ → ℤ} {n : ℕ} (hn : 0 < n)
    (hw_lt : ∀ p ∈ n.primeFactors, |w p| < (p : ℤ))
    (hw_supp : ∀ p ∈ n.primeFactors, p ∉ tamePrimes n → w p = 0) :
    |(weightedDeriv w n : ℝ) / (n : ℝ)| ≤ (omegaTame n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_eq : (weightedDeriv w n : ℝ) / (n : ℝ) =
      ∑ p ∈ n.primeFactors, (w p : ℝ) * (n.factorization p : ℝ) / (p : ℝ) := by
    unfold weightedDeriv
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    have hdiv : ((n / p : ℕ) : ℝ) = (n : ℝ) / (p : ℝ) := by
      have hmul : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
      field_simp [hp_pos.ne']
      linarith
    rw [hdiv]
    field_simp [hnR.ne', hp_pos.ne']
  rw [hsum_eq]
  calc
    |∑ p ∈ n.primeFactors, (w p : ℝ) * (n.factorization p : ℝ) / (p : ℝ)|
        ≤ ∑ p ∈ n.primeFactors, |(w p : ℝ) * (n.factorization p : ℝ) / (p : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ tamePrimes n, |(w p : ℝ) * (n.factorization p : ℝ) / (p : ℝ)| := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
      rw [hw_supp p hp hnot]
      simp
    _ ≤ ∑ p ∈ tamePrimes n, (n.factorization p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_mem : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactors hp_mem
      have hltR : |(w p : ℝ)| < (p : ℝ) := by
        have h := hw_lt p hp_mem
        exact_mod_cast h
      rw [abs_div, abs_mul, abs_of_pos hp_pos, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.factorization p))]
      rw [div_le_iff₀ hp_pos]
      have hle : |(w p : ℝ)| ≤ (p : ℝ) := hltR.le
      nlinarith [Nat.cast_nonneg (α := ℝ) (n.factorization p)]
    _ = (omegaTame n : ℝ) := by unfold omegaTame; push_cast; rfl

lemma abs_weightedDeriv_div_lt {w : ℕ → ℤ} {n : ℕ} (hn : 0 < n)
    (hw_lt : ∀ p ∈ n.primeFactors, |w p| < (p : ℤ))
    (hw_supp : ∀ p ∈ n.primeFactors, p ∉ tamePrimes n → w p = 0)
    (hne : ∃ p₀ ∈ tamePrimes n, w p₀ ≠ 0) :
    |(weightedDeriv w n : ℝ) / (n : ℝ)| < (omegaTame n : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_eq : (weightedDeriv w n : ℝ) / (n : ℝ) =
      ∑ p ∈ n.primeFactors, (w p : ℝ) * (n.factorization p : ℝ) / (p : ℝ) := by
    unfold weightedDeriv
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    have hdiv : ((n / p : ℕ) : ℝ) = (n : ℝ) / (p : ℝ) := by
      have hmul : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
      field_simp [hp_pos.ne']
      linarith
    rw [hdiv]
    field_simp [hnR.ne', hp_pos.ne']
  rw [hsum_eq]
  have hstep1 : |∑ p ∈ n.primeFactors, (w p : ℝ) * (n.factorization p : ℝ) / (p : ℝ)| ≤
      ∑ p ∈ tamePrimes n, |(w p : ℝ) * (n.factorization p : ℝ) / (p : ℝ)| := by
    calc
      |∑ p ∈ n.primeFactors, (w p : ℝ) * (n.factorization p : ℝ) / (p : ℝ)|
          ≤ ∑ p ∈ n.primeFactors, |(w p : ℝ) * (n.factorization p : ℝ) / (p : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ tamePrimes n, |(w p : ℝ) * (n.factorization p : ℝ) / (p : ℝ)| := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
        rw [hw_supp p hp hnot]
        simp
  refine lt_of_le_of_lt hstep1 ?_
  unfold omegaTame
  push_cast
  refine Finset.sum_lt_sum (fun p hp => ?_) ?_
  · have hp_mem : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactors hp_mem
    have hltR : |(w p : ℝ)| < (p : ℝ) := by exact_mod_cast hw_lt p hp_mem
    rw [abs_div, abs_mul, abs_of_pos hp_pos, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.factorization p)),
      div_le_iff₀ hp_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) (n.factorization p)]
  · rcases hne with ⟨p₀, hp₀, _⟩
    refine ⟨p₀, hp₀, ?_⟩
    have hp_mem : p₀ ∈ n.primeFactors := (Finset.mem_filter.mp hp₀).1
    have hp_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactors hp_mem
    have hltR : |(w p₀ : ℝ)| < (p₀ : ℝ) := by exact_mod_cast hw_lt p₀ hp_mem
    have hfac_pos : (0 : ℝ) < (n.factorization p₀ : ℝ) := by
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpos := Nat.Prime.factorization_pos_of_dvd hp_prime hn.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
      exact_mod_cast hpos
    rw [abs_div, abs_mul, abs_of_pos hp_pos, abs_of_nonneg hfac_pos.le, div_lt_iff₀ hp_pos]
    nlinarith

lemma omegaTame_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    omegaTame (a * b) = omegaTame a + omegaTame b := by
  unfold omegaTame tamePrimes
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors := hab.primeFactors_mul
  have hdisj : Disjoint a.primeFactors b.primeFactors := hab.disjoint_primeFactors
  have hfa : ∀ p ∈ a.primeFactors, (a * b).factorization p = a.factorization p := by
    intro p hp
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    have hnb : ¬ p ∣ b := fun h =>
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
    rw [Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
  have hfb : ∀ p ∈ b.primeFactors, (a * b).factorization p = b.factorization p := by
    intro p hp
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    have hna : ¬ p ∣ a := fun h =>
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hab.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_eq_zero_of_not_dvd hna, zero_add]
  have hfilt : (a * b).primeFactors.filter (fun p => ¬ p ∣ (a * b).factorization p) =
      a.primeFactors.filter (fun p => ¬ p ∣ a.factorization p) ∪
      b.primeFactors.filter (fun p => ¬ p ∣ b.factorization p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, hpf]
    constructor
    · rintro ⟨hp | hp, hnd⟩
      · exact Or.inl ⟨hp, by rwa [← hfa p hp]⟩
      · exact Or.inr ⟨hp, by rwa [← hfb p hp]⟩
    · rintro (⟨hp, hnd⟩ | ⟨hp, hnd⟩)
      · exact ⟨Or.inl hp, by rwa [hfa p hp]⟩
      · exact ⟨Or.inr hp, by rwa [hfb p hp]⟩
  rw [hfilt, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => hfa p (Finset.mem_filter.mp hp).1
  · refine Finset.sum_congr rfl fun p hp => hfb p (Finset.mem_filter.mp hp).1

/-- Tame 가중치 함수 공간 `W_tame(a, b)`:
`tamePrimes (a * b)` 위의 각 소수 `p`에 `0 ≤ w(p) < p`를 배정하고 나머지는 0인 함수들. -/
def IsTameWeight (a b : ℕ) (w : ℕ → ℤ) : Prop :=
  (∀ p ∈ tamePrimes (a * b), 0 ≤ w p ∧ w p < (p : ℤ)) ∧
  (∀ p, p ∉ tamePrimes (a * b) → w p = 0)

/-- **정리 2.3 (돌파구 1 — 단사성-충돌 이분법의 충돌 방향)**:
서로소 양의 정수 `a + b = c`에 대해, 두 서로 다른 tame 가중치 함수 `w₁ ≠ w₂`가
`D(c) ∣ (d_{w₁}(a) + d_{w₁}(b)) - (d_{w₂}(a) + d_{w₂}(b))`로 충돌하면,
즉시 **초강력 로그형 상계** `c / rad(abc) < Ω_tame(a * b)`가 성립한다! -/
theorem tame_weighted_collision_bound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (habc : a + b = c)
    {w₁ w₂ : ℕ → ℤ} (hw₁ : IsTameWeight a b w₁) (hw₂ : IsTameWeight a b w₂)
    (hne : ∃ p₀ ∈ tamePrimes (a * b), w₁ p₀ ≠ w₂ p₀)
    (hcoll : (defect c : ℤ) ∣
      (weightedDeriv w₁ a + weightedDeriv w₁ b) - (weightedDeriv w₂ a + weightedDeriv w₂ b)) :
    (c : ℝ) / (rad (a * b * c) : ℝ) < (omegaTame (a * b) : ℝ) := by
  set w : ℕ → ℤ := fun p => w₁ p - w₂ p
  have hw_lt : ∀ p ∈ (a * b).primeFactors, |w p| < (p : ℤ) := by
    intro p _
    by_cases ht : p ∈ tamePrimes (a * b)
    · have h1 := hw₁.1 p ht
      have h2 := hw₂.1 p ht
      dsimp [w]
      rw [abs_lt]
      constructor <;> omega
    · have h1 := hw₁.2 p ht
      have h2 := hw₂.2 p ht
      dsimp [w]
      rw [h1, h2, sub_self, abs_zero]
      exact_mod_cast Nat.pos_of_mem_primeFactors (by assumption)
  have hw_tame : ∀ p ∈ (a * b).primeFactors, w p ≠ 0 → ¬ p ∣ (a * b).factorization p := by
    intro p _ hwp
    by_contra hdvd
    have hnot : p ∉ tamePrimes (a * b) := by
      simp [tamePrimes, hdvd]
    have h1 := hw₁.2 p hnot
    have h2 := hw₂.2 p hnot
    exact hwp (by dsimp [w]; omega)
  rcases hne with ⟨p₀, hp₀_tame, hp₀_ne⟩
  have hp₀_ab : p₀ ∈ (a * b).primeFactors := (Finset.mem_filter.mp hp₀_tame).1
  have hw_ne_ex : ∃ p ∈ (a * b).primeFactors, w p ≠ 0 :=
    ⟨p₀, hp₀_ab, sub_ne_zero.mpr hp₀_ne⟩
  have hnc : (a : ℤ) * weightedDeriv w b ≠ (b : ℤ) * weightedDeriv w a :=
    weightedWronskian_ne_zero_of_tame ha hb hab hw_lt hw_tame hw_ne_ex
  -- (d_w(a), d_w(b)) ∈ CarryLattice a b c
  have hmem : (weightedDeriv w a, weightedDeriv w b) ∈ CarryLattice a b c := by
    refine ⟨defect_dvd_weightedDeriv w a, defect_dvd_weightedDeriv w b, ?_⟩
    have hsum : weightedDeriv w a + weightedDeriv w b =
        (weightedDeriv w₁ a + weightedDeriv w₁ b) - (weightedDeriv w₂ a + weightedDeriv w₂ b) := by
      dsimp [w]
      rw [weightedDeriv_sub, weightedDeriv_sub]
      ring
    rwa [hsum]
  have hlow := carryLattice_slope_lower_bound ha hb hab habc hmem hnc
  -- 삼각부등식으로 상계: |d_w(b)/b - d_w(a)/a| ≤ |d_w(b)/b| + |d_w(a)/a| < Ω_tame(b) + Ω_tame(a)
  have hsupp_a : ∀ p ∈ a.primeFactors, p ∉ tamePrimes a → w p = 0 := by
    intro p hp hnot
    have hnot_ab : p ∉ tamePrimes (a * b) := by
      intro hmem_ab
      apply hnot
      have hf := (Finset.mem_filter.mp hmem_ab).2
      rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply] at hf
      have hnb : ¬ p ∣ b := fun h =>
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one
          (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
      rw [Nat.factorization_eq_zero_of_not_dvd hnb, add_zero] at hf
      exact Finset.mem_filter.mpr ⟨hp, hf⟩
    dsimp [w]
    rw [hw₁.2 p hnot_ab, hw₂.2 p hnot_ab, sub_self]
  have hsupp_b : ∀ p ∈ b.primeFactors, p ∉ tamePrimes b → w p = 0 := by
    intro p hp hnot
    have hnot_ab : p ∉ tamePrimes (a * b) := by
      intro hmem_ab
      apply hnot
      have hf := (Finset.mem_filter.mp hmem_ab).2
      rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply] at hf
      have hna : ¬ p ∣ a := fun h =>
        (Nat.prime_of_mem_primeFactors hp).not_dvd_one
          (hab.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp))
      rw [Nat.factorization_eq_zero_of_not_dvd hna, zero_add] at hf
      exact Finset.mem_filter.mpr ⟨hp, hf⟩
    dsimp [w]
    rw [hw₁.2 p hnot_ab, hw₂.2 p hnot_ab, sub_self]
  have hw_lt_a : ∀ p ∈ a.primeFactors, |w p| < (p : ℤ) := fun p hp =>
    hw_lt p (by rw [hab.primeFactors_mul]; exact Finset.mem_union_left _ hp)
  have hw_lt_b : ∀ p ∈ b.primeFactors, |w p| < (p : ℤ) := fun p hp =>
    hw_lt p (by rw [hab.primeFactors_mul]; exact Finset.mem_union_right _ hp)
  have hle_a := abs_weightedDeriv_div_le ha hw_lt_a hsupp_a
  have hle_b := abs_weightedDeriv_div_le hb hw_lt_b hsupp_b
  have hstrict : |(weightedDeriv w b : ℝ) / (b : ℝ)| + |(weightedDeriv w a : ℝ) / (a : ℝ)| <
      (omegaTame a : ℝ) + (omegaTame b : ℝ) := by
    rw [hab.primeFactors_mul] at hp₀_ab
    rcases Finset.mem_union.mp hp₀_ab with hp₀_a | hp₀_b
    · have hp₀_ta : p₀ ∈ tamePrimes a := by
        have hf := (Finset.mem_filter.mp hp₀_tame).2
        rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply] at hf
        have hnb : ¬ p₀ ∣ b := fun h =>
          (Nat.prime_of_mem_primeFactors hp₀_a).not_dvd_one
            (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp₀_a) h)
        rw [Nat.factorization_eq_zero_of_not_dvd hnb, add_zero] at hf
        exact Finset.mem_filter.mpr ⟨hp₀_a, hf⟩
      have hlt_a := abs_weightedDeriv_div_lt ha hw_lt_a hsupp_a ⟨p₀, hp₀_ta, sub_ne_zero.mpr hp₀_ne⟩
      linarith
    · have hp₀_tb : p₀ ∈ tamePrimes b := by
        have hf := (Finset.mem_filter.mp hp₀_tame).2
        rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply] at hf
        have hna : ¬ p₀ ∣ a := fun h =>
          (Nat.prime_of_mem_primeFactors hp₀_b).not_dvd_one
            (hab.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp₀_b))
        rw [Nat.factorization_eq_zero_of_not_dvd hna, zero_add] at hf
        exact Finset.mem_filter.mpr ⟨hp₀_b, hf⟩
      have hlt_b := abs_weightedDeriv_div_lt hb hw_lt_b hsupp_b ⟨p₀, hp₀_tb, sub_ne_zero.mpr hp₀_ne⟩
      linarith
  have htri : |(weightedDeriv w b : ℝ) / (b : ℝ) - (weightedDeriv w a : ℝ) / (a : ℝ)| ≤
      |(weightedDeriv w b : ℝ) / (b : ℝ)| + |(weightedDeriv w a : ℝ) / (a : ℝ)| :=
    abs_sub _ _
  have hom : (omegaTame (a * b) : ℝ) = (omegaTame a : ℝ) + (omegaTame b : ℝ) := by
    exact_mod_cast omegaTame_mul_of_coprime ha hb hab
  rw [hom]
  exact lt_of_le_of_lt (le_trans hlow htri) hstrict

/-- **정리 2.4 (고비율 삼중쌍의 강제 단사성)**:
`Ω_tame(a * b) ≤ c / rad(abc)`이면, tame 가중치 함수들의 결함 평가 사상
`w ↦ (d_w(a) + d_w(b)) mod D(c)`는 **100% 단사(injective)**이다! -/
theorem high_ratio_forces_tame_injective {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (habc : a + b = c)
    (hhigh : (omegaTame (a * b) : ℝ) ≤ (c : ℝ) / (rad (a * b * c) : ℝ))
    {w₁ w₂ : ℕ → ℤ} (hw₁ : IsTameWeight a b w₁) (hw₂ : IsTameWeight a b w₂)
    (hcoll : (defect c : ℤ) ∣
      (weightedDeriv w₁ a + weightedDeriv w₁ b) - (weightedDeriv w₂ a + weightedDeriv w₂ b)) :
    w₁ = w₂ := by
  funext p
  by_contra hne_p
  have hp_tame : p ∈ tamePrimes (a * b) := by
    by_contra hnot
    exact hne_p (by rw [hw₁.2 p hnot, hw₂.2 p hnot])
  have hlt := tame_weighted_collision_bound ha hb hab habc hw₁ hw₂ ⟨p, hp_tame, hne_p⟩ hcoll
  linarith

/-! ## 4. 고차 `k`-결함 (`D_k`, `R_k`) 과 `k`-차 격자 쌍대 -/

/-- `k`-차 근기 잔여: `R_k(n) = ∏_{p ∣ n} p ^ min(v_p(n), k)`. -/
def radK (k n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ min (n.factorization p) k

/-- `k`-차 결함: `D_k(n) = ∏_{p ∣ n} p ^ (v_p(n) - k)`. -/
def defectK (k n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - k)

/-- **정리 2.5A (`k`-차 결함 분해)**: 모든 `n ≥ 1`과 `k`에 대해 `D_k(n) * R_k(n) = n`. -/
theorem defectK_mul_radK (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    defectK k n * radK k n = n := by
  unfold defectK radK
  rw [← Finset.prod_mul_distrib]
  calc
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p - k) * p ^ min (n.factorization p) k
        = ∏ p ∈ n.primeFactors, p ^ ((n.factorization p - k) + min (n.factorization p) k) := by
          refine Finset.prod_congr rfl fun p _ => (pow_add p _ _).symm
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          refine Finset.prod_congr rfl fun p _ => ?_
          congr 1
          omega
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- **정리 2.5B**: `R_k(n) ≤ rad(n) ^ k`. -/
theorem radK_le_rad_pow (k n : ℕ) : radK k n ≤ (rad n) ^ k := by
  unfold radK rad
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod' fun p hp => ?_
  exact Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors hp) (min_le_right _ _)

lemma defectK_dvd (k : ℕ) {n : ℕ} (hn : n ≠ 0) : defectK k n ∣ n :=
  ⟨radK k n, (defectK_mul_radK k hn).symm⟩

lemma defectK_mul_of_coprime (k : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    defectK k (a * b) = defectK k a * defectK k b := by
  unfold defectK
  rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hnb : ¬ p ∣ b := fun h =>
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
    rw [Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hna : ¬ p ∣ a := fun h =>
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (hab.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_eq_zero_of_not_dvd hna, zero_add]

/-- `k`-차 올림수-자기동형 격자 `CarryLatticeK k a b c`. -/
def CarryLatticeK (k a b c : ℕ) : Set (ℤ × ℤ) :=
  { v | (defectK k a : ℤ) ∣ v.1 ∧ (defectK k b : ℤ) ∣ v.2 ∧ (defectK k c : ℤ) ∣ (v.1 + v.2) }

/-- **정리 2.5C (`k`-차 격자 하계)**:
비공선 `(x, y) ∈ CarryLatticeK k a b c`는 `c / rad(abc)^k ≤ c / R_k(abc) ≤ |y / b - x / a|`를 강제한다. -/
theorem carryLatticeK_lower_bound {k a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (habc : a + b = c)
    {x y : ℤ} (hxy : (x, y) ∈ CarryLatticeK k a b c) (hnc : (a : ℤ) * y ≠ (b : ℤ) * x) :
    (c : ℝ) / ((rad (a * b * c) : ℝ) ^ k) ≤ |(y : ℝ) / (b : ℝ) - (x : ℝ) / (a : ℝ)| := by
  rcases hxy with ⟨hxa, hyb, hxyc⟩
  rcases coprime_triple_of_add hab habc with ⟨hac, hbc, hab_c⟩
  have hab_ne : a * b ≠ 0 := mul_ne_zero ha.ne' hb.ne'
  have habc_ne : a * b * c ≠ 0 := mul_ne_zero hab_ne hc.ne'
  have hDabc : defectK k (a * b * c) = defectK k a * defectK k b * defectK k c := by
    rw [defectK_mul_of_coprime k hab_ne hc.ne' hab_c, defectK_mul_of_coprime k ha.ne' hb.ne' hab]
  have hd_a : (defectK k a : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) :=
    dvd_sub (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (defectK_dvd k ha.ne')) y)
      (dvd_mul_of_dvd_right hxa (b : ℤ))
  have hd_b : (defectK k b : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) :=
    dvd_sub (dvd_mul_of_dvd_right hyb (a : ℤ))
      (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (defectK_dvd k hb.ne')) x)
  have hd_c : (defectK k c : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) := by
    have hrew : (a : ℤ) * y - (b : ℤ) * x = (a : ℤ) * (x + y) - (c : ℤ) * x := by
      have hcZ : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast habc
      rw [← hcZ]
      ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_right hxyc (a : ℤ))
      (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (defectK_dvd k hc.ne')) x)
  have hcop_ab : IsCoprime (defectK k a : ℤ) (defectK k b : ℤ) :=
    ((hab.coprime_dvd_left (defectK_dvd k ha.ne')).coprime_dvd_right (defectK_dvd k hb.ne')).isCoprime
  have hcop_abc : IsCoprime ((defectK k a : ℤ) * (defectK k b : ℤ)) (defectK k c : ℤ) :=
    (((hac.coprime_dvd_left (defectK_dvd k ha.ne')).coprime_dvd_right (defectK_dvd k hc.ne')).isCoprime).mul_left
      (((hbc.coprime_dvd_left (defectK_dvd k hb.ne')).coprime_dvd_right (defectK_dvd k hc.ne')).isCoprime)
  have hdvd_W : (defectK k (a * b * c) : ℤ) ∣ ((a : ℤ) * y - (b : ℤ) * x) := by
    rw [hDabc]; push_cast
    exact hcop_abc.mul_dvd (hcop_ab.mul_dvd hd_a hd_b) hd_c
  have hWne : (a : ℤ) * y - (b : ℤ) * x ≠ 0 := sub_ne_zero.mpr hnc
  have hle_nat : defectK k (a * b * c) ≤ ((a : ℤ) * y - (b : ℤ) * x).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hWne) (Int.ofNat_dvd_left.mp hdvd_W)
  have hbound : a * b * c ≤ ((a : ℤ) * y - (b : ℤ) * x).natAbs * (rad (a * b * c)) ^ k := by
    calc
      a * b * c = defectK k (a * b * c) * radK k (a * b * c) := (defectK_mul_radK k habc_ne).symm
      _ ≤ ((a : ℤ) * y - (b : ℤ) * x).natAbs * (rad (a * b * c)) ^ k :=
        Nat.mul_le_mul hle_nat (radK_le_rad_pow k (a * b * c))
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have habR : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos haR hbR
  have hRR : (0 : ℝ) < ((rad (a * b * c) : ℝ) ^ k) :=
    pow_pos (by exact_mod_cast rad_pos (a * b * c)) k
  have hboundR : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤
      |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)| * ((rad (a * b * c) : ℝ) ^ k) := by
    have h1 : ((a * b * c : ℕ) : ℝ) ≤
        ((((a : ℤ) * y - (b : ℤ) * x).natAbs * (rad (a * b * c)) ^ k : ℕ) : ℝ) := by
      exact_mod_cast hbound
    have h2 : ((((a : ℤ) * y - (b : ℤ) * x).natAbs : ℕ) : ℝ) =
        |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)| := by
      have hcast : ((((a : ℤ) * y - (b : ℤ) * x).natAbs : ℤ) : ℝ) =
          |(((a : ℤ) * y - (b : ℤ) * x : ℤ) : ℝ)| := by
        rw [Int.natCast_natAbs, Int.cast_abs]
      simpa using hcast
    push_cast at h1
    rw [h2] at h1
    exact h1
  have hdiff : |(y : ℝ) / (b : ℝ) - (x : ℝ) / (a : ℝ)| =
      |(a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)| / ((a : ℝ) * (b : ℝ)) := by
    have hsub : (y : ℝ) / (b : ℝ) - (x : ℝ) / (a : ℝ) =
        ((a : ℝ) * (y : ℝ) - (b : ℝ) * (x : ℝ)) / ((a : ℝ) * (b : ℝ)) := by
      field_simp
    rw [hsub, abs_div, abs_of_pos habR]
  rw [hdiff, div_le_div_iff₀ hRR habR]
  linarith

end AbcResearch
