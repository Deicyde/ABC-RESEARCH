import AbcResearch.Core.HasseSchmidtJets
import AbcResearch.Core.SpecialFamilies

/-!
# 모듈 16: 전 차수 `k` Hasse–Schmidt 제트 높이 상계 및 다항로그-abc 승격 정리 (`HasseSchmidtAbc.lean`)

`HasseSchmidtJets.lean`(모듈 12)에서 도입한 고차 곱셈적 Hasse–Schmidt 산술 제트 `hsJet`과
`SpecialFamilies.lean`(모듈 6)의 초등 조합 지수-다항식 지배 부등식을 결합하여,
**임의의 차수 `k ≥ 1`의 유계 가중치 Hasse–Schmidt 제트에 대한 정확한 반데르몽드 높이 상계**와
**전-`ε` 부분 `q ≤ k` abc 정리**를 무조건적으로(미적분 없이 100% 초등 조합론으로!) 증명한다.

## 주요 정리 (모두 `sorry` 없이 증명)
1. `abs_hsJet_const_le` :
   상수 계수 제트 `w p = C (c p)` (`∀ p, |c p| ≤ W`)에 대해 모든 `n ≥ 1`, `k ∈ ℕ`에서
   `|hsJet w k n| ≤ n * (omegaTotal n).choose k * W ^ k` (반데르몽드 항등식 증명!).
2. `abs_hsJet_const_le_pow` :
   `|hsJet w k n| ≤ n * (omegaTotal n) ^ k * W ^ k`.
3. `hsJet_const_collision_ratio_bound` :
   `W`-유계 `k`-차 Hasse–Schmidt 제트 비공선 충돌이 존재하는 서로소 `a + b = c`에 대해
   `c ≤ 4 * W^k * Ω(ab)^k * rad(abc)^k`.
4. `polylog_bound_implies_abc_order_k` :
   임의의 `k ≥ 1`, `C > 0`, `ε > 0`에 대해 명시적 상수 `K > 0`이 존재하여,
   `c ≤ C * Ω(ab)^k * rad(abc)^k`를 만족하는 모든 양의 삼중쌍 `a + b = c`가
   `c < K * rad(abc)^(k + ε)`를 만족한다!
5. `abc_order_k_for_hsJet_collision_family` :
   임의의 차수 `k ≥ 1`, 가중치 상계 `W ≥ 1`, 임의의 `ε > 0`에 대해
   `W`-유계 `k`-차 Hasse–Schmidt 비공선 충돌족 전체가 `c < K * rad(abc)^(k + ε)`를 만족!
6. `abc_q2_for_order2_hsJet_family` :
   특히 `k = 2` (Reyssat 삼중쌍에서 1차 단사 장벽을 돌파한 2차 제트족)에서
   모든 `ε > 0`에 대해 `c < K * rad(abc)^(2 + ε)` 성립!
-/

open Nat Finset Polynomial

namespace AbcResearch

/-! ## 1. 반데르몽드 항등식을 이용한 전 차수 `k` Hasse–Schmidt 높이 상계 -/

private lemma coeff_mul_abs_vandermonde {f g : Polynomial ℤ} {A B W : ℕ} {e₁ e₂ : ℕ}
    (hf : ∀ m, |f.coeff m| ≤ (A : ℤ) * (e₁.choose m : ℤ) * (W : ℤ) ^ m)
    (hg : ∀ m, |g.coeff m| ≤ (B : ℤ) * (e₂.choose m : ℤ) * (W : ℤ) ^ m) :
    ∀ m, |(f * g).coeff m| ≤ ((A * B : ℕ) : ℤ) * ((e₁ + e₂).choose m : ℤ) * (W : ℤ) ^ m := by
  intro m
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j) m]
  calc
    |∑ i ∈ Finset.range (m + 1), f.coeff i * g.coeff (m - i)|
        ≤ ∑ i ∈ Finset.range (m + 1), |f.coeff i * g.coeff (m - i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (m + 1), |f.coeff i| * |g.coeff (m - i)| := by
          refine Finset.sum_congr rfl fun i _ => abs_mul _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          ((A : ℤ) * (e₁.choose i : ℤ) * (W : ℤ) ^ i) *
          ((B : ℤ) * (e₂.choose (m - i) : ℤ) * (W : ℤ) ^ (m - i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul (hf i) (hg (m - i)) (abs_nonneg _) (by positivity)
    _ = ((A * B : ℕ) : ℤ) * (W : ℤ) ^ m *
          ∑ i ∈ Finset.range (m + 1), (e₁.choose i : ℤ) * (e₂.choose (m - i) : ℤ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : (W : ℤ) ^ i * (W : ℤ) ^ (m - i) = (W : ℤ) ^ m := by
            rw [← pow_add]; congr 1; omega
          push_cast
          calc
            (A : ℤ) * (e₁.choose i : ℤ) * (W : ℤ) ^ i *
                ((B : ℤ) * (e₂.choose (m - i) : ℤ) * (W : ℤ) ^ (m - i))
                = (A : ℤ) * (B : ℤ) * ((W : ℤ) ^ i * (W : ℤ) ^ (m - i)) *
                    ((e₁.choose i : ℤ) * (e₂.choose (m - i) : ℤ)) := by ring
            _ = (A : ℤ) * (B : ℤ) * (W : ℤ) ^ m *
                  ((e₁.choose i : ℤ) * (e₂.choose (m - i) : ℤ)) := by rw [hpow]
    _ = ((A * B : ℕ) : ℤ) * ((e₁ + e₂).choose m : ℤ) * (W : ℤ) ^ m := by
          have hvand : ∑ i ∈ Finset.range (m + 1), e₁.choose i * e₂.choose (m - i) =
              (e₁ + e₂).choose m := by
            rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => e₁.choose i * e₂.choose j) m]
          have hvandZ : ∑ i ∈ Finset.range (m + 1), (e₁.choose i : ℤ) * (e₂.choose (m - i) : ℤ) =
              ((e₁ + e₂).choose m : ℤ) := by
            exact_mod_cast hvand
          rw [hvandZ]; ring

private lemma coeff_pow_linear_abs_le {p e W : ℕ} (hp : 1 ≤ p) {c : ℤ} (hc : |c| ≤ (W : ℤ)) :
    ∀ m, |((Polynomial.C (p : ℤ) + Polynomial.X * Polynomial.C c) ^ e).coeff m| ≤
      ((p ^ e : ℕ) : ℤ) * (e.choose m : ℤ) * (W : ℤ) ^ m := by
  intro m
  rw [add_comm (Polynomial.C (p : ℤ)) (Polynomial.X * Polynomial.C c), add_pow]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ j ∈ Finset.range (e + 1),
      ((Polynomial.X * Polynomial.C c) ^ j * Polynomial.C (p : ℤ) ^ (e - j) *
        (e.choose j : Polynomial ℤ)).coeff m =
      if m = j then (p : ℤ) ^ (e - j) * c ^ j * (e.choose j : ℤ) else 0 := by
    intro j _
    have hrew : (Polynomial.X * Polynomial.C c) ^ j * Polynomial.C (p : ℤ) ^ (e - j) *
        (e.choose j : Polynomial ℤ) =
        Polynomial.C ((p : ℤ) ^ (e - j) * c ^ j * (e.choose j : ℤ)) * Polynomial.X ^ j := by
      rw [mul_pow, ← map_pow, ← map_pow]
      simp only [Polynomial.C_mul, Polynomial.C_eq_natCast]
      ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hme : m ≤ e
  · have hm_mem : m ∈ Finset.range (e + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single m]
    · simp only [ite_true, abs_mul, abs_pow]
      have hp_nn : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
      have hpe_le : (p : ℤ) ^ (e - m) ≤ ((p ^ e : ℕ) : ℤ) := by
        push_cast
        exact pow_le_pow_right₀ (by exact_mod_cast hp) (by omega)
      have hc_pow : |c| ^ m ≤ (W : ℤ) ^ m := pow_le_pow_left₀ (abs_nonneg c) hc m
      have habs_p : |(p : ℤ)| = (p : ℤ) := abs_of_nonneg hp_nn
      have habs_ch : |(e.choose m : ℤ)| = (e.choose m : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [habs_p, habs_ch]
      have hmul : (p : ℤ) ^ (e - m) * |c| ^ m ≤ ((p ^ e : ℕ) : ℤ) * (W : ℤ) ^ m :=
        mul_le_mul hpe_le hc_pow (pow_nonneg (abs_nonneg c) m) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (e.choose m))
      linarith
    · intro j _ hjm
      simp [hjm.symm]
    · intro hnot
      exact absurd hm_mem hnot
  · have hsum0 : ∑ j ∈ Finset.range (e + 1),
        (if m = j then (p : ℤ) ^ (e - j) * c ^ j * (e.choose j : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmj : m ≠ j := by omega
      simp [hmj]
    rw [hsum0, abs_zero]
    positivity

/-- **정리 16.1 (전 차수 `k` Hasse–Schmidt 제트의 반데르몽드 정확 높이 상계)**:
임의의 가중치 `c : ℕ → ℤ`가 `∀ p, |c p| ≤ W`를 만족할 때, 모든 `n ≥ 1`과 모든 차수 `k ∈ ℕ`에 대해
`|hsJet (fun p => C (c p)) k n| ≤ n * (omegaTotal n).choose k * W ^ k`! -/
theorem abs_hsJet_const_le {c : ℕ → ℤ} {W : ℕ} (hc : ∀ p, |c p| ≤ (W : ℤ))
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    |hsJet (fun p => Polynomial.C (c p)) k n| ≤
      (n : ℤ) * ((omegaTotal n).choose k : ℤ) * (W : ℤ) ^ k := by
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, 1 ≤ p) →
      ∀ m, |(∏ p ∈ s, (Polynomial.C (p : ℤ) + Polynomial.X * Polynomial.C (c p)) ^
            n.factorization p).coeff m| ≤
        ((∏ p ∈ s, p ^ n.factorization p : ℕ) : ℤ) *
          ((∑ p ∈ s, n.factorization p).choose m : ℤ) * (W : ℤ) ^ m := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      intro m
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_one, one_mul, Polynomial.coeff_one]
      rcases m with _ | m
      · simp
      · simp
    | @insert p t hp ih =>
      have hp1 : 1 ≤ p := hs p (Finset.mem_insert_self p t)
      have ht1 : ∀ q ∈ t, 1 ≤ q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      intro m
      rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.sum_insert hp]
      exact coeff_mul_abs_vandermonde (coeff_pow_linear_abs_le hp1 (hc p)) (ih ht1) m
  have hpf1 : ∀ p ∈ n.primeFactors, 1 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hres := hprod n.primeFactors hpf1 k
  unfold hsJet hsPoly omegaTotal
  rw [(Nat.prod_primeFactors_pow_factorization hn.ne').symm] at hres
  exact hres

lemma choose_le_pow_self (m k : ℕ) : m.choose k ≤ m ^ k := by
  have h1 : m.choose k ≤ m.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  exact le_trans h1 (Nat.descFactorial_le_pow m k)

/-- **따름정리 16.2 (`Ω(n)^k` 다항로그 높이 상계)**:
`∀ p, |c p| ≤ W`이면 모든 `n ≥ 1`, `k ∈ ℕ`에 대해
`|hsJet (fun p => C (c p)) k n| ≤ n * (omegaTotal n)^k * W^k`. -/
theorem abs_hsJet_const_le_pow {c : ℕ → ℤ} {W : ℕ} (hc : ∀ p, |c p| ≤ (W : ℤ))
    {n : ℕ} (hn : 0 < n) (k : ℕ) :
    |hsJet (fun p => Polynomial.C (c p)) k n| ≤
      (n : ℤ) * ((omegaTotal n : ℤ) ^ k) * (W : ℤ) ^ k := by
  have h1 := abs_hsJet_const_le hc hn k
  have hch : ((omegaTotal n).choose k : ℤ) ≤ (omegaTotal n : ℤ) ^ k := by
    exact_mod_cast choose_le_pow_self (omegaTotal n) k
  have hstep : (n : ℤ) * ((omegaTotal n).choose k : ℤ) * (W : ℤ) ^ k ≤
      (n : ℤ) * ((omegaTotal n : ℤ) ^ k) * (W : ℤ) ^ k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg n)) (by positivity)
  exact le_trans h1 hstep

/-! ## 2. `k`-차 Hasse–Schmidt 충돌 비율 상계 및 다항로그-abc 승격 정리 -/

/-- **정리 16.3 (`W`-유계 `k`-차 Hasse–Schmidt 비공선 충돌의 다항로그 상계)**:
`W`-유계 상수 제트 `c₁, c₂`가 서로소 `a + b = c`에서 `k`-차 비공선 충돌을 일으키면
`c ≤ 4 * W^k * Ω(ab)^k * rad(abc)^k`! -/
theorem hsJet_const_collision_ratio_bound {k W a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a.Coprime b) (habc : a + b = c)
    {c₁ c₂ : ℕ → ℤ} (hc₁ : ∀ p, |c₁ p| ≤ (W : ℤ)) (hc₂ : ∀ p, |c₂ p| ≤ (W : ℤ))
    (hcoll : (defectK k c : ℤ) ∣
      (hsJet (fun p => Polynomial.C (c₁ p)) k a + hsJet (fun p => Polynomial.C (c₁ p)) k b) -
      (hsJet (fun p => Polynomial.C (c₂ p)) k a + hsJet (fun p => Polynomial.C (c₂ p)) k b))
    (hnc : (a : ℤ) * (hsJet (fun p => Polynomial.C (c₁ p)) k b - hsJet (fun p => Polynomial.C (c₂ p)) k b) ≠
      (b : ℤ) * (hsJet (fun p => Polynomial.C (c₁ p)) k a - hsJet (fun p => Polynomial.C (c₂ p)) k a)) :
    (c : ℝ) ≤ (4 * ((W : ℝ) ^ k)) * ((omegaTotal (a * b) : ℝ) ^ k) * ((rad (a * b * c) : ℝ) ^ k) := by
  set w₁ := fun p => Polynomial.C (c₁ p)
  set w₂ := fun p => Polynomial.C (c₂ p)
  have hcol := hsJet_collision_bound ha hb hc hab habc hcoll hnc
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hrad_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) ^ k :=
    pow_pos (by exact_mod_cast rad_pos (a * b * c)) k
  -- |dx| ≤ 2 * a * Ω(a)^k * W^k, |dy| ≤ 2 * b * Ω(b)^k * W^k
  have hdx : |((hsJet w₁ k a - hsJet w₂ k a : ℤ) : ℝ)| ≤
      2 * (a : ℝ) * ((omegaTotal a : ℝ) ^ k) * ((W : ℝ) ^ k) := by
    have h1 : |hsJet w₁ k a| ≤ (a : ℤ) * ((omegaTotal a : ℤ) ^ k) * (W : ℤ) ^ k :=
      abs_hsJet_const_le_pow hc₁ ha k
    have h2 : |hsJet w₂ k a| ≤ (a : ℤ) * ((omegaTotal a : ℤ) ^ k) * (W : ℤ) ^ k :=
      abs_hsJet_const_le_pow hc₂ ha k
    have htri : |hsJet w₁ k a - hsJet w₂ k a| ≤ |hsJet w₁ k a| + |hsJet w₂ k a| :=
      abs_sub _ _
    have hZ : |hsJet w₁ k a - hsJet w₂ k a| ≤ 2 * (a : ℤ) * ((omegaTotal a : ℤ) ^ k) * (W : ℤ) ^ k := by
      linarith
    exact_mod_cast hZ
  have hdy : |((hsJet w₁ k b - hsJet w₂ k b : ℤ) : ℝ)| ≤
      2 * (b : ℝ) * ((omegaTotal b : ℝ) ^ k) * ((W : ℝ) ^ k) := by
    have h1 : |hsJet w₁ k b| ≤ (b : ℤ) * ((omegaTotal b : ℤ) ^ k) * (W : ℤ) ^ k :=
      abs_hsJet_const_le_pow hc₁ hb k
    have h2 : |hsJet w₂ k b| ≤ (b : ℤ) * ((omegaTotal b : ℤ) ^ k) * (W : ℤ) ^ k :=
      abs_hsJet_const_le_pow hc₂ hb k
    have htri : |hsJet w₁ k b - hsJet w₂ k b| ≤ |hsJet w₁ k b| + |hsJet w₂ k b| :=
      abs_sub _ _
    have hZ : |hsJet w₁ k b - hsJet w₂ k b| ≤ 2 * (b : ℤ) * ((omegaTotal b : ℤ) ^ k) * (W : ℤ) ^ k := by
      linarith
    exact_mod_cast hZ
  have hom_eq : omegaTotal (a * b) = omegaTotal a + omegaTotal b :=
    omegaTotal_mul_of_coprime ha hb hab
  have hom_a : (omegaTotal a : ℝ) ^ k ≤ (omegaTotal (a * b) : ℝ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_left (show omegaTotal a ≤ omegaTotal (a * b) by omega) k
  have hom_b : (omegaTotal b : ℝ) ^ k ≤ (omegaTotal (a * b) : ℝ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_left (show omegaTotal b ≤ omegaTotal (a * b) by omega) k
  have hslope_le :
      |((hsJet w₁ k b - hsJet w₂ k b : ℤ) : ℝ) / (b : ℝ) -
        ((hsJet w₁ k a - hsJet w₂ k a : ℤ) : ℝ) / (a : ℝ)| ≤
      4 * ((W : ℝ) ^ k) * ((omegaTotal (a * b) : ℝ) ^ k) := by
    have h1 : |((hsJet w₁ k b - hsJet w₂ k b : ℤ) : ℝ) / (b : ℝ) -
        ((hsJet w₁ k a - hsJet w₂ k a : ℤ) : ℝ) / (a : ℝ)| ≤
        |((hsJet w₁ k b - hsJet w₂ k b : ℤ) : ℝ) / (b : ℝ)| +
        |((hsJet w₁ k a - hsJet w₂ k a : ℤ) : ℝ) / (a : ℝ)| := abs_sub _ _
    have h2 : |((hsJet w₁ k b - hsJet w₂ k b : ℤ) : ℝ) / (b : ℝ)| ≤
        2 * ((omegaTotal (a * b) : ℝ) ^ k) * ((W : ℝ) ^ k) := by
      rw [abs_div, abs_of_pos hbR, div_le_iff₀ hbR]
      calc
        |((hsJet w₁ k b - hsJet w₂ k b : ℤ) : ℝ)|
            ≤ 2 * (b : ℝ) * ((omegaTotal b : ℝ) ^ k) * ((W : ℝ) ^ k) := hdy
        _ ≤ 2 * (b : ℝ) * ((omegaTotal (a * b) : ℝ) ^ k) * ((W : ℝ) ^ k) := by gcongr
        _ = 2 * ((omegaTotal (a * b) : ℝ) ^ k) * ((W : ℝ) ^ k) * (b : ℝ) := by ring
    have h3 : |((hsJet w₁ k a - hsJet w₂ k a : ℤ) : ℝ) / (a : ℝ)| ≤
        2 * ((omegaTotal (a * b) : ℝ) ^ k) * ((W : ℝ) ^ k) := by
      rw [abs_div, abs_of_pos haR, div_le_iff₀ haR]
      calc
        |((hsJet w₁ k a - hsJet w₂ k a : ℤ) : ℝ)|
            ≤ 2 * (a : ℝ) * ((omegaTotal a : ℝ) ^ k) * ((W : ℝ) ^ k) := hdx
        _ ≤ 2 * (a : ℝ) * ((omegaTotal (a * b) : ℝ) ^ k) * ((W : ℝ) ^ k) := by gcongr
        _ = 2 * ((omegaTotal (a * b) : ℝ) ^ k) * ((W : ℝ) ^ k) * (a : ℝ) := by ring
    linarith
  have hdiv : (c : ℝ) / ((rad (a * b * c) : ℝ) ^ k) ≤
      4 * ((W : ℝ) ^ k) * ((omegaTotal (a * b) : ℝ) ^ k) :=
    le_trans hcol hslope_le
  exact (div_le_iff₀ hrad_pos).mp hdiv

/-- **정리 16.4 (전 차수 `k` 다항로그-abc 승격 정리 — 100% 초등 조합론 증명)**:
임의의 `k ≥ 1`, `C > 0`, `ε > 0`에 대해 명시적 상수 `K > 0`이 존재하여,
`c ≤ C * Ω(ab)^k * rad(abc)^k`를 만족하는 모든 양의 정수 `a + b = c`가
`c < K * rad(abc)^(k + ε)`를 만족한다! -/
theorem polylog_bound_implies_abc_order_k {k : ℕ} (hk : 1 ≤ k) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
      (c : ℝ) ≤ C * ((omegaTotal (a * b) : ℝ) ^ k) * ((rad (a * b * c) : ℝ) ^ k) →
      (c : ℝ) < K * ((rad (a * b * c) : ℝ) ^ ((k : ℝ) + ε)) := by
  -- m ≥ 3 을 2 * k / (m - 2) < ε 이 되도록 선택!
  rcases exists_nat_gt ((2 * (k : ℝ)) / ε) with ⟨N, hN⟩
  set m : ℕ := N + 3
  have hm_ge3 : 3 ≤ m := by omega
  have hm_sub_pos : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by
    have : 1 ≤ m - 2 := by omega
    exact_mod_cast this
  have hexp_lt : ((k * m : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ) < (k : ℝ) + ε := by
    have hNm : (N : ℝ) < ((m - 2 : ℕ) : ℝ) := by
      have : N < m - 2 := by omega
      exact_mod_cast this
    have hgt : (2 * (k : ℝ)) / ε < ((m - 2 : ℕ) : ℝ) := lt_trans hN hNm
    have h2k : (2 * (k : ℝ)) < ((m - 2 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    rw [div_lt_iff₀ hm_sub_pos]
    have hm_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num
    push_cast
    rw [hm_cast] at h2k ⊢
    linarith
  set M : ℝ := C ^ m * (((2 * (k * m)) ^ (k * m) : ℕ) : ℝ)
  have hM_pos : 0 < M := by
    dsimp [M]
    have hkm_pos : 0 < 2 * (k * m) := by nlinarith
    positivity
  set K : ℝ := M ^ (1 / ((m - 2 : ℕ) : ℝ)) + 1
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro a b c ha hb habc hbound
  have hc : 0 < c := by omega
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hrad_pos : 0 < rad (a * b * c) := rad_pos (a * b * c)
  have hrad_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast hrad_pos
  have hradR : (0 : ℝ) < (rad (a * b * c) : ℝ) := by linarith
  -- Step 1: 양변 m 제곱
  have hpow_m : (c : ℝ) ^ m ≤
      C ^ m * ((omegaTotal (a * b) : ℝ) ^ (k * m)) * ((rad (a * b * c) : ℝ) ^ (k * m)) := by
    have h := pow_le_pow_left₀ hcR.le hbound m
    simpa [mul_pow, ← pow_mul] using h
  -- Step 2: Ω(ab)^(k*m) ≤ (2*k*m)^(k*m) * 2^Ω(ab) ≤ (2*k*m)^(k*m) * (a*b) ≤ (2*k*m)^(k*m) * c^2
  have hom_pow : ((omegaTotal (a * b) : ℝ) ^ (k * m)) ≤
      (((2 * (k * m)) ^ (k * m) : ℕ) : ℝ) * (c : ℝ) ^ 2 := by
    have hnat1 : omegaTotal (a * b) ^ (k * m) ≤ (2 * (k * m)) ^ (k * m) * 2 ^ omegaTotal (a * b) :=
      nat_pow_le_const_mul_two_pow (omegaTotal (a * b)) (k * m)
    have hnat2 : 2 ^ omegaTotal (a * b) ≤ a * b := two_pow_omegaTotal_le (Nat.mul_pos ha hb)
    have hnat3 : a * b ≤ c ^ 2 := by
      have ha_le : a ≤ c := by omega
      have hb_le : b ≤ c := by omega
      simpa [sq] using Nat.mul_le_mul ha_le hb_le
    have hnat : omegaTotal (a * b) ^ (k * m) ≤ (2 * (k * m)) ^ (k * m) * c ^ 2 :=
      le_trans hnat1 (Nat.mul_le_mul_left _ (le_trans hnat2 hnat3))
    exact_mod_cast hnat
  -- Step 3: c^2 약분 ⇒ c^(m - 2) ≤ M * rad(abc)^(k * m)
  have hc_pow_le : (c : ℝ) ^ (m - 2) ≤ M * (rad (a * b * c) : ℝ) ^ (k * m) := by
    have hsplit : (c : ℝ) ^ m = (c : ℝ) ^ (m - 2) * (c : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1
    have hcomb : (c : ℝ) ^ (m - 2) * (c : ℝ) ^ 2 ≤
        M * (rad (a * b * c) : ℝ) ^ (k * m) * (c : ℝ) ^ 2 := by
      rw [← hsplit]
      calc
        (c : ℝ) ^ m ≤ C ^ m * ((omegaTotal (a * b) : ℝ) ^ (k * m)) * ((rad (a * b * c) : ℝ) ^ (k * m)) := hpow_m
        _ ≤ C ^ m * ((((2 * (k * m)) ^ (k * m) : ℕ) : ℝ) * (c : ℝ) ^ 2) * ((rad (a * b * c) : ℝ) ^ (k * m)) := by
              gcongr
        _ = M * (rad (a * b * c) : ℝ) ^ (k * m) * (c : ℝ) ^ 2 := by dsimp [M]; ring
    exact le_of_mul_le_mul_right hcomb (pow_pos hcR 2)
  -- Step 4: 양변 1 / (m - 2) 제곱
  have hc_le : (c : ℝ) ≤ M ^ (1 / ((m - 2 : ℕ) : ℝ)) *
      (rad (a * b * c) : ℝ) ^ (((k * m : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)) := by
    have hrpow := Real.rpow_le_rpow (pow_nonneg hcR.le (m - 2)) hc_pow_le
      (show (0 : ℝ) ≤ 1 / ((m - 2 : ℕ) : ℝ) by positivity)
    have hlhs : ((c : ℝ) ^ (m - 2)) ^ (1 / ((m - 2 : ℕ) : ℝ)) = (c : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcR.le, mul_one_div_cancel hm_sub_pos.ne', Real.rpow_one]
    have hrhs : (M * (rad (a * b * c) : ℝ) ^ (k * m)) ^ (1 / ((m - 2 : ℕ) : ℝ)) =
        M ^ (1 / ((m - 2 : ℕ) : ℝ)) *
          (rad (a * b * c) : ℝ) ^ (((k * m : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)) := by
      rw [Real.mul_rpow hM_pos.le (pow_nonneg hradR.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul hradR.le, mul_one_div]
    rwa [hlhs, hrhs] at hrpow
  -- Step 5: rad(abc) ≥ 1 이므로 지수를 k + ε 로 올리고 K = M^(1/(m-2)) + 1 로 엄밀 부등식!
  have hrad_exp_le : (rad (a * b * c) : ℝ) ^ (((k * m : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)) ≤
      (rad (a * b * c) : ℝ) ^ ((k : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hrad_ge1 hexp_lt.le
  have hrad_pow_pos : 0 < (rad (a * b * c) : ℝ) ^ ((k : ℝ) + ε) :=
    Real.rpow_pos_of_pos hradR _
  calc
    (c : ℝ) ≤ M ^ (1 / ((m - 2 : ℕ) : ℝ)) *
          (rad (a * b * c) : ℝ) ^ (((k * m : ℕ) : ℝ) / ((m - 2 : ℕ) : ℝ)) := hc_le
    _ ≤ M ^ (1 / ((m - 2 : ℕ) : ℝ)) * (rad (a * b * c) : ℝ) ^ ((k : ℝ) + ε) :=
          mul_le_mul_of_nonneg_left hrad_exp_le (Real.rpow_nonneg hM_pos.le _)
    _ < (M ^ (1 / ((m - 2 : ℕ) : ℝ)) + 1) * (rad (a * b * c) : ℝ) ^ ((k : ℝ) + ε) := by
          nlinarith

/-! ## 3. 전 차수 `k` 및 `k = 2` Hasse–Schmidt 충돌족 부분 abc 정리 -/

/-- **정리 16.5 (전 차수 `k` Hasse–Schmidt 비공선 충돌족 부분 abc 정리)**:
임의의 차수 `k ≥ 1`, 가중치 상계 `W ≥ 1`, 임의의 `ε > 0`에 대해 명시적 상수 `K > 0`이 존재하여,
`W`-유계 `k`-차 Hasse–Schmidt 비공선 충돌을 갖는 모든 서로소 양의 삼중쌍 `a + b = c`가
`c < K * rad(abc)^(k + ε)`를 만족한다! -/
theorem abc_order_k_for_hsJet_collision_family {k W : ℕ} (hk : 1 ≤ k) (hW : 1 ≤ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (∃ c₁ c₂ : ℕ → ℤ, (∀ p, |c₁ p| ≤ (W : ℤ)) ∧ (∀ p, |c₂ p| ≤ (W : ℤ)) ∧
        ((defectK k c : ℤ) ∣
          (hsJet (fun p => Polynomial.C (c₁ p)) k a + hsJet (fun p => Polynomial.C (c₁ p)) k b) -
          (hsJet (fun p => Polynomial.C (c₂ p)) k a + hsJet (fun p => Polynomial.C (c₂ p)) k b)) ∧
        (a : ℤ) * (hsJet (fun p => Polynomial.C (c₁ p)) k b - hsJet (fun p => Polynomial.C (c₂ p)) k b) ≠
          (b : ℤ) * (hsJet (fun p => Polynomial.C (c₁ p)) k a - hsJet (fun p => Polynomial.C (c₂ p)) k a)) →
      (c : ℝ) < K * ((rad (a * b * c) : ℝ) ^ ((k : ℝ) + ε)) := by
  have hC : (0 : ℝ) < 4 * ((W : ℝ) ^ k) := by
    have hW1 : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
    positivity
  rcases polylog_bound_implies_abc_order_k hk hC hε with ⟨K, hK_pos, hK⟩
  refine ⟨K, hK_pos, ?_⟩
  intro a b c ha hb hab habc ⟨c₁, c₂, hc₁, hc₂, hcoll, hnc⟩
  have hc_pos : 0 < c := by omega
  have hbound := hsJet_const_collision_ratio_bound ha hb hc_pos hab habc hc₁ hc₂ hcoll hnc
  exact hK a b c ha hb habc hbound

/-- **따름정리 16.6 (2차 Hasse–Schmidt 충돌족의 `q ≤ 2` 전-`ε` abc 정리)**:
1차 단사 장벽을 돌파하는 2차 Hasse–Schmidt 제트 비공선 충돌족(Reyssat 삼중쌍 포함) 전체에 대해,
임의의 `ε > 0`마다 명시적 `K > 0`이 존재하여 `c < K * rad(abc)^(2 + ε)`가 성립한다! -/
theorem abc_q2_for_order2_hsJet_family {W : ℕ} (hW : 1 ≤ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (∃ c₁ c₂ : ℕ → ℤ, (∀ p, |c₁ p| ≤ (W : ℤ)) ∧ (∀ p, |c₂ p| ≤ (W : ℤ)) ∧
        ((defectK 2 c : ℤ) ∣
          (hsJet (fun p => Polynomial.C (c₁ p)) 2 a + hsJet (fun p => Polynomial.C (c₁ p)) 2 b) -
          (hsJet (fun p => Polynomial.C (c₂ p)) 2 a + hsJet (fun p => Polynomial.C (c₂ p)) 2 b)) ∧
        (a : ℤ) * (hsJet (fun p => Polynomial.C (c₁ p)) 2 b - hsJet (fun p => Polynomial.C (c₂ p)) 2 b) ≠
          (b : ℤ) * (hsJet (fun p => Polynomial.C (c₁ p)) 2 a - hsJet (fun p => Polynomial.C (c₂ p)) 2 a)) →
      (c : ℝ) < K * ((rad (a * b * c) : ℝ) ^ ((2 : ℝ) + ε)) := by
  simpa using abc_order_k_for_hsJet_collision_family (k := 2) (by omega) hW hε

end AbcResearch
