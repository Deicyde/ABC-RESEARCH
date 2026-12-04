import Mathlib

/-!
# 모듈 13: 전 차수 `r ∈ ℕ` 초기하 파데 사다리 (`AllDegreePade.lean`)

`PadeRepulsion.lean`(1차)과 `PadeDegree2.lean`(2차)의 유한 차수 천장을 완전히 뚫고,
**모든 차수 `r ∈ ℕ`과 모든 유리 지수 `α = 1 / n` (`n ≥ 2`)에 대해 동시에 작동하는**
초기하 파데 엔진을 미적분 없이 순수 대수로 완전 형식화한다.

## 핵심 구조
1. **3항 점화식 파데 다항식 (`padeP`, `padeQ`)**:
   * `P_0 = 1`, `P_1 = 1 - ((1 + α)/2) X`
   * `Q_0 = 1`, `Q_1 = 1 - ((1 - α)/2) X`
   * `P_{r+1} = (1 - X/2) P_r - ((r^2 - α^2)/(4(2r-1)(2r+1))) X^2 P_{r-1}`
2. **명시적 이항 파데 다항식 (`padeHatP`, `padeHatQ`)**:
   * `P̂_r(X) = ∑_{j=0}^{r} C(2r - j, r) * genBinom (r + α) j * (-X)^j`
   * `Q̂_r(X) = ∑_{j=0}^{r} C(2r - j, r) * genBinom (r - α) j * (-X)^j`

## 주요 정리 (모두 `sorry` 없이 증명)
1. `pade_wronskian_all_deg` :
   모든 `r ∈ ℕ`에 대해 `padeP α r * padeQ α (r + 1) - padeP α (r + 1) * padeQ α r = C (padeKappa α r) * X ^ (2 * r + 1)`.
2. `padeKappa_pos` & `pade_all_deg_not_both_zero` :
   `0 < α < 1`이면 모든 `r ∈ ℕ`에서 `padeKappa α r > 0`이며, 임의의 `z ≠ 0`, `t ∈ ℚ`에 대해
   `P_r(z) - t * Q_r(z)`와 `P_{r+1}(z) - t * Q_{r+1}(z)`가 **동시에 0이 될 수 없다**!
3. `factorial_dvd_pow_mul_arithProg` :
   모든 `n ≥ 1`, `j ∈ ℕ`, `m ∈ ℤ`에 대해 `(j! : ℤ) ∣ n^j * ∏_{i < j} (m - i * n)`
   (르장드르 공식 + 소수 `p ∤ n` 합동역원 증명).
4. `pow_n_mul_genBinom_isInt` & `padeHat_int_scaled` :
   `α = 1/n`일 때 **모든 차수 `r ∈ ℕ`에서 `n^(2r) * P̂_r(X)`와 `n^(2r) * Q̂_r(X)`의 모든 계수가
   정확히 정수(`ℤ`)**이다 (계승이 아닌 지수적 분모 `n^(2r)`!).
5. `padeHat_recurrence` :
   명시적 이항 다항식 `P̂_r`, `Q̂_r`이 정확한 3항 점화식
   `r * (r + 1) * A_{r+1} = r * (2r + 1) * (2 - X) * A_r - (r^2 - β^2) * X^2 * A_{r-1}`
   을 만족함을 모든 차수 `r ≥ 1`과 모든 계수 `k`에서 증명!
6. `padeHat_wronskian_all_deg` & `padeHat_not_both_zero` :
   따라서 정수화 가능한 명시적 다항식 `P̂_r`, `Q̂_r` 자체도 모든 `r ∈ ℕ`에서
   비소멸 론스키안 `P̂_r * Q̂_{r+1} - P̂_{r+1} * Q̂_r = C (padeHatKappa α r) * X ^ (2*r + 1)`을 갖는다!
-/

open Nat Finset Polynomial

namespace AbcResearch

/-! ## 1. 3항 점화식 파데 다항식과 전 차수 론스키안 비소멸 -/

/-- 3항 점화식 계수 `c_r(α) = (r^2 - α^2) / (4 * (2r - 1) * (2r + 1))`. -/
def padeRecCoeff (α : ℚ) (r : ℕ) : ℚ :=
  ((r : ℚ) ^ 2 - α ^ 2) / (4 * (2 * (r : ℚ) - 1) * (2 * (r : ℚ) + 1))

/-- 전 차수 파데 다항식 `P_r(α; X) ∈ ℚ[X]`. -/
noncomputable def padeP (α : ℚ) : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => 1 - Polynomial.C ((1 + α) / 2) * Polynomial.X
  | r + 2 =>
      (1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) * padeP α (r + 1) -
      Polynomial.C (padeRecCoeff α (r + 1)) * Polynomial.X ^ 2 * padeP α r

/-- 전 차수 파데 다항식 `Q_r(α; X) ∈ ℚ[X]`. -/
noncomputable def padeQ (α : ℚ) : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => 1 - Polynomial.C ((1 - α) / 2) * Polynomial.X
  | r + 2 =>
      (1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) * padeQ α (r + 1) -
      Polynomial.C (padeRecCoeff α (r + 1)) * Polynomial.X ^ 2 * padeQ α r

/-- 론스키안 선행계수 `κ_r(α)`. -/
def padeKappa (α : ℚ) : ℕ → ℚ
  | 0 => α
  | r + 1 => padeRecCoeff α (r + 1) * padeKappa α r

lemma padeRecCoeff_pos {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    0 < padeRecCoeff α (r + 1) := by
  unfold padeRecCoeff
  have hr1 : (1 : ℚ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
  have hnum : 0 < ((r + 1 : ℕ) : ℚ) ^ 2 - α ^ 2 := by nlinarith
  have hden : 0 < 4 * (2 * ((r + 1 : ℕ) : ℚ) - 1) * (2 * ((r + 1 : ℕ) : ℚ) + 1) := by nlinarith
  exact div_pos hnum hden

/-- **정리 13.1A**: `0 < α < 1`이면 모든 차수 `r ∈ ℕ`에서 `κ_r(α) > 0`. -/
theorem padeKappa_pos {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ) :
    0 < padeKappa α r := by
  induction r with
  | zero => exact hα0
  | succ k ih =>
    unfold padeKappa
    exact mul_pos (padeRecCoeff_pos hα0 hα1 k) ih

/-- **정리 13.1B (전 차수 `r ∈ ℕ` 파데 론스키안 정확 항등식)**:
모든 `α ∈ ℚ`과 모든 `r ∈ ℕ`에 대해
`P_r * Q_{r+1} - P_{r+1} * Q_r = C (κ_r(α)) * X ^ (2*r + 1)`. -/
theorem pade_wronskian_all_deg (α : ℚ) (r : ℕ) :
    padeP α r * padeQ α (r + 1) - padeP α (r + 1) * padeQ α r =
      Polynomial.C (padeKappa α r) * Polynomial.X ^ (2 * r + 1) := by
  induction r with
  | zero =>
    simp only [padeP, padeQ, padeKappa, mul_zero, zero_add, pow_one, one_mul, mul_one]
    have hsub : (1 - Polynomial.C ((1 - α) / 2) * Polynomial.X) -
        (1 - Polynomial.C ((1 + α) / 2) * Polynomial.X) =
        Polynomial.C ((1 + α) / 2 - (1 - α) / 2) * Polynomial.X := by
      rw [map_sub]; ring
    rw [hsub]
    congr 2
    ring
  | succ k ih =>
    change padeP α (k + 1) * ((1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) * padeQ α (k + 1) -
        Polynomial.C (padeRecCoeff α (k + 1)) * Polynomial.X ^ 2 * padeQ α k) -
      ((1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) * padeP α (k + 1) -
        Polynomial.C (padeRecCoeff α (k + 1)) * Polynomial.X ^ 2 * padeP α k) * padeQ α (k + 1) =
      Polynomial.C (padeRecCoeff α (k + 1) * padeKappa α k) * Polynomial.X ^ (2 * (k + 1) + 1)
    have hstep : padeP α (k + 1) * ((1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) * padeQ α (k + 1) -
        Polynomial.C (padeRecCoeff α (k + 1)) * Polynomial.X ^ 2 * padeQ α k) -
      ((1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) * padeP α (k + 1) -
        Polynomial.C (padeRecCoeff α (k + 1)) * Polynomial.X ^ 2 * padeP α k) * padeQ α (k + 1) =
      Polynomial.C (padeRecCoeff α (k + 1)) * Polynomial.X ^ 2 *
        (padeP α k * padeQ α (k + 1) - padeP α (k + 1) * padeQ α k) := by ring
    rw [hstep, ih, map_mul]
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hexp, pow_add]
    ring

/-- **정리 13.2 (전 차수 `r ∈ ℕ` 파데 동시 소멸 불가 정리)**:
`0 < α < 1`, `z ≠ 0`, `t ∈ ℚ`에 대해, 임의의 차수 `r ∈ ℕ`에서
`P_r(z) - t * Q_r(z)`와 `P_{r+1}(z) - t * Q_{r+1}(z)` 중 적어도 하나는 반드시 0이 아니다! -/
theorem pade_all_deg_not_both_zero {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    (r : ℕ) {z t : ℚ} (hz : z ≠ 0) :
    (padeP α r).eval z - t * (padeQ α r).eval z ≠ 0 ∨
    (padeP α (r + 1)).eval z - t * (padeQ α (r + 1)).eval z ≠ 0 := by
  by_contra h
  push_neg at h
  rcases h with ⟨h1, h2⟩
  have h1' : (padeP α r).eval z = t * (padeQ α r).eval z := sub_eq_zero.mp h1
  have h2' : (padeP α (r + 1)).eval z = t * (padeQ α (r + 1)).eval z := sub_eq_zero.mp h2
  have hev := congrArg (Polynomial.eval z) (pade_wronskian_all_deg α r)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hev
  rw [h1', h2'] at hev
  have hzero : padeKappa α r * z ^ (2 * r + 1) = 0 := by linarith
  have hne : padeKappa α r * z ^ (2 * r + 1) ≠ 0 :=
    mul_ne_zero (padeKappa_pos hα0 hα1 r).ne' (pow_ne_zero _ hz)
  exact hne hzero

/-! ## 2. 지수적 분모 `n^(2r)` 정수화 정리 (`factorial_dvd_pow_mul_arithProg`) -/

/-- `n ≥ 1`, `j ∈ ℕ`, `m ∈ ℤ`에 대해 `(j! : ℤ) ∣ n^j * ∏_{i < j} (m - i * n)`. -/
theorem factorial_dvd_pow_mul_arithProg {n : ℕ} (hn : 0 < n) (j : ℕ) (m : ℤ) :
    ((j.factorial : ℕ) : ℤ) ∣ (n : ℤ) ^ j * ∏ i ∈ Finset.range j, (m - (i : ℤ) * (n : ℤ)) := by
  -- 각 소수 p ∣ j! 에 대해 p ^ v_p(j!) 가 우변을 나눔을 보이면 충분하다!
  set RHS : ℤ := (n : ℤ) ^ j * ∏ i ∈ Finset.range j, (m - (i : ℤ) * (n : ℤ))
  have hfac_ne : j.factorial ≠ 0 := Nat.factorial_ne_zero j
  suffices hprime : ∀ p ∈ j.factorial.primeFactors,
      ((p ^ j.factorial.factorization p : ℕ) : ℤ) ∣ RHS by
    have hprod_eq : j.factorial = ∏ p ∈ j.factorial.primeFactors, p ^ j.factorial.factorization p :=
      Nat.prod_primeFactors_pow_factorization hfac_ne
    rw [hprod_eq]
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ j.factorial.primeFactors) →
        ((∏ p ∈ s, p ^ j.factorial.factorization p : ℕ) : ℤ) ∣ RHS := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p t hp ih =>
        rw [Finset.prod_insert hp, Nat.cast_mul]
        have hp_mem := hs p (Finset.mem_insert_self p t)
        have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
        have hcop_nat : (p ^ j.factorial.factorization p).Coprime
            (∏ q ∈ t, q ^ j.factorial.factorization q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hq_mem := hs q (Finset.mem_insert_of_mem hq)
          have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
          have hne : p ≠ q := fun h => hp (h ▸ hq)
          exact ((Nat.coprime_primes hp_prime hq_prime).mpr hne).pow _ _
        exact hcop_nat.isCoprime.mul_dvd (hprime p hp_mem) (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))
    exact hgen j.factorial.primeFactors (fun _ h => h)
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  set e := j.factorial.factorization p
  by_cases hpn : p ∣ n
  · -- Case 1: p ∣ n ⇒ 르장드르 공식으로 e ≤ j 이므로 p^e ∣ p^j ∣ n^j ∣ RHS!
    have he_le_j : e ≤ j := by
      have hleg := hpp.sub_one_mul_multiplicity_factorial (n := j)
      have hfac_eq : e = multiplicity p j.factorial := Nat.factorization_def j.factorial hpp
      have hp1 : 1 ≤ p - 1 := by have := hpp.two_le; omega
      have hmul : 1 * e ≤ (p - 1) * e := Nat.mul_le_mul_right e hp1
      rw [hfac_eq] at hmul
      omega
    have hpe_dvd_nj : p ^ e ∣ n ^ j :=
      (Nat.pow_dvd_pow p he_le_j).trans (pow_dvd_pow_of_dvd hpn j)
    dsimp [RHS]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hpe_dvd_nj) _
  · -- Case 2: p ∤ n ⇒ gcd(n, p^e) = 1 이므로 n * u ≡ m (mod p^e) 인 u ≥ j 선택!
    have hcop : n.Coprime (p ^ e) := (hpp.coprime_iff_not_dvd.mpr hpn).symm.pow_right e
    rcases hcop.isCoprime with ⟨a₀, b₀, hab⟩
    -- a₀ * n + b₀ * p^e = 1 ⇒ (a₀ * m) * n ≡ m (mod p^e). 충분히 큰 자연수 u ≥ j 로 올림!
    have hpe_pos : 0 < p ^ e := pow_pos hpp.pos e
    set r₀ : ℤ := (a₀ * m) % ((p ^ e : ℕ) : ℤ)
    have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg _ (by positivity)
    set u : ℕ := r₀.toNat + j * p ^ e
    have hu_ge : j ≤ u := by
      have : j * 1 ≤ j * p ^ e := Nat.mul_le_mul_left j hpe_pos
      omega
    have hu_mod : ((p ^ e : ℕ) : ℤ) ∣ m - (u : ℤ) * (n : ℤ) := by
      have hr₀_eq : (r₀.toNat : ℤ) = r₀ := Int.toNat_of_nonneg hr₀_nn
      have hdiv_r : ((p ^ e : ℕ) : ℤ) ∣ (a₀ * m) - r₀ := by
        dsimp [r₀]
        refine ⟨(a₀ * m) / ((p ^ e : ℕ) : ℤ), ?_⟩
        have h := Int.mul_ediv_add_emod (a₀ * m) ((p ^ e : ℕ) : ℤ)
        push_cast at h ⊢
        linarith
      have hu_sub : (a₀ * m) - (u : ℤ) = ((a₀ * m) - r₀) - (j : ℤ) * ((p ^ e : ℕ) : ℤ) := by
        dsimp [u]
        push_cast
        rw [hr₀_eq]
        ring
      have hpe_dvd_u : ((p ^ e : ℕ) : ℤ) ∣ (a₀ * m) - (u : ℤ) := by
        rw [hu_sub]
        exact dvd_sub hdiv_r (dvd_mul_left _ _)
      have hrew : m - (u : ℤ) * (n : ℤ) =
          ((a₀ * m) - (u : ℤ)) * (n : ℤ) + (b₀ * m) * ((p ^ e : ℕ) : ℤ) := by
        linear_combination m * hab.symm
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_left hpe_dvd_u _) (dvd_mul_left _ _)
    -- 이제 ∏ (m - i * n) ≡ ∏ ((u - i) * n) = n^j * (u.descFactorial j) (mod p^e)
    have hprod_cong : ((p ^ e : ℕ) : ℤ) ∣
        (∏ i ∈ Finset.range j, (m - (i : ℤ) * (n : ℤ))) -
        (∏ i ∈ Finset.range j, (((u - i : ℕ) : ℤ) * (n : ℤ))) := by
      -- 유한곱 합동: 각 항에서 p^e ∣ (f i - g i) 이면 p^e ∣ (∏ f - ∏ g)
      have hterm : ∀ i ∈ Finset.range j,
          ((p ^ e : ℕ) : ℤ) ∣ (m - (i : ℤ) * (n : ℤ)) - (((u - i : ℕ) : ℤ) * (n : ℤ)) := by
        intro i hi
        have hij : i < j := Finset.mem_range.mp hi
        have hiu : i ≤ u := le_trans hij.le hu_ge
        have hsub_cast : ((u - i : ℕ) : ℤ) = (u : ℤ) - (i : ℤ) := Int.ofNat_sub hiu
        rw [hsub_cast]
        have hrew : (m - (i : ℤ) * (n : ℤ)) - ((u : ℤ) - (i : ℤ)) * (n : ℤ) =
            m - (u : ℤ) * (n : ℤ) := by ring
        rw [hrew]
        exact hu_mod
      have hprod_sub : ∀ s : Finset ℕ, ∀ f g : ℕ → ℤ,
          (∀ i ∈ s, ((p ^ e : ℕ) : ℤ) ∣ f i - g i) →
          ((p ^ e : ℕ) : ℤ) ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) := by
        intro s f g hfg
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.prod_insert hat]
          have hrew : f a * (∏ i ∈ t, f i) - g a * (∏ i ∈ t, g i) =
              (f a - g a) * (∏ i ∈ t, f i) + g a * ((∏ i ∈ t, f i) - (∏ i ∈ t, g i)) := by ring
          rw [hrew]
          exact dvd_add (dvd_mul_of_dvd_left (hfg a (Finset.mem_insert_self a t)) _)
            (dvd_mul_of_dvd_right (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi)) _)
      exact hprod_sub (Finset.range j) _ _ hterm
    have hdesc_eq : (∏ i ∈ Finset.range j, (((u - i : ℕ) : ℤ) * (n : ℤ))) =
        ((u.descFactorial j : ℕ) : ℤ) * (n : ℤ) ^ j := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      have hnat : ∀ t : ℕ, ∏ i ∈ Finset.range t, (u - i) = u.descFactorial t := by
        intro t
        induction t with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, Nat.descFactorial_succ, ih, mul_comm]
      exact_mod_cast hnat j
    have hpe_dvd_desc : ((p ^ e : ℕ) : ℤ) ∣ ((u.descFactorial j : ℕ) : ℤ) := by
      have h1 : p ^ e ∣ j.factorial := Nat.ordProj_dvd j.factorial p
      have h2 : j.factorial ∣ u.descFactorial j := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact dvd_mul_right _ _
      exact Int.ofNat_dvd.mpr (h1.trans h2)
    have hpe_dvd_prod2 : ((p ^ e : ℕ) : ℤ) ∣
        ∏ i ∈ Finset.range j, (((u - i : ℕ) : ℤ) * (n : ℤ)) := by
      rw [hdesc_eq]
      exact dvd_mul_of_dvd_left hpe_dvd_desc _
    have hpe_dvd_prod1 : ((p ^ e : ℕ) : ℤ) ∣
        ∏ i ∈ Finset.range j, (m - (i : ℤ) * (n : ℤ)) := by
      have hsum : (∏ i ∈ Finset.range j, (m - (i : ℤ) * (n : ℤ))) =
          ((∏ i ∈ Finset.range j, (m - (i : ℤ) * (n : ℤ))) -
            (∏ i ∈ Finset.range j, (((u - i : ℕ) : ℤ) * (n : ℤ)))) +
          (∏ i ∈ Finset.range j, (((u - i : ℕ) : ℤ) * (n : ℤ))) := by ring
      rw [hsum]
      exact dvd_add hprod_cong hpe_dvd_prod2
    dsimp [RHS]
    exact dvd_mul_of_dvd_right hpe_dvd_prod1 _

/-! ## 3. 명시적 이항 파데 다항식 (`padeHat`) 과 `n^(2r)` 정수 계수 증명 -/

/-- 일반화 이항계수 `genBinom x j = x * (x - 1) * ... * (x - j + 1) / j!`. -/
def genBinom (x : ℚ) (j : ℕ) : ℚ :=
  (∏ i ∈ Finset.range j, (x - (i : ℚ))) / (j.factorial : ℚ)

/-- **정리 13.3 (`n^(2j)` 정수화)**:
`n ≥ 1`, `r, j ∈ ℕ`, `s ∈ ℤ`에 대해 `n^(2j) * genBinom (r + s / n) j`는 반드시 정수이다! -/
theorem pow_n_mul_genBinom_isInt {n : ℕ} (hn : 0 < n) (r j : ℕ) (s : ℤ) :
    ∃ z : ℤ, ((n : ℚ) ^ (2 * j)) * genBinom ((r : ℚ) + (s : ℚ) / (n : ℚ)) j = (z : ℚ) := by
  set m : ℤ := (r : ℤ) * (n : ℤ) + s
  rcases factorial_dvd_pow_mul_arithProg hn j m with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  unfold genBinom
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfacQ : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hprod_eq : (n : ℚ) ^ j * ∏ i ∈ Finset.range j, ((r : ℚ) + (s : ℚ) / (n : ℚ) - (i : ℚ)) =
      ∏ i ∈ Finset.range j, ((m : ℚ) - (i : ℚ) * (n : ℚ)) := by
    have hpow : (n : ℚ) ^ j = ∏ _i ∈ Finset.range j, (n : ℚ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [m]
    push_cast
    field_simp [hnQ]
  have hzQ : (n : ℚ) ^ j * ∏ i ∈ Finset.range j, ((m : ℚ) - (i : ℚ) * (n : ℚ)) =
      (j.factorial : ℚ) * (z : ℚ) := by
    exact_mod_cast hz
  have h2j : (n : ℚ) ^ (2 * j) = (n : ℚ) ^ j * (n : ℚ) ^ j := by
    rw [← pow_add]; congr 1; omega
  rw [h2j, mul_div_assoc', mul_assoc, hprod_eq, hzQ, mul_div_cancel_left₀ _ hfacQ]

/-- 명시적 이항 파데 다항식 `Â(β, r; X) = ∑_{j=0}^{r} C(2r - j, r) * genBinom (r + β) j * (-X)^j`. -/
noncomputable def padeHat (β : ℚ) (r : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (r + 1),
    Polynomial.C (((2 * r - j).choose r : ℚ) * genBinom ((r : ℚ) + β) j * (-1 : ℚ) ^ j) *
      Polynomial.X ^ j

/-- **정리 13.4 (전 차수 지수적 분모 `n^(2r)` 정수화 정리)**:
`α = 1 / n` (`n ≥ 1`)일 때, 모든 차수 `r ∈ ℕ`과 모든 계수 `k ∈ ℕ`에 대해
`n^(2r) * (padeHat (1/n) r).coeff k` 및 `n^(2r) * (padeHat (-1/n) r).coeff k`는 정확히 정수이다! -/
theorem padeHat_coeff_int_scaled {n : ℕ} (hn : 0 < n) (s : ℤ) (r k : ℕ) :
    ∃ z : ℤ, ((n : ℚ) ^ (2 * r)) * (padeHat ((s : ℚ) / (n : ℚ)) r).coeff k = (z : ℚ) := by
  unfold padeHat
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hkr : k ≤ r
  · have hk_mem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_true, mul_one]
      rcases pow_n_mul_genBinom_isInt hn r k s with ⟨z₀, hz₀⟩
      refine ⟨((2 * r - k).choose r : ℤ) * (-1 : ℤ) ^ k * ((n : ℤ) ^ (2 * (r - k))) * z₀, ?_⟩
      have hpow_split : (n : ℚ) ^ (2 * r) = (n : ℚ) ^ (2 * (r - k)) * (n : ℚ) ^ (2 * k) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_split]
      push_cast
      rw [← hz₀]
      ring
    · intro j _ hjk
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk.symm, ite_false, mul_zero]
    · intro hnot
      exact absurd hk_mem hnot
  · have hsum0 : ∑ j ∈ Finset.range (r + 1),
        (Polynomial.C (((2 * r - j).choose r : ℚ) * genBinom ((r : ℚ) + (s : ℚ) / (n : ℚ)) j *
          (-1 : ℚ) ^ j) * Polynomial.X ^ j).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjk : k ≠ j := by omega
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk, ite_false, mul_zero]
    rw [hsum0, mul_zero]
    exact ⟨0, by simp⟩

/-! ## 4. `padeHat`의 3항 점화식 및 전 차수 론스키안 비소멸 증명 -/

lemma padeHat_coeff_eq (β : ℚ) (r k : ℕ) :
    (padeHat β r).coeff k =
      if k ≤ r then (((2 * r - k).choose r : ℚ) * genBinom ((r : ℚ) + β) k * (-1 : ℚ) ^ k)
      else 0 := by
  unfold padeHat
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hkr : k ≤ r
  · rw [if_pos hkr, Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
    · intro j _ hjk
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk.symm, ite_false, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hkr]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : k ≠ j := by omega
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk, ite_false, mul_zero]

lemma genBinom_succ_left (x : ℚ) (k : ℕ) :
    genBinom (x + 1) (k + 1) = genBinom x (k + 1) + genBinom x k := by
  unfold genBinom
  have h1 : ∏ i ∈ Finset.range (k + 1), (x + 1 - (i : ℚ)) =
      (x + 1) * ∏ i ∈ Finset.range k, (x - (i : ℚ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by ring
  have h2 : ∏ i ∈ Finset.range (k + 1), (x - (i : ℚ)) =
      (x - (k : ℚ)) * ∏ i ∈ Finset.range k, (x - (i : ℚ)) := by
    rw [Finset.prod_range_succ, mul_comm]
  rw [h1, h2, Nat.factorial_succ]
  push_cast
  have hk_ne : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hk_ne, hk1_ne]
  ring

lemma genBinom_mul_succ (x : ℚ) (k : ℕ) :
    ((k : ℚ) + 1) * genBinom x (k + 1) = (x - (k : ℚ)) * genBinom x k := by
  unfold genBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have hk_ne : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hk_ne, hk1_ne]

/-- **정리 13.5 (명시적 이항 파데의 정확한 3항 점화식)**:
모든 `β ∈ ℚ`과 모든 `r ≥ 1`에 대해
`r * (r + 1) * Â_{r+1} = r * (2r + 1) * (2 - X) * Â_r - (r^2 - β^2) * X^2 * Â_{r-1}`. -/
theorem padeHat_recurrence (β : ℚ) (r : ℕ) (hr : 1 ≤ r) :
    Polynomial.C ((r : ℚ) * ((r : ℚ) + 1)) * padeHat β (r + 1) =
      Polynomial.C ((r : ℚ) * (2 * (r : ℚ) + 1)) * (Polynomial.C 2 - Polynomial.X) * padeHat β r -
      Polynomial.C ((r : ℚ) ^ 2 - β ^ 2) * Polynomial.X ^ 2 * padeHat β (r - 1) := by
  ext k
  -- 양변의 X^k 계수 전개
  have hlhs : (Polynomial.C ((r : ℚ) * ((r : ℚ) + 1)) * padeHat β (r + 1)).coeff k =
      (r : ℚ) * ((r : ℚ) + 1) * (padeHat β (r + 1)).coeff k := Polynomial.coeff_C_mul _
  have hrhs1 : (Polynomial.C ((r : ℚ) * (2 * (r : ℚ) + 1)) * (Polynomial.C 2 - Polynomial.X) *
      padeHat β r).coeff k =
      (r : ℚ) * (2 * (r : ℚ) + 1) * (2 * (padeHat β r).coeff k -
        if k = 0 then 0 else (padeHat β r).coeff (k - 1)) := by
    have hrew : Polynomial.C ((r : ℚ) * (2 * (r : ℚ) + 1)) * (Polynomial.C 2 - Polynomial.X) *
        padeHat β r =
        Polynomial.C ((r : ℚ) * (2 * (r : ℚ) + 1)) *
          (Polynomial.C 2 * padeHat β r - Polynomial.X * padeHat β r) := by ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp
    | succ m => simp [Polynomial.coeff_X_mul]
  have hrhs2 : (Polynomial.C ((r : ℚ) ^ 2 - β ^ 2) * Polynomial.X ^ 2 * padeHat β (r - 1)).coeff k =
      ((r : ℚ) ^ 2 - β ^ 2) * (if 2 ≤ k then (padeHat β (r - 1)).coeff (k - 2) else 0) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  rw [Polynomial.coeff_sub, hlhs, hrhs1, hrhs2]
  -- 경우 나누기: k = 0, k = 1, k = m + 2 (≤ r + 1), k > r + 1
  rcases k with _ | _ | m
  · -- k = 0
    simp only [padeHat_coeff_eq, Nat.zero_le, ite_true, Nat.sub_zero, genBinom,
      Finset.range_zero, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_zero, mul_one, show ¬ (2 ≤ 0) by omega, ite_false, sub_zero, mul_zero]
    have hc : ((2 * (r + 1)).choose (r + 1) : ℚ) * ((r : ℚ) + 1) =
        2 * (2 * (r : ℚ) + 1) * ((2 * r).choose r : ℚ) := by
      have hnat : (2 * (r + 1)).choose (r + 1) * (r + 1) = 2 * (2 * r + 1) * (2 * r).choose r := by
        have h1 : (2 * r + 2) * (2 * r + 1) * (2 * r).choose r =
            (2 * r + 2).choose (r + 1) * (r + 1) * (r + 1) := by
          have hf1 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * r + 2 by omega)
          have hf2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
          have hsub1 : 2 * r + 2 - (r + 1) = r + 1 := by omega
          have hsub2 : 2 * r - r = r := by omega
          rw [hsub1] at hf1
          rw [hsub2] at hf2
          have hfac : (2 * r + 2).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; ring
          have hfac_r : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
          have hmul_eq : ((2 * r + 2) * (2 * r + 1) * (2 * r).choose r) * (r.factorial * r.factorial) =
              ((2 * r + 2).choose (r + 1) * (r + 1) * (r + 1)) * (r.factorial * r.factorial) := by
            calc
              ((2 * r + 2) * (2 * r + 1) * (2 * r).choose r) * (r.factorial * r.factorial)
                  = (2 * r + 2) * (2 * r + 1) * ((2 * r).choose r * r.factorial * r.factorial) := by ring
              _ = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by rw [hf2]
              _ = (2 * r + 2).factorial := hfac.symm
              _ = (2 * r + 2).choose (r + 1) * (r + 1).factorial * (r + 1).factorial := hf1.symm
              _ = ((2 * r + 2).choose (r + 1) * (r + 1) * (r + 1)) * (r.factorial * r.factorial) := by
                    rw [hfac_r]; ring
          exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos r)) hmul_eq
        have h2 : (2 * (r + 1)).choose (r + 1) * (r + 1) * (r + 1) =
            2 * (2 * r + 1) * (2 * r).choose r * (r + 1) := by
          have : 2 * (r + 1) = 2 * r + 2 := by omega
          rw [this]; linarith
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) h2
      exact_mod_cast hnat
    linear_combination (r : ℚ) * hc
  · -- k = 1
    simp only [padeHat_coeff_eq, hr, Nat.succ_le_succ, ite_true, show 0 + 1 ≠ 0 by omega,
      ite_false, Nat.sub_self, show ¬ (2 ≤ 0 + 1) by omega, mul_zero, sub_zero,
      pow_one, pow_zero, mul_one, Nat.zero_le, Nat.sub_zero, zero_add]
    have hgb0 : genBinom ((r : ℚ) + β) 0 = 1 := by simp [genBinom]
    have hgb1 : genBinom ((r : ℚ) + β) 1 = (r : ℚ) + β := by simp [genBinom]
    have hgb1' : genBinom (((r + 1 : ℕ) : ℚ) + β) 1 = (r : ℚ) + 1 + β := by
      simp [genBinom]
    rw [hgb0, hgb1, hgb1']
    -- 이항계수 비: C(2r+1, r+1) = (2r+1)/(r+1) * C(2r, r) 및 C(2r-1, r) = (1/2) * C(2r, r)
    have hC1 : ((2 * (r + 1) - 1).choose (r + 1) : ℚ) * ((r : ℚ) + 1) =
        (2 * (r : ℚ) + 1) * ((2 * r).choose r : ℚ) := by
      have hnat : (2 * r + 1).choose (r + 1) * (r + 1) = (2 * r + 1) * (2 * r).choose r := by
        have h := Nat.add_one_mul_choose_eq (2 * r) r
        linarith
      have h2r : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [h2r]
      exact_mod_cast hnat
    have hC2 : 2 * ((2 * r - 1).choose r : ℚ) = ((2 * r).choose r : ℚ) := by
      have hnat : 2 * (2 * r - 1).choose r = (2 * r).choose r := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hpas : (2 * (r' + 1)).choose (r' + 1) =
            (2 * r' + 1).choose r' + (2 * r' + 1).choose (r' + 1) := by
          have h2 : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
          rw [h2]
          exact Nat.choose_succ_succ (2 * r' + 1) r'
        have hsym : (2 * r' + 1).choose r' = (2 * r' + 1).choose (r' + 1) := by
          have := Nat.choose_symm (show r' + 1 ≤ 2 * r' + 1 by omega)
          have hsub : 2 * r' + 1 - (r' + 1) = r' := by omega
          rwa [hsub] at this
        have h2m1 : 2 * (r' + 1) - 1 = 2 * r' + 1 := by omega
        rw [h2m1]; omega
      exact_mod_cast hnat
    linear_combination -(r : ℚ) * ((r : ℚ) + 1 + β) * hC1 +
      (r : ℚ) * (2 * (r : ℚ) + 1) * ((r : ℚ) + β) * hC2
  · -- k = m + 2
    by_cases hmr : m + 2 ≤ r + 1
    · -- 주 영역: 2 ≤ k = m + 2 ≤ r + 1
      have h2_le : 2 ≤ m + 2 := by omega
      have hne0 : m + 2 ≠ 0 := by omega
      simp only [h2_le, ite_true, hne0, ite_false, Nat.add_sub_cancel]
      have hC_rel : ∀ a b : ℕ, b ≤ a → ((a + 1).choose (b + 1) : ℚ) * ((b : ℚ) + 1) =
          ((a : ℚ) + 1) * (a.choose b : ℚ) := by
        intro a b _
        have h := Nat.add_one_mul_choose_eq a b
        have hnat : (a + 1).choose (b + 1) * (b + 1) = (a + 1) * a.choose b := by linarith
        exact_mod_cast hnat
      -- 깔끔한 통일: r = r' + 1 로 치환하여 Nat 뺄셈 완전 제거!
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      have hm_le : m ≤ r' := by omega
      -- 이제 k = m + 2, r = r' + 1, r - 1 = r', m ≤ r'.
      -- 4개의 이항계수를 공통 팩토리얼 비로 환원!
      -- g_0 := genBinom (r' + β) m,  g_1 := genBinom (r' + 1 + β) (m + 1), ...
      -- 먼저 genBinom 항들을 전부 g_0 := genBinom (r' + β) m 의 유리수 배수로 표현!
      have hg1 : ((m : ℚ) + 1) * genBinom ((r' : ℚ) + 1 + β) (m + 1) =
          ((r' : ℚ) + 1 + β) * genBinom ((r' : ℚ) + β) m := by
        have h1 := genBinom_succ_left ((r' : ℚ) + β) m
        have h2 := genBinom_mul_succ ((r' : ℚ) + β) m
        have hadd : ((r' : ℚ) + 1 + β) = ((r' : ℚ) + β) + 1 := by ring
        rw [hadd, h1]
        linarith
      have hg2 : ((m : ℚ) + 2) * ((m : ℚ) + 1) * genBinom ((r' : ℚ) + 1 + β) (m + 2) =
          ((r' : ℚ) + 1 + β) * ((r' : ℚ) + β - (m : ℚ)) * genBinom ((r' : ℚ) + β) m := by
        have h2 := genBinom_mul_succ ((r' : ℚ) + 1 + β) (m + 1)
        have hcast : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
        rw [hcast] at h2
        linear_combination ((m : ℚ) + 1) * h2 + ((r' : ℚ) + β - (m : ℚ)) * hg1
      have hg3 : ((m : ℚ) + 2) * ((m : ℚ) + 1) * genBinom (((r' + 1 + 1 : ℕ) : ℚ) + β) (m + 2) =
          ((r' : ℚ) + 2 + β) * ((r' : ℚ) + 1 + β) * genBinom ((r' : ℚ) + β) m := by
        have hadd : (((r' + 1 + 1 : ℕ) : ℚ) + β) = ((r' : ℚ) + 1 + β) + 1 := by push_cast; ring
        rw [hadd]
        have h1 := genBinom_succ_left ((r' : ℚ) + 1 + β) (m + 1)
        rw [h1]
        linear_combination hg2 + ((m : ℚ) + 2) * hg1
      -- 이제 이항계수 4개를 모두 C₀ := C(2r' - m, r') 로 환원 (m ≤ r' 이므로 2r' - m ≥ r'!)
      set C₀ : ℚ := ((2 * r' - m).choose r' : ℚ)
      -- 1) C(2(r'+2) - (m+2), r'+2) = C(2r' - m + 2, r' + 2)
      --    (r'+2)*(r'+1) * C(2r'-m+2, r'+2) = (2r'-m+2)*(2r'-m+1) * C₀
      have hB_lhs : ((2 * (r' + 1 + 1) - (m + 2)).choose (r' + 1 + 1) : ℚ) *
          (((r' : ℚ) + 2) * ((r' : ℚ) + 1)) =
          ((2 * (r' : ℚ) - (m : ℚ) + 2) * (2 * (r' : ℚ) - (m : ℚ) + 1)) * C₀ := by
        have h1 := hC_rel (2 * r' - m + 1) (r' + 1) (by omega)
        have h2 := hC_rel (2 * r' - m) r' (by omega)
        have heq1 : 2 * (r' + 1 + 1) - (m + 2) = 2 * r' - m + 2 := by omega
        have hsub : ((2 * r' - m : ℕ) : ℚ) = 2 * (r' : ℚ) - (m : ℚ) := by
          have : m ≤ 2 * r' := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        rw [heq1]
        dsimp [C₀]
        push_cast at h1 h2
        rw [hsub] at h1 h2
        linear_combination ((r' : ℚ) + 1) * h1 + (2 * (r' : ℚ) - (m : ℚ) + 2) * h2
      -- 2) C(2(r'+1) - (m+1), r'+1) = C(2r' - m + 1, r' + 1)
      have hB_mid1 : ((2 * (r' + 1) - (m + 1)).choose (r' + 1) : ℚ) * ((r' : ℚ) + 1) =
          (2 * (r' : ℚ) - (m : ℚ) + 1) * C₀ := by
        have h2 := hC_rel (2 * r' - m) r' (by omega)
        have heq1 : 2 * (r' + 1) - (m + 1) = 2 * r' - m + 1 := by omega
        have hsub : ((2 * r' - m : ℕ) : ℚ) = 2 * (r' : ℚ) - (m : ℚ) := by
          have : m ≤ 2 * r' := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        rw [heq1]
        dsimp [C₀]
        push_cast at h2
        rw [hsub] at h2
        exact h2
      -- 3) C(2(r'+1) - (m+2), r'+1) = C(2r' - m, r' + 1):
      --    (r' + 1) * C(2r' - m, r' + 1) = (r' - m) * C₀  (m = r' 에서도 0 = 0 으로 성립!)
      have hB_mid2 : ((2 * (r' + 1) - (m + 2)).choose (r' + 1) : ℚ) * ((r' : ℚ) + 1) =
          ((r' : ℚ) - (m : ℚ)) * C₀ := by
        have heq1 : 2 * (r' + 1) - (m + 2) = 2 * r' - m := by omega
        rw [heq1]
        have hnat : (2 * r' - m).choose (r' + 1) * (r' + 1) = (r' - m) * (2 * r' - m).choose r' := by
          have h := Nat.choose_succ_right_eq (2 * r' - m) r'
          have hsub : 2 * r' - m - r' = r' - m := by omega
          rw [hsub] at h
          linarith
        have hcast : ((r' - m : ℕ) : ℚ) = (r' : ℚ) - (m : ℚ) := by
          rw [Nat.cast_sub hm_le]
        dsimp [C₀]
        have hq : ((2 * r' - m).choose (r' + 1) : ℚ) * ((r' + 1 : ℕ) : ℚ) =
            ((r' - m : ℕ) : ℚ) * ((2 * r' - m).choose r' : ℚ) := by exact_mod_cast hnat
        push_cast at hq
        rwa [hcast] at hq
      -- 이제 양변의 padeHat.coeff 를 전개하고 m = r' 와 m < r' 통합 처리!
      simp only [padeHat_coeff_eq, show m + 1 + 1 - 2 = m by omega,
        show r' + 1 - 1 = r' by omega, show m + 2 ≤ r' + 1 + 1 by omega,
        show m + 1 ≤ r' + 1 by omega, show m ≤ r' by omega, ite_true]
      -- m + 2 ≤ r' + 1 분기 (m = r' 이면 mid2 항은 0, hB_mid2 도 0!)
      have hmid2_val : (if m + 2 ≤ r' + 1 then
          ((2 * (r' + 1) - (m + 2)).choose (r' + 1) : ℚ) *
            genBinom (((r' + 1 : ℕ) : ℚ) + β) (m + 2) * (-1 : ℚ) ^ (m + 2) else 0) =
          ((2 * (r' + 1) - (m + 2)).choose (r' + 1) : ℚ) *
            genBinom (((r' + 1 : ℕ) : ℚ) + β) (m + 2) * (-1 : ℚ) ^ (m + 2) := by
        split_ifs with h
        · rfl
        · have hm_eq : m = r' := by omega
          subst hm_eq
          have hchoose0 : (2 * (m + 1) - (m + 2)).choose (m + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp [hchoose0]
      rw [hmid2_val]
      -- 모든 분모 (m+2), (m+1) 만 곱해도 (r'+2), (r'+1) 은 이미 좌/우변 계수에 포함되어 통분 완료!
      have hden_ne : (((m : ℚ) + 2) * ((m : ℚ) + 1)) ≠ 0 := by positivity
      apply mul_left_cancel₀ hden_ne
      set G₀ : ℚ := genBinom ((r' : ℚ) + β) m
      set sgn : ℚ := (-1 : ℚ) ^ m
      have hp1 : (-1 : ℚ) ^ (m + 1) = -sgn := by dsimp [sgn]; rw [pow_succ]; ring
      have hp2 : (-1 : ℚ) ^ (m + 2) = sgn := by dsimp [sgn]; rw [pow_succ, pow_succ]; ring
      have hc1 : (((r' + 1 : ℕ) : ℚ) + β) = (r' : ℚ) + 1 + β := by push_cast; ring
      rw [hp1, hp2, hc1]
      have hT1 : (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
          ((((r' + 1 : ℕ) : ℚ) * (((r' + 1 : ℕ) : ℚ) + 1)) *
            (((2 * (r' + 1 + 1) - (m + 2)).choose (r' + 1 + 1) : ℚ) *
              genBinom (((r' + 1 + 1 : ℕ) : ℚ) + β) (m + 2) * sgn)) =
          (2 * (r' : ℚ) - (m : ℚ) + 2) * (2 * (r' : ℚ) - (m : ℚ) + 1) *
            ((r' : ℚ) + 2 + β) * ((r' : ℚ) + 1 + β) * C₀ * G₀ * sgn := by
        have hstep : (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
            ((((r' + 1 : ℕ) : ℚ) * (((r' + 1 : ℕ) : ℚ) + 1)) *
              (((2 * (r' + 1 + 1) - (m + 2)).choose (r' + 1 + 1) : ℚ) *
                genBinom (((r' + 1 + 1 : ℕ) : ℚ) + β) (m + 2) * sgn)) =
            (((2 * (r' + 1 + 1) - (m + 2)).choose (r' + 1 + 1) : ℚ) *
              (((r' : ℚ) + 2) * ((r' : ℚ) + 1))) *
            (((m : ℚ) + 2) * ((m : ℚ) + 1) *
              genBinom (((r' + 1 + 1 : ℕ) : ℚ) + β) (m + 2)) * sgn := by
          push_cast; ring
        rw [hstep, hB_lhs, hg3]
        dsimp [G₀]; ring
      have hT2a : (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
          ((((r' + 1 : ℕ) : ℚ) * (2 * ((r' + 1 : ℕ) : ℚ) + 1)) *
            (2 * (((2 * (r' + 1) - (m + 2)).choose (r' + 1) : ℚ) *
              genBinom ((r' : ℚ) + 1 + β) (m + 2) * sgn))) =
          2 * (2 * (r' : ℚ) + 3) * ((r' : ℚ) - (m : ℚ)) *
            ((r' : ℚ) + 1 + β) * ((r' : ℚ) + β - (m : ℚ)) * C₀ * G₀ * sgn := by
        have hstep : (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
            ((((r' + 1 : ℕ) : ℚ) * (2 * ((r' + 1 : ℕ) : ℚ) + 1)) *
              (2 * (((2 * (r' + 1) - (m + 2)).choose (r' + 1) : ℚ) *
                genBinom ((r' : ℚ) + 1 + β) (m + 2) * sgn))) =
            2 * (2 * (r' : ℚ) + 3) *
              (((2 * (r' + 1) - (m + 2)).choose (r' + 1) : ℚ) * ((r' : ℚ) + 1)) *
              (((m : ℚ) + 2) * ((m : ℚ) + 1) * genBinom ((r' : ℚ) + 1 + β) (m + 2)) * sgn := by
          push_cast; ring
        rw [hstep, hB_mid2, hg2]
        dsimp [G₀]; ring
      have hT2b : (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
          ((((r' + 1 : ℕ) : ℚ) * (2 * ((r' + 1 : ℕ) : ℚ) + 1)) *
            (((2 * (r' + 1) - (m + 1)).choose (r' + 1) : ℚ) *
              genBinom ((r' : ℚ) + 1 + β) (m + 1) * -sgn)) =
          -(2 * (r' : ℚ) + 3) * (2 * (r' : ℚ) - (m : ℚ) + 1) * ((m : ℚ) + 2) *
            ((r' : ℚ) + 1 + β) * C₀ * G₀ * sgn := by
        have hstep : (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
            ((((r' + 1 : ℕ) : ℚ) * (2 * ((r' + 1 : ℕ) : ℚ) + 1)) *
              (((2 * (r' + 1) - (m + 1)).choose (r' + 1) : ℚ) *
                genBinom ((r' : ℚ) + 1 + β) (m + 1) * -sgn)) =
            -(2 * (r' : ℚ) + 3) * ((m : ℚ) + 2) *
              (((2 * (r' + 1) - (m + 1)).choose (r' + 1) : ℚ) * ((r' : ℚ) + 1)) *
              (((m : ℚ) + 1) * genBinom ((r' : ℚ) + 1 + β) (m + 1)) * sgn := by
          push_cast; ring
        rw [hstep, hB_mid1, hg1]
        dsimp [G₀]; ring
      have hT3 : (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
          ((((r' + 1 : ℕ) : ℚ) ^ 2 - β ^ 2) *
            (((2 * r' - m).choose r' : ℚ) * genBinom ((r' : ℚ) + β) m * sgn)) =
          (((r' : ℚ) + 1) ^ 2 - β ^ 2) * ((m : ℚ) + 2) * ((m : ℚ) + 1) * C₀ * G₀ * sgn := by
        dsimp [C₀, G₀]; push_cast; ring
      have hsplit : (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
          ((((r' + 1 : ℕ) : ℚ) * (2 * ((r' + 1 : ℕ) : ℚ) + 1)) *
            (2 * (((2 * (r' + 1) - (m + 2)).choose (r' + 1) : ℚ) *
                genBinom ((r' : ℚ) + 1 + β) (m + 2) * sgn) -
              ((2 * (r' + 1) - (m + 1)).choose (r' + 1) : ℚ) *
                genBinom ((r' : ℚ) + 1 + β) (m + 1) * -sgn) -
            (((r' + 1 : ℕ) : ℚ) ^ 2 - β ^ 2) *
              (((2 * r' - m).choose r' : ℚ) * genBinom ((r' : ℚ) + β) m * sgn)) =
          (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
            ((((r' + 1 : ℕ) : ℚ) * (2 * ((r' + 1 : ℕ) : ℚ) + 1)) *
              (2 * (((2 * (r' + 1) - (m + 2)).choose (r' + 1) : ℚ) *
                genBinom ((r' : ℚ) + 1 + β) (m + 2) * sgn))) -
          (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
            ((((r' + 1 : ℕ) : ℚ) * (2 * ((r' + 1 : ℕ) : ℚ) + 1)) *
              (((2 * (r' + 1) - (m + 1)).choose (r' + 1) : ℚ) *
                genBinom ((r' : ℚ) + 1 + β) (m + 1) * -sgn)) -
          (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
            ((((r' + 1 : ℕ) : ℚ) ^ 2 - β ^ 2) *
              (((2 * r' - m).choose r' : ℚ) * genBinom ((r' : ℚ) + β) m * sgn)) := by ring
      rw [hT1, hsplit, hT2a, hT2b, hT3]
      ring
    · -- k = m + 2 > r + 1: 모든 항이 0!
      have h1 : ¬ (m + 2 ≤ r + 1) := hmr
      have h2 : ¬ (m + 2 ≤ r) := by omega
      have h3 : ¬ (m + 1 ≤ r) := by omega
      have h4 : ¬ (m ≤ r - 1) := by omega
      simp [padeHat_coeff_eq, h1, h2, h3, h4]

/-- `padeQ α r = padeP (-α) r` (부호 대칭성). -/
theorem padeQ_eq_padeP_neg (α : ℚ) : ∀ r : ℕ, padeQ α r = padeP (-α) r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · rfl
    · simp only [padeQ, padeP]
      congr 2; ring
    · simp only [padeQ, padeP]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hrc : padeRecCoeff α (k + 1) = padeRecCoeff (-α) (k + 1) := by
        unfold padeRecCoeff; ring
      rw [hrc]

/-- `padeHat` 과 `padeP` / `padeQ` 의 정확한 비례 관계:
`padeHat α r = C (choose (2r) r) * padeP α r`. -/
theorem padeHat_eq_choose_mul_padeP (α : ℚ) :
    ∀ r : ℕ, padeHat α r = Polynomial.C (((2 * r).choose r : ℚ)) * padeP α r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · -- n = 0
      ext j
      rw [padeHat_coeff_eq]
      simp only [padeP, mul_one, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one,
        Polynomial.C_1, Polynomial.coeff_one]
      rcases j with _ | j
      · simp [genBinom]
      · simp
    · -- n = 1
      ext j
      rw [padeHat_coeff_eq]
      simp only [padeP, show (2 : ℕ).choose 1 = 2 by decide, Nat.cast_ofNat,
        Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_mul_X]
      rcases j with _ | _ | j
      · simp [genBinom]
      · simp [genBinom]; ring
      · have hnot : ¬ (j + 2 ≤ 1) := by omega
        rw [if_neg hnot]
        simp [Polynomial.coeff_X]
    · -- n = k + 2, r = k + 1 ≥ 1
      have hr : 1 ≤ k + 1 := by omega
      have hrec := padeHat_recurrence α (k + 1) hr
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hP : padeP α (k + 2) =
          (1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) * padeP α (k + 1) -
          Polynomial.C (padeRecCoeff α (k + 1)) * Polynomial.X ^ 2 * padeP α k := rfl
      -- 중심 이항계수 비례식:
      -- (k + 2) * C(2k + 4, k + 2) = 2 * (2k + 3) * C(2k + 2, k + 1)
      -- (k + 1) * C(2k + 2, k + 1) = 2 * (2k + 1) * C(2k, k)
      have hC_step : ∀ m : ℕ,
          ((m + 1 : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1) : ℚ)) =
            (2 * (2 * (m : ℚ) + 1)) * (((2 * m).choose m : ℚ)) := by
        intro m
        have hnat : (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
          have hf1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
          have hf2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
          have hsub1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
          have hsub2 : 2 * m - m = m := by omega
          rw [hsub1] at hf1; rw [hsub2] at hf2
          have hfac : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
            have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            rw [this, Nat.factorial_succ, Nat.factorial_succ]; ring
          have hfac_m : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
          have hmul : ((m + 1) * (2 * (m + 1)).choose (m + 1)) * ((m + 1) * m.factorial * m.factorial) =
              (2 * (2 * m + 1) * (2 * m).choose m) * ((m + 1) * m.factorial * m.factorial) := by
            calc
              ((m + 1) * (2 * (m + 1)).choose (m + 1)) * ((m + 1) * m.factorial * m.factorial)
                  = (2 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by ring
              _ = (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by rw [← hfac_m]
              _ = (2 * (m + 1)).factorial := hf1
              _ = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := hfac
              _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by rw [← hf2]
              _ = (2 * (2 * m + 1) * (2 * m).choose m) * ((m + 1) * m.factorial * m.factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right
            (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (Nat.factorial_pos m)) (Nat.factorial_pos m)) hmul
        exact_mod_cast hnat
      have hC1 := hC_step (k + 1)
      have hC0 := hC_step k
      have hc_ne : (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1)) ≠ 0 := by positivity
      have hC_ne : Polynomial.C (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1)) ≠ (0 : Polynomial ℚ) :=
        Polynomial.C_ne_zero.mpr hc_ne
      apply mul_left_cancel₀ hC_ne
      rw [hrec, show k + 1 - 1 = k by omega, ih1, ih0, hP]
      unfold padeRecCoeff
      have h2k1 : (2 * ((k + 1 : ℕ) : ℚ) - 1) ≠ 0 := by
        have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
        push_cast; linarith
      have h2k3 : (2 * ((k + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      have hcoeff1 : (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1)) *
          ((2 * (k + 2)).choose (k + 2) : ℚ) =
          (((k + 1 : ℕ) : ℚ) * (2 * ((k + 1 : ℕ) : ℚ) + 1)) * 2 *
            ((2 * (k + 1)).choose (k + 1) : ℚ) := by
        have h1 : (((k + 2 : ℕ) : ℚ)) * ((2 * (k + 2)).choose (k + 2) : ℚ) =
            (2 * (2 * ((k + 1 : ℕ) : ℚ) + 1)) * ((2 * (k + 1)).choose (k + 1) : ℚ) := hC1
        push_cast at h1 ⊢
        linear_combination ((k : ℚ) + 1) * h1
      have hcoeff2 : (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1)) *
          ((2 * (k + 2)).choose (k + 2) : ℚ) *
            ((((k + 1 : ℕ) : ℚ) ^ 2 - α ^ 2) /
              (4 * (2 * ((k + 1 : ℕ) : ℚ) - 1) * (2 * ((k + 1 : ℕ) : ℚ) + 1))) =
          (((k + 1 : ℕ) : ℚ) ^ 2 - α ^ 2) * ((2 * k).choose k : ℚ) := by
        rw [hcoeff1]
        have h0 : ((k + 1 : ℕ) : ℚ) * ((2 * (k + 1)).choose (k + 1) : ℚ) =
            (2 * (2 * (k : ℚ) + 1)) * ((2 * k).choose k : ℚ) := hC0
        have h2k1' : 2 * (k : ℚ) + 1 = 2 * ((k + 1 : ℕ) : ℚ) - 1 := by push_cast; ring
        rw [h2k1'] at h0
        have hden : 4 * (2 * ((k + 1 : ℕ) : ℚ) - 1) * (2 * ((k + 1 : ℕ) : ℚ) + 1) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) h2k1) h2k3
        rw [mul_div_assoc', div_eq_iff hden]
        linear_combination 2 * (2 * ((k + 1 : ℕ) : ℚ) + 1) * ((((k + 1 : ℕ) : ℚ) ^ 2 - α ^ 2)) * h0
      have hmul_expand :
          Polynomial.C (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1)) *
            (Polynomial.C ((2 * (k + 2)).choose (k + 2) : ℚ) *
              ((1 - Polynomial.C (1 / 2) * Polynomial.X) * padeP α (k + 1) -
                Polynomial.C ((((k + 1 : ℕ) : ℚ) ^ 2 - α ^ 2) /
                  (4 * (2 * ((k + 1 : ℕ) : ℚ) - 1) * (2 * ((k + 1 : ℕ) : ℚ) + 1))) *
                Polynomial.X ^ 2 * padeP α k)) =
          Polynomial.C ((((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1)) *
            ((2 * (k + 2)).choose (k + 2) : ℚ)) *
            (1 - Polynomial.C (1 / 2) * Polynomial.X) * padeP α (k + 1) -
          Polynomial.C ((((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1)) *
            ((2 * (k + 2)).choose (k + 2) : ℚ) *
            ((((k + 1 : ℕ) : ℚ) ^ 2 - α ^ 2) /
              (4 * (2 * ((k + 1 : ℕ) : ℚ) - 1) * (2 * ((k + 1 : ℕ) : ℚ) + 1)))) *
            Polynomial.X ^ 2 * padeP α k := by
        simp only [Polynomial.C_mul]
        ring
      rw [hmul_expand, hcoeff2, hcoeff1]
      have hhalf : Polynomial.C (2 : ℚ) * (1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) =
          Polynomial.C 2 - Polynomial.X := by
        rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul]
        norm_num
      have h1 : Polynomial.C ((((k + 1 : ℕ) : ℚ) * (2 * ((k + 1 : ℕ) : ℚ) + 1)) * 2 *
            ((2 * (k + 1)).choose (k + 1) : ℚ)) *
            (1 - Polynomial.C (1 / 2 : ℚ) * Polynomial.X) * padeP α (k + 1) =
          Polynomial.C (((k + 1 : ℕ) : ℚ) * (2 * ((k + 1 : ℕ) : ℚ) + 1)) *
            (Polynomial.C 2 - Polynomial.X) *
            (Polynomial.C ((2 * (k + 1)).choose (k + 1) : ℚ) * padeP α (k + 1)) := by
        rw [← hhalf]
        simp only [Polynomial.C_mul]
        ring
      rw [h1]
      simp only [Polynomial.C_mul]
      ring

/-- `padeHat (-α) r = C (choose (2r) r) * padeQ α r`. -/
theorem padeHat_neg_eq_choose_mul_padeQ (α : ℚ) (r : ℕ) :
    padeHat (-α) r = Polynomial.C (((2 * r).choose r : ℚ)) * padeQ α r := by
  rw [padeQ_eq_padeP_neg]
  exact padeHat_eq_choose_mul_padeP (-α) r

/-- **정리 13.6 (명시적 이항 파데의 전 차수 론스키안 비소멸 정리)**:
`0 < α < 1`일 때, 모든 차수 `r ∈ ℕ`과 모든 비영 `z ≠ 0`에 대해
`padeHat α r` 와 `padeHat α (r + 1)` 중 적어도 하나는 `(z, y)`에서 0이 아니다!
(`n^(2r)` 지수적 정수 계수를 갖는 명시적 다항식 쌍에 대해 전 차수 비소멸성 완전 증명!) -/
theorem padeHat_not_both_zero {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℕ)
    {z : ℚ} (hz : z ≠ 0) (y : ℚ) :
    Polynomial.eval z (padeHat α r) - y * Polynomial.eval z (padeHat (-α) r) ≠ 0 ∨
    Polynomial.eval z (padeHat α (r + 1)) - y * Polynomial.eval z (padeHat (-α) (r + 1)) ≠ 0 := by
  rw [padeHat_eq_choose_mul_padeP, padeHat_neg_eq_choose_mul_padeQ,
      padeHat_eq_choose_mul_padeP, padeHat_neg_eq_choose_mul_padeQ]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  have hch_pos : ∀ m : ℕ, (0 : ℚ) < ((2 * m).choose m : ℚ) := fun m => by
    exact_mod_cast Nat.choose_pos (show m ≤ 2 * m by omega)
  have hc1 : ((2 * r).choose r : ℚ) ≠ 0 := (hch_pos r).ne'
  have hc2 : ((2 * (r + 1)).choose (r + 1) : ℚ) ≠ 0 := (hch_pos (r + 1)).ne'
  rcases @pade_all_deg_not_both_zero α hα0 hα1 r z y hz with h1 | h2
  · left
    have : ((2 * r).choose r : ℚ) * Polynomial.eval z (padeP α r) -
        y * (((2 * r).choose r : ℚ) * Polynomial.eval z (padeQ α r)) =
        ((2 * r).choose r : ℚ) *
          (Polynomial.eval z (padeP α r) - y * Polynomial.eval z (padeQ α r)) := by ring
    rw [this]
    exact mul_ne_zero hc1 h1
  · right
    have : ((2 * (r + 1)).choose (r + 1) : ℚ) * Polynomial.eval z (padeP α (r + 1)) -
        y * (((2 * (r + 1)).choose (r + 1) : ℚ) * Polynomial.eval z (padeQ α (r + 1))) =
        ((2 * (r + 1)).choose (r + 1) : ℚ) *
          (Polynomial.eval z (padeP α (r + 1)) - y * Polynomial.eval z (padeQ α (r + 1))) := by ring
    rw [this]
    exact mul_ne_zero hc2 h2

end AbcResearch
