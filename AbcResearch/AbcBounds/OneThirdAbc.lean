import Mathlib
import AbcResearch.AbcBounds.SublinearAbc
import AbcResearch.Baker.CExpArchimedeanBaker
import AbcResearch.Baker.CExpPadicBaker

/-!
# 모듈 49: 무조건부 전역 $\frac{1}{3} + \varepsilon$ `abc` 정리 (Stewart–Yu 2001 세계 기록) 및 비대칭 $R^\varepsilon$ 정리 (`OneThirdAbc`)

이 모듈은 모듈 47 (`CExpArchimedeanBaker`, 무-$n^n$ 전역 아르키메데스 Baker)과
모듈 48 (`CExpPadicBaker`, 무-$n^n$ 전역 $p$-진 Baker)을 결합하여
**평활/대형 소수 분할(`smoothPart`)조차 완전히 제거**하고,
현재 인류가 도달한 무조건부 전역 `abc` 최강 지수 **$\frac{1}{3} + \varepsilon$ (Stewart–Yu 2001)**과
모든 비대칭 삼중쌍($a \le c^{1 - \eta}$)에 대한 **임의의 $R^\varepsilon$ 상계**를
`sorry` / `admit` / 커스텀 `axiom` 0개로 완벽히 형식 증명한다!

## 핵심 성과 (`sorry` 0개, 표준 공리만 사용)
1. **`c_exp_baker_prefactor_le_rpow`**:
   $2^{450 n + 130} \cdot (\log(n + 2))^{4 n} \cdot \prod_{p \mid m} \log p \le K_\delta \cdot R^\delta$
   (`n^n` 소멸 덕분에 `smoothPart` 인자가 아예 사라지고 순수 $R^\delta$로 흡수!).
2. **`unconditional_unbalanced_abc_exp_eps`**:
   임의의 $\varepsilon > 0$과 $\eta \in (0, 1)$에 대해 $a \le c^{1 - \eta}$인 모든 서로소 삼중쌍 $a + b = c$는
   $$\log c \le K_{\varepsilon, \eta} \cdot \operatorname{rad}(a b c)^\varepsilon$$
   를 만족한다!
3. **`unconditional_global_abc_exp_one_third`** (**Stewart–Yu 2001 전역 세계 기록**):
   임의의 $\varepsilon > 0$에 대해 **모든** 서로소 양의 정수 삼중쌍 $a + b = c$는
   $$\log c \le K_\varepsilon \cdot \operatorname{rad}(a b c)^{\frac{1}{3} + \varepsilon}$$
   를 만족한다!
4. **`unconditional_global_frey_szpiro_exp_one_third`**:
   모든 Frey–Hellegouarch 타원곡선 $E_{a,b}$에 대해
   $$\log \max\!\bigl(|\Delta(E_{a,b})|,\, |c_4(E_{a,b})|^3\bigr)
     \le K_\varepsilon \cdot \operatorname{rad}(\Delta(E_{a,b}))^{\frac{1}{3} + \varepsilon}.$$
-/

namespace AbcResearch

open Nat Finset
open scoped Classical

/-! ## Section 1: 무-$n^n$ Baker 앞계수의 순수 $R^\delta$ 흡수 (평활 분할 불필요!) -/

section CExpPrefactor

private noncomputable irreducible_def cExpBase (η : ℝ) : ℝ :=
  max 2 ((2 : ℝ) ^ 450 * (1 / η) * (12 / η) ^ 4 * Real.exp 1)

private lemma cExpBase_ge_two (η : ℝ) : 2 ≤ cExpBase η := by
  rw [cExpBase_def]; exact le_max_left 2 _

private lemma cExpBase_ge_rhs (η : ℝ) :
    (2 : ℝ) ^ 450 * (1 / η) * (12 / η) ^ 4 * Real.exp 1 ≤ cExpBase η := by
  rw [cExpBase_def]; exact le_max_right 2 _

/-- **정리 49.1 (`c_exp_baker_prefactor_le_rpow`)**:
$n^n$ 인자가 제거된 Baker 앞계수는 `smoothPart` 없이 **순수 $K_\delta \cdot R^\delta$**로 완전히 흡수된다! -/
theorem c_exp_baker_prefactor_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m R : ℕ), 2 ≤ R → rad m ≤ R →
      let n := m.primeFactors.card
      (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (∏ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤ K * (R : ℝ) ^ δ := by
  let η : ℝ := min (δ / 3) (1 / 4)
  have hη_pos : 0 < η := lt_min (by linarith only [hδ]) (by norm_num)
  have hη_le_δ : 3 * η ≤ δ := by have := min_le_left (δ / 3) (1 / 4); linarith only [this]
  have hη_le14 : η ≤ 1 / 4 := min_le_right _ _
  have hC_ge1 : 1 ≤ cExpBase η := le_trans (by norm_num : (1 : ℝ) ≤ 2) (cExpBase_ge_two η)
  obtain ⟨K_fact, hK_fact1, hK_fact⟩ := const_pow_le_const_mul_factorial_rpow hC_ge1 hη_pos
  refine ⟨(2 : ℝ) ^ 130 * K_fact, by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 130 := one_le_pow₀ (by norm_num)
    nlinarith only [h1, hK_fact1], ?_⟩
  intro m R hR hrad n
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hn_fact : n.factorial ≤ R := le_trans
    (card_fact_le_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp) hrad
  -- Factor 1: `∏_{p | m} log p ≤ (1 / η)^n * R^η`
  have hΩ_le : (∏ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤ (1 / η) ^ n * (R : ℝ) ^ η := by
    have h1 : (∏ p ∈ m.primeFactors, Real.log (p : ℝ)) ≤
        ∏ p ∈ m.primeFactors, ((1 / η) * (p : ℝ) ^ η) := by
      gcongr with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      have h := log_le_rpow_div_sub hη_pos hp_pos
      linarith only [h, show (p : ℝ) ^ η / η = (1 / η) * (p : ℝ) ^ η by ring]
    have hprod_rpow : ∀ s : Finset ℕ, (∏ p ∈ s, (p : ℝ) ^ η) = (∏ p ∈ s, (p : ℝ)) ^ η := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Real.mul_rpow (Nat.cast_nonneg a) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hprod_rpow] at h1
    have hrad_r : (∏ p ∈ m.primeFactors, (p : ℝ)) = (rad m : ℝ) := by dsimp only [rad]; push_cast; rfl
    rw [hrad_r] at h1
    have hrad_le : (rad m : ℝ) ^ η ≤ (R : ℝ) ^ η :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad) hη_pos.le
    exact le_trans h1 (mul_le_mul_of_nonneg_left hrad_le (by positivity))
  -- Factor 2: `(log(n + 2))^(4 * n) ≤ (12 / η)^(4 * n) * (exp 1)^n * R^η`
  have hlogn_le : (Real.log ((n : ℝ) + 2)) ^ (4 * n) ≤
      (12 / η) ^ (4 * n) * (Real.exp 1) ^ n * (R : ℝ) ^ η := by
    by_cases hn0 : n = 0
    · simp only [hn0, mul_zero, pow_zero, mul_one, one_mul]
      exact Real.one_le_rpow (by linarith only [hR_r]) hη_pos.le
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1]
      have hbase : Real.log ((n : ℝ) + 2) ≤ (12 / η) * (n : ℝ) ^ (η / 4) := by
        have h1 := log_le_rpow_div_sub (η := η / 4) (x := (n : ℝ) + 2) (by linarith only [hη_pos]) (by linarith only [hn1])
        have h2 : ((n : ℝ) + 2) ^ (η / 4) ≤ (3 * (n : ℝ)) ^ (η / 4) :=
          Real.rpow_le_rpow (by linarith only [hn1]) (by linarith only [hn1]) (by linarith only [hη_pos])
        rw [Real.mul_rpow (by norm_num) hn_pos.le] at h2
        have h3 : (3 : ℝ) ^ (η / 4) ≤ 3 :=
          le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hη_le14])) (le_of_eq (Real.rpow_one 3))
        have hstep : ((n : ℝ) + 2) ^ (η / 4) ≤ 3 * (n : ℝ) ^ (η / 4) := by
          have := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hn_pos.le (η / 4)); linarith only [h2, this]
        have hdiv := div_le_div_of_nonneg_right hstep (by linarith only [hη_pos] : 0 ≤ η / 4)
        linarith only [h1, hdiv, show 3 * (n : ℝ) ^ (η / 4) / (η / 4) = (12 / η) * (n : ℝ) ^ (η / 4) by ring]
      have hpow := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hn1])) hbase (4 * n)
      rw [mul_pow] at hpow
      have hrpow_eq : ((n : ℝ) ^ (η / 4)) ^ (4 * n) = ((n : ℝ) ^ n) ^ η := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (η / 4)) (4 * n), ← Real.rpow_mul hn_pos.le,
            ← Real.rpow_natCast (n : ℝ) n, ← Real.rpow_mul hn_pos.le]
        congr 1; push_cast; ring
      rw [hrpow_eq] at hpow
      have hnn_le : ((n : ℝ) ^ n) ^ η ≤ (Real.exp 1) ^ n * (R : ℝ) ^ η := by
        have h1 : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (R : ℝ) :=
          le_trans (nat_pow_self_le_exp_mul_fact n)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hn_fact) (Real.exp_pos _).le)
        have h2 := Real.rpow_le_rpow (by positivity) h1 hη_pos.le
        rw [Real.mul_rpow (Real.exp_pos _).le hR_pos.le, ← Real.exp_mul] at h2
        have hexp : Real.exp ((n : ℝ) * η) ≤ (Real.exp 1) ^ n := by
          rw [← Real.exp_natCast_mul, mul_one]
          exact Real.exp_le_exp.mpr (by nlinarith only [hη_le14, hn_pos])
        exact le_trans h2 (mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hR_pos.le η))
      calc (Real.log ((n : ℝ) + 2)) ^ (4 * n)
          ≤ (12 / η) ^ (4 * n) * ((n : ℝ) ^ n) ^ η := hpow
        _ ≤ (12 / η) ^ (4 * n) * ((Real.exp 1) ^ n * (R : ℝ) ^ η) :=
            mul_le_mul_of_nonneg_left hnn_le (by positivity)
        _ = _ := by ring
  -- Factor 3: `(cExpBase η)^n ≤ K_fact * (n!)^η ≤ K_fact * R^η`
  have hbase_pow : (2 : ℝ) ^ (450 * n) * (1 / η) ^ n * (12 / η) ^ (4 * n) * (Real.exp 1) ^ n ≤
      K_fact * (R : ℝ) ^ η := by
    have h1 : (2 : ℝ) ^ (450 * n) * (1 / η) ^ n * (12 / η) ^ (4 * n) * (Real.exp 1) ^ n =
        ((2 : ℝ) ^ 450 * (1 / η) * (12 / η) ^ 4 * Real.exp 1) ^ n := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [h1]
    have h2 : ((2 : ℝ) ^ 450 * (1 / η) * (12 / η) ^ 4 * Real.exp 1) ^ n ≤ (cExpBase η) ^ n :=
      pow_le_pow_left₀ (by positivity) (cExpBase_ge_rhs η) n
    have h3 : (cExpBase η) ^ n ≤ K_fact * (n.factorial : ℝ) ^ η := hK_fact n
    have h4 : (n.factorial : ℝ) ^ η ≤ (R : ℝ) ^ η :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_fact) hη_pos.le
    exact le_trans h2 (le_trans h3 (mul_le_mul_of_nonneg_left h4 (by positivity)))
  have hR3 : (R : ℝ) ^ η * (R : ℝ) ^ η * (R : ℝ) ^ η ≤ (R : ℝ) ^ δ := by
    rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hη_le_δ])
  calc (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (∏ p ∈ m.primeFactors, Real.log (p : ℝ))
      = (2 : ℝ) ^ 130 * ((2 : ℝ) ^ (450 * n) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          (∏ p ∈ m.primeFactors, Real.log (p : ℝ))) := by rw [pow_add]; ring
    _ ≤ (2 : ℝ) ^ 130 * ((2 : ℝ) ^ (450 * n) * ((12 / η) ^ (4 * n) * (Real.exp 1) ^ n * (R : ℝ) ^ η) *
          ((1 / η) ^ n * (R : ℝ) ^ η)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlogn_le (by positivity)) hΩ_le
            (Finset.prod_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
            (by positivity)
    _ = (2 : ℝ) ^ 130 * (((2 : ℝ) ^ (450 * n) * (1 / η) ^ n * (12 / η) ^ (4 * n) * (Real.exp 1) ^ n) *
          ((R : ℝ) ^ η * (R : ℝ) ^ η)) := by ring
    _ ≤ (2 : ℝ) ^ 130 * ((K_fact * (R : ℝ) ^ η) * ((R : ℝ) ^ η * (R : ℝ) ^ η)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbase_pow (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ 130 * K_fact) * ((R : ℝ) ^ η * (R : ℝ) ^ η * (R : ℝ) ^ η) := by ring
    _ ≤ ((2 : ℝ) ^ 130 * K_fact) * (R : ℝ) ^ δ := mul_le_mul_of_nonneg_left hR3 (by positivity)

end CExpPrefactor

/-! ## Section 2: 무-평활 아르키메데스 간격 상계 및 $p$-진 로그 상계 -/

section CExpAbcBridges

/-- **정리 49.2 (`c_exp_arch_gap_bound` — 무-평활 아르키메데스 간격 상계)**:
서로소 양의 정수 `a ≤ b`, `a + b = c`, `rad (b * c) ≤ R` (`2 ≤ R`)에 대해:
$$\log c \le \log a + K_\delta \cdot R^\delta \cdot (\log(\max(2, \log c) + 2))^3.$$ -/
theorem c_exp_arch_gap_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (a b c R : ℕ),
      1 ≤ a → 1 ≤ b → a ≤ b → a.Coprime b → a + b = c → 2 ≤ R → rad (b * c) ≤ R →
      Real.log (c : ℝ) ≤ Real.log (a : ℝ) +
        K * (R : ℝ) ^ δ * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
  obtain ⟨K_pre, hK_pre1, hK_pre⟩ := c_exp_baker_prefactor_le_rpow (δ := δ / 2) (by linarith only [hδ])
  obtain ⟨K_W, hK_W1, hK_W⟩ := baker_W_cube_le (δ := δ / 2) (by linarith only [hδ])
  refine ⟨K_pre * K_W + 2, ?_, ?_⟩
  · have hpos : 0 < K_pre * K_W := by positivity
    linarith only [hpos]
  intro a b c R ha hb hab hcop habc hR hrad_bc
  have hc2 : 2 ≤ c := by omega
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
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
  let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  have hΩ_eq : Ω = ∏ p ∈ S, Real.log (p : ℝ) := by
    dsimp only [Ω]
    calc ∏ i : Fin n, Real.log ((e i).val : ℝ) = ∏ p : {p // p ∈ S}, Real.log (p.val : ℝ) :=
          Fintype.prod_equiv e _ _ fun _ => rfl
      _ = ∏ p ∈ S, Real.log (p : ℝ) := Finset.prod_coe_sort S (fun p => Real.log (p : ℝ))
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by exact_mod_cast (hq_prime i).one_lt)
  have hΩ_le : Ω ≤ (R : ℝ) * max 2 (Real.log (c : ℝ)) := by
    rw [hΩ_eq]
    have h1 : ∏ p ∈ S, Real.log (p : ℝ) ≤ (rad (b * c) : ℝ) := by
      dsimp only [rad]; push_cast; gcongr with p hp
      linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos)]
    have h2 : (rad (b * c) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad_bc
    nlinarith only [h1, h2, hM_bd, hR_pos]
  let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (bv i).natAbs)
  have hB_le : (B : ℝ) ≤ 4 * max 2 (Real.log (c : ℝ)) := by
    have hsup : ∀ i : Fin n, ((bv i).natAbs : ℝ) ≤ 4 * max 2 (Real.log (c : ℝ)) := fun i => by
      have hc_f := factorization_le_two_log (m := c) (p := q i) (by omega)
      have hb_f := factorization_le_two_log (m := b) (p := q i) hb
      have hb_log := Real.log_le_log (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr (by omega : b ≤ c))
      have habs : ((bv i).natAbs : ℝ) ≤ (c.factorization (q i) : ℝ) + (b.factorization (q i) : ℝ) := by
        exact_mod_cast (by dsimp only [bv]; omega : (bv i).natAbs ≤ c.factorization (q i) + b.factorization (q i))
      linarith only [habs, hc_f, hb_f, hb_log, le_max_right 2 (Real.log (c : ℝ))]
    have hB_nat : (B : ℝ) ≤ max 1 (4 * max 2 (Real.log (c : ℝ))) := by
      dsimp only [B]; rw [Nat.cast_max, Nat.cast_one]
      refine max_le (le_max_left 1 _) (le_trans ?_ (le_max_right 1 _))
      have hle_sup : (Finset.univ.sup fun i : Fin n => (bv i).natAbs) ≤ ⌊4 * max 2 (Real.log (c : ℝ))⌋₊ :=
        Finset.sup_le fun i _ => Nat.le_floor (hsup i)
      exact le_trans (by exact_mod_cast hle_sup) (Nat.floor_le (by positivity))
    rw [max_eq_right (by linarith only [hM_bd] : (1 : ℝ) ≤ 4 * max 2 (Real.log (c : ℝ)))] at hB_nat; exact hB_nat
  have hn_le : (n : ℝ) ≤ 2 * Real.log (R : ℝ) + 1 := by
    have h1 := card_primeFactors_le_two_log (m := b * c)
    have h2 := Real.log_le_log (Nat.cast_pos.mpr (rad_pos (b * c))) (Nat.cast_le.mpr hrad_bc)
    dsimp only [n, S]; linarith only [h1, h2]
  -- Apply `c_exp_archimedean_n_log_baker` (ZERO `n^n`!!)!
  have hbaker := c_exp_archimedean_n_log_baker hn1 hq_prime hq_inj hbv_ne
  dsimp only at hbaker
  rw [hsum_eq] at hbaker
  have hgap_ub : |Real.log (c : ℝ) - Real.log (b : ℝ)| ≤ 2 * (a : ℝ) / (c : ℝ) := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log hb_pos (by exact_mod_cast (by omega : b < c)))),
        ← Real.log_div hc_pos.ne' hb_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hc_pos hb_pos)
    have hsub_eq : (c : ℝ) / (b : ℝ) - 1 = (a : ℝ) / (b : ℝ) := by
      have habc_r : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast habc
      field_simp [hb_pos.ne']; linarith only [habc_r]
    have h2 : (a : ℝ) / (b : ℝ) ≤ 2 * (a : ℝ) / (c : ℝ) := by
      rw [div_le_div_iff₀ hb_pos hc_pos]
      have hc2b : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
      nlinarith only [hc2b, Nat.cast_nonneg (α := ℝ) a]
    linarith only [h1, hsub_eq, h2]
  have hlog_ineq : Real.log (c : ℝ) - Real.log (a : ℝ) - Real.log 2 ≤
      (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        Ω * (Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
    have hlog := Real.log_le_log (Real.exp_pos _) (le_trans hbaker hgap_ub)
    rw [Real.log_exp, Real.log_div (by positivity) (by exact_mod_cast (by omega : c ≠ 0)),
        Real.log_mul (by norm_num) (by exact_mod_cast (by omega : a ≠ 0))] at hlog
    linarith only [hlog]
  have hW_bd : (Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 ≤
      K_W * (R : ℝ) ^ (δ / 2) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
    simpa only [Nat.cast_one, one_mul] using
      hK_W R (max 2 (Real.log (c : ℝ))) 1 Ω B n hR hM_bd (by omega) hΩ_pos hΩ_le hB_le hn_le
  have hpre_bd := hK_pre (b * c) R hR hrad_bc
  rw [← hΩ_eq] at hpre_bd
  have hR2 : (R : ℝ) ^ (δ / 2) * (R : ℝ) ^ (δ / 2) = (R : ℝ) ^ δ := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  have hRHS_bd : (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        Ω * (Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 ≤
      (K_pre * K_W) * (R : ℝ) ^ δ * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
    have hW_nn : 0 ≤ (Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 :=
      pow_nonneg (add_nonneg (add_nonneg (Real.log_nonneg (by have : 0 ≤ Ω * (B : ℝ) := by { positivity }; linarith only [this]))
        (Nat.cast_nonneg _)) (by norm_num)) 3
    have hmul := mul_le_mul hpre_bd hW_bd hW_nn (by positivity)
    calc _ ≤ (K_pre * (R : ℝ) ^ (δ / 2)) * (K_W * (R : ℝ) ^ (δ / 2) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3) := hmul
      _ = (K_pre * K_W) * ((R : ℝ) ^ (δ / 2) * (R : ℝ) ^ (δ / 2)) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by ring
      _ = _ := by rw [hR2]
  have hlog2_le : Real.log 2 ≤ 2 * (R : ℝ) ^ δ * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
    have hRδ1 : (1 : ℝ) ≤ (R : ℝ) ^ δ := Real.one_le_rpow (by linarith only [hR_r]) hδ.le
    have hM3 : (1 : ℝ) ≤ (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := one_le_pow₀ hlogM_ge1
    have h1 : (1 : ℝ) ≤ (R : ℝ) ^ δ * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by nlinarith only [hRδ1, hM3]
    linarith only [Real.log_two_lt_d9, h1]
  linarith only [hlog_ineq, hRHS_bd, hlog2_le]

/-- **정리 49.3 (`c_exp_padic_log_bound` — 무-평활 전역 $p$-진 로그 상계)**:
서로소 양의 정수 `x, y, z`가 `x + y = z` 또는 `x - y = z` 또는 `y - x = z`를 만족하고
`x, y ≤ M_val`, `rad(x * y) ≤ R`, `rad z ≤ R` (`2 ≤ R`, `2 ≤ M_val`)이면:
$$\log z \le K_\delta \cdot R^\delta \cdot \operatorname{rad}(z) \cdot (\log(\max(2, \log M) + 2))^3.$$ -/
theorem c_exp_padic_log_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x y z R M_val : ℕ),
      1 ≤ x → 1 ≤ y → 1 ≤ z → 2 ≤ R → 2 ≤ M_val →
      x.Coprime y → x.Coprime z → y.Coprime z →
      rad (x * y) ≤ R → rad z ≤ R → x ≤ M_val → y ≤ M_val →
      ((x : ℤ) + (y : ℤ) = (z : ℤ) ∨ (x : ℤ) - (y : ℤ) = (z : ℤ) ∨ (y : ℤ) - (x : ℤ) = (z : ℤ)) →
      Real.log (z : ℝ) ≤
        K * (R : ℝ) ^ δ * (rad z : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by
  obtain ⟨K_pre, hK_pre1, hK_pre⟩ := c_exp_baker_prefactor_le_rpow (δ := δ / 2) (by linarith only [hδ])
  obtain ⟨K_W, hK_W1, hK_W⟩ := baker_W_cube_le (δ := δ / 2) (by linarith only [hδ])
  refine ⟨K_pre * K_W + 2, ?_, ?_⟩
  · have hpos : 0 < K_pre * K_W := by positivity
    linarith only [hpos]
  intro x y z R M_val hx hy hz hR hM hcop_xy hcop_xz hcop_yz hrad_xy hrad_z hxM hyM hrel
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hM_bd : 2 ≤ max 2 (Real.log (M_val : ℝ)) := le_max_left 2 _
  have hlogM_ge1 : 1 ≤ Real.log (max 2 (Real.log (M_val : ℝ)) + 2) := by
    have h4 : Real.exp 1 ≤ max 2 (Real.log (M_val : ℝ)) + 2 := by linarith only [hM_bd, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  by_cases hz1 : z = 1
  · subst hz1; rw [Nat.cast_one, Real.log_one]; positivity
  by_cases hxy1 : x * y = 1
  · have hx1 : x = 1 := by nlinarith only [hxy1, hx, hy]
    have hy1 : y = 1 := by nlinarith only [hxy1, hx, hy]
    have hz_le2 : z ≤ 2 := by omega
    have hlogz : Real.log (z : ℝ) ≤ 1 :=
      le_trans (Real.log_le_log (Nat.cast_pos.mpr hz) (by exact_mod_cast hz_le2 : (z : ℝ) ≤ 2)) (by linarith only [Real.log_two_lt_d9])
    have hRδ1 : (1 : ℝ) ≤ (R : ℝ) ^ δ := Real.one_le_rpow (by linarith only [hR_r]) hδ.le
    have hrz1 : (1 : ℝ) ≤ (rad z : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (rad_pos z).ne'
    have hM3 : (1 : ℝ) ≤ (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := one_le_pow₀ hlogM_ge1
    have hprod1 : (1 : ℝ) ≤ (R : ℝ) ^ δ * (rad z : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by
      have ha : (1 : ℝ) ≤ (R : ℝ) ^ δ * (rad z : ℝ) := by nlinarith only [hRδ1, hrz1]
      nlinarith only [ha, hM3]
    have hK1 : (1 : ℝ) ≤ K_pre * K_W + 2 := by
      have hpos : 0 < K_pre * K_W := by positivity
      linarith only [hpos]
    nlinarith only [hlogz, hprod1, hK1]
  -- Non-trivial case `2 ≤ x * y`, `2 ≤ z`: apply `c_exp_padic_n_log_baker` / `_sum` for EVERY prime `p ∣ z`!
  set S := (x * y).primeFactors
  let n : ℕ := S.card
  have hn1 : 1 ≤ n := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd hxy1
    exact Finset.card_pos.mpr ⟨q0, Nat.mem_primeFactors.mpr ⟨hq0, hq0dvd, by positivity⟩⟩
  let e : Fin n ≃ {q // q ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q : Fin n → ℕ := fun i => (e i).val
  have hq_prime : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).property
  have hq_inj : Function.Injective q := fun i j hij => e.injective (Subtype.ext hij)
  let u : Fin n → ℕ := fun i => x.factorization (q i)
  let v : Fin n → ℕ := fun i => y.factorization (q i)
  have hprod_x : (∏ i : Fin n, (q i : ℤ) ^ (u i)) = (x : ℤ) := by
    have hnat : (∏ i : Fin n, q i ^ u i) = x := by
      have hsub : x.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_right x y) (by positivity)
      calc ∏ i : Fin n, q i ^ u i = ∏ r : {r // r ∈ S}, r.val ^ x.factorization r.val := Fintype.prod_equiv e _ _ fun _ => rfl
        _ = ∏ r ∈ S, r ^ x.factorization r := Finset.prod_coe_sort S (fun r => r ^ x.factorization r)
        _ = ∏ r ∈ x.primeFactors, r ^ x.factorization r := by
            refine (Finset.prod_subset hsub fun r _ hr => ?_).symm
            have h0 : x.factorization r = 0 := by
              by_contra hne; exact hr (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hne)
            simp [h0]
        _ = x := by rw [← Nat.support_factorization x]; exact Nat.prod_factorization_pow_eq_self (by omega)
    exact_mod_cast hnat
  have hprod_y : (∏ i : Fin n, (q i : ℤ) ^ (v i)) = (y : ℤ) := by
    have hnat : (∏ i : Fin n, q i ^ v i) = y := by
      have hsub : y.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left y x) (by positivity)
      calc ∏ i : Fin n, q i ^ v i = ∏ r : {r // r ∈ S}, r.val ^ y.factorization r.val := Fintype.prod_equiv e _ _ fun _ => rfl
        _ = ∏ r ∈ S, r ^ y.factorization r := Finset.prod_coe_sort S (fun r => r ^ y.factorization r)
        _ = ∏ r ∈ y.primeFactors, r ^ y.factorization r := by
            refine (Finset.prod_subset hsub fun r _ hr => ?_).symm
            have h0 : y.factorization r = 0 := by
              by_contra hne; exact hr (Nat.support_factorization y ▸ Finsupp.mem_support_iff.mpr hne)
            simp [h0]
        _ = y := by rw [← Nat.support_factorization y]; exact Nat.prod_factorization_pow_eq_self (by omega)
    exact_mod_cast hnat
  let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  have hΩ_eq : Ω = ∏ r ∈ S, Real.log (r : ℝ) := by
    dsimp only [Ω]
    calc ∏ i : Fin n, Real.log ((e i).val : ℝ) = ∏ r : {r // r ∈ S}, Real.log (r.val : ℝ) :=
          Fintype.prod_equiv e _ _ fun _ => rfl
      _ = ∏ r ∈ S, Real.log (r : ℝ) := Finset.prod_coe_sort S (fun r => Real.log (r : ℝ))
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by exact_mod_cast (hq_prime i).one_lt)
  have hΩ_le : Ω ≤ (R : ℝ) * max 2 (Real.log (M_val : ℝ)) := by
    rw [hΩ_eq]
    have h1 : ∏ r ∈ S, Real.log (r : ℝ) ≤ (rad (x * y) : ℝ) := by
      dsimp only [rad]; push_cast; gcongr with r hr
      linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hr).pos)]
    have h2 : (rad (x * y) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad_xy
    nlinarith only [h1, h2, hM_bd, hR_pos]
  let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
  have hB_le : (B : ℝ) ≤ 4 * max 2 (Real.log (M_val : ℝ)) := by
    have hsup : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 4 * max 2 (Real.log (M_val : ℝ)) := fun i => by
      have hx_f := factorization_le_two_log (m := x) (p := q i) hx
      have hy_f := factorization_le_two_log (m := y) (p := q i) hy
      have hx_log := Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hxM)
      have hy_log := Real.log_le_log (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr hyM)
      have habs : (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ (x.factorization (q i) : ℝ) + (y.factorization (q i) : ℝ) := by
        exact_mod_cast (by dsimp only [u, v]; omega : ((u i : ℤ) - (v i : ℤ)).natAbs ≤ x.factorization (q i) + y.factorization (q i))
      linarith only [habs, hx_f, hy_f, hx_log, hy_log, le_max_right 2 (Real.log (M_val : ℝ))]
    have hB_nat : (B : ℝ) ≤ max 1 (4 * max 2 (Real.log (M_val : ℝ))) := by
      dsimp only [B]; rw [Nat.cast_max, Nat.cast_one]
      refine max_le (le_max_left 1 _) (le_trans ?_ (le_max_right 1 _))
      have hle_sup : (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs) ≤
          ⌊4 * max 2 (Real.log (M_val : ℝ))⌋₊ := Finset.sup_le fun i _ => Nat.le_floor (hsup i)
      exact le_trans (by exact_mod_cast hle_sup) (Nat.floor_le (by positivity))
    rw [max_eq_right (by linarith only [hM_bd] : (1 : ℝ) ≤ 4 * max 2 (Real.log (M_val : ℝ)))] at hB_nat; exact hB_nat
  have hn_le : (n : ℝ) ≤ 2 * Real.log (R : ℝ) + 1 := by
    have h1 := card_primeFactors_le_two_log (m := x * y)
    have h2 := Real.log_le_log (Nat.cast_pos.mpr (rad_pos (x * y))) (Nat.cast_le.mpr hrad_xy)
    dsimp only [n, S]; linarith only [h1, h2]
  have hpre_bd := hK_pre (x * y) R hR hrad_xy
  rw [← hΩ_eq] at hpre_bd
  have hR2 : (R : ℝ) ^ (δ / 2) * (R : ℝ) ^ (δ / 2) = (R : ℝ) ^ δ := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  -- Bound each prime `p ∈ z.primeFactors`!
  have hper_prime : ∀ p ∈ z.primeFactors,
      (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
        (K_pre * K_W) * (R : ℝ) ^ δ * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := fun p hpz => by
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpz
    have hpdvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors hpz
    have hp_le_R : p ≤ R := le_trans (Nat.le_of_dvd (rad_pos z) (Finset.dvd_prod_of_mem id hpz)) hrad_z
    have hq_p : ∀ i : Fin n, ¬ p ∣ q i := fun i hd => by
      have hqi_dvd : q i ∣ x * y := Nat.dvd_of_mem_primeFactors (e i).property
      have hp_xy : p ∣ x * y := dvd_trans hd hqi_dvd
      have hcop_zxy : z.Coprime (x * y) := hcop_xz.symm.mul_right hcop_yz.symm
      exact hp.not_dvd_one (hcop_zxy ▸ Nat.dvd_gcd hpdvd_z hp_xy)
    set V : ℕ := z.factorization p
    have hpV_dvd_z : ((p : ℤ) ^ V) ∣ (z : ℤ) := by
      exact_mod_cast Nat.ordProj_dvd z p
    have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ (n : ℝ) := by { exact_mod_cast hn1 }; linarith only [this])
    have hWp_nn : 0 ≤ (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 :=
      pow_nonneg (add_nonneg (add_nonneg (Real.log_nonneg (by have : 0 ≤ (p : ℝ) * Ω * (B : ℝ) := by { positivity }; linarith only [this]))
        (Nat.cast_nonneg _)) (by norm_num)) 3
    have hfac_nn : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω *
        (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by positivity
    have hbak_p : (V : ℝ) * Real.log (p : ℝ) ≤
        (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          (p : ℝ) * Ω * (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
      rcases hrel with hsum | hdiff1 | hdiff2
      · have hdvd_sum : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
          rw [hprod_x, hprod_y, hsum]; exact hpV_dvd_z
        exact c_exp_padic_n_log_baker_sum hn1 hp hq_prime hq_inj hq_p hdvd_sum
      · have huv : u ≠ v := fun heq => by
          have : (x : ℤ) = (y : ℤ) := by rw [← hprod_x, ← hprod_y, heq]
          omega
        have hdvd_sub : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
          rw [hprod_x, hprod_y, hdiff1]; exact hpV_dvd_z
        have h1 := c_exp_padic_n_log_baker hn1 hp hq_prime hq_inj hq_p huv hdvd_sub
        dsimp only at h1
        have h2pow : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 := mul_le_mul_of_nonneg_right h2pow hfac_nn
        linarith only [h1, h2]
      · have huv : u ≠ v := fun heq => by
          have : (x : ℤ) = (y : ℤ) := by rw [← hprod_x, ← hprod_y, heq]
          omega
        have hdvd_sub : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
          rw [hprod_x, hprod_y, show (x : ℤ) - (y : ℤ) = -(z : ℤ) by omega]
          exact dvd_neg.mpr hpV_dvd_z
        have h1 := c_exp_padic_n_log_baker hn1 hp hq_prime hq_inj hq_p huv hdvd_sub
        dsimp only at h1
        have h2pow : (2 : ℝ) ^ (255 * n + 95) ≤ (2 : ℝ) ^ (255 * n + 105) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 := mul_le_mul_of_nonneg_right h2pow hfac_nn
        linarith only [h1, h2]
    have h2pow_le : (2 : ℝ) ^ (255 * n + 105) ≤ (2 : ℝ) ^ (450 * n + 130) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hW_bd := hK_W R (max 2 (Real.log (M_val : ℝ))) p Ω B n hR hM_bd hp_le_R hΩ_pos hΩ_le hB_le hn_le
    calc (V : ℝ) * Real.log (p : ℝ)
        ≤ ((2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) * (p : ℝ) *
            (Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
            have h1 := mul_le_mul_of_nonneg_right h2pow_le hfac_nn
            linarith only [hbak_p, h1]
      _ ≤ (K_pre * (R : ℝ) ^ (δ / 2)) * (p : ℝ) *
            (K_W * (R : ℝ) ^ (δ / 2) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right hpre_bd (Nat.cast_nonneg p)) hW_bd hWp_nn (by positivity)
      _ = (K_pre * K_W) * ((R : ℝ) ^ (δ / 2) * (R : ℝ) ^ (δ / 2)) * (p : ℝ) *
            (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by ring
      _ = (K_pre * K_W) * (R : ℝ) ^ δ * (p : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by rw [hR2]
  -- Sum over all `p ∈ z.primeFactors` and use `∑ p ≤ rad z`!
  rw [log_eq_sum_factorization_mul_log hz]
  have hsum_p : (∑ p ∈ z.primeFactors, (p : ℝ)) ≤ (rad z : ℝ) := by
    have hnat : ∑ p ∈ z.primeFactors, p ≤ rad z :=
      sum_le_prod_of_ge_two fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hnat
  calc ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ p ∈ z.primeFactors, ((K_pre * K_W) * (R : ℝ) ^ δ * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 * (p : ℝ)) :=
        Finset.sum_le_sum fun p hp => by linarith only [hper_prime p hp]
    _ = (K_pre * K_W) * (R : ℝ) ^ δ * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 * (∑ p ∈ z.primeFactors, (p : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (K_pre * K_W) * (R : ℝ) ^ δ * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 * (rad z : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_p (by positivity)
    _ ≤ (K_pre * K_W + 2) * (R : ℝ) ^ δ * (rad z : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by
        have hnn : 0 ≤ (R : ℝ) ^ δ * (rad z : ℝ) * (Real.log (max 2 (Real.log (M_val : ℝ)) + 2)) ^ 3 := by positivity
        linarith only [hnn]

/-- 보조 49.4 (`absorb_log_cube`):
`0 < δ ≤ 1 / 2`, `2 ≤ x`, `x ≤ A * (log (x + 2)) ^ 3` (`A ≥ 1`)이면
`x ≤ K_δ * A ^ (1 / (1 - δ))`! -/
private lemma absorb_log_cube {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2) :
    ∃ K_log : ℝ, 1 ≤ K_log ∧ ∀ (x A : ℝ), 2 ≤ x → 0 < A →
      x ≤ A * (Real.log (max 2 x + 2)) ^ 3 →
      x ≤ K_log * A ^ (1 / (1 - δ)) := by
  let η : ℝ := δ / 3
  have hη_pos : 0 < η := by dsimp only [η]; linarith only [hδ]
  let C_log : ℝ := (4 / η) ^ 3
  have hC_ge1 : 1 ≤ C_log := one_le_pow₀ (by
    rw [one_le_div hη_pos]; dsimp only [η]; linarith only [hδ_le])
  have h1δ_pos : 0 < 1 - δ := by linarith only [hδ_le]
  refine ⟨C_log ^ (1 / (1 - δ)), Real.one_le_rpow hC_ge1 (by positivity), ?_⟩
  intro x A hx hA hle
  have hx_pos : 0 < x := by linarith only [hx]
  have hmax : max 2 x = x := max_eq_right hx
  have hlog_bd : Real.log (max 2 x + 2) ≤ (4 / η) * x ^ η := by
    rw [hmax]
    have h1 := log_le_rpow_div_sub hη_pos (by linarith only [hx] : 0 < x + 2)
    have h2 : (x + 2) ^ η ≤ (2 * x) ^ η := Real.rpow_le_rpow (by linarith only [hx]) (by linarith only [hx]) hη_pos.le
    rw [Real.mul_rpow (by norm_num) hx_pos.le] at h2
    have h2η : (2 : ℝ) ^ η ≤ 2 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η]; linarith only [hδ_le])) (le_of_eq (Real.rpow_one 2))
    have hstep : (x + 2) ^ η ≤ 2 * x ^ η := by
      have := mul_le_mul_of_nonneg_right h2η (Real.rpow_nonneg hx_pos.le η); linarith only [h2, this]
    have hdiv := div_le_div_of_nonneg_right hstep hη_pos.le
    have h4 : 2 * x ^ η / η ≤ (4 / η) * x ^ η := by
      have : 0 ≤ x ^ η / η := by positivity
      linarith only [this, show 2 * x ^ η / η = 2 * (x ^ η / η) by ring, show (4 / η) * x ^ η = 4 * (x ^ η / η) by ring]
    linarith only [h1, hdiv, h4]
  have hcube : (Real.log (max 2 x + 2)) ^ 3 ≤ C_log * x ^ δ := by
    have hp := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [le_max_left 2 x])) hlog_bd 3
    rw [mul_pow, ← Real.rpow_natCast (x ^ η) 3, ← Real.rpow_mul hx_pos.le] at hp
    have h3η : η * ((3 : ℕ) : ℝ) = δ := by dsimp only [η]; push_cast; ring
    rw [h3η] at hp; exact hp
  have hred : x ^ (1 - δ) ≤ C_log * A := by
    have h1 := le_trans hle (mul_le_mul_of_nonneg_left hcube hA.le)
    have hsplit : x ^ (1 - δ) * x ^ δ = x := by rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
    conv_lhs at h1 => rw [← hsplit]
    have hrew : A * (C_log * x ^ δ) = (C_log * A) * x ^ δ := by ring
    rw [hrew] at h1
    exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hx_pos δ)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hred (by positivity : 0 ≤ 1 / (1 - δ))
  rw [← Real.rpow_mul hx_pos.le, mul_one_div_cancel h1δ_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hA.le] at hroot
  exact hroot

end CExpAbcBridges

/-! ## Section 3: 비대칭 $R^\varepsilon$ 정리 및 전역 Stewart–Yu $\frac{1}{3} + \varepsilon$ 세계 기록 -/

section GlobalOneThirdAbc

/-- **주 정리 49.5 (`unconditional_unbalanced_abc_exp_eps` — 비대칭 삼중쌍에 대한 임의의 $R^\varepsilon$ 상계)**:
임의의 $\varepsilon > 0$과 $\eta \in (0, 1)$에 대해, $a \le c^{1 - \eta}$ (즉 $\min(a, b) \le c^{1 - \eta}$)을
만족하는 **모든** 서로소 양의 정수 삼중쌍 $a + b = c$는
$$\log c \le K_{\varepsilon, \eta} \cdot \operatorname{rad}(a b c)^\varepsilon$$
를 만족한다! (지수 **$0 + \varepsilon$**, Stewart–Yu $1/3 + \varepsilon$을 지수적으로 초과!) -/
theorem unconditional_unbalanced_abc_exp_eps {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        (a : ℝ) ≤ (c : ℝ) ^ (1 - η) →
        Real.log (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ ε := by
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  let δ : ℝ := ε' / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [hε'_pos]
  have hδ_le : δ ≤ 1 / 2 := by have : ε' ≤ 1 := min_le_right ε 1; dsimp only [δ]; linarith only [this]
  obtain ⟨K_a, hKa1, hKa⟩ := c_exp_arch_gap_bound hδ_pos
  obtain ⟨K_log, hKlog1, hKlog⟩ := absorb_log_cube hδ_pos hδ_le
  let K_tot : ℝ := max 4 (K_log * (K_a / η) ^ (1 / (1 - δ)))
  refine ⟨K_tot, lt_of_lt_of_le (by norm_num) (le_max_left 4 _), ?_⟩
  intro a b c ha hb hcop habc ha_unbal
  set R : ℕ := rad (a * b * c)
  have hc2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hp.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpdvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hRε_ge : (R : ℝ) ^ ε' ≤ (R : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) hε'_le
  by_cases hlogc_small : Real.log (c : ℝ) < 2
  · have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ ε := Real.one_le_rpow (by linarith only [hR_r]) hε.le
    have hK4 : (4 : ℝ) ≤ K_tot := le_max_left 4 _
    nlinarith only [hlogc_small, hR1, hK4]
  push Not at hlogc_small
  -- From `a ≤ c^(1 - η)` and `log c ≥ 2`, deduce `a ≤ b` (or if `b < a`, `b ≤ c^(1-η)`? Wait: if `a ≤ c^(1-η)`, check `a ≤ b`!).
  -- Notice `a + b = c`. If `a > b`, then `c / 2 < a ≤ c^(1 - η)`, so `c^η < 2`, hence `log c < (log 2) / η`!
  by_cases hab : a ≤ b
  · have hrad_bc : rad (b * c) ≤ R := rad_le_of_dvd (Nat.mul_pos hb (by omega)) (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)) ⟨a, by ring⟩
    have hgap := hKa a b c R ha hb hab hcop habc hR_ge2 hrad_bc
    have hloga : Real.log (a : ℝ) ≤ (1 - η) * Real.log (c : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast ha) ha_unbal
      rwa [Real.log_rpow (by exact_mod_cast (by omega : 0 < c))] at h1
    have hη_logc : η * Real.log (c : ℝ) ≤
        K_a * (R : ℝ) ^ δ * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
      linarith only [hgap, hloga]
    have hlogc_le : Real.log (c : ℝ) ≤
        (K_a / η * (R : ℝ) ^ δ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
      rw [show K_a / η * (R : ℝ) ^ δ * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 =
          (K_a * (R : ℝ) ^ δ * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3) / η by ring,
          le_div_iff₀ hη]; linarith only [hη_logc]
    have habs := hKlog (Real.log (c : ℝ)) (K_a / η * (R : ℝ) ^ δ) hlogc_small (by positivity) hlogc_le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR_pos.le] at habs
    have hexp : δ * (1 / (1 - δ)) ≤ ε' := by
      have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
      rw [mul_one_div, div_le_iff₀ (by linarith only [hδ_le])]
      dsimp only [δ]; nlinarith only [hε'_pos, hε'_le1]
    have hR_le := le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) hexp) hRε_ge
    have hK_le : K_log * (K_a / η) ^ (1 / (1 - δ)) ≤ K_tot := le_max_right 4 _
    calc Real.log (c : ℝ) ≤ K_log * ((K_a / η) ^ (1 / (1 - δ)) * (R : ℝ) ^ (δ * (1 / (1 - δ)))) := habs
      _ = (K_log * (K_a / η) ^ (1 / (1 - δ))) * (R : ℝ) ^ (δ * (1 / (1 - δ))) := by ring
      _ ≤ K_tot * (R : ℝ) ^ ε := mul_le_mul hK_le hR_le (by positivity) (by linarith only [le_max_left 4 (K_log * (K_a / η) ^ (1 / (1 - δ)))])
  · -- If `b < a`, then `c / 2 < a ≤ c^(1 - η)`, so `c^η < 2`, hence `log c < (log 2) / η ≤ K_tot * R^ε`!
    push Not at hab
    have hc_half : (c : ℝ) / 2 ≤ (a : ℝ) := by
      have : c ≤ 2 * a := by omega
      have : (c : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast this
      linarith only [this]
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have hcη_le : (c : ℝ) ^ η ≤ 2 := by
      have h1 : (c : ℝ) / 2 ≤ (c : ℝ) ^ (1 - η) := le_trans hc_half ha_unbal
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hc_pos.le η)
      rw [← Real.rpow_add hc_pos, sub_add_cancel, Real.rpow_one] at h2
      have hrew : (c : ℝ) / 2 * (c : ℝ) ^ η = (c : ℝ) * ((c : ℝ) ^ η / 2) := by ring
      rw [hrew] at h2
      have h3 : (c : ℝ) ^ η / 2 ≤ 1 := le_of_mul_le_mul_left (by linarith only [h2]) hc_pos
      linarith only [h3]
    have hlogc_bd : Real.log (c : ℝ) ≤ 1 / η := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hc_pos η) hcη_le
      rw [Real.log_rpow hc_pos] at h1
      rw [le_div_iff₀ hη]; linarith only [h1, Real.log_two_lt_d9]
    have h1_le_Ka : (1 : ℝ) / η ≤ (K_a / η) ^ (1 / (1 - δ)) := by
      have h1η : (1 : ℝ) ≤ K_a / η := by
        rw [one_le_div hη]; linarith only [hKa1, hη1]
      have hexp1 : (1 : ℝ) ≤ 1 / (1 - δ) := by
        rw [one_le_div (by linarith only [hδ_le])]; linarith only [hδ_pos]
      calc (1 : ℝ) / η ≤ K_a / η := div_le_div_of_nonneg_right hKa1 hη.le
        _ = (K_a / η) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (K_a / η) ^ (1 / (1 - δ)) := Real.rpow_le_rpow_of_exponent_le h1η hexp1
    have hK_ge : 1 / η ≤ K_tot := le_trans (le_trans h1_le_Ka (le_mul_of_one_le_left (by positivity) hKlog1)) (le_max_right 4 _)
    have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ ε := Real.one_le_rpow (by linarith only [hR_r]) hε.le
    calc Real.log (c : ℝ) ≤ 1 / η := hlogc_bd
      _ ≤ K_tot := hK_ge
      _ ≤ K_tot * (R : ℝ) ^ ε := le_mul_of_one_le_right (by linarith only [le_max_left 4 (K_log * (K_a / η) ^ (1 / (1 - δ)))]) hR1

/-- **주 정리 49.6 (`unconditional_global_abc_exp_one_third` — Stewart–Yu 2001 무조건부 전역 $\frac{1}{3} + \varepsilon$ 세계 기록!!)**:
임의의 $\varepsilon > 0$에 대해 상수 $K_\varepsilon > 0$이 존재하여, $\omega(a), \omega(b), \omega(c)$에
어떠한 제한도 없는 **모든** 서로소 양의 정수 삼중쌍 $a + b = c$에 대해:
$$\log c \le K_\varepsilon \cdot \operatorname{rad}(a b c)^{\frac{1}{3} + \varepsilon}.$$ -/
theorem unconditional_global_abc_exp_one_third (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 3 + ε) := by
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  let δ : ℝ := ε' / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [hε'_pos]
  have hδ_le : δ ≤ 1 / 2 := by dsimp only [δ]; linarith only [hε'_le1]
  obtain ⟨K_unbal, hKu_pos, hKu⟩ := unconditional_unbalanced_abc_exp_eps (ε := ε') (η := 1 / 2) hε'_pos (by norm_num) (by norm_num)
  obtain ⟨K_p, hKp1, hKp⟩ := c_exp_padic_log_bound hδ_pos
  obtain ⟨K_log, hKlog1, hKlog⟩ := absorb_log_cube hδ_pos hδ_le
  let K_tot : ℝ := max (max 4 K_unbal) (K_log * (2 * K_p) ^ (1 / (1 - δ)))
  refine ⟨K_tot, lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 4 K_unbal) (le_max_left _ _)), ?_⟩
  intro a b c ha hb hcop habc
  set R : ℕ := rad (a * b * c)
  have hc2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hp.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpdvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hR_mono : (R : ℝ) ^ ((1 : ℝ) / 3 + ε') ≤ (R : ℝ) ^ ((1 : ℝ) / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε'_le])
  by_cases hlogc_small : Real.log (c : ℝ) < 2
  · have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3 + ε) := Real.one_le_rpow (by linarith only [hR_r]) (by positivity)
    have hK4 : (4 : ℝ) ≤ K_tot := le_trans (le_max_left 4 K_unbal) (le_max_left _ _)
    nlinarith only [hlogc_small, hR1, hK4]
  push Not at hlogc_small
  -- Case 1: Unbalanced (`a ≤ c^(1/2)` OR `b ≤ c^(1/2)`) ⇒ `log c ≤ K_unbal * R^ε' ≤ K_tot * R^(1/3 + ε)`!
  by_cases ha_unbal : (a : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) - 1 / 2)
  · have h1 := hKu a b c ha hb hcop habc ha_unbal
    have hR_up : (R : ℝ) ^ ε' ≤ (R : ℝ) ^ ((1 : ℝ) / 3 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε'_le])
    have hK_le : K_unbal ≤ K_tot := le_trans (le_max_right 4 K_unbal) (le_max_left _ _)
    exact le_trans h1 (mul_le_mul hK_le hR_up (by positivity) (by linarith only [hKu_pos, hK_le]))
  by_cases hb_unbal : (b : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) - 1 / 2)
  · have h1 := hKu b a c hb ha hcop.symm (by omega) hb_unbal
    rw [show b * a * c = a * b * c by ring] at h1
    have hR_up : (R : ℝ) ^ ε' ≤ (R : ℝ) ^ ((1 : ℝ) / 3 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε'_le])
    have hK_le : K_unbal ≤ K_tot := le_trans (le_max_right 4 K_unbal) (le_max_left _ _)
    exact le_trans h1 (mul_le_mul hK_le hR_up (by positivity) (by linarith only [hKu_pos, hK_le]))
  -- Case 2: Balanced (`c^(1/2) < a` AND `c^(1/2) < b`) ⇒ pick `z ∈ {a, b, c}` with `rad z ≤ R^(1/3)`!
  push Not at ha_unbal hb_unbal
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hlogc_2a : Real.log (c : ℝ) ≤ 2 * Real.log (a : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) ha_unbal
    rw [Real.log_rpow hc_pos] at h1; linarith only [h1]
  have hlogc_2b : Real.log (c : ℝ) ≤ 2 * Real.log (b : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hb_unbal
    rw [Real.log_rpow hc_pos] at h1; linarith only [h1]
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hrad_prod : (rad a : ℝ) * (rad b : ℝ) * (rad c : ℝ) = (R : ℝ) := by
    have hnat : rad a * rad b * rad c = R := by
      dsimp only [R]; rw [rad_mul_of_coprime (hcop_ac.mul_left hcop_bc), rad_mul_of_coprime hcop]
    exact_mod_cast hnat
  have hmin_rad : (rad a : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3) ∨
      (rad b : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3) ∨ (rad c : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3) := by
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    have h12 : (R : ℝ) ^ ((1 : ℝ) / 3) * (R : ℝ) ^ ((1 : ℝ) / 3) < (rad a : ℝ) * (rad b : ℝ) :=
      mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    have h123 : ((R : ℝ) ^ ((1 : ℝ) / 3) * (R : ℝ) ^ ((1 : ℝ) / 3)) * (R : ℝ) ^ ((1 : ℝ) / 3) <
        ((rad a : ℝ) * (rad b : ℝ)) * (rad c : ℝ) :=
      mul_lt_mul'' h12 h3 (by positivity) (by positivity)
    have hR1 : ((R : ℝ) ^ ((1 : ℝ) / 3) * (R : ℝ) ^ ((1 : ℝ) / 3)) * (R : ℝ) ^ ((1 : ℝ) / 3) = (R : ℝ) := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
      norm_num
    linarith only [h123, hR1, hrad_prod]
  have hlogc_step : Real.log (c : ℝ) ≤
      (2 * K_p * (R : ℝ) ^ ((1 : ℝ) / 3 + δ)) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
    have hRadd : (R : ℝ) ^ δ * (R : ℝ) ^ ((1 : ℝ) / 3) = (R : ℝ) ^ ((1 : ℝ) / 3 + δ) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have habc_pos : 1 ≤ a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) (by omega)
    have hrad_a : rad a ≤ R := rad_le_of_dvd ha habc_pos ⟨b * c, by ring⟩
    have hrad_b : rad b ≤ R := rad_le_of_dvd hb habc_pos ⟨a * c, by ring⟩
    have hrad_c : rad c ≤ R := rad_le_of_dvd (by omega) habc_pos ⟨a * b, by ring⟩
    have hrad_ab : rad (a * b) ≤ R := rad_le_of_dvd (Nat.mul_pos ha hb) habc_pos ⟨c, by ring⟩
    have hrad_ac : rad (a * c) ≤ R := rad_le_of_dvd (Nat.mul_pos ha (by omega)) habc_pos ⟨b, by ring⟩
    have hrad_bc : rad (b * c) ≤ R := rad_le_of_dvd (Nat.mul_pos hb (by omega)) habc_pos ⟨a, by ring⟩
    have hlogM_nn : 0 ≤ Real.log (max 2 (Real.log (c : ℝ)) + 2) :=
      Real.log_nonneg (by linarith only [le_max_left 2 (Real.log (c : ℝ))])
    rcases hmin_rad with hra | hrb | hrc
    · have hp_a := hKp b c a R c hb (by omega) ha hR_ge2 hc2 hcop_bc hcop.symm hcop_ac.symm hrad_bc hrad_a
        (by omega) le_rfl (Or.inr (Or.inr (by omega)))
      have h1 : Real.log (a : ℝ) ≤ K_p * (R : ℝ) ^ ((1 : ℝ) / 3 + δ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
        calc Real.log (a : ℝ) ≤ K_p * (R : ℝ) ^ δ * (rad a : ℝ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := hp_a
          _ ≤ K_p * (R : ℝ) ^ δ * (R : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by gcongr
          _ = K_p * ((R : ℝ) ^ δ * (R : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by ring
          _ = _ := by rw [hRadd]
      linarith only [hlogc_2a, h1]
    · have hp_b := hKp a c b R c ha (by omega) hb hR_ge2 hc2 hcop_ac hcop hcop_bc.symm hrad_ac hrad_b
        (by omega) le_rfl (Or.inr (Or.inr (by omega)))
      have h1 : Real.log (b : ℝ) ≤ K_p * (R : ℝ) ^ ((1 : ℝ) / 3 + δ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
        calc Real.log (b : ℝ) ≤ K_p * (R : ℝ) ^ δ * (rad b : ℝ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := hp_b
          _ ≤ K_p * (R : ℝ) ^ δ * (R : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by gcongr
          _ = K_p * ((R : ℝ) ^ δ * (R : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by ring
          _ = _ := by rw [hRadd]
      linarith only [hlogc_2b, h1]
    · have hp_c := hKp a b c R c ha hb (by omega) hR_ge2 hc2 hcop hcop_ac hcop_bc hrad_ab hrad_c
        (by omega) (by omega) (Or.inl (by exact_mod_cast habc))
      have h1 : Real.log (c : ℝ) ≤ K_p * (R : ℝ) ^ ((1 : ℝ) / 3 + δ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
        calc Real.log (c : ℝ) ≤ K_p * (R : ℝ) ^ δ * (rad c : ℝ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := hp_c
          _ ≤ K_p * (R : ℝ) ^ δ * (R : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by gcongr
          _ = K_p * ((R : ℝ) ^ δ * (R : ℝ) ^ ((1 : ℝ) / 3)) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by ring
          _ = _ := by rw [hRadd]
      have hnn : 0 ≤ K_p * (R : ℝ) ^ ((1 : ℝ) / 3 + δ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by positivity
      linarith only [h1, hnn]
  have habs := hKlog (Real.log (c : ℝ)) (2 * K_p * (R : ℝ) ^ ((1 : ℝ) / 3 + δ)) hlogc_small (by positivity) hlogc_step
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR_pos.le] at habs
  have hexp : ((1 : ℝ) / 3 + δ) * (1 / (1 - δ)) ≤ (1 : ℝ) / 3 + ε' := by
    rw [mul_one_div, div_le_iff₀ (by linarith only [hδ_le])]
    dsimp only [δ]; nlinarith only [hε'_pos, hε'_le1]
  have hR_le := le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) hexp) hR_mono
  have hK_le : K_log * (2 * K_p) ^ (1 / (1 - δ)) ≤ K_tot := le_max_right _ _
  calc Real.log (c : ℝ) ≤ K_log * ((2 * K_p) ^ (1 / (1 - δ)) * (R : ℝ) ^ (((1 : ℝ) / 3 + δ) * (1 / (1 - δ)))) := habs
    _ = (K_log * (2 * K_p) ^ (1 / (1 - δ))) * (R : ℝ) ^ (((1 : ℝ) / 3 + δ) * (1 / (1 - δ))) := by ring
    _ ≤ K_tot * (R : ℝ) ^ ((1 : ℝ) / 3 + ε) := mul_le_mul hK_le hR_le (by positivity)
        (le_trans (by norm_num) (le_trans (le_max_left 4 K_unbal) (le_max_left _ _)))

/-- **주 정리 49.7 (`unconditional_global_frey_szpiro_exp_one_third`)**:
모든 서로소 양의 정수 삼중쌍 $a + b = c$의 Frey–Hellegouarch 타원곡선 $E_{a,b}$에 대한
무조건부 전역 **$\frac{1}{3} + \varepsilon$** Frey–Szpiro 상계! -/
theorem unconditional_global_frey_szpiro_exp_one_third (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          K * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((1 : ℝ) / 3 + ε)) := by
  obtain ⟨K0, hK0pos, hK0⟩ := unconditional_global_abc_exp_one_third ε hε
  refine ⟨6 * K0 + 14, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hmain := hK0 a b c ha hb hcop habc
  rw [freyCurve_rad_Δ_eq ha hb hcop habc]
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
    have hc1 : 1 ≤ c := by omega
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
  have hR1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) ^ ((1 : ℝ) / 3 + ε) :=
    Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (rad_pos (a * b * c)).ne') (by positivity)
  linarith only [hlog_max, hlog110k, hmain, hR1]

end GlobalOneThirdAbc

end AbcResearch
