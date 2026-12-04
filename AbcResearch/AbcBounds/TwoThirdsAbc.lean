import Mathlib
import AbcResearch.AbcBounds.SublinearAbc
import AbcResearch.Baker.ZeroLogBNArchimedeanBaker

/-!
# 모듈 44: 무조건부 전역 $\frac{2}{3} + \varepsilon$ `abc` 및 Frey–Szpiro 정리 (`TwoThirdsAbc`)

이 모듈은 모듈 42 (`SublinearAbc`: 전역 $\frac{3}{4} + \varepsilon$)와
모듈 43 (`ZeroLogBNArchimedeanBaker`: 무-$(\log B)^n$ 아르키메데스 슬랩–에르미트 Baker 정리)을
결합하여, **Stewart–Yu (1991) 수준의 무조건부 전역 $\frac{2}{3} + \varepsilon$ `abc` 상계**를
`sorry` / `admit` / 커스텀 `axiom` 없이 증명한다!

## 핵심 성과 (`sorry` 0개, 표준 공리만 사용)
1. **`unconditional_global_abc_exp_two_thirds`**:
   $$\forall \varepsilon > 0,\ \exists K > 0,\ \forall a, b, c \ge 1,\ \gcd(a,b)=1,\ a + b = c \implies
     \log c \le K \cdot \operatorname{rad}(a b c)^{\frac{2}{3} + \varepsilon}.$$
2. **`unconditional_global_frey_szpiro_exp_two_thirds`**:
   모든 서로소 $a + b = c$의 Frey–Hellegouarch 타원곡선 $E_{a,b}$에 대해:
   $$\log \max\!\bigl(|\Delta(E_{a,b})|,\, |c_4(E_{a,b})|^3\bigr)
     \le K \cdot \operatorname{rad}(\Delta(E_{a,b}))^{\frac{2}{3} + \varepsilon}.$$
-/

namespace AbcResearch

open Nat Finset
open scoped Classical

/-! ## Section 1: 아르키메데스 Baker 앞계수 흡수 및 `log(c/a)` 상계 -/

section ArchimedeanAbcBridge

private noncomputable irreducible_def twoPow170 : ℝ := (2 : ℝ) ^ 170

private lemma twoPow170_eq : twoPow170 = (2 : ℝ) ^ 170 := twoPow170_def

private lemma twoPow170_ge_one : 1 ≤ twoPow170 := by
  rw [twoPow170_def]; exact one_le_pow₀ (by norm_num)

/-- 보조: 임의의 지수 상수 `2^(170 * n + 20)`도 `T = exp(√(log R))` 분할에서 `K * R ^ δ`로 흡수된다! -/
lemma two_pow_170_primeFactors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (m R : ℕ), 2 ≤ R → rad m ≤ R →
      (2 : ℝ) ^ (170 * m.primeFactors.card + 20) ≤ K * (R : ℝ) ^ δ := by
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith only [hδ]
  have hC1 : 1 ≤ twoPow170 := twoPow170_ge_one
  have hC_pos : 0 < twoPow170 := by linarith only [hC1]
  obtain ⟨K_fact, hK_fact1, hK_fact⟩ := const_pow_le_const_mul_factorial_rpow hC1 hη_pos
  obtain ⟨K_C, hK_C1, hK_C⟩ :=
    exp_sqrt_log_mul_log_le_rpow (C := Real.log twoPow170) (δ := η) (Real.log_nonneg hC1) hη_pos
  refine ⟨(2 : ℝ) ^ 20 * K_fact * K_C, by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 20 * K_fact := by nlinarith only [h1, hK_fact1]
    nlinarith only [h2, hK_C1], ?_⟩
  intro m R hR hle
  set T : ℝ := Real.exp (Real.sqrt (Real.log (R : ℝ)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_r])
  have hlog4_ge1 : 1 ≤ Real.log (4 * Real.log (R : ℝ) + 4) := by
    have h4 : Real.exp 1 ≤ 4 * Real.log (R : ℝ) + 4 := by linarith only [hlogR_pos, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  set Sset := Finset.filter (fun p : ℕ => (p : ℝ) ≤ T) m.primeFactors
  set Lset := Finset.filter (fun p : ℕ => T < (p : ℝ)) m.primeFactors
  let s : ℕ := Sset.card
  let ℓ : ℕ := Lset.card
  have hsum_card : s + ℓ = m.primeFactors.card := by
    have hnot : Lset = Finset.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ T)) m.primeFactors := by
      ext p; simp only [Lset, Finset.mem_filter, not_le]
    dsimp only [s, ℓ]; rw [hnot]
    have h := Finset.sum_filter_add_sum_filter_not m.primeFactors (fun p : ℕ => (p : ℝ) ≤ T) (fun _ => (1 : ℕ))
    simpa [Sset] using h
  have hs_fact : s.factorial ≤ smoothPart m T :=
    card_fact_le_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hℓ_le : (ℓ : ℝ) ≤ Real.sqrt (Real.log (R : ℝ)) := card_large_primeFactors_le_sqrt_log hR hle
  have hCs : twoPow170 ^ s ≤ K_fact * (R : ℝ) ^ η := by
    have h1 := hK_fact s
    have h2 : (s.factorial : ℝ) ^ η ≤ (R : ℝ) ^ η :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (le_trans hs_fact (le_trans (smoothPart_le_rad m T) hle))) hη_pos.le
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hCℓ : twoPow170 ^ ℓ ≤ K_C * (R : ℝ) ^ η := by
    have h1 : twoPow170 ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log twoPow170) := by
      rw [← Real.exp_log (pow_pos hC_pos ℓ), Real.log_pow]
    rw [h1]
    have h2 : (ℓ : ℝ) * Real.log twoPow170 ≤ Real.log twoPow170 * Real.sqrt (Real.log (R : ℝ)) *
        Real.log (4 * Real.log (R : ℝ) + 4) := by
      have hlogC_nn : 0 ≤ Real.log twoPow170 := Real.log_nonneg hC1
      have ha : (ℓ : ℝ) * Real.log twoPow170 ≤ Real.log twoPow170 * Real.sqrt (Real.log (R : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hℓ_le hlogC_nn; linarith only [this]
      exact le_trans ha (le_mul_of_one_le_right (by positivity) hlog4_ge1)
    exact le_trans (Real.exp_le_exp.mpr h2) (hK_C (R : ℝ) hR_r)
  have hadd : (R : ℝ) ^ η * (R : ℝ) ^ η = (R : ℝ) ^ δ := by
    rw [← Real.rpow_add hR_pos]; congr 1; dsimp only [η]; ring
  calc (2 : ℝ) ^ (170 * m.primeFactors.card + 20)
      = (2 : ℝ) ^ 20 * (twoPow170 ^ s * twoPow170 ^ ℓ) := by
        rw [← pow_add, hsum_card, twoPow170_eq, ← pow_mul, pow_add]; ring
    _ ≤ (2 : ℝ) ^ 20 * ((K_fact * (R : ℝ) ^ η) * (K_C * (R : ℝ) ^ η)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hCs hCℓ (by positivity) (by positivity)) (by positivity)
    _ = ((2 : ℝ) ^ 20 * K_fact * K_C) * ((R : ℝ) ^ η * (R : ℝ) ^ η) := by ring
    _ = ((2 : ℝ) ^ 20 * K_fact * K_C) * (R : ℝ) ^ δ := by rw [hadd]

/-- **정리 44.1 (`log_arch_gap_bound` — 무-$(\log B)^n$ 아르키메데스 간격 상계)**:
서로소 양의 정수 `a ≤ b`, `a + b = c` (`R ≥ 2`, `rad (b * c) ≤ R`, `c ≥ 2`)에 대해:
$$\log c \le \log a + K_\delta \cdot R^\delta \cdot \operatorname{smoothPart}(b c, T) \cdot (\log(\max(2, \log c) + 2))^3.$$ -/
theorem log_arch_gap_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (a b c R : ℕ),
      1 ≤ a → 1 ≤ b → a ≤ b → a.Coprime b → a + b = c → 2 ≤ R → rad (b * c) ≤ R →
      let T := Real.exp (Real.sqrt (Real.log (R : ℝ)))
      Real.log (c : ℝ) ≤ Real.log (a : ℝ) +
        K * (R : ℝ) ^ δ * (smoothPart (b * c) T : ℝ) *
          (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
  obtain ⟨K_pre, hK_pre1, hK_pre⟩ := baker_prefactor_le_smoothPart_rpow (δ := δ / 3) (by linarith only [hδ])
  obtain ⟨K_170, hK_170_1, hK_170⟩ := two_pow_170_primeFactors_le_rpow (δ := δ / 3) (by linarith only [hδ])
  obtain ⟨K_W, hK_W1, hK_W⟩ := baker_W_cube_le (δ := δ / 3) (by linarith only [hδ])
  refine ⟨K_pre * K_170 * K_W + 2, by
    have : 0 < K_pre * K_170 * K_W := by positivity
    linarith only [this], ?_⟩
  intro a b c R ha hb hab hcop habc hR hrad_bc T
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
    have hmem : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpdvd b, by positivity⟩
    exact Finset.card_pos.mpr ⟨p, hmem⟩
  let e : Fin n ≃ {p // p ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q : Fin n → ℕ := fun i => (e i).val
  have hq_prime : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).property
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hq_prime i).two_le
  have hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j) := fun i j hij => by
    have hne : q i ≠ q j := fun heq => hij (e.injective (Subtype.ext heq))
    exact (Nat.coprime_primes (hq_prime i) (hq_prime j)).mpr hne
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
      dsimp only [rad]; push_cast
      gcongr with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      linarith only [Real.log_le_sub_one_of_pos hp_pos]
    have h2 : (rad (b * c) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrad_bc
    nlinarith only [h1, h2, hM_bd, hR_pos]
  let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (bv i).natAbs)
  have hB_le : (B : ℝ) ≤ 4 * max 2 (Real.log (c : ℝ)) := by
    have hsup : ∀ i : Fin n, ((bv i).natAbs : ℝ) ≤ 4 * max 2 (Real.log (c : ℝ)) := fun i => by
      have hc_f := factorization_le_two_log (m := c) (p := q i) (by omega)
      have hb_f := factorization_le_two_log (m := b) (p := q i) hb
      have hb_log : Real.log (b : ℝ) ≤ Real.log (c : ℝ) :=
        Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c))
      have habs : ((bv i).natAbs : ℝ) ≤ (c.factorization (q i) : ℝ) + (b.factorization (q i) : ℝ) := by
        have : (bv i).natAbs ≤ c.factorization (q i) + b.factorization (q i) := by dsimp only [bv]; omega
        exact_mod_cast this
      have hM_le : Real.log (c : ℝ) ≤ max 2 (Real.log (c : ℝ)) := le_max_right 2 _
      linarith only [habs, hc_f, hb_f, hb_log, hM_le]
    have hB_nat : (B : ℝ) ≤ max 1 (4 * max 2 (Real.log (c : ℝ))) := by
      dsimp only [B]; rw [Nat.cast_max, Nat.cast_one]
      refine max_le (le_max_left 1 _) (le_trans ?_ (le_max_right 1 _))
      have hle_sup : (Finset.univ.sup fun i : Fin n => (bv i).natAbs) ≤ ⌊4 * max 2 (Real.log (c : ℝ))⌋₊ :=
        Finset.sup_le fun i _ => Nat.le_floor (hsup i)
      exact le_trans (by exact_mod_cast hle_sup) (Nat.floor_le (by positivity))
    have h1 : (1 : ℝ) ≤ 4 * max 2 (Real.log (c : ℝ)) := by linarith only [hM_bd]
    rw [max_eq_right h1] at hB_nat; exact hB_nat
  have hn_le : (n : ℝ) ≤ 2 * Real.log (R : ℝ) + 1 := by
    have h1 := card_primeFactors_le_two_log (m := b * c)
    have h2 := Real.log_le_log (Nat.cast_pos.mpr (rad_pos (b * c))) (Nat.cast_le.mpr hrad_bc)
    dsimp only [n, S]; linarith only [h1, h2]
  -- Apply `sharpened_archimedean_n_log_baker`!
  have hbaker := sharpened_archimedean_n_log_baker hn1 hq2 hq_cop hbv_ne
  dsimp only at hbaker
  rw [hsum_eq] at hbaker
  -- Upper bound `|log c - log b| = log(c / b) ≤ 2 * a / c`!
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
      nlinarith only [hc2b, show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg a]
    linarith only [h1, hsub_eq, h2]
  have hlog_ineq : Real.log (c : ℝ) - Real.log (a : ℝ) - Real.log 2 ≤
      (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        Ω * (Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by
    have hcomb := le_trans hbaker hgap_ub
    have hlog := Real.log_le_log (Real.exp_pos _) hcomb
    rw [Real.log_exp, Real.log_div (by positivity) (by exact_mod_cast (by omega : c ≠ 0)),
        Real.log_mul (by norm_num) (by exact_mod_cast (by omega : a ≠ 0))] at hlog
    linarith only [hlog]
  -- Bound the RHS using `hK_pre`, `hK_170`, `hK_W` (with `p = 1 ≤ R`)!
  have hW_bd : (Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 ≤
      K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
    have h1 := hK_W R (max 2 (Real.log (c : ℝ))) 1 Ω B n hR hM_bd (by omega) hΩ_pos hΩ_le hB_le hn_le
    simpa only [Nat.cast_one, one_mul] using h1
  have hpre_bd := hK_pre (b * c) R 0 hR hrad_bc (by norm_num)
  simp only [Nat.add_zero] at hpre_bd
  rw [← hΩ_eq] at hpre_bd
  have h170_bd := hK_170 (b * c) R hR hrad_bc
  have hR3 : (R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3) = (R : ℝ) ^ δ := by
    rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
  have hRHS_bd : (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        Ω * (Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 ≤
      (K_pre * K_170 * K_W) * (R : ℝ) ^ δ * (smoothPart (b * c) T : ℝ) *
        (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
    have h2split : (2 : ℝ) ^ (420 * n + 120) = (2 : ℝ) ^ (170 * n + 20) * (2 : ℝ) ^ (250 * n + 100) := by
      rw [← pow_add]; congr 1; omega
    have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hmul1 : (2 : ℝ) ^ (170 * n + 20) * ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n *
          (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) ≤
        (K_170 * (R : ℝ) ^ (δ / 3)) * (K_pre * (R : ℝ) ^ (δ / 3) * (smoothPart (b * c) T : ℝ)) :=
      mul_le_mul h170_bd hpre_bd
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (pow_nonneg hLn_nn _)) hΩ_pos.le)
        (by positivity)
    have hW_nn : 0 ≤ Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2 := by
      have h1 : 0 ≤ Real.log (Ω * (B : ℝ) + 2) := by
        refine Real.log_nonneg ?_
        have h0 : 0 ≤ Ω * (B : ℝ) := by positivity
        linarith only [h0]
      have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith only [h1, h2]
    have hmul2 := mul_le_mul hmul1 hW_bd (pow_nonneg hW_nn 3) (by positivity)
    calc (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          Ω * (Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3
        = ((2 : ℝ) ^ (170 * n + 20) * ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n *
            (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω)) *
          (Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2) ^ 3 := by rw [h2split]; ring
      _ ≤ (K_170 * (R : ℝ) ^ (δ / 3)) * (K_pre * (R : ℝ) ^ (δ / 3) * (smoothPart (b * c) T : ℝ)) *
          (K_W * (R : ℝ) ^ (δ / 3) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3) := hmul2
      _ = (K_pre * K_170 * K_W) * ((R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3) * (R : ℝ) ^ (δ / 3)) *
          (smoothPart (b * c) T : ℝ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by ring
      _ = _ := by rw [hR3]
  have hlog2_le : Real.log 2 ≤ 2 * (R : ℝ) ^ δ * (smoothPart (b * c) T : ℝ) *
      (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
    have hlog2_1 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ δ := Real.one_le_rpow (by linarith only [hR_r]) hδ.le
    have hS1 : (1 : ℝ) ≤ (smoothPart (b * c) T : ℝ) := by exact_mod_cast smoothPart_pos (b * c) T
    have hM1 : (1 : ℝ) ≤ (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := one_le_pow₀ hlogM_ge1
    have h1 : (1 : ℝ) ≤ (R : ℝ) ^ δ * (smoothPart (b * c) T : ℝ) := by nlinarith only [hR1, hS1]
    have h2 : (1 : ℝ) ≤ (R : ℝ) ^ δ * (smoothPart (b * c) T : ℝ) * (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3 := by
      nlinarith only [h1, hM1]
    linarith only [hlog2_1, h2]
  linarith only [hlog_ineq, hRHS_bd, hlog2_le]

end ArchimedeanAbcBridge

/-! ## Section 2: 주 정리 — 무조건부 전역 `2/3 + ε` `abc` 및 Frey–Szpiro 정리 -/

section GlobalTwoThirdsAbc

/-- **주 정리 44.2 (`unconditional_global_abc_exp_two_thirds` — Stewart–Yu 1991 전역 `2/3 + ε` `abc` 정리)**:
$\omega(a), \omega(b), \omega(c)$에 어떠한 제한도 없는 **모든** 서로소 양의 정수 삼중쌍 $a + b = c$에 대해:
$$\forall \varepsilon > 0,\ \exists K > 0,\quad \log c \le K \cdot \operatorname{rad}(a b c)^{\frac{2}{3} + \varepsilon}.$$
(대칭 3-중 곱 $(X) \cdot (Y) \cdot (A')$에서 $S_a^2 S_b^2 S_c^2 L_a L_b L_c \le R^2$!) -/
theorem unconditional_global_abc_exp_two_thirds (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ K * ((rad (a * b * c) : ℝ) ^ ((2 : ℝ) / 3 + ε)) := by
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  let δ : ℝ := ε' / 5
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hε'_pos]
  have hδ_le : δ ≤ 1 / 5 := by dsimp only [δ]; linarith only [hε'_le1]
  obtain ⟨K_p, hK_p1, hK_p⟩ := log_bound_pure_primes (δ := δ) hδ
  obtain ⟨K_a, hK_a1, hK_a⟩ := log_arch_gap_bound (δ := δ) hδ
  -- Absorb `M_log ^ 3 = (log(max 2 (log c) + 2)) ^ 9 ≤ K_log * (log c) ^ δ`!
  let η_c : ℝ := δ / 9
  have hηc_pos : 0 < η_c := by dsimp only [η_c]; linarith only [hδ]
  let K_log : ℝ := (4 / η_c) ^ 9
  let K_core : ℝ := (2 * K_p ^ 2 * (K_p + K_a) * K_log) ^ ((1 : ℝ) / (3 - δ))
  let K_tot : ℝ := max 4 K_core
  refine ⟨K_tot, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left 4 _), ?_⟩
  suffices hsym : ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a ≤ b → a.Coprime b → a + b = c →
      Real.log (c : ℝ) ≤ K_tot * ((rad (a * b * c) : ℝ) ^ ((2 : ℝ) / 3 + ε')) by
    intro a b c ha hb hcop habc
    have hR1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (rad_pos (a * b * c)).ne'
    have hexp_le : (rad (a * b * c) : ℝ) ^ ((2 : ℝ) / 3 + ε') ≤ (rad (a * b * c) : ℝ) ^ ((2 : ℝ) / 3 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by linarith only [hε'_le])
    have hK_pos : 0 ≤ K_tot := le_trans (by norm_num) (le_max_left 4 _)
    by_cases hab : a ≤ b
    · exact le_trans (hsym a b c ha hb hab hcop habc) (mul_le_mul_of_nonneg_left hexp_le hK_pos)
    · have h1 := hsym b a c hb ha (by omega) hcop.symm (by omega)
      have heq : b * a * c = a * b * c := by ring
      rw [heq] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hexp_le hK_pos)
  intro a b c ha hb hab hcop habc
  have hc2 : 2 ≤ c := by omega
  set R : ℕ := rad (a * b * c)
  have hR_ge2 : 2 ≤ R := by
    have h2dvd : 2 ∣ a * b * c := by
      rcases Nat.even_or_odd a with ⟨ka, hka⟩ | ⟨ka, hka⟩
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨ka, by omega⟩ b) c
      · rcases Nat.even_or_odd b with ⟨kb, hkb⟩ | ⟨kb, hkb⟩
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨kb, by omega⟩ a) c
        · exact dvd_mul_of_dvd_right ⟨ka + kb + 1, by omega⟩ (a * b)
    have hmem : 2 ∈ (a * b * c).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by positivity⟩
    exact Nat.le_of_dvd (rad_pos (a * b * c)) (Finset.dvd_prod_of_mem id hmem)
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  by_cases hlogc_small : Real.log (c : ℝ) ≤ 2
  · have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ ((2 : ℝ) / 3 + ε') := Real.one_le_rpow (by linarith only [hR_r]) (by positivity)
    have hK4 : 4 ≤ K_tot := le_max_left 4 _
    nlinarith only [hlogc_small, hR1, hK4]
  push Not at hlogc_small
  have hlogc_pos : 0 < Real.log (c : ℝ) := by linarith only [hlogc_small]
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hab_ge1 : 1 ≤ a * b := Nat.mul_pos ha hb
  have hac_ge1 : 1 ≤ a * c := Nat.mul_pos ha (by omega)
  have hbc_ge1 : 1 ≤ b * c := Nat.mul_pos hb (by omega)
  have habc_ge1 : 1 ≤ a * b * c := Nat.mul_pos hab_ge1 (by omega)
  have hrad_a : rad a ≤ R := rad_le_of_dvd ha habc_ge1 (dvd_mul_of_dvd_left (dvd_mul_right a b) c)
  have hrad_b : rad b ≤ R := rad_le_of_dvd hb habc_ge1 (dvd_mul_of_dvd_left (dvd_mul_left b a) c)
  have hrad_c : rad c ≤ R := rad_le_of_dvd (by omega) habc_ge1 (dvd_mul_left c (a * b))
  have hrad_ab : rad (a * b) ≤ R := rad_le_of_dvd hab_ge1 habc_ge1 (dvd_mul_right (a * b) c)
  have hrad_ac : rad (a * c) ≤ R := rad_le_of_dvd hac_ge1 habc_ge1 ⟨b, by ring⟩
  have hrad_bc : rad (b * c) ≤ R := rad_le_of_dvd hbc_ge1 habc_ge1 ⟨a, by ring⟩
  set T : ℝ := Real.exp (Real.sqrt (Real.log (R : ℝ)))
  set Sa : ℝ := (smoothPart a T : ℝ)
  set La : ℝ := (largePart a T : ℝ)
  set Sb : ℝ := (smoothPart b T : ℝ)
  set Lb : ℝ := (largePart b T : ℝ)
  set Sc : ℝ := (smoothPart c T : ℝ)
  set Lc : ℝ := (largePart c T : ℝ)
  have hSa_ge1 : 1 ≤ Sa := by dsimp only [Sa]; exact_mod_cast smoothPart_pos a T
  have hLa_ge1 : 1 ≤ La := by dsimp only [La]; exact_mod_cast largePart_pos a T
  have hSb_ge1 : 1 ≤ Sb := by dsimp only [Sb]; exact_mod_cast smoothPart_pos b T
  have hLb_ge1 : 1 ≤ Lb := by dsimp only [Lb]; exact_mod_cast largePart_pos b T
  have hSc_ge1 : 1 ≤ Sc := by dsimp only [Sc]; exact_mod_cast smoothPart_pos c T
  have hLc_ge1 : 1 ≤ Lc := by dsimp only [Lc]; exact_mod_cast largePart_pos c T
  have hR_prod : Sa * La * Sb * Lb * Sc * Lc = (R : ℝ) := by
    have hnat : smoothPart a T * largePart a T * (smoothPart b T * largePart b T) *
        (smoothPart c T * largePart c T) = R := by
      rw [smoothPart_mul_largePart, smoothPart_mul_largePart, smoothPart_mul_largePart]
      dsimp only [R]; rw [rad_mul_of_coprime (hcop_ac.mul_left hcop_bc), rad_mul_of_coprime hcop]
    have hr : ((smoothPart a T * largePart a T * (smoothPart b T * largePart b T) *
        (smoothPart c T * largePart c T) : ℕ) : ℝ) = (R : ℝ) := by exact_mod_cast hnat
    push_cast at hr; dsimp only [Sa, La, Sb, Lb, Sc, Lc]; linarith only [hr]
  have hlogc_le_2logb : Real.log (c : ℝ) ≤ 2 * Real.log (b : ℝ) := by
    have hc2b : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) hc2b
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega : b ≠ 0))] at h1
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    linarith only [h1, hlog2_lt1, hlogc_small]
  set M_log : ℝ := (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 3
  have hMlog3 : M_log ^ 3 ≤ K_log * (Real.log (c : ℝ)) ^ δ := by
    have hmax_eq : max 2 (Real.log (c : ℝ)) = Real.log (c : ℝ) := max_eq_right hlogc_small.le
    have hbase : Real.log (max 2 (Real.log (c : ℝ)) + 2) ≤ (4 / η_c) * (Real.log (c : ℝ)) ^ η_c := by
      rw [hmax_eq]
      have h1 := log_le_rpow_div_sub hηc_pos (by linarith only [hlogc_pos] : 0 < Real.log (c : ℝ) + 2)
      have h2 : (Real.log (c : ℝ) + 2) ^ η_c ≤ (2 * Real.log (c : ℝ)) ^ η_c :=
        Real.rpow_le_rpow (by linarith only [hlogc_pos]) (by linarith only [hlogc_small]) hηc_pos.le
      rw [Real.mul_rpow (by norm_num) hlogc_pos.le] at h2
      have h2η : (2 : ℝ) ^ η_c ≤ 2 := by
        calc (2 : ℝ) ^ η_c ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η_c]; linarith only [hδ_le])
          _ = 2 := Real.rpow_one 2
      have hstep : (Real.log (c : ℝ) + 2) ^ η_c ≤ 2 * (Real.log (c : ℝ)) ^ η_c := by
        have := mul_le_mul_of_nonneg_right h2η (Real.rpow_nonneg hlogc_pos.le η_c); linarith only [h2, this]
      have hdiv := div_le_div_of_nonneg_right hstep hηc_pos.le
      have h4 : 2 * (Real.log (c : ℝ)) ^ η_c / η_c ≤ (4 / η_c) * (Real.log (c : ℝ)) ^ η_c := by
        have : 0 ≤ (Real.log (c : ℝ)) ^ η_c / η_c := by positivity
        linarith only [this, show 2 * (Real.log (c : ℝ)) ^ η_c / η_c = 2 * ((Real.log (c : ℝ)) ^ η_c / η_c) by ring,
          show (4 / η_c) * (Real.log (c : ℝ)) ^ η_c = 4 * ((Real.log (c : ℝ)) ^ η_c / η_c) by ring]
      linarith only [h1, hdiv, h4]
    have hpow := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [le_max_left 2 (Real.log (c : ℝ))])) hbase 9
    rw [mul_pow] at hpow
    have h9 : ((Real.log (c : ℝ)) ^ η_c) ^ 9 = (Real.log (c : ℝ)) ^ δ := by
      rw [← Real.rpow_natCast ((Real.log (c : ℝ)) ^ η_c) 9, ← Real.rpow_mul hlogc_pos.le]
      congr 1; dsimp only [η_c]; push_cast; ring
    have hM9 : M_log ^ 3 = (Real.log (max 2 (Real.log (c : ℝ)) + 2)) ^ 9 := by dsimp only [M_log]; rw [← pow_mul]
    rw [hM9]; rw [h9] at hpow; exact hpow
  -- The 3 completely symmetric bounds `(X)`, `(Y)`, `(A')`!
  have hX : Real.log (c : ℝ) ≤ K_p * (R : ℝ) ^ δ * Sa * Sb * Lc * M_log := by
    have h1 := hK_p a b c R c ha hb (by omega) hR_ge2 hc2 hcop hcop_ac hcop_bc hrad_ab hrad_c
      (by omega) (by omega) (Or.inl (by exact_mod_cast habc))
    dsimp only at h1; rw [smoothPart_mul_of_coprime ha hb hcop] at h1
    push_cast at h1; dsimp only [Sa, Sb, Lc, M_log, T]; linarith only [h1]
  have hY : Real.log (c : ℝ) ≤ 2 * K_p * (R : ℝ) ^ δ * Sa * Sc * Lb * M_log := by
    have h1 := hK_p a c b R c ha (by omega) hb hR_ge2 hc2 hcop_ac hcop hcop_bc.symm hrad_ac hrad_b
      (by omega) le_rfl (Or.inr (Or.inr (by omega)))
    dsimp only at h1; rw [smoothPart_mul_of_coprime ha (by omega) hcop_ac] at h1
    push_cast at h1; dsimp only [Sa, Sc, Lb, M_log, T]; linarith only [h1, hlogc_le_2logb]
  have hA' : Real.log (c : ℝ) ≤ (K_p + K_a) * (R : ℝ) ^ δ * Sb * Sc * La * M_log := by
    have hWa : Real.log (a : ℝ) ≤ K_p * (R : ℝ) ^ δ * Sb * Sc * La * M_log := by
      have h1 := hK_p b c a R c hb (by omega) ha hR_ge2 hc2 hcop_bc hcop.symm hcop_ac.symm hrad_bc hrad_a
        (by omega) le_rfl (Or.inr (Or.inr (by omega)))
      dsimp only at h1; rw [smoothPart_mul_of_coprime hb (by omega) hcop_bc] at h1
      push_cast at h1; dsimp only [Sb, Sc, La, M_log, T]; linarith only [h1]
    have hArch : Real.log (c : ℝ) ≤ Real.log (a : ℝ) + K_a * (R : ℝ) ^ δ * Sb * Sc * M_log := by
      have h1 := hK_a a b c R ha hb hab hcop habc hR_ge2 hrad_bc
      dsimp only at h1; rw [smoothPart_mul_of_coprime hb (by omega) hcop_bc] at h1
      push_cast at h1; dsimp only [Sb, Sc, M_log, T]; linarith only [h1]
    have hArch_La : K_a * (R : ℝ) ^ δ * Sb * Sc * M_log ≤ K_a * (R : ℝ) ^ δ * Sb * Sc * La * M_log := by
      have hM_nn : 0 ≤ M_log := by
        dsimp only [M_log]; exact pow_nonneg (Real.log_nonneg (by linarith only [le_max_left 2 (Real.log (c : ℝ))])) 3
      have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ K_a * (R : ℝ) ^ δ * Sb * Sc) hLa_ge1
      exact mul_le_mul_of_nonneg_right h1 hM_nn
    linarith only [hWa, hArch, hArch_La]
  -- Multiply `(X) * (Y) * (A')`!
  have hpow3 : (Real.log (c : ℝ)) ^ 3 ≤
      2 * K_p ^ 2 * (K_p + K_a) * (R : ℝ) ^ (2 + 3 * δ) * M_log ^ 3 := by
    have hM_nn : 0 ≤ M_log := by
      dsimp only [M_log]; exact pow_nonneg (Real.log_nonneg (by linarith only [le_max_left 2 (Real.log (c : ℝ))])) 3
    have hm1 := mul_le_mul hX hY hlogc_pos.le (mul_nonneg (by positivity) hM_nn)
    have hm2 := mul_le_mul hm1 hA' hlogc_pos.le (mul_nonneg (mul_nonneg (by positivity) hM_nn) (mul_nonneg (by positivity) hM_nn))
    have hrad2 : Sa ^ 2 * Sb ^ 2 * Sc ^ 2 * La * Lb * Lc ≤ (R : ℝ) ^ 2 := by
      rw [← hR_prod]
      have hLa2 : La ≤ La ^ 2 := by nlinarith only [hLa_ge1]
      have hLb2 : Lb ≤ Lb ^ 2 := by nlinarith only [hLb_ge1]
      have hLc2 : Lc ≤ Lc ^ 2 := by nlinarith only [hLc_ge1]
      have h1 : La * Lb * Lc ≤ La ^ 2 * Lb ^ 2 * Lc ^ 2 :=
        mul_le_mul (mul_le_mul hLa2 hLb2 (by positivity) (by positivity)) hLc2 (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Sa ^ 2 * Sb ^ 2 * Sc ^ 2)
      have hrew : (Sa * La * Sb * Lb * Sc * Lc) ^ 2 = (Sa ^ 2 * Sb ^ 2 * Sc ^ 2) * (La ^ 2 * Lb ^ 2 * Lc ^ 2) := by ring
      linarith only [h2, hrew]
    have hR3 : (R : ℝ) ^ δ * (R : ℝ) ^ δ * (R : ℝ) ^ δ * (R : ℝ) ^ 2 = (R : ℝ) ^ (2 + 3 * δ) := by
      rw [← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
      congr 1; push_cast; ring
    calc (Real.log (c : ℝ)) ^ 3 = Real.log (c : ℝ) * Real.log (c : ℝ) * Real.log (c : ℝ) := by ring
      _ ≤ (K_p * (R : ℝ) ^ δ * Sa * Sb * Lc * M_log) *
            (2 * K_p * (R : ℝ) ^ δ * Sa * Sc * Lb * M_log) *
            ((K_p + K_a) * (R : ℝ) ^ δ * Sb * Sc * La * M_log) := hm2
      _ = 2 * K_p ^ 2 * (K_p + K_a) * ((R : ℝ) ^ δ * (R : ℝ) ^ δ * (R : ℝ) ^ δ) *
            (Sa ^ 2 * Sb ^ 2 * Sc ^ 2 * La * Lb * Lc) * M_log ^ 3 := by ring
      _ ≤ 2 * K_p ^ 2 * (K_p + K_a) * ((R : ℝ) ^ δ * (R : ℝ) ^ δ * (R : ℝ) ^ δ) *
            (R : ℝ) ^ 2 * M_log ^ 3 := by
            have h1 := mul_le_mul_of_nonneg_left hrad2
              (by positivity : 0 ≤ 2 * K_p ^ 2 * (K_p + K_a) * ((R : ℝ) ^ δ * (R : ℝ) ^ δ * (R : ℝ) ^ δ))
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hM_nn 3)
      _ = 2 * K_p ^ 2 * (K_p + K_a) * (R : ℝ) ^ (2 + 3 * δ) * M_log ^ 3 := by rw [← hR3]; ring
  -- Absorb `M_log ^ 3 ≤ K_log * (log c) ^ δ` and take `1 / (3 - δ)`-th root!
  have h3δ_pos : 0 < 3 - δ := by linarith only [hδ_le]
  have hpow3_red : (Real.log (c : ℝ)) ^ (3 - δ) ≤
      2 * K_p ^ 2 * (K_p + K_a) * K_log * (R : ℝ) ^ (2 + 3 * δ) := by
    have h1 := le_trans hpow3 (mul_le_mul_of_nonneg_left hMlog3
      (by positivity : 0 ≤ 2 * K_p ^ 2 * (K_p + K_a) * (R : ℝ) ^ (2 + 3 * δ)))
    have hpow_split : (Real.log (c : ℝ)) ^ (3 - δ) * (Real.log (c : ℝ)) ^ δ = (Real.log (c : ℝ)) ^ 3 := by
      rw [← Real.rpow_add hlogc_pos, sub_add_cancel, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← hpow_split] at h1
    have hrew : 2 * K_p ^ 2 * (K_p + K_a) * (R : ℝ) ^ (2 + 3 * δ) * (K_log * (Real.log (c : ℝ)) ^ δ) =
        (2 * K_p ^ 2 * (K_p + K_a) * K_log * (R : ℝ) ^ (2 + 3 * δ)) * (Real.log (c : ℝ)) ^ δ := by ring
    rw [hrew] at h1
    exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hlogc_pos δ)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hlogc_pos.le _) hpow3_red (by positivity : 0 ≤ 1 / (3 - δ))
  rw [← Real.rpow_mul hlogc_pos.le, mul_one_div_cancel h3δ_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR_pos.le] at hroot
  have hexp_le : (2 + 3 * δ) * (1 / (3 - δ)) ≤ (2 : ℝ) / 3 + ε' := by
    rw [mul_one_div, div_le_iff₀ h3δ_pos]
    dsimp only [δ]; nlinarith only [hε'_pos, hε'_le1]
  have hR_le : (R : ℝ) ^ ((2 + 3 * δ) * (1 / (3 - δ))) ≤ (R : ℝ) ^ ((2 : ℝ) / 3 + ε') :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) hexp_le
  have hK_le : (2 * K_p ^ 2 * (K_p + K_a) * K_log) ^ (1 / (3 - δ)) ≤ K_tot := le_max_right 4 _
  exact le_trans hroot (mul_le_mul hK_le hR_le (by positivity) (le_trans (by norm_num) (le_max_left 4 _)))

/-- **주 정리 44.3 (`unconditional_global_frey_szpiro_exp_two_thirds`)**:
모든 서로소 양의 정수 삼중쌍 $a + b = c$에 대응하는 Frey–Hellegouarch 타원곡선 $E_{a,b}$의
판별식 $\Delta(E_{a,b})$ 및 불변량 $c_4(E_{a,b})^3$에 대한 무조건부 전역 **$\frac{2}{3} + \varepsilon$** 상계! -/
theorem unconditional_global_frey_szpiro_exp_two_thirds (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          K * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((2 : ℝ) / 3 + ε)) := by
  obtain ⟨K0, hK0pos, hK0⟩ := unconditional_global_abc_exp_two_thirds ε hε
  refine ⟨6 * K0 + 14, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hmain := hK0 a b c ha hb hcop habc
  rw [freyCurve_rad_Δ_eq ha hb hcop habc]
  have hΔ_le : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (6 : ℕ) := by
    have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
      rw [freyCurve_Δ habc]
      have hEq : (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hEq, Int.natAbs_natCast]
    rw [hΔ_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have h1 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (c : ℝ) ^ 3 := by
      have habc_le := mul_le_mul_of_nonneg_right (mul_le_mul ha_le hb_le (Nat.cast_nonneg b) hc_nn) hc_nn
      linarith only [habc_le, show (c : ℝ) * (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 3 by ring]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2, show ((c : ℝ) ^ 3) ^ 2 = (c : ℝ) ^ 6 by ring]
  have hc4_le : (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤ 110592 * (c : ℝ) ^ (6 : ℕ) := by
    have hc4_eq : (freyCurve a b).c₄.natAbs = 16 * (a ^ 2 + a * b + b ^ 2) := by
      rw [freyCurve_c4]
      have hEq : (16 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2)) =
          ((16 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) := by push_cast; ring
      rw [hEq, Int.natAbs_natCast]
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
    have hΔ_le' : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 110592 * (c : ℝ) ^ (6 : ℕ) := by
      have hnn : (0 : ℝ) ≤ (c : ℝ) ^ (6 : ℕ) := by positivity
      linarith only [hΔ_le, hnn]
    exact max_le hΔ_le' hc4_le
  have hmax_pos : 0 < max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [freyCurve_Δ habc]
    have hne : (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2).natAbs ≠ 0 := by
      have hc1 : 1 ≤ c := by omega
      positivity
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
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
  have hR1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) ^ ((2 : ℝ) / 3 + ε) :=
    Real.one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (rad_pos (a * b * c)).ne') (by positivity)
  linarith only [hlog_max, hlog110k, hmain, hR1]

end GlobalTwoThirdsAbc

end AbcResearch
