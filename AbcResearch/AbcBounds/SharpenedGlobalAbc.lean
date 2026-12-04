import Mathlib
import AbcResearch.Core.InvAut
import AbcResearch.Core.MultivariatePadicEngine
import AbcResearch.Baker.SingleExpPadicBaker

/-!
# 모듈 30: 첨예화 무조건부 전역 abc 정리 — 지수 `162 → 7 + ε` (ω 제한 0개!) (`SharpenedGlobalAbc`)

## 핵심 수학적 도약 (100% 무조건부, `sorry` 0개, 표준 공리만 사용)
모듈 28B(`SingleExpPadicBaker`)를 블랙박스로 재사용하되,
1. **6줄 초등 팩토리얼 흡수 정리** (`const_pow_le_const_mul_factorial_rpow`):
   임의의 $C \ge 1, \delta > 0$에 대해 $C^n \le C^M \cdot (n!)^\delta$ ($M = \lceil C^{1/\delta} \rceil$),
2. **근기 곱 분해** $\operatorname{rad}(ab) \cdot \operatorname{rad}(c) = \operatorname{rad}(abc)$ ($R_1 R_2 = R$),
3. **$\Omega = \prod \log q_i \le K_\delta R_1^{2\delta}$** (초등 $\log q_i \le q_i^\delta / \delta$ + 팩토리얼 흡수),
4. **$\ell_p^n \le K_\delta R_1^{1 + 3\delta} R_2^\delta$** ($\log\log$-초등 상계 + `Real.pow_div_factorial_le_exp`),
5. **$W^{2n + 8} \le K_\delta R_1^{2 + \delta} R^{2\delta} (Y + 4)^\delta$** (임의 스케일 $\alpha = 4 / \delta$ 최적화!)

을 결합하여, 모듈 29의 지수 `162`를 **임의의 $\varepsilon > 0$에 대한 `7 + ε`**로 단숨에 23배 압축한다:

$$\forall \varepsilon > 0,\ \exists K > 0,\ \forall a, b, c \in \mathbb{N},\ 1 \le a \to 1 \le b \to \operatorname{Nat.Coprime}\ a\ b \to a + b = c \implies
  \log c \le K \cdot \operatorname{rad}(abc)^{7 + \varepsilon}!$$
-/

namespace AbcResearch

open Finset

/-! ## 1. 초등 팩토리얼 흡수 · 근기 곱 분해 · 로그-멱 보조정리 -/

/-- **보조정리 30.1 (`const_pow_le_const_mul_factorial_rpow`, 6줄 초등 팩토리얼 흡수)**:
임의의 `C ≥ 1`, `δ > 0`에 대해 상수 `K ≥ 1`이 존재하여 모든 `n : ℕ`에 대해
`C ^ n ≤ K * (n! : ℝ) ^ δ`! -/
theorem const_pow_le_const_mul_factorial_rpow {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, C ^ n ≤ K * (n.factorial : ℝ) ^ δ := by
  set M : ℕ := Nat.ceil (C ^ (1 / δ))
  refine ⟨C ^ M, one_le_pow₀ hC, ?_⟩
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Real.one_rpow, mul_one]
    exact one_le_pow₀ hC
  | succ k ih =>
    by_cases hk : k + 1 ≤ M
    · calc C ^ (k + 1) ≤ C ^ M := pow_le_pow_right₀ hC hk
        _ = C ^ M * 1 := (mul_one _).symm
        _ ≤ C ^ M * ((k + 1).factorial : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_left
              (Real.one_le_rpow (by exact_mod_cast Nat.factorial_pos (k + 1)) hδ.le)
              (by positivity)
    · have hM_lt : M < k + 1 := by omega
      have hC_le : C ≤ ((k + 1 : ℕ) : ℝ) ^ δ := by
        have h1 : C ^ (1 / δ) ≤ ((k + 1 : ℕ) : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast hM_lt.le)
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 hδ.le
        rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hδ.ne', Real.rpow_one] at h2
        exact h2
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      calc C ^ k * C ≤ (C ^ M * (k.factorial : ℝ) ^ δ) * ((k + 1 : ℕ) : ℝ) ^ δ :=
            mul_le_mul ih hC_le (by linarith) (by positivity)
        _ = C ^ M * (((k + 1 : ℕ) : ℝ) ^ δ * (k.factorial : ℝ) ^ δ) := by ring

/-- 보조: `x > 0, δ > 0`이면 `Real.log x ≤ x ^ δ / δ`. -/
private lemma log_le_rpow_div_sharp {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]; linarith

/-- 보조: `a + b = c`, `a.Coprime b`, `1 ≤ a, b`이면 `rad (a * b) * rad c = rad (a * b * c)`. -/
private lemma rad_ab_mul_rad_c_eq {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (habc : a + b = c) :
    rad (a * b) * rad c = rad (a * b * c) := by
  have hcop_ac : Nat.Coprime a c := by
    rw [← habc, add_comm]; exact (Nat.coprime_add_self_left.mpr hcop.symm).symm
  have hcop_bc : Nat.Coprime b c := by
    rw [← habc]; exact (Nat.coprime_add_self_left.mpr hcop).symm
  have hcop_abc : Nat.Coprime (a * b) c := hcop_ac.mul_left hcop_bc
  have hdisj : Disjoint (a * b).primeFactors c.primeFactors :=
    Nat.Coprime.disjoint_primeFactors hcop_abc
  have hunion : (a * b * c).primeFactors = (a * b).primeFactors ∪ c.primeFactors :=
    Nat.primeFactors_mul (by positivity) (by omega)
  dsimp only [rad]
  rw [hunion, Finset.prod_union hdisj]

/-- 보조: 서로 다른 소수 `n`개의 곱은 `n!` 이상. -/
private lemma prod_strictMono_primes_ge_fact {n : ℕ} {q : Fin n → ℕ}
    (hmono : StrictMono q) (hprime : ∀ i, (q i).Prime) :
    n.factorial ≤ ∏ i : Fin n, q i := by
  have hge : ∀ i : Fin n, i.val + 2 ≤ q i := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact (hprime ⟨0, hk⟩).two_le
    | succ k ih =>
      have hlt : q ⟨k, by omega⟩ < q ⟨k + 1, hk⟩ := hmono (by simp [Fin.lt_def])
      have hk_le : k + 2 ≤ q ⟨k, by omega⟩ := ih (by omega)
      change k + 1 + 2 ≤ q ⟨k + 1, hk⟩
      omega
  have hprod : ∀ m : ℕ, ∏ i : Fin m, (i.val + 1) = m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc, Nat.factorial_succ, ← ih]
      simp [mul_comm]
  rw [← hprod n]
  exact Finset.prod_le_prod' fun i _ => by have := hge i; omega

/-- 보조: `x ≥ 0`, `(n! : ℝ) ≤ R`이면 `x ^ n ≤ R * Real.exp x`. -/
private lemma pow_le_mul_exp_sharp {x R : ℝ} {n : ℕ}
    (hx : 0 ≤ x) (hfac : (n.factorial : ℝ) ≤ R) :
    x ^ n ≤ R * Real.exp x := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp x hx n)
  calc x ^ n ≤ Real.exp x * (n.factorial : ℝ) := h
    _ = (n.factorial : ℝ) * Real.exp x := mul_comm _ _
    _ ≤ R * Real.exp x := mul_le_mul_of_nonneg_right hfac (Real.exp_pos x).le

/-- 보조: `log c = ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * log p`. -/
private lemma log_eq_sum_mult_log_sharp {c : ℕ} (hc : 1 ≤ c) :
    Real.log (c : ℝ) = ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * Real.log (p : ℝ) := by
  have hc0 : c ≠ 0 := by omega
  have hfac : c = ∏ p ∈ c.primeFactors, p ^ (c.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hc0).symm
  conv_lhs => rw [hfac]
  push_cast
  rw [Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Real.log_pow, Nat.factorization_def c (Nat.prime_of_mem_primeFactors hp)]

/-! ## 2. 첨예화 무조건부 전역 abc 정리 (`sharpened_global_abc_exp7`) -/

-- Combines factorial absorption across 6 factors of singleExpPadicBakerExpr and rpow bootstrap
set_option maxHeartbeats 800000 in
/-- **정리 30.2 (`sharpened_global_abc_exp7`, 첨예화 무조건부 전역 abc 정리 — 지수 `7 + ε`, ω 제한 0개!)**:
임의의 $\varepsilon > 0$에 대해 상수 $K > 0$이 존재하여,
$\omega(a), \omega(b), \omega(c)$에 **어떠한 제한도 없는** 모든 서로소 삼중쌍 $a + b = c$ ($1 \le a, b$)에 대해:
$$\log c \le K \cdot \operatorname{rad}(abc)^{7 + \varepsilon}!$$ -/
theorem sharpened_global_abc_exp7 (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
        Real.log (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ ((7 : ℝ) + ε) := by
  -- WLOG ε' = min ε 1 ≤ 1 에 대해 증명하면 R ≥ 2 이므로 R^(7 + ε') ≤ R^(7 + ε)!
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  set δ : ℝ := ε' / 40
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_half : δ < 1 / 2 := by dsimp only [δ]; linarith
  -- ω(ab) ≤ 1 은 MultivariatePadicEngine 의 지수 1 + ε' 정리로 즉시 해결!
  obtain ⟨K_small, hK_small_pos, hsmall_abc⟩ := global_varying_core_omega1_abc ε' hε'_pos
  -- 6개의 팩토리얼 흡수 상수 사전 추출!
  obtain ⟨K1, hK1_ge, hK1⟩ := const_pow_le_const_mul_factorial_rpow (C := (2 : ℝ) ^ 32) (by norm_num) hδ_pos
  have hK1_pos : 0 < K1 := by linarith only [hK1_ge]
  obtain ⟨K2, hK2_ge, hK2⟩ := const_pow_le_const_mul_factorial_rpow (C := Real.exp 1)
    (by linarith [Real.exp_one_gt_d9]) hδ_pos
  have hK2_pos : 0 < K2 := by linarith only [hK2_ge]
  obtain ⟨K3, hK3_ge, hK3⟩ := const_pow_le_const_mul_factorial_rpow (C := (2 : ℝ)) (by norm_num)
    (by positivity : 0 < δ / 12)
  have hK3_pos : 0 < K3 := by linarith only [hK3_ge]
  obtain ⟨K4, hK4_ge, hK4⟩ := const_pow_le_const_mul_factorial_rpow (C := max (1 / δ) 1)
    (le_max_right _ _) hδ_pos
  have hK4_pos : 0 < K4 := by linarith only [hK4_ge]
  -- coprimePrimeBound p ≤ C_ell * (log(R2 + 4))^(1 + δ) 상수
  set C_ell : ℝ := 24 * (2 / δ + 5) + 44
  have hCell_ge1 : 1 ≤ C_ell := by
    dsimp only [C_ell]
    have h2d : 0 < 2 / δ := by positivity
    linarith only [h2d]
  have hCell_pos : 0 < C_ell := by linarith only [hCell_ge1]
  set C_ell_base : ℝ := C_ell * (max (2 / δ) 1) ^ ((1 : ℝ) + δ)
  have hCellb_ge1 : 1 ≤ C_ell_base := by
    have hr1 : (1 : ℝ) ≤ (max (2 / δ) 1) ^ ((1 : ℝ) + δ) :=
      Real.one_le_rpow (le_max_right _ _) (by linarith only [hδ_pos])
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ C_ell * (max (2 / δ) 1) ^ ((1 : ℝ) + δ) :=
          mul_le_mul hCell_ge1 hr1 zero_le_one (by linarith only [hCell_ge1])
  obtain ⟨K5, hK5_ge, hK5⟩ := const_pow_le_const_mul_factorial_rpow hCellb_ge1 hδ_pos
  have hK5_pos : 0 < K5 := by linarith only [hK5_ge]
  -- W^(2n) 에서 α = 4 / δ 흡수 상수
  set α_W : ℝ := 4 / δ
  have hαW_ge1 : 1 ≤ α_W := by dsimp only [α_W]; rw [le_div_iff₀ hδ_pos]; linarith
  have hαW_pos : 0 < α_W := by linarith only [hαW_ge1]
  obtain ⟨K6, hK6_ge, hK6⟩ := const_pow_le_const_mul_factorial_rpow (C := α_W ^ 2)
    (one_le_pow₀ hαW_ge1) hδ_pos
  have hK6_pos : 0 < K6 := by linarith only [hK6_ge]
  -- W^8 ≤ K7 * exp(δ * W / 2) 상수 (W ≤ (16 / δ) * exp(δ * W / 16))
  set K7 : ℝ := (16 / δ) ^ (8 : ℕ)
  have hK7_pos : 0 < K7 := by positivity
  -- R2^(3) * log R2 ≤ (1/δ) * R2^(3 + δ)
  set C_tot : ℝ := (2 : ℝ) ^ 52 * K1 * (K5 * (5 : ℝ) ^ ((1 : ℝ) + δ)) *
    (K2 ^ 4 * K3 ^ 12) * K4 * (K6 * K7 * Real.exp (8 * δ)) * (1 / δ)
  have hCtot_pos : 0 < C_tot := by positivity
  set K_big : ℝ := max 4 ((C_tot * (2 : ℝ) ^ δ) ^ (1 / (1 - δ)))
  have hKbig_pos : 0 < K_big := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K : ℝ := max K_small K_big
  refine ⟨K, lt_of_lt_of_le hK_small_pos (le_max_left _ _), ?_⟩
  intro a b c ha hb hcop habc
  have hc_ge2 : 2 ≤ c := by omega
  have hc_pos : 1 ≤ c := by omega
  set R : ℕ := rad (a * b * c)
  have hR_ge2 : 2 ≤ R := by
    have ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    have hp_mem : p ∈ (a * b * c).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hpc (a * b), by positivity⟩
    exact le_trans hp.two_le (Nat.le_of_dvd (rad_pos _) (Finset.dvd_prod_of_mem id hp_mem))
  have hRr_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hRr_ge1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
  -- 지수 단조성: R^(7 + ε') ≤ R^(7 + ε)
  suffices hmain : Real.log (c : ℝ) ≤ K * (R : ℝ) ^ ((7 : ℝ) + ε') by
    exact le_trans hmain (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hRr_ge1 (by linarith))
      (lt_of_lt_of_le hK_small_pos (le_max_left _ _)).le)
  set n : ℕ := (a * b).primeFactors.card
  by_cases hn2 : n < 2
  · have hsmall := hsmall_abc a b c ha hb habc hcop (by omega : (a * b).primeFactors.card ≤ 1)
    have hrpow : (R : ℝ) ^ ((1 : ℝ) + ε') ≤ (R : ℝ) ^ ((7 : ℝ) + ε') :=
      Real.rpow_le_rpow_of_exponent_le hRr_ge1 (by linarith)
    exact le_trans hsmall (mul_le_mul (le_max_left _ _) hrpow
      (Real.rpow_nonneg (by positivity) _) (le_trans hK_small_pos.le (le_max_left _ _)))
  · have hn_ge2 : 2 ≤ n := by omega
    -- 근기 곱 분해 R1 * R2 = R
    set R1 : ℕ := rad (a * b)
    set R2 : ℕ := rad c
    have hR1_pos : 1 ≤ R1 := rad_pos (a * b)
    have hR2_pos : 1 ≤ R2 := rad_pos c
    have hR1_ge1 : (1 : ℝ) ≤ (R1 : ℝ) := by exact_mod_cast hR1_pos
    have hR2_ge1 : (1 : ℝ) ≤ (R2 : ℝ) := by exact_mod_cast hR2_pos
    have hR1R2_eq : (R1 : ℝ) * (R2 : ℝ) = (R : ℝ) := by
      exact_mod_cast rad_ab_mul_rad_c_eq ha hb hcop habc
    have hR1_le_R : (R1 : ℝ) ≤ (R : ℝ) := by nlinarith only [hR1R2_eq, hR1_ge1, hR2_ge1]
    have hR2_le_R : (R2 : ℝ) ≤ (R : ℝ) := by nlinarith only [hR1R2_eq, hR1_ge1, hR2_ge1]
    -- (a * b).primeFactors 단조 열거 q : Fin n → ℕ
    let emb : Fin n ↪o ℕ := (a * b).primeFactors.orderEmbOfFin rfl
    let q : Fin n → ℕ := fun i => emb i
    have hq_mono : StrictMono q := emb.strictMono
    have hq_inj : Function.Injective q := emb.injective
    have hq_mem : ∀ i : Fin n, q i ∈ (a * b).primeFactors := fun i =>
      Finset.orderEmbOfFin_mem (a * b).primeFactors rfl i
    have hq_prime : ∀ i : Fin n, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (hq_mem i)
    have hrad_ab_eq : R1 = ∏ i : Fin n, q i := by
      dsimp only [R1, rad, q]; symm
      refine Finset.prod_nbij (fun i => emb i) (fun i _ => hq_mem i)
        (fun _ _ _ _ h => hq_inj h) ?_ (fun _ _ => rfl)
      intro r hr
      have hr' : r ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hr
      obtain ⟨i, hi⟩ := hr'; exact ⟨i, Finset.mem_univ i, hi⟩
    have hfac_le_R1 : (n.factorial : ℝ) ≤ (R1 : ℝ) := by
      exact_mod_cast hrad_ab_eq.symm ▸ prod_strictMono_primes_ge_fact hq_mono hq_prime
    have hR2_ge2 : (2 : ℝ) ≤ (R2 : ℝ) := by
      have ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
      have hp_mem : p ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpc, by omega⟩
      exact_mod_cast le_trans hp.two_le (Nat.le_of_dvd hR2_pos (Finset.dvd_prod_of_mem id hp_mem))
    -- a = ∏ q_i^{u_i}, b = ∏ q_i^{v_i}
    let u : Fin n → ℕ := fun i => a.factorization (q i)
    let v : Fin n → ℕ := fun i => b.factorization (q i)
    have ha_prod : a = ∏ i : Fin n, q i ^ (u i) := by
      have ha_fac : a = ∏ r ∈ a.primeFactors, r ^ (a.factorization r) :=
        (Nat.prod_factorization_pow_eq_self (by omega)).symm
      rw [ha_fac]
      have hsub : a.primeFactors ⊆ (a * b).primeFactors :=
        Nat.primeFactors_mono (dvd_mul_right a b) (by positivity)
      have h1 : ∏ r ∈ a.primeFactors, r ^ (a.factorization r) =
          ∏ r ∈ (a * b).primeFactors, r ^ (a.factorization r) :=
        Finset.prod_subset hsub fun r hr hnot => by
          have : a.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, hd, by omega⟩)
          rw [this, pow_zero]
      rw [h1]; symm
      refine Finset.prod_nbij (fun i => emb i) (fun i _ => hq_mem i)
        (fun _ _ _ _ h => hq_inj h) ?_ (fun _ _ => rfl)
      intro r hr
      have hr' : r ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hr
      obtain ⟨i, hi⟩ := hr'; exact ⟨i, Finset.mem_univ i, hi⟩
    have hb_prod : b = ∏ i : Fin n, q i ^ (v i) := by
      have hb_fac : b = ∏ r ∈ b.primeFactors, r ^ (b.factorization r) :=
        (Nat.prod_factorization_pow_eq_self (by omega)).symm
      rw [hb_fac]
      have hsub : b.primeFactors ⊆ (a * b).primeFactors :=
        Nat.primeFactors_mono (dvd_mul_left b a) (by positivity)
      have h1 : ∏ r ∈ b.primeFactors, r ^ (b.factorization r) =
          ∏ r ∈ (a * b).primeFactors, r ^ (b.factorization r) :=
        Finset.prod_subset hsub fun r hr hnot => by
          have : b.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, hd, by omega⟩)
          rw [this, pow_zero]
      rw [h1]; symm
      refine Finset.prod_nbij (fun i => emb i) (fun i _ => hq_mem i)
        (fun _ _ _ _ h => hq_inj h) ?_ (fun _ _ => rfl)
      intro r hr
      have hr' : r ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hr
      obtain ⟨i, hi⟩ := hr'; exact ⟨i, Finset.mem_univ i, hi⟩
    set Y : ℝ := Real.log (c : ℝ)
    have hY_pos : 0 < Y := Real.log_pos (by exact_mod_cast hc_ge2)
    set B : ℕ := Nat.ceil (Y / Real.log 2) + 2
    have hB_ge2 : 2 ≤ B := by omega
    have hu_le : ∀ i : Fin n, u i ≤ B := fun i => by
      have hpow : 2 ^ u i ≤ c := le_trans (Nat.pow_le_pow_left (hq_prime i).two_le _)
        (le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a (q i))) (by omega))
      have hlog : (u i : ℝ) * Real.log 2 ≤ Y := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ u i : ℕ) : ℝ))
          (by exact_mod_cast hpow : ((2 ^ u i : ℕ) : ℝ) ≤ (c : ℝ))
        push_cast at h; rwa [Real.log_pow] at h
      have hdiv : (u i : ℝ) ≤ Y / Real.log 2 := (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
      have hceil : u i ≤ Nat.ceil (Y / Real.log 2) := by exact_mod_cast le_trans hdiv (Nat.le_ceil _)
      omega
    have hv_le : ∀ i : Fin n, v i ≤ B := fun i => by
      have hpow : 2 ^ v i ≤ c := le_trans (Nat.pow_le_pow_left (hq_prime i).two_le _)
        (le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd b (q i))) (by omega))
      have hlog : (v i : ℝ) * Real.log 2 ≤ Y := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ v i : ℕ) : ℝ))
          (by exact_mod_cast hpow : ((2 ^ v i : ℕ) : ℝ) ≤ (c : ℝ))
        push_cast at h; rwa [Real.log_pow] at h
      have hdiv : (v i : ℝ) ≤ Y / Real.log 2 := (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
      have hceil : v i ≤ Nat.ceil (Y / Real.log 2) := by exact_mod_cast le_trans hdiv (Nat.le_ceil _)
      omega
    have hR1_pos_r : (0 : ℝ) < (R1 : ℝ) := by linarith only [hR1_ge1]
    have hR2_pos_r : (0 : ℝ) < (R2 : ℝ) := by linarith only [hR2_ge1]
    have hR_pos_r : (0 : ℝ) < (R : ℝ) := by linarith only [hRr_ge1]
    -- 각 소수 p ∈ c.primeFactors 에서 첨예화 상계 적용!
    set C_p : ℝ := (2 : ℝ) ^ 52 * K1 * (K5 * (5 : ℝ) ^ ((1 : ℝ) + δ)) *
      (K2 ^ 4 * K3 ^ 12) * K4 * (K6 * K7 * Real.exp (8 * δ))
    have hCp_pos : 0 < C_p := by positivity
    have hmult_bound : ∀ p ∈ c.primeFactors,
        (multiplicity p c : ℝ) ≤
          C_p * (R1 : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R2 : ℝ) ^ ((3 : ℝ) + δ) *
            (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_dvd_c : p ∣ c := Nat.dvd_of_mem_primeFactors hp_mem
      have hp_le_R2 : (p : ℝ) ≤ (R2 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hR2_pos (Finset.dvd_prod_of_mem id hp_mem)
      have hp_ndvd_q : ∀ i : Fin n, ¬ p ∣ q i := fun i hd => by
        have hq_eq : p = q i := (Nat.prime_dvd_prime_iff_eq hp (hq_prime i)).mp hd
        have hp_dvd_ab : p ∣ a * b := hq_eq ▸ Nat.dvd_of_mem_primeFactors (hq_mem i)
        rcases hp.dvd_mul.mp hp_dvd_ab with hpa | hpb
        · exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa
            (by rw [show b = c - a by omega]; exact Nat.dvd_sub hp_dvd_c hpa))
        · exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
            (by rw [show a = c - b by omega]; exact Nat.dvd_sub hp_dvd_c hpb) hpb)
      have hbak := single_exp_padic_n_log_baker_sum hn_ge2 hp hq_inj hq_prime hp_ndvd_q hB_ge2 hu_le hv_le
      rw [← ha_prod, ← hb_prod, habc] at hbak
      dsimp only [singleExpPadicBakerExpr] at hbak
      set Omega : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
      set W : ℝ := Real.log (((2 * B : ℕ) : ℝ) + 2) + Real.log (Omega + 2) + Real.log ((p : ℝ) + 2) + 4
      -- (1) 2^(32*n + 52) ≤ 2^52 * K1 * R1^δ
      have hf1 : (2 : ℝ) ^ (32 * n + 52) ≤ (2 : ℝ) ^ 52 * K1 * (R1 : ℝ) ^ δ := by
        rw [pow_add, mul_comm ((2 : ℝ) ^ (32 * n)), pow_mul]
        have h1 := hK1 n
        have h2 : (n.factorial : ℝ) ^ δ ≤ (R1 : ℝ) ^ δ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le_R1 hδ_pos.le
        calc (2 : ℝ) ^ 52 * ((2 : ℝ) ^ 32) ^ n
            ≤ (2 : ℝ) ^ 52 * (K1 * (n.factorial : ℝ) ^ δ) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (2 : ℝ) ^ 52 * (K1 * (R1 : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith)) (by positivity)
          _ = (2 : ℝ) ^ 52 * K1 * (R1 : ℝ) ^ δ := by ring
      -- (2) coprimePrimeBound p ^ n ≤ (K5 * 5^(1+δ)) * R1^(1 + 2*δ) * R2^δ
      have hcpb_nn : 0 ≤ coprimePrimeBound p := by
        dsimp only [coprimePrimeBound]
        have ha1 : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith only [hp2r])
        have ha2 : 0 ≤ Real.log (Real.log ((p : ℝ) + 4) + 2) :=
          Real.log_nonneg (by linarith [Real.log_nonneg (by linarith only [hp2r] : (1 : ℝ) ≤ (p : ℝ) + 4)])
        nlinarith only [ha1, ha2]
      have hf2 : (coprimePrimeBound p) ^ n ≤
          (K5 * (5 : ℝ) ^ ((1 : ℝ) + δ)) * (R1 : ℝ) ^ ((1 : ℝ) + 2 * δ) * (R2 : ℝ) ^ δ := by
        have hlogR24_ge1 : (1 : ℝ) ≤ Real.log ((R2 : ℝ) + 4) := by
          have h6 : Real.exp 1 ≤ (R2 : ℝ) + 4 := by linarith [Real.exp_one_lt_d9]
          have h := Real.log_le_log (Real.exp_pos 1) h6; rwa [Real.log_exp] at h
        have hcpb : coprimePrimeBound p ≤ C_ell * (Real.log ((R2 : ℝ) + 4)) ^ ((1 : ℝ) + δ) := by
          dsimp only [coprimePrimeBound, C_ell]
          have h1 : Real.log ((p : ℝ) + 2) ≤ Real.log ((R2 : ℝ) + 4) :=
            Real.log_le_log (by linarith only [hp2r]) (by linarith only [hp_le_R2])
          have h2 : Real.log (Real.log ((p : ℝ) + 4) + 2) ≤ (2 / δ) * (Real.log ((R2 : ℝ) + 4)) ^ δ := by
            have hlogp4_nn : 0 ≤ Real.log ((p : ℝ) + 4) := Real.log_nonneg (by linarith only [hp2r])
            have ha' : Real.log ((p : ℝ) + 4) + 2 ≤ 3 * Real.log ((R2 : ℝ) + 4) := by
              have := Real.log_le_log (by linarith only [hp2r] : (0 : ℝ) < (p : ℝ) + 4)
                (by linarith only [hp_le_R2] : (p : ℝ) + 4 ≤ (R2 : ℝ) + 4)
              linarith only [this, hlogR24_ge1]
            have hlog_sub := log_le_rpow_div_sharp hδ_pos
              (by linarith only [hlogp4_nn] : (0 : ℝ) < Real.log ((p : ℝ) + 4) + 2)
            have hrp : (Real.log ((p : ℝ) + 4) + 2) ^ δ ≤ (3 * Real.log ((R2 : ℝ) + 4)) ^ δ :=
              Real.rpow_le_rpow (by linarith only [hlogp4_nn]) ha' hδ_pos.le
            have h3d : (3 : ℝ) ^ δ ≤ 2 := by
              have h3 : (3 : ℝ) ^ δ ≤ (3 : ℝ) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ_lt_half.le
              have hsq : ((3 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 3 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              have hnn := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) ((1 : ℝ) / 2)
              nlinarith only [h3, hsq, hnn]
            rw [Real.mul_rpow (by norm_num) (by linarith only [hlogR24_ge1])] at hrp
            have hdiv_le : ((3 : ℝ) ^ δ * (Real.log ((R2 : ℝ) + 4)) ^ δ) / δ ≤
                (2 / δ) * (Real.log ((R2 : ℝ) + 4)) ^ δ := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              have h_rpow_nn : (0 : ℝ) ≤ (Real.log ((R2 : ℝ) + 4)) ^ δ :=
                Real.rpow_nonneg (by linarith only [hlogR24_ge1] : (0 : ℝ) ≤ Real.log ((R2 : ℝ) + 4)) δ
              have h_m1 := mul_le_mul_of_nonneg_right h3d h_rpow_nn
              have h_m2 := mul_le_mul_of_nonneg_right h_m1 (inv_nonneg.mpr hδ_pos.le)
              linarith only [h_m2]
            exact le_trans hlog_sub (le_trans (div_le_div_of_nonneg_right hrp hδ_pos.le) hdiv_le)
          have hr1 : Real.log ((R2 : ℝ) + 4) * (Real.log ((R2 : ℝ) + 4)) ^ δ =
              (Real.log ((R2 : ℝ) + 4)) ^ ((1 : ℝ) + δ) := by
            rw [Real.rpow_add (by linarith only [hlogR24_ge1]), Real.rpow_one]
          have hr_ge : (1 : ℝ) ≤ (Real.log ((R2 : ℝ) + 4)) ^ ((1 : ℝ) + δ) :=
            Real.one_le_rpow hlogR24_ge1 (by linarith only [hδ_pos])
          have hr_ge_log : Real.log ((R2 : ℝ) + 4) ≤ (Real.log ((R2 : ℝ) + 4)) ^ ((1 : ℝ) + δ) := by
            calc Real.log ((R2 : ℝ) + 4) = (Real.log ((R2 : ℝ) + 4)) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlogR24_ge1 (by linarith only [hδ_pos])
          have h1_nn : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith only [hp2r])
          have hprod_le : Real.log ((p : ℝ) + 2) * (Real.log (Real.log ((p : ℝ) + 4) + 2) + 5) ≤
              Real.log ((R2 : ℝ) + 4) * ((2 / δ) * (Real.log ((R2 : ℝ) + 4)) ^ δ + 5) :=
            mul_le_mul h1 (by linarith only [h2]) (by
              have : 0 ≤ Real.log (Real.log ((p : ℝ) + 4) + 2) :=
                Real.log_nonneg (by linarith [Real.log_nonneg (by linarith only [hp2r] : (1 : ℝ) ≤ (p : ℝ) + 4)])
              linarith only [this]) (by linarith only [hlogR24_ge1])
          have h2δ_pos : 0 < 2 / δ := by positivity
          nlinarith only [hprod_le, hr1, hr_ge, hr_ge_log, h2δ_pos]
        -- (log(R2 + 4))^n ≤ (2/δ)^n * R1 * (R2 + 4)^(δ/2)
        have hlogn : (Real.log ((R2 : ℝ) + 4)) ^ n ≤
            (max (2 / δ) 1) ^ n * (R1 : ℝ) * (5 * (R2 : ℝ)) ^ (δ / 2) := by
          have hx_nn : 0 ≤ (δ / 2) * Real.log ((R2 : ℝ) + 4) :=
            mul_nonneg (by linarith only [hδ_pos]) (by linarith only [hlogR24_ge1])
          have h := pow_le_mul_exp_sharp hx_nn hfac_le_R1
          rw [mul_pow, mul_comm (δ / 2), ← Real.rpow_def_of_pos (by linarith only [hR2_ge2] : (0 : ℝ) < (R2 : ℝ) + 4)] at h
          have hdiv_pos : (0 : ℝ) < (δ / 2) ^ n := pow_pos (by positivity) n
          have hmul : (Real.log ((R2 : ℝ) + 4)) ^ n ≤
              (2 / δ) ^ n * ((R1 : ℝ) * ((R2 : ℝ) + 4) ^ (δ / 2)) := by
            have h1 := mul_le_mul_of_nonneg_left h (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / δ) n)
            have hcancel : (2 / δ) ^ n * ((δ / 2) ^ n * (Real.log ((R2 : ℝ) + 4)) ^ n) =
                (Real.log ((R2 : ℝ) + 4)) ^ n := by
              have h1' : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ_pos.ne']
              rw [← mul_assoc, ← mul_pow, h1', one_pow, one_mul]
            linarith
          have hR24 : ((R2 : ℝ) + 4) ^ (δ / 2) ≤ (5 * (R2 : ℝ)) ^ (δ / 2) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          have hm1 : (2 / δ) ^ n ≤ (max (2 / δ) 1) ^ n :=
            pow_le_pow_left₀ (by positivity) (le_max_left _ _) n
          calc (Real.log ((R2 : ℝ) + 4)) ^ n
              ≤ (2 / δ) ^ n * ((R1 : ℝ) * ((R2 : ℝ) + 4) ^ (δ / 2)) := hmul
            _ ≤ (max (2 / δ) 1) ^ n * ((R1 : ℝ) * (5 * (R2 : ℝ)) ^ (δ / 2)) :=
                mul_le_mul hm1 (mul_le_mul_of_nonneg_left hR24 (by positivity)) (by positivity) (by positivity)
            _ = _ := by ring
        have hlogn_pow : ((Real.log ((R2 : ℝ) + 4)) ^ ((1 : ℝ) + δ)) ^ n ≤
            ((max (2 / δ) 1) ^ ((1 : ℝ) + δ)) ^ n * (R1 : ℝ) ^ ((1 : ℝ) + δ) *
              (5 : ℝ) ^ ((1 : ℝ) + δ) * (R2 : ℝ) ^ δ := by
          have hrew : ((Real.log ((R2 : ℝ) + 4)) ^ ((1 : ℝ) + δ)) ^ n =
              ((Real.log ((R2 : ℝ) + 4)) ^ n) ^ ((1 : ℝ) + δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
                ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm]
          rw [hrew]
          have h1 := Real.rpow_le_rpow (by positivity) hlogn (by linarith : (0 : ℝ) ≤ 1 + δ)
          rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 5 * (R2 : ℝ)),
              Real.mul_rpow (by norm_num) (by positivity)] at h1
          have hexp_d : (δ / 2) * ((1 : ℝ) + δ) ≤ δ := by nlinarith only [hδ_pos, hδ_lt_half]
          have h5d : (5 : ℝ) ^ ((δ / 2) * ((1 : ℝ) + δ)) ≤ (5 : ℝ) ^ ((1 : ℝ) + δ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hδ_pos, hδ_lt_half])
          have hR2d : (R2 : ℝ) ^ ((δ / 2) * ((1 : ℝ) + δ)) ≤ (R2 : ℝ) ^ δ :=
            Real.rpow_le_rpow_of_exponent_le hR2_ge1 hexp_d
          have hmax_rew : ((max (2 / δ) 1) ^ n) ^ ((1 : ℝ) + δ) = ((max (2 / δ) 1) ^ ((1 : ℝ) + δ)) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
          rw [hmax_rew] at h1
          calc ((Real.log ((R2 : ℝ) + 4)) ^ n) ^ ((1 : ℝ) + δ)
              ≤ ((max (2 / δ) 1) ^ ((1 : ℝ) + δ)) ^ n * (R1 : ℝ) ^ ((1 : ℝ) + δ) *
                  ((5 : ℝ) ^ ((δ / 2) * ((1 : ℝ) + δ)) * (R2 : ℝ) ^ ((δ / 2) * ((1 : ℝ) + δ))) := h1
            _ ≤ ((max (2 / δ) 1) ^ ((1 : ℝ) + δ)) ^ n * (R1 : ℝ) ^ ((1 : ℝ) + δ) *
                  ((5 : ℝ) ^ ((1 : ℝ) + δ) * (R2 : ℝ) ^ δ) :=
                mul_le_mul_of_nonneg_left (mul_le_mul h5d hR2d (by positivity) (by positivity)) (by positivity)
            _ = _ := by ring
        have hK5_n : C_ell_base ^ n ≤ K5 * (R1 : ℝ) ^ δ :=
          le_trans (hK5 n) (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le_R1 hδ_pos.le) (by linarith only [hK5_pos]))
        calc (coprimePrimeBound p) ^ n
            ≤ (C_ell * (Real.log ((R2 : ℝ) + 4)) ^ ((1 : ℝ) + δ)) ^ n :=
              pow_le_pow_left₀ hcpb_nn hcpb n
          _ = C_ell ^ n * ((Real.log ((R2 : ℝ) + 4)) ^ ((1 : ℝ) + δ)) ^ n := mul_pow _ _ _
          _ ≤ C_ell ^ n * (((max (2 / δ) 1) ^ ((1 : ℝ) + δ)) ^ n * (R1 : ℝ) ^ ((1 : ℝ) + δ) *
                (5 : ℝ) ^ ((1 : ℝ) + δ) * (R2 : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left hlogn_pow (by positivity)
          _ = C_ell_base ^ n * (R1 : ℝ) ^ ((1 : ℝ) + δ) * (5 : ℝ) ^ ((1 : ℝ) + δ) * (R2 : ℝ) ^ δ := by
              dsimp only [C_ell_base]; rw [mul_pow]; ring
          _ ≤ (K5 * (R1 : ℝ) ^ δ) * (R1 : ℝ) ^ ((1 : ℝ) + δ) * (5 : ℝ) ^ ((1 : ℝ) + δ) * (R2 : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hK5_n (by positivity)) (by positivity)) (by positivity)
          _ = (K5 * (5 : ℝ) ^ ((1 : ℝ) + δ)) * (R1 : ℝ) ^ ((1 : ℝ) + 2 * δ) * (R2 : ℝ) ^ δ := by
              have hr : (R1 : ℝ) ^ δ * (R1 : ℝ) ^ ((1 : ℝ) + δ) = (R1 : ℝ) ^ ((1 : ℝ) + 2 * δ) := by
                rw [← Real.rpow_add (by linarith)]; congr 1; ring
              calc _ = (K5 * (5 : ℝ) ^ ((1 : ℝ) + δ)) * ((R1 : ℝ) ^ δ * (R1 : ℝ) ^ ((1 : ℝ) + δ)) *
                    (R2 : ℝ) ^ δ := by ring
                _ = _ := by rw [hr]
      -- (3) n^(4*n + 12) ≤ (K2^4 * K3^12) * R1^(4 + 5*δ)
      have hf3 : (n : ℝ) ^ (4 * n + 12) ≤ (K2 ^ 4 * K3 ^ 12) * (R1 : ℝ) ^ ((4 : ℝ) + 5 * δ) := by
        have hnn : (n : ℝ) ^ n ≤ K2 * (R1 : ℝ) ^ ((1 : ℝ) + δ) := by
          have h := pow_le_mul_exp_sharp (Nat.cast_nonneg n) hfac_le_R1
          have hexp : Real.exp (n : ℝ) ≤ K2 * (R1 : ℝ) ^ δ := by
            rw [show Real.exp (n : ℝ) = (Real.exp 1) ^ n by rw [← Real.exp_nat_mul, mul_one]]
            exact le_trans (hK2 n) (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le_R1 hδ_pos.le) (by linarith))
          calc (n : ℝ) ^ n ≤ (R1 : ℝ) * Real.exp (n : ℝ) := h
            _ ≤ (R1 : ℝ) * (K2 * (R1 : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = K2 * (R1 : ℝ) ^ ((1 : ℝ) + δ) := by
                rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
        have hn12 : (n : ℝ) ^ (12 : ℕ) ≤ K3 ^ 12 * (R1 : ℝ) ^ δ := by
          have h1 : (n : ℝ) ≤ K3 * (R1 : ℝ) ^ (δ / 12) := by
            have hn2p : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
            exact le_trans hn2p (le_trans (hK3 n) (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le_R1 (by positivity)) (by linarith)))
          calc (n : ℝ) ^ (12 : ℕ) ≤ (K3 * (R1 : ℝ) ^ (δ / 12)) ^ 12 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) h1 12
            _ = K3 ^ 12 * (R1 : ℝ) ^ δ := by
                rw [mul_pow, ← Real.rpow_natCast ((R1 : ℝ) ^ (δ / 12)) 12,
                    ← Real.rpow_mul (by positivity)]; congr 2; push_cast; ring
        calc (n : ℝ) ^ (4 * n + 12) = ((n : ℝ) ^ n) ^ 4 * (n : ℝ) ^ (12 : ℕ) := by
              rw [pow_add, mul_comm 4 n, pow_mul]
          _ ≤ (K2 * (R1 : ℝ) ^ ((1 : ℝ) + δ)) ^ 4 * (K3 ^ 12 * (R1 : ℝ) ^ δ) :=
              mul_le_mul (pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg n) n) hnn 4) hn12
                (pow_nonneg (Nat.cast_nonneg n) 12)
                (pow_nonneg (mul_nonneg hK2_pos.le (Real.rpow_nonneg (Nat.cast_nonneg R1) _)) 4)
          _ = (K2 ^ 4 * K3 ^ 12) * (R1 : ℝ) ^ ((4 : ℝ) + 5 * δ) := by
              rw [mul_pow, ← Real.rpow_natCast ((R1 : ℝ) ^ ((1 : ℝ) + δ)) 4,
                  ← Real.rpow_mul (Nat.cast_nonneg R1)]
              have hr : (R1 : ℝ) ^ (((1 : ℝ) + δ) * (4 : ℕ)) * (R1 : ℝ) ^ δ =
                  (R1 : ℝ) ^ ((4 : ℝ) + 5 * δ) := by
                rw [← Real.rpow_add hR1_pos_r]
                exact congrArg ((R1 : ℝ) ^ ·) (by push_cast; ring)
              calc K2 ^ 4 * (R1 : ℝ) ^ (((1 : ℝ) + δ) * (4 : ℕ)) * (K3 ^ 12 * (R1 : ℝ) ^ δ)
                  = (K2 ^ 4 * K3 ^ 12) * ((R1 : ℝ) ^ (((1 : ℝ) + δ) * (4 : ℕ)) * (R1 : ℝ) ^ δ) := by ring
                _ = _ := by rw [hr]
      -- (4) p^3 ≤ R2^3
      have hf4 : (p : ℝ) ^ (3 : ℕ) ≤ (R2 : ℝ) ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le_R2 3
      -- (5) Omega ≤ K4 * R1^(2 * δ)
      have hOm_nn : 0 ≤ Omega := Finset.prod_nonneg fun i _ =>
        Real.log_nonneg (by exact_mod_cast (hq_prime i).one_lt.le)
      have hf5 : Omega ≤ K4 * (R1 : ℝ) ^ (2 * δ) := by
        have hstep : ∀ s : Finset (Fin n),
            (∏ i ∈ s, Real.log (q i : ℝ)) ≤ ∏ i ∈ s, (max (1 / δ) 1 * (q i : ℝ) ^ δ) := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hxs ih =>
            rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
            have hx_le : Real.log (q x : ℝ) ≤ max (1 / δ) 1 * (q x : ℝ) ^ δ := by
              have h1 := log_le_rpow_div_sharp hδ_pos (by exact_mod_cast (hq_prime x).pos : (0 : ℝ) < (q x : ℝ))
              rw [div_eq_mul_inv, mul_comm, ← one_div] at h1
              exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            exact mul_le_mul hx_le ih (Finset.prod_nonneg fun i _ =>
              Real.log_nonneg (by exact_mod_cast (hq_prime i).one_lt.le)) (by positivity)
        have hprod_rpow : (∏ i : Fin n, (q i : ℝ) ^ δ) = (R1 : ℝ) ^ δ := by
          have hstep2 : ∀ s : Finset (Fin n),
              (∏ i ∈ s, (q i : ℝ) ^ δ) = (∏ i ∈ s, (q i : ℝ)) ^ δ := fun s => by
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hxs ih =>
              rw [Finset.prod_insert hxs, Finset.prod_insert hxs, ih,
                  Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
          rw [hstep2 Finset.univ, hrad_ab_eq]; push_cast; rfl
        have hK4_n : (max (1 / δ) 1) ^ n ≤ K4 * (R1 : ℝ) ^ δ :=
          le_trans (hK4 n) (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le_R1 hδ_pos.le) (by linarith))
        calc Omega ≤ ∏ i : Fin n, (max (1 / δ) 1 * (q i : ℝ) ^ δ) := hstep Finset.univ
          _ = (max (1 / δ) 1) ^ n * (R1 : ℝ) ^ δ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, hprod_rpow]; simp
          _ ≤ (K4 * (R1 : ℝ) ^ δ) * (R1 : ℝ) ^ δ := mul_le_mul_of_nonneg_right hK4_n (by positivity)
          _ = K4 * (R1 : ℝ) ^ (2 * δ) := by
              rw [mul_assoc, ← Real.rpow_add (by linarith)]; congr 2; ring
      -- (6) W^(2*n + 8) ≤ (K6 * K7 * exp(4*δ)) * R1^(2 + δ) * R^(2*δ) * (Y + 4)^δ
      have hOm_le_R : Omega ≤ (R : ℝ) := by
        have hstep : ∀ s : Finset (Fin n), (∏ i ∈ s, Real.log (q i : ℝ)) ≤ ∏ i ∈ s, (q i : ℝ) := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hxs ih =>
            rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
            exact mul_le_mul
              (by linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast (hq_prime x).pos : (0 : ℝ) < (q x : ℝ))])
              ih (Finset.prod_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast (hq_prime i).one_lt.le))
              (Nat.cast_nonneg _)
        calc Omega ≤ ∏ i : Fin n, (q i : ℝ) := hstep Finset.univ
          _ = (R1 : ℝ) := by rw [hrad_ab_eq]; push_cast; rfl
          _ ≤ (R : ℝ) := hR1_le_R
      have hW_nn : 0 ≤ W := by
        dsimp only [W]
        have : 0 ≤ Real.log (((2 * B : ℕ) : ℝ) + 2) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2 * B)])
        have : 0 ≤ Real.log (Omega + 2) := Real.log_nonneg (by linarith)
        have : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith [hp2r])
        linarith
      have hW_le : W ≤ Real.log (Y + 4) + 2 * Real.log (R : ℝ) + 8 := by
        have hB_le : (((2 * B : ℕ) : ℝ) + 2) ≤ 4 * (Y + 4) := by
          have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          have hdiv_le : Y / Real.log 2 ≤ 2 * Y := by
            rw [div_le_iff₀ (by linarith only [hlog2] : (0 : ℝ) < Real.log 2)]
            nlinarith only [hlog2, hY_pos]
          have hceil : (Nat.ceil (Y / Real.log 2) : ℝ) < 2 * Y + 1 :=
            lt_of_lt_of_le (Nat.ceil_lt_add_one (div_nonneg hY_pos.le (by linarith))) (by linarith)
          dsimp only [B]; push_cast; linarith
        have hlogB : Real.log (((2 * B : ℕ) : ℝ) + 2) ≤ Real.log (Y + 4) + 2 := by
          have h := Real.log_le_log (by positivity) hB_le
          rw [Real.log_mul (by norm_num) (by linarith)] at h
          have h4 : Real.log 4 ≤ 2 := by
            have : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
            linarith [Real.log_two_lt_d9]
          linarith
        have hlogOm : Real.log (Omega + 2) ≤ Real.log (R : ℝ) + 1 := by
          have h := Real.log_le_log (by linarith : (0 : ℝ) < Omega + 2) (by linarith : Omega + 2 ≤ 2 * (R : ℝ))
          rw [Real.log_mul (by norm_num) (by linarith)] at h
          linarith [Real.log_two_lt_d9]
        have hlogp : Real.log ((p : ℝ) + 2) ≤ Real.log (R : ℝ) + 1 := by
          have hpR : (p : ℝ) ≤ (R : ℝ) := le_trans hp_le_R2 hR2_le_R
          have h := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) + 2) (by linarith : (p : ℝ) + 2 ≤ 2 * (R : ℝ))
          rw [Real.log_mul (by norm_num) (by linarith)] at h
          linarith [Real.log_two_lt_d9]
        dsimp only [W]; linarith
      have hf6 : W ^ (2 * n + 8) ≤
          (K6 * K7 * Real.exp (8 * δ)) * (R1 : ℝ) ^ ((2 : ℝ) + δ) * (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ := by
        have hW2n : W ^ (2 * n) ≤ K6 * (R1 : ℝ) ^ ((2 : ℝ) + δ) * Real.exp (δ * W / 2) := by
          have h := pow_le_mul_exp_sharp (by positivity : (0 : ℝ) ≤ W / α_W) hfac_le_R1
          rw [div_pow] at h
          have hWn : W ^ n ≤ α_W ^ n * ((R1 : ℝ) * Real.exp (W / α_W)) := by
            have := (div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < α_W) n)).mp h
            linarith
          have hsq := pow_le_pow_left₀ (by positivity) hWn 2
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, ← Real.exp_nat_mul] at hsq
          have hα_exp : (2 : ℕ) * (W / α_W) = δ * W / 2 := by dsimp only [α_W]; field_simp [hδ_pos.ne']; ring
          rw [hα_exp] at hsq
          have hK6_n : (α_W ^ 2) ^ n ≤ K6 * (R1 : ℝ) ^ δ :=
            le_trans (hK6 n) (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le_R1 hδ_pos.le) (by linarith))
          have hsq' : W ^ (2 * n) ≤ ((α_W ^ 2) ^ n * (R1 : ℝ) ^ 2) * Real.exp (δ * W / 2) := by
            have heq1 : (W ^ 2) ^ n = W ^ (2 * n) := by rw [← pow_mul]
            have heq2 : (α_W ^ n) ^ 2 = (α_W ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
            rw [heq1, heq2] at hsq
            linarith only [hsq]
          calc W ^ (2 * n)
              ≤ ((α_W ^ 2) ^ n * (R1 : ℝ) ^ 2) * Real.exp (δ * W / 2) := hsq'
            _ ≤ ((K6 * (R1 : ℝ) ^ δ) * (R1 : ℝ) ^ 2) * Real.exp (δ * W / 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK6_n (by positivity)) (by positivity)
            _ = K6 * (R1 : ℝ) ^ ((2 : ℝ) + δ) * Real.exp (δ * W / 2) := by
                have hr : (R1 : ℝ) ^ δ * (R1 : ℝ) ^ (2 : ℕ) = (R1 : ℝ) ^ ((2 : ℝ) + δ) := by
                  rw [← Real.rpow_natCast (R1 : ℝ) 2, ← Real.rpow_add hR1_pos_r]
                  exact congrArg ((R1 : ℝ) ^ ·) (by push_cast; ring)
                calc _ = K6 * ((R1 : ℝ) ^ δ * (R1 : ℝ) ^ (2 : ℕ)) * Real.exp (δ * W / 2) := by ring
                  _ = _ := by rw [hr]
        have hW8 : W ^ (8 : ℕ) ≤ K7 * Real.exp (δ * W / 2) := by
          have h1 : δ * W / 16 ≤ Real.exp (δ * W / 16) := by linarith [Real.add_one_le_exp (δ * W / 16)]
          have h2 : W ≤ (16 / δ) * Real.exp (δ * W / 16) := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 / δ)
            have heq : (16 / δ) * (δ * W / 16) = W := by field_simp [hδ_pos.ne']
            linarith
          calc W ^ (8 : ℕ) ≤ ((16 / δ) * Real.exp (δ * W / 16)) ^ 8 := pow_le_pow_left₀ hW_nn h2 8
            _ = K7 * Real.exp (δ * W / 2) := by
                dsimp only [K7]; rw [mul_pow, ← Real.exp_nat_mul]
                exact congrArg (fun t => (16 / δ) ^ 8 * Real.exp t) (by push_cast; ring)
        have hexp_dW : Real.exp (δ * W) ≤ Real.exp (8 * δ) * (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ := by
          have h1 : δ * W ≤ δ * Real.log (Y + 4) + (2 * δ) * Real.log (R : ℝ) + 8 * δ := by
            have := mul_le_mul_of_nonneg_left hW_le hδ_pos.le; linarith
          calc Real.exp (δ * W)
              ≤ Real.exp (δ * Real.log (Y + 4) + (2 * δ) * Real.log (R : ℝ) + 8 * δ) :=
                Real.exp_le_exp.mpr h1
            _ = Real.exp (δ * Real.log (Y + 4)) * Real.exp ((2 * δ) * Real.log (R : ℝ)) * Real.exp (8 * δ) := by
                rw [← Real.exp_add, ← Real.exp_add]
            _ = (Y + 4) ^ δ * (R : ℝ) ^ (2 * δ) * Real.exp (8 * δ) := by
                rw [Real.rpow_def_of_pos (by linarith only [hY_pos] : (0 : ℝ) < Y + 4),
                    Real.rpow_def_of_pos hR_pos_r,
                    mul_comm (Real.log (Y + 4)), mul_comm (Real.log (R : ℝ))]
            _ = _ := by ring
        have hprodW : W ^ (2 * n + 8) ≤
            (K6 * (R1 : ℝ) ^ ((2 : ℝ) + δ) * Real.exp (δ * W / 2)) * (K7 * Real.exp (δ * W / 2)) := by
          rw [pow_add]
          exact mul_le_mul hW2n hW8 (pow_nonneg hW_nn 8) (by positivity)
        have he : Real.exp (δ * W / 2) * Real.exp (δ * W / 2) = Real.exp (δ * W) := by
          rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
        calc W ^ (2 * n + 8)
            ≤ (K6 * (R1 : ℝ) ^ ((2 : ℝ) + δ) * Real.exp (δ * W / 2)) * (K7 * Real.exp (δ * W / 2)) := hprodW
          _ = K6 * K7 * (R1 : ℝ) ^ ((2 : ℝ) + δ) * Real.exp (δ * W) := by rw [← he]; ring
          _ ≤ K6 * K7 * (R1 : ℝ) ^ ((2 : ℝ) + δ) * (Real.exp (8 * δ) * (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ) :=
              mul_le_mul_of_nonneg_left hexp_dW (by positivity)
          _ = _ := by ring
      -- 6개 인수 곱셈 결합!
      have hm1 := mul_le_mul hf1 hf2 (pow_nonneg hcpb_nn n) (by positivity)
      have hm2 := mul_le_mul hm1 hf3 (pow_nonneg (Nat.cast_nonneg n) _) (by positivity)
      have hm3 := mul_le_mul hm2 hf4 (pow_nonneg (Nat.cast_nonneg p) 3) (by positivity)
      have hm4 := mul_le_mul hm3 hf5 hOm_nn (by positivity)
      have hm5 := mul_le_mul hm4 hf6 (pow_nonneg hW_nn _) (by positivity)
      have hr1_pow : (R1 : ℝ) ^ δ * (R1 : ℝ) ^ ((1 : ℝ) + 2 * δ) * (R1 : ℝ) ^ ((4 : ℝ) + 5 * δ) *
          (R1 : ℝ) ^ (2 * δ) * (R1 : ℝ) ^ ((2 : ℝ) + δ) ≤ (R1 : ℝ) ^ ((7 : ℝ) + 12 * δ) := by
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith),
            ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hR1_ge1 (by linarith)
      have hr2_pow : (R2 : ℝ) ^ δ * (R2 : ℝ) ^ (3 : ℝ) = (R2 : ℝ) ^ ((3 : ℝ) + δ) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; ring
      have hcomb_eq :
          (2 : ℝ) ^ 52 * K1 * (R1 : ℝ) ^ δ *
            ((K5 * (5 : ℝ) ^ ((1 : ℝ) + δ)) * (R1 : ℝ) ^ ((1 : ℝ) + 2 * δ) * (R2 : ℝ) ^ δ) *
            ((K2 ^ 4 * K3 ^ 12) * (R1 : ℝ) ^ ((4 : ℝ) + 5 * δ)) *
            (R2 : ℝ) ^ (3 : ℝ) *
            (K4 * (R1 : ℝ) ^ (2 * δ)) *
            ((K6 * K7 * Real.exp (8 * δ)) * (R1 : ℝ) ^ ((2 : ℝ) + δ) * (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ) =
          C_p * ((R1 : ℝ) ^ δ * (R1 : ℝ) ^ ((1 : ℝ) + 2 * δ) * (R1 : ℝ) ^ ((4 : ℝ) + 5 * δ) *
              (R1 : ℝ) ^ (2 * δ) * (R1 : ℝ) ^ ((2 : ℝ) + δ)) *
            ((R2 : ℝ) ^ δ * (R2 : ℝ) ^ (3 : ℝ)) * (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ := by
        dsimp only [C_p]; ring
      rw [hcomb_eq, hr2_pow] at hm5
      have hfin := le_trans hm5 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hr1_pow (by positivity)) (by positivity)) (by positivity))
        (by positivity))
      exact le_trans hbak hfin
    -- c 의 모든 소인수 합산: ∑ log p = log R2 ≤ (1/δ) * R2^δ
    have hsum_log : ∑ p ∈ c.primeFactors, Real.log (p : ℝ) ≤ (1 / δ) * (R2 : ℝ) ^ δ := by
      have h1 : ∑ p ∈ c.primeFactors, Real.log (p : ℝ) = Real.log (R2 : ℝ) := by
        dsimp only [R2, rad]; push_cast
        rw [Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
      rw [h1]
      have h2 := log_le_rpow_div_sharp hδ_pos (by linarith : (0 : ℝ) < (R2 : ℝ))
      rw [div_eq_mul_inv, mul_comm, ← one_div] at h2; exact h2
    have hY_ineq : Y ≤ C_tot * (R : ℝ) ^ ((7 : ℝ) + 14 * δ) * (Y + 4) ^ δ := by
      have hR1R2_pow : (R1 : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R2 : ℝ) ^ ((3 : ℝ) + 2 * δ) ≤
          (R : ℝ) ^ ((7 : ℝ) + 12 * δ) := by
        calc (R1 : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R2 : ℝ) ^ ((3 : ℝ) + 2 * δ)
            ≤ (R1 : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R2 : ℝ) ^ ((7 : ℝ) + 12 * δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hR2_ge1 (by linarith)) (by positivity)
          _ = ((R1 : ℝ) * (R2 : ℝ)) ^ ((7 : ℝ) + 12 * δ) :=
              (Real.mul_rpow (by positivity) (by positivity)).symm
          _ = (R : ℝ) ^ ((7 : ℝ) + 12 * δ) := by rw [hR1R2_eq]
      calc Y = ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * Real.log (p : ℝ) := log_eq_sum_mult_log_sharp hc_pos
        _ ≤ ∑ p ∈ c.primeFactors,
              (C_p * (R1 : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R2 : ℝ) ^ ((3 : ℝ) + δ) *
                (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ) * Real.log (p : ℝ) :=
            Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hmult_bound p hp)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
        _ = (C_p * (R1 : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R2 : ℝ) ^ ((3 : ℝ) + δ) *
              (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ) * ∑ p ∈ c.primeFactors, Real.log (p : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (C_p * (R1 : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R2 : ℝ) ^ ((3 : ℝ) + δ) *
              (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ) * ((1 / δ) * (R2 : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left hsum_log (by positivity)
        _ = C_tot * ((R1 : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R2 : ℝ) ^ ((3 : ℝ) + 2 * δ)) *
              (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ := by
            have hr2 : (R2 : ℝ) ^ ((3 : ℝ) + δ) * (R2 : ℝ) ^ δ = (R2 : ℝ) ^ ((3 : ℝ) + 2 * δ) := by
              rw [← Real.rpow_add (by linarith)]; congr 1; ring
            dsimp only [C_tot, C_p]
            calc _ = ((2 : ℝ) ^ 52 * K1 * (K5 * (5 : ℝ) ^ ((1 : ℝ) + δ)) *
                    (K2 ^ 4 * K3 ^ 12) * K4 * (K6 * K7 * Real.exp (8 * δ)) * (1 / δ)) *
                  ((R1 : ℝ) ^ ((7 : ℝ) + 12 * δ) * ((R2 : ℝ) ^ ((3 : ℝ) + δ) * (R2 : ℝ) ^ δ)) *
                  (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ := by ring
              _ = _ := by rw [hr2]
        _ ≤ C_tot * (R : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R : ℝ) ^ (2 * δ) * (Y + 4) ^ δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hR1R2_pow (by positivity)) (by positivity)) (by positivity)
        _ = C_tot * (R : ℝ) ^ ((7 : ℝ) + 14 * δ) * (Y + 4) ^ δ := by
            have hr : (R : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R : ℝ) ^ (2 * δ) = (R : ℝ) ^ ((7 : ℝ) + 14 * δ) := by
              rw [← Real.rpow_add (by linarith)]; congr 1; ring
            calc _ = C_tot * ((R : ℝ) ^ ((7 : ℝ) + 12 * δ) * (R : ℝ) ^ (2 * δ)) * (Y + 4) ^ δ := by ring
              _ = _ := by rw [hr]
    -- 부트스트랩 마감: Y ≤ K_big * R^(7 + ε')!
    have hY_final : Y ≤ K_big * (R : ℝ) ^ ((7 : ℝ) + ε') := by
      by_cases hY4 : Y ≤ 4
      · have hRpow : (1 : ℝ) ≤ (R : ℝ) ^ ((7 : ℝ) + ε') := Real.one_le_rpow hRr_ge1 (by linarith only [hε'_pos])
        have h4K : (4 : ℝ) ≤ K_big := le_max_left _ _
        nlinarith only [hY4, hRpow, h4K]
      · push Not at hY4
        have hY4_le : (Y + 4) ^ δ ≤ (2 : ℝ) ^ δ * Y ^ δ := by
          rw [← Real.mul_rpow (by norm_num) hY_pos.le]
          exact Real.rpow_le_rpow (by linarith) (by linarith) hδ_pos.le
        have hY_1m : Y ^ ((1 : ℝ) - δ) ≤ (C_tot * (2 : ℝ) ^ δ) * (R : ℝ) ^ ((7 : ℝ) + 14 * δ) := by
          have h1 : Y ≤ (C_tot * (2 : ℝ) ^ δ) * (R : ℝ) ^ ((7 : ℝ) + 14 * δ) * Y ^ δ := by
            have := le_trans hY_ineq (mul_le_mul_of_nonneg_left hY4_le (by positivity))
            linarith
          have hY_split : Y ^ ((1 : ℝ) - δ) * Y ^ δ = Y := by
            rw [← Real.rpow_add hY_pos, sub_add_cancel, Real.rpow_one]
          exact le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos hY_pos δ)
        have h1md_pos : 0 < 1 - δ := by linarith
        have hpow := Real.rpow_le_rpow (by positivity) hY_1m (by positivity : (0 : ℝ) ≤ 1 / (1 - δ))
        rw [← Real.rpow_mul hY_pos.le, mul_one_div_cancel h1md_pos.ne', Real.rpow_one,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by positivity)] at hpow
        have hexp_le : ((7 : ℝ) + 14 * δ) * (1 / (1 - δ)) ≤ (7 : ℝ) + ε' := by
          rw [mul_one_div, div_le_iff₀ h1md_pos]
          dsimp only [δ]; nlinarith only [hε'_pos, hε'_le1]
        have hRpow_le : (R : ℝ) ^ (((7 : ℝ) + 14 * δ) * (1 / (1 - δ))) ≤ (R : ℝ) ^ ((7 : ℝ) + ε') :=
          Real.rpow_le_rpow_of_exponent_le hRr_ge1 hexp_le
        exact le_trans hpow (mul_le_mul (le_max_right _ _) hRpow_le (by positivity) hKbig_pos.le)
    exact le_trans hY_final (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end AbcResearch
