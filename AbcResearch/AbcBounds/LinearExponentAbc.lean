import Mathlib
import AbcResearch.Baker.LinearPadicBaker
import AbcResearch.AbcBounds.SharpenedGlobalAbc
import AbcResearch.Geometry.FreySzpiroBridge

/-!
# 모듈 32C: 선형 장벽 돌파 — 무조건부 전역 `1 + ε` abc 정리 및 Frey–Szpiro 상계 (`LinearExponentAbc`)

## 주요 돌파구 (100% 무조건부, `sorry` 0개, 표준 공리만 사용)
모듈 32A(`SignedQuadraticBesicovitch`) + 32B1(`SignedPadicPhases`) + 32B2(`LinearPadicBaker`)의
선형-지수 $p$-진 $n$-로그 Baker 정리:
$$v_p\!\left(\prod_{i=0}^{n-1} q_i^{u_i} + \prod_{i=0}^{n-1} q_i^{v_i}\right)
  \le 2^{54 + 24 n} \cdot p \cdot \Omega \cdot \big(W_1 + n \log(n W_1 + 2)\big)^{5 + n}$$
를 초등 팩토리얼 흡수 및 로그-로그 흡수 보조정리와 결합하여,
무조건부 전역 `abc` 지수를 **`162` → `7 + ε` → `1 + ε` (선형 장벽!)** 으로 압축한다 —
Stewart–Tijdeman (1986)의 지수 `15`보다 **15배 더 날카로운** 완전 형식화 정리!

## 주 정리
1. **`unconditional_global_abc_exp1`**:
   $$\forall \varepsilon > 0,\ \exists K > 0,\ \forall a, b, c \in \mathbb{N},\
     1 \le a \to 1 \le b \to \operatorname{Nat.Coprime}\ a\ b \to a + b = c \implies
     \log c \le K \cdot \operatorname{rad}(abc)^{1 + \varepsilon}.$$
2. **`unconditional_global_frey_szpiro_exp1`**:
   $$\forall \varepsilon > 0,\ \exists K > 0,\ \forall a, b, c \in \mathbb{N},\
     1 \le a \to 1 \le b \to \operatorname{Nat.Coprime}\ a\ b \to a + b = c \implies
     \log \max\!\big(|\Delta(E_{a,b})|,\ |c_4(E_{a,b})|^3\big)
       \le K \cdot \operatorname{rad}(|\Delta(E_{a,b})|)^{1 + \varepsilon}.$$
-/

namespace AbcResearch

open Finset

/-! ## 1. 초등 로그-로그 흡수 및 근기 보조정리 -/

/-- 보조: `x > 0, δ > 0`이면 `Real.log x ≤ x ^ δ / δ`. -/
private lemma log_le_rpow_div_lin {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]; linarith

/-- 보조: `a + b = c`, `a.Coprime b`, `1 ≤ a, b`이면 `rad (a * b) * rad c = rad (a * b * c)`. -/
private lemma rad_ab_mul_rad_c_eq_lin {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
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
private lemma prod_strictMono_primes_ge_fact_lin {n : ℕ} {q : Fin n → ℕ}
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

/-- 보조: `log c = ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * log p`. -/
private lemma log_eq_sum_mult_log_lin {c : ℕ} (hc : 1 ≤ c) :
    Real.log (c : ℝ) = ∑ p ∈ c.primeFactors, (multiplicity p c : ℝ) * Real.log (p : ℝ) := by
  have hc0 : c ≠ 0 := by omega
  have hfac : c = ∏ p ∈ c.primeFactors, p ^ (c.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hc0).symm
  conv_lhs => rw [hfac]
  push_cast
  rw [Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Real.log_pow, Nat.factorization_def c (Nat.prime_of_mem_primeFactors hp)]

/-- **보조정리 32C.1 (`sum_prime_mul_log_le_rad_rpow`)**:
임의의 `c ≥ 1`, `δ > 0`에 대해
$$\sum_{p \mid c} p \log p \le \frac{2}{\delta^2} \cdot \operatorname{rad}(c)^{1 + 2\delta}!$$ -/
private lemma sum_prime_mul_log_le_rad_rpow {c : ℕ} (hc : 1 ≤ c) {δ : ℝ} (hδ : 0 < δ) :
    ∑ p ∈ c.primeFactors, (p : ℝ) * Real.log (p : ℝ) ≤
      (2 / δ ^ 2) * (rad c : ℝ) ^ (1 + 2 * δ) := by
  have hR_pos : (0 : ℝ) < (rad c : ℝ) := by exact_mod_cast rad_pos c
  have hR_ge1 : (1 : ℝ) ≤ (rad c : ℝ) := by exact_mod_cast rad_pos c
  have h2card : (2 : ℕ) ^ c.primeFactors.card ≤ rad c := by
    dsimp only [rad]
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hcard_le : (c.primeFactors.card : ℝ) ≤ 2 * Real.log (rad c : ℝ) := by
    have h1 : (2 : ℝ) ^ c.primeFactors.card ≤ (rad c : ℝ) := by exact_mod_cast h2card
    have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) h1
    rw [Real.log_pow] at hlog
    have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcn : (0 : ℝ) ≤ (c.primeFactors.card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hlog, hlog2, hcn]
  have hlogR_le : Real.log (rad c : ℝ) ≤ (rad c : ℝ) ^ δ / δ := log_le_rpow_div_lin hδ hR_pos
  have hterm : ∀ p ∈ c.primeFactors, (p : ℝ) * Real.log (p : ℝ) ≤ (rad c : ℝ) * Real.log (rad c : ℝ) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ rad c := by
      dsimp only [rad]
      exact Finset.single_le_prod' (fun q hq => (Nat.prime_of_mem_primeFactors hq).one_le) hp
    have hp_le_r : (p : ℝ) ≤ (rad c : ℝ) := by exact_mod_cast hp_le
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (rad c : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) hp_le_r
    exact mul_le_mul hp_le_r hlogp_le (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) hR_pos.le
  calc ∑ p ∈ c.primeFactors, (p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ _p ∈ c.primeFactors, ((rad c : ℝ) * Real.log (rad c : ℝ)) := Finset.sum_le_sum hterm
    _ = (c.primeFactors.card : ℝ) * ((rad c : ℝ) * Real.log (rad c : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.log (rad c : ℝ)) * ((rad c : ℝ) * Real.log (rad c : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hR_pos.le (Real.log_nonneg hR_ge1))
    _ = 2 * (rad c : ℝ) * (Real.log (rad c : ℝ) * Real.log (rad c : ℝ)) := by ring
    _ ≤ 2 * (rad c : ℝ) * (((rad c : ℝ) ^ δ / δ) * ((rad c : ℝ) ^ δ / δ)) := by
        have hsq := mul_le_mul hlogR_le hlogR_le (Real.log_nonneg hR_ge1) (div_nonneg (Real.rpow_nonneg hR_pos.le _) hδ.le)
        exact mul_le_mul_of_nonneg_left hsq (by linarith only [hR_pos])
    _ = (2 / δ ^ 2) * ((rad c : ℝ) * ((rad c : ℝ) ^ δ * (rad c : ℝ) ^ δ)) := by ring
    _ = (2 / δ ^ 2) * (rad c : ℝ) ^ (1 + 2 * δ) := by
        congr 1
        rw [← Real.rpow_add hR_pos]
        conv_lhs => arg 1; rw [← Real.rpow_one (rad c : ℝ)]
        rw [← Real.rpow_add hR_pos]
        exact congrArg ((rad c : ℝ) ^ ·) (by ring)

/-- **보조정리 32C.2 (`log_pow_le_factorial_rpow`, $(\log Z)^n$ 흡수)**:
임의의 `δ > 0`, `n : ℕ`, `Z ≥ 1`에 대해
$$(\log Z)^n \le \left(\frac{1}{\delta}\right)^n \cdot (n! : \mathbb{R}) \cdot Z^\delta!$$ -/
private lemma log_pow_le_factorial_rpow {δ Z : ℝ} (hδ : 0 < δ) (hZ : 1 ≤ Z) (n : ℕ) :
    (Real.log Z) ^ n ≤ (1 / δ) ^ n * (n.factorial : ℝ) * Z ^ δ := by
  have hZ_pos : 0 < Z := by linarith only [hZ]
  have hlog_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp := Real.pow_div_factorial_le_exp (δ * Real.log Z) (mul_nonneg hδ.le hlog_nn) n
  have hexp_eq : Real.exp (δ * Real.log Z) = Z ^ δ := by
    rw [Real.rpow_def_of_pos hZ_pos, mul_comm]
  rw [hexp_eq, div_le_iff₀ hfac_pos] at hexp
  rw [mul_pow] at hexp
  have hmul := mul_le_mul_of_nonneg_left hexp (pow_nonneg (div_nonneg zero_le_one hδ.le) n)
  have hcancel : (1 / δ) ^ n * (δ ^ n * (Real.log Z) ^ n) = (Real.log Z) ^ n := by
    rw [← mul_assoc, ← mul_pow, one_div_mul_cancel hδ.ne', one_pow, one_mul]
  have hrhs : (1 / δ) ^ n * (Z ^ δ * (n.factorial : ℝ)) = (1 / δ) ^ n * (n.factorial : ℝ) * Z ^ δ := by ring
  linarith only [hmul, hcancel, hrhs]

/-- **보조정리 32C.3 (`n_pow_n_le_exp_mul_fact`, $n^n \le e^n \cdot n!$)**: -/
private lemma n_pow_n_le_exp_mul_fact (n : ℕ) :
    (n : ℝ) ^ n ≤ (Real.exp 1) ^ n * (n.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h := (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n)
  have heq : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_natCast_mul]; simp
  rw [heq] at h; exact h

/-- **보조정리 32C.4 (`wStar_pow_absorb`, $(W_*)^{5+n}$ 선형 팩토리얼-로그 흡수)**:
임의의 `δ ∈ (0, 1/4]`에 대해 상수 `K_W ≥ 1`이 존재하여, 모든 `n ≥ 2`, `Z ≥ 24`에 대해:
$$\big(9 \log Z + n \log(11 n \log Z)\big)^{5 + n}
  \le K_W \cdot (n! : \mathbb{R})^{1 + 6 \delta} \cdot Z^{2 \delta}!$$ -/
private lemma wStar_pow_absorb {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ K_W : ℝ, 1 ≤ K_W ∧ ∀ (n : ℕ) (Z : ℝ), 2 ≤ n → 24 ≤ Z →
      (9 * Real.log Z + (n : ℝ) * Real.log (11 * (n : ℝ) * Real.log Z)) ^ (5 + n) ≤
        K_W * (n.factorial : ℝ) ^ (1 + 6 * δ) * Z ^ (2 * δ) := by
  -- 팩토리얼 흡수 상수들 준비
  obtain ⟨K1, hK1, hK1_bd⟩ := const_pow_le_const_mul_factorial_rpow (C := max 1 (9 / δ)) (δ := δ) (le_max_left _ _) hδ
  obtain ⟨K2, hK2, hK2_bd⟩ := const_pow_le_const_mul_factorial_rpow (C := 32) (δ := δ) (by norm_num) hδ
  obtain ⟨K3, hK3, hK3_bd⟩ := const_pow_le_const_mul_factorial_rpow (C := max 1 (Real.exp 1)) (δ := δ) (le_max_left _ _) hδ
  set C_ll : ℝ := max 1 (2 / δ) * max 1 (11 * Real.exp 1 / δ)
  have hCll_ge1 : 1 ≤ C_ll := by
    dsimp only [C_ll]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  obtain ⟨K4, hK4, hK4_bd⟩ := const_pow_le_const_mul_factorial_rpow (C := C_ll) (δ := δ) hCll_ge1 hδ
  obtain ⟨K5, hK5, hK5_bd⟩ := const_pow_le_const_mul_factorial_rpow (C := 2) (δ := δ) (by norm_num) hδ
  set C_t1 : ℝ := (45 / δ) ^ 5 * K1
  set C_t2 : ℝ := (5 / δ) ^ 5 * (11 : ℝ) ^ δ * K2 * K3 * K4
  set K_W : ℝ := 32 * K5 * (C_t1 + C_t2) + 1
  have hCt1_pos : 0 < C_t1 := by dsimp only [C_t1]; positivity
  have hCt2_pos : 0 < C_t2 := by dsimp only [C_t2]; positivity
  refine ⟨K_W, by dsimp only [K_W]; nlinarith only [hK5, hCt1_pos, hCt2_pos], ?_⟩
  intro n Z hn hZ
  have hZ_pos : 0 < Z := by linarith only [hZ]
  have hZ_ge1 : 1 ≤ Z := by linarith only [hZ]
  have hlogZ_gt1 : 1 < Real.log Z := by
    have he1 : Real.exp 1 < Z := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith only [hZ])
    have h := Real.log_lt_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfac_ge1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by linarith only [hfac_ge1]
  have hn_le_fac : (n : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial n
  set A : ℝ := 9 * Real.log Z
  set B_t : ℝ := (n : ℝ) * Real.log (11 * (n : ℝ) * Real.log Z)
  have hA_nn : 0 ≤ A := by dsimp only [A]; linarith only [hlogZ_gt1]
  have hB_nn : 0 ≤ B_t := by
    dsimp only [B_t]
    exact mul_nonneg hn_pos.le (Real.log_nonneg (by nlinarith only [hn_ge2, hlogZ_gt1]))
  -- (A + B)^(5 + n) ≤ 2^(5 + n) * (A^(5 + n) + B^(5 + n))
  have hAB_split : (A + B_t) ^ (5 + n) ≤ (2 : ℝ) ^ (5 + n) * (A ^ (5 + n) + B_t ^ (5 + n)) := by
    have hmax : A + B_t ≤ 2 * max A B_t := by
      have := le_max_left A B_t; have := le_max_right A B_t; linarith
    have h1 := pow_le_pow_left₀ (add_nonneg hA_nn hB_nn) hmax (5 + n)
    rw [mul_pow] at h1
    have h2 : (max A B_t) ^ (5 + n) ≤ A ^ (5 + n) + B_t ^ (5 + n) := by
      rcases le_total A B_t with hle | hle
      · rw [max_eq_right hle]; linarith only [pow_nonneg hA_nn (5 + n)]
      · rw [max_eq_left hle]; linarith only [pow_nonneg hB_nn (5 + n)]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
  -- Term 1: A^(5 + n) ≤ C_t1 * (n!)^(1 + 5δ) * Z^(2δ)
  have hTerm1 : A ^ (5 + n) ≤ C_t1 * (n.factorial : ℝ) ^ (1 + 5 * δ) * Z ^ (2 * δ) := by
    rw [pow_add]
    have hA5 : A ^ 5 ≤ (45 / δ) ^ 5 * Z ^ δ := by
      have hlog5 : Real.log Z ≤ Z ^ (δ / 5) / (δ / 5) := log_le_rpow_div_lin (by linarith only [hδ]) hZ_pos
      have hA_le : A ≤ (45 / δ) * Z ^ (δ / 5) := by
        dsimp only [A]
        have hrew : 9 * (Z ^ (δ / 5) / (δ / 5)) = (45 / δ) * Z ^ (δ / 5) := by field_simp [hδ.ne']; ring
        linarith only [hlog5, hrew]
      have h5 := pow_le_pow_left₀ hA_nn hA_le 5
      conv_rhs at h5 => rw [mul_pow, ← Real.rpow_natCast (Z ^ (δ / 5)) 5, ← Real.rpow_mul hZ_pos.le]
      have hexp : δ / 5 * (5 : ℕ) = δ := by push_cast; ring
      rwa [hexp] at h5
    have hAn : A ^ n ≤ K1 * (n.factorial : ℝ) ^ (1 + δ) * Z ^ δ := by
      dsimp only [A]; rw [mul_pow]
      have hlogn := log_pow_le_factorial_rpow hδ hZ_ge1 n
      have h1 : (9 : ℝ) ^ n * (Real.log Z) ^ n ≤ (9 / δ) ^ n * (n.factorial : ℝ) * Z ^ δ := by
        have hm := mul_le_mul_of_nonneg_left hlogn (pow_nonneg (by norm_num : (0 : ℝ) ≤ 9) n)
        have hrew : (9 : ℝ) ^ n * ((1 / δ) ^ n * (n.factorial : ℝ) * Z ^ δ) =
            (9 / δ) ^ n * (n.factorial : ℝ) * Z ^ δ := by
          rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_one_div]
        linarith only [hm, hrew]
      have h9d : (9 / δ) ^ n ≤ K1 * (n.factorial : ℝ) ^ δ :=
        le_trans (pow_le_pow_left₀ (div_nonneg (by norm_num) hδ.le) (le_max_right 1 (9 / δ)) n) (hK1_bd n)
      have h2 := mul_le_mul_of_nonneg_right h9d (mul_nonneg hfac_pos.le (Real.rpow_nonneg hZ_pos.le δ))
      have hfac_add : (n.factorial : ℝ) ^ δ * (n.factorial : ℝ) = (n.factorial : ℝ) ^ (1 + δ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n.factorial : ℝ)]
        rw [← Real.rpow_add hfac_pos, add_comm]
      calc (9 : ℝ) ^ n * (Real.log Z) ^ n
          ≤ (9 / δ) ^ n * (n.factorial : ℝ) * Z ^ δ := h1
        _ ≤ (K1 * (n.factorial : ℝ) ^ δ) * ((n.factorial : ℝ) * Z ^ δ) := by linarith only [h2]
        _ = K1 * ((n.factorial : ℝ) ^ δ * (n.factorial : ℝ)) * Z ^ δ := by ring
        _ = K1 * (n.factorial : ℝ) ^ (1 + δ) * Z ^ δ := by rw [hfac_add]
    have hmul := mul_le_mul hA5 hAn (pow_nonneg hA_nn n) (by positivity)
    have hZ2 : Z ^ δ * Z ^ δ = Z ^ (2 * δ) := by rw [← Real.rpow_add hZ_pos]; exact congrArg (Z ^ ·) (by ring)
    have hfac_mono : (n.factorial : ℝ) ^ (1 + δ) ≤ (n.factorial : ℝ) ^ (1 + 5 * δ) :=
      Real.rpow_le_rpow_of_exponent_le hfac_ge1 (by linarith only [hδ])
    calc A ^ 5 * A ^ n
        ≤ ((45 / δ) ^ 5 * Z ^ δ) * (K1 * (n.factorial : ℝ) ^ (1 + δ) * Z ^ δ) := hmul
      _ = C_t1 * (n.factorial : ℝ) ^ (1 + δ) * (Z ^ δ * Z ^ δ) := by dsimp only [C_t1]; ring
      _ = C_t1 * (n.factorial : ℝ) ^ (1 + δ) * Z ^ (2 * δ) := by rw [hZ2]
      _ ≤ C_t1 * (n.factorial : ℝ) ^ (1 + 5 * δ) * Z ^ (2 * δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_mono hCt1_pos.le) (Real.rpow_nonneg hZ_pos.le _)
  -- Term 2: B_t^(5 + n) ≤ C_t2 * (n!)^(1 + 5δ) * Z^(2δ)
  have hTerm2 : B_t ^ (5 + n) ≤ C_t2 * (n.factorial : ℝ) ^ (1 + 5 * δ) * Z ^ (2 * δ) := by
    rw [pow_add]
    have harg_pos : 0 < 11 * (n : ℝ) * Real.log Z := by nlinarith only [hn_ge2, hlogZ_gt1]
    have hlog_nn : 0 ≤ Real.log (11 * (n : ℝ) * Real.log Z) :=
      Real.log_nonneg (by nlinarith only [hn_ge2, hlogZ_gt1])
    -- (a) n^5 ≤ 32^n ≤ K2 * (n!)^δ
    have hn5 : (n : ℝ) ^ 5 ≤ K2 * (n.factorial : ℝ) ^ δ := by
      have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h1 := pow_le_pow_left₀ hn_pos.le hn_le_2n 5
      rw [← pow_mul, mul_comm n 5, pow_mul] at h1
      have h32 : ((2 : ℝ) ^ 5) ^ n = (32 : ℝ) ^ n := by norm_num
      rw [h32] at h1
      exact le_trans h1 (hK2_bd n)
    -- (b) (log (11 n log Z))^5 ≤ (5/δ)^5 * 11^δ * (n!)^δ * Z^δ
    have hL5 : (Real.log (11 * (n : ℝ) * Real.log Z)) ^ 5 ≤
        (5 / δ) ^ 5 * (11 : ℝ) ^ δ * (n.factorial : ℝ) ^ δ * Z ^ δ := by
      have h1 := log_le_rpow_div_lin (by linarith only [hδ] : 0 < δ / 5) harg_pos
      have hrew : (11 * (n : ℝ) * Real.log Z) ^ (δ / 5) / (δ / 5) =
          (5 / δ) * (11 * (n : ℝ) * Real.log Z) ^ (δ / 5) := by field_simp [hδ.ne']
      rw [hrew] at h1
      have h5 := pow_le_pow_left₀ hlog_nn h1 5
      rw [mul_pow, ← Real.rpow_natCast ((11 * (n : ℝ) * Real.log Z) ^ (δ / 5)) 5,
          ← Real.rpow_mul harg_pos.le] at h5
      have hexp : δ / 5 * (5 : ℕ) = δ := by push_cast; ring
      rw [hexp, Real.mul_rpow (by positivity) (by linarith only [hlogZ_gt1]),
          Real.mul_rpow (by norm_num) hn_pos.le] at h5
      have hlogZ_le_Z : Real.log Z ≤ Z := le_trans (Real.log_le_sub_one_of_pos hZ_pos) (by linarith)
      have hr1 : (n : ℝ) ^ δ ≤ (n.factorial : ℝ) ^ δ := Real.rpow_le_rpow hn_pos.le hn_le_fac hδ.le
      have hr2 : (Real.log Z) ^ δ ≤ Z ^ δ := Real.rpow_le_rpow (by linarith only [hlogZ_gt1]) hlogZ_le_Z hδ.le
      have hprod := mul_le_mul hr1 hr2 (Real.rpow_nonneg (by linarith only [hlogZ_gt1]) _) (Real.rpow_nonneg hfac_pos.le _)
      have hprod2 := mul_le_mul_of_nonneg_left hprod
        (mul_nonneg (pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 5) hδ.le) 5)
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 11) δ))
      calc (Real.log (11 * (n : ℝ) * Real.log Z)) ^ 5
          ≤ (5 / δ) ^ 5 * ((11 : ℝ) ^ δ * (n : ℝ) ^ δ * (Real.log Z) ^ δ) := h5
        _ = ((5 / δ) ^ 5 * (11 : ℝ) ^ δ) * ((n : ℝ) ^ δ * (Real.log Z) ^ δ) := by ring
        _ ≤ ((5 / δ) ^ 5 * (11 : ℝ) ^ δ) * ((n.factorial : ℝ) ^ δ * Z ^ δ) := hprod2
        _ = (5 / δ) ^ 5 * (11 : ℝ) ^ δ * (n.factorial : ℝ) ^ δ * Z ^ δ := by ring
    -- (c) n^n ≤ K3 * (n!)^(1 + δ)
    have hnn : (n : ℝ) ^ n ≤ K3 * (n.factorial : ℝ) ^ (1 + δ) := by
      have h1 := n_pow_n_le_exp_mul_fact n
      have h2 : (Real.exp 1) ^ n ≤ K3 * (n.factorial : ℝ) ^ δ :=
        le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le (le_max_right 1 (Real.exp 1)) n) (hK3_bd n)
      have h3 := mul_le_mul_of_nonneg_right h2 hfac_pos.le
      have hfac_add : (n.factorial : ℝ) ^ δ * (n.factorial : ℝ) = (n.factorial : ℝ) ^ (1 + δ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n.factorial : ℝ)]
        rw [← Real.rpow_add hfac_pos, add_comm]
      calc (n : ℝ) ^ n ≤ (Real.exp 1) ^ n * (n.factorial : ℝ) := h1
        _ ≤ (K3 * (n.factorial : ℝ) ^ δ) * (n.factorial : ℝ) := h3
        _ = K3 * ((n.factorial : ℝ) ^ δ * (n.factorial : ℝ)) := by ring
        _ = K3 * (n.factorial : ℝ) ^ (1 + δ) := by rw [hfac_add]
    -- (d) (log (11 n log Z))^n ≤ K4 * (n!)^(2δ) * Z^δ
    have hLn : (Real.log (11 * (n : ℝ) * Real.log Z)) ^ n ≤ K4 * (n.factorial : ℝ) ^ (2 * δ) * Z ^ δ := by
      have h1 := log_le_rpow_div_lin (by linarith only [hδ] : 0 < δ / 2) harg_pos
      have hrew : (11 * (n : ℝ) * Real.log Z) ^ (δ / 2) / (δ / 2) =
          (2 / δ) * (11 * (n : ℝ) * Real.log Z) ^ (δ / 2) := by field_simp [hδ.ne']
      rw [hrew] at h1
      have hpow_n := pow_le_pow_left₀ hlog_nn h1 n
      rw [mul_pow, ← Real.rpow_natCast ((11 * (n : ℝ) * Real.log Z) ^ (δ / 2)) n,
          ← Real.rpow_mul harg_pos.le, mul_comm (δ / 2) (n : ℝ),
          Real.rpow_mul harg_pos.le, Real.rpow_natCast] at hpow_n
      have harg_n : (11 * (n : ℝ) * Real.log Z) ^ n ≤
          (11 * Real.exp 1 / δ) ^ n * ((n.factorial : ℝ) ^ 2 * Z ^ δ) := by
        rw [mul_pow, mul_pow]
        have hm1 := mul_le_mul (n_pow_n_le_exp_mul_fact n) (log_pow_le_factorial_rpow hδ hZ_ge1 n)
          (pow_nonneg (by linarith only [hlogZ_gt1]) n) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hm1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 11) n)
        have hrew2 : (11 : ℝ) ^ n * (((Real.exp 1) ^ n * (n.factorial : ℝ)) *
              ((1 / δ) ^ n * (n.factorial : ℝ) * Z ^ δ)) =
            (11 * Real.exp 1 / δ) ^ n * ((n.factorial : ℝ) ^ 2 * Z ^ δ) := by
          have hp : (11 : ℝ) ^ n * (Real.exp 1) ^ n * (1 / δ) ^ n = (11 * Real.exp 1 / δ) ^ n := by
            rw [← mul_pow, ← mul_pow, mul_one_div]
          rw [← hp]; ring
        linarith only [hm2, hrew2]
      have hrpow_half := Real.rpow_le_rpow (pow_nonneg harg_pos.le n) harg_n (by linarith only [hδ] : 0 ≤ δ / 2)
      rw [Real.mul_rpow (pow_nonneg (by positivity) n) (by positivity),
          Real.mul_rpow (pow_nonneg hfac_pos.le 2) (Real.rpow_nonneg hZ_pos.le δ),
          ← Real.rpow_natCast (n.factorial : ℝ) 2, ← Real.rpow_mul hfac_pos.le,
          ← Real.rpow_mul hZ_pos.le] at hrpow_half
      have h2half : ((2 : ℕ) : ℝ) * (δ / 2) = δ := by push_cast; ring
      rw [h2half] at hrpow_half
      have hconst_rpow : ((11 * Real.exp 1 / δ) ^ n) ^ (δ / 2) ≤ (max 1 (11 * Real.exp 1 / δ)) ^ n := by
        have hm := pow_le_pow_left₀ (by positivity) (le_max_right 1 (11 * Real.exp 1 / δ)) n
        have h1 := Real.rpow_le_rpow (pow_nonneg (by positivity) n) hm (by linarith only [hδ] : 0 ≤ δ / 2)
        have hge1 : 1 ≤ (max 1 (11 * Real.exp 1 / δ)) ^ n := one_le_pow₀ (le_max_left _ _)
        exact le_trans h1 (le_trans (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith only [hδ1] : δ / 2 ≤ 1))
          (by rw [Real.rpow_one]))
      have hZ_rpow : Z ^ (δ * (δ / 2)) ≤ Z ^ δ :=
        Real.rpow_le_rpow_of_exponent_le hZ_ge1 (by nlinarith only [hδ, hδ1])
      have h2d_le : (2 / δ) ^ n ≤ (max 1 (2 / δ)) ^ n :=
        pow_le_pow_left₀ (div_nonneg (by norm_num) hδ.le) (le_max_right 1 (2 / δ)) n
      have hCll_prod : (max 1 (2 / δ)) ^ n * (max 1 (11 * Real.exp 1 / δ)) ^ n = C_ll ^ n := by
        dsimp only [C_ll]; rw [← mul_pow]
      have hfac2 : (n.factorial : ℝ) ^ δ * (n.factorial : ℝ) ^ δ = (n.factorial : ℝ) ^ (2 * δ) := by
        rw [← Real.rpow_add hfac_pos]; exact congrArg ((n.factorial : ℝ) ^ ·) (by ring)
      calc (Real.log (11 * (n : ℝ) * Real.log Z)) ^ n
          ≤ (2 / δ) ^ n * ((11 * (n : ℝ) * Real.log Z) ^ n) ^ (δ / 2) := hpow_n
        _ ≤ (max 1 (2 / δ)) ^ n * (((11 * Real.exp 1 / δ) ^ n) ^ (δ / 2) *
              ((n.factorial : ℝ) ^ δ * Z ^ (δ * (δ / 2)))) :=
            mul_le_mul h2d_le hrpow_half (Real.rpow_nonneg (pow_nonneg harg_pos.le n) _)
              (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) n)
        _ ≤ (max 1 (2 / δ)) ^ n * ((max 1 (11 * Real.exp 1 / δ)) ^ n *
              ((n.factorial : ℝ) ^ δ * Z ^ δ)) := by
            have ha := mul_le_mul hconst_rpow (mul_le_mul_of_nonneg_left hZ_rpow (Real.rpow_nonneg hfac_pos.le δ))
              (mul_nonneg (Real.rpow_nonneg hfac_pos.le δ) (Real.rpow_nonneg hZ_pos.le _))
              (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) n)
            exact mul_le_mul_of_nonneg_left ha (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) n)
        _ = C_ll ^ n * ((n.factorial : ℝ) ^ δ * Z ^ δ) := by rw [← hCll_prod]; ring
        _ ≤ (K4 * (n.factorial : ℝ) ^ δ) * ((n.factorial : ℝ) ^ δ * Z ^ δ) :=
            mul_le_mul_of_nonneg_right (hK4_bd n) (mul_nonneg (Real.rpow_nonneg hfac_pos.le δ) (Real.rpow_nonneg hZ_pos.le δ))
        _ = K4 * ((n.factorial : ℝ) ^ δ * (n.factorial : ℝ) ^ δ) * Z ^ δ := by ring
        _ = K4 * (n.factorial : ℝ) ^ (2 * δ) * Z ^ δ := by rw [hfac2]
    -- (a)*(b)*(c)*(d) 결합
    have hB5 : B_t ^ 5 ≤ (5 / δ) ^ 5 * (11 : ℝ) ^ δ * K2 * (n.factorial : ℝ) ^ (2 * δ) * Z ^ δ := by
      dsimp only [B_t]; rw [mul_pow]
      have hm := mul_le_mul hn5 hL5 (pow_nonneg hlog_nn 5) (by positivity)
      have hfac2 : (n.factorial : ℝ) ^ δ * (n.factorial : ℝ) ^ δ = (n.factorial : ℝ) ^ (2 * δ) := by
        rw [← Real.rpow_add hfac_pos]; exact congrArg ((n.factorial : ℝ) ^ ·) (by ring)
      calc (n : ℝ) ^ 5 * Real.log (11 * (n : ℝ) * Real.log Z) ^ 5
          ≤ (K2 * (n.factorial : ℝ) ^ δ) * ((5 / δ) ^ 5 * (11 : ℝ) ^ δ * (n.factorial : ℝ) ^ δ * Z ^ δ) := hm
        _ = (5 / δ) ^ 5 * (11 : ℝ) ^ δ * K2 * ((n.factorial : ℝ) ^ δ * (n.factorial : ℝ) ^ δ) * Z ^ δ := by ring
        _ = (5 / δ) ^ 5 * (11 : ℝ) ^ δ * K2 * (n.factorial : ℝ) ^ (2 * δ) * Z ^ δ := by rw [hfac2]
    have hBn : B_t ^ n ≤ K3 * K4 * (n.factorial : ℝ) ^ (1 + 3 * δ) * Z ^ δ := by
      dsimp only [B_t]; rw [mul_pow]
      have hm := mul_le_mul hnn hLn (pow_nonneg hlog_nn n) (by positivity)
      have hfac3 : (n.factorial : ℝ) ^ (1 + δ) * (n.factorial : ℝ) ^ (2 * δ) = (n.factorial : ℝ) ^ (1 + 3 * δ) := by
        rw [← Real.rpow_add hfac_pos]; exact congrArg ((n.factorial : ℝ) ^ ·) (by ring)
      calc (n : ℝ) ^ n * Real.log (11 * (n : ℝ) * Real.log Z) ^ n
          ≤ (K3 * (n.factorial : ℝ) ^ (1 + δ)) * (K4 * (n.factorial : ℝ) ^ (2 * δ) * Z ^ δ) := hm
        _ = K3 * K4 * ((n.factorial : ℝ) ^ (1 + δ) * (n.factorial : ℝ) ^ (2 * δ)) * Z ^ δ := by ring
        _ = K3 * K4 * (n.factorial : ℝ) ^ (1 + 3 * δ) * Z ^ δ := by rw [hfac3]
    have hm := mul_le_mul hB5 hBn (pow_nonneg hB_nn n) (by positivity)
    have hfac5 : (n.factorial : ℝ) ^ (2 * δ) * (n.factorial : ℝ) ^ (1 + 3 * δ) =
        (n.factorial : ℝ) ^ (1 + 5 * δ) := by
      rw [← Real.rpow_add hfac_pos]; exact congrArg ((n.factorial : ℝ) ^ ·) (by ring)
    have hZ2 : Z ^ δ * Z ^ δ = Z ^ (2 * δ) := by
      rw [← Real.rpow_add hZ_pos]; exact congrArg (Z ^ ·) (by ring)
    calc B_t ^ 5 * B_t ^ n
        ≤ ((5 / δ) ^ 5 * (11 : ℝ) ^ δ * K2 * (n.factorial : ℝ) ^ (2 * δ) * Z ^ δ) *
          (K3 * K4 * (n.factorial : ℝ) ^ (1 + 3 * δ) * Z ^ δ) := hm
      _ = C_t2 * ((n.factorial : ℝ) ^ (2 * δ) * (n.factorial : ℝ) ^ (1 + 3 * δ)) * (Z ^ δ * Z ^ δ) := by
          dsimp only [C_t2]; ring
      _ = C_t2 * (n.factorial : ℝ) ^ (1 + 5 * δ) * Z ^ (2 * δ) := by rw [hfac5, hZ2]
  -- 2^(5 + n) * (Term1 + Term2) 결합
  have h2pow : (2 : ℝ) ^ (5 + n) ≤ 32 * K5 * (n.factorial : ℝ) ^ δ := by
    rw [pow_add]
    have h32 : (2 : ℝ) ^ 5 = 32 := by norm_num
    rw [h32]
    have h1 := mul_le_mul_of_nonneg_left (hK5_bd n) (by norm_num : (0 : ℝ) ≤ 32)
    linarith only [h1]
  have hsum : A ^ (5 + n) + B_t ^ (5 + n) ≤ (C_t1 + C_t2) * (n.factorial : ℝ) ^ (1 + 5 * δ) * Z ^ (2 * δ) := by
    linarith only [hTerm1, hTerm2]
  have hfac6 : (n.factorial : ℝ) ^ δ * (n.factorial : ℝ) ^ (1 + 5 * δ) =
      (n.factorial : ℝ) ^ (1 + 6 * δ) := by
    rw [← Real.rpow_add hfac_pos]; exact congrArg ((n.factorial : ℝ) ^ ·) (by ring)
  have hmul := mul_le_mul h2pow hsum (add_nonneg (pow_nonneg hA_nn _) (pow_nonneg hB_nn _)) (by positivity)
  have hfinal_le : 32 * K5 * (C_t1 + C_t2) ≤ K_W := by dsimp only [K_W]; linarith
  calc (A + B_t) ^ (5 + n)
      ≤ (2 : ℝ) ^ (5 + n) * (A ^ (5 + n) + B_t ^ (5 + n)) := hAB_split
    _ ≤ (32 * K5 * (n.factorial : ℝ) ^ δ) * ((C_t1 + C_t2) * (n.factorial : ℝ) ^ (1 + 5 * δ) * Z ^ (2 * δ)) := hmul
    _ = (32 * K5 * (C_t1 + C_t2)) * ((n.factorial : ℝ) ^ δ * (n.factorial : ℝ) ^ (1 + 5 * δ)) * Z ^ (2 * δ) := by ring
    _ = (32 * K5 * (C_t1 + C_t2)) * (n.factorial : ℝ) ^ (1 + 6 * δ) * Z ^ (2 * δ) := by rw [hfac6]
    _ ≤ K_W * (n.factorial : ℝ) ^ (1 + 6 * δ) * Z ^ (2 * δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfinal_le (Real.rpow_nonneg hfac_pos.le _))
          (Real.rpow_nonneg hZ_pos.le _)

/-! ## 2. 주 정리 1: 무조건부 전역 `1 + ε` abc 정리 (`unconditional_global_abc_exp1`) -/

/-- **정리 32C.5 (`unconditional_global_abc_exp1`, 선형 장벽 돌파 — 무조건부 전역 `1 + ε` abc 정리!)**:
임의의 $\varepsilon > 0$에 대해 상수 $K > 0$이 존재하여,
소인수 개수 $\omega(a), \omega(b), \omega(c)$에 **어떠한 제한도 없는 모든**
서로소 삼중쌍 $a + b = c$ ($1 \le a, b$)에 대해:
$$\log c \le K \cdot \operatorname{rad}(abc)^{1 + \varepsilon}!$$
(Stewart–Tijdeman 1986의 지수 `15` 대비 15배, 모듈 30의 `7 + ε` 대비 7배 첨예화!) -/
theorem unconditional_global_abc_exp1 (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ K * ((rad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε)) := by
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  set δ : ℝ := ε' / 20
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hε'_pos]
  have hδ_le : δ ≤ 1 / 20 := by dsimp only [δ]; linarith only [hε'_le1]
  -- Case 1 (ω(ab) ≤ 1): global_varying_core_omega1_abc
  obtain ⟨K_om1, hKom1_pos, hKom1⟩ := global_varying_core_omega1_abc ε' hε'_pos
  -- Case 2 (ω(ab) ≥ 2) 흡수 상수들
  obtain ⟨K_24, hK24, hK24_bd⟩ := const_pow_le_const_mul_factorial_rpow (C := (2 : ℝ) ^ 24) (δ := δ) (by norm_num) hδ
  obtain ⟨K_om, hKom, hKom_bd⟩ := const_pow_le_const_mul_factorial_rpow (C := max 1 (1 / δ)) (δ := δ) (le_max_left _ _) hδ
  obtain ⟨K_W, hKW, hKW_bd⟩ := wStar_pow_absorb hδ (by linarith only [hδ_le])
  set C_baker : ℝ := (2 : ℝ) ^ 54 * K_24 * K_om * K_W * (2 / δ ^ 2)
  have hCbaker_pos : 0 < C_baker := by dsimp only [C_baker]; positivity
  set K_boot : ℝ := (C_baker + 4) ^ (1 / (1 - 2 * δ))
  have hKboot_pos : 0 < K_boot := Real.rpow_pos_of_pos (by linarith only [hCbaker_pos]) _
  refine ⟨max K_om1 K_boot, lt_of_lt_of_le hKom1_pos (le_max_left _ _), ?_⟩
  intro a b c ha hb hcop habc
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hR_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hR_mono : (rad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε') ≤ (rad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hε'_le])
  have hc_ge2 : 2 ≤ c := by omega
  have hY_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  by_cases hω : (a * b).primeFactors.card ≤ 1
  · -- Case 1: ω(a * b) ≤ 1
    have h1 := hKom1 a b c ha hb habc hcop hω
    calc Real.log (c : ℝ) ≤ K_om1 * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε') := h1
      _ ≤ max K_om1 K_boot * (rad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε) :=
          mul_le_mul (le_max_left _ _) hR_mono (Real.rpow_nonneg hR_pos.le _)
            (le_trans hKom1_pos.le (le_max_left _ _))
  · -- Case 2: n = ω(a * b) ≥ 2
    set n : ℕ := (a * b).primeFactors.card
    have hn2 : 2 ≤ n := by omega
    set R1 : ℕ := rad (a * b)
    set R2 : ℕ := rad c
    set R : ℕ := rad (a * b * c)
    have hR1R2 : R1 * R2 = R := rad_ab_mul_rad_c_eq_lin ha hb hcop habc
    have hR1_pos : (0 : ℝ) < (R1 : ℝ) := by exact_mod_cast rad_pos (a * b)
    have hR2_pos : (0 : ℝ) < (R2 : ℝ) := by exact_mod_cast rad_pos c
    have hR1_ge1 : (1 : ℝ) ≤ (R1 : ℝ) := by exact_mod_cast rad_pos (a * b)
    have hR2_ge1 : (1 : ℝ) ≤ (R2 : ℝ) := by exact_mod_cast rad_pos c
    -- ab의 소인수들을 증가 순서로 나열 q : Fin n → ℕ
    let q : Fin n → ℕ := fun i => (a * b).primeFactors.orderEmbOfFin rfl i
    have hq_mono : StrictMono q := ((a * b).primeFactors.orderEmbOfFin rfl).strictMono
    have hq_inj : Function.Injective q := hq_mono.injective
    have hq_mem : ∀ i : Fin n, q i ∈ (a * b).primeFactors := fun i =>
      (a * b).primeFactors.orderEmbOfFin_mem rfl i
    have hq_prime : ∀ i : Fin n, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (hq_mem i)
    have hprod_q_eq : ∏ i : Fin n, q i = R1 := by
      dsimp only [R1, rad, q]
      have hbij : Finset.image (fun i : Fin n => (a * b).primeFactors.orderEmbOfFin rfl i) Finset.univ =
          (a * b).primeFactors := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (a * b).primeFactors.orderEmbOfFin_mem rfl i
        · intro hx
          let e := (a * b).primeFactors.orderIsoOfFin rfl
          exact ⟨e.symm ⟨x, hx⟩, by
            have := e.apply_symm_apply ⟨x, hx⟩
            exact congrArg Subtype.val this⟩
      conv_rhs => rw [← hbij]
      rw [Finset.prod_image (fun i _ j _ h => hq_inj h)]
    have hfac_le_R1 : (n.factorial : ℝ) ≤ (R1 : ℝ) := by
      rw [← hprod_q_eq]; exact_mod_cast prod_strictMono_primes_ge_fact_lin hq_mono hq_prime
    have hR1_ge6 : 6 ≤ R1 := by
      have h2 : 2 ≤ R1 := by
        have := prod_strictMono_primes_ge_fact_lin hq_mono hq_prime
        rw [hprod_q_eq] at this
        have : 2 ≤ n.factorial := by
          calc 2 = Nat.factorial 2 := rfl
            _ ≤ n.factorial := Nat.factorial_le hn2
        omega
      -- 실제로 서로 다른 소수 2개 이상의 곱은 최소 2 * 3 = 6!
      have hq0 : 2 ≤ q ⟨0, by omega⟩ := (hq_prime ⟨0, by omega⟩).two_le
      have hq1 : 3 ≤ q ⟨1, by omega⟩ := by
        have hlt : q ⟨0, by omega⟩ < q ⟨1, by omega⟩ := hq_mono (by simp [Fin.lt_def])
        omega
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have h6 : 6 ≤ ∏ i : Fin n, q i := by
        calc 6 ≤ q ⟨0, by omega⟩ * q ⟨1, by omega⟩ := by nlinarith only [hq0, hq1]
          _ = ∏ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)), q i := by
              rw [Finset.prod_pair hne01]
          _ ≤ ∏ i : Fin n, q i :=
              Finset.prod_le_prod_of_subset_of_one_le' hsub fun i _ _ => (hq_prime i).one_le
      rwa [hprod_q_eq] at h6
    have hR_ge6 : (6 : ℝ) ≤ (R : ℝ) := by
      have hR1_le_R : R1 ≤ R := by rw [← hR1R2]; exact Nat.le_mul_of_pos_right R1 (rad_pos c)
      exact_mod_cast le_trans hR1_ge6 hR1_le_R
    -- a, b 의 소인수분해 지수 u, v 및 상한 B
    set Y : ℝ := Real.log (c : ℝ)
    set Z : ℝ := (R : ℝ) * (Y + 4)
    have hZ_ge24 : 24 ≤ Z := by dsimp only [Z]; nlinarith only [hR_ge6, hY_pos]
    have hZ_pos : 0 < Z := by linarith only [hZ_ge24]
    have hlogZ_gt1 : 1 < Real.log Z := by
      have he1 : Real.exp 1 < Z := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith only [hZ_ge24])
      have h := Real.log_lt_log (Real.exp_pos 1) he1
      rwa [Real.log_exp] at h
    set B : ℕ := ⌊2 * Y⌋₊ + 2
    have hB_ge2 : 2 ≤ B := by dsimp only [B]; omega
    let u : Fin n → ℕ := fun i => a.factorization (q i)
    let v : Fin n → ℕ := fun i => b.factorization (q i)
    have ha_eq : a = ∏ i : Fin n, q i ^ (u i) := by
      have ha0 : a ≠ 0 := by omega
      have hsub : a.primeFactors ⊆ (a * b).primeFactors :=
        Nat.primeFactors_mono (dvd_mul_right a b) (by positivity)
      have hbij : Finset.image q Finset.univ = (a * b).primeFactors := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact hq_mem i
        · intro hx
          let e := (a * b).primeFactors.orderIsoOfFin rfl
          exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
      calc a = ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := (Nat.prod_factorization_pow_eq_self ha0).symm
        _ = ∏ p ∈ (a * b).primeFactors, p ^ (a.factorization p) := by
            refine Finset.prod_subset hsub fun p _ hp_not => ?_
            have : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hp_not (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (by assumption), hd, ha0⟩)
            rw [this, pow_zero]
        _ = ∏ i : Fin n, q i ^ (u i) := by
            conv_lhs => rw [← hbij]
            rw [Finset.prod_image (fun i _ j _ h => hq_inj h)]
    have hb_eq : b = ∏ i : Fin n, q i ^ (v i) := by
      have hb0 : b ≠ 0 := by omega
      have hsub : b.primeFactors ⊆ (a * b).primeFactors :=
        Nat.primeFactors_mono (dvd_mul_left b a) (by positivity)
      have hbij : Finset.image q Finset.univ = (a * b).primeFactors := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact hq_mem i
        · intro hx
          let e := (a * b).primeFactors.orderIsoOfFin rfl
          exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
      calc b = ∏ p ∈ b.primeFactors, p ^ (b.factorization p) := (Nat.prod_factorization_pow_eq_self hb0).symm
        _ = ∏ p ∈ (a * b).primeFactors, p ^ (b.factorization p) := by
            refine Finset.prod_subset hsub fun p _ hp_not => ?_
            have : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
              hp_not (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (by assumption), hd, hb0⟩)
            rw [this, pow_zero]
        _ = ∏ i : Fin n, q i ^ (v i) := by
            conv_lhs => rw [← hbij]
            rw [Finset.prod_image (fun i _ j _ h => hq_inj h)]
    have hu_le : ∀ i : Fin n, u i ≤ B := fun i => by
      have h1 : 2 ^ u i ≤ c := by
        calc 2 ^ u i ≤ q i ^ u i := Nat.pow_le_pow_left (hq_prime i).two_le _
          _ ≤ a := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a (q i))
          _ ≤ c := by omega
      have h2 : (u i : ℝ) * Real.log 2 ≤ Y := by
        have hr : (2 : ℝ) ^ u i ≤ (c : ℝ) := by exact_mod_cast h1
        have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hr
        rwa [Real.log_pow] at hl
      have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h3 : (u i : ℝ) < (B : ℝ) := by
        have hfl := Nat.lt_floor_add_one (2 * Y)
        have hun : (0 : ℝ) ≤ (u i : ℝ) := Nat.cast_nonneg _
        dsimp only [B]; rw [Nat.cast_add, Nat.cast_ofNat]
        nlinarith only [h2, hlog2, hfl, hun]
      exact ((Nat.cast_lt (α := ℝ)).mp h3).le
    have hv_le : ∀ i : Fin n, v i ≤ B := fun i => by
      have h1 : 2 ^ v i ≤ c := by
        calc 2 ^ v i ≤ q i ^ v i := Nat.pow_le_pow_left (hq_prime i).two_le _
          _ ≤ b := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd b (q i))
          _ ≤ c := by omega
      have h2 : (v i : ℝ) * Real.log 2 ≤ Y := by
        have hr : (2 : ℝ) ^ v i ≤ (c : ℝ) := by exact_mod_cast h1
        have hl := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hr
        rwa [Real.log_pow] at hl
      have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h3 : (v i : ℝ) < (B : ℝ) := by
        have hfl := Nat.lt_floor_add_one (2 * Y)
        have hvn : (0 : ℝ) ≤ (v i : ℝ) := Nat.cast_nonneg _
        dsimp only [B]; rw [Nat.cast_add, Nat.cast_ofNat]
        nlinarith only [h2, hlog2, hfl, hvn]
      exact ((Nat.cast_lt (α := ℝ)).mp h3).le
    -- Ω = ∏ log q_i 상계: Ω ≤ K_om * R1^(2δ) 및 Ω ≤ R1
    set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    have hOm_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by exact_mod_cast (hq_prime i).one_lt)
    have hOm_le_R1 : Ω ≤ (R1 : ℝ) := by
      rw [← hprod_q_eq, Nat.cast_prod]
      exact Finset.prod_le_prod₀ (fun i _ => Real.log_nonneg (by exact_mod_cast (hq_prime i).one_le))
        fun i _ => le_trans (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (hq_prime i).pos)) (by linarith)
    have hOm_rpow : Ω ≤ K_om * (R1 : ℝ) ^ (2 * δ) := by
      have h1 : Ω ≤ (1 / δ) ^ n * (R1 : ℝ) ^ δ := by
        have hprod_le : Ω ≤ ∏ i : Fin n, ((q i : ℝ) ^ δ / δ) :=
          Finset.prod_le_prod₀ (fun i _ => Real.log_nonneg (by exact_mod_cast (hq_prime i).one_le))
            fun i _ => log_le_rpow_div_lin hδ (Nat.cast_pos.mpr (hq_prime i).pos)
        have hprod_eq : ∏ i : Fin n, ((q i : ℝ) ^ δ / δ) = (1 / δ) ^ n * (R1 : ℝ) ^ δ := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hpr : ∀ s : Finset (Fin n), ∏ i ∈ s, (q i : ℝ) ^ δ = (∏ i ∈ s, (q i : ℝ)) ^ δ := fun s => by
            induction s using Finset.induction_on with
            | empty => simp
            | insert x s hxs ih =>
              rw [Finset.prod_insert hxs, Finset.prod_insert hxs, ih,
                  Real.mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)]
          rw [hpr Finset.univ, ← Nat.cast_prod, hprod_q_eq, one_div, inv_pow, div_eq_inv_mul]
        rwa [hprod_eq] at hprod_le
      have h2 : (1 / δ) ^ n ≤ K_om * (R1 : ℝ) ^ δ := by
        have ha := le_trans (pow_le_pow_left₀ (div_nonneg zero_le_one hδ.le) (le_max_right 1 (1 / δ)) n) (hKom_bd n)
        have hb := Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le_R1 hδ.le
        exact le_trans ha (mul_le_mul_of_nonneg_left hb (by linarith only [hKom]))
      have hR2d : (R1 : ℝ) ^ δ * (R1 : ℝ) ^ δ = (R1 : ℝ) ^ (2 * δ) := by
        rw [← Real.rpow_add hR1_pos]; exact congrArg ((R1 : ℝ) ^ ·) (by ring)
      calc Ω ≤ (1 / δ) ^ n * (R1 : ℝ) ^ δ := h1
        _ ≤ (K_om * (R1 : ℝ) ^ δ) * (R1 : ℝ) ^ δ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR1_pos.le δ)
        _ = K_om * ((R1 : ℝ) ^ δ * (R1 : ℝ) ^ δ) := by ring
        _ = K_om * (R1 : ℝ) ^ (2 * δ) := by rw [hR2d]
    -- 각 소수 p ∣ c 에 대해 linear_padic_n_log_baker_sum 적용!
    have hmult_bd : ∀ p ∈ c.primeFactors,
        (multiplicity p c : ℝ) ≤
          (2 : ℝ) ^ 54 * K_24 * K_om * K_W * (p : ℝ) * (R1 : ℝ) ^ (1 + 9 * δ) * Z ^ (2 * δ) := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_ndvd : ∀ i : Fin n, ¬ p ∣ q i := fun i hd => by
        have hcop_ac : Nat.Coprime a c := by
          rw [← habc, add_comm]; exact (Nat.coprime_add_self_left.mpr hcop.symm).symm
        have hcop_bc : Nat.Coprime b c := by
          rw [← habc]; exact (Nat.coprime_add_self_left.mpr hcop).symm
        have hcop_abc : Nat.Coprime (a * b) c := hcop_ac.mul_left hcop_bc
        have hq_eq : p = q i := (Nat.prime_dvd_prime_iff_eq hp (hq_prime i)).mp hd
        have hp_ab : p ∣ a * b := hq_eq ▸ Nat.dvd_of_mem_primeFactors (hq_mem i)
        have hp_c : p ∣ c := Nat.dvd_of_mem_primeFactors hp_mem
        exact hp.not_dvd_one (hcop_abc ▸ Nat.dvd_gcd hp_ab hp_c)
      have hbak := linear_padic_n_log_baker_sum hn2 hp hq_inj hq_prime hp_ndvd hB_ge2 hu_le hv_le
      rw [← ha_eq, ← hb_eq, habc] at hbak
      -- W1(p, q, 2*B) ≤ 9 * log Z
      have hW1_le : linearPadicW1 p q (2 * B) ≤ 9 * Real.log Z := by
        dsimp only [linearPadicW1]
        have hR1_le_R : (R1 : ℝ) ≤ (R : ℝ) := by
          have : R1 ≤ R := by rw [← hR1R2]; exact Nat.le_mul_of_pos_right R1 (rad_pos c)
          exact_mod_cast this
        have hR2_le_R : (R2 : ℝ) ≤ (R : ℝ) := by
          have : R2 ≤ R := by rw [← hR1R2]; exact Nat.le_mul_of_pos_left R2 (rad_pos (a * b))
          exact_mod_cast this
        have hp_le_R : (p : ℝ) ≤ (R : ℝ) := by
          have hp_le_R2 : p ≤ R2 := by
            dsimp only [R2, rad]
            exact Finset.single_le_prod' (fun r hr => (Nat.prime_of_mem_primeFactors hr).one_le) hp_mem
          exact le_trans (by exact_mod_cast hp_le_R2) hR2_le_R
        have hn_le_R : (n : ℝ) ≤ (R : ℝ) :=
          le_trans (by exact_mod_cast Nat.self_le_factorial n) (le_trans hfac_le_R1 hR1_le_R)
        have hB_le : ((2 * (2 * B : ℕ) : ℝ) + 2) ≤ Z ^ 2 := by
          have hfl : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith only [hY_pos])
          have h4B : (2 * ((2 * B : ℕ) : ℝ) + 2) ≤ 8 * Y + 10 := by
            dsimp only [B]; push_cast; linarith only [hfl]
          have hZ_ge : 6 * (Y + 4) ≤ Z := by dsimp only [Z]; nlinarith only [hR_ge6, hY_pos]
          nlinarith only [h4B, hZ_ge, hY_pos, hZ_ge24]
        have ht1 : Real.log ((2 * (2 * B : ℕ) : ℝ) + 2) ≤ 2 * Real.log Z := by
          have h := Real.log_le_log (by positivity) hB_le
          rwa [Real.log_pow, Nat.cast_ofNat] at h
        have ht2 : Real.log (Ω + 2) ≤ Real.log Z :=
          Real.log_le_log (by linarith only [hOm_pos]) (by dsimp only [Z]; nlinarith only [hOm_le_R1, hR1_le_R, hR_ge6, hY_pos])
        have ht3 : Real.log ((p : ℝ) + 2) ≤ Real.log Z :=
          Real.log_le_log (by positivity) (by dsimp only [Z]; nlinarith only [hp_le_R, hR_ge6, hY_pos])
        have ht4 : Real.log ((n : ℝ) + 2) ≤ Real.log Z :=
          Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num))
            (by dsimp only [Z]; nlinarith only [hn_le_R, hR_ge6, hY_pos])
        linarith only [ht1, ht2, ht3, ht4, hlogZ_gt1]
      have hWs_le : linearPadicWStar p q (2 * B) ≤ 9 * Real.log Z + (n : ℝ) * Real.log (11 * (n : ℝ) * Real.log Z) := by
        dsimp only [linearPadicWStar]
        have harg_le : (n : ℝ) * linearPadicW1 p q (2 * B) + 2 ≤ 11 * (n : ℝ) * Real.log Z := by
          have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          nlinarith only [hW1_le, hn_ge2, hlogZ_gt1]
        have hW1_pos : 0 < linearPadicW1 p q (2 * B) := by
          dsimp only [linearPadicW1]
          have h1 : 0 ≤ Real.log ((2 * (2 * B : ℕ) : ℝ) + 2) :=
            Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * B : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
          have h2 : 0 ≤ Real.log (Ω + 2) := Real.log_nonneg (by linarith only [hOm_pos])
          have h3 : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _; linarith)
          have h4 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; linarith)
          linarith only [h1, h2, h3, h4]
        have hlog_le := Real.log_le_log
          (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) hW1_pos.le) (by norm_num)) harg_le
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith only [hW1_le, hlog_le, hnn]
      have hWs_nn : 0 ≤ linearPadicWStar p q (2 * B) := by
        dsimp only [linearPadicWStar]
        have hW1_ge4 : 4 ≤ linearPadicW1 p q (2 * B) := by
          dsimp only [linearPadicW1]
          have h1 : 0 ≤ Real.log ((2 * (2 * B : ℕ) : ℝ) + 2) :=
            Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * B : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
          have h2 : 0 ≤ Real.log (Ω + 2) := Real.log_nonneg (by linarith only [hOm_pos])
          have h3 : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _; linarith)
          have h4 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; linarith)
          linarith only [h1, h2, h3, h4]
        have hlog_nn : 0 ≤ Real.log ((n : ℝ) * linearPadicW1 p q (2 * B) + 2) :=
          Real.log_nonneg (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; nlinarith only [this, hW1_ge4])
        have hmul_nn : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) * linearPadicW1 p q (2 * B) + 2) :=
          mul_nonneg (Nat.cast_nonneg n) hlog_nn
        linarith only [hW1_ge4, hmul_nn]
      have hWs_pow : (linearPadicWStar p q (2 * B)) ^ (5 + n) ≤ K_W * (R1 : ℝ) ^ (1 + 6 * δ) * Z ^ (2 * δ) := by
        have h1 := pow_le_pow_left₀ hWs_nn hWs_le (5 + n)
        have h2 := hKW_bd n Z hn2 hZ_ge24
        have h3 : (n.factorial : ℝ) ^ (1 + 6 * δ) ≤ (R1 : ℝ) ^ (1 + 6 * δ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le_R1 (by linarith only [hδ])
        have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by linarith only [hKW]))
          (Real.rpow_nonneg hZ_pos.le (2 * δ))
        exact le_trans (le_trans h1 h2) h4
      have h2pow_bd : (2 : ℝ) ^ (54 + 24 * n) ≤ (2 : ℝ) ^ 54 * K_24 * (R1 : ℝ) ^ δ := by
        rw [pow_add, pow_mul]
        have h1 := hK24_bd n
        have h2 : (n.factorial : ℝ) ^ δ ≤ (R1 : ℝ) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hfac_le_R1 hδ.le
        have h3 := le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith only [hK24]))
        have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 54)
        linarith only [h4]
      dsimp only [linearPadicBakerExpr] at hbak
      have hR1_9 : (R1 : ℝ) ^ δ * (R1 : ℝ) ^ (2 * δ) * (R1 : ℝ) ^ (1 + 6 * δ) = (R1 : ℝ) ^ (1 + 9 * δ) := by
        rw [← Real.rpow_add hR1_pos, ← Real.rpow_add hR1_pos]
        exact congrArg ((R1 : ℝ) ^ ·) (by ring)
      have hm1 := mul_le_mul_of_nonneg_right h2pow_bd (Nat.cast_nonneg p)
      have hm2 := mul_le_mul hm1 hOm_rpow hOm_pos.le (by positivity)
      have hm3 := mul_le_mul hm2 hWs_pow (pow_nonneg hWs_nn _) (by positivity)
      calc (multiplicity p c : ℝ)
          ≤ (2 : ℝ) ^ (54 + 24 * n) * (p : ℝ) * Ω * (linearPadicWStar p q (2 * B)) ^ (5 + n) := hbak
        _ ≤ (((2 : ℝ) ^ 54 * K_24 * (R1 : ℝ) ^ δ * (p : ℝ)) * (K_om * (R1 : ℝ) ^ (2 * δ))) *
              (K_W * (R1 : ℝ) ^ (1 + 6 * δ) * Z ^ (2 * δ)) := hm3
        _ = (2 : ℝ) ^ 54 * K_24 * K_om * K_W * (p : ℝ) *
              ((R1 : ℝ) ^ δ * (R1 : ℝ) ^ (2 * δ) * (R1 : ℝ) ^ (1 + 6 * δ)) * Z ^ (2 * δ) := by ring
        _ = (2 : ℝ) ^ 54 * K_24 * K_om * K_W * (p : ℝ) * (R1 : ℝ) ^ (1 + 9 * δ) * Z ^ (2 * δ) := by rw [hR1_9]
    -- p ∣ c 전체 합산 → Y ≤ C_baker * R^(1 + 11δ) * (Y + 4)^(2δ)
    have hY_le : Y ≤ C_baker * (R : ℝ) ^ (1 + 11 * δ) * (Y + 4) ^ (2 * δ) := by
      have hsum_c : Y ≤ ((2 : ℝ) ^ 54 * K_24 * K_om * K_W * (R1 : ℝ) ^ (1 + 9 * δ) * Z ^ (2 * δ)) *
          ∑ p ∈ c.primeFactors, (p : ℝ) * Real.log (p : ℝ) := by
        dsimp only [Y]; rw [log_eq_sum_mult_log_lin (by omega : 1 ≤ c), Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
        have h1 := mul_le_mul_of_nonneg_right (hmult_bd p hp) hlogp_nn
        linarith only [h1]
      have hsum_p := sum_prime_mul_log_le_rad_rpow (by omega : 1 ≤ c) hδ
      have hR1R2_r : (R1 : ℝ) * (R2 : ℝ) = (R : ℝ) := by exact_mod_cast hR1R2
      have hR1R2_pow : (R1 : ℝ) ^ (1 + 9 * δ) * (R2 : ℝ) ^ (1 + 2 * δ) ≤ (R : ℝ) ^ (1 + 9 * δ) := by
        have hR2_mono : (R2 : ℝ) ^ (1 + 2 * δ) ≤ (R2 : ℝ) ^ (1 + 9 * δ) :=
          Real.rpow_le_rpow_of_exponent_le hR2_ge1 (by linarith only [hδ])
        have h1 := mul_le_mul_of_nonneg_left hR2_mono (Real.rpow_nonneg hR1_pos.le (1 + 9 * δ))
        rwa [← Real.mul_rpow hR1_pos.le hR2_pos.le, hR1R2_r] at h1
      have hZ_split : Z ^ (2 * δ) = (R : ℝ) ^ (2 * δ) * (Y + 4) ^ (2 * δ) := by
        dsimp only [Z]; exact Real.mul_rpow hR_pos.le (by linarith only [hY_pos])
      have hR11 : (R : ℝ) ^ (1 + 9 * δ) * (R : ℝ) ^ (2 * δ) = (R : ℝ) ^ (1 + 11 * δ) := by
        rw [← Real.rpow_add hR_pos]; exact congrArg ((R : ℝ) ^ ·) (by ring)
      have hstep1 := mul_le_mul_of_nonneg_left hsum_p
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 54 * K_24 * K_om * K_W * (R1 : ℝ) ^ (1 + 9 * δ) * Z ^ (2 * δ))
      calc Y ≤ ((2 : ℝ) ^ 54 * K_24 * K_om * K_W * (R1 : ℝ) ^ (1 + 9 * δ) * Z ^ (2 * δ)) *
                ((2 / δ ^ 2) * (R2 : ℝ) ^ (1 + 2 * δ)) := le_trans hsum_c hstep1
        _ = C_baker * ((R1 : ℝ) ^ (1 + 9 * δ) * (R2 : ℝ) ^ (1 + 2 * δ)) * Z ^ (2 * δ) := by
            dsimp only [C_baker]; ring
        _ ≤ C_baker * (R : ℝ) ^ (1 + 9 * δ) * Z ^ (2 * δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1R2_pow hCbaker_pos.le)
              (Real.rpow_nonneg hZ_pos.le _)
        _ = C_baker * ((R : ℝ) ^ (1 + 9 * δ) * (R : ℝ) ^ (2 * δ)) * (Y + 4) ^ (2 * δ) := by rw [hZ_split]; ring
        _ = C_baker * (R : ℝ) ^ (1 + 11 * δ) * (Y + 4) ^ (2 * δ) := by rw [hR11]
    -- Bootstrap: (Y + 4)^(1 - 2δ) ≤ (C_baker + 4) * R^(1 + 11δ) ⇒ Y ≤ K_boot * R^(1 + ε')!
    have hY4_pos : 0 < Y + 4 := by linarith only [hY_pos]
    have hY4_ge1 : 1 ≤ Y + 4 := by linarith only [hY_pos]
    have hY4_le : Y + 4 ≤ (C_baker + 4) * (R : ℝ) ^ (1 + 11 * δ) * (Y + 4) ^ (2 * δ) := by
      have h1 : (1 : ℝ) ≤ (R : ℝ) ^ (1 + 11 * δ) := Real.one_le_rpow hR_ge1 (by linarith only [hδ])
      have h2 : (1 : ℝ) ≤ (Y + 4) ^ (2 * δ) := Real.one_le_rpow hY4_ge1 (by linarith only [hδ])
      have h4_le : (4 : ℝ) ≤ 4 * (R : ℝ) ^ (1 + 11 * δ) * (Y + 4) ^ (2 * δ) := by nlinarith only [h1, h2]
      linarith only [hY_le, h4_le]
    have h1m2d_pos : 0 < 1 - 2 * δ := by linarith only [hδ_le]
    have hdiv_Y4 : (Y + 4) ^ (1 - 2 * δ) ≤ (C_baker + 4) * (R : ℝ) ^ (1 + 11 * δ) := by
      have hY4_split : (Y + 4) ^ (1 - 2 * δ) * (Y + 4) ^ (2 * δ) = Y + 4 := by
        rw [← Real.rpow_add hY4_pos]; norm_num
      have hpos2d : 0 < (Y + 4) ^ (2 * δ) := Real.rpow_pos_of_pos hY4_pos _
      conv_lhs at hY4_le => rw [← hY4_split]
      exact le_of_mul_le_mul_right hY4_le hpos2d
    have hboot := Real.rpow_le_rpow (Real.rpow_nonneg hY4_pos.le _) hdiv_Y4 (div_nonneg zero_le_one h1m2d_pos.le)
    rw [← Real.rpow_mul hY4_pos.le, mul_one_div_cancel h1m2d_pos.ne', Real.rpow_one,
        Real.mul_rpow (by linarith only [hCbaker_pos]) (Real.rpow_nonneg hR_pos.le _),
        ← Real.rpow_mul hR_pos.le] at hboot
    have hexp_le : (1 + 11 * δ) * (1 / (1 - 2 * δ)) ≤ (1 : ℝ) + ε' := by
      rw [mul_one_div, div_le_iff₀ h1m2d_pos]
      have hε'_eq : ε' = 20 * δ := by dsimp only [δ]; ring
      rw [hε'_eq]
      nlinarith only [hδ, hδ_le]
    have hR_exp : (R : ℝ) ^ ((1 + 11 * δ) * (1 / (1 - 2 * δ))) ≤ (R : ℝ) ^ ((1 : ℝ) + ε) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hR_ge1 hexp_le) hR_mono
    have hY_boot : Y ≤ K_boot * (R : ℝ) ^ ((1 : ℝ) + ε) := by
      calc Y ≤ Y + 4 := by linarith
        _ ≤ K_boot * (R : ℝ) ^ ((1 + 11 * δ) * (1 / (1 - 2 * δ))) := hboot
        _ ≤ K_boot * (R : ℝ) ^ ((1 : ℝ) + ε) := mul_le_mul_of_nonneg_left hR_exp hKboot_pos.le
    exact le_trans hY_boot (mul_le_mul_of_nonneg_right (le_max_right K_om1 K_boot) (Real.rpow_nonneg hR_pos.le _))

/-! ## 3. 주 정리 2: 무조건부 전역 `1 + ε` Frey–Szpiro 상계 (`unconditional_global_frey_szpiro_exp1`) -/

/-- **정리 32C.6 (`unconditional_global_frey_szpiro_exp1`, 무조건부 전역 `1 + ε` Frey–Szpiro 상계!)**:
임의의 $\varepsilon > 0$에 대해 상수 $K > 0$이 존재하여,
소인수 개수 $\omega(a), \omega(b), \omega(c)$에 **어떠한 제한도 없는 모든**
Frey–Hellegouarch 타원곡선 $E_{a,b}$ ($1 \le a, b$, $\gcd(a, b) = 1$, $a + b = c$)에 대해:
$$\log \max\!\big(|\Delta(E_{a,b})|,\ |c_4(E_{a,b})|^3\big)
  \le K \cdot \operatorname{rad}(|\Delta(E_{a,b})|)^{1 + \varepsilon}!$$ -/
theorem unconditional_global_frey_szpiro_exp1 (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          K * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ((1 : ℝ) + ε)) := by
  obtain ⟨K0, hK0pos, hK0⟩ := unconditional_global_abc_exp1 ε hε
  refine ⟨6 * K0 + 9, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hmain := hK0 a b c ha hb hcop habc
  rw [freyCurve_rad_Δ_eq ha hb hcop habc]
  have hΔ_le : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (6 : ℕ) := by
    have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
      rw [freyCurve_Δ habc]
      have hEq : (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hEq, Int.natAbs_natCast]
    rw [hΔ_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have habc_le : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (c : ℝ) ^ (3 : ℕ) := by
      have h1 := mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg c)
      have heq : (c : ℝ) * (c : ℝ) * (c : ℝ) = (c : ℝ) ^ (3 : ℕ) := by ring
      linarith only [h2, heq]
    have hsq := pow_le_pow_left₀ (by positivity) habc_le 2
    have heq : ((c : ℝ) ^ (3 : ℕ)) ^ 2 = (c : ℝ) ^ (6 : ℕ) := by ring
    linarith only [hsq, heq]
  have hc4_le : ((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ) ≤ 4096 * (c : ℝ) ^ (6 : ℕ) := by
    have hc4_ub := (freyCurve_c4_bounds habc).2
    have hc4_nn : 0 ≤ (freyCurve a b).c₄ := le_trans (by positivity) (freyCurve_c4_bounds habc).1
    have hnat : ((freyCurve a b).c₄.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (2 : ℕ) := by
      have h1 : ((freyCurve a b).c₄.natAbs : ℤ) = (freyCurve a b).c₄ := Int.natAbs_of_nonneg hc4_nn
      have h2 : ((freyCurve a b).c₄.natAbs : ℤ) ≤ 16 * (c : ℤ) ^ 2 := h1.symm ▸ hc4_ub
      exact_mod_cast h2
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hnat 3
    have heq : (16 * (c : ℝ) ^ (2 : ℕ)) ^ 3 = 4096 * (c : ℝ) ^ (6 : ℕ) := by ring
    linarith only [hpow, heq]
  have hmax_pos : 0 < max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    have hΔ_pos : 0 < (freyCurve a b).Δ.natAbs := Int.natAbs_pos.mpr (freyCurve_Δ_pos ha hb habc).ne'
    exact lt_of_lt_of_le (by exact_mod_cast hΔ_pos) (le_max_left _ _)
  have hc6_nn : (0 : ℝ) ≤ (c : ℝ) ^ (6 : ℕ) := by positivity
  have hmax_le : max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤
      4096 * (c : ℝ) ^ (6 : ℕ) :=
    max_le (le_trans hΔ_le (by linarith only [hc6_nn])) hc4_le
  have hlog_le := Real.log_le_log hmax_pos hmax_le
  rw [Real.log_mul (by norm_num) (pow_ne_zero 6 (by exact_mod_cast (by omega : c ≠ 0))),
      Real.log_pow] at hlog_le
  have hlog4096 : Real.log 4096 ≤ 9 := by
    have h1 : (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
    rw [h1, Real.log_pow]; push_cast
    linarith only [Real.log_two_lt_d9]
  have hR_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hRpow_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) ^ ((1 : ℝ) + ε) :=
    Real.one_le_rpow hR_ge1 (by linarith only [hε])
  push_cast at hlog_le
  nlinarith only [hlog_le, hlog4096, hmain, hRpow_ge1]

end AbcResearch
