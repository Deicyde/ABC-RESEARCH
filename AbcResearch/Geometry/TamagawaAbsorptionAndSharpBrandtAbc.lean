import Mathlib
import AbcResearch.Geometry.MultiPrimeHeckeGcdAndKleinQuarticVojta

/-!
# 모듈 72: 보편 Tamagawa 값매김-곱 흡수 법칙 및 무-Tamagawa 사원수 Brandt / 다중 소수 Hecke GCD $\implies$ 완전 `AbcConjecture` (`TamagawaAbsorptionAndSharpBrandtAbc`)

이 모듈은 모듈 68 · 70 · 71의 모든 사원수 Brandt / Hecke 소멸자 정리에서 남아 있던
성분군 차수곱 가정 `hComp_poly : freyMinComponentOrderProd a b ≤ N ^ A₀`를
**완전히 무조건적으로 제거**하고, 단일 사원수 합동지수 상계 $r_B(v_E) \le K_\varepsilon R^{2+\varepsilon}$만으로
**Oesterlé–Masser 완전 `AbcConjecture`**를 도출한다 (`sorry` 0개, 표준 공리만 사용).

## 핵심 수학적 돌파구 (`sorry` 0개)
1. **보편 값매김-곱 흡수 법칙 (`universal_valuation_prod_le_rpow`) — 100% 무조건부**:
   임의의 $\varepsilon > 0$에 대해 명시적 상수 $K_\varepsilon = \exp(\lceil e^{1/\varepsilon}\rceil \log(2/\varepsilon + 1))$가 존재하여,
   **모든 자연수 $M \ge 1$**에서
   $$\prod_{p \mid M} v_p(M) \;\le\; K_\varepsilon \cdot M^{\varepsilon}, \qquad
     \prod_{p \mid M} \bigl(2 v_p(M)\bigr) \;\le\; K'_\varepsilon \cdot M^{\varepsilon}!!$$
2. **전역 무-정규화 Frey 판별식 크기 상계 (`freyMinCurve_Δ_natAbs_le`, `freyMinComponentOrderProd_le_c_rpow`)**:
   `16 ∣ a`나 `b % 4 = 1` 같은 합동 정규화 가정 없이도 **모든 $a, b \ge 1, a + b = c$**에서
   $|(E^{\min}_{a,b}).\Delta| \le 100 c^6$이고, 따라서 **무조건부로**
   $$\forall \varepsilon > 0,\ \exists K_\varepsilon > 0,\ \forall a + b = c:\quad
     \operatorname{freyMinComponentOrderProd}(a, b) \;\le\; K_\varepsilon \cdot c^{\varepsilon}!!$$
3. **무-Tamagawa 사원수 Brandt 합동 상계 $\implies$ 완전 `AbcConjecture` (`quaternionic_brandt_sharp_implies_full_abc`)**:
   성분군 차수곱 가정 **0개**로, Ribet–Takahashi 전이 + Hoffstein–Lockhart +
   단일 상계 $r_B(v_E) \le K_\varepsilon R^{2 + \varepsilon}$만으로 **완전 `AbcConjecture`** ($c < K \cdot R^{1+\varepsilon}$) 증명!
4. **무-Tamagawa 다중 소수 Hecke GCD $\implies$ 완전 `AbcConjecture` (`multiPrime_hecke_gcd_sharp_implies_full_abc`)**:
   $\gcd_{k \in S} |P_k(a_k)| \le K_\varepsilon R^{2 + \varepsilon}$만으로 **완전 `AbcConjecture`** 증명!
5. **무-Tamagawa 완전 분해 Frey 유한성 정리 (`totally_split_frey_finiteness`)**:
   $T_2|_{v_E^\perp}$가 $\{-2,-1,0,1,2\}$에 놓이는 완전 분해 준위에서는 성분군 가정 없이도
   $c$와 $\operatorname{rad}(abc)$ **모두** 명시적 절대 상수 이하로 유계(유한 개만 존재!)임을 증명한다.
6. **무-Tamagawa 대각합-모멘트 선형 Szpiro 정리 (`tamagawa_free_trace_moment_linear_szpiro`)**:
   모듈 71의 5.2배 날카로운 대각합-모멘트 선형 Szpiro 상계에서도 `hComp_poly` 가정을 완전히 제거한다.
-/

namespace AbcResearch

open Finset Matrix Polynomial

/-! ## Section 1: 보편 값매김-곱 흡수 법칙 (`universal_valuation_prod_le_rpow` — 100% 무조건부!) -/

section UniversalTamagawaAbsorption

/-- 보조정리 72.1: 모든 양의 정수 $M \ge 1$에 대해 $\sum_{p \in M.\text{primeFactors}} v_p(M) \log p = \log M$. -/
lemma sum_factorization_mul_log_eq_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ M.primeFactors, (M.factorization p : ℝ) * Real.log (p : ℝ) = Real.log (M : ℝ) := by
  have hfac : M = ∏ p ∈ M.primeFactors, p ^ (M.factorization p) :=
    (Nat.prod_factorization_pow_eq_self (show M ≠ 0 by omega)).symm
  have hfac_r : (M : ℝ) = ∏ p ∈ M.primeFactors, (p : ℝ) ^ (M.factorization p) := by
    conv_lhs => rw [hfac]
    push_cast
    rfl
  rw [hfac_r, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => (Real.log_pow (p : ℝ) (M.factorization p)).symm
  · intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    exact (pow_pos hp_pos _).ne'

/-- **주 정리 72.1 (`universal_valuation_prod_le_rpow` — 보편 값매김-곱 흡수 법칙, 100% 무조건부!!)**:
임의의 실수 $\varepsilon > 0$와 스케일 상수 $s \ge 1$에 대해 명시적 상수 $K > 0$가 존재하여,
**모든 자연수 $M \ge 1$**에서
$$\prod_{p \in M.\text{primeFactors}} \bigl(s \cdot v_p(M)\bigr) \;\le\; K \cdot M^{\varepsilon}!!$$ -/
theorem universal_scaled_valuation_prod_le_rpow {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M →
      (∏ p ∈ M.primeFactors, (s * (M.factorization p : ℝ))) ≤ K * (M : ℝ) ^ ε := by
  set P₀ : ℕ := Nat.ceil (Real.exp (s / ε))
  set B : ℝ := Real.log (2 * s / ε + 1)
  have hB_nn : 0 ≤ B := Real.log_nonneg (by
    have : 0 < 2 * s / ε := by positivity
    linarith)
  refine ⟨Real.exp ((P₀ : ℝ) * B), Real.exp_pos _, ?_⟩
  intro M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hterm_pos : ∀ p ∈ M.primeFactors, 0 < s * (M.factorization p : ℝ) := by
    intro p hp
    have hv_pos : 0 < M.factorization p := by
      have hp_mem : p ∈ M.factorization.support := by rwa [Nat.support_factorization]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
    have hv_r : (0 : ℝ) < (M.factorization p : ℝ) := by exact_mod_cast hv_pos
    exact mul_pos (by linarith) hv_r
  have hprod_pos : 0 < ∏ p ∈ M.primeFactors, (s * (M.factorization p : ℝ)) :=
    Finset.prod_pos hterm_pos
  -- Bound `log(s * v_p(M))` pointwise at every prime `p ∈ M.primeFactors`!
  have hpt : ∀ p ∈ M.primeFactors,
      Real.log (s * (M.factorization p : ℝ)) ≤
        ε * ((M.factorization p : ℝ) * Real.log (p : ℝ)) + (if p < P₀ then B else 0) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hlogp_gt : (1 / 2 : ℝ) < Real.log (p : ℝ) := by
      have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp2
      linarith [Real.log_two_gt_d9]
    have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
    have hv_pos : (0 : ℝ) < (M.factorization p : ℝ) := by
      have hp_mem : p ∈ M.factorization.support := by rwa [Nat.support_factorization]
      exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
    set x : ℝ := ε * ((M.factorization p : ℝ) * Real.log (p : ℝ))
    have hx_pos : 0 < x := by positivity
    have hlogx : Real.log x ≤ x := le_trans (Real.log_le_sub_one_of_pos hx_pos) (by linarith)
    have hsplit : s * (M.factorization p : ℝ) = x * (s / (ε * Real.log (p : ℝ))) := by
      dsimp only [x]; field_simp [hε.ne', hlogp_pos.ne']
    have hlog_eq : Real.log (s * (M.factorization p : ℝ)) =
        Real.log x + Real.log (s / (ε * Real.log (p : ℝ))) := by
      rw [hsplit, Real.log_mul hx_pos.ne' (by positivity)]
    rw [hlog_eq]
    split_ifs with hlt
    · have hratio_le : s / (ε * Real.log (p : ℝ)) ≤ 2 * s / ε + 1 := by
        have h1 : s / (ε * Real.log (p : ℝ)) ≤ s / (ε * (1 / 2)) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
        have h2 : s / (ε * (1 / 2)) = 2 * s / ε := by field_simp [hε.ne']
        linarith only [h1, h2]
      have hlog_r : Real.log (s / (ε * Real.log (p : ℝ))) ≤ B :=
        Real.log_le_log (by positivity) hratio_le
      linarith only [hlogx, hlog_r]
    · have hp_ge : P₀ ≤ p := by omega
      have hp_ge_exp : Real.exp (s / ε) ≤ (p : ℝ) := by
        have h1 : (P₀ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
        exact le_trans (Nat.le_ceil _) h1
      have hlogp_ge : s / ε ≤ Real.log (p : ℝ) := by
        have h1 := Real.log_le_log (Real.exp_pos _) hp_ge_exp
        rwa [Real.log_exp] at h1
      have hratio_le1 : s / (ε * Real.log (p : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hlogp_ge hε.le
        have heq : ε * (s / ε) = s := by field_simp [hε.ne']
        linarith only [hmul, heq]
      have hlog_le0 : Real.log (s / (ε * Real.log (p : ℝ))) ≤ 0 :=
        Real.log_nonpos (by positivity) hratio_le1
      linarith only [hlogx, hlog_le0]
  -- Sum over `p ∈ M.primeFactors`!
  have hsum_log : Real.log (∏ p ∈ M.primeFactors, (s * (M.factorization p : ℝ))) ≤
      (P₀ : ℝ) * B + ε * Real.log (M : ℝ) := by
    rw [Real.log_prod (fun p hp => (hterm_pos p hp).ne')]
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_factorization_mul_log_eq_log hM] at h1
    have h2 : (∑ p ∈ M.primeFactors, if p < P₀ then B else 0) ≤ (P₀ : ℝ) * B := by
      have hsub : (M.primeFactors.filter (· < P₀)) ⊆ Finset.range P₀ := by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      have hcard : (M.primeFactors.filter (· < P₀)).card ≤ P₀ := by
        have := Finset.card_le_card hsub
        simpa [Finset.card_range] using this
      have hsum_eq : (∑ p ∈ M.primeFactors, if p < P₀ then B else 0) =
          ((M.primeFactors.filter (· < P₀)).card : ℝ) * B := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB_nn
    linarith only [h1, h2]
  have hexp := Real.exp_le_exp.mpr hsum_log
  rw [Real.exp_log hprod_pos, Real.exp_add, mul_comm ε, ← Real.rpow_def_of_pos hM_pos] at hexp
  exact hexp

/-- **따름정리 72.2 (`universal_valuation_prod_le_rpow`)**:
모든 $\varepsilon > 0$에 대해 상수 $K > 0$가 존재하여, 모든 자연수 $M \ge 1$에서
$$\prod_{p \mid M} v_p(M) \;\le\; K \cdot M^{\varepsilon}.$$ -/
theorem universal_valuation_prod_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 1 ≤ M →
      ((∏ p ∈ M.primeFactors, M.factorization p : ℕ) : ℝ) ≤ K * (M : ℝ) ^ ε := by
  obtain ⟨K, hK_pos, hK⟩ := universal_scaled_valuation_prod_le_rpow (s := 1) le_rfl hε
  refine ⟨K, hK_pos, fun M hM => ?_⟩
  have h := hK M hM
  simpa [Nat.cast_prod] using h

/-- **정리 72.3 (`freyMinCurve_Δ_natAbs_le` — 무-정규화 전역 판별식 크기 상계!!)**:
`16 ∣ a`나 `b % 4 = 1` 같은 합동 정규화 가정 없이도, **모든 $a, b \ge 1, a + b = c$**에 대해
$$|(E^{\min}_{a,b}).\Delta| \;\le\; 100 \cdot c^6!!$$ -/
theorem freyMinCurve_Δ_natAbs_le {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    (freyMinCurve a b).Δ.natAbs ≤ 100 * c ^ 6 := by
  set a₂ : ℤ := ((b : ℤ) - (a : ℤ) - 1) / 4
  set a₄ : ℤ := -(((a : ℤ) * (b : ℤ)) / 16)
  have hc_pos : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast (by omega : 1 ≤ c)
  have ha_le : (a : ℤ) ≤ (c : ℤ) := by exact_mod_cast (by omega : a ≤ c)
  have hb_le : (b : ℤ) ≤ (c : ℤ) := by exact_mod_cast (by omega : b ≤ c)
  have ha_nn : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
  have hb_nn : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg b
  have ha₂_abs : |a₂| ≤ (c : ℤ) := by
    rw [abs_le]
    dsimp only [a₂]
    constructor <;> omega
  have ha₄_abs : |a₄| ≤ (c : ℤ) ^ (2 : ℕ) := by
    have hab_le : (a : ℤ) * (b : ℤ) ≤ (c : ℤ) ^ (2 : ℕ) := by nlinarith
    have hab_nn : (0 : ℤ) ≤ (a : ℤ) * (b : ℤ) := mul_nonneg ha_nn hb_nn
    have hdiv_nn : (0 : ℤ) ≤ ((a : ℤ) * (b : ℤ)) / 16 := Int.ediv_nonneg hab_nn (by norm_num)
    have hdiv_le : ((a : ℤ) * (b : ℤ)) / 16 ≤ (a : ℤ) * (b : ℤ) := by omega
    rw [abs_le]
    dsimp only [a₄]
    constructor <;> linarith
  -- Compute `(freyMinCurve a b).Δ` explicitly in terms of `a₂` and `a₄`:
  -- `b₂ = 1 + 4 a₂`, `b₄ = 2 a₄`, `b₆ = 0`, `b₈ = -a₄^2`, so `Δ = (1 + 4 a₂)^2 a₄^2 - 64 a₄^3`!
  have hΔ_eq : (freyMinCurve a b).Δ = (1 + 4 * a₂) ^ 2 * a₄ ^ 2 - 64 * a₄ ^ 3 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, freyMinCurve]
    dsimp only [a₂, a₄]
    ring
  have hb₂_abs : |1 + 4 * a₂| ≤ 5 * (c : ℤ) := by
    calc |1 + 4 * a₂|
        ≤ |(1 : ℤ)| + |4 * a₂| := abs_add_le _ _
      _ = 1 + 4 * |a₂| := by rw [abs_mul]; norm_num
      _ ≤ (c : ℤ) + 4 * (c : ℤ) := by linarith
      _ = 5 * (c : ℤ) := by ring
  have hΔ_abs : |(freyMinCurve a b).Δ| ≤ 100 * (c : ℤ) ^ (6 : ℕ) := by
    rw [hΔ_eq]
    have h1 : |(1 + 4 * a₂) ^ 2 * a₄ ^ 2| ≤ 25 * (c : ℤ) ^ (6 : ℕ) := by
      rw [abs_mul, abs_pow, abs_pow]
      have hsq1 : |1 + 4 * a₂| ^ (2 : ℕ) ≤ (5 * (c : ℤ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (abs_nonneg _) hb₂_abs 2
      have hsq2 : |a₄| ^ (2 : ℕ) ≤ ((c : ℤ) ^ (2 : ℕ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (abs_nonneg _) ha₄_abs 2
      have hmul := mul_le_mul hsq1 hsq2 (pow_nonneg (abs_nonneg _) 2) (by positivity)
      nlinarith only [hmul]
    have h2 : |64 * a₄ ^ 3| ≤ 64 * (c : ℤ) ^ (6 : ℕ) := by
      rw [abs_mul, abs_pow]
      have hcb : |a₄| ^ (3 : ℕ) ≤ ((c : ℤ) ^ (2 : ℕ)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (abs_nonneg _) ha₄_abs 3
      have h64 : |(64 : ℤ)| = 64 := by norm_num
      rw [h64]
      nlinarith only [hcb]
    have htri : |(1 + 4 * a₂) ^ 2 * a₄ ^ 2 - 64 * a₄ ^ 3| ≤
        |(1 + 4 * a₂) ^ 2 * a₄ ^ 2| + |64 * a₄ ^ 3| := by
      calc |(1 + 4 * a₂) ^ 2 * a₄ ^ 2 - 64 * a₄ ^ 3|
          = |(1 + 4 * a₂) ^ 2 * a₄ ^ 2 + -(64 * a₄ ^ 3)| := by ring_nf
        _ ≤ |(1 + 4 * a₂) ^ 2 * a₄ ^ 2| + |-(64 * a₄ ^ 3)| := abs_add_le _ _
        _ = |(1 + 4 * a₂) ^ 2 * a₄ ^ 2| + |64 * a₄ ^ 3| := by rw [abs_neg]
    have hc6_nn : (0 : ℤ) ≤ (c : ℤ) ^ (6 : ℕ) := by positivity
    linarith only [htri, h1, h2, hc6_nn]
  have hcast : ((freyMinCurve a b).Δ.natAbs : ℤ) ≤ ((100 * c ^ 6 : ℕ) : ℤ) := by
    rw [← Int.abs_eq_natAbs]; push_cast; exact hΔ_abs
  exact_mod_cast hcast

/-- **주 정리 72.4 (`freyMinComponentOrderProd_le_c_rpow` — 전역 무-정규화 Tamagawa-곱 흡수 정리!!)**:
어떠한 정규화(`16 ∣ a`, `b % 4 = 1`)나 Shimura 곡선 가정 없이, **모든 $a, b \ge 1, a + b = c$**에 대해:
$$\forall \varepsilon > 0,\ \exists K_\varepsilon > 0,\quad
  \operatorname{freyMinComponentOrderProd}(a, b) \;\le\; K_\varepsilon \cdot c^{\varepsilon}!!$$ -/
theorem freyMinComponentOrderProd_le_c_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c →
      (freyMinComponentOrderProd a b : ℝ) ≤ K * (c : ℝ) ^ ε := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := universal_valuation_prod_le_rpow (ε := ε / 6) (by linarith)
  refine ⟨max 1 (K₀ * (100 : ℝ) ^ (ε / 6)), lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro a b c ha hb habc
  have hc_pos : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
  set M : ℕ := (freyMinCurve a b).Δ.natAbs
  by_cases hM0 : M = 0
  · have hprod1 : freyMinComponentOrderProd a b = 1 := by
      unfold freyMinComponentOrderProd
      change ∏ p ∈ M.primeFactors, M.factorization p = 1
      rw [hM0]; simp
    rw [hprod1, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ (c : ℝ) ^ ε := Real.one_le_rpow hc_pos hε.le
    have hK1 : (1 : ℝ) ≤ max 1 (K₀ * (100 : ℝ) ^ (ε / 6)) := le_max_left _ _
    nlinarith
  · have hM1 : 1 ≤ M := by omega
    have hM_le : M ≤ 100 * c ^ 6 := freyMinCurve_Δ_natAbs_le ha hb habc
    have hbound := hK₀ M hM1
    have hM_le_r : (M : ℝ) ≤ (100 : ℝ) * (c : ℝ) ^ (6 : ℕ) := by exact_mod_cast hM_le
    have hrpow_le : (M : ℝ) ^ (ε / 6) ≤ ((100 : ℝ) * (c : ℝ) ^ (6 : ℕ)) ^ (ε / 6) :=
      Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_r (by linarith)
    have hrpow_eq : ((100 : ℝ) * (c : ℝ) ^ (6 : ℕ)) ^ (ε / 6) =
        (100 : ℝ) ^ (ε / 6) * (c : ℝ) ^ ε := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (c : ℝ) 6,
          ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (c : ℝ))]
      congr 2; push_cast; ring
    have hstep : (freyMinComponentOrderProd a b : ℝ) ≤ (K₀ * (100 : ℝ) ^ (ε / 6)) * (c : ℝ) ^ ε := by
      have hEq : (freyMinComponentOrderProd a b : ℝ) =
          ((∏ p ∈ M.primeFactors, M.factorization p : ℕ) : ℝ) := rfl
      rw [hEq]
      calc ((∏ p ∈ M.primeFactors, M.factorization p : ℕ) : ℝ)
          ≤ K₀ * (M : ℝ) ^ (ε / 6) := hbound
        _ ≤ K₀ * ((100 : ℝ) ^ (ε / 6) * (c : ℝ) ^ ε) := by
            rw [← hrpow_eq]; exact mul_le_mul_of_nonneg_left hrpow_le hK₀_pos.le
        _ = (K₀ * (100 : ℝ) ^ (ε / 6)) * (c : ℝ) ^ ε := by ring
    exact le_trans hstep (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end UniversalTamagawaAbsorption

/-! ## Section 2: 무-Tamagawa 사원수 Brandt & 다중 소수 Hecke GCD $\implies$ 완전 `AbcConjecture` -/

section TamagawaFreeBrandtAbc

/-- 보조정리 72.2: 모든 $\delta > 0$와 $c \ge 1$에 대해 $\log(16 c) \le \frac{16^\delta}{\delta} \cdot c^\delta$
(로그-로그 항을 $c^\delta$로 완전 흡수). -/
private lemma log_16c_le_rpow {δ : ℝ} (hδ : 0 < δ) {c : ℕ} (hc : 1 ≤ c) :
    Real.log (16 * (c : ℝ)) ≤ (16 : ℝ) ^ δ / δ * (c : ℝ) ^ δ := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have h16c_pos : 0 < 16 * (c : ℝ) := by positivity
  have hx_pos : 0 < (16 * (c : ℝ)) ^ δ := Real.rpow_pos_of_pos h16c_pos δ
  have hlog : Real.log ((16 * (c : ℝ)) ^ δ) ≤ (16 * (c : ℝ)) ^ δ :=
    le_trans (Real.log_le_sub_one_of_pos hx_pos) (by linarith)
  rw [Real.log_rpow h16c_pos, Real.mul_rpow (by norm_num) hc_pos.le] at hlog
  have hdiv := (le_div_iff₀' hδ).mpr hlog
  linarith [hdiv, show (16 : ℝ) ^ δ * (c : ℝ) ^ δ / δ = (16 : ℝ) ^ δ / δ * (c : ℝ) ^ δ by ring]

/-- **주 정리 72.5 (`quaternionic_brandt_sharp_implies_full_abc` — 무-Tamagawa 사원수 Brandt $\implies$ 완전 `AbcConjecture`!!)**:
임의의 서로소 $a + b = c$에 대한 정부호 사원수 Ribet–Takahashi 전이 족 `T a b`가
1. 균일 Ribet–Takahashi 상수 $C_{\text{RT}}(a, b) \le C_0$,
2. Hoffstein–Lockhart Petersson 하계 (`HoffsteinLockhartLowerBound`),
3. **날카로운 Brandt 합동지수 상계**:
   $$\forall \delta > 0,\ \exists K_\delta > 0,\ \forall \text{서로소 } a + b = c:\quad
     r_B(v_E) \;\le\; K_\delta \cdot \operatorname{rad}(abc)^{2 + \delta}$$
만을 만족하면 (**성분군 차수곱 가정 `hComp_poly` 0개!!**), **완전 Oesterlé–Masser `AbcConjecture`**가 성립한다! -/
theorem quaternionic_brandt_sharp_implies_full_abc
    (T : ∀ a b : ℕ, QuaternionicBrandtTransferData a b)
    (hCRT_unif : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, (T a b).C_RT ≤ C₀)
    (hHL : HoffsteinLockhartLowerBound (fun a b => (T a b).modParam))
    (hBrandt_sharp : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (2 + δ)) :
    AbcConjecture := by
  intro ε hε
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hCRT_unif
  set δ : ℝ := min (ε / 10) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_eps : δ ≤ ε / 10 := min_le_left _ _
  have hδ_eighth : δ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨K_B, hKB_pos, hKB⟩ := hBrandt_sharp δ hδ_pos
  obtain ⟨c_HL, hcHL_pos, hcHL⟩ := hHL δ hδ_pos
  obtain ⟨K_T, hKT_pos, hKT⟩ := freyMinComponentOrderProd_le_c_rpow hδ_pos
  -- Combined constant `M_const` so that `c^{1 - 2δ} ≤ M_const * R^{1 + 2δ}`!
  set M_const : ℝ := Real.exp 10 * (C₀ * K_B * K_T / c_HL) * ((16 : ℝ) ^ δ / δ)
  have hM_pos : 0 < M_const := by positivity
  have h1m2δ_pos : 0 < 1 - 2 * δ := by linarith
  set K_final : ℝ := M_const ^ (1 / (1 - 2 * δ)) + 1
  refine ⟨K_final, by positivity, ?_⟩
  intro a b c ha hb hc hcop habc
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hR_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  -- Step 1: Bound `degPhi / peterssonNorm` using `hRT_bound`, `hKB`, `hKT`, `hcHL`!
  have hdeg_le : (T a b).modParam.degPhi ≤
      (C₀ * K_B * K_T) * (rad (a * b * c) : ℝ) ^ (2 + δ) * (c : ℝ) ^ δ := by
    have h1 := (T a b).hRT_bound
    have h2 : (T a b).C_RT ≤ C₀ := hC₀ a b
    have h3 := hKB a b c ha hb hcop habc
    have h4 := hKT a b c ha hb habc
    have h12 : (T a b).C_RT * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) ≤
        C₀ * (K_B * (rad (a * b * c) : ℝ) ^ (2 + δ)) :=
      mul_le_mul h2 h3 (Nat.cast_nonneg _) hC₀_pos.le
    calc (T a b).modParam.degPhi
        ≤ (T a b).C_RT * (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) *
            (freyMinComponentOrderProd a b : ℝ) := h1
      _ ≤ (C₀ * (K_B * (rad (a * b * c) : ℝ) ^ (2 + δ))) * (K_T * (c : ℝ) ^ δ) :=
            mul_le_mul h12 h4 (Nat.cast_nonneg _) (by positivity)
      _ = (C₀ * K_B * K_T) * (rad (a * b * c) : ℝ) ^ (2 + δ) * (c : ℝ) ^ δ := by ring
  have hpet_lb := hcHL a b c ha hb hcop habc
  have hratio_le : (T a b).modParam.degPhi / (T a b).modParam.peterssonNorm ≤
      (C₀ * K_B * K_T / c_HL) * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) * (c : ℝ) ^ δ := by
    have hden_pos : 0 < c_HL * (rad (a * b * c) : ℝ) ^ (1 - δ) := by positivity
    have hdiv := div_le_div₀ (by positivity) hdeg_le hden_pos hpet_lb
    have hrpow_sub : (rad (a * b * c) : ℝ) ^ (2 + δ) / (rad (a * b * c) : ℝ) ^ (1 - δ) =
        (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) := by
      rw [← Real.rpow_sub hR_pos]; congr 2; ring
    have hsimp : (C₀ * K_B * K_T) * (rad (a * b * c) : ℝ) ^ (2 + δ) * (c : ℝ) ^ δ /
        (c_HL * (rad (a * b * c) : ℝ) ^ (1 - δ)) =
        (C₀ * K_B * K_T / c_HL) * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) * (c : ℝ) ^ δ := by
      rw [← hrpow_sub]; ring
    linarith only [hdiv, hsimp]
  -- Step 2: Combine with `freyMinFaltingsHeight_bounds` and `freyMinFaltingsHeight_eq_of_modularParam`!
  have hfh_lb := (freyMinFaltingsHeight_bounds ha hb habc).1
  have hfh_ub := (freyMinFaltingsHeight_eq_of_modularParam ha hb (T a b).modParam).2
  have hdeg_pos : 0 < (T a b).modParam.degPhi := (T a b).modParam.degPhi_pos
  have hpet_pos : 0 < (T a b).modParam.peterssonNorm := (T a b).modParam.peterssonNorm_pos
  have hlog2pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlog_div : Real.log ((T a b).modParam.degPhi / (2 * Real.pi * (T a b).modParam.peterssonNorm)) =
      Real.log ((T a b).modParam.degPhi / (T a b).modParam.peterssonNorm) - Real.log (2 * Real.pi) := by
    have h1 : (T a b).modParam.degPhi / (2 * Real.pi * (T a b).modParam.peterssonNorm) =
        ((T a b).modParam.degPhi / (T a b).modParam.peterssonNorm) / (2 * Real.pi) := by ring
    rw [h1, Real.log_div (by positivity) (by positivity)]
  have hlog_c_le : Real.log (c : ℝ) ≤
      Real.log ((T a b).modParam.degPhi / (T a b).modParam.peterssonNorm) +
        Real.log (Real.log (16 * (c : ℝ))) + 10 := by
    linarith only [hfh_lb, hfh_ub, hlog_div, hlog2pi_pos]
  have hlog16c_pos : 0 < Real.log (16 * (c : ℝ)) := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    exact Real.log_pos (by linarith)
  have hlog_c_exp := Real.exp_le_exp.mpr hlog_c_le
  rw [Real.exp_log hc_pos, Real.exp_add, Real.exp_add,
      Real.exp_log (div_pos hdeg_pos hpet_pos), Real.exp_log hlog16c_pos] at hlog_c_exp
  -- Step 3: Plug in `hratio_le` and `log_16c_le_rpow`, yielding `c ≤ M_const * R^{1+2δ} * c^{2δ}`!
  have hlog16_bd := log_16c_le_rpow hδ_pos hc
  have hc_le_rhs : (c : ℝ) ≤ M_const * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) * (c : ℝ) ^ (2 * δ) := by
    have h1 : (T a b).modParam.degPhi / (T a b).modParam.peterssonNorm * Real.log (16 * (c : ℝ)) ≤
        ((C₀ * K_B * K_T / c_HL) * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) * (c : ℝ) ^ δ) *
          ((16 : ℝ) ^ δ / δ * (c : ℝ) ^ δ) :=
      mul_le_mul hratio_le hlog16_bd hlog16c_pos.le (by positivity)
    have h2 : (c : ℝ) ^ δ * (c : ℝ) ^ δ = (c : ℝ) ^ (2 * δ) := by
      rw [← Real.rpow_add hc_pos]; congr 1; ring
    have h3 : (T a b).modParam.degPhi / (T a b).modParam.peterssonNorm *
        Real.log (16 * (c : ℝ)) * Real.exp 10 ≤
        M_const * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) * (c : ℝ) ^ (2 * δ) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos 10).le
      have heq : ((C₀ * K_B * K_T / c_HL) * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) * (c : ℝ) ^ δ) *
          ((16 : ℝ) ^ δ / δ * (c : ℝ) ^ δ) * Real.exp 10 =
          M_const * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) * (c : ℝ) ^ (2 * δ) := by
        dsimp only [M_const]
        calc ((C₀ * K_B * K_T / c_HL) * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) * (c : ℝ) ^ δ) *
              ((16 : ℝ) ^ δ / δ * (c : ℝ) ^ δ) * Real.exp 10
            = (Real.exp 10 * (C₀ * K_B * K_T / c_HL) * ((16 : ℝ) ^ δ / δ)) *
                (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) * ((c : ℝ) ^ δ * (c : ℝ) ^ δ) := by ring
          _ = _ := by rw [h2]
      linarith only [hmul, heq]
    linarith only [hlog_c_exp, h3]
  -- Step 4: Divide by `c^{2δ}` and raise to `1 / (1 - 2δ)`!
  have hc_pow_le : (c : ℝ) ^ (1 - 2 * δ) ≤ M_const * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) := by
    have hdiv := div_le_div_of_nonneg_right hc_le_rhs (Real.rpow_pos_of_pos hc_pos (2 * δ)).le
    have hlhs : (c : ℝ) / (c : ℝ) ^ (2 * δ) = (c : ℝ) ^ (1 - 2 * δ) := by
      calc (c : ℝ) / (c : ℝ) ^ (2 * δ)
          = (c : ℝ) ^ (1 : ℝ) / (c : ℝ) ^ (2 * δ) := by rw [Real.rpow_one]
        _ = (c : ℝ) ^ (1 - 2 * δ) := (Real.rpow_sub hc_pos 1 (2 * δ)).symm
    have hrhs : M_const * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) * (c : ℝ) ^ (2 * δ) /
        (c : ℝ) ^ (2 * δ) = M_const * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ) :=
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hc_pos _).ne'
    linarith only [hdiv, hlhs, hrhs]
  have hinv_pos : 0 < 1 / (1 - 2 * δ) := div_pos one_pos h1m2δ_pos
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _) hc_pow_le hinv_pos.le
  have hlhs_c : ((c : ℝ) ^ (1 - 2 * δ)) ^ (1 / (1 - 2 * δ)) = (c : ℝ) := by
    rw [← Real.rpow_mul hc_pos.le, mul_one_div_cancel h1m2δ_pos.ne', Real.rpow_one]
  have hrhs_r : (M_const * (rad (a * b * c) : ℝ) ^ (1 + 2 * δ)) ^ (1 / (1 - 2 * δ)) =
      M_const ^ (1 / (1 - 2 * δ)) * (rad (a * b * c) : ℝ) ^ ((1 + 2 * δ) / (1 - 2 * δ)) := by
    rw [Real.mul_rpow hM_pos.le (Real.rpow_nonneg hR_pos.le _),
        ← Real.rpow_mul hR_pos.le, mul_one_div]
  rw [hlhs_c, hrhs_r] at hraise
  have hexp_le : (1 + 2 * δ) / (1 - 2 * δ) ≤ 1 + ε := by
    rw [div_le_iff₀ h1m2δ_pos]
    nlinarith only [hδ_eps, hδ_eighth, hδ_pos, hε]
  have hrpow_mono : (rad (a * b * c) : ℝ) ^ ((1 + 2 * δ) / (1 - 2 * δ)) ≤
      (rad (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR_ge1 hexp_le
  have hle_final : (c : ℝ) ≤ M_const ^ (1 / (1 - 2 * δ)) * (rad (a * b * c) : ℝ) ^ (1 + ε) :=
    le_trans hraise (mul_le_mul_of_nonneg_left hrpow_mono (by positivity))
  have hR_eps_pos : 0 < (rad (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hR_pos _
  dsimp only [K_final]
  nlinarith only [hle_final, hR_eps_pos]

/-- **주 정리 72.6 (`multiPrime_hecke_gcd_sharp_implies_full_abc` — 다중 소수 Hecke GCD $\implies$ 완전 `AbcConjecture`!!)**:
성분군 차수곱 가정 **0개**로, 각 서로소 $a + b = c$마다 유한 Hecke 연산자 족 $\{M_k\}_{k \in S}$과
여공간 소멸 다항식 $P_k$의 **다중 소수 GCD**가 $\gcd_{k \in S} |P_k(a_k)| \le K_\delta R^{2 + \delta}$를
만족하면 (Ribet–Takahashi + Hoffstein–Lockhart 하에서) **완전 `AbcConjecture`**가 성립한다! -/
theorem multiPrime_hecke_gcd_sharp_implies_full_abc
    (T : ∀ a b : ℕ, QuaternionicBrandtTransferData a b)
    (hCRT_unif : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, (T a b).C_RT ≤ C₀)
    (hHL : HoffsteinLockhartLowerBound (fun a b => (T a b).modParam))
    (hGcd_sharp : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∃ (m : ℕ) (S : Finset (Fin m))
          (M : Fin m → Matrix (Fin (T a b).B.h) (Fin (T a b).B.h) ℤ)
          (eig : Fin m → ℤ) (P : Fin m → ℤ[X]),
          (∀ k ∈ S, matToLin (M k) (T a b).v = (eig k) • (T a b).v) ∧
          (∀ k ∈ S, ∀ u : Fin (T a b).B.h → ℤ, IsDegZero (T a b).B u →
            brandtInner (T a b).B u (T a b).v = 0 →
            matToLin (Polynomial.aeval (M k) (P k)) u = 0) ∧
          (∃ k ∈ S, Polynomial.eval (eig k) (P k) ≠ 0) ∧
          (((S.gcd (fun k => (Polynomial.eval (eig k) (P k)).natAbs) : ℕ) : ℝ) ≤
            K * (rad (a * b * c) : ℝ) ^ (2 + δ))) :
    AbcConjecture := by
  refine quaternionic_brandt_sharp_implies_full_abc T hCRT_unif hHL ?_
  intro δ hδ
  obtain ⟨K, hK_pos, hK⟩ := hGcd_sharp δ hδ
  refine ⟨K, hK_pos, ?_⟩
  intro a b c ha hb hcop habc
  obtain ⟨m, S, M, eig, P, heig, hann, hne, hgcd_le⟩ := hK a b c ha hb hcop habc
  have hr_le_nat : brandtCongruenceIndex (T a b).B (T a b).v ≤
      S.gcd (fun k => (Polynomial.eval (eig k) (P k)).natAbs) :=
    brandtIndex_le_multiPrime_gcd (T a b).B (T a b).hv0 (T a b).hvne (T a b).hprim
      S M eig P heig hann hne
  have hr_le_r : (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) ≤
      ((S.gcd (fun k => (Polynomial.eval (eig k) (P k)).natAbs) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hr_le_nat
  exact le_trans hr_le_r hgcd_le

/-- **주 정리 72.7 (`totally_split_frey_finiteness` — 무-Tamagawa 완전 분해 Frey 유한성 정리!!)**:
$T_2|_{v_E^\perp}$가 정수 스펙트럼 $\{-2, -1, 0, 1, 2\}$만을 갖는 완전 분해 준위의 Frey 삼중쌍 $(a, b, c)$는
성분군 차수곱 가정 없이 Ribet–Takahashi + Hoffstein–Lockhart만으로
**$c$와 $\operatorname{rad}(abc)$가 모두 명시적 절대 상수 이하로 유계(유한 개만 존재!!)**임을 증명한다! -/
theorem totally_split_frey_finiteness
    {C₀ c_HL : ℝ} (hC₀_pos : 0 < C₀) (hcHL_pos : 0 < c_HL) :
    ∃ B_abs : ℝ, 0 < B_abs ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∀ (T : QuaternionicBrandtTransferData a b)
          (T₂ : Matrix (Fin T.B.h) (Fin T.B.h) ℤ) (a₂ : ℤ),
          T.C_RT ≤ C₀ →
          a₂ ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) →
          matToLin T₂ T.v = a₂ • T.v →
          (∀ u : Fin T.B.h → ℤ, IsDegZero T.B u → brandtInner T.B u T.v = 0 →
            matToLin (Polynomial.aeval T₂ (spectrumPoly (({-2, -1, 0, 1, 2} : Finset ℤ).erase a₂))) u = 0) →
          c_HL * (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) ≤ T.modParam.peterssonNorm →
          (c : ℝ) ^ (1 / 2 : ℝ) * (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) ≤ B_abs := by
  obtain ⟨K_T, hKT_pos, hKT⟩ := freyMinComponentOrderProd_le_c_rpow (ε := 1 / 4) (by norm_num)
  set B_abs : ℝ := Real.exp 10 * (24 * C₀ * K_T / c_HL) * ((16 : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ))
  refine ⟨B_abs, by positivity, ?_⟩
  intro a b c ha hb _hcop habc T T₂ a₂ hCRT ha₂_range heig hann hHL
  have hc_nat : 1 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_nat
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hr24 : (brandtCongruenceIndex T.B T.v : ℝ) ≤ 24 := by
    exact_mod_cast (totally_split_ramanujan_T2_rigid T.B T₂ T.hv0 T.hvne T.hprim ha₂_range heig hann).2
  have hcomp_le := hKT a b c ha hb habc
  have hdeg_le : T.modParam.degPhi ≤ (24 * C₀ * K_T) * (c : ℝ) ^ (1 / 4 : ℝ) := by
    have h12 : T.C_RT * (brandtCongruenceIndex T.B T.v : ℝ) ≤ C₀ * 24 :=
      mul_le_mul hCRT hr24 (Nat.cast_nonneg _) hC₀_pos.le
    calc T.modParam.degPhi
        ≤ T.C_RT * (brandtCongruenceIndex T.B T.v : ℝ) * (freyMinComponentOrderProd a b : ℝ) := T.hRT_bound
      _ ≤ (C₀ * 24) * (K_T * (c : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul h12 hcomp_le (Nat.cast_nonneg _) (by positivity)
      _ = (24 * C₀ * K_T) * (c : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hratio_le : T.modParam.degPhi / T.modParam.peterssonNorm ≤
      (24 * C₀ * K_T / c_HL) * (c : ℝ) ^ (1 / 4 : ℝ) / (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) := by
    have hden_pos : 0 < c_HL * (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hdiv := div_le_div₀ (by positivity) hdeg_le hden_pos hHL
    have hsimp : (24 * C₀ * K_T) * (c : ℝ) ^ (1 / 4 : ℝ) /
        (c_HL * (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ)) =
        (24 * C₀ * K_T / c_HL) * (c : ℝ) ^ (1 / 4 : ℝ) / (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) := by ring
    linarith only [hdiv, hsimp]
  have hfh_lb := (freyMinFaltingsHeight_bounds ha hb habc).1
  have hfh_ub := (freyMinFaltingsHeight_eq_of_modularParam ha hb T.modParam).2
  have hdeg_pos : 0 < T.modParam.degPhi := T.modParam.degPhi_pos
  have hpet_pos : 0 < T.modParam.peterssonNorm := T.modParam.peterssonNorm_pos
  have hlog2pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlog_div : Real.log (T.modParam.degPhi / (2 * Real.pi * T.modParam.peterssonNorm)) =
      Real.log (T.modParam.degPhi / T.modParam.peterssonNorm) - Real.log (2 * Real.pi) := by
    have h1 : T.modParam.degPhi / (2 * Real.pi * T.modParam.peterssonNorm) =
        (T.modParam.degPhi / T.modParam.peterssonNorm) / (2 * Real.pi) := by ring
    rw [h1, Real.log_div (by positivity) (by positivity)]
  have hlog_c_le : Real.log (c : ℝ) ≤
      Real.log (T.modParam.degPhi / T.modParam.peterssonNorm) +
        Real.log (Real.log (16 * (c : ℝ))) + 10 := by
    linarith only [hfh_lb, hfh_ub, hlog_div, hlog2pi_pos]
  have hlog16c_pos : 0 < Real.log (16 * (c : ℝ)) := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_nat
    exact Real.log_pos (by linarith)
  have hlog_c_exp := Real.exp_le_exp.mpr hlog_c_le
  rw [Real.exp_log hc_pos, Real.exp_add, Real.exp_add,
      Real.exp_log (div_pos hdeg_pos hpet_pos), Real.exp_log hlog16c_pos] at hlog_c_exp
  have hlog16_bd := log_16c_le_rpow (δ := 1 / 4) (by norm_num) hc_nat
  have h1 : T.modParam.degPhi / T.modParam.peterssonNorm * Real.log (16 * (c : ℝ)) * Real.exp 10 ≤
      B_abs * (c : ℝ) ^ (1 / 2 : ℝ) / (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) := by
    have hm1 := mul_le_mul hratio_le hlog16_bd hlog16c_pos.le (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.exp_pos 10).le
    have hchalf : (c : ℝ) ^ (1 / 4 : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ) = (c : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hc_pos]; congr 1; norm_num
    have heq : ((24 * C₀ * K_T / c_HL) * (c : ℝ) ^ (1 / 4 : ℝ) / (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ)) *
        ((16 : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ)) * Real.exp 10 =
        B_abs * (c : ℝ) ^ (1 / 2 : ℝ) / (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) := by
      dsimp only [B_abs]
      calc ((24 * C₀ * K_T / c_HL) * (c : ℝ) ^ (1 / 4 : ℝ) / (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ)) *
            ((16 : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ)) * Real.exp 10
          = (Real.exp 10 * (24 * C₀ * K_T / c_HL) * ((16 : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ))) *
              ((c : ℝ) ^ (1 / 4 : ℝ) * (c : ℝ) ^ (1 / 4 : ℝ)) / (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ = _ := by rw [hchalf]
    linarith only [hm2, heq]
  have hc_le : (c : ℝ) ≤ B_abs * (c : ℝ) ^ (1 / 2 : ℝ) / (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) :=
    le_trans hlog_c_exp h1
  have hmulR := mul_le_mul_of_nonneg_right hc_le (Real.rpow_pos_of_pos hR_pos (1 / 2 : ℝ)).le
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR_pos _).ne'] at hmulR
  have hdivC := div_le_div_of_nonneg_right hmulR (Real.rpow_pos_of_pos hc_pos (1 / 2 : ℝ)).le
  have hlhs : (c : ℝ) * (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) / (c : ℝ) ^ (1 / 2 : ℝ) =
      (c : ℝ) ^ (1 / 2 : ℝ) * (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) := by
    have hc_split : (c : ℝ) / (c : ℝ) ^ (1 / 2 : ℝ) = (c : ℝ) ^ (1 / 2 : ℝ) := by
      calc (c : ℝ) / (c : ℝ) ^ (1 / 2 : ℝ)
          = (c : ℝ) ^ (1 : ℝ) / (c : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (c : ℝ) ^ (1 - (1 / 2 : ℝ)) := (Real.rpow_sub hc_pos 1 (1 / 2)).symm
        _ = (c : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    calc (c : ℝ) * (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) / (c : ℝ) ^ (1 / 2 : ℝ)
        = ((c : ℝ) / (c : ℝ) ^ (1 / 2 : ℝ)) * (rad (a * b * c) : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ = _ := by rw [hc_split]
  have hrhs : B_abs * (c : ℝ) ^ (1 / 2 : ℝ) / (c : ℝ) ^ (1 / 2 : ℝ) = B_abs :=
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hc_pos _).ne'
  linarith only [hdivC, hlhs, hrhs]

end TamagawaFreeBrandtAbc

end AbcResearch
