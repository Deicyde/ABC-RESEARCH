import Mathlib
import AbcResearch.Baker.ZeroLogBNArchimedeanBaker
import AbcResearch.Geometry.FreyPastenShimuraReduction

/-!
# 모듈 67: 무조건부 Pasten–Shimura 부지수 돌파 및 대칭 $p$-진 확장 (`UnconditionalPastenShimura`)

이 모듈은 모듈 65 (`FreyPastenShimuraReduction`)의 유일한 해석적 가정인 `CompositeArchBakerBound`를
모듈 43 (`ZeroLogBNArchimedeanBaker.sharpened_archimedean_n_log_baker`) 및 모듈 40
(`ZeroLogBNPadicBaker.sharpened_padic_n_log_baker`, `sharpened_padic_n_log_baker_sum`)으로
**100% 무조건부로 제거**하고, 더 나아가 $a \le c^{1-\eta}$ 비대칭 가정을 완전히 제거한
**대칭 $p$-진 Pasten–Shimura 정리**까지 `sorry`, `admit`, 커스텀 `axiom` 없이 완성한다!

## 핵심 성과 (`sorry` 0개, 표준 공리만 사용)
1. **선형 로그-세제곱 흡수 (`log_cube_absorption_linear`)**:
   $X \le U (\log(X + 2) + 2)^3 \implies X \le 2000 \cdot U \cdot (\log(U + 2) + 2)^3$
   (제곱 손실 $U^2$을 제거하여 $\eta^{-1}$ 및 $p_0^1$의 **최적 선형 의존성** 달성!).
2. **무조건부 Pasten (2024, *Inventiones*) 아르키메데스 부지수 돌파 (`pasten_shimura_subexponential_unconditional`)**:
   Baker 가정 **0개**! 오직 단일 산술기하 가설 $\prod_{p \mid bc} v_p(bc) \le R^A$와 $a \le c^{1-\eta}$만으로:
   $$\log c \;\le\; \frac{(\log(1/\eta + 2) + 2)^3}{\eta} \cdot
     \exp\!\left(C_0 \sqrt{A \log R \cdot \log(A \log R + 2)}\right).$$
3. **무조건부 Frey Faltings 높이 부지수 돌파 (`freyMin_pasten_faltings_height_unconditional`)** 및
   **최대 소인수 하계 (`pasten_largest_prime_factor_unconditional`)**:
   $P(abc) \gg \frac{(\log_2 c)^2}{A \log_3 c}$.
4. **신규 확장 — 대칭 $p$-진 Pasten–Shimura 정리 (`pasten_shimura_padic_symmetric_unconditional`,
   `pasten_shimura_all_regimes_unconditional`)**:
   비대칭 조건 $a \le c^{1-\eta}$을 **완전히 제거**하고, 임의의 서로소 $a + b = c$ ($1 \le a, b$)에서
   $\prod_{p \mid abc} v_p(abc) \le R^A$이면:
   $$\log c \;\le\; \min\bigl(\operatorname{rad}(a), \operatorname{rad}(b), \operatorname{rad}(c)\bigr) \cdot
     \exp\!\left(C_2 \sqrt{A \log R \cdot \log(A \log R + 2)}\right)$$
   를 증명하여, $\min(\operatorname{rad}(a), \operatorname{rad}(b), \operatorname{rad}(c)) \le R^\theta$ ($\theta < 1/3$)인
   **완전 대칭($a \approx b \approx c/2$) 삼중항에서도 Stewart–Yu의 $R^{1/3}$ 장벽을 돌파**한다!
-/

namespace AbcResearch

open Finset

/-! ## Section 1: 선형 로그-세제곱 흡수 및 공통 부지수 보조정리 -/

section SubexpHelpers

/-- **보조정리 67.1 (`log_cube_absorption_sq`)**:
$2 \le U$, $1 \le X$, $X \le U (\log(X + 2) + 2)^3 \implies X \le 10^6 \cdot U^2$. -/
private lemma log_cube_absorption_sq {U X : ℝ} (hU : 2 ≤ U) (hX : 1 ≤ X)
    (hineq : X ≤ U * (Real.log (X + 2) + 2) ^ (3 : ℕ)) :
    X ≤ 10 ^ 6 * U ^ (2 : ℕ) := by
  have hX_pos : 0 < X := by linarith
  have hU_pos : 0 < U := by linarith
  have h6 : Real.log (X + 2) + 2 ≤ 10 * X ^ ((1 : ℝ) / 6) := by
    have hX16 : 1 ≤ X ^ ((1 : ℝ) / 6) := Real.one_le_rpow hX (by norm_num)
    have hlog_le : Real.log (X + 2) ≤ Real.log (3 * X) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog3 : Real.log 3 ≤ 2 := by
      have h : (3 : ℝ) ≤ Real.exp 2 := by
        have he := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h2]; nlinarith
      have h1 := Real.log_le_log (by norm_num) h
      rwa [Real.log_exp] at h1
    have hlogX : Real.log X ≤ 6 * X ^ ((1 : ℝ) / 6) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 6))
      rw [Real.log_rpow hX_pos] at h1
      linarith
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at hlog_le
    linarith
  have hcube : (Real.log (X + 2) + 2) ^ (3 : ℕ) ≤ 1000 * X ^ ((1 : ℝ) / 2) := by
    have hnn : 0 ≤ Real.log (X + 2) + 2 := by
      have : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith)
      linarith
    have h1 := pow_le_pow_left₀ hnn h6 3
    have h2 : (10 * X ^ ((1 : ℝ) / 6)) ^ (3 : ℕ) = 1000 * X ^ ((1 : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX_pos.le]
      norm_num
    linarith
  have hX_le_sq : X ≤ 1000 * U * X ^ ((1 : ℝ) / 2) := by
    calc X ≤ U * (Real.log (X + 2) + 2) ^ (3 : ℕ) := hineq
      _ ≤ U * (1000 * X ^ ((1 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hcube hU_pos.le
      _ = 1000 * U * X ^ ((1 : ℝ) / 2) := by ring
  have hX_half : X ^ ((1 : ℝ) / 2) ≤ 1000 * U := by
    have hpos : 0 < X ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hX_pos _
    have hmul : X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    nlinarith
  have hsq : X ≤ (1000 * U) ^ (2 : ℕ) := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hX_pos.le _) hX_half 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le] at h1
    norm_num at h1
    exact h1
  linarith [hsq, show (1000 * U) ^ (2 : ℕ) = 10 ^ 6 * U ^ (2 : ℕ) by ring]

/-- **보조정리 67.2 (`log_cube_absorption_linear` — 최적 선형 흡수!)**:
$2 \le U$, $1 \le X$, $X \le U (\log(X + 2) + 2)^3 \implies X \le 2000 \cdot U \cdot (\log(U + 2) + 2)^3$. -/
theorem log_cube_absorption_linear {U X : ℝ} (hU : 2 ≤ U) (hX : 1 ≤ X)
    (hineq : X ≤ U * (Real.log (X + 2) + 2) ^ (3 : ℕ)) :
    X ≤ 2000 * U * (Real.log (U + 2) + 2) ^ (3 : ℕ) := by
  have hsq := log_cube_absorption_sq hU hX hineq
  have hX2_le : X + 2 ≤ 2 * 10 ^ 6 * (U + 2) ^ (2 : ℕ) := by nlinarith only [hsq, hU]
  have hlog2e6 : Real.log (2 * 10 ^ 6 : ℝ) ≤ 15 := by
    have h15 : (2 * 10 ^ 6 : ℝ) ≤ Real.exp 15 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ (15 : ℕ) ≤ (Real.exp 1) ^ (15 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) he 15
      have hexp15 : (Real.exp 1) ^ (15 : ℕ) = Real.exp 15 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [hexp15] at hpow
      norm_num at hpow
      linarith
    have := Real.log_le_log (by positivity) h15
    rwa [Real.log_exp] at this
  have hlogX2 : Real.log (X + 2) + 2 ≤ 12 * (Real.log (U + 2) + 2) := by
    have h1 : Real.log (X + 2) ≤ Real.log (2 * 10 ^ 6 * (U + 2) ^ (2 : ℕ)) :=
      Real.log_le_log (by linarith) hX2_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have hlogU_nn : 0 ≤ Real.log (U + 2) := Real.log_nonneg (by linarith)
    push_cast at h1
    linarith only [h1, hlog2e6, hlogU_nn]
  have hcube : (Real.log (X + 2) + 2) ^ (3 : ℕ) ≤ 1728 * (Real.log (U + 2) + 2) ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (X + 2) + 2 := by
      have : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith)
      linarith
    have h1 := pow_le_pow_left₀ hnn hlogX2 3
    have h2 : (12 * (Real.log (U + 2) + 2)) ^ (3 : ℕ) = 1728 * (Real.log (U + 2) + 2) ^ (3 : ℕ) := by ring
    linarith only [h1, h2]
  have hU_nn : 0 ≤ U := by linarith
  have hL_nn : 0 ≤ (Real.log (U + 2) + 2) ^ (3 : ℕ) := by
    have : 0 ≤ Real.log (U + 2) := Real.log_nonneg (by linarith)
    positivity
  calc X ≤ U * (Real.log (X + 2) + 2) ^ (3 : ℕ) := hineq
    _ ≤ U * (1728 * (Real.log (U + 2) + 2) ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left hcube hU_nn
    _ ≤ 2000 * U * (Real.log (U + 2) + 2) ^ (3 : ℕ) := by nlinarith only [hU_nn, hL_nn]

/-- 보조정리 67.3: 양수 실수 곱의 상계 (`Finset.prod` 용). -/
private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- 보조정리 67.4a: `Real.log 4 ≤ 2`. -/
private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (2.7 : ℝ) ^ (2 : ℕ) ≤ (Real.exp 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) he 2
    have h2 : (Real.exp 1) ^ (2 : ℕ) = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h2] at hsq; norm_num at hsq; linarith
  have := Real.log_le_log (by norm_num) h4
  rwa [Real.log_exp] at this

/-- 보조정리 67.4b: `0 < a → 0 < a ^ m` (`ℝ` 전용, 큰 지수에서 `npowRec` 전개 방지). -/
private lemma pow_pos_real {a : ℝ} (ha : 0 < a) (m : ℕ) : 0 < a ^ m := pow_pos ha m

/-- 보조정리 67.4: 임의의 `x ≥ 0`에 대해 `x^3 ≤ 6 * exp x`. -/
private lemma cube_le_six_mul_exp {x : ℝ} (hx : 0 ≤ x) : x ^ (3 : ℕ) ≤ 6 * Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  nlinarith only [h, hx, sq_nonneg x]

/-- 보조정리 67.5: `Pasten` 임계치 파라미터 `(L1, L2, G, T)`의 공통 부등식 묶음. -/
private lemma pasten_param_estimates {R : ℕ} {A : ℝ} (hR : 2 ≤ R) (hA : 1 ≤ A) :
    let L1 : ℝ := Real.log (R : ℝ)
    let L2 : ℝ := Real.log (A * L1 + 2)
    let G : ℝ := Real.sqrt (A * L1 * L2)
    let T : ℝ := Real.exp (max 1 G)
    (1 / 2 : ℝ) < L1 ∧
    (1 / 2 : ℝ) < L2 ∧
    (1 / 2 : ℝ) ≤ G ∧
    L2 ≤ 2 * G ∧
    2 ≤ T ∧
    Real.log T = max 1 G ∧
    max 1 G ≤ 2 * G ∧
    A * L1 / Real.log T ≤ G / L2 ∧
    L1 ≤ Real.exp (2 * G) := by
  intro L1 L2 G T
  have hR_r2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hL1_pos : (1 / 2 : ℝ) < L1 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR_r2
    linarith [Real.log_two_gt_d9]
  have hAL1_ge : (1 / 2 : ℝ) < A * L1 := by nlinarith only [hA, hL1_pos]
  have hL2_ge : (1 / 2 : ℝ) < L2 := by
    have h2 : (2 : ℝ) ≤ A * L1 + 2 := by linarith only [hAL1_ge]
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2
    linarith [Real.log_two_gt_d9]
  have hG_pos : (1 / 2 : ℝ) ≤ G := by
    have h1 : (1 / 4 : ℝ) ≤ A * L1 * L2 := by nlinarith only [hAL1_ge, hL2_ge]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [h1]
  have hG2 : G ^ (2 : ℕ) = A * L1 * L2 := Real.sq_sqrt (by positivity)
  have hL2_le_2G : L2 ≤ 2 * G := by
    have hL2_le : L2 ≤ 3 * (A * L1) := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith only [hAL1_ge] : 0 < A * L1 + 2)
      linarith only [h1, hAL1_ge]
    have hsq : L2 ^ (2 : ℕ) ≤ (2 * G) ^ (2 : ℕ) := by nlinarith only [hG2, hL2_le, hL2_ge]
    nlinarith only [hsq, hG_pos, hL2_ge]
  have hT_ge2 : 2 ≤ T := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact le_trans h1 (Real.exp_le_exp.mpr (le_max_left 1 G))
  have hlogT : Real.log T = max 1 G := Real.log_exp _
  have hmax1G_le : max 1 G ≤ 2 * G := max_le (by linarith only [hG_pos]) (by linarith only [hG_pos])
  have hdiv_le : A * L1 / Real.log T ≤ G / L2 := by
    rw [hlogT]
    have h1 : A * L1 / max 1 G ≤ A * L1 / G :=
      div_le_div_of_nonneg_left (by positivity) (by linarith only [hG_pos]) (le_max_right 1 G)
    have h2 : A * L1 / G = G / L2 := by
      have hG_ne : G ≠ 0 := by linarith only [hG_pos]
      have hL2_ne : L2 ≠ 0 := by linarith only [hL2_ge]
      rw [div_eq_div_iff hG_ne hL2_ne]
      linarith only [hG2]
    linarith only [h1, h2]
  have hL1_exp : L1 ≤ Real.exp (2 * G) := by
    have h1 : L1 ≤ A * L1 + 2 := by nlinarith only [hA, hL1_pos]
    have h2 : A * L1 + 2 = Real.exp L2 := (Real.exp_log (by linarith only [hAL1_ge])).symm
    exact le_trans h1 (h2 ▸ Real.exp_le_exp.mpr hL2_le_2G)
  exact ⟨hL1_pos, hL2_ge, hG_pos, hL2_le_2G, hT_ge2, hlogT, hmax1G_le, hdiv_le, hL1_exp⟩

/-- 보조정리 67.6a: 추상 파라미터 `(L1, L2, G, T, e1)`에 대한 프리팩터 로그 상계 (깊은 `set`/지수 전개 방지). -/
private lemma pasten_prefactor_core {k n e1 : ℕ} {A Ω L1 L2 G T : ℝ}
    (hA : 1 ≤ A) (hn1 : 1 ≤ n) (hnk : n ≤ k + 2) (he1 : e1 = 420 * n + 120)
    (hL1_pos : (1 / 2 : ℝ) < L1) (hL2_ge : (1 / 2 : ℝ) < L2)
    (hG_pos : (1 / 2 : ℝ) ≤ G) (hL2_le_2G : L2 ≤ 2 * G)
    (hT_ge2 : 2 ≤ T) (hlogT : Real.log T = max 1 G) (hmax1G_le : max 1 G ≤ 2 * G)
    (hG2 : G ^ (2 : ℕ) = A * L1 * L2) (hL2_def : L2 = Real.log (A * L1 + 2))
    (hk_le : (k : ℝ) ≤ G / L2) (hΩ_pos : 0 < Ω)
    (hΩ_le : Ω ≤ (T * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ k) :
    Ω ≤ Real.exp (20 * G) ∧
    (n : ℝ) ≤ 6 * G ∧
    (2 : ℝ) ^ e1 * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      Real.exp (2500 * G) := by
  have hk_le_2G : (k : ℝ) ≤ 2 * G := by
    have h1 : G / L2 ≤ G / (1 / 2) :=
      div_le_div_of_nonneg_left (by linarith only [hG_pos]) (by norm_num) hL2_ge.le
    linarith only [hk_le, h1]
  have hn_le_6G : (n : ℝ) ≤ 6 * G := by
    have hnk_r : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnk
    linarith only [hnk_r, hk_le_2G, hG_pos]
  have hk_le_2AL1 : (k : ℝ) ≤ 2 * A * L1 := by
    have h1 : G / L2 = A * L1 / G := by
      have hG_ne : G ≠ 0 := by linarith only [hG_pos]
      have hL2_ne : L2 ≠ 0 := by linarith only [hL2_ge]
      rw [div_eq_div_iff hL2_ne hG_ne]; linarith only [hG2]
    have h2 : A * L1 / G ≤ A * L1 / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hG_pos
    linarith only [hk_le, h1, h2]
  have hlogn2_le : Real.log ((n : ℝ) + 2) ≤ 5 * L2 := by
    have hnk_r : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnk
    have hle : (n : ℝ) + 2 ≤ 4 * (A * L1 + 2) := by linarith only [hnk_r, hk_le_2AL1]
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) + 2) hle
    rw [Real.log_mul (by norm_num) (by positivity), ← hL2_def] at h1
    linarith only [h1, log_four_le_two, hL2_ge]
  have hlogL1_le : Real.log (L1 + 1) ≤ L2 := by
    rw [hL2_def]
    refine Real.log_le_log (by linarith only [hL1_pos]) ?_
    nlinarith only [hA, hL1_pos]
  have hlogΩ_le : Real.log Ω ≤ 20 * G := by
    have h1 := Real.log_le_log hΩ_pos hΩ_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    have hTL1_le : T * L1 + 1 ≤ T * (A * L1 + 2) := by
      have hTL1 : L1 ≤ A * L1 := by nlinarith only [hA, hL1_pos]
      nlinarith only [hT_ge2, hTL1]
    have hlogTL1 : Real.log (T * L1 + 1) ≤ max 1 G + L2 := by
      have h2 := Real.log_le_log (by positivity) hTL1_le
      rw [Real.log_mul (by positivity) (by positivity), hlogT, ← hL2_def] at h2
      linarith only [h2]
    have hk_logL1 : (k : ℝ) * Real.log (L1 + 1) ≤ G := by
      have hL1_nn : 0 ≤ Real.log (L1 + 1) := Real.log_nonneg (by linarith only [hL1_pos])
      calc (k : ℝ) * Real.log (L1 + 1)
          ≤ (G / L2) * L2 := mul_le_mul hk_le hlogL1_le hL1_nn (by positivity)
        _ = G := div_mul_cancel₀ G (by linarith only [hL2_ge])
    push_cast at h1
    linarith only [h1, hlogTL1, hk_logL1, hmax1G_le, hL2_le_2G, hG_pos]
  have hΩ_exp : Ω ≤ Real.exp (20 * G) := (Real.log_le_iff_le_exp hΩ_pos).mp hlogΩ_le
  have hlogn2_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
      have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith [Real.exp_one_lt_d9, hn_r]
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1_pos : (0 : ℝ) < (2 : ℝ) ^ e1 := pow_pos_real (two_pos : (0 : ℝ) < 2) e1
  have h2_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos_real hn_pos_r n
  have h3_pos : (0 : ℝ) < (Real.log ((n : ℝ) + 2)) ^ (4 * n) :=
    pow_pos_real (by linarith only [hlogn2_ge1]) (4 * n)
  have hpref_pos : 0 < (2 : ℝ) ^ e1 * (n : ℝ) ^ n *
      (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω :=
    mul_pos (mul_pos (mul_pos h1_pos h2_pos) h3_pos) hΩ_pos
  have hlog_pref : Real.log ((2 : ℝ) ^ e1 * (n : ℝ) ^ n *
      (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) ≤ 2500 * G := by
    rw [Real.log_mul (mul_pos (mul_pos h1_pos h2_pos) h3_pos).ne' hΩ_pos.ne',
        Real.log_mul (mul_pos h1_pos h2_pos).ne' h3_pos.ne',
        Real.log_mul h1_pos.ne' h2_pos.ne',
        Real.log_pow, Real.log_pow, Real.log_pow]
    have hn_logn2 : (n : ℝ) * Real.log ((n : ℝ) + 2) ≤ 25 * G := by
      have hnk_r : (n : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hnk
      have hk_mul : (k : ℝ) * Real.log ((n : ℝ) + 2) ≤ 5 * G := by
        calc (k : ℝ) * Real.log ((n : ℝ) + 2)
            ≤ (G / L2) * (5 * L2) := mul_le_mul hk_le hlogn2_le (by linarith only [hlogn2_ge1]) (by positivity)
          _ = 5 * G := by field_simp [show L2 ≠ 0 by linarith only [hL2_ge]]
      have h2_mul : 2 * Real.log ((n : ℝ) + 2) ≤ 20 * G := by linarith only [hlogn2_le, hL2_le_2G]
      have hstep : (n : ℝ) * Real.log ((n : ℝ) + 2) ≤ ((k : ℝ) + 2) * Real.log ((n : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right hnk_r (by linarith only [hlogn2_ge1])
      linarith only [hstep, hk_mul, h2_mul]
    have h2 : (n : ℝ) * Real.log (n : ℝ) ≤ 25 * G := by
      have hle : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by exact_mod_cast hn1) (by linarith)
      have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
      linarith only [this, hn_logn2]
    have h3 : ((4 * n : ℕ) : ℝ) * Real.log (Real.log ((n : ℝ) + 2)) ≤ 100 * G := by
      have hloglog : Real.log (Real.log ((n : ℝ) + 2)) ≤ Real.log ((n : ℝ) + 2) :=
        le_trans (Real.log_le_sub_one_of_pos (by linarith only [hlogn2_ge1])) (by linarith)
      have h4n : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
      rw [h4n]
      have := mul_le_mul_of_nonneg_left hloglog (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
      linarith only [this, hn_logn2]
    have h1' : (e1 : ℝ) * Real.log 2 ≤ 2200 * G := by
      have h420 : (e1 : ℝ) = 420 * (n : ℝ) + 120 := by rw [he1]; push_cast; ring
      rw [h420]
      have hlog2_le : Real.log 2 ≤ (3 : ℝ) / 4 := by
        have h16 : (2 : ℝ) ^ (4 : ℕ) ≤ Real.exp 3 := by
          have he83 : (8 : ℝ) / 3 ≤ Real.exp 1 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
            norm_num at h; linarith
          have hp3 := pow_le_pow_left₀ (by norm_num) he83 3
          have he3 : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [he3] at hp3; norm_num at hp3; linarith
        have hlog := Real.log_le_log (by positivity) h16
        rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith
      nlinarith only [hn_le_6G, hlog2_le, hG_pos]
    linarith only [h1', h2, h3, hlogΩ_le, hG_pos]
  have hpref_bound : (2 : ℝ) ^ e1 * (n : ℝ) ^ n *
      (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤ Real.exp (2500 * G) := by
    have hlog_step : ∀ {x y : ℝ}, 0 < x → Real.log x ≤ y → x ≤ Real.exp y :=
      fun hx h => (Real.log_le_iff_le_exp hx).mp h
    exact hlog_step hpref_pos hlog_pref
  exact ⟨hΩ_exp, hn_le_6G, hpref_bound⟩

/-- 보조정리 67.6: `sharpened_archimedean_n_log_baker` 및 `sharpened_padic_n_log_baker` 공통
프리팩터 상계: `k ≤ G / L2`, `n ≤ k + 2`, `Ω ≤ (T * L1 + 1)^2 * (L1 + 1)^k`일 때
`2^(420*n + 120) * n^n * (log(n+2))^(4*n) * Ω ≤ exp(2500 * G)` 및 `Ω ≤ exp(20 * G)`. -/
private lemma pasten_baker_prefactor_bound {R k n : ℕ} {A Ω : ℝ}
    (hR : 2 ≤ R) (hA : 1 ≤ A) (hn1 : 1 ≤ n) (hnk : n ≤ k + 2)
    (hk_le : (k : ℝ) ≤ Real.sqrt (A * Real.log (R : ℝ) * Real.log (A * Real.log (R : ℝ) + 2)) /
      Real.log (A * Real.log (R : ℝ) + 2))
    (hΩ_pos : 0 < Ω)
    (hΩ_le : Ω ≤ (Real.exp (max 1 (Real.sqrt (A * Real.log (R : ℝ) * Real.log (A * Real.log (R : ℝ) + 2)))) *
        Real.log (R : ℝ) + 1) ^ (2 : ℕ) * (Real.log (R : ℝ) + 1) ^ k) :
    let G : ℝ := Real.sqrt (A * Real.log (R : ℝ) * Real.log (A * Real.log (R : ℝ) + 2))
    Ω ≤ Real.exp (20 * G) ∧
    (n : ℝ) ≤ 6 * G ∧
    (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      Real.exp (2500 * G) := by
  intro G
  obtain ⟨hL1_pos, hL2_ge, hG_pos, hL2_le_2G, hT_ge2, hlogT, hmax1G_le, _, _⟩ :=
    pasten_param_estimates hR hA
  exact pasten_prefactor_core hA hn1 hnk rfl hL1_pos hL2_ge hG_pos hL2_le_2G hT_ge2 hlogT hmax1G_le
    (Real.sq_sqrt (by positivity)) rfl hk_le hΩ_pos hΩ_le

end SubexpHelpers

/-! ## Section 2: 무조건부 Pasten (2024, *Inventiones*) 아르키메데스 부지수 돌파 (Baker 가정 0개!!) -/

section UnconditionalArchimedeanPasten

set_option maxHeartbeats 600000 in
/-- **주 정리 67.1 (`pasten_shimura_subexponential_unconditional` — Baker 가정 완전 제거!!)**:
어떠한 Baker/Matveev 가정 없이, 모듈 43의 무조건부 `sharpened_archimedean_n_log_baker`와
모듈 65의 임계 분해만으로 다음을 증명한다:
모든 서로소 $a + b = c$ ($1 \le a < b$), $A \ge 1$, $0 < \eta \le 1$, $a \le c^{1 - \eta}$가
단일 Shimura 성분군 차수곱 상계 $\prod_{p \mid b c} v_p(b c) \le R^A$를 만족하면:
$$\log c \;\le\; \frac{(\log(1 / \eta + 2) + 2)^3}{\eta} \cdot
  \exp\!\left(3000 \cdot \sqrt{A \log R \cdot \log(A \log R + 2)}\right)!$$
(기존 모듈 65의 $\eta^{-2}$까지 최적 $\eta^{-1} (\log(1/\eta+2)+2)^3$로 날카롭게 개선!) -/
theorem pasten_shimura_subexponential_unconditional
    {a b c : ℕ} {A η : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hcop : a.Coprime b) (habc : a + b = c)
    (hA1 : 1 ≤ A) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (ha_le : (a : ℝ) ≤ (c : ℝ) ^ (1 - η))
    (hval_prod : (∏ p ∈ (b * c).primeFactors, ((b * c).factorization p : ℝ)) ≤ (rad (a * b * c) : ℝ) ^ A) :
    Real.log (c : ℝ) ≤
      ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
        Real.exp (3000 * Real.sqrt (A * Real.log (rad (a * b * c) : ℝ) *
          Real.log (A * Real.log (rad (a * b * c) : ℝ) + 2))) := by
  classical
  have hb : 1 ≤ b := by omega
  have hc_ge3 : 3 ≤ c := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  set R : ℕ := rad (a * b * c)
  have hR_ge2 : 2 ≤ R := by
    have hne1 : a * b * c ≠ 1 := by
      have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
      have h6 : 3 ≤ a * b * c := by nlinarith only [hab1, hc_ge3]
      omega
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by positivity⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  set L1 : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := Real.log (A * L1 + 2)
  set G : ℝ := Real.sqrt (A * L1 * L2)
  set T : ℝ := Real.exp (max 1 G)
  obtain ⟨hL1_pos, hL2_ge, hG_pos, hL2_le_2G, hT_ge2, hlogT, hmax1G_le, hdiv_le, _⟩ :=
    pasten_param_estimates hR_ge2 hA1
  -- Apply Pasten threshold split!
  have hsplit := pasten_exponent_threshold_split ha hb hcop habc hT_ge2 hval_prod
  set S_big : Finset ℕ := (b * c).primeFactors.filter (fun p => T ≤ ((b * c).factorization p : ℝ))
  set B_small : ℕ := ∏ p ∈ b.primeFactors \ S_big, p ^ (b.factorization p)
  set C_small : ℕ := ∏ p ∈ c.primeFactors \ S_big, p ^ (c.factorization p)
  rcases hsplit with ⟨hcard_S, hB_pos, hB_le, hC_pos, hC_le, hBC_cop, hcop_S, hlog_decomp, hexp_props⟩
  -- Upper bound on `log (c / b) ≤ 2 * c^(-η)`:
  have hgap_ub : Real.log ((c : ℝ) / (b : ℝ)) ≤ 2 * (c : ℝ) ^ (-η) := by
    have hcb : (c : ℝ) / (b : ℝ) = 1 + (a : ℝ) / (b : ℝ) := by
      have hsum : (c : ℝ) = (a : ℝ) + (b : ℝ) := by exact_mod_cast habc.symm
      field_simp [hb_pos.ne']; linarith
    have hlog1 : Real.log (1 + (a : ℝ) / (b : ℝ)) ≤ (a : ℝ) / (b : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (a : ℝ) / (b : ℝ))
      linarith
    have h2b : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
    have hab_le : (a : ℝ) / (b : ℝ) ≤ 2 * (a : ℝ) / (c : ℝ) := by
      rw [div_le_div_iff₀ hb_pos hc_pos]; nlinarith
    have ha_div : (a : ℝ) / (c : ℝ) ≤ (c : ℝ) ^ (-η) := by
      rw [div_le_iff₀ hc_pos]
      calc (a : ℝ) ≤ (c : ℝ) ^ (1 - η) := ha_le
        _ = (c : ℝ) ^ (-η) * (c : ℝ) := by
            rw [sub_eq_neg_add, Real.rpow_add hc_pos, Real.rpow_one, mul_comm]
    rw [hcb]
    linarith only [hlog1, hab_le, ha_div, show 2 * (a : ℝ) / (c : ℝ) = 2 * ((a : ℝ) / (c : ℝ)) by ring]
  have hgap_pos : 0 < Real.log ((c : ℝ) / (b : ℝ)) := by
    apply Real.log_pos; rw [one_lt_div hb_pos]; exact_mod_cast (by omega : b < c)
  -- Assemble the composite basis list directly (NO `strip_even_powers` needed!!):
  let C_list : List (ℕ × ℤ) := if 2 ≤ C_small then [(C_small, 1)] else []
  let B_list : List (ℕ × ℤ) := if 2 ≤ B_small then [(B_small, -1)] else []
  let S_list : List (ℕ × ℤ) := S_big.toList.map fun p =>
    (p, (c.factorization p : ℤ) - (b.factorization p : ℤ))
  let L_all : List (ℕ × ℤ) := C_list ++ B_list ++ S_list
  let n : ℕ := L_all.length
  let q : Fin n → ℕ := fun i => (L_all.get i).1
  let bvec : Fin n → ℤ := fun i => (L_all.get i).2
  -- Exact sum identity: `∑ i, bvec i * log (q i) = log (c / b)`!
  have hsum_eq : ∑ i : Fin n, (bvec i : ℝ) * Real.log (q i : ℝ) = Real.log ((c : ℝ) / (b : ℝ)) := by
    have hfin_list : (∑ i : Fin n, (bvec i : ℝ) * Real.log (q i : ℝ)) =
        (L_all.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_get (by simp [n])
      intro i h1 h2
      simp [q, bvec]
    rw [hfin_list]
    simp only [L_all, List.map_append, List.sum_append]
    have hC_sum : (C_list.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum = Real.log (C_small : ℝ) := by
      dsimp only [C_list]; split_ifs with h
      · simp
      · have h1 : C_small = 1 := by omega
        simp [h1]
    have hB_sum : (B_list.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum = -Real.log (B_small : ℝ) := by
      dsimp only [B_list]; split_ifs with h
      · simp
      · have h1 : B_small = 1 := by omega
        simp [h1]
    have hS_sum : (S_list.map fun x => (x.2 : ℝ) * Real.log (x.1 : ℝ)).sum =
        ∑ p ∈ S_big, (((c.factorization p : ℤ) - (b.factorization p : ℤ)) : ℝ) * Real.log (p : ℝ) := by
      dsimp only [S_list]
      rw [List.map_map]
      simpa [Function.comp] using (Finset.sum_toList S_big
        (fun p => (((c.factorization p : ℤ) - (b.factorization p : ℤ)) : ℝ) * Real.log (p : ℝ))).symm
    rw [hC_sum, hB_sum, hS_sum, hlog_decomp]; ring
  have hn1 : 1 ≤ n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    have hzero : ∑ i : Fin n, (bvec i : ℝ) * Real.log (q i : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    linarith only [hzero, hsum_eq, hgap_pos]
  have hbvec_ne : bvec ≠ 0 := by
    intro h0
    have hzero : ∑ i : Fin n, (bvec i : ℝ) * Real.log (q i : ℝ) = 0 := by simp [h0]
    linarith only [hzero, hsum_eq, hgap_pos]
  -- Properties of `q`: `2 ≤ q i`, pairwise coprime!
  have hq2 : ∀ i : Fin n, 2 ≤ q i := by
    intro i
    have hmem : L_all.get i ∈ L_all := List.get_mem L_all i
    simp only [L_all, List.mem_append] at hmem
    rcases hmem with (hC | hB) | hS
    · dsimp only [C_list] at hC; split_ifs at hC with h2
      · simp only [List.mem_singleton] at hC; change (L_all.get i).1 ≥ 2; rw [hC]; exact h2
      · simp at hC
    · dsimp only [B_list] at hB; split_ifs at hB with h2
      · simp only [List.mem_singleton] at hB; change (L_all.get i).1 ≥ 2; rw [hB]; exact h2
      · simp at hB
    · dsimp only [S_list] at hS
      rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
      change 2 ≤ (L_all.get i).1; rw [← hpeq]; exact hp_pr.two_le
  have hq_cop : ∀ i j : Fin n, i ≠ j → (q i).Coprime (q j) := by
    have hpair : L_all.Pairwise (fun x y => x.1.Coprime y.1) := by
      have hC_pw : C_list.Pairwise (fun x y => x.1.Coprime y.1) := by
        dsimp only [C_list]; split_ifs <;> simp
      have hB_pw : B_list.Pairwise (fun x y => x.1.Coprime y.1) := by
        dsimp only [B_list]; split_ifs <;> simp
      have hS_pw : S_list.Pairwise (fun x y => x.1.Coprime y.1) := by
        dsimp only [S_list]
        rw [List.pairwise_map]
        have hnd : S_big.toList.Pairwise (· ≠ ·) := S_big.nodup_toList
        refine hnd.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne => ?_
        have hp1 : p₁.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp₁)).1
        have hp2 : p₂.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp₂)).1
        exact (Nat.coprime_primes hp1 hp2).mpr hne
      have hCB_pw : (C_list ++ B_list).Pairwise (fun x y => x.1.Coprime y.1) := by
        rw [List.pairwise_append]
        refine ⟨hC_pw, hB_pw, fun x hx y hy => ?_⟩
        dsimp only [C_list] at hx; dsimp only [B_list] at hy
        split_ifs at hx <;> split_ifs at hy <;> simp at hx hy
        rw [hx, hy]; exact hBC_cop.symm
      rw [List.pairwise_append]
      refine ⟨hCB_pw, hS_pw, fun x hx y hy => ?_⟩
      dsimp only [S_list] at hy
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      have hp_mem : p ∈ S_big := Finset.mem_toList.mp hp
      rcases List.mem_append.mp hx with hC | hB
      · dsimp only [C_list] at hC; split_ifs at hC <;> simp at hC
        rw [hC]; exact (hcop_S p hp_mem).2
      · dsimp only [B_list] at hB; split_ifs at hB <;> simp at hB
        rw [hB]; exact (hcop_S p hp_mem).1
    intro i j hij
    have hget := List.pairwise_iff_get.mp hpair
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hget i j hlt
    · exact (hget j i hgt).symm
  -- Apply `sharpened_archimedean_n_log_baker` directly (ZERO Baker hypotheses!!):
  have hBaker := sharpened_archimedean_n_log_baker hn1 hq2 hq_cop hbvec_ne
  set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  set B_nat : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (bvec i).natAbs)
  set W : ℝ := Real.log (Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2
  -- Bound `n ≤ S_big.card + 2`, `Ω ≤ (T * L1 + 1)^2 * (L1 + 1)^S_big.card`, `B_nat ≤ 2 * log c + 1`!
  have hnk : n ≤ S_big.card + 2 := by
    have hC_len : C_list.length ≤ 1 := by dsimp only [C_list]; split_ifs <;> simp
    have hB_len : B_list.length ≤ 1 := by dsimp only [B_list]; split_ifs <;> simp
    have hS_len : S_list.length = S_big.card := by simp [S_list]
    have hn_eq : n = C_list.length + B_list.length + S_list.length := by
      simp [n, L_all, List.length_append]
    omega
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hΩ_le : Ω ≤ (T * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ S_big.card := by
    have hprod_list : Ω = (L_all.map fun x => Real.log (x.1 : ℝ)).prod := by
      dsimp only [Ω]
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_get (by simp [n])
      intro i h1 h2; simp [q]
    rw [hprod_list]
    simp only [L_all, List.map_append, List.prod_append]
    have hC_prod : (C_list.map fun x => Real.log (x.1 : ℝ)).prod ≤ T * L1 + 1 := by
      dsimp only [C_list]; split_ifs with h2
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have h1 := Real.log_le_log (by exact_mod_cast hC_pos) hC_le
        rw [Real.log_rpow hR_pos] at h1; linarith only [h1]
      · simp only [List.map_nil, List.prod_nil]; nlinarith only [hT_ge2, hL1_pos]
    have hB_prod : (B_list.map fun x => Real.log (x.1 : ℝ)).prod ≤ T * L1 + 1 := by
      dsimp only [B_list]; split_ifs with h2
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have h1 := Real.log_le_log (by exact_mod_cast hB_pos) hB_le
        rw [Real.log_rpow hR_pos] at h1; linarith only [h1]
      · simp only [List.map_nil, List.prod_nil]; nlinarith only [hT_ge2, hL1_pos]
    have hS_prod : (S_list.map fun x => Real.log (x.1 : ℝ)).prod ≤ (L1 + 1) ^ S_big.card := by
      dsimp only [S_list]
      rw [List.map_map]
      have heq : (List.map ((fun x : ℕ × ℤ => Real.log (x.1 : ℝ)) ∘
          fun p => (p, (c.factorization p : ℤ) - (b.factorization p : ℤ))) S_big.toList).prod =
          ∏ p ∈ S_big, Real.log (p : ℝ) := by
        simpa [Function.comp] using (Finset.prod_toList S_big (fun p => Real.log (p : ℝ)))
      rw [heq]
      calc ∏ p ∈ S_big, Real.log (p : ℝ)
          ≤ ∏ _p ∈ S_big, (L1 + 1) := by
            refine prod_le_prod_real S_big (fun p hp => ?_) (fun p hp => ?_)
            · have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
              exact Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
            · have hp_bc := (Finset.mem_filter.mp hp).1
              have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_bc
              have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
                (Nat.primeFactors_mono (by exact ⟨a, by ring⟩) (by positivity) hp_bc)
              have hp_le_R : (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.le_of_dvd (rad_pos _) hp_R
              have := Real.log_le_log (by exact_mod_cast hp_pr.pos) hp_le_R
              linarith only [this]
        _ = (L1 + 1) ^ S_big.card := by rw [Finset.prod_const]
    have hC_nn : 0 ≤ (C_list.map fun x => Real.log (x.1 : ℝ)).prod := by
      dsimp only [C_list]; split_ifs with h2
      · simp; exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ C_small))
      · simp
    have hB_nn : 0 ≤ (B_list.map fun x => Real.log (x.1 : ℝ)).prod := by
      dsimp only [B_list]; split_ifs with h2
      · simp; exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ B_small))
      · simp
    have hS_nn : 0 ≤ (S_list.map fun x => Real.log (x.1 : ℝ)).prod := by
      apply List.prod_nonneg
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
      exact Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    have hCB_prod : (C_list.map fun x => Real.log (x.1 : ℝ)).prod *
        (B_list.map fun x => Real.log (x.1 : ℝ)).prod ≤ (T * L1 + 1) ^ (2 : ℕ) := by
      rw [sq]
      exact mul_le_mul hC_prod hB_prod hB_nn (by positivity)
    exact mul_le_mul hCB_prod hS_prod hS_nn (by positivity)
  -- Bound `B_nat ≤ 2 * log c + 1`!
  have hlogc_ge1 : 1 ≤ Real.log (c : ℝ) := by
    have h3 : Real.exp 1 ≤ (c : ℝ) := by
      have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge3
      linarith [Real.exp_one_lt_d9, hc3]
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hB_nat_le : (B_nat : ℝ) ≤ 2 * Real.log (c : ℝ) + 1 := by
    have hall : ∀ i : Fin n, ((bvec i).natAbs : ℝ) ≤ 2 * Real.log (c : ℝ) + 1 := by
      intro i
      have hmem : L_all.get i ∈ L_all := List.get_mem L_all i
      simp only [L_all, List.mem_append] at hmem
      rcases hmem with (hC | hB) | hS
      · dsimp only [C_list] at hC; split_ifs at hC with h2
        · simp only [List.mem_singleton] at hC
          change ((L_all.get i).2.natAbs : ℝ) ≤ _; rw [hC]; norm_num; linarith only [hlogc_ge1]
        · simp at hC
      · dsimp only [B_list] at hB; split_ifs at hB with h2
        · simp only [List.mem_singleton] at hB
          change ((L_all.get i).2.natAbs : ℝ) ≤ _; rw [hB]
          simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one]
          linarith only [hlogc_ge1]
        · simp at hB
      · dsimp only [S_list] at hS
        rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
        have hexp := (hexp_props p (Finset.mem_toList.mp hp)).2
        have habs_eq : ((L_all.get i).2.natAbs : ℝ) =
            |(((c.factorization p : ℤ) - (b.factorization p : ℤ)) : ℝ)| := by
          rw [← hpeq]
          change (((((c.factorization p : ℤ) - (b.factorization p : ℤ)).natAbs : ℕ) : ℝ)) = _
          have h1 : (((((c.factorization p : ℤ) - (b.factorization p : ℤ)).natAbs : ℕ) : ℤ) : ℝ) =
              (((((c.factorization p : ℤ) - (b.factorization p : ℤ)).natAbs : ℕ) : ℝ)) := Int.cast_natCast _
          rw [← h1, Int.natCast_natAbs, Int.cast_abs]
          push_cast; rfl
        rw [habs_eq]
        have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv : Real.log (c : ℝ) / Real.log 2 ≤ 2 * Real.log (c : ℝ) := by
          rw [div_le_iff₀ (by linarith only [hlog2_ge])]; nlinarith only [hlog2_ge, hlogc_ge1]
        linarith only [hexp, hdiv]
    have hsup : ((Finset.univ.sup fun i : Fin n => (bvec i).natAbs : ℕ) : ℝ) ≤ 2 * Real.log (c : ℝ) + 1 := by
      rcases Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n => (bvec i).natAbs) with ⟨i₀, _, hi₀⟩
      rw [hi₀]; exact hall i₀
    dsimp only [B_nat]
    rw [Nat.cast_max]; exact max_le (by norm_num; linarith only [hlogc_ge1]) hsup
  -- Apply our unified prefactor bound (`pasten_baker_prefactor_bound`)!
  have hk_le_GL : (S_big.card : ℝ) ≤ G / L2 := le_trans hcard_S hdiv_le
  obtain ⟨hΩ_exp, hn_le_6G, hpref_exp⟩ :=
    pasten_baker_prefactor_bound hR_ge2 hA1 hn1 hnk hk_le_GL hΩ_pos hΩ_le
  -- Bound `W ≤ 40 * G * (log(log c + 2) + 2)`!
  have hloglogc_ge2 : 2 ≤ Real.log (Real.log (c : ℝ) + 2) + 2 := by
    have : 0 ≤ Real.log (Real.log (c : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogc_ge1])
    linarith only [this]
  have hW_le : W ≤ 40 * G * (Real.log (Real.log (c : ℝ) + 2) + 2) := by
    have harg : Ω * (B_nat : ℝ) + 2 ≤ 4 * Real.exp (20 * G) * (Real.log (c : ℝ) + 2) := by
      have h1 : Ω * (B_nat : ℝ) ≤ Real.exp (20 * G) * (2 * Real.log (c : ℝ) + 1) :=
        mul_le_mul hΩ_exp hB_nat_le (Nat.cast_nonneg _) (Real.exp_pos _).le
      have hexp1 : 1 ≤ Real.exp (20 * G) := Real.one_le_exp (by positivity)
      nlinarith only [h1, hexp1, hlogc_ge1]
    have hlog_arg : Real.log (Ω * (B_nat : ℝ) + 2) ≤ 2 + 20 * G + Real.log (Real.log (c : ℝ) + 2) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < Ω * (B_nat : ℝ) + 2) harg
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith only [h1, log_four_le_two]
    dsimp only [W]
    have hsum : Real.log (Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2 ≤
        26 * G + (Real.log (Real.log (c : ℝ) + 2) + 2) + 2 := by
      linarith only [hlog_arg, hn_le_6G]
    nlinarith only [hsum, hG_pos, hloglogc_ge2]
  have hW_nn : 0 ≤ W := by
    dsimp only [W]
    have h1 : 1 ≤ Ω * (B_nat : ℝ) + 2 := by
      have : 0 ≤ Ω * (B_nat : ℝ) := by positivity
      linarith only [this]
    have : 0 ≤ Real.log (Ω * (B_nat : ℝ) + 2) := Real.log_nonneg h1
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW_cube : W ^ (3 : ℕ) ≤ Real.exp (30 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hW_nn hW_le 3
    have h40 : (40 * G) ^ (3 : ℕ) ≤ Real.exp (30 * G) := by
      have hcube := cube_le_six_mul_exp (x := 10 * G) (by positivity)
      have h384 : (384 : ℝ) ≤ Real.exp (20 * G) := by
        have h10 : (384 : ℝ) ≤ Real.exp 10 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hp := pow_le_pow_left₀ (by norm_num) he 10
          have he10 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [he10] at hp; norm_num at hp; linarith
        exact le_trans h10 (Real.exp_le_exp.mpr (by linarith only [hG_pos]))
      have hmul : 64 * (10 * G) ^ (3 : ℕ) ≤ 384 * Real.exp (10 * G) := by linarith only [hcube]
      have hprod : 384 * Real.exp (10 * G) ≤ Real.exp (20 * G) * Real.exp (10 * G) :=
        mul_le_mul_of_nonneg_right h384 (Real.exp_pos _).le
      rw [← Real.exp_add] at hprod
      have heq1 : (40 * G) ^ (3 : ℕ) = 64 * (10 * G) ^ (3 : ℕ) := by ring
      have heq2 : 20 * G + 10 * G = 30 * G := by ring
      rw [heq2] at hprod
      linarith only [heq1, hmul, hprod]
    calc W ^ (3 : ℕ) ≤ (40 * G * (Real.log (Real.log (c : ℝ) + 2) + 2)) ^ (3 : ℕ) := h1
      _ = (40 * G) ^ (3 : ℕ) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by ring
      _ ≤ Real.exp (30 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) :=
        mul_le_mul_of_nonneg_right h40 (by positivity)
  -- Combine Baker lower bound and `hgap_ub`:
  rw [hsum_eq, abs_of_pos hgap_pos] at hBaker
  have hcomp : Real.exp (-((2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n *
      (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω * W ^ (3 : ℕ))) ≤ 2 * (c : ℝ) ^ (-η) :=
    le_trans hBaker hgap_ub
  have hlog_comp := Real.log_le_log (Real.exp_pos _) hcomp
  rw [Real.log_exp, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hc_pos _).ne',
      Real.log_rpow hc_pos] at hlog_comp
  have hηlogc : η * Real.log (c : ℝ) ≤
      Real.log 2 + Real.exp (2530 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have hprod : (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n *
        (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω * W ^ (3 : ℕ) ≤
        Real.exp (2530 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have hm := mul_le_mul hpref_exp hW_cube (pow_nonneg hW_nn 3) (Real.exp_pos _).le
      have hexp_add : Real.exp (2500 * G) * Real.exp (30 * G) = Real.exp (2530 * G) := by
        rw [← Real.exp_add]; congr 1; ring
      have hreassoc : Real.exp (2500 * G) * (Real.exp (30 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ)) =
          Real.exp (2530 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        rw [← mul_assoc, hexp_add]
      linarith only [hm, hreassoc]
    linarith only [hlog_comp, hprod]
  -- Absorb `log 2` and apply `log_cube_absorption_linear`!
  set U : ℝ := (2 / η) * Real.exp (2530 * G)
  have hU_ge2 : 2 ≤ U := by
    have h1 : 1 ≤ 1 / η := (one_le_div hη_pos).mpr hη_le
    have h2 : 1 ≤ Real.exp (2530 * G) := Real.one_le_exp (by positivity)
    dsimp only [U]
    have : 2 / η = 2 * (1 / η) := by ring
    rw [this]; nlinarith only [h1, h2]
  have hlogc_ineq : Real.log (c : ℝ) ≤ U * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have hlog2_le : Real.log 2 ≤ Real.exp (2530 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h2 : 1 ≤ Real.exp (2530 * G) := Real.one_le_exp (by positivity)
      have h3 : 1 ≤ (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) :=
        one_le_pow₀ (by linarith only [hloglogc_ge2])
      nlinarith only [h1, h2, h3]
    have hη_bound : η * Real.log (c : ℝ) ≤
        2 * Real.exp (2530 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      linarith only [hηlogc, hlog2_le]
    have := (le_div_iff₀' hη_pos).mpr hη_bound
    dsimp only [U]
    have heq : 2 * Real.exp (2530 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) / η =
        (2 / η) * Real.exp (2530 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by ring
    linarith only [this, heq]
  have habs := log_cube_absorption_linear hU_ge2 hlogc_ge1 hlogc_ineq
  -- Bound `2000 * U * (log(U + 2) + 2)^3 ≤ ((log(1/η + 2) + 2)^3 / η) * exp(3000 * G)`!
  have hlogU_le : Real.log (U + 2) + 2 ≤ 2600 * G * (Real.log (1 / η + 2) + 2) := by
    have hU2_le : U + 2 ≤ 4 * Real.exp (2530 * G) * (1 / η + 2) := by
      have h1 : 1 ≤ Real.exp (2530 * G) := Real.one_le_exp (by positivity)
      dsimp only [U]
      have h2 : (2 / η) * Real.exp (2530 * G) ≤ 2 * Real.exp (2530 * G) * (1 / η + 2) := by
        have : 0 ≤ Real.exp (2530 * G) := (Real.exp_pos _).le
        have : 2 / η = 2 * (1 / η) := by ring
        nlinarith only [‹0 ≤ Real.exp (2530 * G)›, this]
      have h3 : 2 ≤ 2 * Real.exp (2530 * G) * (1 / η + 2) := by
        have hpos : (0 : ℝ) < 1 / η := by positivity
        nlinarith only [h1, hpos]
      linarith only [h2, h3]
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < U + 2) hU2_le
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hlogη_ge2 : 2 ≤ Real.log (1 / η + 2) + 2 := by
      have hge1 : (1 : ℝ) ≤ 1 / η + 2 := by
        have hpos : (0 : ℝ) < 1 / η := by positivity
        linarith only [hpos]
      have : 0 ≤ Real.log (1 / η + 2) := Real.log_nonneg hge1
      linarith only [this]
    have hsum : Real.log (U + 2) + 2 ≤ 2530 * G + (Real.log (1 / η + 2) + 2) + 2 := by
      linarith only [h1, log_four_le_two]
    nlinarith only [hsum, hG_pos, hlogη_ge2]
  have hlogU_cube : (Real.log (U + 2) + 2) ^ (3 : ℕ) ≤
      (2600 * G) ^ (3 : ℕ) * (Real.log (1 / η + 2) + 2) ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log (U + 2) + 2 := by
      have : 0 ≤ Real.log (U + 2) := Real.log_nonneg (by linarith only [hU_ge2])
      linarith only [this]
    have h1 := pow_le_pow_left₀ hnn hlogU_le 3
    have h2 : (2600 * G * (Real.log (1 / η + 2) + 2)) ^ (3 : ℕ) =
        (2600 * G) ^ (3 : ℕ) * (Real.log (1 / η + 2) + 2) ^ (3 : ℕ) := by ring
    linarith only [h1, h2]
  have h4000_cube : 4000 * (2600 * G) ^ (3 : ℕ) ≤ Real.exp (470 * G) := by
    -- `4000 * 2600^3 * G^3 = 4000 * 26^3 * (100 * G)^3 ≤ 4000 * 17576 * 6 * exp(100 * G)`
    -- `= 4.22e8 * exp(100 * G) ≤ exp(25) * exp(100 * G) ≤ exp(50 * G + 100 * G) = exp(150 * G) ≤ exp(470 * G)`!
    have hcube := cube_le_six_mul_exp (x := 100 * G) (by positivity)
    have hconst : (4000 * 26 ^ (3 : ℕ) * 6 : ℝ) ≤ Real.exp (370 * G) := by
      have h25 : (4000 * 26 ^ (3 : ℕ) * 6 : ℝ) ≤ Real.exp 25 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 25
        have he25 : (Real.exp 1) ^ (25 : ℕ) = Real.exp 25 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he25] at hp; norm_num at hp; linarith
      exact le_trans h25 (Real.exp_le_exp.mpr (by linarith only [hG_pos]))
    have h1 : 4000 * (2600 * G) ^ (3 : ℕ) = (4000 * 26 ^ (3 : ℕ)) * (100 * G) ^ (3 : ℕ) := by ring
    have h2 : (4000 * 26 ^ (3 : ℕ)) * (100 * G) ^ (3 : ℕ) ≤
        (4000 * 26 ^ (3 : ℕ) * 6) * Real.exp (100 * G) := by linarith only [hcube]
    have h3 : (4000 * 26 ^ (3 : ℕ) * 6) * Real.exp (100 * G) ≤
        Real.exp (370 * G) * Real.exp (100 * G) :=
      mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le
    rw [← Real.exp_add] at h3
    have h4 : 370 * G + 100 * G = 470 * G := by ring
    rw [h4] at h3
    linarith only [h1, h2, h3]
  have hlogη_nn : 0 ≤ Real.log (1 / η + 2) + 2 := by
    have hge1 : (1 : ℝ) ≤ 1 / η + 2 := by
      have hpos : (0 : ℝ) < 1 / η := by positivity
      linarith only [hpos]
    have : 0 ≤ Real.log (1 / η + 2) := Real.log_nonneg hge1
    linarith only [this]
  calc Real.log (c : ℝ)
      ≤ 2000 * U * (Real.log (U + 2) + 2) ^ (3 : ℕ) := habs
    _ ≤ 2000 * U * ((2600 * G) ^ (3 : ℕ) * (Real.log (1 / η + 2) + 2) ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hlogU_cube (by positivity)
    _ = ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
        (Real.exp (2530 * G) * (4000 * (2600 * G) ^ (3 : ℕ))) := by dsimp only [U]; ring
    _ ≤ ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
        (Real.exp (2530 * G) * Real.exp (470 * G)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (pow_nonneg hlogη_nn 3) hη_pos.le)
        exact mul_le_mul_of_nonneg_left h4000_cube (Real.exp_pos _).le
    _ = ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) * Real.exp (3000 * G) := by
        rw [← Real.exp_add]; congr 2; ring

/-- **따름정리 67.2 (`freyMin_pasten_faltings_height_unconditional`)**:
전역 극소 Frey 모델 $E^{\min}_{a,b}$ ($16 \mid a, b \equiv 1 \pmod 4, a < b, a \le c^{1-\eta}$)가
단일 성분군 차수곱 상계 `freyMinComponentOrderProd a b ≤ (freyMinConductor a b)^A`를 만족하면,
**Baker 가정 0개**로 Deligne–Faltings 높이의 부지수 돌파가 무조건부로 성립한다! -/
theorem freyMin_pasten_faltings_height_unconditional
    {a b c : ℕ} {A η : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hcop : a.Coprime b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c)
    (hA1 : 1 ≤ A) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (ha_le : (a : ℝ) ≤ (c : ℝ) ^ (1 - η))
    (hcomp : (freyMinComponentOrderProd a b : ℝ) ≤ (freyMinConductor a b : ℝ) ^ A) :
    freyMinFaltingsHeight a b ≤
      ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / (2 * η)) *
        Real.exp (3000 * Real.sqrt (A * Real.log (rad (a * b * c) : ℝ) *
          Real.log (A * Real.log (rad (a * b * c) : ℝ) + 2))) := by
  have hb : 1 ≤ b := by omega
  have hval := freyMinComponentOrderProd_implies_bc_val_prod (by linarith : 0 ≤ A)
    ha hb hcop ha16 hb4 habc hcomp
  have hlogc := pasten_shimura_subexponential_unconditional
    ha hab hcop habc hA1 hη_pos hη_le ha_le hval
  have hfh := (freyMinFaltingsHeight_bounds ha hb habc).2
  have heq : (1 / 2 : ℝ) * (((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η) *
      Real.exp (3000 * Real.sqrt (A * Real.log (rad (a * b * c) : ℝ) *
        Real.log (A * Real.log (rad (a * b * c) : ℝ) + 2)))) =
      ((Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / (2 * η)) *
        Real.exp (3000 * Real.sqrt (A * Real.log (rad (a * b * c) : ℝ) *
          Real.log (A * Real.log (rad (a * b * c) : ℝ) + 2))) := by ring
  linarith only [hfh, hlogc, heq]

/-- **따름정리 67.3 (`pasten_largest_prime_factor_unconditional`)**:
Baker 가정 0개! $\prod_{p \mid bc} v_p(bc) \le R^A$와 $a \le c^{1-\eta}$만으로
최대 소인수 하계 $P(abc) \gg \frac{(\log_2 c)^2}{A \log_3 c}$가 즉시 따라온다! -/
theorem pasten_largest_prime_factor_unconditional
    {a b c P : ℕ} {A η : ℝ}
    (ha : 1 ≤ a) (hab : a < b) (hcop : a.Coprime b) (habc : a + b = c)
    (hA1 : 1 ≤ A) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (ha_le : (a : ℝ) ≤ (c : ℝ) ^ (1 - η))
    (hval_prod : (∏ p ∈ (b * c).primeFactors, ((b * c).factorization p : ℝ)) ≤ (rad (a * b * c) : ℝ) ^ A)
    (hP : ∀ p ∈ (a * b * c).primeFactors, p ≤ P)
    (hc_large : Real.exp (Real.exp 1) ≤ (c : ℝ) ∧
      1 ≤ (η / (Real.log (1 / η + 2) + 2) ^ (3 : ℕ)) * Real.log (c : ℝ)) :
    let K : ℝ := (Real.log (1 / η + 2) + 2) ^ (3 : ℕ) / η
    (Real.log (Real.log (c : ℝ) / K)) ^ (2 : ℕ) /
        (16 * (3000 : ℝ) ^ (2 : ℕ) * A * (Real.log (Real.log (Real.log (c : ℝ) / K) + 2) + 4)) ≤
      (P : ℝ) := by
  intro K
  have hsub := pasten_shimura_subexponential_unconditional
    ha hab hcop habc hA1 hη_pos hη_le ha_le hval_prod
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hge1 : (1 : ℝ) ≤ 1 / η + 2 := by
      have hpos : (0 : ℝ) < 1 / η := by positivity
      linarith only [hpos]
    have : 0 ≤ Real.log (1 / η + 2) := Real.log_nonneg hge1
    positivity
  have hdiv_ge1 : 1 ≤ Real.log (c : ℝ) / K := by
    have heq : Real.log (c : ℝ) / K =
        (η / (Real.log (1 / η + 2) + 2) ^ (3 : ℕ)) * Real.log (c : ℝ) := by
      dsimp only [K]; field_simp [hη_pos.ne']
    linarith only [heq, hc_large.2]
  have h1 : Real.log (c : ℝ) / K ≤
      Real.exp (3000 * Real.sqrt (A * Real.log (rad (a * b * c) : ℝ) *
        Real.log (A * Real.log (rad (a * b * c) : ℝ) + 2))) :=
    (div_le_iff₀ hK_pos).mpr (by linarith only [hsub])
  have hlog := Real.log_le_log (by linarith only [hdiv_ge1]) h1
  rw [Real.log_exp] at hlog
  -- Use `rad(abc) ≤ 4^P` via `primorial_le_four_pow`:
  have hR_le_4P : (rad (a * b * c) : ℝ) ≤ (4 : ℝ) ^ P := by
    have hdvd : rad (a * b * c) ∣ primorial P := by
      dsimp only [rad, primorial]
      refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP p hp)),
        Nat.prime_of_mem_primeFactors hp⟩
    have hnat : rad (a * b * c) ≤ 4 ^ P :=
      le_trans (Nat.le_of_dvd (primorial_pos P) hdvd) (primorial_le_four_pow P)
    exact_mod_cast hnat
  have hlogR_le : Real.log (rad (a * b * c) : ℝ) ≤ 2 * (P : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast rad_pos (a * b * c)) hR_le_4P
    rw [Real.log_pow] at h
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
        rw [h2]; nlinarith
      have := Real.log_le_log (by norm_num) h4; rwa [Real.log_exp] at this
    nlinarith only [h, hlog4, Nat.cast_nonneg (α := ℝ) P]
  set X : ℝ := Real.log (Real.log (c : ℝ) / K)
  have hX_nn : 0 ≤ X := Real.log_nonneg hdiv_ge1
  set M : ℝ := A * Real.log (rad (a * b * c) : ℝ)
  have hM_nn : 0 ≤ M := mul_nonneg (by linarith only [hA1])
    (Real.log_nonneg (by exact_mod_cast rad_pos (a * b * c)))
  have hX_sq : X ^ (2 : ℕ) ≤ 3000 ^ (2 : ℕ) * (M * Real.log (M + 2)) := by
    have h2 := pow_le_pow_left₀ hX_nn hlog 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hM_nn (Real.log_nonneg (by linarith only [hM_nn])))] at h2
    exact h2
  have hM_le_2AP : M ≤ 2 * A * (P : ℝ) := by
    dsimp only [M]; nlinarith only [hlogR_le, hA1]
  by_cases hM_big : (2 : ℝ) * A * (P : ℝ) ≤ (X + 2) ^ (2 : ℕ)
  · have hlogM : Real.log (M + 2) ≤ 2 * Real.log (X + 2) + 4 := by
      have hM2 : M + 2 ≤ 3 * (X + 2) ^ (2 : ℕ) := by nlinarith only [hM_le_2AP, hM_big, hX_nn]
      have h1 := Real.log_le_log (by linarith only [hM_nn]) hM2
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have hlog3 : Real.log 3 ≤ 4 := by
        have h3 : (3 : ℝ) ≤ Real.exp 4 := by
          have := Real.add_one_le_exp (4 : ℝ); linarith
        have := Real.log_le_log (by norm_num) h3; rwa [Real.log_exp] at this
      push_cast at h1; linarith only [h1, hlog3]
    have hstep : X ^ (2 : ℕ) ≤ 3000 ^ (2 : ℕ) * (2 * A * (P : ℝ)) * (2 * Real.log (X + 2) + 4) := by
      have hlogM_nn : 0 ≤ Real.log (M + 2) := Real.log_nonneg (by linarith only [hM_nn])
      have hprod := mul_le_mul hM_le_2AP hlogM hlogM_nn (by positivity)
      nlinarith only [hX_sq, hprod]
    have hdenom_pos : 0 < 16 * (3000 : ℝ) ^ (2 : ℕ) * A * (Real.log (X + 2) + 4) := by
      have : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith only [hX_nn])
      positivity
    rw [div_le_iff₀ hdenom_pos]
    have hlogX_nn : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith only [hX_nn])
    nlinarith only [hstep, hA1, hlogX_nn, Nat.cast_nonneg (α := ℝ) P]
  · push Not at hM_big
    have hlogX_nn : 0 ≤ Real.log (X + 2) := Real.log_nonneg (by linarith only [hX_nn])
    have hdenom_pos : 0 < 16 * (3000 : ℝ) ^ (2 : ℕ) * A * (Real.log (X + 2) + 4) := by positivity
    rw [div_le_iff₀ hdenom_pos]
    have hX2_le : X ^ (2 : ℕ) ≤ (X + 2) ^ (2 : ℕ) := by nlinarith only [hX_nn]
    nlinarith only [hM_big, hX2_le, hA1, hlogX_nn, Nat.cast_nonneg (α := ℝ) P]

end UnconditionalArchimedeanPasten

/-! ## Section 3: 신규 확장 — 대칭 $p$-진 Pasten–Shimura 정리 (비대칭 가정 $a \le c^{1-\eta}$ 완전 제거!!) -/

section SymmetricPadicPasten

/-- 보조정리 67.7: `m ≥ 2`이면 `m`의 소인수 `p₀`가 존재하여 `log m ≤ m.primeFactors.card * (m.factorization p₀ * log p₀)`. -/
private lemma exists_max_prime_power_log {m : ℕ} (hm : 2 ≤ m) :
    ∃ p₀ ∈ m.primeFactors,
      Real.log (m : ℝ) ≤ (m.primeFactors.card : ℝ) * ((m.factorization p₀ : ℝ) * Real.log (p₀ : ℝ)) := by
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image m.primeFactors
    (fun p => (m.factorization p : ℝ) * Real.log (p : ℝ)) hne
  refine ⟨p₀, hp₀_mem, ?_⟩
  have hlogm : Real.log (m : ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hfac := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    conv_lhs => rw [← hfac]
    rw [Nat.cast_prod, Real.log_prod fun p hp => by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      exact_mod_cast (pow_pos hp_pr.pos _).ne']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  rw [hlogm]
  calc ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ _p ∈ m.primeFactors, ((m.factorization p₀ : ℝ) * Real.log (p₀ : ℝ)) :=
        Finset.sum_le_sum fun p hp => hp₀_max p hp
    _ = (m.primeFactors.card : ℝ) * ((m.factorization p₀ : ℝ) * Real.log (p₀ : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- 보조정리 67.8: 소인수 개수 상계 `m.primeFactors.card ≤ 2 * log (rad m)`. -/
private lemma primeFactors_card_le_two_log_rad {m : ℕ} (hm : 1 ≤ m) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log (rad m : ℝ) := by
  have h2pow : 2 ^ m.primeFactors.card ≤ rad m := by
    dsimp only [rad]
    calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2r : (2 : ℝ) ^ m.primeFactors.card ≤ (rad m : ℝ) := by exact_mod_cast h2pow
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m.primeFactors.card) h2r
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) m.primeFactors.card]

set_option maxHeartbeats 600000 in
/-- **주 정리 67.4 (`pasten_shimura_padic_term_bound` — 일반 $p$-진 Pasten–Shimura 항 상계!!)**:
서로소 $x, y, z \ge 1$이 $x = |y - z|$ 또는 $x = y + z$를 만족하고 ($2 \le x$, $y \neq z$ 또는 합),
$R = \operatorname{rad}(x y z)$에 대해 $\prod_{p \mid y z} v_p(y z) \le R^A$ ($A \ge 1$)이면,
**비대칭 조건 없이도** $p$-진 Baker (`sharpened_padic_n_log_baker` / `sharpened_padic_n_log_baker_sum`)로:
$$\log x \;\le\; \operatorname{rad}(x) \cdot
  \exp\!\left(2600 \cdot \sqrt{A \log R \cdot \log(A \log R + 2)}\right) \cdot
  \bigl(\log(\log(\max y z) + 2) + 2\bigr)^3!$$ -/
theorem pasten_shimura_padic_term_bound
    {x y z : ℕ} {A : ℝ}
    (hx : 2 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (hrel : (x : ℤ) = (z : ℤ) - (y : ℤ) ∨ (x : ℤ) = (y : ℤ) + (z : ℤ))
    (hA1 : 1 ≤ A)
    (hval_prod : (∏ p ∈ (y * z).primeFactors, ((y * z).factorization p : ℝ)) ≤
      (rad (x * y * z) : ℝ) ^ A) :
    Real.log (x : ℝ) ≤
      (rad x : ℝ) *
        Real.exp (2600 * Real.sqrt (A * Real.log (rad (x * y * z) : ℝ) *
          Real.log (A * Real.log (rad (x * y * z) : ℝ) + 2))) *
        (Real.log (Real.log (max y z : ℝ) + 2) + 2) ^ (3 : ℕ) := by
  classical
  set R : ℕ := rad (x * y * z)
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : x ≠ 1)
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd y) z, by positivity⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  set L1 : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := Real.log (A * L1 + 2)
  set G : ℝ := Real.sqrt (A * L1 * L2)
  set T : ℝ := Real.exp (max 1 G)
  obtain ⟨hL1_pos, hL2_ge, hG_pos, hL2_le_2G, hT_ge2, hlogT, hmax1G_le, hdiv_le, hL1_exp⟩ :=
    pasten_param_estimates hR_ge2 hA1
  -- Pick `p₀ ∈ x.primeFactors` maximizing `v_{p₀}(x) * log p₀`:
  obtain ⟨p₀, hp₀_mem, hlogx_le⟩ := exists_max_prime_power_log hx
  have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
  have hp₀_dvd_x : p₀ ∣ x := Nat.dvd_of_mem_primeFactors hp₀_mem
  have hp₀_le_radx : p₀ ≤ rad x := Nat.le_of_dvd (rad_pos x) (Finset.dvd_prod_of_mem id hp₀_mem)
  have hp₀_le_R : p₀ ≤ R := by
    have hdvd : p₀ ∣ R := Finset.dvd_prod_of_mem id
      (Nat.primeFactors_mono (by exact ⟨y * z, by ring⟩) (by positivity) hp₀_mem)
    exact Nat.le_of_dvd (rad_pos _) hdvd
  set V : ℕ := x.factorization p₀
  have hp₀V_dvd_x : ((p₀ : ℤ) ^ V) ∣ (x : ℤ) := by
    exact_mod_cast Nat.ordProj_dvd x p₀
  -- Threshold split on `(y, z)`:
  set S_big : Finset ℕ := (y * z).primeFactors.filter (fun p => T ≤ ((y * z).factorization p : ℝ))
  set Y_small : ℕ := ∏ p ∈ y.primeFactors \ S_big, p ^ (y.factorization p)
  set Z_small : ℕ := ∏ p ∈ z.primeFactors \ S_big, p ^ (z.factorization p)
  have hyz_ne : y * z ≠ 0 := by positivity
  have hY_pos : 1 ≤ Y_small := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  have hZ_pos : 1 ≤ Z_small := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  have hY_dvd_y : Y_small ∣ y := by
    have hfac := Nat.prod_factorization_pow_eq_self (by omega : y ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    rw [← hfac]; exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
  have hZ_dvd_z : Z_small ∣ z := by
    have hfac := Nat.prod_factorization_pow_eq_self (by omega : z ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    rw [← hfac]; exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
  have hYZ_cop : Y_small.Coprime Z_small := (hyz.coprime_dvd_left hY_dvd_y).coprime_dvd_right hZ_dvd_z
  have hcard_S : (S_big.card : ℝ) ≤ A * L1 / Real.log T := by
    have hT_pos : 0 < T := by linarith only [hT_ge2]
    have hpow_le : T ^ S_big.card ≤ (R : ℝ) ^ A := by
      calc T ^ S_big.card = ∏ _p ∈ S_big, T := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S_big, ((y * z).factorization p : ℝ) :=
            prod_le_prod_real S_big (fun _ _ => hT_pos.le) (fun p hp => (Finset.mem_filter.mp hp).2)
        _ ≤ ∏ p ∈ (y * z).primeFactors, ((y * z).factorization p : ℝ) := by
            have hsub := Finset.filter_subset (fun p => T ≤ ((y * z).factorization p : ℝ)) (y * z).primeFactors
            rw [← Finset.prod_sdiff hsub]
            have hge1 : (1 : ℝ) ≤ ∏ p ∈ (y * z).primeFactors \ S_big, ((y * z).factorization p : ℝ) := by
              have h1 : (1 : ℝ) = ∏ _p ∈ (y * z).primeFactors \ S_big, (1 : ℝ) := by simp
              rw [h1]
              refine prod_le_prod_real _ (fun _ _ => by norm_num) fun p hp => ?_
              have hp_mem := (Finset.mem_sdiff.mp hp).1
              have hpos : 1 ≤ (y * z).factorization p :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
              exact_mod_cast hpos
            have hnn : 0 ≤ ∏ p ∈ S_big, ((y * z).factorization p : ℝ) :=
              Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
            nlinarith only [hge1, hnn]
        _ ≤ (R : ℝ) ^ A := hval_prod
    have hlog := Real.log_le_log (pow_pos hT_pos _) hpow_le
    rw [Real.log_pow, Real.log_rpow hR_pos] at hlog
    rw [le_div_iff₀ (Real.log_pos (by linarith only [hT_ge2]))]
    exact hlog
  -- Upper bounds on `Y_small`, `Z_small ≤ R^T`:
  have hsmall_le : ∀ (m : ℕ), 1 ≤ m → m ∣ y * z →
      ((∏ p ∈ m.primeFactors \ S_big, p ^ (m.factorization p) : ℕ) : ℝ) ≤ (R : ℝ) ^ T := by
    intro m hm hm_dvd
    rw [Nat.cast_prod]
    have hsub_R : m.primeFactors \ S_big ⊆ (x * y * z).primeFactors := fun p hp =>
      Nat.primeFactors_mono (dvd_trans hm_dvd (by exact ⟨x, by ring⟩)) (by positivity) (Finset.mem_sdiff.mp hp).1
    have hrad_rpow : (R : ℝ) ^ T = ∏ p ∈ (x * y * z).primeFactors, (p : ℝ) ^ T := by
      dsimp only [R, rad]
      rw [Nat.cast_prod]
      have hprod_rpow : ∀ (s : Finset ℕ), (∀ p ∈ s, 0 ≤ (p : ℝ)) →
          (∏ p ∈ s, (p : ℝ)) ^ T = ∏ p ∈ s, (p : ℝ) ^ T := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
              Real.mul_rpow (hs a (Finset.mem_insert_self a s))
                (Finset.prod_nonneg fun b hb => hs b (Finset.mem_insert_of_mem hb)),
              ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))]
      exact hprod_rpow _ (fun _ _ => Nat.cast_nonneg _)
    rw [hrad_rpow]
    calc ∏ p ∈ m.primeFactors \ S_big, ((p ^ (m.factorization p) : ℕ) : ℝ)
        ≤ ∏ p ∈ m.primeFactors \ S_big, (p : ℝ) ^ T := by
          refine prod_le_prod_real _ (fun _ _ => by positivity) fun p hp => ?_
          have hmem_m := (Finset.mem_sdiff.mp hp).1
          have hnot_big := (Finset.mem_sdiff.mp hp).2
          have hp_pr := Nat.prime_of_mem_primeFactors hmem_m
          have hmem_yz : p ∈ (y * z).primeFactors := Nat.primeFactors_mono hm_dvd hyz_ne hmem_m
          have hlt_T : ((y * z).factorization p : ℝ) < T := by
            by_contra hge; push Not at hge
            exact hnot_big (Finset.mem_filter.mpr ⟨hmem_yz, hge⟩)
          have hm_le_yz : m.factorization p ≤ (y * z).factorization p :=
            (Nat.factorization_le_iff_dvd (by omega) hyz_ne).mpr hm_dvd p
          rw [Nat.cast_pow, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_pr.one_lt.le)
            (le_trans (by exact_mod_cast hm_le_yz) hlt_T.le)
      _ ≤ ∏ p ∈ (x * y * z).primeFactors, (p : ℝ) ^ T := by
          rw [← Finset.prod_sdiff hsub_R]
          have hge1 : (1 : ℝ) ≤ ∏ p ∈ (x * y * z).primeFactors \ (m.primeFactors \ S_big), (p : ℝ) ^ T := by
            have h1 : (1 : ℝ) = ∏ _p ∈ (x * y * z).primeFactors \ (m.primeFactors \ S_big), (1 : ℝ) := by simp
            rw [h1]
            refine prod_le_prod_real _ (fun _ _ => by norm_num) fun p hp =>
              Real.one_le_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).one_lt.le)
                (by linarith only [hT_ge2])
          have hnn : 0 ≤ ∏ p ∈ m.primeFactors \ S_big, (p : ℝ) ^ T :=
            Finset.prod_nonneg fun _ _ => by positivity
          nlinarith only [hge1, hnn]
  have hY_le : (Y_small : ℝ) ≤ (R : ℝ) ^ T := hsmall_le y hy (dvd_mul_right y z)
  have hZ_le : (Z_small : ℝ) ≤ (R : ℝ) ^ T := hsmall_le z hz (dvd_mul_left z y)
  -- Build composite list `(q_i, u_i, v_i)` so `∏ q_i^{u_i} = z` and `∏ q_i^{v_i} = y`!
  let Z_list : List (ℕ × ℕ × ℕ) := if 2 ≤ Z_small then [(Z_small, 1, 0)] else []
  let Y_list : List (ℕ × ℕ × ℕ) := if 2 ≤ Y_small then [(Y_small, 0, 1)] else []
  let S_list : List (ℕ × ℕ × ℕ) := S_big.toList.map fun p => (p, z.factorization p, y.factorization p)
  let L_all : List (ℕ × ℕ × ℕ) := Z_list ++ Y_list ++ S_list
  let n : ℕ := L_all.length
  let q : Fin n → ℕ := fun i => (L_all.get i).1
  let u : Fin n → ℕ := fun i => (L_all.get i).2.1
  let v : Fin n → ℕ := fun i => (L_all.get i).2.2
  -- Exact factorization identities: `∏ q_i^{u_i} = z` and `∏ q_i^{v_i} = y`!
  have hprod_z : (∏ i : Fin n, (q i : ℤ) ^ (u i)) = (z : ℤ) := by
    have hfin : (∏ i : Fin n, (q i : ℤ) ^ (u i)) = (L_all.map fun t => (t.1 : ℤ) ^ t.2.1).prod := by
      rw [← List.prod_ofFn]; congr 1
      apply List.ext_get (by simp [n]); intro i _ _; simp [q, u]
    rw [hfin]; simp only [L_all, List.map_append, List.prod_append]
    have hZ_part : (Z_list.map fun t => (t.1 : ℤ) ^ t.2.1).prod = (Z_small : ℤ) := by
      dsimp only [Z_list]; split_ifs with h2
      · simp
      · have h1 : Z_small = 1 := by omega
        simp [h1]
    have hY_part : (Y_list.map fun t => (t.1 : ℤ) ^ t.2.1).prod = 1 := by
      dsimp only [Y_list]; split_ifs <;> simp
    have hS_part : (S_list.map fun t => (t.1 : ℤ) ^ t.2.1).prod =
        ∏ p ∈ z.primeFactors ∩ S_big, (p : ℤ) ^ (z.factorization p) := by
      dsimp only [S_list]; rw [List.map_map]
      have h1 : (List.map ((fun t : ℕ × ℕ × ℕ => (t.1 : ℤ) ^ t.2.1) ∘
          fun p => (p, z.factorization p, y.factorization p)) S_big.toList).prod =
          ∏ p ∈ S_big, (p : ℤ) ^ (z.factorization p) := by
        simpa [Function.comp] using (Finset.prod_toList S_big (fun p => (p : ℤ) ^ (z.factorization p)))
      rw [h1]
      refine (Finset.prod_subset Finset.inter_subset_right fun p hp hnot => ?_).symm
      have hnot_z : p ∉ z.primeFactors := fun hz_p => hnot (Finset.mem_inter.mpr ⟨hz_p, hp⟩)
      have h0 : z.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [h0]
    rw [hZ_part, hY_part, mul_one, hS_part]
    have hfac := Nat.prod_factorization_pow_eq_self (by omega : z ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have hnat : Z_small * (∏ p ∈ z.primeFactors ∩ S_big, p ^ (z.factorization p)) = z := by
      dsimp only [Z_small]
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter z.primeFactors S_big),
          Finset.sdiff_union_inter, hfac]
    exact_mod_cast hnat
  have hprod_y : (∏ i : Fin n, (q i : ℤ) ^ (v i)) = (y : ℤ) := by
    have hfin : (∏ i : Fin n, (q i : ℤ) ^ (v i)) = (L_all.map fun t => (t.1 : ℤ) ^ t.2.2).prod := by
      rw [← List.prod_ofFn]; congr 1
      apply List.ext_get (by simp [n]); intro i _ _; simp [q, v]
    rw [hfin]; simp only [L_all, List.map_append, List.prod_append]
    have hZ_part : (Z_list.map fun t => (t.1 : ℤ) ^ t.2.2).prod = 1 := by
      dsimp only [Z_list]; split_ifs <;> simp
    have hY_part : (Y_list.map fun t => (t.1 : ℤ) ^ t.2.2).prod = (Y_small : ℤ) := by
      dsimp only [Y_list]; split_ifs with h2
      · simp
      · have h1 : Y_small = 1 := by omega
        simp [h1]
    have hS_part : (S_list.map fun t => (t.1 : ℤ) ^ t.2.2).prod =
        ∏ p ∈ y.primeFactors ∩ S_big, (p : ℤ) ^ (y.factorization p) := by
      dsimp only [S_list]; rw [List.map_map]
      have h1 : (List.map ((fun t : ℕ × ℕ × ℕ => (t.1 : ℤ) ^ t.2.2) ∘
          fun p => (p, z.factorization p, y.factorization p)) S_big.toList).prod =
          ∏ p ∈ S_big, (p : ℤ) ^ (y.factorization p) := by
        simpa [Function.comp] using (Finset.prod_toList S_big (fun p => (p : ℤ) ^ (y.factorization p)))
      rw [h1]
      refine (Finset.prod_subset Finset.inter_subset_right fun p hp hnot => ?_).symm
      have hnot_y : p ∉ y.primeFactors := fun hy_p => hnot (Finset.mem_inter.mpr ⟨hy_p, hp⟩)
      have h0 : y.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [h0]
    rw [hZ_part, one_mul, hY_part, hS_part]
    have hfac := Nat.prod_factorization_pow_eq_self (by omega : y ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have hnat : Y_small * (∏ p ∈ y.primeFactors ∩ S_big, p ^ (y.factorization p)) = y := by
      dsimp only [Y_small]
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter y.primeFactors S_big),
          Finset.sdiff_union_inter, hfac]
    exact_mod_cast hnat
  -- Handle `n = 0` case trivially (`y = 1` and `z = 1`, so `x = 2`, `log 2 < 2 * exp(2600 G) * ...`!):
  by_cases hn0 : n = 0
  · have hz1 : z = 1 := by
      have h1 : (∏ i : Fin n, (q i : ℤ) ^ (u i)) = 1 := Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)
      have := hprod_z; omega
    have hy1 : y = 1 := by
      have h1 : (∏ i : Fin n, (q i : ℤ) ^ (v i)) = 1 := Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)
      have := hprod_y; omega
    have hx2 : x = 2 := by rcases hrel with hsub | hadd <;> omega
    have hlog2 : Real.log (x : ℝ) ≤ 1 := by rw [hx2]; norm_num; linarith [Real.log_two_lt_d9]
    have hrad2 : (1 : ℝ) ≤ (rad x : ℝ) := by exact_mod_cast rad_pos x
    have hexp1 : 1 ≤ Real.exp (2600 * G) := Real.one_le_exp (by positivity)
    have hlog3 : 1 ≤ (Real.log (Real.log (max y z : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have hnn : 0 ≤ Real.log (max y z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ max y z))
      have hnn2 : 0 ≤ Real.log (Real.log (max y z : ℝ) + 2) := Real.log_nonneg (by linarith only [hnn])
      exact one_le_pow₀ (by linarith only [hnn2])
    have hprod1 : 1 ≤ (rad x : ℝ) * Real.exp (2600 * G) *
        (Real.log (Real.log (max y z : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have h12 : 1 ≤ (rad x : ℝ) * Real.exp (2600 * G) := by nlinarith only [hrad2, hexp1]
      nlinarith only [h12, hlog3]
    linarith only [hlog2, hprod1]
  have hn1 : 1 ≤ n := by omega
  -- Verify `2 ≤ q i`, pairwise coprime, and `¬ p₀ ∣ q i`!
  have hq2 : ∀ i : Fin n, 2 ≤ q i := by
    intro i
    have hmem := List.get_mem L_all i
    simp only [L_all, List.mem_append] at hmem
    rcases hmem with (hZ | hY) | hS
    · dsimp only [Z_list] at hZ; split_ifs at hZ with h2
      · simp only [List.mem_singleton] at hZ; change 2 ≤ (L_all.get i).1; rw [hZ]; exact h2
      · simp at hZ
    · dsimp only [Y_list] at hY; split_ifs at hY with h2
      · simp only [List.mem_singleton] at hY; change 2 ≤ (L_all.get i).1; rw [hY]; exact h2
      · simp at hY
    · dsimp only [S_list] at hS
      rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
      change 2 ≤ (L_all.get i).1; rw [← hpeq]
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).two_le
  have hcop_S : ∀ p ∈ S_big, Y_small.Coprime p ∧ Z_small.Coprime p := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    constructor
    · refine Nat.Coprime.prod_left fun q' hq' => ?_
      have hq'_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq').1
      have hne : q' ≠ p := fun heq => (Finset.mem_sdiff.mp hq').2 (heq ▸ hp)
      exact ((Nat.coprime_primes hq'_pr hp_pr).mpr hne).pow_left _
    · refine Nat.Coprime.prod_left fun q' hq' => ?_
      have hq'_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq').1
      have hne : q' ≠ p := fun heq => (Finset.mem_sdiff.mp hq').2 (heq ▸ hp)
      exact ((Nat.coprime_primes hq'_pr hp_pr).mpr hne).pow_left _
  have hq_cop : ∀ i j : Fin n, i ≠ j → (q i).Coprime (q j) := by
    have hpair : L_all.Pairwise (fun a b => a.1.Coprime b.1) := by
      have hZ_pw : Z_list.Pairwise (fun a b => a.1.Coprime b.1) := by dsimp only [Z_list]; split_ifs <;> simp
      have hY_pw : Y_list.Pairwise (fun a b => a.1.Coprime b.1) := by dsimp only [Y_list]; split_ifs <;> simp
      have hS_pw : S_list.Pairwise (fun a b => a.1.Coprime b.1) := by
        dsimp only [S_list]; rw [List.pairwise_map]
        refine S_big.nodup_toList.imp_of_mem fun {p₁ p₂} hp₁ hp₂ hne => ?_
        have hp1 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp₁)).1
        have hp2 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp₂)).1
        exact (Nat.coprime_primes hp1 hp2).mpr hne
      have hZY_pw : (Z_list ++ Y_list).Pairwise (fun a b => a.1.Coprime b.1) := by
        rw [List.pairwise_append]; refine ⟨hZ_pw, hY_pw, fun a ha b hb => ?_⟩
        dsimp only [Z_list] at ha; dsimp only [Y_list] at hb
        split_ifs at ha <;> split_ifs at hb <;> simp at ha hb
        rw [ha, hb]; exact hYZ_cop.symm
      rw [List.pairwise_append]; refine ⟨hZY_pw, hS_pw, fun a ha b hb => ?_⟩
      dsimp only [S_list] at hb; rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
      have hp_mem := Finset.mem_toList.mp hp
      rcases List.mem_append.mp ha with hZ | hY
      · dsimp only [Z_list] at hZ; split_ifs at hZ <;> simp at hZ
        rw [hZ]; exact (hcop_S p hp_mem).2
      · dsimp only [Y_list] at hY; split_ifs at hY <;> simp at hY
        rw [hY]; exact (hcop_S p hp_mem).1
    intro i j hij
    have hget := List.pairwise_iff_get.mp hpair
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hget i j hlt
    · exact (hget j i hgt).symm
  have hq_not_p₀ : ∀ i : Fin n, ¬ p₀ ∣ q i := by
    intro i hdvd
    have hmem := List.get_mem L_all i
    simp only [L_all, List.mem_append] at hmem
    have hq_dvd_yz : q i ∣ y * z := by
      rcases hmem with (hZ | hY) | hS
      · dsimp only [Z_list] at hZ; split_ifs at hZ with h2
        · simp only [List.mem_singleton] at hZ
          change (L_all.get i).1 ∣ _; rw [hZ]; exact dvd_mul_of_dvd_right hZ_dvd_z y
        · simp at hZ
      · dsimp only [Y_list] at hY; split_ifs at hY with h2
        · simp only [List.mem_singleton] at hY
          change (L_all.get i).1 ∣ _; rw [hY]; exact dvd_mul_of_dvd_left hY_dvd_y z
        · simp at hY
      · dsimp only [S_list] at hS
        rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
        change (L_all.get i).1 ∣ _; rw [← hpeq]
        exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
    have hp₀_yz : p₀ ∣ y * z := dvd_trans hdvd hq_dvd_yz
    have hcop_x_yz : x.Coprime (y * z) := hxy.mul_right hxz
    exact hp₀_pr.not_dvd_one (hcop_x_yz ▸ Nat.dvd_gcd hp₀_dvd_x hp₀_yz)
  -- Apply `sharpened_padic_n_log_baker` (diff case) or `sharpened_padic_n_log_baker_sum` (sum case)!
  set Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  set B_nat : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
  set W : ℝ := Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2
  have hVp₀_le : (V : ℝ) * Real.log (p₀ : ℝ) ≤
      (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (p₀ : ℝ) * Ω * W ^ (3 : ℕ) := by
    rcases hrel with hsub | hadd
    · have huv : u ≠ v := by
        intro heq
        have hzy : (z : ℤ) = (y : ℤ) := by rw [← hprod_z, ← hprod_y, heq]
        omega
      have hdvd : ((p₀ : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_z, hprod_y, ← hsub]; exact hp₀V_dvd_x
      have h1 := sharpened_padic_n_log_baker hn1 hp₀_pr hq2 hq_cop hq_not_p₀ huv hdvd
      have h2pow : (2 : ℝ) ^ (250 * n + 90) ≤ (2 : ℝ) ^ (250 * n + 100) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hrest_nn : 0 ≤ (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          (p₀ : ℝ) * Ω * W ^ (3 : ℕ) := by
        have hΩ_nn : 0 ≤ Ω := Finset.prod_nonneg fun i _ =>
          Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
        have hW_nn : 0 ≤ W := by
          dsimp only [W]
          have hge1 : 1 ≤ (p₀ : ℝ) * Ω * (B_nat : ℝ) + 2 := by
            have : 0 ≤ (p₀ : ℝ) * Ω * (B_nat : ℝ) := by positivity
            linarith only [this]
          have : 0 ≤ Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) := Real.log_nonneg hge1
          linarith only [this, Nat.cast_nonneg (α := ℝ) n]
        have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
        positivity
      calc (V : ℝ) * Real.log (p₀ : ℝ)
          ≤ (2 : ℝ) ^ (250 * n + 90) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ) := h1
        _ = (2 : ℝ) ^ (250 * n + 90) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ)) := by ring
        _ ≤ (2 : ℝ) ^ (250 * n + 100) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              (p₀ : ℝ) * Ω * W ^ (3 : ℕ)) := mul_le_mul_of_nonneg_right h2pow hrest_nn
        _ = _ := by ring
    · have hdvd : ((p₀ : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        rw [hprod_z, hprod_y, add_comm, ← hadd]; exact hp₀V_dvd_x
      exact sharpened_padic_n_log_baker_sum hn1 hp₀_pr hq2 hq_cop hq_not_p₀ hdvd
  -- Bound `n`, `Ω`, `B_nat`, `W`, and `x.primeFactors.card`!
  have hnk : n ≤ S_big.card + 2 := by
    have hZ_len : Z_list.length ≤ 1 := by dsimp only [Z_list]; split_ifs <;> simp
    have hY_len : Y_list.length ≤ 1 := by dsimp only [Y_list]; split_ifs <;> simp
    have hS_len : S_list.length = S_big.card := by simp [S_list]
    have hn_eq : n = Z_list.length + Y_list.length + S_list.length := by
      simp [n, L_all, List.length_append]
    omega
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hΩ_le : Ω ≤ (T * L1 + 1) ^ (2 : ℕ) * (L1 + 1) ^ S_big.card := by
    have hprod_list : Ω = (L_all.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Ω]; rw [← List.prod_ofFn]; congr 1
      apply List.ext_get (by simp [n]); intro i _ _; simp [q]
    rw [hprod_list]; simp only [L_all, List.map_append, List.prod_append]
    have hZ_prod : (Z_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ T * L1 + 1 := by
      dsimp only [Z_list]; split_ifs with h2
      · simp; have h1 := Real.log_le_log (by exact_mod_cast hZ_pos) hZ_le
        rw [Real.log_rpow hR_pos] at h1; linarith only [h1]
      · simp; nlinarith only [hT_ge2, hL1_pos]
    have hY_prod : (Y_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ T * L1 + 1 := by
      dsimp only [Y_list]; split_ifs with h2
      · simp; have h1 := Real.log_le_log (by exact_mod_cast hY_pos) hY_le
        rw [Real.log_rpow hR_pos] at h1; linarith only [h1]
      · simp; nlinarith only [hT_ge2, hL1_pos]
    have hS_prod : (S_list.map fun t => Real.log (t.1 : ℝ)).prod ≤ (L1 + 1) ^ S_big.card := by
      dsimp only [S_list]; rw [List.map_map]
      have heq : (List.map ((fun t : ℕ × ℕ × ℕ => Real.log (t.1 : ℝ)) ∘
          fun p => (p, z.factorization p, y.factorization p)) S_big.toList).prod =
          ∏ p ∈ S_big, Real.log (p : ℝ) := by
        simpa [Function.comp] using (Finset.prod_toList S_big (fun p => Real.log (p : ℝ)))
      rw [heq]
      calc ∏ p ∈ S_big, Real.log (p : ℝ)
          ≤ ∏ _p ∈ S_big, (L1 + 1) := by
            refine prod_le_prod_real S_big (fun p hp => ?_) (fun p hp => ?_)
            · exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
            · have hp_yz := (Finset.mem_filter.mp hp).1
              have hp_pr := Nat.prime_of_mem_primeFactors hp_yz
              have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
                (Nat.primeFactors_mono (by exact ⟨x, by ring⟩) (by positivity) hp_yz)
              have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
              have hp_le_R : (p : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.le_of_dvd (rad_pos _) hp_R
              have := Real.log_le_log hp_pos_r hp_le_R
              linarith only [this]
        _ = (L1 + 1) ^ S_big.card := by rw [Finset.prod_const]
    have hZ_nn : 0 ≤ (Z_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Z_list]; split_ifs with h2
      · simp; exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z_small))
      · simp
    have hY_nn : 0 ≤ (Y_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      dsimp only [Y_list]; split_ifs with h2
      · simp; exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y_small))
      · simp
    have hS_nn : 0 ≤ (S_list.map fun t => Real.log (t.1 : ℝ)).prod := by
      apply List.prod_nonneg; intro a ha
      rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1).one_lt.le)
    exact mul_le_mul (by rw [sq]; exact mul_le_mul hZ_prod hY_prod hY_nn (by positivity))
      hS_prod hS_nn (by positivity)
  have hk_le_GL : (S_big.card : ℝ) ≤ G / L2 := le_trans hcard_S hdiv_le
  obtain ⟨hΩ_exp, hn_le_6G, hpref_exp⟩ :=
    pasten_baker_prefactor_bound hR_ge2 hA1 hn1 hnk hk_le_GL hΩ_pos hΩ_le
  -- Bound `B_nat ≤ 2 * log (max y z) + 1`!
  set M_yz : ℕ := max y z
  have hMyz_ge1 : 1 ≤ M_yz := le_trans hy (le_max_left y z)
  have hlogMyz_nn : 0 ≤ Real.log (M_yz : ℝ) := Real.log_nonneg (by exact_mod_cast hMyz_ge1)
  have hB_nat_le : (B_nat : ℝ) ≤ 2 * Real.log (M_yz : ℝ) + 1 := by
    have hall : ∀ i : Fin n, (((u i : ℤ) - (v i : ℤ)).natAbs : ℝ) ≤ 2 * Real.log (M_yz : ℝ) + 1 := by
      intro i
      have hmem := List.get_mem L_all i
      simp only [L_all, List.mem_append] at hmem
      rcases hmem with (hZ | hY) | hS
      · dsimp only [Z_list] at hZ; split_ifs at hZ with h2
        · simp only [List.mem_singleton] at hZ
          change ((((L_all.get i).2.1 : ℤ) - ((L_all.get i).2.2 : ℤ)).natAbs : ℝ) ≤ _
          rw [hZ]; norm_num; linarith only [hlogMyz_nn]
        · simp at hZ
      · dsimp only [Y_list] at hY; split_ifs at hY with h2
        · simp only [List.mem_singleton] at hY
          change ((((L_all.get i).2.1 : ℤ) - ((L_all.get i).2.2 : ℤ)).natAbs : ℝ) ≤ _
          rw [hY]; norm_num; linarith only [hlogMyz_nn]
        · simp at hY
      · dsimp only [S_list] at hS
        rcases List.mem_map.mp hS with ⟨p, hp, hpeq⟩
        have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
        have hfac_le : ∀ m : ℕ, 1 ≤ m → m ≤ M_yz → (m.factorization p : ℝ) ≤ 2 * Real.log (M_yz : ℝ) := by
          intro m hm hmM
          have h2p : 2 ^ m.factorization p ≤ M_yz :=
            le_trans (Nat.pow_le_pow_left hp_pr.two_le _) (le_trans (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)) hmM)
          have h2r : (2 : ℝ) ^ m.factorization p ≤ (M_yz : ℝ) := by exact_mod_cast h2p
          have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m.factorization p) h2r
          rw [Real.log_pow] at hlog
          have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) (m.factorization p)]
        have hz_le := hfac_le z hz (le_max_right y z)
        have hy_le := hfac_le y hy (le_max_left y z)
        have hdisj : y.factorization p = 0 ∨ z.factorization p = 0 := by
          by_contra hboth; push Not at hboth
          have hdy : p ∣ y := (hp_pr.dvd_iff_one_le_factorization (by omega)).mpr (Nat.pos_of_ne_zero hboth.1)
          have hdz : p ∣ z := (hp_pr.dvd_iff_one_le_factorization (by omega)).mpr (Nat.pos_of_ne_zero hboth.2)
          exact hp_pr.not_dvd_one (hyz ▸ Nat.dvd_gcd hdy hdz)
        change ((((L_all.get i).2.1 : ℤ) - ((L_all.get i).2.2 : ℤ)).natAbs : ℝ) ≤ _
        rw [← hpeq]
        rcases hdisj with hy0 | hz0
        · simp [hy0]; linarith only [hz_le]
        · simp [hz0]; linarith only [hy_le]
    have hsup : ((Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs : ℕ) : ℝ) ≤
        2 * Real.log (M_yz : ℝ) + 1 := by
      rcases Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs) with ⟨i₀, _, hi₀⟩
      rw [hi₀]; exact hall i₀
    dsimp only [B_nat]; rw [Nat.cast_max]; exact max_le (by norm_num; linarith only [hlogMyz_nn]) hsup
  -- Bound `W ≤ 40 * G * exp(2 * G) * (log(log M_yz + 2) + 2)`? Even sharper: `log p₀ ≤ L1 ≤ exp(2 G)`!
  have hloglogM_ge2 : 2 ≤ Real.log (Real.log (M_yz : ℝ) + 2) + 2 := by
    have : 0 ≤ Real.log (Real.log (M_yz : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogMyz_nn])
    linarith only [this]
  have hW_le : W ≤ (40 * G + Real.exp (2 * G)) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) := by
    have hp₀_r : (p₀ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hp₀_le_R
    have hlogp₀ : Real.log (p₀ : ℝ) ≤ L1 := Real.log_le_log (by exact_mod_cast hp₀_pr.pos) hp₀_r
    have harg : (p₀ : ℝ) * Ω * (B_nat : ℝ) + 2 ≤
        4 * (p₀ : ℝ) * Real.exp (20 * G) * (Real.log (M_yz : ℝ) + 2) := by
      have h1 : (p₀ : ℝ) * Ω * (B_nat : ℝ) ≤ (p₀ : ℝ) * Real.exp (20 * G) * (2 * Real.log (M_yz : ℝ) + 1) := by
        have hm := mul_le_mul hΩ_exp hB_nat_le (Nat.cast_nonneg _) (Real.exp_pos _).le
        have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) p₀)
        linarith only [this]
      have hp1 : (1 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp₀_pr.one_lt.le
      have he1 : 1 ≤ Real.exp (20 * G) := Real.one_le_exp (by positivity)
      have hpe : 1 ≤ (p₀ : ℝ) * Real.exp (20 * G) := by nlinarith only [hp1, he1]
      nlinarith only [h1, hpe, hlogMyz_nn]
    have hlog_arg : Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) ≤
        2 + L1 + 20 * G + Real.log (Real.log (M_yz : ℝ) + 2) := by
      have hp₀_ne : (p₀ : ℝ) ≠ 0 := by exact_mod_cast hp₀_pr.ne_zero
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) harg
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) hp₀_ne, Real.log_exp] at h1
      linarith only [h1, log_four_le_two, hlogp₀]
    dsimp only [W]
    have hsum : Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) + (n : ℝ) + 2 ≤
        26 * G + Real.exp (2 * G) + (Real.log (Real.log (M_yz : ℝ) + 2) + 2) + 2 := by
      linarith only [hlog_arg, hn_le_6G, hL1_exp]
    nlinarith only [hsum, hG_pos, hloglogM_ge2, Real.exp_pos (2 * G)]
  -- Bound `x.primeFactors.card * (prefactor) * W^3 ≤ exp(2600 * G) * (log(log M_yz + 2) + 2)^3`!
  have hcard_x : (x.primeFactors.card : ℝ) ≤ 2 * Real.exp (2 * G) := by
    have h1 := primeFactors_card_le_two_log_rad (by omega : 1 ≤ x)
    have hrad_le : rad x ≤ R := Nat.le_of_dvd (rad_pos _)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (by exact ⟨y * z, by ring⟩) (by positivity)))
    have hlog_rad : Real.log (rad x : ℝ) ≤ L1 :=
      Real.log_le_log (by exact_mod_cast rad_pos x) (by exact_mod_cast hrad_le)
    linarith only [h1, hlog_rad, hL1_exp]
  have h2_le_420 : (2 : ℝ) ^ (250 * n + 100) ≤ (2 : ℝ) ^ (420 * n + 120) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hpref_padic : (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω ≤
      Real.exp (2500 * G) := by
    have hnn : 0 ≤ (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω := by
      have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
      positivity
    have h1 : (2 : ℝ) ^ (250 * n + 100) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) ≤
        (2 : ℝ) ^ (420 * n + 120) * ((n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) :=
      mul_le_mul_of_nonneg_right h2_le_420 hnn
    linarith only [h1, hpref_exp]
  have h40_exp : 40 * G + Real.exp (2 * G) ≤ Real.exp (20 * G) := by
    have h40G : 40 * G ≤ 40 * Real.exp (2 * G) := by
      have h1 : G ≤ Real.exp G := by linarith [Real.add_one_le_exp G]
      have h2 : Real.exp G ≤ Real.exp (2 * G) := Real.exp_le_exp.mpr (by linarith only [hG_pos])
      linarith only [h1, h2]
    have h41 : (41 : ℝ) ≤ Real.exp (18 * G) := by
      have h9 : (41 : ℝ) ≤ Real.exp 9 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 9
        have he9 : (Real.exp 1) ^ (9 : ℕ) = Real.exp 9 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he9] at hp; norm_num at hp; linarith
      exact le_trans h9 (Real.exp_le_exp.mpr (by linarith only [hG_pos]))
    have hprod : 41 * Real.exp (2 * G) ≤ Real.exp (18 * G) * Real.exp (2 * G) :=
      mul_le_mul_of_nonneg_right h41 (Real.exp_pos _).le
    rw [← Real.exp_add] at hprod
    have heq : 18 * G + 2 * G = 20 * G := by ring
    rw [heq] at hprod
    linarith only [h40G, hprod]
  have hW_nn : 0 ≤ W := by
    dsimp only [W]
    have hge1 : 1 ≤ (p₀ : ℝ) * Ω * (B_nat : ℝ) + 2 := by
      have : 0 ≤ (p₀ : ℝ) * Ω * (B_nat : ℝ) := by positivity
      linarith only [this]
    have : 0 ≤ Real.log ((p₀ : ℝ) * Ω * (B_nat : ℝ) + 2) := Real.log_nonneg hge1
    linarith only [this, Nat.cast_nonneg (α := ℝ) n]
  have hW_cube : W ^ (3 : ℕ) ≤ Real.exp (60 * G) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have hW_le' : W ≤ Real.exp (20 * G) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) :=
      le_trans hW_le (mul_le_mul_of_nonneg_right h40_exp (by linarith only [hloglogM_ge2]))
    have h1 := pow_le_pow_left₀ hW_nn hW_le' 3
    have h2 : (Real.exp (20 * G) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2)) ^ (3 : ℕ) =
        Real.exp (60 * G) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; push_cast; ring
    linarith only [h1, h2]
  have h2_exp : (2 : ℝ) * Real.exp (2 * G) ≤ Real.exp (40 * G) := by
    have h2 : (2 : ℝ) ≤ Real.exp (38 * G) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact le_trans this (Real.exp_le_exp.mpr (by linarith only [hG_pos]))
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (2 * G)).le
    rw [← Real.exp_add] at this
    have heq : 38 * G + 2 * G = 40 * G := by ring
    rwa [heq] at this
  have hcard_le_exp : (x.primeFactors.card : ℝ) ≤ Real.exp (40 * G) := le_trans hcard_x h2_exp
  have hp₀_rad_r : (p₀ : ℝ) ≤ (rad x : ℝ) := by exact_mod_cast hp₀_le_radx
  -- Assemble final product: `exp(40 G) * exp(2500 G) * exp(60 G) = exp(2600 G)`!
  have hVp₀_clean : (V : ℝ) * Real.log (p₀ : ℝ) ≤
      (rad x : ℝ) * Real.exp (2560 * G) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by
    have h1 : (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        (p₀ : ℝ) * Ω * W ^ (3 : ℕ) =
        (p₀ : ℝ) * ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
        W ^ (3 : ℕ) := by ring
    rw [h1] at hVp₀_le
    have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hpref_nn : 0 ≤ (2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n *
        (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω := by positivity
    have h2 : (p₀ : ℝ) * ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) ≤
        (rad x : ℝ) * Real.exp (2500 * G) :=
      mul_le_mul hp₀_rad_r hpref_padic hpref_nn (Nat.cast_nonneg _)
    have h3 : (p₀ : ℝ) * ((2 : ℝ) ^ (250 * n + 100) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω) *
        W ^ (3 : ℕ) ≤
        ((rad x : ℝ) * Real.exp (2500 * G)) *
        (Real.exp (60 * G) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) :=
      mul_le_mul h2 hW_cube (pow_nonneg hW_nn 3) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    have hexp_eq : Real.exp (2500 * G) * Real.exp (60 * G) = Real.exp (2560 * G) := by
      rw [← Real.exp_add, ← add_mul]; norm_num
    calc (V : ℝ) * Real.log (p₀ : ℝ)
        ≤ _ := hVp₀_le
      _ ≤ _ := h3
      _ = (rad x : ℝ) * Real.exp (2560 * G) * (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by
          rw [mul_assoc (rad x : ℝ), ← mul_assoc (Real.exp (2500 * G)), hexp_eq, ← mul_assoc]
  have hexp_tot : Real.exp (40 * G) * Real.exp (2560 * G) = Real.exp (2600 * G) := by
    rw [← Real.exp_add, ← add_mul]; norm_num
  have hcast_max : (M_yz : ℝ) = max (y : ℝ) (z : ℝ) := Nat.cast_max y z
  calc Real.log (x : ℝ)
      ≤ (x.primeFactors.card : ℝ) * ((V : ℝ) * Real.log (p₀ : ℝ)) := hlogx_le
    _ ≤ Real.exp (40 * G) * ((rad x : ℝ) * Real.exp (2560 * G) *
        (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ)) :=
        mul_le_mul hcard_le_exp hVp₀_clean
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp₀_pr.one_lt.le)))
          (Real.exp_pos _).le
    _ = (rad x : ℝ) * (Real.exp (40 * G) * Real.exp (2560 * G)) *
        (Real.log (Real.log (M_yz : ℝ) + 2) + 2) ^ (3 : ℕ) := by ring
    _ = (rad x : ℝ) * Real.exp (2600 * G) *
        (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
        rw [hexp_tot, hcast_max]

/-- **주 정리 67.5 (`pasten_shimura_all_regimes_unconditional` — 전 영역 대칭·비대칭 통합 돌파!!)**:
비대칭 가정 $a \le c^{1-\eta}$을 **완전히 제거**!
모든 서로소 $a + b = c$ ($1 \le a, b$, $R = \operatorname{rad}(abc)$)가
$\prod_{p \mid abc} v_p(abc) \le R^A$ ($A \ge 1$)를 만족하면:
$$\log c \;\le\; \min\bigl(\operatorname{rad}(a), \operatorname{rad}(b), \operatorname{rad}(c)\bigr) \cdot
  \exp\!\left(3200 \cdot \sqrt{A \log R \cdot \log(A \log R + 2)}\right)!$$
- 특히 $\min(\operatorname{rad}(a), \operatorname{rad}(b), \operatorname{rad}(c)) \le R^{1/3}$이므로 자동으로
  $\log c \le R^{1/3} \exp(3200 \sqrt{A \log R \log_2 R})$이며,
- 어느 한 항의 라디칼이 $R^\theta$ ($\theta < 1/3$) 이하인 **모든 대칭 삼중항($a \approx b \approx c/2$)**에서
  Stewart–Yu의 $R^{1/3}$ 장벽을 즉시 돌파한다! -/
theorem pasten_shimura_all_regimes_unconditional
    {a b c : ℕ} {A : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hA1 : 1 ≤ A)
    (hval_prod : (∏ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ)) ≤
      (rad (a * b * c) : ℝ) ^ A) :
    Real.log (c : ℝ) ≤
      ((min (rad a) (min (rad b) (rad c)) : ℕ) : ℝ) *
        Real.exp (3200 * Real.sqrt (A * Real.log (rad (a * b * c) : ℝ) *
          Real.log (A * Real.log (rad (a * b * c) : ℝ) + 2))) := by
  classical
  set R : ℕ := rad (a * b * c)
  have hc_ge2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_right hp_dvd (a * b), by positivity⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  set L1 : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := Real.log (A * L1 + 2)
  set G : ℝ := Real.sqrt (A * L1 * L2)
  obtain ⟨hL1_pos, hL2_ge, hG_pos, hL2_le_2G, _, _, _, _, hL1_exp⟩ :=
    pasten_param_estimates hR_ge2 hA1
  -- Handle `c = 2` (`a = b = 1`) trivially:
  by_cases hc2 : c = 2
  · have hlog2 : Real.log (c : ℝ) ≤ 1 := by rw [hc2]; norm_num; linarith [Real.log_two_lt_d9]
    have hmin1 : (1 : ℝ) ≤ ((min (rad a) (min (rad b) (rad c)) : ℕ) : ℝ) := by
      have : 1 ≤ min (rad a) (min (rad b) (rad c)) :=
        le_min (rad_pos a) (le_min (rad_pos b) (rad_pos c))
      exact_mod_cast this
    have hexp1 : 1 ≤ Real.exp (3200 * G) := Real.one_le_exp (by positivity)
    nlinarith only [hlog2, hmin1, hexp1]
  have hc_ge3 : 3 ≤ c := by omega
  have hlogc_ge1 : 1 ≤ Real.log (c : ℝ) := by
    have h3 : Real.exp 1 ≤ (c : ℝ) := by
      have hc3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge3
      linarith [Real.exp_one_lt_d9, hc3]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  -- Prove the bound for EACH of `rad a`, `rad b`, `rad c` individually!
  have hval_sub : ∀ {m : ℕ}, 1 ≤ m → m ∣ a * b * c →
      (∏ p ∈ m.primeFactors, (m.factorization p : ℝ)) ≤ (R : ℝ) ^ A := by
    intro m hm hm_dvd
    have hsub := Nat.primeFactors_mono hm_dvd (by positivity : a * b * c ≠ 0)
    calc ∏ p ∈ m.primeFactors, (m.factorization p : ℝ)
        ≤ ∏ p ∈ m.primeFactors, ((a * b * c).factorization p : ℝ) := by
          refine prod_le_prod_real _ (fun _ _ => Nat.cast_nonneg _) fun p _ => ?_
          exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr hm_dvd p
      _ ≤ ∏ p ∈ (a * b * c).primeFactors, ((a * b * c).factorization p : ℝ) := by
          rw [← Finset.prod_sdiff hsub]
          have hge1 : (1 : ℝ) ≤ ∏ p ∈ (a * b * c).primeFactors \ m.primeFactors,
              ((a * b * c).factorization p : ℝ) := by
            have h1 : (1 : ℝ) = ∏ _p ∈ (a * b * c).primeFactors \ m.primeFactors, (1 : ℝ) := by simp
            rw [h1]
            refine prod_le_prod_real _ (fun _ _ => by norm_num) fun p hp => ?_
            have hp_abc : p ∈ (a * b * c).primeFactors := (Finset.mem_sdiff.mp hp).1
            have hpos : 1 ≤ (a * b * c).factorization p :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
            exact_mod_cast hpos
          have hnn : 0 ≤ ∏ p ∈ m.primeFactors, ((a * b * c).factorization p : ℝ) :=
            Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
          nlinarith only [hge1, hnn]
      _ ≤ (R : ℝ) ^ A := hval_prod
  -- Helper: given `log c ≤ 2 * rad x * exp(2600 G) * (log(log c + 2) + 2)^3`, absorb via `log_cube_absorption_linear`!
  have habsorb_rad : ∀ {x : ℕ}, 1 ≤ x → rad x ≤ R →
      Real.log (c : ℝ) ≤ 2 * (rad x : ℝ) * Real.exp (2600 * G) *
        (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) →
      Real.log (c : ℝ) ≤ (rad x : ℝ) * Real.exp (3200 * G) := by
    intro x hx hradx_le hbound
    set U : ℝ := 2 * (rad x : ℝ) * Real.exp (2600 * G)
    have hradx_ge1 : (1 : ℝ) ≤ (rad x : ℝ) := by exact_mod_cast rad_pos x
    have hU_ge2 : 2 ≤ U := by
      have he1 : 1 ≤ Real.exp (2600 * G) := Real.one_le_exp (by positivity)
      dsimp only [U]; nlinarith only [hradx_ge1, he1]
    have hlin := log_cube_absorption_linear hU_ge2 hlogc_ge1 hbound
    -- Bound `log(U + 2) + 2 ≤ L1 + 2610 * G ≤ exp(20 * G)`!
    have hlogU_le : Real.log (U + 2) + 2 ≤ Real.exp (20 * G) := by
      have hU2 : U + 2 ≤ 4 * (R : ℝ) * Real.exp (2600 * G) := by
        have h1 : (rad x : ℝ) ≤ (R : ℝ) := by exact_mod_cast hradx_le
        have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
        have he1 : 1 ≤ Real.exp (2600 * G) := Real.one_le_exp (by positivity)
        dsimp only [U]; nlinarith only [h1, hR1, he1]
      have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < U + 2) hU2
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) hR_ne, Real.log_exp] at h1
      have hsum : Real.log (U + 2) + 2 ≤ 2608 * G + Real.exp (2 * G) := by
        linarith only [h1, log_four_le_two, hL1_exp, hG_pos]
      have hG_exp : G ≤ Real.exp (2 * G) := by
        have h1 : G ≤ Real.exp G := by linarith [Real.add_one_le_exp G]
        exact le_trans h1 (Real.exp_le_exp.mpr (by linarith only [hG_pos]))
      have h2609 : (2609 : ℝ) ≤ Real.exp (18 * G) := by
        have h9 : (2609 : ℝ) ≤ Real.exp 9 := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hp := pow_le_pow_left₀ (by norm_num) he 9
          have he9 : (Real.exp 1) ^ (9 : ℕ) = Real.exp 9 := by rw [← Real.exp_natCast_mul]; norm_num
          rw [he9] at hp; norm_num at hp; linarith
        exact le_trans h9 (Real.exp_le_exp.mpr (by linarith only [hG_pos]))
      have hprod := mul_le_mul_of_nonneg_right h2609 (Real.exp_pos (2 * G)).le
      rw [← Real.exp_add] at hprod
      have heq : 18 * G + 2 * G = 20 * G := by ring
      rw [heq] at hprod
      linarith only [hsum, hG_exp, hprod]
    have hcube : (Real.log (U + 2) + 2) ^ (3 : ℕ) ≤ Real.exp (60 * G) := by
      have hnn : 0 ≤ Real.log (U + 2) + 2 := by
        have : 0 ≤ Real.log (U + 2) := Real.log_nonneg (by linarith only [hU_ge2])
        linarith only [this]
      have h1 := pow_le_pow_left₀ hnn hlogU_le 3
      have h2 : (Real.exp (20 * G)) ^ (3 : ℕ) = Real.exp (60 * G) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      linarith only [h1, h2]
    have h4000 : (4000 : ℝ) ≤ Real.exp (540 * G) := by
      have h10 : (4000 : ℝ) ≤ Real.exp 10 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hp := pow_le_pow_left₀ (by norm_num) he 10
        have he10 : (Real.exp 1) ^ (10 : ℕ) = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [he10] at hp; norm_num at hp; linarith
      exact le_trans h10 (Real.exp_le_exp.mpr (by linarith only [hG_pos]))
    calc Real.log (c : ℝ)
        ≤ 2000 * U * (Real.log (U + 2) + 2) ^ (3 : ℕ) := hlin
      _ ≤ 2000 * U * Real.exp (60 * G) := mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = (rad x : ℝ) * (4000 * Real.exp (2600 * G) * Real.exp (60 * G)) := by dsimp only [U]; ring
      _ ≤ (rad x : ℝ) * (Real.exp (540 * G) * Real.exp (2600 * G) * Real.exp (60 * G)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4000 (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = (rad x : ℝ) * Real.exp (3200 * G) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  -- Bound 1: `log c ≤ rad c * exp(3200 * G)` (via `c = a + b`, `max a b ≤ c`)!
  have hbound_c : Real.log (c : ℝ) ≤ (rad c : ℝ) * Real.exp (3200 * G) := by
    have hradc_le : rad c ≤ R := Nat.le_of_dvd (rad_pos _)
      (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (dvd_mul_left c (a * b)) (by positivity)))
    have hval_ab : (∏ p ∈ (a * b).primeFactors, ((a * b).factorization p : ℝ)) ≤ (rad (c * a * b) : ℝ) ^ A := by
      have hmul : c * a * b = a * b * c := by ring
      rw [hmul]; exact hval_sub (Nat.mul_pos ha hb) (dvd_mul_right (a * b) c)
    have hpad := pasten_shimura_padic_term_bound hc_ge2 ha hb hac.symm hbc.symm hcop
      (Or.inr (by exact_mod_cast habc.symm)) hA1 hval_ab
    have hmul : c * a * b = a * b * c := by ring
    rw [hmul] at hpad
    have hmax_le_c : (max a b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show max a b ≤ c by omega)
    have hlog_mono : (Real.log (Real.log (max a b : ℝ) + 2) + 2) ^ (3 : ℕ) ≤
        (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have h1 : Real.log (max a b : ℝ) ≤ Real.log (c : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < max a b by omega)) hmax_le_c
      have h2 : Real.log (Real.log (max a b : ℝ) + 2) ≤ Real.log (Real.log (c : ℝ) + 2) :=
        Real.log_le_log (by have : 0 ≤ Real.log (max a b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ max a b by omega)); linarith) (by linarith)
      have hnn : 0 ≤ Real.log (Real.log (max a b : ℝ) + 2) + 2 := by
        have : 0 ≤ Real.log (max a b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ max a b by omega))
        have : 0 ≤ Real.log (Real.log (max a b : ℝ) + 2) := Real.log_nonneg (by linarith)
        linarith
      exact pow_le_pow_left₀ hnn (by linarith) 3
    have hstep : Real.log (c : ℝ) ≤ 2 * (rad c : ℝ) * Real.exp (2600 * G) *
        (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
      have h1 := le_trans hpad (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
      have hnn : 0 ≤ (rad c : ℝ) * Real.exp (2600 * G) * (Real.log (Real.log (c : ℝ) + 2) + 2) ^ (3 : ℕ) := by
        have : 0 ≤ Real.log (Real.log (c : ℝ) + 2) := Real.log_nonneg (by linarith only [hlogc_ge1])
        positivity
      linarith only [h1, hnn]
    exact habsorb_rad (by omega) hradc_le hstep
  -- Clean symmetric helper with explicit `hmul_eq`:
  have hbound_xy : ∀ {x y : ℕ}, 1 ≤ x → 1 ≤ y → x.Coprime y → x + y = c →
      x * y * c = a * b * c →
      Real.log (c : ℝ) ≤ (rad x : ℝ) * Real.exp (3200 * G) := by
    intro x y hx hy hxy hxyc hmul_eq
    have hradx_le : rad x ≤ R := by
      dsimp only [R]; rw [← hmul_eq]
      exact Nat.le_of_dvd (rad_pos _)
        (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (by exact ⟨y * c, by ring⟩) (by positivity)))
    by_cases hsmall : (x : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) / 2)
    · -- Asymmetric regime (`x ≤ c^(1/2)` ⇒ `x < y` since `c ≥ 3`!):
      have hxy_lt : x < y := by
        have hsq : (x : ℝ) ^ (2 : ℕ) ≤ (c : ℝ) := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg x) hsmall 2
          have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
          have h2 : ((c : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (c : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hc_nn]; norm_num
          linarith only [h1, h2]
        have hsq_mul : (x : ℝ) * (x : ℝ) ≤ (c : ℝ) := by
          have : (x : ℝ) ^ (2 : ℕ) = (x : ℝ) * (x : ℝ) := by ring
          linarith only [hsq, this]
        have hnat : x * x ≤ c := by exact_mod_cast hsq_mul
        by_cases hx1 : x = 1
        · omega
        · have hx2 : 2 ≤ x := by omega
          by_cases hxy2 : x = 2
          · subst hxy2
            -- `x = 2`, `x.Coprime y`, `2 + y = c`, `4 ≤ c` ⇒ `y ≥ 2`, and `2.Coprime y` ⇒ `y ≠ 2` ⇒ `y ≥ 3 > 2`!
            have hy2 : y ≠ 2 := fun h => by rw [h] at hxy; norm_num at hxy
            omega
          · have hx3 : 3 ≤ x := by omega
            nlinarith only [hnat, hxyc, hx3]
      have hval_yc : (∏ p ∈ (y * c).primeFactors, ((y * c).factorization p : ℝ)) ≤
          (rad (x * y * c) : ℝ) ^ A := by
        rw [hmul_eq]; exact hval_sub (Nat.mul_pos hy (by omega))
          (by rw [← hmul_eq]; exact ⟨x, by ring⟩)
      have harch := pasten_shimura_subexponential_unconditional
        hx hxy_lt hxy hxyc hA1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
        (by convert hsmall using 2; norm_num) hval_yc
      rw [hmul_eq] at harch
      -- Bound `(log(4) + 2)^3 / (1/2) ≤ 128 ≤ exp(200 * G)`!
      have hconst : ((Real.log (1 / (1 / 2 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 2 : ℝ)) ≤ Real.exp (200 * G) := by
        have hlog4 : Real.log (1 / (1 / 2 : ℝ) + 2) ≤ 2 := by
          norm_num; exact log_four_le_two
        have hnn : 0 ≤ Real.log (1 / (1 / 2 : ℝ) + 2) + 2 := by
          have : 0 ≤ Real.log (1 / (1 / 2 : ℝ) + 2) := Real.log_nonneg (by norm_num)
          linarith only [this]
        have h128 : (Real.log (1 / (1 / 2 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 2 : ℝ) ≤ 128 := by
          have hc := pow_le_pow_left₀ hnn (show Real.log (1 / (1 / 2 : ℝ) + 2) + 2 ≤ 4 by linarith only [hlog4]) 3
          norm_num at hc; linarith only [hc]
        have h128_exp : (128 : ℝ) ≤ Real.exp (200 * G) := by
          have h5 : (128 : ℝ) ≤ Real.exp 5 := by
            have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have hp := pow_le_pow_left₀ (by norm_num) he 5
            have he5 : (Real.exp 1) ^ (5 : ℕ) = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
            rw [he5] at hp; norm_num at hp; linarith
          exact le_trans h5 (Real.exp_le_exp.mpr (by linarith only [hG_pos]))
        linarith only [h128, h128_exp]
      have hradx_ge1 : (1 : ℝ) ≤ (rad x : ℝ) := by exact_mod_cast rad_pos x
      calc Real.log (c : ℝ)
          ≤ ((Real.log (1 / (1 / 2 : ℝ) + 2) + 2) ^ (3 : ℕ) / (1 / 2 : ℝ)) * Real.exp (3000 * G) := harch
        _ ≤ Real.exp (200 * G) * Real.exp (3000 * G) := mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le
        _ = Real.exp (3200 * G) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ (rad x : ℝ) * Real.exp (3200 * G) := by nlinarith only [hradx_ge1, Real.exp_pos (3200 * G)]
    · -- Symmetric regime (`c^(1/2) < x` ⇒ `2 ≤ x` and `log c < 2 * log x`!):
      push Not at hsmall
      have hx2 : 2 ≤ x := by
        by_contra hlt; push Not at hlt
        have hx1 : x = 1 := by omega
        rw [hx1, Nat.cast_one] at hsmall
        have hc1 : (1 : ℝ) ≤ (c : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ c)) (by norm_num)
        linarith only [hsmall, hc1]
      have hlogc_le_2logx : Real.log (c : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < c)) _) hsmall.le
        rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < c))] at h1
        linarith only [h1]
      have hxc : x.Coprime c := by rw [← hxyc]; exact Nat.coprime_self_add_right.mpr hxy
      have hyc : y.Coprime c := coprime_b_c_of_add hxy hxyc
      have hval_yc : (∏ p ∈ (y * c).primeFactors, ((y * c).factorization p : ℝ)) ≤
          (rad (x * y * c) : ℝ) ^ A := by
        rw [hmul_eq]; exact hval_sub (Nat.mul_pos hy (by omega))
          (by rw [← hmul_eq]; exact ⟨x, by ring⟩)
      have hpad := pasten_shimura_padic_term_bound hx2 hy (by omega : 1 ≤ c) hxy hxc hyc
        (Or.inl (by omega)) hA1 hval_yc
      rw [hmul_eq] at hpad
      have hmax_eq : max (y : ℝ) (c : ℝ) = (c : ℝ) := max_eq_right (by exact_mod_cast (show y ≤ c by omega))
      rw [hmax_eq] at hpad
      exact habsorb_rad hx hradx_le (by linarith only [hlogc_le_2logx, hpad])
  have hbound_a : Real.log (c : ℝ) ≤ (rad a : ℝ) * Real.exp (3200 * G) :=
    hbound_xy ha hb hcop habc rfl
  have hbound_b : Real.log (c : ℝ) ≤ (rad b : ℝ) * Real.exp (3200 * G) :=
    hbound_xy hb ha hcop.symm (by omega) (by ring)
  -- Take minimum of `rad a`, `rad b`, `rad c`!
  have hmin_cases : min (rad a) (min (rad b) (rad c)) = rad a ∨
      min (rad a) (min (rad b) (rad c)) = rad b ∨
      min (rad a) (min (rad b) (rad c)) = rad c := by
    rcases le_total (rad b) (rad c) with hbc_le | hcb_le
    · rw [min_eq_left hbc_le]
      rcases le_total (rad a) (rad b) with hab_le | hba_le
      · left; exact min_eq_left hab_le
      · right; left; exact min_eq_right hba_le
    · rw [min_eq_right hcb_le]
      rcases le_total (rad a) (rad c) with hac_le | hca_le
      · left; exact min_eq_left hac_le
      · right; right; exact min_eq_right hca_le
  rcases hmin_cases with hma | hmb | hmc
  · rw [hma]; exact hbound_a
  · rw [hmb]; exact hbound_b
  · rw [hmc]; exact hbound_c

end SymmetricPadicPasten

end AbcResearch
