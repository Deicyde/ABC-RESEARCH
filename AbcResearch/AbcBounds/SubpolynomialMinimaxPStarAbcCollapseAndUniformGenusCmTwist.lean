import AbcResearch.AbcBounds.SubpolynomialMinimaxPStarAbcAndCompositeRadicalShearedEngine

/-!
# 모듈 111: 부다항식 최소최대 $P^*_{>T}$ `abc` 붕괴 정리 및 전 종수 CM 비틀림 곡선 부다항식 최대 소인수 상계

모듈 109(`SubpolynomialMinimaxPStarAbcAndCompositeRadicalShearedEngine`)의
묶음 $p$-진 Baker 보조정리(`bundled_padic_single_prime_bound`)와
묶음 다중-스케일 전단 행렬식 소멸 엔진(`bundled_multiscale_sheared_prime_kill`)을
모듈 62(`unconditional_global_sharp_subpolynomial_abc`),
모듈 93(`minimax_valuation_spectrum_archimedean_abc`),
모듈 95(`minimax_symmetric_maxHighValPrime_abc`)와 완전히 결합하여
다음 세 가지 주 정리를 **무조건적으로** (`sorry`, `admit`, 커스텀 `axiom` 0개) 증명한다:

1. **주 정리 111.1 (`unconditional_subpolynomial_Pstar_minimax_abc`)**:
   절대 상수 $C_P > 0$가 존재하여, 모든 서로소 $a + b = c$ ($1 \le a, b$)와 모든 임계치 $T \ge 1$에서
   ($R = \operatorname{rad}(abc)$, $k = |S_{>T}(abc)|$, $P^* = \min(P^+_{>T}(a), P^+_{>T}(b), P^+_{>T}(c))$)
   $$\log c \;\le\; \exp\!\left(C_P \cdot \frac{\log(P^* + 2) \cdot (\log(k + 3) + \log_3(P^* + 2))^3}{\log_2(P^* + 2)}\right)
     \cdot T^2 (\log(T + 2) + 2)^6 \cdot \exp\!\bigl(3000 (k + 1)(\log(k + 2) + \log(\log R + 2))\bigr).$$
   모듈 95의 **선형** 앞인자 $P^*$를 **부다항식** $(P^*)^{o(1)}$로 지수적으로 붕괴시킨다!

2. **따름정리 111.2 (`unconditional_polylog_abc_of_superpolylog_Pstar`)**:
   $P^*_{>T}(a, b, c) \le \exp\!\left(\frac{\log_2(P^* + 2) \cdot \log(\log R + 2)}{(\log(k + 3) + \log_3(P^* + 2))^3}\right)$인
   초-다항로그 소인수 영역에서도 여전히 순수 다항로그 상계를 유지한다.

3. **주 정리 111.3 (`unconditional_uniform_genus_cmTwist_subpoly_largestPrime`)**:
   임의의 종수 $p \ge 1$, 임의의 $d \ge 1$, 임의의 $S_0 \ge 1$에 대해 CM 비틀림 곡선
   $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 모든 $S_0$-단위 유리점 $(u, t)$ ($t > 0$)에서,
   모듈 95의 선형 최대 소인수 인자 $P^+(S_0)$를 **부다항식** $(P^+(S_0))^{o(1)}$로 지수적으로 압축한다!
-/

namespace AbcResearch

open Nat Finset
open scoped Classical

section SubpolynomialMinimaxPStarCollapse

/-- **자체 부트스트랩 보조정리**: $H_0 \ge e^8$, $H > H_0$, $A \ge 0$이고
    $A (\log(H_0 + 2) + 2)^3 \le H_0$이면 $A (\log(H + 2) + 2)^3 < H$이다. -/
private lemma self_bootstrap_log_cube_lt {A H₀ H : ℝ}
    (hA_nn : 0 ≤ A) (hH₀_big : Real.exp 8 ≤ H₀) (hH_gt : H₀ < H)
    (hbase : A * (Real.log (H₀ + 2) + 2) ^ (3 : ℕ) ≤ H₀) :
    A * (Real.log (H + 2) + 2) ^ (3 : ℕ) < H := by
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le (Real.exp_pos 8) hH₀_big
  have hH_pos : 0 < H := lt_trans hH₀_pos hH_gt
  set u : ℝ := H / H₀
  have hu_gt1 : 1 < u := (one_lt_div hH₀_pos).mpr hH_gt
  have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt1
  set v : ℝ := u ^ ((1 : ℝ) / 3)
  have hv_gt1 : 1 < v := Real.one_lt_rpow hu_gt1 (by norm_num)
  have hv_pos : 0 < v := lt_trans zero_lt_one hv_gt1
  have hv3 : v ^ (3 : ℕ) = u := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num
  set L₀ : ℝ := Real.log (H₀ + 2) + 2
  have hL₀_ge10 : (10 : ℝ) ≤ L₀ := by
    have h1 : Real.exp 8 ≤ H₀ + 2 := by linarith only [hH₀_big]
    have h2 := Real.log_le_log (Real.exp_pos 8) h1
    rw [Real.log_exp] at h2
    dsimp only [L₀]; linarith only [h2]
  have hlogH_le : Real.log (H + 2) + 2 ≤ Real.log u + L₀ := by
    have hprod : H + 2 ≤ u * (H₀ + 2) := by
      have huH : u * H₀ = H := div_mul_cancel₀ H hH₀_pos.ne'
      nlinarith only [huH, hu_gt1]
    have h1 := Real.log_le_log (by linarith only [hH_pos]) hprod
    rw [Real.log_mul hu_pos.ne' (by linarith only [hH₀_pos])] at h1
    dsimp only [L₀]; linarith only [h1]
  have hlogu_le : Real.log u ≤ 3 * (v - 1) := by
    have h1 : Real.log u = 3 * Real.log v := by
      rw [← hv3, Real.log_pow]; push_cast; rfl
    have h2 : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv_pos
    linarith only [h1, h2]
  have hlogH_lt : Real.log (H + 2) + 2 < L₀ * v := by
    have hstrict : 3 * (v - 1) + L₀ < L₀ * v := by nlinarith only [hL₀_ge10, hv_gt1]
    linarith only [hlogH_le, hlogu_le, hstrict]
  have hlogH_nn : 0 ≤ Real.log (H + 2) + 2 := by
    have : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_pos])
    linarith only [this]
  have hcube : (Real.log (H + 2) + 2) ^ (3 : ℕ) < L₀ ^ (3 : ℕ) * u := by
    have h1 := pow_lt_pow_left₀ hlogH_lt hlogH_nn (by norm_num : 3 ≠ 0)
    rw [mul_pow, hv3] at h1; exact h1
  by_cases hA0 : A = 0
  · subst hA0; simp [hH_pos]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    calc A * (Real.log (H + 2) + 2) ^ (3 : ℕ)
        < A * (L₀ ^ (3 : ℕ) * u) := mul_lt_mul_of_pos_left hcube hA_pos
      _ = (A * L₀ ^ (3 : ℕ)) * u := by ring
      _ ≤ H₀ * u := mul_le_mul_of_nonneg_right hbase hu_pos.le
      _ = H := mul_div_cancel₀ H hH₀_pos.ne'

/-- 기초 지수 하계: 모든 $x \ge 0$에서 $x^3 / 6 \le e^x$ (`Real.sum_le_exp_of_nonneg`). -/
private lemma cube_div_six_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ (3 : ℕ) / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h
  have hx2 : 0 ≤ x ^ (2 : ℕ) / 2 := by positivity
  linarith only [h, hx, hx2]

private lemma log2R_gt_one_sharp (x : ℝ) : 1 < log2R x := by
  dsimp only [log2R]
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 (le_max_left 3 (Real.log x)))
  rwa [Real.log_exp] at h2

private lemma log3R_gt_one_sharp (x : ℝ) : 1 < log3R x := by
  dsimp only [log3R]
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 (le_max_left 3 (log2R x)))
  rwa [Real.log_exp] at h2

/-- 기초 로그-4제곱근 상계: 모든 $x \ge 1$에서 $(\log x)^3 \le 64 \cdot x^{3 / 4}$. -/
private lemma log_cube_le_64_rpow {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ (3 : ℕ) ≤ 64 * x ^ ((3 : ℝ) / 4) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set t : ℝ := x ^ ((1 : ℝ) / 4)
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow hx (by norm_num)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hlogx : Real.log x = 4 * Real.log t := by
    dsimp only [t]; rw [Real.log_rpow hx_pos]; ring
  have hlogt : Real.log t ≤ t := by
    have := Real.log_le_sub_one_of_pos ht_pos; linarith only [this]
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : (Real.log x) ^ (3 : ℕ) ≤ (4 * t) ^ (3 : ℕ) :=
    pow_le_pow_left₀ hlogx_nn (by linarith only [hlogx, hlogt]) 3
  have ht3 : t ^ (3 : ℕ) = x ^ ((3 : ℝ) / 4) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    norm_num
  rw [mul_pow, ht3] at h1
  norm_num at h1 ⊢
  exact h1

/-- 큰 $P$ ($\log_2(P + 2) \ge 10^{15}$)와 $\varepsilon \ge 1 / \log_2(P + 2)$에서의 핵심 지수 지배력 묶음. -/
private lemma large_P_exp_dominance {P : ℕ} {ε : ℝ}
    (hL2P : (10 : ℝ) ^ 15 ≤ log2R ((P : ℝ) + 2))
    (hε_ge : 1 / log2R ((P : ℝ) + 2) ≤ ε) :
    2 ≤ P ∧
    Real.exp (log2R ((P : ℝ) + 2)) / 2 ≤ Real.log (P : ℝ) ∧
    Real.log (P : ℝ) ≤ Real.exp (log2R ((P : ℝ) + 2)) ∧
    (Real.log (P : ℝ)) ^ (10 : ℕ) ≤ (P : ℝ) ^ (ε / 20) ∧
    (8 : ℝ) ≤ (P : ℝ) ^ (ε ^ 2 / 2) ∧
    (1 : ℝ) ≤ ε ^ 2 * Real.log (P : ℝ) := by
  set L2 : ℝ := log2R ((P : ℝ) + 2)
  have hL2_pos : 0 < L2 := by linarith only [hL2P]
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_ge
  have hL1P_ge3 : 3 ≤ Real.log ((P : ℝ) + 2) := by
    by_contra hlt; push Not at hlt
    have h1 : L2 = Real.log 3 := by dsimp only [L2, log2R]; rw [max_eq_left hlt.le]
    have h2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    linarith only [hL2P, h1, h2]
  have hL1P_eq : Real.log ((P : ℝ) + 2) = Real.exp L2 := by
    have h1 : L2 = Real.log (Real.log ((P : ℝ) + 2)) := by
      dsimp only [L2, log2R]; rw [max_eq_right hL1P_ge3]
    rw [h1, Real.exp_log (by linarith only [hL1P_ge3])]
  have hexpL2_ge : L2 ^ (3 : ℕ) / 6 ≤ Real.exp L2 := cube_div_six_le_exp hL2_pos.le
  have hP_ge2 : 2 ≤ P := by
    have h1 : Real.exp 3 ≤ (P : ℝ) + 2 := by
      have := Real.exp_le_exp.mpr hL1P_ge3
      rwa [Real.exp_log (by positivity)] at this
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h3 := pow_le_pow_left₀ (by norm_num) h2 3
      rw [← Real.exp_natCast_mul] at h3; norm_num at h3 ⊢; exact h3
    have hP4 : (4 : ℝ) ≤ (P : ℝ) := by linarith only [h1, he3]
    exact_mod_cast (by linarith only [hP4] : (2 : ℝ) ≤ (P : ℝ))
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlogP_le : Real.log (P : ℝ) ≤ Real.exp L2 := by
    rw [← hL1P_eq]; exact Real.log_le_log hP_pos (by linarith)
  have hlogP_ge : Real.exp L2 / 2 ≤ Real.log (P : ℝ) := by
    have hP2 : (P : ℝ) + 2 ≤ 2 * (P : ℝ) := by
      have : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge2
      linarith only [this]
    have h1 := Real.log_le_log (by positivity) hP2
    rw [Real.log_mul (by norm_num) hP_pos.ne', hL1P_eq] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hexp_big : (2 : ℝ) ≤ Real.exp L2 := by
      have hL2_sq : (10 : ℝ) ^ 30 ≤ L2 ^ (2 : ℕ) := by nlinarith only [hL2P]
      have hL2_cb : (10 : ℝ) ^ 45 ≤ L2 ^ (3 : ℕ) := by
        rw [show L2 ^ (3 : ℕ) = L2 ^ (2 : ℕ) * L2 by ring]; nlinarith only [hL2_sq, hL2P]
      linarith only [hexpL2_ge, hL2_cb]
    linarith only [h1, hlog2, hexp_big]
  have hlogP_pos : 0 < Real.log (P : ℝ) := by
    have := Real.exp_pos L2; linarith only [hlogP_ge, this]
  have hL2_sq_le_exp : 1000 * L2 ^ (2 : ℕ) ≤ Real.exp L2 := by
    have hL2_sq_nn : 0 ≤ L2 ^ (2 : ℕ) := sq_nonneg L2
    have h1 : 6000 * L2 ^ (2 : ℕ) ≤ L2 ^ (3 : ℕ) := by
      rw [show L2 ^ (3 : ℕ) = L2 ^ (2 : ℕ) * L2 by ring]
      nlinarith only [hL2P, hL2_sq_nn]
    linarith only [hexpL2_ge, h1]
  have hpow10 : (Real.log (P : ℝ)) ^ (10 : ℕ) ≤ (P : ℝ) ^ (ε / 20) := by
    rw [← Real.log_le_log_iff (pow_pos hlogP_pos 10) (Real.rpow_pos_of_pos hP_pos _),
        Real.log_pow, Real.log_rpow hP_pos]
    push_cast
    have hloglog : Real.log (Real.log (P : ℝ)) ≤ L2 := by
      have := Real.log_le_log hlogP_pos hlogP_le
      rwa [Real.log_exp] at this
    have hrhs : Real.exp L2 / (40 * L2) ≤ (ε / 20) * Real.log (P : ℝ) := by
      have h1 : (1 / (20 * L2)) * (Real.exp L2 / 2) ≤ (ε / 20) * Real.log (P : ℝ) :=
        mul_le_mul (by
          have := div_le_div_of_nonneg_right hε_ge (by norm_num : (0 : ℝ) ≤ 20)
          rwa [div_div, mul_comm L2 20] at this) hlogP_ge (by positivity) (by positivity)
      have hrew : (1 / (20 * L2)) * (Real.exp L2 / 2) = Real.exp L2 / (40 * L2) := by
        field_simp [hL2_pos.ne']; ring
      linarith only [h1, hrew]
    have h10 : 10 * L2 ≤ Real.exp L2 / (40 * L2) := by
      rw [le_div_iff₀ (by positivity)]
      have : 10 * L2 * (40 * L2) = 400 * L2 ^ (2 : ℕ) := by ring
      linarith only [hL2_sq_le_exp, this, sq_nonneg L2]
    linarith only [hloglog, h10, hrhs]
  have heps2_logP : (10 : ℝ) ≤ ε ^ 2 * Real.log (P : ℝ) := by
    have hε2_ge : (1 / L2) ^ (2 : ℕ) ≤ ε ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hε_ge 2
    have h1 : (1 / L2) ^ (2 : ℕ) * (Real.exp L2 / 2) ≤ ε ^ 2 * Real.log (P : ℝ) :=
      mul_le_mul hε2_ge hlogP_ge (by positivity) (by positivity)
    have hrew : (1 / L2) ^ (2 : ℕ) * (Real.exp L2 / 2) = Real.exp L2 / (2 * L2 ^ (2 : ℕ)) := by
      field_simp [hL2_pos.ne']
    have h10 : (10 : ℝ) ≤ Real.exp L2 / (2 * L2 ^ (2 : ℕ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hL2_sq_le_exp, sq_nonneg L2]
    linarith only [h1, hrew, h10]
  have hP_eps2 : (8 : ℝ) ≤ (P : ℝ) ^ (ε ^ 2 / 2) := by
    rw [← Real.log_le_log_iff (by norm_num : (0 : ℝ) < 8) (Real.rpow_pos_of_pos hP_pos _),
        Real.log_rpow hP_pos]
    have hlog8 : Real.log (8 : ℝ) ≤ 3 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, Real.log_pow]; push_cast
      have := Real.log_two_lt_d9; linarith
    linarith only [hlog8, heps2_logP]
  exact ⟨hP_ge2, hlogP_ge, hlogP_le, hpow10, hP_eps2, by linarith only [heps2_logP]⟩

set_option maxHeartbeats 1600000 in
/-- 보조정리 (`subcase3b_four_goals`): Subcase 3b의 4개 매개변수 부등식을 한 번에 검증하여
    중복 증명과 `let`-DAG 전개를 원천 제거한다. -/
private lemma subcase3b_four_goals
    {R k P T : ℕ} {H γ : ℝ}
    (hT : 1 ≤ T) (hk_ge1 : 1 ≤ k) (hP_ge2 : 2 ≤ P)
    (hL1R_pos : (1 / 2 : ℝ) < Real.log (R : ℝ))
    (hL2P_ge15 : (10 : ℝ) ^ 15 ≤ log2R ((P : ℝ) + 2))
    (hε_big : (10 : ℝ) ^ 8 * ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2)) ≤ 1 / 10)
    (hlogP_ge : Real.exp (log2R ((P : ℝ) + 2)) / 2 ≤ Real.log (P : ℝ))
    (hlogP10_le : (Real.log (P : ℝ)) ^ (10 : ℕ) ≤
      (P : ℝ) ^ (((10 : ℝ) ^ 8 * ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2))) / 20))
    (heps2_logP : (1 : ℝ) ≤
      ((10 : ℝ) ^ 8 * ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2))) ^ 2 * Real.log (P : ℝ))
    (hγ_ge : 5 / (8 * (k : ℝ)) ≤ γ)
    (hH_gt_H₀ :
      let ε : ℝ := (10 : ℝ) ^ 8 * ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2))
      let LT : ℝ := Real.log ((T : ℝ) + 2) + 2
      let M_k : ℝ := ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2))
      (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) < H) :
    let ε : ℝ := (10 : ℝ) ^ 8 * ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2))
    let δ : ℝ := (ε / 5) * γ
    let M_bud : ℝ := (ε * γ) / 200
    let η : ℝ := ε / 80
    let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
    let K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
    let m_blk : ℕ := 128 * K_step
    let r : ℕ := k_sc * m_blk
    let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
    let N_buck : ℕ := 2 ^ k_sc * m_blk
    let M_fejer : ℕ := 32 * N_buck ^ 2
    let C_eX : ℝ := 8 * (K_step : ℝ) * Real.log (P : ℝ) / γ
    let B_const : ℕ := ⌈1600 * Real.log (R : ℝ) / (ε ^ 2 * Real.log (P : ℝ))⌉₊ + 2
    let A_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
    let W_fejer : ℝ := 10 + ε * Real.log (P : ℝ) + (k : ℝ) * Real.log (B_const : ℝ)
    let N_fib : ℕ := ⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ + 100
    let U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k⌉₊ + 2
    (C_NK * 4 / (ε * Real.log (P : ℝ)) ≤ ε / 200) ∧
    ((2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * H) ∧
    (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (P : ℝ) / γ ≤ H) ∧
    (max (8 * (T : ℝ) * Real.log (R : ℝ))
        ((2 * (M_fejer : ℝ) + 4 / δ + 1) * (U_cnt : ℝ) * (k : ℝ) * Real.log (R : ℝ)) +
      ((U_cnt : ℝ) * (8 * (k : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (P : ℝ))) +
        4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud < H) := by
  intro ε δ M_bud η k_sc K_step m_blk r C_NK N_buck M_fejer C_eX B_const A_fejer W_fejer N_fib U_cnt
  set L1R : ℝ := Real.log (R : ℝ)
  set L2R_plus : ℝ := Real.log (L1R + 2)
  set M_k : ℝ := ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2R_plus)
  set L2P : ℝ := log2R ((P : ℝ) + 2)
  set L3P : ℝ := log3R ((P : ℝ) + 2)
  set D_kP : ℝ := Real.log ((k : ℝ) + 3) + L3P
  set LT : ℝ := Real.log ((T : ℝ) + 2) + 2
  set H₀ : ℝ := (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k)
  change ε ≤ 1 / 10 at hε_big
  change (Real.log (P : ℝ)) ^ (10 : ℕ) ≤ (P : ℝ) ^ (ε / 20) at hlogP10_le
  change (1 : ℝ) ≤ ε ^ 2 * Real.log (P : ℝ) at heps2_logP
  change H₀ < H at hH_gt_H₀
  have hP_ge1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hP_ge2)
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hLT_ge2 : (2 : ℝ) ≤ LT := by
    have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
    dsimp only [LT]; linarith only [this]
  have hL2R_gt : (1 / 2 : ℝ) < L2R_plus := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1R_pos] : (2 : ℝ) ≤ L1R + 2)
    linarith [Real.log_two_gt_d9]
  have hlk2_gt : (1 / 2 : ℝ) < Real.log ((k : ℝ) + 2) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
    linarith [Real.log_two_gt_d9]
  have hlk3_gt : (1 : ℝ) ≤ Real.log ((k : ℝ) + 3) := by
    have h3 : Real.exp 1 ≤ (k : ℝ) + 3 := by linarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) k]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hM_ge1 : (1 : ℝ) ≤ M_k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
  have hL3P_eq : L3P = Real.log L2P := by
    dsimp only [L3P, log3R]; rw [max_eq_right (by linarith only [hL2P_ge15] : 3 ≤ L2P)]
  have hL3P_ge30 : (30 : ℝ) ≤ L3P := by
    rw [hL3P_eq]
    have h1 : Real.exp 30 ≤ (10 : ℝ) ^ 15 := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h30 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 30
      rw [← Real.exp_natCast_mul] at h30; push_cast at h30; norm_num at h30 ⊢; linarith only [h30]
    have h2 := Real.log_le_log (Real.exp_pos 30) (le_trans h1 hL2P_ge15)
    rwa [Real.log_exp] at h2
  have hD_ge30 : (30 : ℝ) ≤ D_kP := by dsimp only [D_kP]; linarith only [hlk3_gt, hL3P_ge30]
  have hε_pos : 0 < ε := by
    change 0 < (10 : ℝ) ^ 8 * (D_kP ^ (3 : ℕ) / L2P)
    have hL2_p : 0 < L2P := by linarith only [hL2P_ge15]
    have hD_p : 0 < D_kP := by linarith only [hD_ge30]
    positivity
  have hε_ge_invL2 : 1 / L2P ≤ ε := by
    change 1 / L2P ≤ (10 : ℝ) ^ 8 * (D_kP ^ (3 : ℕ) / L2P)
    have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ 8 * D_kP ^ (3 : ℕ) := by
      have : (1 : ℝ) ≤ D_kP ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hD_ge30])
      linarith only [this]
    have := div_le_div_of_nonneg_right h1 (by linarith only [hL2P_ge15] : 0 ≤ L2P)
    linarith only [this, show (10 : ℝ) ^ 8 * D_kP ^ (3 : ℕ) / L2P = (10 : ℝ) ^ 8 * (D_kP ^ (3 : ℕ) / L2P) by ring]
  have hL2P_ge_D3 : (10 : ℝ) ^ 9 * D_kP ^ (3 : ℕ) ≤ L2P := by
    have h1 := (div_le_iff₀ (by linarith only [hL2P_ge15] : 0 < L2P)).mp
      (show (10 : ℝ) ^ 8 * D_kP ^ (3 : ℕ) / L2P ≤ 1 / 10 by
        have hrew : (10 : ℝ) ^ 8 * D_kP ^ (3 : ℕ) / L2P = ε := by dsimp only [ε]; ring
        linarith only [hε_big, hrew])
    linarith only [h1]
  have hinv_eps_le : 1 / ε ≤ L2P := by
    rw [div_le_iff₀ hε_pos]
    have h1 := mul_le_mul_of_nonneg_right hε_ge_invL2 (by linarith only [hL2P_ge15] : 0 ≤ L2P)
    rw [one_div_mul_cancel (by linarith only [hL2P_ge15] : L2P ≠ 0)] at h1; linarith only [h1]
  have hL2P_le_logP : L2P ≤ Real.log (P : ℝ) := by
    have hc := cube_div_six_le_exp (by linarith only [hL2P_ge15])
    have hsq : (10 : ℝ) ^ 30 ≤ L2P ^ (2 : ℕ) := by nlinarith only [hL2P_ge15]
    have hcb : 12 * L2P ≤ L2P ^ (3 : ℕ) := by
      rw [show L2P ^ (3 : ℕ) = L2P ^ (2 : ℕ) * L2P by ring]; nlinarith only [hsq, hL2P_ge15]
    linarith only [hlogP_ge, hc, hcb]
  have hlogP_ge2 : (2 : ℝ) ≤ Real.log (P : ℝ) := by linarith only [hL2P_le_logP, hL2P_ge15]
  have hP20_ge_logP : Real.log (P : ℝ) ≤ (P : ℝ) ^ (ε / 20) := by
    have h1 : Real.log (P : ℝ) ≤ (Real.log (P : ℝ)) ^ (10 : ℕ) := by
      have := pow_le_pow_right₀ (show (1 : ℝ) ≤ Real.log (P : ℝ) by linarith only [hlogP_ge2]) (by norm_num : 1 ≤ 10)
      simpa only [pow_one] using this
    exact le_trans h1 hlogP10_le
  have hP20_ge2 : (2 : ℝ) ≤ (P : ℝ) ^ (ε / 20) := le_trans hlogP_ge2 hP20_ge_logP
  have hγ_pos : 0 < γ := by
    have hk_p : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
    have : 0 < 5 / (8 * (k : ℝ)) := by positivity
    linarith only [hγ_ge, this]
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hMbud_pos : 0 < M_bud := by dsimp only [M_bud]; positivity
  have hinv_γ_le : 1 / γ ≤ 2 * (k : ℝ) := by
    have hk_p : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
    rw [div_le_iff₀ hγ_pos]
    have := mul_le_mul_of_nonneg_left hγ_ge (show 0 ≤ 2 * (k : ℝ) by positivity)
    have hrew : 2 * (k : ℝ) * (5 / (8 * (k : ℝ))) = 5 / 4 := by field_simp [hk_p.ne']; norm_num
    linarith only [this, hrew]
  have hinv_Mbud : 1 / M_bud ≤ 400 * (k : ℝ) * L2P := by
    have h1 : 1 / M_bud = 200 * (1 / ε) * (1 / γ) := by dsimp only [M_bud]; field_simp [hε_pos.ne', hγ_pos.ne']
    rw [h1]
    have h2 := mul_le_mul hinv_eps_le hinv_γ_le (by positivity) (by linarith only [hL2P_ge15])
    linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 200)]
  have hk_le_expM : (k : ℝ) ≤ Real.exp M_k := by
    have h1 : Real.log ((k : ℝ) + 2) ≤ M_k := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
    have h2 := Real.exp_le_exp.mpr h1; rw [Real.exp_log (by positivity)] at h2; linarith only [h2]
  have hlogR_le_expM : L1R + 2 ≤ Real.exp M_k := by
    have h1 : L2R_plus ≤ M_k := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
    have h2 := Real.exp_le_exp.mpr h1; rwa [Real.exp_log (by linarith only [hL1R_pos])] at h2
  have h1_le_TL : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
    have h1 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := one_le_pow₀ hT_r1
    have h2 : (1 : ℝ) ≤ LT ^ (6 : ℕ) := one_le_pow₀ (by linarith only [hLT_ge2])
    nlinarith only [h1, h2]
  -- Shared bounds on `k_sc, K_step, r, C_NK`:
  have hk_sc_le : (k_sc : ℝ) ≤ 2 * D_kP := by
    have hδ_ge : ε / (8 * (k : ℝ)) ≤ δ := by
      have hk_p : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
      have h1 : (ε / 5) * (5 / (8 * (k : ℝ))) ≤ (ε / 5) * γ := mul_le_mul_of_nonneg_left hγ_ge (by positivity)
      have hrew : (ε / 5) * (5 / (8 * (k : ℝ))) = ε / (8 * (k : ℝ)) := by field_simp [hk_p.ne']
      dsimp only [δ]; linarith only [h1, hrew]
    have h256_le : 256 / δ ≤ (k : ℝ) * L2P := by
      have h1 : 256 / δ ≤ 256 / (ε / (8 * (k : ℝ))) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hδ_ge
      have hrew : 256 / (ε / (8 * (k : ℝ))) = 2048 * (k : ℝ) / ε := by
        have hk_p : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
        field_simp [hε_pos.ne', hk_p.ne']; ring
      have h2 : 2048 / ε ≤ L2P := by
        have hD3 : (2048 : ℝ) ≤ (10 : ℝ) ^ 8 * D_kP ^ (3 : ℕ) := by
          have : (1 : ℝ) ≤ D_kP ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hD_ge30]); linarith only [this]
        rw [div_le_iff₀ hε_pos]
        have hε_eq : ε = (10 : ℝ) ^ 8 * (D_kP ^ (3 : ℕ) / L2P) := rfl
        have hsimp : (10 : ℝ) ^ 8 * (D_kP ^ (3 : ℕ) / L2P) * L2P = (10 : ℝ) ^ 8 * D_kP ^ (3 : ℕ) := by
          field_simp [(by linarith only [hL2P_ge15] : L2P ≠ 0)]
        rw [hε_eq]; linarith only [hD3, hsimp]
      have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)
      linarith only [h1, hrew, h3, show 2048 * (k : ℝ) / ε = (k : ℝ) * (2048 / ε) by ring]
    have hceil_lt : (⌈256 / δ⌉₊ + 1 : ℝ) ≤ ((k : ℝ) + 3) * L2P := by
      have h1 : (⌈256 / δ⌉₊ : ℝ) ≤ 256 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      nlinarith only [h1, h256_le, hL2P_ge15]
    have hpow2 : ((k : ℝ) + 3) * L2P ≤ (2 : ℝ) ^ (⌊2 * D_kP⌋₊) := by
      rw [← Real.log_le_log_iff (by positivity) (pow_pos (by norm_num) _), Real.log_pow,
          Real.log_mul (by positivity) (by linarith only [hL2P_ge15] : L2P ≠ 0)]
      have hfl : 2 * D_kP - 1 ≤ (⌊2 * D_kP⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (2 * D_kP); linarith only [this]
      have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [← hL3P_eq]; dsimp only [D_kP] at hfl hD_ge30 ⊢; nlinarith only [hfl, hlog2, hD_ge30]
    have hnat_le : ⌈256 / δ⌉₊ + 1 ≤ 2 ^ ⌊2 * D_kP⌋₊ := by exact_mod_cast le_trans hceil_lt hpow2
    have hclog_le : Nat.clog 2 (⌈256 / δ⌉₊ + 1) ≤ ⌊2 * D_kP⌋₊ :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr hnat_le
    have hfl_le : (⌊2 * D_kP⌋₊ : ℝ) ≤ 2 * D_kP := Nat.floor_le (by linarith only [hD_ge30])
    have hk_le_fl : k_sc ≤ max 1 ⌊2 * D_kP⌋₊ := max_le_max le_rfl hclog_le
    have h1_le_fl : 1 ≤ ⌊2 * D_kP⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ 2 * D_kP by push_cast; linarith only [hD_ge30])
    rw [max_eq_right h1_le_fl] at hk_le_fl
    exact le_trans (by exact_mod_cast hk_le_fl) hfl_le
  have hK_le : (K_step : ℝ) ≤ 81 * D_kP / ε := by
    have h1 : (K_step : ℝ) ≤ 40 * (k_sc : ℝ) / ε + 1 := by
      dsimp only [K_step]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 40 * (k_sc : ℝ) / ε ≤ 80 * D_kP / ε := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_sc_le (by norm_num : (0 : ℝ) ≤ 40)) hε_pos.le
      linarith only [this, show 40 * (2 * D_kP) / ε = 80 * D_kP / ε by ring]
    have h3 : (1 : ℝ) ≤ D_kP / ε := by rw [one_le_div hε_pos]; linarith only [hD_ge30, hε_big]
    have hadd : 80 * D_kP / ε + D_kP / ε = 81 * D_kP / ε := by ring
    linarith only [h1, h2, h3, hadd]
  have hr_le : (r : ℝ) ≤ 21000 * D_kP ^ (2 : ℕ) / ε := by
    have h1 : (r : ℝ) = (k_sc : ℝ) * (128 * (K_step : ℝ)) := by dsimp only [r, m_blk]; push_cast; ring
    rw [h1]
    have h2 : (k_sc : ℝ) * (128 * (K_step : ℝ)) ≤ (2 * D_kP) * (128 * (81 * D_kP / ε)) :=
      mul_le_mul hk_sc_le (mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 128)) (by positivity) (by positivity)
    have hrew : (2 * D_kP) * (128 * (81 * D_kP / ε)) = 20736 * (D_kP ^ (2 : ℕ) / ε) := by ring
    have hrew2 : 21000 * D_kP ^ (2 : ℕ) / ε = 21000 * (D_kP ^ (2 : ℕ) / ε) := by ring
    have hnn : 0 ≤ D_kP ^ (2 : ℕ) / ε := by positivity
    linarith only [h2, hrew, hrew2, hnn]
  have hK_le_logP : (K_step : ℝ) ≤ Real.log (P : ℝ) := by
    have h1 : 81 * D_kP / ε ≤ 81 * D_kP * L2P := by
      have := mul_le_mul_of_nonneg_left hinv_eps_le (show 0 ≤ 81 * D_kP by linarith only [hD_ge30])
      linarith only [this, show 81 * D_kP * (1 / ε) = 81 * D_kP / ε by ring]
    have h2 : 81 * D_kP * L2P ≤ L2P ^ (2 : ℕ) := by
      have hD : 81 * D_kP ≤ L2P := by
        have hD3 : D_kP ≤ D_kP ^ (3 : ℕ) := by
          have hsq : D_kP ≤ D_kP ^ (2 : ℕ) := by nlinarith only [hD_ge30]
          rw [show D_kP ^ (3 : ℕ) = D_kP ^ (2 : ℕ) * D_kP by ring]; nlinarith only [hsq, hD_ge30]
        linarith only [hL2P_ge_D3, hD3, hD_ge30]
      nlinarith only [hD, hL2P_ge15]
    have h3 : L2P ^ (2 : ℕ) ≤ Real.exp L2P / 2 := by
      have hc := cube_div_six_le_exp (by linarith only [hL2P_ge15])
      have hcb : 12 * L2P ^ (2 : ℕ) ≤ L2P ^ (3 : ℕ) := by
        rw [show L2P ^ (3 : ℕ) = L2P ^ (2 : ℕ) * L2P by ring]; nlinarith only [hL2P_ge15, sq_nonneg L2P]
      linarith only [hc, hcb]
    linarith only [hK_le, h1, h2, h3, hlogP_ge]
  have hr_le_logP : (r : ℝ) ≤ Real.log (P : ℝ) := by
    have h1 : 21000 * D_kP ^ (2 : ℕ) / ε ≤ 21000 * D_kP ^ (2 : ℕ) * L2P := by
      have := mul_le_mul_of_nonneg_left hinv_eps_le (show 0 ≤ 21000 * D_kP ^ (2 : ℕ) by positivity)
      linarith only [this, show 21000 * D_kP ^ (2 : ℕ) * (1 / ε) = 21000 * D_kP ^ (2 : ℕ) / ε by ring]
    have h2 : 21000 * D_kP ^ (2 : ℕ) * L2P ≤ L2P ^ (2 : ℕ) := by
      have hD2 : 21000 * D_kP ^ (2 : ℕ) ≤ L2P := by
        have hD3 : D_kP ^ (2 : ℕ) ≤ D_kP ^ (3 : ℕ) := by
          rw [show D_kP ^ (3 : ℕ) = D_kP ^ (2 : ℕ) * D_kP by ring]; nlinarith only [hD_ge30, sq_nonneg D_kP]
        linarith only [hL2P_ge_D3, hD3, sq_nonneg D_kP]
      nlinarith only [hD2, hL2P_ge15]
    have h3 : L2P ^ (2 : ℕ) ≤ Real.exp L2P / 2 := by
      have hc := cube_div_six_le_exp (by linarith only [hL2P_ge15])
      have hcb : 12 * L2P ^ (2 : ℕ) ≤ L2P ^ (3 : ℕ) := by
        rw [show L2P ^ (3 : ℕ) = L2P ^ (2 : ℕ) * L2P by ring]; nlinarith only [hL2P_ge15, sq_nonneg L2P]
      linarith only [hc, hcb]
    linarith only [hr_le, h1, h2, h3, hlogP_ge]
  have hCNK_le_exp : C_NK ≤ Real.exp (L2P / 100) := by
    have hbase_le : 16 * (r : ℝ) / η ≤ Real.exp (3 * D_kP) := by
      have h1 : 16 * (r : ℝ) / η = 1280 * (r : ℝ) / ε := by dsimp only [η]; field_simp [hε_pos.ne']; ring
      have h2 : 1280 * (r : ℝ) / ε ≤ (3 * (10 : ℝ) ^ 7) * D_kP ^ (2 : ℕ) * L2P ^ (2 : ℕ) := by
        have h3 : 1280 * (r : ℝ) / ε ≤ 1280 * (21000 * D_kP ^ (2 : ℕ) / ε) / ε :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by norm_num)) hε_pos.le
        have hrew : 1280 * (21000 * D_kP ^ (2 : ℕ) / ε) / ε = 26880000 * D_kP ^ (2 : ℕ) * (1 / ε) ^ (2 : ℕ) := by
          field_simp [hε_pos.ne']; ring
        have h4 : (1 / ε) ^ (2 : ℕ) ≤ L2P ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hinv_eps_le 2
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 26880000 * D_kP ^ (2 : ℕ) by positivity)
        have hnn : 0 ≤ D_kP ^ (2 : ℕ) * L2P ^ (2 : ℕ) := by positivity
        linarith only [h3, hrew, h5, hnn]
      rw [h1]; refine le_trans h2 ?_
      rw [← Real.log_le_iff_le_exp (by positivity),
          Real.log_mul (by positivity) (pow_pos (by linarith only [hL2P_ge15]) 2).ne',
          Real.log_mul (by norm_num) (pow_pos (by linarith only [hD_ge30]) 2).ne',
          Real.log_pow, Real.log_pow, ← hL3P_eq]
      push_cast
      have hlog3e7 : Real.log (3 * (10 : ℝ) ^ 7) ≤ 18 := by
        have hle : 3 * (10 : ℝ) ^ 7 ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
        have h := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at h; push_cast at h; linarith [Real.log_two_lt_d9]
      have hlogD : Real.log D_kP ≤ D_kP / 5 := by
        have h10 : Real.log (D_kP / 10) ≤ D_kP / 10 - 1 := Real.log_le_sub_one_of_pos (by linarith only [hD_ge30])
        rw [Real.log_div (by linarith only [hD_ge30]) (by norm_num)] at h10
        have hlog10 : Real.log (10 : ℝ) ≤ 3 := by
          have hle : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
          have h := Real.log_le_log (by norm_num : (0 : ℝ) < 10) hle
          rw [Real.log_pow] at h; push_cast at h; linarith [Real.log_two_lt_d9]
        linarith only [h10, hlog10, hD_ge30]
      have hL3_le_D : L3P ≤ D_kP := by dsimp only [D_kP]; linarith only [hlk3_gt]
      linarith only [hlog3e7, hlogD, hL3_le_D, hD_ge30]
    have hpow_le : (16 * (r : ℝ) / η) ^ r ≤ Real.exp (L2P / 200) := by
      calc (16 * (r : ℝ) / η) ^ r
          ≤ (Real.exp (3 * D_kP)) ^ r := pow_le_pow_left₀ (by positivity) hbase_le r
        _ = Real.exp ((r : ℝ) * (3 * D_kP)) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp (L2P / 200) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : (r : ℝ) * (3 * D_kP) ≤ (63000 * D_kP ^ (3 : ℕ)) / ε := by
              have := mul_le_mul_of_nonneg_right hr_le (show 0 ≤ 3 * D_kP by linarith only [hD_ge30])
              linarith only [this, show 21000 * D_kP ^ (2 : ℕ) / ε * (3 * D_kP) = 63000 * D_kP ^ (3 : ℕ) / ε by ring]
            have h2 : (63000 * D_kP ^ (3 : ℕ)) / ε = 63000 / (10 : ℝ) ^ 8 * L2P := by
              have hε_eq : ε = (10 : ℝ) ^ 8 * (D_kP ^ (3 : ℕ) / L2P) := rfl
              rw [hε_eq]; field_simp [(by linarith only [hL2P_ge15] : L2P ≠ 0), (by positivity : D_kP ^ (3 : ℕ) ≠ 0)]
            linarith only [h1, h2, hL2P_ge15]
    have he1 : (1 : ℝ) ≤ Real.exp (L2P / 200) := Real.one_le_exp (by linarith only [hL2P_ge15])
    have h2e : 2 * Real.exp (L2P / 200) ≤ Real.exp (L2P / 100) := by
      have h2_le : (2 : ℝ) ≤ Real.exp (L2P / 200) := by
        have := Real.add_one_le_exp (L2P / 200); linarith only [this, hL2P_ge15]
      have hmul := mul_le_mul_of_nonneg_right h2_le (Real.exp_pos (L2P / 200)).le
      rwa [← Real.exp_add, show L2P / 200 + L2P / 200 = L2P / 100 by ring] at hmul
    dsimp only [C_NK]; linarith only [hpow_le, he1, h2e]
  have hCNK_le_logP : C_NK ≤ Real.log (P : ℝ) := by
    have h1 : Real.exp (L2P / 100) ≤ Real.exp L2P / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp (99 * L2P / 100) := by
        have := Real.add_one_le_exp (99 * L2P / 100); linarith only [this, hL2P_ge15]
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (L2P / 100)).le
      rw [← Real.exp_add, show L2P / 100 + 99 * L2P / 100 = L2P by ring] at hmul; linarith only [hmul]
    linarith only [hCNK_le_exp, h1, hlogP_ge]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Goal 1: `C_NK * 4 / (ε * log P) ≤ ε / 200`
    rw [div_le_iff₀ (by positivity)]
    have h1 : 800 * C_NK ≤ ε ^ 2 * Real.log (P : ℝ) := by
      have hε2 : (1 / L2P) ^ (2 : ℕ) ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hε_ge_invL2 2
      have h2 : (1 / L2P) ^ (2 : ℕ) * (Real.exp L2P / 2) ≤ ε ^ 2 * Real.log (P : ℝ) :=
        mul_le_mul hε2 hlogP_ge (by positivity) (by positivity)
      have h3 : 800 * Real.exp (L2P / 100) ≤ (1 / L2P) ^ (2 : ℕ) * (Real.exp L2P / 2) := by
        have hrew : (1 / L2P) ^ (2 : ℕ) * (Real.exp L2P / 2) = Real.exp L2P / (2 * L2P ^ (2 : ℕ)) := by
          field_simp [(by linarith only [hL2P_ge15] : L2P ≠ 0)]
        rw [hrew, le_div_iff₀ (by positivity)]
        have h1600 : 1600 * L2P ^ (2 : ℕ) ≤ Real.exp (99 * L2P / 100) := by
          have hc := cube_div_six_le_exp (show 0 ≤ 99 * L2P / 100 by linarith only [hL2P_ge15])
          have hsq : 0 ≤ L2P ^ (2 : ℕ) := sq_nonneg L2P
          have hcb : 1600 * L2P ^ (2 : ℕ) ≤ (99 * L2P / 100) ^ (3 : ℕ) / 6 := by
            have hrew' : (99 * L2P / 100) ^ (3 : ℕ) / 6 = (970299 / 6000000) * (L2P ^ (2 : ℕ) * L2P) := by ring
            rw [hrew']; nlinarith only [hL2P_ge15, hsq]
          linarith only [hc, hcb]
        have hmul := mul_le_mul_of_nonneg_left h1600 (Real.exp_pos (L2P / 100)).le
        rw [← Real.exp_add, show L2P / 100 + 99 * L2P / 100 = L2P by ring] at hmul
        linarith only [hmul, show 800 * Real.exp (L2P / 100) * (2 * L2P ^ (2 : ℕ)) = Real.exp (L2P / 100) * (1600 * L2P ^ (2 : ℕ)) by ring]
      linarith only [hCNK_le_exp, h3, h2]
    linarith only [h1, show ε / 200 * (ε * Real.log (P : ℝ)) = ε ^ 2 * Real.log (P : ℝ) / 200 by ring]
  · -- Goal 2: `(2 * C_NK * (r + 2) + 2) * L1R ≤ M_bud * H`
    change (2 * C_NK * ((r : ℝ) + 2) + 2) * L1R ≤ M_bud * H
    rw [← div_le_iff₀' hMbud_pos]
    have hCNK_nn : 0 ≤ C_NK := by dsimp only [C_NK]; positivity
    have h1 : (2 * C_NK * ((r : ℝ) + 2) + 2) * L1R / M_bud ≤
        (6 * (Real.log (P : ℝ)) ^ (2 : ℕ)) * L1R * (400 * (k : ℝ) * L2P) := by
      have hCNK_r : 2 * C_NK * ((r : ℝ) + 2) + 2 ≤ 6 * (Real.log (P : ℝ)) ^ (2 : ℕ) := by
        have h1' : (r : ℝ) + 2 ≤ 2 * Real.log (P : ℝ) := by linarith only [hr_le_logP, hlogP_ge2]
        have h2' : 2 * C_NK * ((r : ℝ) + 2) ≤ 4 * (Real.log (P : ℝ)) ^ (2 : ℕ) := by
          have := mul_le_mul (mul_le_mul_of_nonneg_left hCNK_le_logP (by norm_num : (0 : ℝ) ≤ 2)) h1'
            (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by linarith only [hlogP_pos])
          linarith only [this, show 2 * Real.log (P : ℝ) * (2 * Real.log (P : ℝ)) = 4 * (Real.log (P : ℝ)) ^ (2 : ℕ) by ring]
        have h3' : (2 : ℝ) ≤ 2 * (Real.log (P : ℝ)) ^ (2 : ℕ) := by nlinarith only [hlogP_ge2]
        linarith only [h2', h3']
      rw [div_eq_mul_one_div]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hCNK_r (by linarith only [hL1R_pos])) hinv_Mbud
        (div_nonneg zero_le_one hMbud_pos.le) (by positivity)
    have h2 : (6 * (Real.log (P : ℝ)) ^ (2 : ℕ)) * L1R * (400 * (k : ℝ) * L2P) ≤ H₀ := by
      have hlog3 : (Real.log (P : ℝ)) ^ (2 : ℕ) * L2P ≤ (P : ℝ) ^ (ε / 20) := by
        have h := mul_le_mul_of_nonneg_left hL2P_le_logP (sq_nonneg (Real.log (P : ℝ)))
        have h3 : (Real.log (P : ℝ)) ^ (3 : ℕ) ≤ (Real.log (P : ℝ)) ^ (10 : ℕ) :=
          pow_le_pow_right₀ (by linarith only [hlogP_ge2]) (by norm_num)
        linarith only [h, h3, hlogP10_le, show (Real.log (P : ℝ)) ^ (2 : ℕ) * Real.log (P : ℝ) = (Real.log (P : ℝ)) ^ (3 : ℕ) by ring]
      have hP_le : (P : ℝ) ^ (ε / 20) ≤ (P : ℝ) ^ (20 * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP_ge1) (by linarith only [hε_pos])
      have h2400 : (2400 : ℝ) * L1R * (k : ℝ) ≤ Real.exp (3000 * M_k) := by
        have h24 : (2400 : ℝ) ≤ Real.exp (2998 * M_k) := by
          have := Real.add_one_le_exp (2998 * M_k); linarith only [this, hM_ge1]
        have hmul := mul_le_mul (mul_le_mul h24 (by linarith only [hlogR_le_expM] : L1R ≤ Real.exp M_k) (by linarith only [hL1R_pos]) (Real.exp_pos _).le)
          hk_le_expM (Nat.cast_nonneg k) (by positivity)
        rwa [← Real.exp_add, ← Real.exp_add, show 2998 * M_k + M_k + M_k = 3000 * M_k by ring] at hmul
      calc (6 * (Real.log (P : ℝ)) ^ (2 : ℕ)) * L1R * (400 * (k : ℝ) * L2P)
          = ((Real.log (P : ℝ)) ^ (2 : ℕ) * L2P) * 1 * (2400 * L1R * (k : ℝ)) := by ring
        _ ≤ (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) :=
            mul_le_mul (mul_le_mul (le_trans hlog3 hP_le) h1_le_TL (by norm_num) (by positivity))
              h2400 (by positivity) (by positivity)
    exact le_trans (le_trans h1 h2) hH_gt_H₀.le
  · -- Goal 3: `10^7 * K_step * r / η * log P / γ ≤ H`
    have h1 : 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (P : ℝ) / γ =
        (8 * 10 ^ 8) * (K_step : ℝ) * (r : ℝ) * Real.log (P : ℝ) * (1 / ε) * (1 / γ) := by
      dsimp only [η]; field_simp [hε_pos.ne', hγ_pos.ne']; ring
    rw [h1]
    have h2 : (8 * 10 ^ 8) * (K_step : ℝ) * (r : ℝ) * Real.log (P : ℝ) * (1 / ε) * (1 / γ) ≤ H₀ := by
      have hlog4 : (K_step : ℝ) * (r : ℝ) * Real.log (P : ℝ) * (1 / ε) ≤ (P : ℝ) ^ (ε / 20) := by
        have ha : (K_step : ℝ) * (r : ℝ) * Real.log (P : ℝ) * (1 / ε) ≤ (Real.log (P : ℝ)) ^ (4 : ℕ) := by
          have h1' := mul_le_mul (mul_le_mul hK_le_logP hr_le_logP (Nat.cast_nonneg r) hlogP_pos.le)
            (mul_le_mul_of_nonneg_left (le_trans hinv_eps_le hL2P_le_logP) hlogP_pos.le) (by positivity) (by positivity)
          linarith only [h1', show Real.log (P : ℝ) * Real.log (P : ℝ) * (Real.log (P : ℝ) * Real.log (P : ℝ)) =
            (Real.log (P : ℝ)) ^ (4 : ℕ) by ring]
        have hb : (Real.log (P : ℝ)) ^ (4 : ℕ) ≤ (Real.log (P : ℝ)) ^ (10 : ℕ) :=
          pow_le_pow_right₀ (by linarith only [hlogP_ge2]) (by norm_num)
        exact le_trans ha (le_trans hb hlogP10_le)
      have hP_le : (P : ℝ) ^ (ε / 20) ≤ (P : ℝ) ^ (20 * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP_ge1) (by linarith only [hε_pos])
      have h8e8 : (16 * 10 ^ 8 : ℝ) * (k : ℝ) ≤ Real.exp (3000 * M_k) := by
        have hbig : (16 * 10 ^ 8 : ℝ) ≤ Real.exp (2999 * M_k) := by
          have hc := cube_div_six_le_exp (show 0 ≤ 2999 * M_k by linarith only [hM_ge1])
          have hcb : (2999 : ℝ) ^ (3 : ℕ) ≤ (2999 * M_k) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) (by linarith only [hM_ge1]) 3
          norm_num at hcb ⊢; linarith only [hc, hcb]
        have hmul := mul_le_mul hbig hk_le_expM (Nat.cast_nonneg k) (Real.exp_pos _).le
        rwa [← Real.exp_add, show 2999 * M_k + M_k = 3000 * M_k by ring] at hmul
      calc (8 * 10 ^ 8) * (K_step : ℝ) * (r : ℝ) * Real.log (P : ℝ) * (1 / ε) * (1 / γ)
          ≤ ((K_step : ℝ) * (r : ℝ) * Real.log (P : ℝ) * (1 / ε)) * 1 * (16 * 10 ^ 8 * (k : ℝ)) := by
            have hnn : 0 ≤ 8 * 10 ^ 8 * (K_step : ℝ) * (r : ℝ) * Real.log (P : ℝ) * (1 / ε) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg K_step)) (Nat.cast_nonneg r)) hlogP_pos.le) (by positivity)
            have := mul_le_mul_of_nonneg_left hinv_γ_le hnn
            linarith only [this, show 8 * 10 ^ 8 * (K_step : ℝ) * (r : ℝ) * Real.log (P : ℝ) * (1 / ε) * (2 * (k : ℝ)) =
              ((K_step : ℝ) * (r : ℝ) * Real.log (P : ℝ) * (1 / ε)) * 1 * (16 * 10 ^ 8 * (k : ℝ)) by ring]
        _ ≤ (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) :=
            mul_le_mul (mul_le_mul (le_trans hlog4 hP_le) h1_le_TL (by norm_num) (by positivity))
              h8e8 (by positivity) (by positivity)
    exact le_trans h2 hH_gt_H₀.le
  · -- Goal 4: `hH_big3`
    have hMfejer_le_logP : (M_fejer : ℝ) ≤ Real.log (P : ℝ) := by
      have h2k : (2 : ℝ) ^ k_sc ≤ Real.exp (2 * D_kP) := by
        have h1 : (2 : ℝ) ^ k_sc = Real.exp ((k_sc : ℝ) * Real.log 2) := by
          rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
        rw [h1]; refine Real.exp_le_exp.mpr ?_
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        nlinarith only [hk_sc_le, hlog2, hD_ge30]
      have hmblk_le : (m_blk : ℝ) ≤ Real.exp (3 * D_kP) := by
        have h1 : (m_blk : ℝ) ≤ 128 * (81 * D_kP / ε) := by
          dsimp only [m_blk]; push_cast; linarith only [mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 128)]
        have h2 : 128 * (81 * D_kP / ε) ≤ 20000 * D_kP * L2P := by
          have h := mul_le_mul_of_nonneg_left hinv_eps_le (show 0 ≤ 128 * 81 * D_kP by linarith only [hD_ge30])
          have hrew : 128 * 81 * D_kP * (1 / ε) = 128 * (81 * D_kP / ε) := by ring
          have hnn : 0 ≤ D_kP * L2P := by positivity
          linarith only [h, hrew, hnn]
        refine le_trans (le_trans h1 h2) ?_
        rw [← Real.log_le_iff_le_exp (by positivity),
            Real.log_mul (by positivity) (by linarith only [hL2P_ge15] : L2P ≠ 0),
            Real.log_mul (by norm_num) (by linarith only [hD_ge30] : D_kP ≠ 0), ← hL3P_eq]
        have hlog2e4 : Real.log (20000 : ℝ) ≤ 15 := by
          have hle : (20000 : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
          have h := Real.log_le_log (by norm_num : (0 : ℝ) < 20000) hle
          rw [Real.log_pow] at h; push_cast at h; linarith [Real.log_two_lt_d9]
        have hlogD : Real.log D_kP ≤ D_kP := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D_kP by linarith only [hD_ge30]); linarith only [this]
        have hL3_le_D : L3P ≤ D_kP := by dsimp only [D_kP]; linarith only [hlk3_gt]
        linarith only [hlog2e4, hlogD, hL3_le_D, hD_ge30]
      have hMf_eq : (M_fejer : ℝ) = 32 * ((2 : ℝ) ^ k_sc * (m_blk : ℝ)) ^ (2 : ℕ) := by
        dsimp only [M_fejer, N_buck]; push_cast; ring
      rw [hMf_eq]
      have hprod : (2 : ℝ) ^ k_sc * (m_blk : ℝ) ≤ Real.exp (5 * D_kP) := by
        calc (2 : ℝ) ^ k_sc * (m_blk : ℝ) ≤ Real.exp (2 * D_kP) * Real.exp (3 * D_kP) :=
              mul_le_mul h2k hmblk_le (Nat.cast_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (5 * D_kP) := by rw [← Real.exp_add]; congr 1; ring
      have hsq : ((2 : ℝ) ^ k_sc * (m_blk : ℝ)) ^ (2 : ℕ) ≤ Real.exp (10 * D_kP) := by
        calc _ ≤ (Real.exp (5 * D_kP)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hprod 2
          _ = Real.exp (10 * D_kP) := by rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      have h32 : (32 : ℝ) * Real.exp (10 * D_kP) ≤ Real.exp L2P / 2 := by
        have h64 : (64 : ℝ) ≤ Real.exp 10 := by
          have h2 := cube_div_six_le_exp (by norm_num : (0 : ℝ) ≤ 10); norm_num at h2; linarith only [h2]
        have h10D : 10 + 10 * D_kP ≤ L2P := by
          have hD3 : D_kP ≤ D_kP ^ (3 : ℕ) := by
            have hsq' : D_kP ≤ D_kP ^ (2 : ℕ) := by nlinarith only [hD_ge30]
            rw [show D_kP ^ (3 : ℕ) = D_kP ^ (2 : ℕ) * D_kP by ring]; nlinarith only [hsq', hD_ge30]
          linarith only [hL2P_ge_D3, hD3, hD_ge30]
        have hmul := mul_le_mul_of_nonneg_right h64 (Real.exp_pos (10 * D_kP)).le
        rw [← Real.exp_add] at hmul; linarith only [hmul, Real.exp_le_exp.mpr h10D]
      linarith only [mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 32), h32, hlogP_ge]
    have hB_le : (B_const : ℝ) ≤ 1600 * (L1R + 2) := by
      have h1 : (B_const : ℝ) ≤ 1600 * L1R / (ε ^ 2 * Real.log (P : ℝ)) + 3 := by
        dsimp only [B_const]; push_cast
        have := (Nat.ceil_lt_add_one (show 0 ≤ 1600 * L1R / (ε ^ 2 * Real.log (P : ℝ)) by positivity)).le
        linarith only [this]
      have h2 : 1600 * L1R / (ε ^ 2 * Real.log (P : ℝ)) ≤ 1600 * L1R := div_le_self (by positivity) heps2_logP
      linarith only [h1, h2]
    have hB_pos_r : (0 : ℝ) < (B_const : ℝ) := by dsimp only [B_const]; positivity
    have hBk_le : (B_const : ℝ) ^ k ≤ Real.exp (15 * M_k) := by
      rw [← Real.log_le_iff_le_exp (pow_pos hB_pos_r k), Real.log_pow]
      have hlogB : Real.log (B_const : ℝ) ≤ 8 + L2R_plus := by
        have h1 := Real.log_le_log hB_pos_r hB_le
        rw [Real.log_mul (by norm_num) (by linarith only [hL1R_pos])] at h1
        have hlog1600 : Real.log (1600 : ℝ) ≤ 8 := by
          have hle : (1600 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num
          have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1600) hle
          rw [Real.log_pow] at h; push_cast at h; linarith [Real.log_two_lt_d9]
        dsimp only [L2R_plus]; linarith only [h1, hlog1600]
      have hM_ge : (k : ℝ) * (1 / 2 + L2R_plus) ≤ M_k := by
        have h1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
        have h2 : 1 / 2 + L2R_plus ≤ Real.log ((k : ℝ) + 2) + L2R_plus := by linarith only [hlk2_gt]
        exact mul_le_mul h1 h2 (by linarith only [hL2R_gt]) (by positivity)
      have h8 : 8 + L2R_plus ≤ 15 * (1 / 2 + L2R_plus) := by linarith only [hL2R_gt]
      nlinarith only [hlogB, h8, hM_ge, Nat.cast_nonneg (α := ℝ) k]
    have hCeX_nn : 0 ≤ C_eX := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg K_step)) hlogP_pos.le) hγ_pos.le
    have hCeX_le : C_eX ≤ 16 * (Real.log (P : ℝ)) ^ (2 : ℕ) * Real.exp M_k := by
      have h1 : C_eX = 8 * (K_step : ℝ) * Real.log (P : ℝ) * (1 / γ) := by dsimp only [C_eX]; ring
      rw [h1]
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le_logP (by norm_num : (0 : ℝ) ≤ 8)) hlogP_pos.le)
        (le_trans hinv_γ_le (mul_le_mul_of_nonneg_left hk_le_expM (by norm_num))) (by positivity) (by positivity)
      linarith only [h2, show 8 * Real.log (P : ℝ) * Real.log (P : ℝ) * (2 * Real.exp M_k) =
        16 * (Real.log (P : ℝ)) ^ (2 : ℕ) * Real.exp M_k by ring]
    have hA_nn : 0 ≤ A_fejer := by
      dsimp only [A_fejer]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (M_fejer : ℝ))) (by linarith only [hCeX_nn])) (by linarith only [hL1R_pos])
    have hAfejer_le : A_fejer ≤ (P : ℝ) ^ (ε / 20) * Real.exp (20 * M_k) := by
      have h1 : 1 + 4 * C_eX ≤ 65 * (Real.log (P : ℝ)) ^ (2 : ℕ) * Real.exp M_k := by
        have hsq : (1 : ℝ) ≤ (Real.log (P : ℝ)) ^ (2 : ℕ) := by nlinarith only [hlogP_ge2]
        have he : (1 : ℝ) ≤ Real.exp M_k := Real.one_le_exp (by linarith only [hM_ge1])
        have hge1 : (1 : ℝ) ≤ (Real.log (P : ℝ)) ^ (2 : ℕ) * Real.exp M_k := by nlinarith only [hsq, he]
        linarith only [hCeX_le, hge1]
      have hMf2 : (M_fejer : ℝ) ^ (2 : ℕ) ≤ (Real.log (P : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hMfejer_le_logP 2
      have h3R : 3 * L1R ≤ 3 * Real.exp M_k := by linarith only [hlogR_le_expM]
      have hprod_logP : (Real.log (P : ℝ)) ^ (4 : ℕ) ≤ (P : ℝ) ^ (ε / 20) :=
        le_trans (pow_le_pow_right₀ (by linarith only [hlogP_ge2]) (by norm_num : 4 ≤ 10)) hlogP10_le
      have hconst : (64 * 65 * 3 : ℝ) ≤ Real.exp (18 * M_k) := by
        have he18 : (262144 : ℝ) ≤ Real.exp 18 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h18 := pow_le_pow_left₀ (by norm_num) h2 18
          rw [← Real.exp_natCast_mul] at h18; push_cast at h18; norm_num at h18 ⊢; linarith only [h18]
        have hmono : Real.exp 18 ≤ Real.exp (18 * M_k) := Real.exp_le_exp.mpr (by linarith only [hM_ge1])
        linarith only [he18, hmono]
      dsimp only [A_fejer]
      calc 64 * (M_fejer : ℝ) ^ (2 : ℕ) * (1 + 4 * C_eX) * (3 * L1R)
          ≤ 64 * (Real.log (P : ℝ)) ^ (2 : ℕ) * (65 * (Real.log (P : ℝ)) ^ (2 : ℕ) * Real.exp M_k) * (3 * Real.exp M_k) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hMf2 (by norm_num)) h1 (by linarith only [hCeX_nn]) (by positivity))
              h3R (by linarith only [hL1R_pos]) (by positivity)
        _ = (Real.log (P : ℝ)) ^ (4 : ℕ) * ((64 * 65 * 3 : ℝ) * Real.exp M_k * Real.exp M_k) := by ring
        _ ≤ (P : ℝ) ^ (ε / 20) * (Real.exp (18 * M_k) * Real.exp M_k * Real.exp M_k) := by
            refine mul_le_mul hprod_logP ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = (P : ℝ) ^ (ε / 20) * Real.exp (20 * M_k) := by
            rw [← Real.exp_add, ← Real.exp_add, show 18 * M_k + M_k + M_k = 20 * M_k by ring]
    have hW_nn : 0 ≤ W_fejer := by
      have hB1 : (1 : ℝ) ≤ (B_const : ℝ) := by dsimp only [B_const]; norm_cast; omega
      have hlb := Real.log_nonneg hB1
      have h1 : 0 ≤ ε * Real.log (P : ℝ) := mul_nonneg hε_pos.le hlogP_pos.le
      have h2 : 0 ≤ (k : ℝ) * Real.log (B_const : ℝ) := mul_nonneg (Nat.cast_nonneg k) hlb
      dsimp only [W_fejer]; linarith only [h1, h2]
    have hWfejer_le : W_fejer ≤ (P : ℝ) ^ (ε / 20) * Real.exp (20 * M_k) := by
      have hlogB : (k : ℝ) * Real.log (B_const : ℝ) ≤ 15 * M_k := by
        have h1 := Real.log_le_log (pow_pos hB_pos_r k) hBk_le; rwa [Real.log_pow, Real.log_exp] at h1
      have h15M : 10 + 15 * M_k ≤ Real.exp (20 * M_k) := by
        have hc := cube_div_six_le_exp (show 0 ≤ 20 * M_k by linarith only [hM_ge1])
        have hsq : M_k ≤ M_k ^ (2 : ℕ) := by nlinarith only [hM_ge1]
        have hcb : M_k ≤ M_k ^ (3 : ℕ) := by rw [show M_k ^ (3 : ℕ) = M_k ^ (2 : ℕ) * M_k by ring]; nlinarith only [hsq, hM_ge1]
        have hrew : (20 * M_k) ^ (3 : ℕ) / 6 = (4000 / 3 : ℝ) * M_k ^ (3 : ℕ) := by ring
        linarith only [hc, hcb, hrew, hM_ge1]
      have hεP : ε * Real.log (P : ℝ) ≤ Real.log (P : ℝ) := by nlinarith only [hε_big, hlogP_pos]
      have hexp_ge2 : (2 : ℝ) ≤ Real.exp (20 * M_k) := by
        have := Real.add_one_le_exp (20 * M_k); linarith only [this, hM_ge1]
      dsimp only [W_fejer]; nlinarith only [hlogB, h15M, hεP, hP20_ge_logP, hP20_ge2, hexp_ge2]
    have hNfib_le : (N_fib : ℝ) ≤ (P : ℝ) ^ (ε / 5) * Real.exp (100 * M_k) := by
      have hAW_le : A_fejer * W_fejer ≤ (P : ℝ) ^ (ε / 10) * Real.exp (40 * M_k) := by
        calc A_fejer * W_fejer
            ≤ ((P : ℝ) ^ (ε / 20) * Real.exp (20 * M_k)) * ((P : ℝ) ^ (ε / 20) * Real.exp (20 * M_k)) :=
              mul_le_mul hAfejer_le hWfejer_le hW_nn (by positivity)
          _ = ((P : ℝ) ^ (ε / 20) * (P : ℝ) ^ (ε / 20)) * (Real.exp (20 * M_k) * Real.exp (20 * M_k)) := by ring
          _ = (P : ℝ) ^ (ε / 10) * Real.exp (40 * M_k) := by
              rw [← Real.rpow_add hP_pos, ← Real.exp_add]; congr 1
              · congr 1; ring
              · congr 1; ring
      have hAW_nn : 0 ≤ A_fejer * W_fejer := mul_nonneg hA_nn hW_nn
      have hN_ceil : (N_fib : ℝ) ≤ 16 * (A_fejer * W_fejer) ^ (2 : ℕ) + 101 := by
        dsimp only [N_fib]; push_cast
        have := (Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg (A_fejer * W_fejer)))).le
        linarith only [this]
      have hsq : (A_fejer * W_fejer) ^ (2 : ℕ) ≤ (P : ℝ) ^ (ε / 5) * Real.exp (80 * M_k) := by
        calc (A_fejer * W_fejer) ^ (2 : ℕ)
            ≤ ((P : ℝ) ^ (ε / 10) * Real.exp (40 * M_k)) ^ (2 : ℕ) := pow_le_pow_left₀ hAW_nn hAW_le 2
          _ = (P : ℝ) ^ (ε / 5) * Real.exp (80 * M_k) := by
              rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ (ε / 10)) 2, ← Real.rpow_mul hP_pos.le, ← Real.exp_natCast_mul]
              push_cast; ring_nf
      have h117 : (117 : ℝ) ≤ Real.exp (20 * M_k) := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 := pow_le_pow_left₀ (by norm_num) h2 10
        rw [← Real.exp_natCast_mul] at h10; push_cast at h10; norm_num at h10
        have hmono : Real.exp 10 ≤ Real.exp (20 * M_k) := Real.exp_le_exp.mpr (by linarith only [hM_ge1])
        linarith only [h10, hmono]
      have hP5_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ (ε / 5) := Real.one_le_rpow (by exact_mod_cast hP_ge1) (by positivity)
      have h80_ge1 : (1 : ℝ) ≤ Real.exp (80 * M_k) := Real.one_le_exp (by linarith only [hM_ge1])
      have h101 : (101 : ℝ) ≤ 101 * ((P : ℝ) ^ (ε / 5) * Real.exp (80 * M_k)) := by nlinarith only [hP5_ge1, h80_ge1]
      calc (N_fib : ℝ) ≤ 16 * (A_fejer * W_fejer) ^ (2 : ℕ) + 101 := hN_ceil
        _ ≤ 16 * ((P : ℝ) ^ (ε / 5) * Real.exp (80 * M_k)) + 101 * ((P : ℝ) ^ (ε / 5) * Real.exp (80 * M_k)) := by
            linarith only [mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 16), h101]
        _ = (P : ℝ) ^ (ε / 5) * (117 * Real.exp (80 * M_k)) := by ring
        _ ≤ (P : ℝ) ^ (ε / 5) * (Real.exp (20 * M_k) * Real.exp (80 * M_k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h117 (Real.exp_pos _).le) (by positivity)
        _ = (P : ℝ) ^ (ε / 5) * Real.exp (100 * M_k) := by
            rw [← Real.exp_add, show 20 * M_k + 80 * M_k = 100 * M_k by ring]
    have hUcnt_le : (U_cnt : ℝ) ≤ (P : ℝ) ^ (2 * ε) * Real.exp (150 * M_k) := by
      have hU_nn : 0 ≤ 32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N_fib)) (Real.rpow_nonneg hP_pos.le _)) (pow_nonneg hB_pos_r.le k)
      have hU_ceil : (U_cnt : ℝ) ≤ 32 * (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k + 3 := by
        dsimp only [U_cnt]; push_cast
        have := (Nat.ceil_lt_add_one hU_nn).le; linarith only [this]
      have hP5e : (P : ℝ) ^ (ε / 5) * (P : ℝ) ^ ε ≤ (P : ℝ) ^ (2 * ε) := by
        rw [← Real.rpow_add hP_pos]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP_ge1) (by linarith only [hε_pos])
      have h35 : (35 : ℝ) ≤ Real.exp (35 * M_k) := by
        have := Real.add_one_le_exp (35 * M_k); linarith only [this, hM_ge1]
      have hP2e_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ (2 * ε) := Real.one_le_rpow (by exact_mod_cast hP_ge1) (by positivity)
      have h115_ge1 : (1 : ℝ) ≤ Real.exp (115 * M_k) := Real.one_le_exp (by linarith only [hM_ge1])
      have hprod : (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k ≤ (P : ℝ) ^ (2 * ε) * Real.exp (115 * M_k) := by
        calc (N_fib : ℝ) * (P : ℝ) ^ ε * (B_const : ℝ) ^ k
            ≤ ((P : ℝ) ^ (ε / 5) * Real.exp (100 * M_k)) * (P : ℝ) ^ ε * Real.exp (15 * M_k) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hNfib_le (Real.rpow_nonneg hP_pos.le _)) hBk_le (pow_nonneg hB_pos_r.le k) (by positivity)
          _ = ((P : ℝ) ^ (ε / 5) * (P : ℝ) ^ ε) * (Real.exp (100 * M_k) * Real.exp (15 * M_k)) := by ring
          _ ≤ (P : ℝ) ^ (2 * ε) * Real.exp (115 * M_k) := by
              rw [← Real.exp_add, show 100 * M_k + 15 * M_k = 115 * M_k by ring]
              exact mul_le_mul_of_nonneg_right hP5e (Real.exp_pos _).le
      have h3 : (3 : ℝ) ≤ 3 * ((P : ℝ) ^ (2 * ε) * Real.exp (115 * M_k)) := by nlinarith only [hP2e_ge1, h115_ge1]
      calc (U_cnt : ℝ) ≤ 32 * ((P : ℝ) ^ (2 * ε) * Real.exp (115 * M_k)) + 3 * ((P : ℝ) ^ (2 * ε) * Real.exp (115 * M_k)) := by
            linarith only [hU_ceil, mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 32), h3]
        _ = (P : ℝ) ^ (2 * ε) * (35 * Real.exp (115 * M_k)) := by ring
        _ ≤ (P : ℝ) ^ (2 * ε) * (Real.exp (35 * M_k) * Real.exp (115 * M_k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h35 (Real.exp_pos _).le) (by positivity)
        _ = (P : ℝ) ^ (2 * ε) * Real.exp (150 * M_k) := by
            rw [← Real.exp_add, show 35 * M_k + 115 * M_k = 150 * M_k by ring]
    have hUcnt_ge1 : (1 : ℝ) ≤ (U_cnt : ℝ) := by dsimp only [U_cnt]; norm_cast; omega
    have h4δ : 4 / δ ≤ 40 * (k : ℝ) * L2P := by
      have h1 : 4 / δ = 20 * (1 / ε) * (1 / γ) := by dsimp only [δ]; field_simp [hε_pos.ne', hγ_pos.ne']; ring
      rw [h1]
      have h2 := mul_le_mul hinv_eps_le hinv_γ_le (by positivity) (by linarith only [hL2P_ge15])
      linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 20)]
    have hclose : ∀ (Mf_v Uc_v : ℝ) (δ_v Mb_v : ℝ),
        0 ≤ Mf_v → (1 : ℝ) ≤ Uc_v → 0 < δ_v → 0 < Mb_v →
        Mf_v ≤ Real.log (P : ℝ) → Uc_v ≤ (P : ℝ) ^ (2 * ε) * Real.exp (150 * M_k) →
        4 / δ_v ≤ 40 * (k : ℝ) * L2P → 1 / Mb_v ≤ 400 * (k : ℝ) * L2P →
        max (8 * (T : ℝ) * L1R) ((2 * Mf_v + 4 / δ_v + 1) * Uc_v * (k : ℝ) * L1R) +
          (Uc_v * (8 * (k : ℝ) * (T : ℝ) * L1R ^ (2 : ℕ) / (ε * Real.log (P : ℝ))) +
            4 * (T : ℝ) * L1R) / Mb_v < H := by
      intro Mf_v Uc_v δ_v Mb_v _hMf_nn hUc1 _hδv _hMbv hMf_le hUc_le h4δv hMb_inv
      have hT_le_TL : (T : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
        have h1 : (T : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
        have h2 : (1 : ℝ) ≤ LT ^ (6 : ℕ) := one_le_pow₀ (by linarith only [hLT_ge2])
        nlinarith only [h1, h2, hT_r1]
      have hP20_ge_pow : ∀ a_exp : ℝ, 0 ≤ a_exp → a_exp ≤ 20 * ε → (P : ℝ) ^ a_exp ≤ (P : ℝ) ^ (20 * ε) := fun _ _ hle =>
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP_ge1) hle
      have hpartA : max (8 * (T : ℝ) * L1R) ((2 * Mf_v + 4 / δ_v + 1) * Uc_v * (k : ℝ) * L1R) ≤ H₀ / 2 := by
        refine max_le ?_ ?_
        · have hL1R_le : L1R ≤ Real.exp M_k := by linarith only [hlogR_le_expM]
          have hP20_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ (20 * ε) := Real.one_le_rpow (by exact_mod_cast hP_ge1) (by positivity)
          have h16 : (16 : ℝ) * L1R ≤ Real.exp (3000 * M_k) := by
            have h16e : (16 : ℝ) ≤ Real.exp (2999 * M_k) := by
              have := Real.add_one_le_exp (2999 * M_k); linarith only [this, hM_ge1]
            have hmul := mul_le_mul h16e hL1R_le (by linarith only [hL1R_pos]) (Real.exp_pos _).le
            rwa [← Real.exp_add, show 2999 * M_k + M_k = 3000 * M_k by ring] at hmul
          have hbound : 16 * (T : ℝ) * L1R ≤ H₀ := by
            calc 16 * (T : ℝ) * L1R = 1 * (T : ℝ) * (16 * L1R) := by ring
              _ ≤ (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) :=
                  mul_le_mul (mul_le_mul hP20_ge1 hT_le_TL (by positivity) (by positivity)) h16 (by positivity) (by positivity)
          linarith only [hbound]
        · have hpref : 2 * Mf_v + 4 / δ_v + 1 ≤ 43 * (k : ℝ) * Real.log (P : ℝ) := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
            have h1 : 2 * Mf_v + 1 ≤ 3 * (k : ℝ) * Real.log (P : ℝ) := by nlinarith only [hMf_le, hk1, hlogP_ge2]
            have h2 : 40 * (k : ℝ) * L2P ≤ 40 * (k : ℝ) * Real.log (P : ℝ) :=
              mul_le_mul_of_nonneg_left hL2P_le_logP (by positivity)
            linarith only [h1, h4δv, h2]
          have hP_comb : (P : ℝ) ^ (ε / 20) * (P : ℝ) ^ (2 * ε) ≤ (P : ℝ) ^ (20 * ε) := by
            rw [← Real.rpow_add hP_pos]; exact hP20_ge_pow _ (by positivity) (by linarith only [hε_pos])
          have hexp_comb : 86 * (k : ℝ) ^ (2 : ℕ) * L1R * Real.exp (150 * M_k) ≤ Real.exp (3000 * M_k) := by
            have h86 : (86 : ℝ) ≤ Real.exp (2847 * M_k) := by
              have := Real.add_one_le_exp (2847 * M_k); linarith only [this, hM_ge1]
            have hk2 : (k : ℝ) ^ (2 : ℕ) ≤ Real.exp (2 * M_k) := by
              calc (k : ℝ) ^ (2 : ℕ) ≤ (Real.exp M_k) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_expM 2
                _ = Real.exp (2 * M_k) := by rw [← Real.exp_natCast_mul]; push_cast; rfl
            have hmul := mul_le_mul (mul_le_mul (mul_le_mul h86 hk2 (by positivity) (Real.exp_pos _).le)
              (by linarith only [hlogR_le_expM] : L1R ≤ Real.exp M_k) (by linarith only [hL1R_pos]) (by positivity))
              (le_refl (Real.exp (150 * M_k))) (Real.exp_pos _).le (by positivity)
            rwa [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
                 show 2847 * M_k + 2 * M_k + M_k + 150 * M_k = 3000 * M_k by ring] at hmul
          have hbound : 2 * ((2 * Mf_v + 4 / δ_v + 1) * Uc_v * (k : ℝ) * L1R) ≤ H₀ := by
            calc 2 * ((2 * Mf_v + 4 / δ_v + 1) * Uc_v * (k : ℝ) * L1R)
                ≤ 2 * ((43 * (k : ℝ) * Real.log (P : ℝ)) * ((P : ℝ) ^ (2 * ε) * Real.exp (150 * M_k)) * (k : ℝ) * L1R) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul hpref hUc_le (by linarith only [hUc1]) (by positivity)) (Nat.cast_nonneg _)) (by linarith only [hL1R_pos])) (by norm_num)
              _ = (Real.log (P : ℝ) * (P : ℝ) ^ (2 * ε)) * 1 * (86 * (k : ℝ) ^ (2 : ℕ) * L1R * Real.exp (150 * M_k)) := by ring
              _ ≤ ((P : ℝ) ^ (ε / 20) * (P : ℝ) ^ (2 * ε)) * 1 * (86 * (k : ℝ) ^ (2 : ℕ) * L1R * Real.exp (150 * M_k)) := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP20_ge_logP (by positivity)) (by norm_num)) (by positivity)
              _ ≤ (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) :=
                  mul_le_mul (mul_le_mul hP_comb h1_le_TL (by norm_num) (by positivity)) hexp_comb (by positivity) (by positivity)
          linarith only [hbound]
      have hpartB : (Uc_v * (8 * (k : ℝ) * (T : ℝ) * L1R ^ (2 : ℕ) / (ε * Real.log (P : ℝ))) +
          4 * (T : ℝ) * L1R) / Mb_v ≤ H₀ / 2 := by
        have hεP_ge1 : (1 : ℝ) ≤ ε * Real.log (P : ℝ) := by
          have : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_big]
          have h1 : ε ^ 2 * Real.log (P : ℝ) ≤ ε * Real.log (P : ℝ) := mul_le_mul_of_nonneg_right this hlogP_pos.le
          linarith only [heps2_logP, h1]
        have hnum_le : Uc_v * (8 * (k : ℝ) * (T : ℝ) * L1R ^ (2 : ℕ) / (ε * Real.log (P : ℝ))) + 4 * (T : ℝ) * L1R ≤
            12 * Uc_v * (k : ℝ) * (T : ℝ) * (L1R + 2) ^ (2 : ℕ) := by
          have hdiv : 8 * (k : ℝ) * (T : ℝ) * L1R ^ (2 : ℕ) / (ε * Real.log (P : ℝ)) ≤ 8 * (k : ℝ) * (T : ℝ) * L1R ^ (2 : ℕ) :=
            div_le_self (by positivity) hεP_ge1
          have h1 : Uc_v * (8 * (k : ℝ) * (T : ℝ) * L1R ^ (2 : ℕ) / (ε * Real.log (P : ℝ))) ≤
              8 * Uc_v * (k : ℝ) * (T : ℝ) * (L1R + 2) ^ (2 : ℕ) := by
            have hsq : L1R ^ (2 : ℕ) ≤ (L1R + 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hL1R_pos]) (by linarith) 2
            have ha := mul_le_mul_of_nonneg_left hdiv (by linarith only [hUc1] : 0 ≤ Uc_v)
            have hb := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 8 * Uc_v * (k : ℝ) * (T : ℝ) by positivity)
            linarith only [ha, hb, show Uc_v * (8 * (k : ℝ) * (T : ℝ) * L1R ^ (2 : ℕ)) =
              8 * Uc_v * (k : ℝ) * (T : ℝ) * L1R ^ (2 : ℕ) by ring]
          have h2 : 4 * (T : ℝ) * L1R ≤ 4 * Uc_v * (k : ℝ) * (T : ℝ) * (L1R + 2) ^ (2 : ℕ) := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
            have hL : L1R ≤ (L1R + 2) ^ (2 : ℕ) := by nlinarith only [hL1R_pos]
            have hUk : (1 : ℝ) ≤ Uc_v * (k : ℝ) := by nlinarith only [hUc1, hk1]
            have hTL' : L1R ≤ Uc_v * (k : ℝ) * (L1R + 2) ^ (2 : ℕ) := by nlinarith only [hUk, hL, hL1R_pos]
            nlinarith only [hTL', hT_r1]
          linarith only [h1, h2]
        have hP_comb : (P : ℝ) ^ (2 * ε) * (P : ℝ) ^ (ε / 20) ≤ (P : ℝ) ^ (20 * ε) := by
          rw [← Real.rpow_add hP_pos]; exact hP20_ge_pow _ (by positivity) (by linarith only [hε_pos])
        have hexp_comb : 9600 * (k : ℝ) ^ (2 : ℕ) * (L1R + 2) ^ (2 : ℕ) * Real.exp (150 * M_k) ≤ Real.exp (3000 * M_k) := by
          have h9600 : (9600 : ℝ) ≤ Real.exp (2846 * M_k) := by
            have hc := cube_div_six_le_exp (show 0 ≤ 2846 * M_k by linarith only [hM_ge1])
            have hcb : (2846 : ℝ) ^ (3 : ℕ) ≤ (2846 * M_k) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) (by linarith only [hM_ge1]) 3
            norm_num at hcb ⊢; linarith only [hc, hcb]
          have hk2 : (k : ℝ) ^ (2 : ℕ) ≤ Real.exp (2 * M_k) := by
            calc (k : ℝ) ^ (2 : ℕ) ≤ (Real.exp M_k) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_expM 2
              _ = Real.exp (2 * M_k) := by rw [← Real.exp_natCast_mul]; push_cast; rfl
          have hR2 : (L1R + 2) ^ (2 : ℕ) ≤ Real.exp (2 * M_k) := by
            calc (L1R + 2) ^ (2 : ℕ) ≤ (Real.exp M_k) ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hL1R_pos]) hlogR_le_expM 2
              _ = Real.exp (2 * M_k) := by rw [← Real.exp_natCast_mul]; push_cast; rfl
          have hmul := mul_le_mul (mul_le_mul (mul_le_mul h9600 hk2 (by positivity) (Real.exp_pos _).le)
            hR2 (by positivity) (by positivity)) (le_refl (Real.exp (150 * M_k))) (Real.exp_pos _).le (by positivity)
          rwa [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
               show 2846 * M_k + 2 * M_k + 2 * M_k + 150 * M_k = 3000 * M_k by ring] at hmul
        have hbound : 2 * ((Uc_v * (8 * (k : ℝ) * (T : ℝ) * L1R ^ (2 : ℕ) / (ε * Real.log (P : ℝ))) +
            4 * (T : ℝ) * L1R) / Mb_v) ≤ H₀ := by
          rw [div_eq_mul_one_div]
          calc 2 * ((Uc_v * (8 * (k : ℝ) * (T : ℝ) * L1R ^ (2 : ℕ) / (ε * Real.log (P : ℝ))) +
                4 * (T : ℝ) * L1R) * (1 / Mb_v))
              ≤ 2 * ((12 * Uc_v * (k : ℝ) * (T : ℝ) * (L1R + 2) ^ (2 : ℕ)) * (400 * (k : ℝ) * L2P)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hnum_le hMb_inv (by positivity) (by positivity)) (by norm_num)
            _ ≤ 2 * ((12 * ((P : ℝ) ^ (2 * ε) * Real.exp (150 * M_k)) * (k : ℝ) * (T : ℝ) * (L1R + 2) ^ (2 : ℕ)) *
                (400 * (k : ℝ) * (P : ℝ) ^ (ε / 20))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by norm_num)
                · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hUc_le (by norm_num)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (by positivity)
                · exact mul_le_mul_of_nonneg_left (le_trans hL2P_le_logP hP20_ge_logP) (by positivity)
            _ = ((P : ℝ) ^ (2 * ε) * (P : ℝ) ^ (ε / 20)) * (T : ℝ) * (9600 * (k : ℝ) ^ (2 : ℕ) * (L1R + 2) ^ (2 : ℕ) * Real.exp (150 * M_k)) := by ring
            _ ≤ (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) :=
                mul_le_mul (mul_le_mul hP_comb hT_le_TL (by positivity) (by positivity)) hexp_comb (by positivity) (by positivity)
        linarith only [hbound]
      linarith only [hpartA, hpartB, hH_gt_H₀]
    exact hclose (M_fejer : ℝ) (U_cnt : ℝ) δ M_bud (Nat.cast_nonneg M_fejer) hUcnt_ge1 hδ_pos hMbud_pos
      hMfejer_le_logP hUcnt_le h4δ hinv_Mbud

set_option maxHeartbeats 1600000 in
/-- **주 정리 111.1 (`unconditional_subpolynomial_Pstar_minimax_abc` — 무조건적 부다항식 $P^*_{>T}$ 최소최대 `abc` 정리!!)**:
절대 상수 $C_P > 0$가 존재하여, 모든 서로소 $a + b = c$ ($1 \le a, b$)와 모든 임계치 $T \ge 1$에서:
$$\log c \;\le\; \exp\!\left(C_P \cdot \log(P^* + 2) \cdot
    \frac{(\log(k + 3) + \log_3(P^* + 2))^3}{\log_2(P^* + 2)}\right) \cdot
    \bigl(T^2 (\log(T + 2) + 2)^6\bigr) \cdot
    \exp\!\Bigl(3000 \cdot (k + 1) \bigl(\log(k + 2) + \log(\log R + 2)\bigr)\Bigr)!$$
모듈 95의 선형 인자 $P^* = \min(P^+_{>T}(a), P^+_{>T}(b), P^+_{>T}(c))$를 **부다항식** $(P^*)^{o(1)}$로 지수적으로 붕괴시킨다! -/
theorem unconditional_subpolynomial_Pstar_minimax_abc :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ {a b c T : ℕ}, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c → 1 ≤ T →
        let R : ℕ := rad (a * b * c)
        let k : ℕ := (largeValPrimes (a * b * c) T).card
        let P : ℕ := minTripleMaxHighValPrime a b c T
        Real.log (c : ℝ) ≤
          Real.exp (C_P * Real.log ((P : ℝ) + 2) *
            ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2))) *
          ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
          Real.exp (3000 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) := by
  obtain ⟨C_glob, hCglob_pos, hglob⟩ := unconditional_global_sharp_subpolynomial_abc
  set L2_thresh : ℝ := max ((10 : ℝ) ^ 15) ((10 : ℝ) ^ 12 * (C_glob + 1) ^ (4 : ℕ))
  have hL2th_ge : (10 : ℝ) ^ 15 ≤ L2_thresh := le_max_left _ _
  set C_P : ℝ := max (2 * (10 : ℝ) ^ 9) (L2_thresh + 10)
  have hCP_pos : 0 < C_P := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C_P, hCP_pos, ?_⟩
  intro a b c T ha hb hcop habc hT
  intro R k P
  set L1R : ℝ := Real.log (R : ℝ)
  set L2R_plus : ℝ := Real.log (L1R + 2)
  set M_k : ℝ := ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + L2R_plus)
  set L1P : ℝ := Real.log ((P : ℝ) + 2)
  set L2P : ℝ := log2R ((P : ℝ) + 2)
  set L3P : ℝ := log3R ((P : ℝ) + 2)
  set D_kP : ℝ := Real.log ((k : ℝ) + 3) + L3P
  set ε : ℝ := (10 : ℝ) ^ 8 * (D_kP ^ (3 : ℕ) / L2P)
  set LT : ℝ := Real.log ((T : ℝ) + 2) + 2
  set H : ℝ := Real.log (c : ℝ)
  have hc_ge2 : 2 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hL1R_pos : (1 / 2 : ℝ) < L1R := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR_r2
    linarith [Real.log_two_gt_d9]
  have hL2R_gt : (1 / 2 : ℝ) < L2R_plus := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1R_pos] : (2 : ℝ) ≤ L1R + 2)
    linarith [Real.log_two_gt_d9]
  have hlk2_gt : (1 / 2 : ℝ) < Real.log ((k : ℝ) + 2) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ (k : ℝ) + 2)
    linarith [Real.log_two_gt_d9]
  have hlk3_gt : (1 : ℝ) ≤ Real.log ((k : ℝ) + 3) := by
    have h3 : Real.exp 1 ≤ (k : ℝ) + 3 := by linarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) k]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hM_ge1 : (1 : ℝ) ≤ M_k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
  have hP_ge1 : 1 ≤ P := one_le_minTripleMaxHighValPrime a b c T
  have hL1P_ge1 : (1 : ℝ) ≤ L1P := by
    have h3 : Real.exp 1 ≤ (P : ℝ) + 2 := by
      have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_ge1
      linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hL2P_gt1 : 1 < L2P := log2R_gt_one_sharp ((P : ℝ) + 2)
  have hL3P_gt1 : 1 < L3P := log3R_gt_one_sharp ((P : ℝ) + 2)
  have hD_ge2 : (2 : ℝ) ≤ D_kP := by dsimp only [D_kP]; linarith only [hlk3_gt, hL3P_gt1]
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  -- Helper: whenever `P ≤ exp(C_P * L1P * (D_kP^3 / L2P))`, Module 95 closes immediately!
  have hclose_mod95 : (P : ℝ) ≤ Real.exp (C_P * L1P * (D_kP ^ (3 : ℕ) / L2P)) →
      H ≤ Real.exp (C_P * L1P * (D_kP ^ (3 : ℕ) / L2P)) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) := by
    intro hP_exp
    have h95 := minimax_symmetric_maxHighValPrime_abc ha hb hcop habc hT
    have hexp_mono : Real.exp (2600 * M_k) ≤ Real.exp (3000 * M_k) :=
      Real.exp_le_exp.mpr (by linarith only [hM_ge1])
    have hTL_nn : 0 ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
      have hLT_nn : 0 ≤ LT := by
        have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
        dsimp only [LT]; linarith only [this]
      positivity
    calc H ≤ (P : ℝ) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (2600 * M_k) := h95
      _ ≤ Real.exp (C_P * L1P * (D_kP ^ (3 : ℕ) / L2P)) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hP_exp hTL_nn) hexp_mono (Real.exp_pos _).le ?_
          exact mul_nonneg (Real.exp_pos _).le hTL_nn
  -- Case 1: `L2P ≤ L2_thresh` (small/moderate `P`) -> Module 95 closes directly!
  by_cases hL2_small : L2P ≤ L2_thresh
  · refine hclose_mod95 ?_
    have hCP_ge : L2P ≤ C_P := le_trans hL2_small (le_trans (by linarith) (le_max_right _ _))
    have hD3_ge1 : (1 : ℝ) ≤ D_kP ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hD_ge2])
    have hge_L1P : L1P ≤ C_P * L1P * (D_kP ^ (3 : ℕ) / L2P) := by
      have h1 : (1 : ℝ) ≤ C_P * (D_kP ^ (3 : ℕ) / L2P) := by
        rw [show C_P * (D_kP ^ (3 : ℕ) / L2P) = (C_P * D_kP ^ (3 : ℕ)) / L2P by ring,
            one_le_div (by linarith only [hL2P_gt1])]
        nlinarith only [hCP_ge, hD3_ge1, hL2P_gt1]
      nlinarith only [h1, hL1P_ge1]
    calc (P : ℝ) ≤ (P : ℝ) + 2 := by linarith
      _ = Real.exp L1P := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (C_P * L1P * (D_kP ^ (3 : ℕ) / L2P)) := Real.exp_le_exp.mpr hge_L1P
  push Not at hL2_small
  -- Case 2: `1 / 10 < ε` -> `C_P * L1P * (D_kP^3 / L2P) ≥ 20 * ε * L1P > 2 * L1P > log P` -> Module 95 closes!
  by_cases hε_big : (1 / 10 : ℝ) < ε
  · refine hclose_mod95 ?_
    have hCP_ge : 2 * (10 : ℝ) ^ 9 ≤ C_P := le_max_left _ _
    have h20ε : 20 * ε * L1P ≤ C_P * L1P * (D_kP ^ (3 : ℕ) / L2P) := by
      have h1 : 20 * ε = (2 * (10 : ℝ) ^ 9) * (D_kP ^ (3 : ℕ) / L2P) := by dsimp only [ε]; ring
      rw [h1]
      have hnn : 0 ≤ L1P * (D_kP ^ (3 : ℕ) / L2P) := by positivity
      have h2 := mul_le_mul_of_nonneg_right hCP_ge hnn
      linarith only [h2, show (2 * (10 : ℝ) ^ 9) * (D_kP ^ (3 : ℕ) / L2P) * L1P =
        (2 * (10 : ℝ) ^ 9) * (L1P * (D_kP ^ (3 : ℕ) / L2P)) by ring,
        show C_P * L1P * (D_kP ^ (3 : ℕ) / L2P) = C_P * (L1P * (D_kP ^ (3 : ℕ) / L2P)) by ring]
    have hge_L1P : L1P ≤ C_P * L1P * (D_kP ^ (3 : ℕ) / L2P) := by nlinarith only [h20ε, hε_big, hL1P_ge1]
    calc (P : ℝ) ≤ (P : ℝ) + 2 := by linarith
      _ = Real.exp L1P := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (C_P * L1P * (D_kP ^ (3 : ℕ) / L2P)) := Real.exp_le_exp.mpr hge_L1P
  push Not at hε_big
  -- Case 3: `L2_thresh < L2P` AND `ε ≤ 1 / 10`!
  have hL2P_ge15 : (10 : ℝ) ^ 15 ≤ L2P := le_trans hL2th_ge hL2_small.le
  have hε_ge_invL2 : 1 / L2P ≤ ε := by
    dsimp only [ε]
    have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ 8 * D_kP ^ (3 : ℕ) := by
      have : (1 : ℝ) ≤ D_kP ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hD_ge2])
      linarith only [this]
    have := div_le_div_of_nonneg_right h1 (by linarith only [hL2P_gt1] : 0 ≤ L2P)
    linarith only [this, show (10 : ℝ) ^ 8 * D_kP ^ (3 : ℕ) / L2P = (10 : ℝ) ^ 8 * (D_kP ^ (3 : ℕ) / L2P) by ring]
  obtain ⟨hP_ge2, hlogP_ge, hlogP_le, hlogP10_le, hP_eps2, heps2_logP⟩ :=
    large_P_exp_dominance hL2P_ge15 hε_ge_invL2
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hP_ge2)
  -- Show `P ≤ R` (since `P` is a prime dividing `a, b`, or `c`!) and deduce `H ≤ R` from Module 62!
  have hP_le_R : P ≤ R := by
    have hP_le_max : P ≤ maxPrimeFactor (a * b * c) := by
      have hPa : P ≤ maxHighValPrime a T := min_le_left _ _
      have h1 : maxHighValPrime a T ≤ maxPrimeFactor a := maxHighValPrime_le_maxPrimeFactor a T
      have h2 : maxPrimeFactor a ≤ maxPrimeFactor (a * b * c) := by
        refine max_le (one_le_maxPrimeFactor _) ?_
        refine le_trans (Finset.sup_mono ?_) (le_max_right _ _)
        exact Nat.primeFactors_mono (by exact ⟨b * c, by ring⟩) (by positivity)
      exact le_trans hPa (le_trans h1 h2)
    have hmax_le_R : maxPrimeFactor (a * b * c) ≤ R := by
      refine max_le (rad_pos _) ?_
      refine Finset.sup_le fun q hq => ?_
      exact Nat.le_of_dvd (rad_pos _) (Finset.dvd_prod_of_mem id hq)
    exact le_trans hP_le_max hmax_le_R
  have hH_le_R : H ≤ (R : ℝ) := by
    have hR_ge_P : (P : ℝ) ≤ (R : ℝ) := by exact_mod_cast hP_le_R
    have hlogR_ge : Real.exp L2P / 2 ≤ L1R := le_trans hlogP_ge (Real.log_le_log hP_pos hR_ge_P)
    have hL2R_ge_th : L2_thresh / 2 ≤ log2R (R : ℝ) := by
      have hL1R_ge3 : 3 ≤ L1R := by
        have hexp : L2P ^ (3 : ℕ) / 6 ≤ Real.exp L2P := cube_div_six_le_exp (by linarith only [hL2P_ge15])
        have hsq : (10 : ℝ) ^ 30 ≤ L2P ^ (2 : ℕ) := by nlinarith only [hL2P_ge15]
        have hcb : (10 : ℝ) ^ 45 ≤ L2P ^ (3 : ℕ) := by
          rw [show L2P ^ (3 : ℕ) = L2P ^ (2 : ℕ) * L2P by ring]; nlinarith only [hsq, hL2P_ge15]
        linarith only [hlogR_ge, hexp, hcb]
      have hlogR_eq : log2R (R : ℝ) = Real.log L1R := by dsimp only [log2R, L1R]; rw [max_eq_right hL1R_ge3]
      rw [hlogR_eq]
      have h1 := Real.log_le_log (by positivity) hlogR_ge
      rw [Real.log_div (Real.exp_pos L2P).ne' (by norm_num), Real.log_exp] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith only [h1, hlog2, hL2_small, hL2th_ge]
    set L2R := log2R (R : ℝ)
    set L3R := log3R (R : ℝ)
    have hL2R_ge14 : (10 : ℝ) ^ 14 ≤ L2R := by linarith only [hL2R_ge_th, hL2th_ge]
    have hL3R_eq : L3R = Real.log L2R := by
      dsimp only [L3R, log3R]; rw [max_eq_right (by linarith only [hL2R_ge14] : 3 ≤ L2R)]
    have hL3R_cube : L3R ^ (3 : ℕ) ≤ 64 * L2R ^ ((3 : ℝ) / 4) := by
      rw [hL3R_eq]; exact log_cube_le_64_rpow (by linarith only [hL2R_ge14])
    have hL2R_qtr : 500 * (C_glob + 1) ≤ L2R ^ ((1 : ℝ) / 4) := by
      have h1 : (500 * (C_glob + 1)) ^ (4 : ℕ) ≤ L2R := by
        have hth : (10 : ℝ) ^ 12 * (C_glob + 1) ^ (4 : ℕ) ≤ L2_thresh := le_max_right _ _
        have h500 : (500 * (C_glob + 1)) ^ (4 : ℕ) = 625 * (10 : ℝ) ^ 8 * (C_glob + 1) ^ (4 : ℕ) := by ring
        have hnn : 0 ≤ (C_glob + 1) ^ (4 : ℕ) := by positivity
        linarith only [hL2R_ge_th, hth, h500, hnn]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (500 * (C_glob + 1)) 4, ← Real.rpow_mul (by positivity)] at h2
      simpa only [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] using h2
    have hratio : C_glob * (L3R ^ (3 : ℕ) / L2R) ≤ 1 / 2 := by
      have hL2R_pos : 0 < L2R := by linarith only [hL2R_ge14]
      have hprod : L2R ^ ((3 : ℝ) / 4) * L2R ^ ((1 : ℝ) / 4) = L2R := by
        rw [← Real.rpow_add hL2R_pos]; norm_num
      rw [show C_glob * (L3R ^ (3 : ℕ) / L2R) = (C_glob * L3R ^ (3 : ℕ)) / L2R by ring,
          div_le_iff₀ hL2R_pos]
      have h1 : C_glob * L3R ^ (3 : ℕ) ≤ 64 * C_glob * L2R ^ ((3 : ℝ) / 4) := by
        have := mul_le_mul_of_nonneg_left hL3R_cube hCglob_pos.le; linarith only [this]
      have h2 : 64 * C_glob ≤ (1 / 2) * L2R ^ ((1 : ℝ) / 4) := by linarith only [hL2R_qtr, hCglob_pos]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL2R_pos.le ((3 : ℝ) / 4))
      linarith only [h1, h3, hprod]
    have hglob_abc := hglob a b c ha hb hcop habc
    have hR_rpos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r2]
    calc H ≤ Real.exp (C_glob * L1R * (L3R ^ (3 : ℕ) / L2R)) := hglob_abc
      _ = Real.exp ((C_glob * (L3R ^ (3 : ℕ) / L2R)) * L1R) := by congr 1; ring
      _ ≤ Real.exp (1 * L1R) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hratio]) (by linarith only [hL1R_pos]))
      _ = (R : ℝ) := by rw [one_mul, Real.exp_log hR_rpos]
  -- Also `k ≥ 1` (since `P ≥ 2` forces `largeValPrimes a T` nonempty):
  have hk_ge1 : 1 ≤ k := by
    have hPa_ge2 : 2 ≤ maxHighValPrime a T := le_trans hP_ge2 (min_le_left _ _)
    have hne : (largeValPrimes a T).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have := maxHighValPrime_eq_one_of_empty hempty; omega
    have hsub : largeValPrimes a T ⊆ largeValPrimes (a * b * c) T := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqa, hva⟩
      refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨b * c, by ring⟩ (by positivity) hqa, ?_⟩
      have hle : a.factorization q ≤ (a * b * c).factorization q :=
        (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr ⟨b * c, by ring⟩ q
      omega
    exact Finset.card_pos.mpr (hne.mono hsub)
  -- Check asymmetric case: if `min a b ≤ c^(1 - 1/400)`, Module 93 kills with zero `P` factor!
  by_cases hasym : (a : ℝ) ≤ (c : ℝ) ^ ((399 : ℝ) / 400) ∨ (b : ℝ) ≤ (c : ℝ) ^ ((399 : ℝ) / 400)
  · have hab_ne : a ≠ b := by
      intro heq; subst heq
      have ha1 : a = 1 := by simpa using hcop
      have hc2 : c = 2 := by omega
      have hR2 : R = 2 := by
        have hmul : a * a * c = 2 := by rw [ha1, hc2]
        dsimp only [R]; rw [hmul, rad, Nat.Prime.primeFactors Nat.prime_two]; simp
      have := le_trans hP_ge2 hP_le_R
      have hL1P_le : L1P ≤ Real.log 4 := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : P + 2 ≤ 4))
      have hL1P_ge : (3 : ℝ) ≤ L1P := by
        have h1 : L2P = Real.log L1P := by
          have h3 : 3 ≤ L1P := by
            by_contra hlt; push Not at hlt
            have h2 : L2P = Real.log 3 := by dsimp only [L2P, log2R]; rw [max_eq_left hlt.le]
            have hlog3 : Real.log 3 ≤ 2 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
            linarith only [hL2P_ge15, h2, hlog3]
          dsimp only [L2P, log2R]; rw [max_eq_right h3]
        by_contra hlt; push Not at hlt
        have := Real.log_le_log (by linarith only [hL1P_ge1]) hlt.le
        have hlog3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
        linarith only [h1, this, hlog3, hL2P_ge15]
      have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
      have : L1P < 3 := lt_of_le_of_lt hL1P_le (by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9])
      linarith only [hL1P_ge, this]
    have harch : H ≤ (Real.log (402 : ℝ) + 2) ^ (3 : ℕ) * 400 * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (2000 * M_k) := by
      have h399 : (1 : ℝ) - 1 / 400 = 399 / 400 := by norm_num
      have h1400 : (1 : ℝ) / (1 / 400 : ℝ) + 2 = 402 := by norm_num
      have hdiv400 : ∀ x : ℝ, x / (1 / 400 : ℝ) = x * 400 := fun x => by ring
      rcases hasym with ha_sm | hb_sm
      · have hab_lt : a < b := by
          by_contra hge; push Not at hge
          have hba : b < a := lt_of_le_of_ne hge hab_ne.symm
          have h2a : (c : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * a)
          have hc_pow : (c : ℝ) ≤ 2 * (c : ℝ) ^ ((399 : ℝ) / 400) := by linarith only [h2a, ha_sm]
          have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
          have h1 : (c : ℝ) ^ ((1 : ℝ) / 400) ≤ 2 := by
            have hmul : (c : ℝ) ^ ((1 : ℝ) / 400) * (c : ℝ) ^ ((399 : ℝ) / 400) = (c : ℝ) := by
              rw [← Real.rpow_add hc_pos]; norm_num
            have hpos' : 0 < (c : ℝ) ^ ((399 : ℝ) / 400) := Real.rpow_pos_of_pos hc_pos _
            nlinarith only [hc_pow, hmul, hpos']
          have h2 := Real.log_le_log (Real.rpow_pos_of_pos hc_pos _) h1
          rw [Real.log_rpow hc_pos] at h2
          have hlogc : H ≤ 400 * Real.log 2 := by linarith only [h2]
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          have hPa : P ≤ a := by
            have h1 := min_le_left (maxHighValPrime a T) (min (maxHighValPrime b T) (maxHighValPrime c T))
            have h2 : maxHighValPrime a T ≤ a := by
              refine le_trans (maxHighValPrime_le_maxPrimeFactor a T) (max_le ha ?_)
              exact Finset.sup_le fun q hq => Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
            exact le_trans h1 h2
          have hP_le_c : (P : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : P ≤ c)
          have hlogP_le_H : Real.log (P : ℝ) ≤ H := Real.log_le_log hP_pos hP_le_c
          have hexp_big : (1000 : ℝ) ≤ Real.exp L2P := by
            have hexp := cube_div_six_le_exp (by linarith only [hL2P_ge15])
            have hsq : (10 : ℝ) ^ 30 ≤ L2P ^ (2 : ℕ) := by nlinarith only [hL2P_ge15]
            have hcb : (10 : ℝ) ^ 45 ≤ L2P ^ (3 : ℕ) := by
              rw [show L2P ^ (3 : ℕ) = L2P ^ (2 : ℕ) * L2P by ring]; nlinarith only [hsq, hL2P_ge15]
            linarith only [hexp, hcb]
          linarith only [hlogc, hlog2, hlogP_le_H, hlogP_ge, hexp_big]
        have h93 := minimax_valuation_spectrum_archimedean_abc (η := 1 / 400) ha hab_lt hcop habc hT (by norm_num) (by norm_num) (by rwa [h399])
        rw [h1400, hdiv400] at h93
        have hk_bc : (largeValPrimes (b * c) T).card ≤ k := by
          refine Finset.card_le_card fun q hq => ?_
          rcases Finset.mem_filter.mp hq with ⟨hqbc, hvbc⟩
          refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono (by exact ⟨a, by ring⟩) (by positivity) hqbc, ?_⟩
          have hle : (b * c).factorization q ≤ (a * b * c).factorization q :=
            (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr ⟨a, by ring⟩ q
          omega
        have hM_mono : ((((largeValPrimes (b * c) T).card : ℝ) + 1) *
            (Real.log (((largeValPrimes (b * c) T).card : ℝ) + 2) + L2R_plus)) ≤ M_k := by
          have hkr : ((largeValPrimes (b * c) T).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_bc
          have hlog : Real.log (((largeValPrimes (b * c) T).card : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by linarith)
          have hnn : 0 ≤ Real.log (((largeValPrimes (b * c) T).card : ℝ) + 2) + L2R_plus := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ ((largeValPrimes (b * c) T).card : ℝ) + 2 by
              linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (b * c) T).card])
            linarith only [this, hL2R_gt]
          exact mul_le_mul (by linarith) (by linarith) hnn (by positivity)
        have hexp_le : Real.exp (2000 * ((((largeValPrimes (b * c) T).card : ℝ) + 1) *
            (Real.log (((largeValPrimes (b * c) T).card : ℝ) + 2) + L2R_plus))) ≤ Real.exp (2000 * M_k) :=
          Real.exp_le_exp.mpr (by linarith only [hM_mono])
        exact le_trans h93 (mul_le_mul_of_nonneg_left hexp_le (by
          have hLT_nn : 0 ≤ LT := by
            have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
            dsimp only [LT]; linarith only [this]
          have h402 : 0 ≤ Real.log (402 : ℝ) + 2 := by
            have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 402); linarith
          positivity))
      · have hba_lt : b < a := by
          by_contra hge; push Not at hge
          have hab : a < b := lt_of_le_of_ne hge hab_ne
          have h2b : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (by omega : c ≤ 2 * b)
          have hc_pow : (c : ℝ) ≤ 2 * (c : ℝ) ^ ((399 : ℝ) / 400) := by linarith only [h2b, hb_sm]
          have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
          have h1 : (c : ℝ) ^ ((1 : ℝ) / 400) ≤ 2 := by
            have hmul : (c : ℝ) ^ ((1 : ℝ) / 400) * (c : ℝ) ^ ((399 : ℝ) / 400) = (c : ℝ) := by
              rw [← Real.rpow_add hc_pos]; norm_num
            have hpos' : 0 < (c : ℝ) ^ ((399 : ℝ) / 400) := Real.rpow_pos_of_pos hc_pos _
            nlinarith only [hc_pow, hmul, hpos']
          have h2 := Real.log_le_log (Real.rpow_pos_of_pos hc_pos _) h1
          rw [Real.log_rpow hc_pos] at h2
          have hlogc : H ≤ 400 * Real.log 2 := by linarith only [h2]
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
          have hPb : P ≤ b := by
            have h1 := le_trans (min_le_right (maxHighValPrime a T) (min (maxHighValPrime b T) (maxHighValPrime c T)))
              (min_le_left (maxHighValPrime b T) (maxHighValPrime c T))
            have h2 : maxHighValPrime b T ≤ b := by
              refine le_trans (maxHighValPrime_le_maxPrimeFactor b T) (max_le hb ?_)
              exact Finset.sup_le fun q hq => Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
            exact le_trans h1 h2
          have hlogP_le_H : Real.log (P : ℝ) ≤ H := Real.log_le_log hP_pos (by exact_mod_cast (by omega : P ≤ c))
          have hexp_big : (1000 : ℝ) ≤ Real.exp L2P := by
            have hexp := cube_div_six_le_exp (by linarith only [hL2P_ge15])
            have hsq : (10 : ℝ) ^ 30 ≤ L2P ^ (2 : ℕ) := by nlinarith only [hL2P_ge15]
            have hcb : (10 : ℝ) ^ 45 ≤ L2P ^ (3 : ℕ) := by
              rw [show L2P ^ (3 : ℕ) = L2P ^ (2 : ℕ) * L2P by ring]; nlinarith only [hsq, hL2P_ge15]
            linarith only [hexp, hcb]
          linarith only [hlogc, hlog2, hlogP_le_H, hlogP_ge, hexp_big]
        have h93 := minimax_valuation_spectrum_archimedean_abc (η := 1 / 400) hb hba_lt hcop.symm (by omega : b + a = c) hT (by norm_num) (by norm_num) (by rwa [h399])
        rw [h1400, hdiv400] at h93
        have hR_comm : rad (b * a * c) = R := by dsimp only [R]; congr 1; ring
        rw [hR_comm] at h93
        have hk_ac : (largeValPrimes (a * c) T).card ≤ k := by
          refine Finset.card_le_card fun q hq => ?_
          rcases Finset.mem_filter.mp hq with ⟨hqac, hvac⟩
          refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono (by exact ⟨b, by ring⟩) (by positivity) hqac, ?_⟩
          have hle : (a * c).factorization q ≤ (a * b * c).factorization q :=
            (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr ⟨b, by ring⟩ q
          omega
        have hM_mono : ((((largeValPrimes (a * c) T).card : ℝ) + 1) *
            (Real.log (((largeValPrimes (a * c) T).card : ℝ) + 2) + L2R_plus)) ≤ M_k := by
          have hkr : ((largeValPrimes (a * c) T).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ac
          have hlog : Real.log (((largeValPrimes (a * c) T).card : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) :=
            Real.log_le_log (by positivity) (by linarith)
          have hnn : 0 ≤ Real.log (((largeValPrimes (a * c) T).card : ℝ) + 2) + L2R_plus := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ ((largeValPrimes (a * c) T).card : ℝ) + 2 by
              linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (a * c) T).card])
            linarith only [this, hL2R_gt]
          exact mul_le_mul (by linarith) (by linarith) hnn (by positivity)
        have hexp_le : Real.exp (2000 * ((((largeValPrimes (a * c) T).card : ℝ) + 1) *
            (Real.log (((largeValPrimes (a * c) T).card : ℝ) + 2) + L2R_plus))) ≤ Real.exp (2000 * M_k) :=
          Real.exp_le_exp.mpr (by linarith only [hM_mono])
        exact le_trans h93 (mul_le_mul_of_nonneg_left hexp_le (by
          have hLT_nn : 0 ≤ LT := by
            have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
            dsimp only [LT]; linarith only [this]
          have h402 : 0 ≤ Real.log (402 : ℝ) + 2 := by
            have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 402); linarith
          positivity))
    have hconst_le : (Real.log (402 : ℝ) + 2) ^ (3 : ℕ) * 400 ≤ Real.exp (1000 * M_k) := by
      have hlog402 : Real.log (402 : ℝ) ≤ 7 := by
        have h1 : (402 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
        have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 402) h1
        rw [Real.log_pow] at h2; push_cast at h2; linarith [Real.log_two_lt_d9]
      have hlhs : (Real.log (402 : ℝ) + 2) ^ (3 : ℕ) * 400 ≤ 9 ^ (3 : ℕ) * 400 := by
        have hnn : 0 ≤ Real.log (402 : ℝ) + 2 := by
          have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 402); linarith
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn (by linarith) 3) (by norm_num)
      have hexp1000 : (9 : ℝ) ^ (3 : ℕ) * 400 ≤ Real.exp (1000 * M_k) := by
        have h1 := cube_div_six_le_exp (show 0 ≤ 1000 * M_k by linarith only [hM_ge1])
        have h2 : (1000 : ℝ) ^ (3 : ℕ) ≤ (1000 * M_k) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [hM_ge1]) 3
        norm_num at h2 ⊢; linarith only [h1, h2]
      linarith only [hlhs, hexp1000]
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (C_P * L1P * (D_kP ^ (3 : ℕ) / L2P)) :=
      Real.one_le_exp (by positivity)
    have hTL_nn : 0 ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
      have hLT_nn : 0 ≤ LT := by
        have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
        dsimp only [LT]; linarith only [this]
      positivity
    calc H ≤ ((Real.log (402 : ℝ) + 2) ^ (3 : ℕ) * 400) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (2000 * M_k) := harch
      _ ≤ Real.exp (1000 * M_k) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (2000 * M_k) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le hTL_nn) (Real.exp_pos _).le
      _ = 1 * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) := by
          rw [show Real.exp (1000 * M_k) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (2000 * M_k) =
            1 * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * (Real.exp (1000 * M_k) * Real.exp (2000 * M_k)) by ring,
            ← Real.exp_add, show 1000 * M_k + 2000 * M_k = 3000 * M_k by ring]
      _ ≤ Real.exp (C_P * L1P * (D_kP ^ (3 : ℕ) / L2P)) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_ge1 hTL_nn) (Real.exp_pos _).le
  -- Symmetric core: BOTH `c^(399/400) < a` AND `c^(399/400) < b`!
  push Not at hasym
  rcases hasym with ⟨ha_big, hb_big⟩
  -- Assume for contradiction that `H` exceeds the claimed bound:
  by_contra hbeat
  push Not at hbeat
  have hCP_ge20 : (P : ℝ) ^ (20 * ε) ≤ Real.exp (C_P * L1P * (D_kP ^ (3 : ℕ) / L2P)) := by
    have hCP_ge : 2 * (10 : ℝ) ^ 9 ≤ C_P := le_max_left _ _
    have h1 : 20 * ε * Real.log (P : ℝ) ≤ C_P * L1P * (D_kP ^ (3 : ℕ) / L2P) := by
      have hP_le_L1P : Real.log (P : ℝ) ≤ L1P := Real.log_le_log hP_pos (by linarith)
      have h2 : 20 * ε * Real.log (P : ℝ) ≤ 20 * ε * L1P := mul_le_mul_of_nonneg_left hP_le_L1P (by positivity)
      have h3 : 20 * ε * L1P = (2 * (10 : ℝ) ^ 9) * (L1P * (D_kP ^ (3 : ℕ) / L2P)) := by dsimp only [ε]; ring
      have h4 := mul_le_mul_of_nonneg_right hCP_ge (show 0 ≤ L1P * (D_kP ^ (3 : ℕ) / L2P) by positivity)
      linarith only [h2, h3, h4, show C_P * L1P * (D_kP ^ (3 : ℕ) / L2P) = C_P * (L1P * (D_kP ^ (3 : ℕ) / L2P)) by ring]
    rw [Real.rpow_def_of_pos hP_pos]
    exact Real.exp_le_exp.mpr (by linarith only [h1])
  set H₀ : ℝ := (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k)
  have hH_gt_H₀ : H₀ < H := by
    have hTL_nn : 0 ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
      have hLT_nn : 0 ≤ LT := by
        have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
        dsimp only [LT]; linarith only [this]
      positivity
    have hle : H₀ ≤ Real.exp (C_P * L1P * (D_kP ^ (3 : ℕ) / L2P)) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP_ge20 hTL_nn) (Real.exp_pos _).le
    exact lt_of_le_of_lt hle hbeat
  have hH_pos : 0 < H := Real.log_pos (by exact_mod_cast hc_ge2)
  have hloga_ge : (399 / 400 : ℝ) * H ≤ Real.log (a : ℝ) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) ha_big
    rw [Real.log_rpow hc_pos] at h1; exact h1.le
  have hlogb_ge : (399 / 400 : ℝ) * H ≤ Real.log (b : ℝ) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hb_big
    rw [Real.log_rpow hc_pos] at h1; exact h1.le
  have hloga_le : Real.log (a : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c))
  have hlogb_le : Real.log (b : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c))
  -- Choose the triple permutation `(x, y, z)` so `maxHighValPrime z T = P` and `x + y = z ∨ y + z = x`:
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  have hperm : ∃ x y z : ℕ,
      1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      x.Coprime y ∧ x.Coprime z ∧ y.Coprime z ∧
      (x + y = z ∨ y + z = x) ∧
      rad (x * y * z) = R ∧
      largeValPrimes (x * y * z) T = largeValPrimes (a * b * c) T ∧
      Real.log (x : ℝ) ≤ H ∧ Real.log (y : ℝ) ≤ H ∧ Real.log (z : ℝ) ≤ H ∧
      (399 / 400 : ℝ) * H ≤ Real.log (x : ℝ) ∧
      (399 / 400 : ℝ) * H ≤ Real.log (y : ℝ) ∧
      (399 / 400 : ℝ) * H ≤ Real.log (z : ℝ) ∧
      maxHighValPrime z T = P := by
    dsimp only [P, minTripleMaxHighValPrime]
    by_cases h1 : maxHighValPrime a T ≤ min (maxHighValPrime b T) (maxHighValPrime c T)
    · refine ⟨c, b, a, by omega, hb, ha, hbc.symm, hac.symm, hcop.symm, Or.inr (by omega), ?_, ?_,
        le_rfl, hlogb_le, hloga_le, by linarith only [hH_pos], hlogb_ge, hloga_ge, (min_eq_left h1).symm⟩
      · dsimp only [R]; congr 1; ring
      · congr 1; ring
    · push Not at h1
      by_cases h2 : maxHighValPrime b T ≤ maxHighValPrime c T
      · refine ⟨c, a, b, by omega, ha, hb, hac.symm, hbc.symm, hcop, Or.inr (by omega), ?_, ?_,
          le_rfl, hloga_le, hlogb_le, by linarith only [hH_pos], hloga_ge, hlogb_ge, ?_⟩
        · dsimp only [R]; congr 1; ring
        · congr 1; ring
        · rw [min_eq_right h1.le, min_eq_left h2]
      · push Not at h2
        refine ⟨a, b, c, ha, hb, by omega, hcop, hac, hbc, Or.inl habc, rfl, rfl,
          hloga_le, hlogb_le, le_rfl, hloga_ge, hlogb_ge, by linarith only [hH_pos], ?_⟩
        rw [min_eq_right h1.le, min_eq_right h2.le]
  rcases hperm with ⟨x, y, z, hx, hy, hz, hcop_xy, hcop_xz, hcop_yz, hrel,
      hR_xyz, hS_xyz, hx_le_H, hy_le_H, hz_le_H, hx_ge, hy_ge, hz_ge, hPz_eq⟩
  -- Extract the heaviest prime `p₀ ∈ largeValPrimes z T` (`p₀ ≤ P`, `v_{p₀}(z) log p₀ ≥ (5 / (8 k)) H`):
  have hSz_ne : (largeValPrimes z T).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have := maxHighValPrime_eq_one_of_empty hempty; omega
  have hSz_sub : largeValPrimes z T ⊆ largeValPrimes (a * b * c) T := by
    rw [← hS_xyz]; intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqz, hvz⟩
    refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono (dvd_mul_left z (x * y)) (by positivity) hqz, ?_⟩
    have hle : z.factorization q ≤ (x * y * z).factorization q :=
      (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr (dvd_mul_left z (x * y)) q
    omega
  have hSz_card_le : (largeValPrimes z T).card ≤ k := Finset.card_le_card hSz_sub
  have hSxy_card_le : (largeValPrimes (x * y) T).card ≤ k := by
    refine Finset.card_le_card ?_
    rw [← hS_xyz]; intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqxy, hvxy⟩
    refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono (dvd_mul_right (x * y) z) (by positivity) hqxy, ?_⟩
    have hle : (x * y).factorization q ≤ (x * y * z).factorization q :=
      (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr (dvd_mul_right (x * y) z) q
    omega
  -- Split `z` at threshold `T` to lower-bound `∑_{q ∈ largeValPrimes z T} v_q(z) log q ≥ (5 / 8) H`:
  have hT_r1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hLT_ge2 : (2 : ℝ) ≤ LT := by
    have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith only [hT_r1])
    dsimp only [LT]; linarith only [this]
  have h100TR_lt_H : 100 * (T : ℝ) * L1R < H := by
    have hL1R_le_exp : L1R ≤ Real.exp M_k := by
      have h1 : L1R + 2 = Real.exp L2R_plus := (Real.exp_log (by linarith only [hL1R_pos])).symm
      have h2 : L2R_plus ≤ M_k := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
      linarith [Real.exp_le_exp.mpr h2]
    have hP20_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ (20 * ε) := Real.one_le_rpow (by exact_mod_cast hP_ge1) (by positivity)
    have h100_le : 100 * (T : ℝ) * L1R ≤ H₀ := by
      have hT_le : (T : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ) := by
        have hT2 : (T : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by nlinarith only [hT_r1]
        have hLT6 : (1 : ℝ) ≤ LT ^ (6 : ℕ) := one_le_pow₀ (by linarith only [hLT_ge2])
        nlinarith only [hT2, hLT6, hT_r1]
      have h100exp : 100 * L1R ≤ Real.exp (3000 * M_k) := by
        have h100_exp : (100 : ℝ) ≤ Real.exp (2999 * M_k) := by
          have := Real.add_one_le_exp (2999 * M_k); linarith only [this, hM_ge1]
        have hmul := mul_le_mul h100_exp hL1R_le_exp (by linarith only [hL1R_pos]) (Real.exp_pos _).le
        rw [← Real.exp_add, show 2999 * M_k + M_k = 3000 * M_k by ring] at hmul
        exact hmul
      calc 100 * (T : ℝ) * L1R = 1 * (T : ℝ) * (100 * L1R) := by ring
        _ ≤ (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) :=
            mul_le_mul (mul_le_mul hP20_ge1 hT_le (by positivity) (by positivity)) h100exp (by positivity) (by positivity)
    exact lt_of_le_of_lt h100_le hH_gt_H₀
  have hSz_sum_ge : (5 / 8 : ℝ) * H ≤ ∑ q ∈ largeValPrimes z T, (z.factorization q : ℝ) * Real.log (q : ℝ) := by
    have hlogz_eq : Real.log (z : ℝ) = ∑ q ∈ z.primeFactors, (z.factorization q : ℝ) * Real.log (q : ℝ) :=
      log_eq_sum_factorization_mul_log (by omega)
    rw [← Finset.sum_filter_add_sum_filter_not z.primeFactors (fun q => T < z.factorization q)] at hlogz_eq
    have hsm_le : ∑ q ∈ z.primeFactors.filter (fun q => ¬ T < z.factorization q),
        (z.factorization q : ℝ) * Real.log (q : ℝ) ≤ (T : ℝ) * L1R := by
      have h1 : ∑ q ∈ z.primeFactors.filter (fun q => ¬ T < z.factorization q),
          (z.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ z.primeFactors.filter (fun q => ¬ T < z.factorization q), (T : ℝ) * Real.log (q : ℝ) := by
        refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
        exact_mod_cast (show z.factorization q ≤ T by have := (Finset.mem_filter.mp hq).2; omega)
      have h2 : ∑ q ∈ z.primeFactors.filter (fun q => ¬ T < z.factorization q), Real.log (q : ℝ) ≤ L1R := by
        rw [← Real.log_prod fun q hq => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne']
        have hprod_le : (∏ q ∈ z.primeFactors.filter (fun q => ¬ T < z.factorization q), q) ≤ R := by
          rw [← hR_xyz]
          exact Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id fun q hq =>
            Nat.primeFactors_mono (dvd_mul_left z (x * y)) (by positivity) (Finset.mem_filter.mp hq).1)
        have hcast : (∏ q ∈ z.primeFactors.filter (fun q => ¬ T < z.factorization q), (q : ℝ)) =
            ((∏ q ∈ z.primeFactors.filter (fun q => ¬ T < z.factorization q), q : ℕ) : ℝ) := by rw [Nat.cast_prod]
        rw [hcast]
        exact Real.log_le_log (by exact_mod_cast Finset.prod_pos fun q hq =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) (by exact_mod_cast hprod_le)
      rw [← Finset.mul_sum] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg T))
    change Real.log (z : ℝ) = (∑ q ∈ largeValPrimes z T, (z.factorization q : ℝ) * Real.log (q : ℝ)) +
      ∑ q ∈ z.primeFactors.filter (fun q => ¬ T < z.factorization q), (z.factorization q : ℝ) * Real.log (q : ℝ) at hlogz_eq
    linarith only [hlogz_eq, hz_ge, hsm_le, h100TR_lt_H, hH_pos]
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    Finset.exists_max_image (largeValPrimes z T) (fun q => (z.factorization q : ℝ) * Real.log (q : ℝ)) hSz_ne
  have hp₀_pf : p₀ ∈ z.primeFactors := (Finset.mem_filter.mp hp₀_mem).1
  have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_pf
  have hp₀_dvd_z : p₀ ∣ z := Nat.dvd_of_mem_primeFactors hp₀_pf
  have hp₀_le_P : p₀ ≤ P := by
    rw [← hPz_eq]; exact le_trans (Finset.le_sup (f := id) hp₀_mem) (le_max_right _ _)
  have hp₀_weight : 5 / (8 * (k : ℝ)) ≤ ((z.factorization p₀ : ℝ) * Real.log (p₀ : ℝ)) / H := by
    have hsum_le : ∑ q ∈ largeValPrimes z T, (z.factorization q : ℝ) * Real.log (q : ℝ) ≤
        ((largeValPrimes z T).card : ℝ) * ((z.factorization p₀ : ℝ) * Real.log (p₀ : ℝ)) := by
      calc _ ≤ ∑ _q ∈ largeValPrimes z T, ((z.factorization p₀ : ℝ) * Real.log (p₀ : ℝ)) :=
            Finset.sum_le_sum fun q hq => hp₀_max q hq
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hnn : 0 ≤ (z.factorization p₀ : ℝ) * Real.log (p₀ : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp₀_pr.one_lt.le))
    have h1 : (5 / 8 : ℝ) * H ≤ (k : ℝ) * ((z.factorization p₀ : ℝ) * Real.log (p₀ : ℝ)) :=
      le_trans hSz_sum_ge (le_trans hsum_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hSz_card_le) hnn))
    have hk_p : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
    rw [div_le_div_iff₀ (by positivity) hH_pos]
    linarith only [h1]
  have hp₀_le1 : ((z.factorization p₀ : ℝ) * Real.log (p₀ : ℝ)) / H ≤ 1 := by
    rw [div_le_one hH_pos]
    have hpow : p₀ ^ z.factorization p₀ ≤ z := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p₀)
    have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hp₀_pr.pos) _) (by exact_mod_cast hpow : (p₀ : ℝ) ^ _ ≤ (z : ℝ))
    rw [Real.log_pow] at h1; exact le_trans h1 hz_le_H
  -- === ZERO-GAP SUBCASE DICHOTOMY ON `p₀` ===
  by_cases hp₀_small : (p₀ : ℝ) ≤ (P : ℝ) ^ (ε / 2)
  · -- Subcase 3a: `p₀ ≤ P^(ε/2)` -> Lemma 109.2 (`bundled_padic_single_prime_bound`) + self-bootstrap!
    have hrel_z : (x : ℤ) - (y : ℤ) = (z : ℤ) ∨ (x : ℤ) + (y : ℤ) = (z : ℤ) := by
      rcases hrel with h | h
      · right; exact_mod_cast h
      · left; exact_mod_cast (by omega : (x : ℤ) - (y : ℤ) = (z : ℤ))
    have hbp := bundled_padic_single_prime_bound hz hy hx hcop_yz.symm hcop_xz.symm hcop_xy.symm hrel_z hT hp₀_pr hp₀_dvd_z
    have hR_zyx : rad (z * y * x) = R := by rw [← hR_xyz]; congr 1; ring
    have hS_yx : (largeValPrimes (y * x) T).card ≤ k := by rwa [mul_comm y x]
    rw [hR_zyx] at hbp
    have hM_yx : ((((largeValPrimes (y * x) T).card : ℝ) + 1) *
        (Real.log (((largeValPrimes (y * x) T).card : ℝ) + 2) + L2R_plus)) ≤ M_k := by
      have hkr : ((largeValPrimes (y * x) T).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hS_yx
      have hlog : Real.log (((largeValPrimes (y * x) T).card : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hnn : 0 ≤ Real.log (((largeValPrimes (y * x) T).card : ℝ) + 2) + L2R_plus := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ ((largeValPrimes (y * x) T).card : ℝ) + 2 by
          linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (y * x) T).card])
        linarith only [this, hL2R_gt]
      exact mul_le_mul (by linarith) (by linarith) hnn (by positivity)
    have hmax_le_H : Real.log (max (y : ℝ) (x : ℝ)) ≤ H := by
      rcases max_choice (y : ℝ) (x : ℝ) with h | h <;> rw [h]
      · exact hy_le_H
      · exact hx_le_H
    have hlogH_mono : (Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) + 2) ^ (3 : ℕ) ≤
        (Real.log (H + 2) + 2) ^ (3 : ℕ) := by
      have hmyx_ge1 : (1 : ℝ) ≤ max (y : ℝ) (x : ℝ) := le_trans (by exact_mod_cast hy) (le_max_left _ _)
      have hnn : 0 ≤ Real.log (Real.log (max (y : ℝ) (x : ℝ)) + 2) + 2 := by
        have h0 := Real.log_nonneg hmyx_ge1
        have h1 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (max (y : ℝ) (x : ℝ)) + 2)
        linarith
      refine pow_le_pow_left₀ hnn ?_ 3
      have h0 := Real.log_nonneg hmyx_ge1
      have hlt := Real.log_le_log (show (0 : ℝ) < Real.log (max (y : ℝ) (x : ℝ)) + 2 by linarith)
        (show Real.log (max (y : ℝ) (x : ℝ)) + 2 ≤ H + 2 by linarith only [hmax_le_H])
      linarith only [hlt]
    set A : ℝ := (8 * (k : ℝ) / 5) * (P : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k)
    have hH_le_A : H ≤ A * (Real.log (H + 2) + 2) ^ (3 : ℕ) := by
      have hk_p : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge1
      have h1 : (5 / (8 * (k : ℝ))) * H ≤ (z.factorization p₀ : ℝ) * Real.log (p₀ : ℝ) := by
        have hmul := (le_div_iff₀ hH_pos).mp hp₀_weight
        linarith only [hmul]
      have h2 : (z.factorization p₀ : ℝ) * Real.log (p₀ : ℝ) ≤
          (P : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k) * (Real.log (H + 2) + 2) ^ (3 : ℕ) := by
        have hLT3_nn : 0 ≤ LT ^ (3 : ℕ) := by positivity
        have hexp_le : Real.exp (1150 * ((((largeValPrimes (y * x) T).card : ℝ) + 1) *
            (Real.log (((largeValPrimes (y * x) T).card : ℝ) + 2) + L2R_plus))) ≤ Real.exp (1150 * M_k) :=
          Real.exp_le_exp.mpr (by linarith only [hM_yx])
        calc (z.factorization p₀ : ℝ) * Real.log (p₀ : ℝ) ≤ _ := hbp
          _ ≤ (P : ℝ) ^ (ε / 2) * (T : ℝ) ^ (2 : ℕ) * LT ^ (3 : ℕ) * Real.exp (1150 * M_k) * (Real.log (H + 2) + 2) ^ (3 : ℕ) := by
              refine mul_le_mul ?_ hlogH_mono (by
                have hmyx_ge1 : (1 : ℝ) ≤ max (y : ℝ) (x : ℝ) := le_trans (by exact_mod_cast hy) (le_max_left _ _)
                have h0 := Real.log_nonneg hmyx_ge1
                have h1 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (max (y : ℝ) (x : ℝ)) + 2)
                positivity) (by positivity)
              refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp₀_small (by positivity)) hLT3_nn
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (show (0 : ℝ) ≤ 8 * (k : ℝ) / 5 by positivity)
      have hsimp : (8 * (k : ℝ) / 5) * ((5 / (8 * (k : ℝ))) * H) = H := by field_simp [hk_p.ne']
      dsimp only [A]; linarith only [h3, hsimp]
    -- Verify `A * (log(H₀ + 2) + 2)^3 ≤ H₀` and apply `self_bootstrap_log_cube_lt`!
    have hH₀_ge_e8 : Real.exp 8 ≤ H₀ := by
      have hP20 : (1 : ℝ) ≤ (P : ℝ) ^ (20 * ε) := Real.one_le_rpow (by exact_mod_cast hP_ge1) (by positivity)
      have he : Real.exp 8 ≤ Real.exp (3000 * M_k) := Real.exp_le_exp.mpr (by linarith only [hM_ge1])
      dsimp only [H₀]
      calc Real.exp 8 = 1 * 1 * Real.exp 8 := by ring
        _ ≤ (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) :=
            mul_le_mul (mul_le_mul hP20 (by
              have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := one_le_pow₀ hT_r1
              have hLT6 : (1 : ℝ) ≤ LT ^ (6 : ℕ) := one_le_pow₀ (by linarith only [hLT_ge2])
              nlinarith only [hT2, hLT6]) (by norm_num) (by positivity)) he (Real.exp_pos 8).le (by positivity)
    have hbase : A * (Real.log (H₀ + 2) + 2) ^ (3 : ℕ) ≤ H₀ := by
      have hH₀_pos : 0 < H₀ := lt_of_lt_of_le (Real.exp_pos 8) hH₀_ge_e8
      have hH₀_ge2 : (2 : ℝ) ≤ H₀ := le_trans (by have := Real.add_one_le_exp 8; linarith) hH₀_ge_e8
      have hlogH₀_le : Real.log (H₀ + 2) + 2 ≤ 10 * (P : ℝ) ^ (ε / 20) * LT * Real.exp (10 * M_k) := by
        have h1 : Real.log (H₀ + 2) ≤ Real.log 2 + Real.log H₀ := by
          have := Real.log_le_log (by linarith only [hH₀_pos]) (by linarith only [hH₀_ge2] : H₀ + 2 ≤ 2 * H₀)
          rwa [Real.log_mul (by norm_num) hH₀_pos.ne'] at this
        have hlogH₀_eq : Real.log H₀ = 20 * ε * Real.log (P : ℝ) + 2 * Real.log (T : ℝ) + 6 * Real.log LT + 3000 * M_k := by
          dsimp only [H₀]
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
              Real.log_mul (Real.rpow_pos_of_pos hP_pos _).ne' (by positivity),
              Real.log_mul (pow_pos (by exact_mod_cast hT : (0 : ℝ) < (T : ℝ)) 2).ne' (by positivity),
              Real.log_rpow hP_pos, Real.log_pow, Real.log_pow, Real.log_exp]
          push_cast; ring
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        have hpart1 : 3 + 20 * ε * Real.log (P : ℝ) ≤ 5 * (P : ℝ) ^ (ε / 20) := by
          have hlogP_ge2 : (2 : ℝ) ≤ Real.log (P : ℝ) := by
            have hexp := cube_div_six_le_exp (by linarith only [hL2P_ge15])
            have hsq : (10 : ℝ) ^ 30 ≤ L2P ^ (2 : ℕ) := by nlinarith only [hL2P_ge15]
            have hcb : (10 : ℝ) ^ 45 ≤ L2P ^ (3 : ℕ) := by
              rw [show L2P ^ (3 : ℕ) = L2P ^ (2 : ℕ) * L2P by ring]; nlinarith only [hsq, hL2P_ge15]
            linarith only [hlogP_ge, hexp, hcb]
          have hlp_le10 : Real.log (P : ℝ) ≤ (Real.log (P : ℝ)) ^ (10 : ℕ) := by
            have h1 := pow_le_pow_right₀ (show (1 : ℝ) ≤ Real.log (P : ℝ) by linarith only [hlogP_ge2]) (by norm_num : 1 ≤ 10)
            simpa only [pow_one] using h1
          have hP20_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ (ε / 20) := Real.one_le_rpow (by exact_mod_cast hP_ge1) (by positivity)
          have h20 : 20 * ε * Real.log (P : ℝ) ≤ 2 * (P : ℝ) ^ (ε / 20) := by
            have : 20 * ε ≤ 2 := by linarith only [hε_big]
            nlinarith only [this, hlp_le10, hlogP10_le, hlogP_pos]
          linarith only [h20, hP20_ge1]
        have hpart2 : 2 * Real.log (T : ℝ) + 6 * Real.log LT ≤ 8 * LT := by
          have hlogT : Real.log (T : ℝ) ≤ LT := by
            have h1 := Real.log_le_log (by exact_mod_cast hT : (0 : ℝ) < (T : ℝ)) (by linarith : (T : ℝ) ≤ (T : ℝ) + 2)
            dsimp only [LT]; linarith only [h1]
          have hlogLT : Real.log LT ≤ LT := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < LT by linarith only [hLT_ge2]); linarith only [this]
          linarith only [hlogT, hlogLT]
        have hpart3 : 3000 * M_k ≤ Real.exp (10 * M_k) := by
          have he10 : (20000 : ℝ) ≤ Real.exp 10 := by
            have h2 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h10 := pow_le_pow_left₀ (by norm_num) h2 10
            rw [← Real.exp_natCast_mul] at h10
            push_cast at h10; norm_num at h10 ⊢; linarith only [h10]
          have hsplit : Real.exp (10 * M_k) = Real.exp 10 * Real.exp (10 * (M_k - 1)) := by
            rw [← Real.exp_add]; congr 1; ring
          have htail : M_k ≤ Real.exp (10 * (M_k - 1)) := by
            have hlin := Real.add_one_le_exp (10 * (M_k - 1))
            linarith only [hlin, hM_ge1]
          rw [hsplit]; nlinarith only [he10, htail, hM_ge1]
        have hP20_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ (ε / 20) := Real.one_le_rpow (by exact_mod_cast hP_ge1) (by positivity)
        have hexp_ge1 : (1 : ℝ) ≤ Real.exp (10 * M_k) := Real.one_le_exp (by linarith only [hM_ge1])
        have hcomb1 : 5 * (P : ℝ) ^ (ε / 20) ≤ 5 * (P : ℝ) ^ (ε / 20) * LT * Real.exp (10 * M_k) := by
          have h1 : (1 : ℝ) ≤ LT * Real.exp (10 * M_k) := by nlinarith only [hLT_ge2, hexp_ge1]
          nlinarith only [h1, hP20_ge1]
        have hcomb2 : 8 * LT ≤ 4 * (P : ℝ) ^ (ε / 20) * LT * Real.exp (10 * M_k) := by
          have h2 : (2 : ℝ) ≤ (P : ℝ) ^ (ε / 20) * Real.exp (10 * M_k) := by
            have he10 : (2 : ℝ) ≤ Real.exp (10 * M_k) := by
              have := Real.add_one_le_exp (10 * M_k); linarith only [this, hM_ge1]
            nlinarith only [hP20_ge1, he10]
          nlinarith only [h2, hLT_ge2]
        have hcomb3 : Real.exp (10 * M_k) ≤ 1 * (P : ℝ) ^ (ε / 20) * LT * Real.exp (10 * M_k) := by
          have h1 : (1 : ℝ) ≤ (P : ℝ) ^ (ε / 20) * LT := by nlinarith only [hP20_ge1, hLT_ge2]
          nlinarith only [h1, hexp_ge1]
        linarith only [h1, hlogH₀_eq, hlog2, hpart1, hpart2, hpart3, hcomb1, hcomb2, hcomb3]
      have hcube : (Real.log (H₀ + 2) + 2) ^ (3 : ℕ) ≤ 1000 * (P : ℝ) ^ (3 * ε / 20) * LT ^ (3 : ℕ) * Real.exp (30 * M_k) := by
        have hnn : 0 ≤ Real.log (H₀ + 2) + 2 := by
          have := Real.log_nonneg (by linarith only [hH₀_pos] : (1 : ℝ) ≤ H₀ + 2); linarith
        have h1 := pow_le_pow_left₀ hnn hlogH₀_le 3
        rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ (ε / 20)) 3,
            ← Real.rpow_mul hP_pos.le, ← Real.exp_natCast_mul] at h1
        have hrew : (10 : ℝ) ^ (3 : ℕ) * (P : ℝ) ^ (ε / 20 * ((3 : ℕ) : ℝ)) * LT ^ (3 : ℕ) *
            Real.exp (((3 : ℕ) : ℝ) * (10 * M_k)) =
            1000 * (P : ℝ) ^ (3 * ε / 20) * LT ^ (3 : ℕ) * Real.exp (30 * M_k) := by
          push_cast; norm_num; ring_nf
        linarith only [h1, hrew]
      have hfactor_exp : (8 * (k : ℝ) / 5) * 1000 * Real.exp (1150 * M_k) * Real.exp (30 * M_k) ≤ Real.exp (3000 * M_k) := by
        have hk_le : (k : ℝ) ≤ Real.exp M_k := by
          have h1 : Real.log ((k : ℝ) + 2) ≤ M_k := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            dsimp only [M_k]; nlinarith only [hk1, hlk2_gt, hL2R_gt]
          have h2 := Real.exp_le_exp.mpr h1
          rw [Real.exp_log (by positivity)] at h2; linarith only [h2]
        have h1600 : (1600 : ℝ) ≤ Real.exp (1819 * M_k) := by
          have := Real.add_one_le_exp (1819 * M_k); linarith only [this, hM_ge1]
        calc (8 * (k : ℝ) / 5) * 1000 * Real.exp (1150 * M_k) * Real.exp (30 * M_k)
            = 1600 * (k : ℝ) * (Real.exp (1150 * M_k) * Real.exp (30 * M_k)) := by ring
          _ ≤ Real.exp (1819 * M_k) * Real.exp M_k * (Real.exp (1150 * M_k) * Real.exp (30 * M_k)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h1600 hk_le (Nat.cast_nonneg k) (Real.exp_pos _).le) (by positivity)
          _ = Real.exp (3000 * M_k) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hP_exp_le : (P : ℝ) ^ (ε / 2) * (P : ℝ) ^ (3 * ε / 20) ≤ (P : ℝ) ^ (20 * ε) := by
        rw [← Real.rpow_add hP_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hP_ge1) (by linarith only [hε_pos])
      calc A * (Real.log (H₀ + 2) + 2) ^ (3 : ℕ)
          ≤ A * (1000 * (P : ℝ) ^ (3 * ε / 20) * LT ^ (3 : ℕ) * Real.exp (30 * M_k)) :=
            mul_le_mul_of_nonneg_left hcube (by dsimp only [A]; positivity)
        _ = ((P : ℝ) ^ (ε / 2) * (P : ℝ) ^ (3 * ε / 20)) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) *
            ((8 * (k : ℝ) / 5) * 1000 * Real.exp (1150 * M_k) * Real.exp (30 * M_k)) := by
            dsimp only [A]; ring
        _ ≤ (P : ℝ) ^ (20 * ε) * ((T : ℝ) ^ (2 : ℕ) * LT ^ (6 : ℕ)) * Real.exp (3000 * M_k) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hP_exp_le (by positivity)) hfactor_exp (by positivity) (by positivity)
    have hstrict := self_bootstrap_log_cube_lt (by dsimp only [A]; positivity) hH₀_ge_e8 hH_gt_H₀ hbase
    linarith only [hH_le_A, hstrict]
  -- Subcase 3b: `P^(ε/2) < p₀` -> Theorem 109.2 (`bundled_multiscale_sheared_prime_kill`) gives `False`!
  push Not at hp₀_small
  have hxy_sum : (7 / 4 : ℝ) * H ≤ Real.log (x : ℝ) + Real.log (y : ℝ) := by linarith only [hx_ge, hy_ge, hH_pos]
  have hgap_xy : |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ H / 400 := by
    rw [abs_le]; constructor <;> linarith only [hx_le_H, hy_le_H, hx_ge, hy_ge]
  have ⟨hg1, hg2, hg3, hg4⟩ :=
    subcase3b_four_goals (R := rad (x * y * z)) (k := k) (P := P) (T := T)
      (H := H) (γ := ((z.factorization p₀ : ℝ) * Real.log (p₀ : ℝ)) / H)
      hT hk_ge1 hP_ge2 (by rw [hR_xyz]; exact hL1R_pos) hL2P_ge15 hε_big hlogP_ge hlogP10_le
      heps2_logP hp₀_weight (by dsimp only; rw [hR_xyz]; exact hH_gt_H₀)
  exact bundled_multiscale_sheared_prime_kill hx hy hz hcop_xy hcop_xz hcop_yz hrel hT hk_ge1 hP_ge2
    hε_pos hε_big hH_pos (by rw [hR_xyz]; exact hH_le_R) hx_le_H hy_le_H hxy_sum hgap_xy
    hp₀_pf hp₀_le_P hp₀_small hSxy_card_le hp₀_weight hp₀_le1 hP_eps2 hg1 hg2 hg3 hg4

/-- **따름정리 111.2 (`unconditional_polylog_abc_of_superpolylog_Pstar` — 초-다항로그 $P^*$ 영역에서의 순수 다항로그 `abc`)**:
$P^*_{>T}(a, b, c) \le \exp\!\Bigl(\frac{\log_2(P^* + 2) \cdot \log(\log R + 2)}{(\log(k + 3) + \log_3(P^* + 2))^3}\Bigr)$이면
부다항식 $P^*$ 인자가 $(\log R + 2)^{C_P}$로 흡수되어 **순수 다항로그 `abc` 상계**가 성립한다! -/
theorem unconditional_polylog_abc_of_superpolylog_Pstar :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ {a b c T : ℕ}, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c → 1 ≤ T →
        let R : ℕ := rad (a * b * c)
        let k : ℕ := (largeValPrimes (a * b * c) T).card
        let P : ℕ := minTripleMaxHighValPrime a b c T
        Real.log ((P : ℝ) + 2) *
            ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2)) ≤
          Real.log (Real.log (R : ℝ) + 2) →
        Real.log (c : ℝ) ≤
          (Real.log (R : ℝ) + 2) ^ C_P *
          ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ)) *
          Real.exp (3000 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) := by
  obtain ⟨C_P, hCP_pos, hmain⟩ := unconditional_subpolynomial_Pstar_minimax_abc
  refine ⟨C_P, hCP_pos, ?_⟩
  intro a b c T ha hb hcop habc hT R k P hP_super
  have h1 := hmain ha hb hcop habc hT
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hL1R_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast rad_pos (a * b * c))
  have hL1R2_pos : 0 < Real.log (R : ℝ) + 2 := by linarith only [hL1R_nn]
  have hexp_le : Real.exp (C_P * Real.log ((P : ℝ) + 2) *
      ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2))) ≤
      (Real.log (R : ℝ) + 2) ^ C_P := by
    rw [Real.rpow_def_of_pos hL1R2_pos, mul_comm (Real.log (Real.log (R : ℝ) + 2)) C_P]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hP_super hCP_pos.le
    linarith only [this, show C_P * (Real.log ((P : ℝ) + 2) *
      ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2))) =
      C_P * Real.log ((P : ℝ) + 2) *
      ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2)) by ring]
  have hTL_nn : 0 ≤ (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (6 : ℕ) := by
    have : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
    positivity
  exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le hTL_nn) (Real.exp_pos _).le)

/-- 보조정리: $x \mapsto \frac{\log(x + 2) (\log(k + 3) + \log_3(x + 2))^3}{\log_2(x + 2)}$가
    $1 \le x \le y$에 대해 단일 상수 배수 이내로 단조 상계됨 ($P \le P^+(S_0)$ 대입용). -/
private lemma subpoly_P_factor_le_of_le {P Q k : ℕ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    Real.log ((P : ℝ) + 2) * ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2)) ≤
      4 * Real.log ((Q : ℝ) + 2) * ((Real.log ((k : ℝ) + 3) + log3R ((Q : ℝ) + 2)) ^ (3 : ℕ) / log2R ((Q : ℝ) + 2)) := by
  have hPQ_r : (P : ℝ) + 2 ≤ (Q : ℝ) + 2 := by
    have : (P : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hPQ
    linarith
  have hL1P_ge1 : (1 : ℝ) ≤ Real.log ((P : ℝ) + 2) := by
    have h1 : Real.exp 1 ≤ (P : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
  have hL1_mono : Real.log ((P : ℝ) + 2) ≤ Real.log ((Q : ℝ) + 2) := Real.log_le_log (by positivity) hPQ_r
  have hL2_mono : log2R ((P : ℝ) + 2) ≤ log2R ((Q : ℝ) + 2) := by
    dsimp only [log2R]
    exact Real.log_le_log (by positivity) (max_le_max le_rfl hL1_mono)
  have hL3_mono : log3R ((P : ℝ) + 2) ≤ log3R ((Q : ℝ) + 2) := by
    dsimp only [log3R]
    exact Real.log_le_log (by positivity) (max_le_max le_rfl hL2_mono)
  have hL2P_gt1 : 1 < log2R ((P : ℝ) + 2) := log2R_gt_one_sharp ((P : ℝ) + 2)
  have hL2Q_gt1 : 1 < log2R ((Q : ℝ) + 2) := log2R_gt_one_sharp ((Q : ℝ) + 2)
  have hD_mono : (Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) ≤
      (Real.log ((k : ℝ) + 3) + log3R ((Q : ℝ) + 2)) ^ (3 : ℕ) := by
    have hnn : 0 ≤ Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2) := by
      have h1 : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have h2 := log3R_gt_one_sharp ((P : ℝ) + 2); linarith only [h1, h2]
    exact pow_le_pow_left₀ hnn (by linarith only [hL3_mono]) 3
  -- Key elementary monotonicity: `x / log(max 3 x) ≤ 4 * y / log(max 3 y)` for `1 ≤ x ≤ y`!
  have hdiv_mono : Real.log ((P : ℝ) + 2) / log2R ((P : ℝ) + 2) ≤
      4 * (Real.log ((Q : ℝ) + 2) / log2R ((Q : ℝ) + 2)) := by
    set x := Real.log ((P : ℝ) + 2)
    set y := Real.log ((Q : ℝ) + 2)
    have hx1 : 1 ≤ x := hL1P_ge1
    have hxy : x ≤ y := hL1_mono
    by_cases hy3 : y ≤ 3
    · have hx3 : x ≤ 3 := le_trans hxy hy3
      have heq1 : log2R ((P : ℝ) + 2) = Real.log 3 := by dsimp only [log2R]; rw [max_eq_left hx3]
      have heq2 : log2R ((Q : ℝ) + 2) = Real.log 3 := by dsimp only [log2R]; rw [max_eq_left hy3]
      rw [heq1, heq2]
      have h1 := div_le_div_of_nonneg_right hxy (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
      have hnn : 0 ≤ y / Real.log 3 := div_nonneg (by linarith only [hx1, hxy]) (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
      linarith only [h1, hnn]
    · push Not at hy3
      have hL2Q_eq : log2R ((Q : ℝ) + 2) = Real.log y := by dsimp only [log2R]; rw [max_eq_right hy3.le]
      rw [hL2Q_eq]
      -- For `3 < y`, `x / log(max 3 x) ≤ 4 * y / log y`:
      -- Note `log y ≤ log x + log(y/x) ≤ log(max 3 x) + (y/x - 1)`!
      -- Hence `x * log y ≤ x * log(max 3 x) + (y - x) ≤ y * log(max 3 x) + y ≤ 4 * y * log(max 3 x)`!
      rw [div_le_iff₀ (by linarith only [hL2P_gt1]),
          show 4 * (y / Real.log y) * log2R ((P : ℝ) + 2) = (4 * y * log2R ((P : ℝ) + 2)) / Real.log y by ring,
          le_div_iff₀ (Real.log_pos (by linarith only [hy3]))]
      have hlogy : Real.log y = Real.log x + Real.log (y / x) := by
        rw [Real.log_div (by linarith only [hx1, hxy]) (by linarith only [hx1])]; ring
      have hlogx_le : Real.log x ≤ log2R ((P : ℝ) + 2) := by
        dsimp only [log2R]; exact Real.log_le_log (by linarith only [hx1]) (le_max_right _ _)
      have hlograt : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hx_mul : x * Real.log (y / x) ≤ y - x := by
        have := mul_le_mul_of_nonneg_left hlograt (by linarith only [hx1] : 0 ≤ x)
        have hrew : x * (y / x - 1) = y - x := by field_simp [(by linarith only [hx1] : x ≠ 0)]
        linarith only [this, hrew]
      have hx_logx : x * Real.log x ≤ y * log2R ((P : ℝ) + 2) :=
        mul_le_mul hxy hlogx_le (Real.log_nonneg hx1) (by linarith only [hx1, hxy])
      have hy_le : y ≤ y * log2R ((P : ℝ) + 2) := by nlinarith only [hL2P_gt1, hy3]
      have hx_eq : x * Real.log y = x * Real.log x + x * Real.log (y / x) := by rw [hlogy]; ring
      linarith only [hx_eq, hx_logx, hx_mul, hy_le, hx1, hy3]
  have h1 := mul_le_mul hdiv_mono hD_mono (by
    have h1 : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h2 := log3R_gt_one_sharp ((P : ℝ) + 2)
    positivity) (by
    have hL1Q_nn : 0 ≤ Real.log ((Q : ℝ) + 2) := by linarith only [hL1P_ge1, hL1_mono]
    have hL2Q_pos : 0 < log2R ((Q : ℝ) + 2) := by linarith only [hL2Q_gt1]
    positivity)
  have hrewL : Real.log ((P : ℝ) + 2) * ((Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P : ℝ) + 2)) =
      (Real.log ((P : ℝ) + 2) / log2R ((P : ℝ) + 2)) * (Real.log ((k : ℝ) + 3) + log3R ((P : ℝ) + 2)) ^ (3 : ℕ) := by ring
  have hrewR : 4 * Real.log ((Q : ℝ) + 2) * ((Real.log ((k : ℝ) + 3) + log3R ((Q : ℝ) + 2)) ^ (3 : ℕ) / log2R ((Q : ℝ) + 2)) =
      (4 * (Real.log ((Q : ℝ) + 2) / log2R ((Q : ℝ) + 2))) * (Real.log ((k : ℝ) + 3) + log3R ((Q : ℝ) + 2)) ^ (3 : ℕ) := by ring
  linarith only [h1, hrewL, hrewR]

set_option maxHeartbeats 1200000 in
/-- **주 정리 111.3 (`unconditional_uniform_genus_cmTwist_subpoly_largestPrime` — 모듈 95의 지수적 업그레이드!!)**:
절대 상수 $C_P' > 0$가 존재하여, 임의의 종수 $p \ge 1$, 임의의 $d \ge 1$, 임의의 $S_0 \ge 1$에 대해
CM 비틀림 곡선 $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 모든 $S_0$-단위 유리점 $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t > 0$)에서,
모듈 95의 선형 최대 소인수 앞인자 $P^+(S_0)$를 **부다항식** $(P^+(S_0))^{o(1)}$로 지수적으로 압축한다!
$$\log(u.\mathrm{den}) \;\le\; \exp\!\left(C_P' \cdot \frac{\log(P^+(S_0) + 2) \cdot (\log(k_0 + 3) + \log_3(P^+(S_0) + 2))^3}{\log_2(P^+(S_0) + 2)}\right) \cdot
  \exp\!\Bigl(3100 \cdot (k_0 + 1) \cdot \bigl(\log(k_0 + 2) + \log(\log(2 d S_0) + 2)\bigr)\Bigr)!$$ -/
theorem unconditional_uniform_genus_cmTwist_subpoly_largestPrime :
    ∃ C_P' : ℝ, 0 < C_P' ∧
      ∀ {p d S₀ : ℕ}, 1 ≤ p → 1 ≤ d → 1 ≤ S₀ →
        ∀ {u t : ℚ}, u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 → 0 < t →
          (∀ ℓ : ℕ, Nat.Prime ℓ → (ℓ ∣ t.num.natAbs ∨ ℓ ∣ t.den) → ℓ ∣ S₀) →
          let k₀ : ℕ := S₀.primeFactors.card + omegaSquarefull d
          let P₀ : ℕ := maxPrimeFactor S₀
          Real.log (u.den : ℝ) ≤
            Real.exp (C_P' * Real.log ((P₀ : ℝ) + 2) *
              ((Real.log ((k₀ : ℝ) + 3) + log3R ((P₀ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P₀ : ℝ) + 2))) *
            Real.exp (3100 * (((k₀ : ℝ) + 1) * (Real.log ((k₀ : ℝ) + 2) + Real.log (Real.log ((2 * d * S₀ : ℕ) : ℝ) + 2)))) := by
  obtain ⟨C_P, hCP_pos, hmain⟩ := unconditional_subpolynomial_Pstar_minimax_abc
  refine ⟨4 * C_P, by positivity, ?_⟩
  intro p d S₀ _hp hd hS₀ u t hcurve ht_pos hS k₀ P₀
  set R₀ : ℕ := 2 * d * S₀
  set M₀ : ℝ := ((k₀ : ℝ) + 1) * (Real.log ((k₀ : ℝ) + 2) + Real.log (Real.log (R₀ : ℝ) + 2))
  have hR₀_ge2 : 2 ≤ R₀ := by dsimp only [R₀]; nlinarith only [hd, hS₀]
  have hM₀_ge1 : (1 : ℝ) ≤ M₀ := by
    have hL1 : (1 / 2 : ℝ) < Real.log (R₀ : ℝ) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hR₀_ge2 : (2 : ℝ) ≤ (R₀ : ℝ))
      linarith [Real.log_two_gt_d9]
    have hL2 : (1 / 2 : ℝ) < Real.log (Real.log (R₀ : ℝ) + 2) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith only [hL1] : (2 : ℝ) ≤ Real.log (R₀ : ℝ) + 2)
      linarith [Real.log_two_gt_d9]
    have hlk : (1 / 2 : ℝ) < Real.log ((k₀ : ℝ) + 2) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (by linarith [Nat.cast_nonneg (α := ℝ) k₀] : (2 : ℝ) ≤ (k₀ : ℝ) + 2)
      linarith [Real.log_two_gt_d9]
    have hk1 : (1 : ℝ) ≤ (k₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
    dsimp only [M₀]; nlinarith only [hk1, hlk, hL2]
  have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
  have hu_sq_lt : u ^ 2 < 1 := by
    have h4dt : 0 < 4 * (d : ℚ) * t ^ p := by positivity
    linarith only [hcurve, h4dt]
  set q : ℕ := u.den
  set r : ℕ := u.num.natAbs
  have hq_pos : 1 ≤ q := u.den_pos
  have hr_lt_q : r < q := by
    have hq_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_pos
    have hu_eq : u ^ 2 = ((r : ℚ) / (q : ℚ)) ^ 2 := by
      have h1 : (u.num : ℚ) ^ 2 = (r : ℚ) ^ 2 := by
        have hz : (u.num : ℤ) ^ 2 = (r : ℤ) ^ 2 := (Int.natAbs_sq u.num).symm
        exact_mod_cast hz
      calc u ^ 2 = ((u.num : ℚ) / (q : ℚ)) ^ 2 := by rw [Rat.num_div_den u]
        _ = (u.num : ℚ) ^ 2 / (q : ℚ) ^ 2 := div_pow _ _ 2
        _ = (r : ℚ) ^ 2 / (q : ℚ) ^ 2 := by rw [h1]
        _ = ((r : ℚ) / (q : ℚ)) ^ 2 := (div_pow _ _ 2).symm
    rw [hu_eq, div_pow, div_lt_one (pow_pos hq_q 2)] at hu_sq_lt
    have hr2_lt : r ^ 2 < q ^ 2 := by exact_mod_cast hu_sq_lt
    nlinarith only [hr2_lt]
  have hrq_cop : r.Coprime q := u.reduced
  set g : ℕ := Nat.gcd (q - r) (q + r)
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd_2q : g ∣ 2 * q := by
    have h1 := Nat.gcd_dvd_left (q - r) (q + r)
    have h2 := Nat.gcd_dvd_right (q - r) (q + r)
    have hsum : (q - r) + (q + r) = 2 * q := by omega
    rw [← hsum]; exact Nat.dvd_add h1 h2
  have hg_le2 : g ≤ 2 := by
    have hsub : (q + r) - (q - r) = 2 * r := by omega
    have hg_dvd_2r : g ∣ 2 * r := by
      rw [← hsub]; exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_dvd_gcd : g ∣ Nat.gcd (2 * r) (2 * q) := Nat.dvd_gcd hg_dvd_2r hg_dvd_2q
    rw [Nat.gcd_mul_left, hrq_cop.gcd_eq_one, mul_one] at hg_dvd_gcd
    exact Nat.le_of_dvd (by norm_num) hg_dvd_gcd
  set a : ℕ := (q - r) / g
  set b : ℕ := (q + r) / g
  set c : ℕ := (2 * q) / g
  have hga : g * a = q - r := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = q + r := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgc : g * c = 2 * q := Nat.mul_div_cancel' hg_dvd_2q
  have hqr_sub : 1 ≤ q - r := by omega
  have hqr_sum : (q - r) + (q + r) = 2 * q := by omega
  have ha : 1 ≤ a := by nlinarith only [hga, hqr_sub, hg_pos]
  have hb : 1 ≤ b := by nlinarith only [hgb, hq_pos, hg_pos]
  have habc : a + b = c := by nlinarith only [hga, hgb, hgc, hqr_sum, hg_pos]
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq_le_c : q ≤ c := by nlinarith only [hgc, hg_le2, hg_pos]
  have hdioph : a * b * t.den ^ p = c ^ 2 * d * t.num.natAbs ^ p := by
    have h4ab_c2 : 4 * (a : ℚ) * (b : ℚ) / (c : ℚ) ^ 2 = 4 * (d : ℚ) * t ^ p := by
      have h1 : 4 * (a : ℚ) * (b : ℚ) / (c : ℚ) ^ 2 = 1 - u ^ 2 := by
        have hq_q : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
        have hg_q : (g : ℚ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
        have hga_q : (g : ℚ) * (a : ℚ) = (q : ℚ) - (r : ℚ) := by
          have h : (g * a : ℕ) + r = q := by omega
          have hq' : ((g * a + r : ℕ) : ℚ) = (q : ℚ) := by exact_mod_cast h
          push_cast at hq'; linarith only [hq']
        have hgb_q : (g : ℚ) * (b : ℚ) = (q : ℚ) + (r : ℚ) := by exact_mod_cast hgb
        have hgc_q : (g : ℚ) * (c : ℚ) = 2 * (q : ℚ) := by exact_mod_cast hgc
        have hu_sq : u ^ 2 = (r : ℚ) ^ 2 / (q : ℚ) ^ 2 := by
          have h1 : (u.num : ℚ) ^ 2 = (r : ℚ) ^ 2 := by exact_mod_cast (Int.natAbs_sq u.num).symm
          calc u ^ 2 = ((u.num : ℚ) / (q : ℚ)) ^ 2 := by rw [Rat.num_div_den u]
            _ = (u.num : ℚ) ^ 2 / (q : ℚ) ^ 2 := div_pow _ _ 2
            _ = (r : ℚ) ^ 2 / (q : ℚ) ^ 2 := by rw [h1]
        rw [hu_sq]; field_simp [hq_q, hc_q]
        have hmul : (g : ℚ) ^ 2 * (4 * (a : ℚ) * (b : ℚ) * (q : ℚ) ^ 2) =
            (g : ℚ) ^ 2 * ((c : ℚ) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2)) := by
          calc (g : ℚ) ^ 2 * (4 * (a : ℚ) * (b : ℚ) * (q : ℚ) ^ 2)
              = 4 * ((g : ℚ) * (a : ℚ)) * ((g : ℚ) * (b : ℚ)) * (q : ℚ) ^ 2 := by ring
            _ = 4 * ((q : ℚ) - (r : ℚ)) * ((q : ℚ) + (r : ℚ)) * (q : ℚ) ^ 2 := by rw [hga_q, hgb_q]
            _ = (2 * (q : ℚ)) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2) := by ring
            _ = ((g : ℚ) * (c : ℚ)) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2) := by rw [← hgc_q]
            _ = (g : ℚ) ^ 2 * ((c : ℚ) ^ 2 * ((q : ℚ) ^ 2 - (r : ℚ) ^ 2)) := by ring
        exact mul_left_cancel₀ (pow_ne_zero 2 hg_q) hmul
      linarith only [h1, hcurve]
    have ht_eq : t = (t.num.natAbs : ℚ) / (t.den : ℚ) := by
      have h2 : (t.num : ℚ) = (t.num.natAbs : ℚ) := by
        have hz : (t.num : ℤ) = (t.num.natAbs : ℤ) := (Int.natAbs_of_nonneg ht_num_pos.le).symm
        simpa using congrArg (Int.cast : ℤ → ℚ) hz
      conv_lhs => rw [← Rat.num_div_den t]
      rw [h2]
    rw [ht_eq, div_pow] at h4ab_c2
    have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
    have htd_q : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
    have hcross_q : (a : ℚ) * (b : ℚ) * (t.den : ℚ) ^ p = (c : ℚ) ^ 2 * (d : ℚ) * (t.num.natAbs : ℚ) ^ p := by
      field_simp [hc_q, htd_q] at h4ab_c2; linarith only [h4ab_c2]
    exact_mod_cast hcross_q
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := coprime_b_c_of_add hcop habc
  have hab_cop_c2 : (a * b).Coprime (c ^ 2) := (hac.mul_left hbc).pow_right 2
  have hc2_dvd_tden : c ^ 2 ∣ t.den ^ p := by
    have h1 : c ^ 2 ∣ a * b * t.den ^ p := ⟨d * t.num.natAbs ^ p, by rw [hdioph]; ring⟩
    exact hab_cop_c2.symm.dvd_of_dvd_mul_left h1
  have hprime_c_dvd_S₀ : ∀ ℓ : ℕ, ℓ ∈ c.primeFactors → ℓ ∣ S₀ := by
    intro ℓ hℓ
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have hℓ_c2 : ℓ ∣ c ^ 2 := dvd_pow (Nat.dvd_of_mem_primeFactors hℓ) (by norm_num)
    have hℓ_td : ℓ ∣ t.den := hℓ_pr.dvd_of_dvd_pow (dvd_trans hℓ_c2 hc2_dvd_tden)
    exact hS ℓ hℓ_pr (Or.inr hℓ_td)
  have hPc_le_PS₀ : maxHighValPrime c 1 ≤ P₀ := by
    refine le_trans (maxHighValPrime_le_maxPrimeFactor c 1) ?_
    refine max_le (one_le_maxPrimeFactor S₀) ?_
    refine le_trans (Finset.sup_mono ?_) (le_max_right _ _)
    intro ℓ hℓ
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hℓ, hprime_c_dvd_S₀ ℓ hℓ, by omega⟩
  have hrad_le_self : ∀ {m : ℕ}, 1 ≤ m → rad m ≤ m := by
    intro m hm
    have hfac := Nat.prod_primeFactors_pow_factorization (by omega : m ≠ 0)
    calc rad m = ∏ p ∈ m.primeFactors, p ^ 1 := by simp [rad]
      _ ≤ ∏ p ∈ m.primeFactors, p ^ (m.factorization p) :=
          Finset.prod_le_prod' fun p hp =>
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
              (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
      _ = m := hfac.symm
  have hrad_abc_le_R₀ : rad (a * b * c) ≤ R₀ := by
    have hsub : (a * b * c).primeFactors ⊆ R₀.primeFactors := by
      intro ℓ hℓ
      have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
      have hℓ_abc : ℓ ∣ a * b * c := Nat.dvd_of_mem_primeFactors hℓ
      have hℓ_R₀ : ℓ ∣ R₀ := by
        rcases hℓ_pr.dvd_mul.mp hℓ_abc with hℓ_ab | hℓ_c
        · have hℓ_rhs : ℓ ∣ c ^ 2 * d * t.num.natAbs ^ p := by
            rw [← hdioph]; exact dvd_mul_of_dvd_left hℓ_ab _
          rcases hℓ_pr.dvd_mul.mp hℓ_rhs with hℓ_c2d | hℓ_tnp
          · rcases hℓ_pr.dvd_mul.mp hℓ_c2d with hℓ_c2 | hℓ_d
            · have hℓ_c' : ℓ ∣ c := hℓ_pr.dvd_of_dvd_pow hℓ_c2
              exact dvd_mul_of_dvd_right (hprime_c_dvd_S₀ ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c', by omega⟩)) (2 * d)
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hℓ_d 2) S₀
          · have hℓ_tn : ℓ ∣ t.num.natAbs := hℓ_pr.dvd_of_dvd_pow hℓ_tnp
            exact dvd_mul_of_dvd_right (hS ℓ hℓ_pr (Or.inl hℓ_tn)) (2 * d)
        · exact dvd_mul_of_dvd_right (hprime_c_dvd_S₀ ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c, by omega⟩)) (2 * d)
      exact Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_R₀, by omega⟩
    have hdvd : rad (a * b * c) ∣ rad R₀ := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact le_trans (Nat.le_of_dvd (rad_pos R₀) hdvd) (hrad_le_self (by omega))
  have hsq_sub : largeValPrimes (a * b * c) 1 ⊆ S₀.primeFactors ∪ squarefullPrimes d := by
    intro ℓ hℓ
    rcases Finset.mem_filter.mp hℓ with ⟨hℓ_abc, hval_gt1⟩
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ_abc
    by_cases hℓ_c : ℓ ∣ c
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨hℓ_pr, hprime_c_dvd_S₀ ℓ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_c, by omega⟩), by omega⟩)
    · have hc0 : c ≠ 0 := by omega
      have hab0 : a * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      have hvc0 : c.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hℓ_c
      have hvab_ge2 : 2 ≤ (a * b).factorization ℓ := by
        rw [Nat.factorization_mul hab0 hc0] at hval_gt1
        simp only [Finsupp.coe_add, Pi.add_apply, hvc0, add_zero] at hval_gt1; omega
      have ht_num_ne0 : t.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ht_num_pos.ne'
      have hv_eq : (a * b).factorization ℓ + p * t.den.factorization ℓ =
          d.factorization ℓ + p * t.num.natAbs.factorization ℓ := by
        have h1 := congrArg (fun m : ℕ => m.factorization ℓ) hdioph
        rw [Nat.factorization_mul hab0 (pow_ne_zero p t.den_nz),
            Nat.factorization_mul (Nat.mul_ne_zero (pow_ne_zero 2 hc0) (by omega)) (pow_ne_zero p ht_num_ne0),
            Nat.factorization_mul (pow_ne_zero 2 hc0) (by omega),
            Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow] at h1
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hvc0, mul_zero, zero_add] at h1
        exact h1
      by_cases htn : 1 ≤ t.num.natAbs.factorization ℓ
      · have hℓ_tn : ℓ ∣ t.num.natAbs := (hℓ_pr.dvd_iff_one_le_factorization ht_num_ne0).mpr htn
        exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hℓ_pr, hS ℓ hℓ_pr (Or.inl hℓ_tn), by omega⟩)
      · have htn0 : t.num.natAbs.factorization ℓ = 0 := by omega
        have hvd_ge2 : 2 ≤ d.factorization ℓ := by rw [htn0, mul_zero, add_zero] at hv_eq; omega
        have hℓ_d : ℓ ∣ d := (hℓ_pr.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_d, by omega⟩, by omega⟩)
  have hk_le_k₀ : (largeValPrimes (a * b * c) 1).card ≤ k₀ :=
    le_trans (Finset.card_le_card hsq_sub) (Finset.card_union_le _ _)
  have hsym := hmain ha hb hcop habc (T := 1) le_rfl
  have hlogq_le_logc : Real.log (q : ℝ) ≤ Real.log (c : ℝ) :=
    Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_le_c)
  have hmin_le_P₀ : minTripleMaxHighValPrime a b c 1 ≤ P₀ :=
    le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) hPc_le_PS₀
  have hP_sub_le :
      C_P * Real.log ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2) *
        ((Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 3) + log3R ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2)) ^ (3 : ℕ) /
          log2R ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2)) ≤
      (4 * C_P) * Real.log ((P₀ : ℝ) + 2) *
        ((Real.log ((k₀ : ℝ) + 3) + log3R ((P₀ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P₀ : ℝ) + 2)) := by
    have h1 := subpoly_P_factor_le_of_le (k := (largeValPrimes (a * b * c) 1).card)
      (one_le_minTripleMaxHighValPrime a b c 1) hmin_le_P₀
    have hk_mono : (Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 3) + log3R ((P₀ : ℝ) + 2)) ^ (3 : ℕ) ≤
        (Real.log ((k₀ : ℝ) + 3) + log3R ((P₀ : ℝ) + 2)) ^ (3 : ℕ) := by
      have hnn : 0 ≤ Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 3) + log3R ((P₀ : ℝ) + 2) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ ((largeValPrimes (a * b * c) 1).card : ℝ) + 3 by linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (a * b * c) 1).card])
        have h3 := log3R_gt_one_sharp ((P₀ : ℝ) + 2); linarith only [this, h3]
      refine pow_le_pow_left₀ hnn ?_ 3
      have hkr : ((largeValPrimes (a * b * c) 1).card : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk_le_k₀
      have hlog := Real.log_le_log (show (0 : ℝ) < ((largeValPrimes (a * b * c) 1).card : ℝ) + 3 by linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (a * b * c) 1).card])
        (show ((largeValPrimes (a * b * c) 1).card : ℝ) + 3 ≤ (k₀ : ℝ) + 3 by linarith)
      linarith only [hlog]
    have h2 : 4 * Real.log ((P₀ : ℝ) + 2) *
        ((Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 3) + log3R ((P₀ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P₀ : ℝ) + 2)) ≤
        4 * Real.log ((P₀ : ℝ) + 2) *
        ((Real.log ((k₀ : ℝ) + 3) + log3R ((P₀ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P₀ : ℝ) + 2)) := by
      have hL2_pos : 0 < log2R ((P₀ : ℝ) + 2) := lt_trans zero_lt_one (log2R_gt_one_sharp _)
      have hL1_nn : 0 ≤ Real.log ((P₀ : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) P₀])
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk_mono hL2_pos.le) (by linarith only [hL1_nn])
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hCP_pos.le
    linarith only [h3,
      show C_P * (Real.log ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2) *
        ((Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 3) + log3R ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2)) ^ (3 : ℕ) /
          log2R ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2))) =
        C_P * Real.log ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2) *
        ((Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 3) + log3R ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2)) ^ (3 : ℕ) /
          log2R ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2)) by ring,
      show C_P * (4 * Real.log ((P₀ : ℝ) + 2) *
        ((Real.log ((k₀ : ℝ) + 3) + log3R ((P₀ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P₀ : ℝ) + 2))) =
        (4 * C_P) * Real.log ((P₀ : ℝ) + 2) *
        ((Real.log ((k₀ : ℝ) + 3) + log3R ((P₀ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P₀ : ℝ) + 2)) by ring]
  have hM_le_M₀ : ((((largeValPrimes (a * b * c) 1).card : ℝ) + 1) *
      (Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2))) ≤ M₀ := by
    have hk_r : ((largeValPrimes (a * b * c) 1).card : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk_le_k₀
    have hlogk : Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) ≤ Real.log ((k₀ : ℝ) + 2) :=
      Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (a * b * c) 1).card]) (by linarith)
    have hlogR : Real.log (rad (a * b * c) : ℝ) ≤ Real.log (R₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast rad_pos (a * b * c)) (by exact_mod_cast hrad_abc_le_R₀)
    have hlogR_nn : 0 ≤ Real.log (rad (a * b * c) : ℝ) := Real.log_nonneg (by exact_mod_cast rad_pos (a * b * c))
    have hlog2R : Real.log (Real.log (rad (a * b * c) : ℝ) + 2) ≤ Real.log (Real.log (R₀ : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hnn : 0 ≤ Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2) := by
      have h1 := Real.log_nonneg (show (1 : ℝ) ≤ ((largeValPrimes (a * b * c) 1).card : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) (largeValPrimes (a * b * c) 1).card])
      have h2 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (rad (a * b * c) : ℝ) + 2)
      linarith
    exact mul_le_mul (by linarith) (by linarith) hnn (by positivity)
  have hT1_le : ((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ Real.exp (100 * M₀) := by
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have h46 : (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ) ≤ 4 ^ (6 : ℕ) := by
      have hnn : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) + 2 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2); linarith
      exact pow_le_pow_left₀ hnn (by push_cast; norm_num; linarith only [hlog3]) 6
    have hexp100 : (4 : ℝ) ^ (6 : ℕ) ≤ Real.exp (100 * M₀) := by
      have hc := cube_div_six_le_exp (show 0 ≤ 100 * M₀ by linarith only [hM₀_ge1])
      have hcb : (100 : ℝ) ^ (3 : ℕ) ≤ (100 * M₀) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hM₀_ge1]) 3
      norm_num at hcb ⊢; linarith only [hc, hcb]
    simp only [Nat.cast_one, one_pow, one_mul] at h46 ⊢
    linarith only [h46, hexp100]
  calc Real.log (q : ℝ) ≤ Real.log (c : ℝ) := hlogq_le_logc
    _ ≤ Real.exp (C_P * Real.log ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2) *
          ((Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 3) + log3R ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2)) ^ (3 : ℕ) /
            log2R ((minTripleMaxHighValPrime a b c 1 : ℝ) + 2))) *
        (((1 : ℕ) : ℝ) ^ (2 : ℕ) * (Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (6 : ℕ)) *
        Real.exp (3000 * ((((largeValPrimes (a * b * c) 1).card : ℝ) + 1) *
          (Real.log (((largeValPrimes (a * b * c) 1).card : ℝ) + 2) + Real.log (Real.log (rad (a * b * c) : ℝ) + 2)))) := hsym
    _ ≤ Real.exp ((4 * C_P) * Real.log ((P₀ : ℝ) + 2) *
          ((Real.log ((k₀ : ℝ) + 3) + log3R ((P₀ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P₀ : ℝ) + 2))) *
        Real.exp (100 * M₀) * Real.exp (3000 * M₀) := by
        refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hP_sub_le) hT1_le (by
          have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2); positivity) (Real.exp_pos _).le)
          (Real.exp_le_exp.mpr (by linarith only [hM_le_M₀])) (Real.exp_pos _).le (by positivity)
    _ = Real.exp ((4 * C_P) * Real.log ((P₀ : ℝ) + 2) *
          ((Real.log ((k₀ : ℝ) + 3) + log3R ((P₀ : ℝ) + 2)) ^ (3 : ℕ) / log2R ((P₀ : ℝ) + 2))) *
        Real.exp (3100 * M₀) := by
        rw [mul_assoc, ← Real.exp_add, show 100 * M₀ + 3000 * M₀ = 3100 * M₀ by ring]

end SubpolynomialMinimaxPStarCollapse

end AbcResearch
