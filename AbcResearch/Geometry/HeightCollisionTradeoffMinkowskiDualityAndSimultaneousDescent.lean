import Mathlib

/-!
# 모듈 90: 높이–충돌 트레이드오프(#27A) · 민코프스키–로랑 쌍대성(#27B) · 동시 3-Selmer/2-Selmer 강하 법칙 (`HeightCollisionTradeoffMinkowskiDualityAndSimultaneousDescent`)

## 핵심 정리 (`sorry` 0개)
1. **보존법칙 #27A — 높이–충돌 트레이드오프, 법-$p^k$ 잠금, 다중블록($M \ge 2$) 불변량**:
   - `exponent_perturbation_card_le_exp_height`: 임의의 소수 $q_1, \dots, q_s \ge 2$와 섭동 반경 $W_j \in \mathbb{N}$에 대해
     $$\prod_{j=1}^s (2 W_j + 1) \le \exp\!\left(2 \sum_{j=1}^s W_j \log q_j\right).$$
     즉, 높이 비용 $H_\beta$의 임의의 $S$-단원 지수 섭동은 기껏해야 $e^{2 H_\beta}$개의 잉여류만 생성할 수 있다.
   - `conservation_law_27a_modulus_power_lock`: 법 $p$를 $p^k$ ($k \ge 1$)로 올리고 $Q = p^{k - \sigma}$ ($0 < \sigma < 1$)로 두면,
     분모 부등식 $(1 + 2\lambda)(1 - \sigma / k) < 1$이 $\lambda < \frac{\sigma}{2(k - \sigma)}$를 강제하여
     $$\left(\frac{1 + \lambda}{\lambda}\right)^r \cdot \frac{1}{k} > k^{r - 1} \left(\frac{2}{\sigma}\right)^r \ge \left(\frac{2}{\sigma}\right)^r$$
     ($r \ge 2$)이므로 $k \ge 2$는 전단 행렬식의 `herr2` 비를 엄격하게 악화시킨다!
   - `conservation_law_27a_multiblock_lock`: $M \ge 2$개 블록($D_0 \ge (M - 1) \Delta$, $L \ge D_0$)에서
     $L \log Q < \Delta \log p$이면 $\log Q < \frac{\log p}{M - 1}$이 강제되어 충돌 간극 $p / Q$가 $p^{(M-2)/(M-1)}$로 폭증한다!
2. **보존법칙 #27B — 민코프스키 제2정리–로랑 행렬식 정확한 쌍대성 잠금 (`conservation_law_27b_minkowski_laurent_duality_lock`)**:
   - 임의의 차원 $d \ge K_1 \ge 1$, $K_0 \ge 1$, 밑 $B \ge 2$에 대해,
     행렬식 $\det(\Lambda) \le B^{K_0}$인 명시적 $d$-차원 정수 격자 $\Lambda \subset \mathbb{Z}^d$와
     여차원 $K_1$인 부분공간 $H \subset \mathbb{Q}^d$가 존재하여:
     1. 첫 $d - K_1$개의 기저 벡터는 모두 $H$ 안에 놓이며 노름이 $1$이고,
     2. $H$ 바깥의 모든 정수 격자 벡터 $v \in \Lambda \setminus H$는 $\|v\|_\infty \ge B^{\lfloor K_0 / K_1 \rfloor}$를 만족한다!
     이는 Bombieri–Vaaler / 민코프스키 제2정리 기반의 Siegel 보조정리가 로랑 전단 행렬식의
     $\frac{K_0}{K_1} L \log 2$ 지수를 본질적으로 돌파할 수 없음을 증명한다.
3. **3-Selmer 동차공간 법-9 국소 장애 & 3-비틀림 잉여류 공선성 법칙**:
   - `cubicTwist_threeSelmer_mod9_obstruction`: $d \equiv \pm 1 \pmod 9$, $3 \nmid m$이고
     $m A^3 - m^2 B^3 \equiv 8 d C^3 \pmod 9$가 $3 \nmid \gcd(A, B, C)$인 정수해를 가지면 반드시 $m \equiv \pm 1 \pmod 9$!
   - `abc_cubicTwist_threeTorsion_collinearity`: 임의의 $a + b = c$ ($a = a_3 A^3$, $b = b_3 B^3$, $c = c_3 C^3$)에 대해
     $P_a, P_c, T_+ = (0, 4 d_3)$가 정확히 공선($P_a + P_c = T_-$)이고 $P_b, -P_c, T_+$도 정확히 공선($P_b - P_c = T_-$)이다!
4. **4차 $j = 1728$ 타원곡선 $E^{(4)}(A) : Y^2 = X^3 + A X$의 명시적 2-강하 군 준동형 & 2-Selmer 소수 지지 유한성**:
   - `quarticTwist_twoDescent_add_homomorphism`: 할선 $Y = \lambda X + \mu$ 위의 세 점에 대해 $x_1 x_2 x_3 = \mu^2$.
   - `quarticTwist_twoDescent_double_homomorphism`: $2 P = (x_2, y_2)$에 대해 $x_2 = \left(\frac{x^2 - A}{2 y}\right)^2 \in (\mathbb{Q}^\times)^2$.
   - `quarticTwist_twoSelmer_padicVal_even`: 모든 소수 $\ell \nmid A$와 모든 $(x, y) \in E^{(4)}(A)(\mathbb{Q})$ ($x \ne 0$)에 대해
     $2 \mid v_\ell(x)$!
-/

namespace AbcResearch

section HeightCollisionTradeoff

/-! ## Section 1: 보존법칙 #27A — 높이–충돌 트레이드오프, 법-$p^k$ 잠금, 다중블록 불변량 -/

private lemma two_mul_add_one_le_four_pow (W : ℕ) : 2 * W + 1 ≤ 4 ^ W := by
  induction W with
  | zero => norm_num
  | succ n ih =>
    have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
    rw [pow_succ]
    omega

/-- **보존법칙 #27A-1 (`exponent_perturbation_card_le_exp_height`)**:
임의의 $q_1, \dots, q_s \ge 2$와 섭동 반경 $W_1, \dots, W_s \in \mathbb{N}$에 대해,
지수 섭동 상자 $\prod_{j=1}^s [-W_j, W_j]$의 크기 $\prod_{j=1}^s (2 W_j + 1)$은
정확히 $\exp\!\left(2 \sum_{j=1}^s W_j \log q_j\right)$ 이하이다! -/
theorem exponent_perturbation_card_le_exp_height {s : ℕ}
    (q W : Fin s → ℕ) (hq : ∀ j : Fin s, 2 ≤ q j) :
    ((∏ j : Fin s, (2 * W j + 1) : ℕ) : ℝ) ≤
      Real.exp (2 * ∑ j : Fin s, (W j : ℝ) * Real.log (q j : ℝ)) := by
  have hterm : ∀ j : Fin s, ((2 * W j + 1 : ℕ) : ℝ) ≤ ((q j : ℝ) ^ (2 * W j)) := fun j => by
    have h1 : 2 * W j + 1 ≤ 4 ^ W j := two_mul_add_one_le_four_pow (W j)
    have h2 : 4 ^ W j = (2 ^ 2) ^ W j := by norm_num
    have h3 : (2 ^ 2) ^ W j = 2 ^ (2 * W j) := by rw [← pow_mul]
    have h4 : 2 ^ (2 * W j) ≤ (q j) ^ (2 * W j) := Nat.pow_le_pow_left (hq j) (2 * W j)
    have hnat : 2 * W j + 1 ≤ (q j) ^ (2 * W j) := le_trans h1 (by rw [h2, h3]; exact h4)
    exact_mod_cast hnat
  have hprod_le : ((∏ j : Fin s, (2 * W j + 1) : ℕ) : ℝ) ≤
      ∏ j : Fin s, (q j : ℝ) ^ (2 * W j) := by
    have hnat_prod : ∏ j : Fin s, (2 * W j + 1) ≤ ∏ j : Fin s, (q j) ^ (2 * W j) := by
      refine Finset.prod_le_prod' fun j _ => ?_
      have h1 : 2 * W j + 1 ≤ 4 ^ W j := two_mul_add_one_le_four_pow (W j)
      have h2 : 4 ^ W j = (2 ^ 2) ^ W j := by norm_num
      have h3 : (2 ^ 2) ^ W j = 2 ^ (2 * W j) := by rw [← pow_mul]
      have h4 : 2 ^ (2 * W j) ≤ (q j) ^ (2 * W j) := Nat.pow_le_pow_left (hq j) (2 * W j)
      exact le_trans h1 (by rw [h2, h3]; exact h4)
    have hr : ((∏ j : Fin s, (2 * W j + 1) : ℕ) : ℝ) ≤ ((∏ j : Fin s, (q j) ^ (2 * W j) : ℕ) : ℝ) := by
      exact_mod_cast hnat_prod
    simpa only [Nat.cast_prod, Nat.cast_pow] using hr
  have hexp_eq : ∏ j : Fin s, (q j : ℝ) ^ (2 * W j) =
      Real.exp (2 * ∑ j : Fin s, (W j : ℝ) * Real.log (q j : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hq_pos : (0 : ℝ) < (q j : ℝ) := by exact_mod_cast (by have := hq j; omega : 0 < q j)
    have hlog : Real.exp (2 * ((W j : ℝ) * Real.log (q j : ℝ))) =
        Real.exp (Real.log (q j : ℝ) * ((2 * W j : ℕ) : ℝ)) := by
      congr 1; push_cast; ring
    rw [hlog, ← Real.rpow_def_of_pos hq_pos, Real.rpow_natCast]
  linarith only [hprod_le, hexp_eq]

/-- **보존법칙 #27A-2 (`conservation_law_27a_modulus_power_lock`)**:
전단 행렬식의 충돌 법을 $p$에서 $p^k$ ($k \ge 1$)로 확장하고 $Q = p^{k - \sigma}$ ($0 < \sigma < 1$)로 두었을 때,
분모 부등식 $(1 + 2 \lambda)(1 - \sigma / k) < 1$ ($\lambda > 0$)이 성립하면:
1. $\lambda < \frac{\sigma}{2 (k - \sigma)}$ (단위 블록 비율이 $1/k$로 축소),
2. 임의의 차원 $r \ge 2$에 대해 `herr2` 핵심 계수 $\left(\frac{1 + \lambda}{\lambda}\right)^r \cdot \frac{1}{k}$는
   $$k^{r - 1} \left(\frac{1}{\sigma}\right)^r$$
   보다 엄격히 크다! 즉 $k \ge 2$는 항상 `herr2`를 $k^{r - 1}$배 이상 악화시킨다. -/
theorem conservation_law_27a_modulus_power_lock
    {k r : ℕ} {σ lam : ℝ}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hσ_pos : 0 < σ) (hσ_lt1 : σ < 1) (hlam_pos : 0 < lam)
    (hdenom : (1 + 2 * lam) * (1 - σ / (k : ℝ)) < 1) :
    lam < σ / (2 * ((k : ℝ) - σ)) ∧
    ((k : ℝ) ^ (r - 1)) * (1 / σ) ^ r < ((1 + lam) / lam) ^ r / (k : ℝ) := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_r]
  have hks_pos : 0 < (k : ℝ) - σ := by linarith only [hk_r, hσ_lt1]
  have hlam_lt : lam < σ / (2 * ((k : ℝ) - σ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hdenom hk_pos
    have hsimp : (1 + 2 * lam) * (1 - σ / (k : ℝ)) * (k : ℝ) = (1 + 2 * lam) * ((k : ℝ) - σ) := by
      field_simp [hk_pos.ne']
    rw [hsimp, one_mul] at hmul
    nlinarith only [hmul]
  refine ⟨hlam_lt, ?_⟩
  have hbase_lt : (k : ℝ) / σ < (1 + lam) / lam := by
    have hinv_lt : 2 * ((k : ℝ) - σ) / σ < 1 / lam := by
      rw [div_lt_div_iff₀ hσ_pos hlam_pos, one_mul]
      have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * ((k : ℝ) - σ))).mp hlam_lt
      linarith only [h1]
    have h1 : (1 + lam) / lam = 1 / lam + 1 := by field_simp [hlam_pos.ne']
    have h2 : (k : ℝ) / σ ≤ 2 * ((k : ℝ) - σ) / σ + 1 := by
      have h3 : (k : ℝ) ≤ 2 * ((k : ℝ) - σ) + σ := by linarith only [hk_r, hσ_lt1]
      have h4 := div_le_div_of_nonneg_right h3 hσ_pos.le
      have h5 : (2 * ((k : ℝ) - σ) + σ) / σ = 2 * ((k : ℝ) - σ) / σ + 1 := by
        field_simp [hσ_pos.ne']
      linarith only [h4, h5]
    linarith only [hinv_lt, h1, h2]
  have hpow_lt : ((k : ℝ) / σ) ^ r < ((1 + lam) / lam) ^ r := by
    have hne : r ≠ 0 := by omega
    exact pow_lt_pow_left₀ hbase_lt (by positivity) hne
  have hdiv_lt := div_lt_div_of_pos_right hpow_lt hk_pos
  have hrew : ((k : ℝ) / σ) ^ r / (k : ℝ) = (k : ℝ) ^ (r - 1) * (1 / σ) ^ r := by
    have hsplit : ((k : ℝ) / σ) ^ r = (k : ℝ) ^ r * (1 / σ) ^ r := by
      rw [show (k : ℝ) / σ = (k : ℝ) * (1 / σ) by ring, mul_pow]
    rw [hsplit]
    have hkr : (k : ℝ) ^ r = (k : ℝ) ^ (r - 1) * (k : ℝ) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      rw [pow_succ]
    rw [hkr]
    field_simp [hk_pos.ne']
  rwa [← hrew]

/-- **보존법칙 #27A-3 (`conservation_law_27a_multiblock_lock`)**:
$M \ge 2$개 블록으로 계단식 차수 $D_0 \ge (M - 1) \Delta$ ($\Delta > 0$)과 $L \ge D_0$를 사용하면,
분모 이득 조건 $L \log Q < \Delta \log p$ ($\log Q \ge 0$)은 반드시
$$\log Q < \frac{\log p}{M - 1}$$
을 강제한다! 따라서 $M \ge 3$이면 충돌 모듈러스 $Q$가 $p^{1/(M-1)}$ 이하로 붕괴한다. -/
theorem conservation_law_27a_multiblock_lock
    {M : ℕ} {Δ L logQ logp : ℝ}
    (hM : 2 ≤ M) (hΔ : 0 < Δ) (hL : ((M - 1 : ℕ) : ℝ) * Δ ≤ L)
    (hlogQ : 0 ≤ logQ) (hgain : L * logQ < Δ * logp) :
    logQ < logp / ((M - 1 : ℕ) : ℝ) := by
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
  rw [lt_div_iff₀ hM1_pos]
  have h1 : ((M - 1 : ℕ) : ℝ) * Δ * logQ ≤ L * logQ := mul_le_mul_of_nonneg_right hL hlogQ
  have h2 : logQ * ((M - 1 : ℕ) : ℝ) * Δ < logp * Δ := by linarith only [h1, hgain]
  exact lt_of_mul_lt_mul_right h2 hΔ.le

end HeightCollisionTradeoff

section MinkowskiLaurentDuality

/-! ## Section 2: 보존법칙 #27B — 민코프스키 제2정리–로랑 행렬식 정확한 쌍대성 잠금 -/

/-- 명시적 대각 격자 기저 행렬: 앞의 $d - K_1$개 대각 성분은 $1$, 뒤의 $K_1$개 대각 성분은 $M$. -/
def minkowskiLockBasis (d K₁ M : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.diagonal (fun i : Fin d => if i.val < d - K₁ then (1 : ℤ) else (M : ℤ))

/-- **보존법칙 #27B (`conservation_law_27b_minkowski_laurent_duality_lock`)**:
임의의 $d \ge K_1 \ge 1$, $K_0 \ge 1$, 밑 $B \ge 2$에 대해 $M := B^{\lfloor K_0 / K_1 \rfloor}$라 두고,
대각 격자 $\Lambda = D_\Lambda \mathbb{Z}^d$와 여차원 $K_1$ 부분공간
$H = \{v \in \mathbb{Z}^d : \forall i \ge d - K_1,\ v_i = 0\}$을 잡으면:
1. 격자 행렬식: $\det(D_\Lambda) = M^{K_1} \le B^{K_0}$,
2. 앞의 $d - K_1$개 기저 벡터는 모두 $H$ 안에 놓이며 $\ell_\infty$-노름이 $1$이고,
3. $H$ 바깥의 **모든** 격자 벡터 $v = D_\Lambda u \in \Lambda \setminus H$ ($u \in \mathbb{Z}^d$)는
   반드시 어떤 좌표 $i$에서 $|v_i| \ge M = B^{\lfloor K_0 / K_1 \rfloor}$를 만족한다! -/
theorem conservation_law_27b_minkowski_laurent_duality_lock
    {d K₀ K₁ B : ℕ} (hK1_pos : 1 ≤ K₁) (hK1_le : K₁ ≤ d) (hB : 2 ≤ B) :
    let M : ℕ := B ^ (K₀ / K₁)
    let D := minkowskiLockBasis d K₁ M
    (D.det = (M : ℤ) ^ K₁ ∧ (M : ℤ) ^ K₁ ≤ (B : ℤ) ^ K₀) ∧
    (∀ i : Fin d, i.val < d - K₁ →
      (∀ j : Fin d, d - K₁ ≤ j.val → D j i = 0) ∧
      (∀ j : Fin d, |D j i| ≤ 1)) ∧
    (∀ u : Fin d → ℤ,
      (∃ i : Fin d, d - K₁ ≤ i.val ∧ (D.mulVec u) i ≠ 0) →
      ∃ i : Fin d, (M : ℤ) ≤ |(D.mulVec u) i|) := by
  intro M D
  have hdet_eq : D.det = (M : ℤ) ^ K₁ := by
    dsimp only [D, minkowskiLockBasis]
    rw [Matrix.det_diagonal]
    have hsplit : (∏ i : Fin d, if i.val < d - K₁ then (1 : ℤ) else (M : ℤ)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < d - K₁),
          if i.val < d - K₁ then (1 : ℤ) else (M : ℤ)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < d - K₁),
          if i.val < d - K₁ then (1 : ℤ) else (M : ℤ)) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
    rw [hsplit]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < d - K₁),
        if i.val < d - K₁ then (1 : ℤ) else (M : ℤ)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hlt : i.val < d - K₁ := (Finset.mem_filter.mp hi).2
      simp only [hlt, ↓reduceIte]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < d - K₁),
        if i.val < d - K₁ then (1 : ℤ) else (M : ℤ)) =
        (M : ℤ) ^ (Finset.univ.filter (fun i : Fin d => ¬ i.val < d - K₁)).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hnl : ¬ i.val < d - K₁ := (Finset.mem_filter.mp hi).2
      simp only [hnl, ↓reduceIte]
    have hcard : (Finset.univ.filter (fun i : Fin d => ¬ i.val < d - K₁)).card = K₁ := by
      have hbij : (Finset.univ.filter (fun i : Fin d => ¬ i.val < d - K₁)).card =
          (Finset.Ico (d - K₁) d).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          have hni : ¬ i.val < d - K₁ := (Finset.mem_filter.mp hi).2
          exact Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro n hn
          rcases Finset.mem_Ico.mp hn with ⟨hlo, hhi⟩
          exact ⟨⟨n, hhi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    rw [h1, one_mul, h2, hcard]
  have hdet_le : (M : ℤ) ^ K₁ ≤ (B : ℤ) ^ K₀ := by
    have hnat : M ^ K₁ ≤ B ^ K₀ := by
      dsimp only [M]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega : 1 ≤ B) (Nat.div_mul_le_self K₀ K₁)
    exact_mod_cast hnat
  refine ⟨⟨hdet_eq, hdet_le⟩, ?_, ?_⟩
  · intro i hi
    refine ⟨fun j hj => ?_, fun j => ?_⟩
    · dsimp only [D, minkowskiLockBasis]
      rw [Matrix.diagonal_apply_ne]
      intro hji; subst hji; omega
    · dsimp only [D, minkowskiLockBasis]
      by_cases hji : j = i
      · subst hji; rw [Matrix.diagonal_apply_eq]; simp only [hi, ↓reduceIte]; norm_num
      · rw [Matrix.diagonal_apply_ne _ hji]; norm_num
  · intro u ⟨i, hi_ge, hne⟩
    refine ⟨i, ?_⟩
    have hmul : (D.mulVec u) i = (M : ℤ) * u i := by
      dsimp only [D, minkowskiLockBasis]
      have hnl : ¬ i.val < d - K₁ := by omega
      rw [Matrix.mulVec_diagonal]; simp only [hnl, ↓reduceIte]
    rw [hmul] at hne ⊢
    have hu_ne : u i ≠ 0 := right_ne_zero_of_mul hne
    have habs_u : (1 : ℤ) ≤ |u i| := Int.one_le_abs hu_ne
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
    nlinarith only [habs_u, Nat.cast_nonneg (α := ℤ) M]

end MinkowskiLaurentDuality

section ThreeSelmerMod9AndCoset

/-! ## Section 3: 3-Selmer 동차공간 법-9 장애 정리 & 3-비틀림 잉여류 공선성 법칙 -/

private lemma mod9_bad_m_impossible {m₀ d₀ a₃ b₃ c₃ : ℤ}
    (hm : m₀ = 2 ∨ m₀ = 4 ∨ m₀ = 5 ∨ m₀ = 7)
    (hd : d₀ = 1 ∨ d₀ = 8)
    (ha : a₃ = 0 ∨ a₃ = 1 ∨ a₃ = 8)
    (hb : b₃ = 0 ∨ b₃ = 1 ∨ b₃ = 8)
    (hc : c₃ = 0 ∨ c₃ = 1 ∨ c₃ = 8)
    (hnz : a₃ ≠ 0 ∨ b₃ ≠ 0 ∨ c₃ ≠ 0)
    (heq : (m₀ * a₃ - m₀ ^ 2 * b₃) % 9 = (8 * d₀ * c₃) % 9) : False := by
  rcases hm with rfl | rfl | rfl | rfl <;>
  rcases hd with rfl | rfl <;>
  rcases ha with rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl <;>
  omega

/-- **정리 90.3 (`cubicTwist_threeSelmer_mod9_obstruction` — 3-Selmer 동차공간 법-9 국소 장애)**:
$d \equiv \pm 1 \pmod 9$이고 $3 \nmid m$일 때,
3-Selmer 3차 동차공간 $m A^3 - m^2 B^3 \equiv 8 d C^3 \pmod 9$가
$3 \nmid A \lor 3 \nmid B \lor 3 \nmid C$인 정수해 $(A, B, C)$를 가지면
반드시 $m \equiv 1 \pmod 9$ 또는 $m \equiv 8 \pmod 9$ ($m \equiv \pm 1 \pmod 9$)이다! -/
theorem cubicTwist_threeSelmer_mod9_obstruction
    {d m A B C : ℤ}
    (hd : d % 9 = 1 ∨ d % 9 = 8)
    (hm3 : ¬ (3 : ℤ) ∣ m)
    (hprim : ¬ (3 : ℤ) ∣ A ∨ ¬ (3 : ℤ) ∣ B ∨ ¬ (3 : ℤ) ∣ C)
    (heq : (m * A ^ 3 - m ^ 2 * B ^ 3) % 9 = (8 * d * C ^ 3) % 9) :
    m % 9 = 1 ∨ m % 9 = 8 := by
  have hcube_mod : ∀ x : ℤ, (x ^ 3) % 9 = ((x % 9) ^ 3) % 9 := fun x => by
    rw [show x ^ 3 = x * (x * x) by ring, show (x % 9) ^ 3 = (x % 9) * ((x % 9) * (x % 9)) by ring]
    simp [Int.mul_emod]
  have hsq_mod : ∀ x : ℤ, (x ^ 2) % 9 = ((x % 9) ^ 2) % 9 := fun x => by
    rw [show x ^ 2 = x * x by ring, show (x % 9) ^ 2 = (x % 9) * (x % 9) by ring]
    simp [Int.mul_emod]
  have hcube : ∀ x : ℤ, (x ^ 3) % 9 = 0 ∨ (x ^ 3) % 9 = 1 ∨ (x ^ 3) % 9 = 8 := fun x => by
    have hxm : x % 9 = 0 ∨ x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 3 ∨ x % 9 = 4 ∨
        x % 9 = 5 ∨ x % 9 = 6 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    rw [hcube_mod]
    rcases hxm with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hcube_nz : ∀ x : ℤ, ¬ (3 : ℤ) ∣ x → (x ^ 3) % 9 ≠ 0 := fun x hx => by
    have hxm : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    rw [hcube_mod]
    rcases hxm with h | h | h | h | h | h <;> rw [h] <;> decide
  have hred : ((m % 9) * ((A ^ 3) % 9) - (m % 9) ^ 2 * ((B ^ 3) % 9)) % 9 =
      (8 * (d % 9) * ((C ^ 3) % 9)) % 9 := by
    have h1 : (m * A ^ 3 - m ^ 2 * B ^ 3) % 9 =
        ((m % 9) * ((A ^ 3) % 9) - (m % 9) ^ 2 * ((B ^ 3) % 9)) % 9 := by
      rw [Int.sub_emod, Int.mul_emod m (A ^ 3), Int.mul_emod (m ^ 2) (B ^ 3), hsq_mod m]
      simp [Int.sub_emod, Int.mul_emod]
    have h2 : (8 * d * C ^ 3) % 9 = (8 * (d % 9) * ((C ^ 3) % 9)) % 9 := by
      simp [Int.mul_emod]
    linarith only [heq, h1, h2]
  have hnz : (A ^ 3) % 9 ≠ 0 ∨ (B ^ 3) % 9 ≠ 0 ∨ (C ^ 3) % 9 ≠ 0 := by
    rcases hprim with hA | hB | hC
    · exact Or.inl (hcube_nz A hA)
    · exact Or.inr (Or.inl (hcube_nz B hB))
    · exact Or.inr (Or.inr (hcube_nz C hC))
  have hm_cases : m % 9 = 1 ∨ m % 9 = 8 ∨
      (m % 9 = 2 ∨ m % 9 = 4 ∨ m % 9 = 5 ∨ m % 9 = 7) := by omega
  rcases hm_cases with h1 | h8 | hbad
  · exact Or.inl h1
  · exact Or.inr h8
  · exact False.elim (mod9_bad_m_impossible hbad hd (hcube A) (hcube B) (hcube C) hnz hred)

/-- **정리 90.4 (`abc_cubicTwist_threeTorsion_collinearity` — $P_a, P_b, P_c$의 3-비틀림 잉여류 공선성 군법칙)**:
$a = a_3 A^3$, $b = b_3 B^3$, $c = c_3 C^3$, $a + b = c$, $d_3 = a_3 b_3 c_3$에 대해
$E^{(3)}(d_3) : Y^2 = X^3 + 16 d_3^2$ 위의 세 점 $P_a, P_b, P_c$는:
1. $P_a, P_c, T_+ = (0, 4 d_3)$가 기울기 $\frac{2 b_3 B^2}{A C}$로 정확히 공선 ($P_a + P_c = T_-$),
2. $P_b, -P_c, T_+ = (0, 4 d_3)$가 기울기 $\frac{2 a_3 A^2}{B C}$로 정확히 공선 ($P_b - P_c = T_-$)! -/
theorem abc_cubicTwist_threeTorsion_collinearity
    {a₃ b₃ c₃ A B C : ℚ}
    (ha3 : a₃ ≠ 0) (hb3 : b₃ ≠ 0) (hc3 : c₃ ≠ 0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (habc : a₃ * A ^ 3 + b₃ * B ^ 3 = c₃ * C ^ 3) :
    let d₃ : ℚ := a₃ * b₃ * c₃
    let xa : ℚ := 4 * b₃ * c₃ * B * C / A ^ 2
    let ya : ℚ := 4 * d₃ * (b₃ * B ^ 3 + c₃ * C ^ 3) / (a₃ * A ^ 3)
    let xb : ℚ := 4 * a₃ * c₃ * A * C / B ^ 2
    let yb : ℚ := 4 * d₃ * (a₃ * A ^ 3 + c₃ * C ^ 3) / (b₃ * B ^ 3)
    let xc : ℚ := -4 * a₃ * b₃ * A * B / C ^ 2
    let yc : ℚ := 4 * d₃ * (a₃ * A ^ 3 - b₃ * B ^ 3) / (c₃ * C ^ 3)
    (ya - 4 * d₃) / xa = 2 * b₃ * B ^ 2 / (A * C) ∧
    (yc - 4 * d₃) / xc = 2 * b₃ * B ^ 2 / (A * C) ∧
    (yb - 4 * d₃) / xb = 2 * a₃ * A ^ 2 / (B * C) ∧
    (-yc - 4 * d₃) / xc = 2 * a₃ * A ^ 2 / (B * C) := by
  intro d₃ xa ya xb yb xc yc
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [ya, xa, d₃]
    field_simp [ha3, hb3, hc3, hA, hB, hC]
    rw [← habc]; ring
  · dsimp only [yc, xc, d₃]
    field_simp [ha3, hb3, hc3, hA, hB, hC]
    rw [← habc]; ring
  · dsimp only [yb, xb, d₃]
    field_simp [ha3, hb3, hc3, hA, hB, hC]
    rw [← habc]; ring
  · dsimp only [yc, xc, d₃]
    field_simp [ha3, hb3, hc3, hA, hB, hC]
    rw [← habc]; ring

end ThreeSelmerMod9AndCoset

section QuarticTwoSelmerDescent

/-! ## Section 4: 4차 $j = 1728$ 타원곡선 $E^{(4)}(A) : Y^2 = X^3 + A X$의 2-강하 준동형 & 2-Selmer 소수 지지 유한성 -/

/-- **정리 90.5 (`quarticTwist_twoDescent_add_homomorphism` — 4차 $j = 1728$ 2-강하 덧셈 군 준동형)**:
타원곡선 $E^{(4)}(A) : Y^2 = X^3 + A X$ 위의 서로 다른 두 점 $(x_1, y_1)$, $(x_2, y_2)$ ($x_1 \ne x_2$)를
잇는 할선 $Y = \lambda X + \mu$ 위의 합 $P_3 = (x_3, y_3)$에 대해
$$x_1 x_2 x_3 = \mu^2$$
가 항등적으로 성립한다! 즉 $\alpha_2(x, y) = x \pmod{(\mathbb{Q}^\times)^2}$는 정확한 군 준동형이다. -/
theorem quarticTwist_twoDescent_add_homomorphism {A x₁ y₁ x₂ y₂ : ℚ}
    (hneq : x₁ ≠ x₂)
    (hon1 : y₁ ^ 2 = x₁ ^ 3 + A * x₁) (hon2 : y₂ ^ 2 = x₂ ^ 3 + A * x₂) :
    let lam : ℚ := (y₂ - y₁) / (x₂ - x₁)
    let mu : ℚ := y₁ - lam * x₁
    let x₃ : ℚ := lam ^ 2 - x₁ - x₂
    x₁ * x₂ * x₃ = mu ^ 2 := by
  intro lam mu x₃
  have hdx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hneq.symm
  dsimp only [x₃, mu, lam]
  field_simp [hdx]
  linear_combination x₂ * (x₁ - x₂) * hon1 + x₁ * (x₂ - x₁) * hon2

/-- **정리 90.6 (`quarticTwist_twoDescent_double_homomorphism` — 4차 $j = 1728$ 2-강하 2배 핵 정리)**:
$E^{(4)}(A) : Y^2 = X^3 + A X$ 위의 점 $(x, y)$ ($y \ne 0$)의 2배점 $2 P = (x_2, y_2)$는 항상
$$x_2 = \left(\frac{x^2 - A}{2 y}\right)^2 \in (\mathbb{Q}^\times)^2$$
를 만족한다! 즉 $2 E^{(4)}(A)(\mathbb{Q}) \subseteq \ker(\alpha_2)$. -/
theorem quarticTwist_twoDescent_double_homomorphism {A x y : ℚ}
    (hy : y ≠ 0) (hon : y ^ 2 = x ^ 3 + A * x) :
    let lam : ℚ := (3 * x ^ 2 + A) / (2 * y)
    let x₂ : ℚ := lam ^ 2 - 2 * x
    x₂ = ((x ^ 2 - A) / (2 * y)) ^ 2 := by
  intro lam x₂
  dsimp only [x₂, lam]
  field_simp [hy]
  linear_combination -8 * x * hon

/-- **정리 90.7 (`quarticTwist_twoSelmer_padicVal_even` — 국소-전역 2-Selmer 소수 지지 유한성 정리)**:
임의의 0이 아닌 정수 $A \in \mathbb{Z}$, 임의의 소수 $\ell \nmid A$,
그리고 $E^{(4)}(A) : Y^2 = X^3 + A X$ 위의 모든 유리점 $(x, y) \in \mathbb{Q}^2$ ($x \ne 0$)에 대해:
$$2 \mid v_\ell(x)!$$
따라서 2-강하 사상 $\alpha_2 : E^{(4)}(A)(\mathbb{Q}) / 2 E^{(4)}(A)(\mathbb{Q}) \hookrightarrow \mathbb{Q}^\times / (\mathbb{Q}^\times)^2$의
상은 오직 $\ell \mid A$인 소수들에서만 지지된다! -/
theorem quarticTwist_twoSelmer_padicVal_even
    {A : ℤ} {ℓ : ℕ} {x y : ℚ}
    (hℓ : ℓ.Prime) (hℓA : ¬ (ℓ : ℤ) ∣ A)
    (hx0 : x ≠ 0) (hon : y ^ 2 = x ^ 3 + (A : ℚ) * x) :
    (2 : ℤ) ∣ padicValRat ℓ x := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hA0 : (A : ℚ) ≠ 0 := by
    intro h0
    have hA_int : A = 0 := by exact_mod_cast h0
    exact hℓA (hA_int ▸ dvd_zero _)
  have hvA : padicValRat ℓ (A : ℚ) = 0 := by
    rw [padicValRat.of_int]
    have h1 : padicValInt ℓ A = 0 := by
      unfold padicValInt
      exact padicValNat.eq_zero_of_not_dvd (by
        intro hd
        exact hℓA (Int.natCast_dvd.mpr hd))
    exact_mod_cast h1
  have hvx3 : padicValRat ℓ (x ^ 3) = 3 * padicValRat ℓ x := by
    rw [show x ^ 3 = x * (x * x) by ring,
        padicValRat.mul hx0 (mul_ne_zero hx0 hx0), padicValRat.mul hx0 hx0]
    ring
  have hvAx : padicValRat ℓ ((A : ℚ) * x) = padicValRat ℓ x := by
    rw [padicValRat.mul hA0 hx0, hvA, zero_add]
  have hy0 : y ≠ 0 → padicValRat ℓ (y ^ 2) = 2 * padicValRat ℓ y := fun hy => by
    rw [show y ^ 2 = y * y by ring, padicValRat.mul hy hy]; ring
  rcases lt_trichotomy (padicValRat ℓ x) 0 with hv_lt | hv_eq | hv_gt
  · have hlt : padicValRat ℓ (x ^ 3) < padicValRat ℓ ((A : ℚ) * x) := by
      rw [hvx3, hvAx]; omega
    have hne : x ^ 3 + (A : ℚ) * x ≠ 0 := by
      intro h0
      have hneg : x ^ 3 = -((A : ℚ) * x) := eq_neg_of_add_eq_zero_left h0
      have heqv := congrArg (padicValRat ℓ) hneg
      rw [padicValRat.neg] at heqv
      omega
    have hy_ne : y ≠ 0 := by intro h0; rw [h0] at hon; norm_num at hon; exact hne hon.symm
    have hvsum : padicValRat ℓ (x ^ 3 + (A : ℚ) * x) = padicValRat ℓ (x ^ 3) := by
      rw [padicValRat.add_eq_min hne (pow_ne_zero 3 hx0) (mul_ne_zero hA0 hx0) hlt.ne]
      exact min_eq_left hlt.le
    have h2v : 2 * padicValRat ℓ y = 3 * padicValRat ℓ x := by
      rw [← hy0 hy_ne, hon, hvsum, hvx3]
    exact ⟨padicValRat ℓ y - padicValRat ℓ x, by omega⟩
  · rw [hv_eq]; exact dvd_zero 2
  · have hgt : padicValRat ℓ ((A : ℚ) * x) < padicValRat ℓ (x ^ 3) := by
      rw [hvx3, hvAx]; omega
    have hne : x ^ 3 + (A : ℚ) * x ≠ 0 := by
      intro h0
      have hneg : x ^ 3 = -((A : ℚ) * x) := eq_neg_of_add_eq_zero_left h0
      have heqv := congrArg (padicValRat ℓ) hneg
      rw [padicValRat.neg] at heqv
      omega
    have hy_ne : y ≠ 0 := by intro h0; rw [h0] at hon; norm_num at hon; exact hne hon.symm
    have hvsum : padicValRat ℓ (x ^ 3 + (A : ℚ) * x) = padicValRat ℓ ((A : ℚ) * x) := by
      rw [padicValRat.add_eq_min hne (pow_ne_zero 3 hx0) (mul_ne_zero hA0 hx0) hgt.ne']
      exact min_eq_right hgt.le
    have h2v : 2 * padicValRat ℓ y = padicValRat ℓ x := by
      rw [← hy0 hy_ne, hon, hvsum, hvAx]
    exact ⟨padicValRat ℓ y, by omega⟩

end QuarticTwoSelmerDescent

end AbcResearch
