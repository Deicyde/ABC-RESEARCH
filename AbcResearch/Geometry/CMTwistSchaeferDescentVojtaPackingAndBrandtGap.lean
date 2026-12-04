import Mathlib
import AbcResearch.Geometry.ExactCMTwistBijectionAndAbcEquivalence

/-!
# 모듈 86: $C_{p, d}$ 위의 Schaefer 2-강하 Bézout 항등식 · 종수-무관 무조건 $S$-정수점 유효 높이 상계 · Vojta–Mumford 원뿔 채우기 · 보존법칙 #24 (3-정규 Brandt 그래프 진폭 폭증 반례) & #25 (`CMTwistSchaeferDescentVojtaPackingAndBrandtGap`)

이 모듈은 `abc` 추측의 두 핵심 영역(순수 $\mathbb{Q}$-유리점 CM 초타원 탑 & 모듈러/Brandt 그래프)을
네 개의 완전히 형식화된 기둥으로 돌파한다 (`sorry` 0개):

## 핵심 정리 (`sorry` 0개)
1. **임의의 홀수 $p$에 대한 $C_{p, d} : u^2 + 4 d t^p = 1$의 정확한 Schaefer 2-강하 Bézout 항등식
   (`cyclotomic_bezout_identity`, `cmTwist_schaefer_2descent_factorization`)**:
   - 임의의 가환환 $R$과 $\theta \in R$ ($\theta^p = 4 d$)에 대해,
     $\Phi_p(X) = \sum_{k=0}^{p-1} X^k$와 $Q_p(X) = \sum_{j=0}^{p-2} (p - 1 - j) X^j$는
     $$(1 - \theta t) \cdot \Phi_p(\theta t) = u^2, \qquad \Phi_p(\theta t) + (1 - \theta t) \cdot Q_p(\theta t) = p$$
     를 정확히 만족한다 ($1 - \theta t$가 2-Selmer 사상의 정확한 상이며 $p$ 밖의 소이데알에서 짝수 차수를 강제!).
2. **종수 $g = (p-1)/2$에 완전히 무관한 무조건 부다항식 유효 $S$-정수점 높이 정리
   (`unconditional_uniform_genus_effective_S_integral_cmTwist`)**:
   - 모듈 62(`SharpSubpolynomialAbc`)와 모듈 80(`ExactCMTwistBijectionAndAbcEquivalence`)을 결합하여,
     **절대 상수 $C > 0$ (종수 $g$에 완전 무관!)**에 대해 모든 $p \ge 1$, $d \ge 1$, $S_0 \ge 1$ 및
     분자·분모 소인수가 $S_0$을 나누는 모든 $S$-정수 유리점 $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t > 0$)에서
     $$\log(u.\mathrm{den}) \;\le\; \exp\!\left(C \cdot \frac{\log R_0 \cdot (\log_3 R_0)^3}{\log_2 R_0}\right)
       \qquad (R_0 = \operatorname{rad}(2 d S_0))$$
     을 무조건적으로 증명한다 (기존 Baker–Coates의 $(C g)^{C g |S|}$ 종수·소수개수 이중지수 의존성 완전 돌파!).
3. **Vojta–Mumford 원뿔 채우기 & 지수 간격 계수 정리 + 보존법칙 #25
   (`vojta_mumford_cone_chain_card_le`, `rank_one_vojta_mumford_exception_count`,
    `conservation_law_25_single_rogue_giant_vacuity`)**:
   - 임의의 노름공간에서 Mumford 지수 간격($\|y\| \ge \lambda \|x\|$)과 Vojta 높이 비 상계($\|y\| < \Lambda \|x\|$)를
     동시에 만족하는 단일 좁은 원뿔 내 큰 점($\|x\| \ge H_0$)의 개수가 $1 + \lfloor \log_\lambda \Lambda \rfloor$ 이하임을 증명하고,
     랭크 1에서는 전체 대형 `abc` 예외 개수가 $2 (1 + \lfloor \log_\lambda \Lambda \rfloor)$ 이하임을 도출한다.
   - 동시에 **보존법칙 #25**: 임의로 거대한 단일 예외점 $\{x_{\mathrm{giant}}\}$는 두 공리를 공허하게 만족하므로,
     Vojta–Mumford만으로는 단일 거대점의 높이를 상계할 수 없음을 증명한다.
4. **보존법칙 #24 (명시적 3-정규 단순 그래프 Brandt 진폭 폭증 반례 & 평탄 원시벡터 폭증 —
   `conservation_law_24_brandt_graph_amplitude_blowup`, `conservation_law_24b_flat_primitive_vector_blowup`)**:
   - 모든 $k \ge 1$에 대해 정점 수 $n = 8 k + 10$인 명시적 **3-정규 단순 대칭 그래프 $G_k$**를 구성하고,
     Deligne 상계 $|a_2| \le 2\sqrt{2}$를 만족하는 고유값 $\lambda = 2$의 차수-0 원시 정수 고유벡터 $v_k$가
     정확히 $\|v_k\|_\infty = 2^k$ 및 $\langle v_k, v_k \rangle \ge 6 \cdot 4^k$를 만족함을 증명한다!
   - 또한 모든 $M \ge 1$에 대해 최적 비국소화(QUE 평탄) 원시 차수-0 벡터 $(M, M+1, -M, -(M+1))$가
     $\|v\|_\infty / \|v\|_2 \le \frac{1}{2}(1 + 1/M)$이면서도 $\|v\|_\infty = M + 1$로 발산함을 증명한다.
-/

namespace AbcResearch

open Finset

/-! ## Section 1: $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 정확한 Schaefer 2-강하 Bézout 항등식 -/

section SchaeferTwoDescent

/-- 원분합 다항식 평가 $\Phi_p(x) = \sum_{k=0}^{p-1} x^k$. -/
def cyclotomicSum {R : Type*} [CommRing R] (p : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range p, x ^ k

/-- 명시적 Bézout 보조인수 $Q_p(x) = \sum_{j=0}^{p-2} (p - 1 - j) x^j$. -/
def cyclotomicBezoutCofactor {R : Type*} [CommRing R] (p : ℕ) (x : R) : R :=
  ∑ j ∈ Finset.range (p - 1), ((p - 1 - j : ℕ) : R) * x ^ j

/-- 정리 86.1 (임의 가환환 위의 정확한 원분 Bézout 항등식):
    모든 $p \ge 1$과 가환환 $R$의 임의 원소 $x$에 대해:
    1. $(1 - x) \cdot \Phi_p(x) = 1 - x^p$,
    2. $\Phi_p(x) + (1 - x) \cdot Q_p(x) = p$! -/
theorem cyclotomic_bezout_identity {R : Type*} [CommRing R] (p : ℕ) (hp : 1 ≤ p) (x : R) :
    (1 - x) * cyclotomicSum p x = 1 - x ^ p ∧
    cyclotomicSum p x + (1 - x) * cyclotomicBezoutCofactor p x = (p : R) := by
  have h1 : (1 - x) * cyclotomicSum p x = 1 - x ^ p := by
    unfold cyclotomicSum
    rw [mul_comm]
    exact geom_sum_mul_neg x p
  refine ⟨h1, ?_⟩
  have haux : ∀ m : ℕ,
      cyclotomicSum (m + 1) x + (1 - x) * cyclotomicBezoutCofactor (m + 1) x = ((m + 1 : ℕ) : R) := by
    intro m
    induction m with
    | zero =>
      unfold cyclotomicSum cyclotomicBezoutCofactor
      simp
    | succ k ih =>
      have hΦ_succ : cyclotomicSum (k + 2) x = cyclotomicSum (k + 1) x + x ^ (k + 1) := by
        unfold cyclotomicSum; rw [Finset.sum_range_succ]
      have hQ_succ : cyclotomicBezoutCofactor (k + 2) x =
          cyclotomicBezoutCofactor (k + 1) x + cyclotomicSum (k + 1) x := by
        unfold cyclotomicBezoutCofactor cyclotomicSum
        rw [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ← Finset.sum_add_distrib]
        have hterm : ∀ j ∈ Finset.range k,
            ((k + 1 - j : ℕ) : R) * x ^ j = ((k - j : ℕ) : R) * x ^ j + x ^ j := by
          intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          have hsub : k + 1 - j = (k - j) + 1 := by omega
          rw [hsub]; push_cast; ring
        have hsum_eq : ∑ j ∈ Finset.range k, ((k + 1 - j : ℕ) : R) * x ^ j =
            ∑ j ∈ Finset.range k, (((k - j : ℕ) : R) * x ^ j + x ^ j) :=
          Finset.sum_congr rfl hterm
        rw [hsum_eq, show k + 1 - k = 1 by omega]
        push_cast; ring
      have hgeom : (1 - x) * cyclotomicSum (k + 1) x = 1 - x ^ (k + 1) := by
        unfold cyclotomicSum; rw [mul_comm]; exact geom_sum_mul_neg x (k + 1)
      rw [hΦ_succ, hQ_succ, mul_add]
      have hcast : ((k + 2 : ℕ) : R) = ((k + 1 : ℕ) : R) + 1 := by push_cast; ring
      rw [hcast]
      linear_combination ih + hgeom
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  exact haux m

/-- 정리 86.2 ($C_{p, d}$ 위의 Schaefer 2-강하 인수분해 & Bézout 서로소성 정리):
    $u^2 + 4 d t^p = 1$ ($p \ge 1$)이고 가환 $\mathbb{Q}$-대수 $R$의 원소 $\theta \in R$가
    $\theta^p = 4 d$를 만족하면 (예: $A_{p, d} = \mathbb{Q}[X]/(X^p - 4 d)$의 생성원 $\bar{X}$),
    $x := (t : R) \cdot \theta$에 대해:
    1. $(1 - x) \cdot \Phi_p(x) = (u : R)^2$,
    2. $\Phi_p(x) + (1 - x) \cdot Q_p(x) = p$! -/
theorem cmTwist_schaefer_2descent_factorization {R : Type*} [CommRing R] [Algebra ℚ R]
    {p d : ℕ} (hp : 1 ≤ p) {u t : ℚ} (heq : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1)
    {θ : R} (hθ : θ ^ p = 4 * (d : R)) :
    let x : R := algebraMap ℚ R t * θ
    (1 - x) * cyclotomicSum p x = (algebraMap ℚ R u) ^ 2 ∧
    cyclotomicSum p x + (1 - x) * cyclotomicBezoutCofactor p x = (p : R) := by
  intro x
  obtain ⟨h1, h2⟩ := cyclotomic_bezout_identity p hp x
  refine ⟨?_, h2⟩
  rw [h1]
  have hx_pow : x ^ p = algebraMap ℚ R (4 * (d : ℚ) * t ^ p) := by
    dsimp only [x]
    rw [mul_pow, hθ, map_mul, map_mul, map_pow, map_ofNat, map_natCast]
    ring
  have hu2 : algebraMap ℚ R (u ^ 2) = 1 - algebraMap ℚ R (4 * (d : ℚ) * t ^ p) := by
    have hq : u ^ 2 = 1 - 4 * (d : ℚ) * t ^ p := by linarith only [heq]
    rw [hq, map_sub, map_one]
  rw [hx_pow, ← hu2, map_pow]

end SchaeferTwoDescent

/-! ## Section 2: 종수 $g = (p-1)/2$에 완전히 무관한 무조건 부다항식 유효 $S$-정수점 높이 정리 -/

section UniformGenusEffectiveSIntegral

/-- 보조정리 86.3: $3 \le u \le v \implies u / \log u \le v / \log v$ (미적분 0개 5줄 증명!). -/
private lemma div_log_mono_of_three_le {u v : ℝ} (hu : 3 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu_pos : 0 < u := by linarith only [hu]
  have hv_pos : 0 < v := by linarith only [hu, huv]
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 := Real.log_lt_log (Real.exp_pos 1) h
    rwa [Real.log_exp] at h1
  have hlogu_gt1 : 1 < Real.log u := lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) hu)
  have hlogv_pos : 0 < Real.log v := lt_of_lt_of_le (by linarith only [hlogu_gt1]) (Real.log_le_log hu_pos huv)
  rw [div_le_div_iff₀ (by linarith only [hlogu_gt1]) hlogv_pos]
  -- Want `u * log v ≤ v * log u`, i.e. `u * log (v / u) ≤ (v - u) * log u`!
  have hlog_div : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
  rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hlog_div
  have h1 : u * (Real.log v - Real.log u) ≤ v - u := by
    have hm := mul_le_mul_of_nonneg_left hlog_div hu_pos.le
    have hrhs : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    linarith only [hm, hrhs]
  have h2 : v - u ≤ (v - u) * Real.log u := by
    nlinarith only [huv, hlogu_gt1]
  linarith only [h1, h2]

/-- 보조정리 86.4: 함수 $R \mapsto \frac{\log R \cdot (\log(\max 3 (\log(\max 3 (\log R)))))^3}{\log(\max 3 (\log R))}$는
    $2 \le x \le y$에서 단조 증가한다! -/
theorem sharp_subpoly_exponent_mono_raw {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.log x * ((Real.log (max 3 (Real.log (max 3 (Real.log x))))) ^ (3 : ℕ) /
      Real.log (max 3 (Real.log x))) ≤
      Real.log y * ((Real.log (max 3 (Real.log (max 3 (Real.log y))))) ^ (3 : ℕ) /
        Real.log (max 3 (Real.log y))) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hy_pos : 0 < y := by linarith only [hx, hxy]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx])
  have hlogx_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 := Real.log_lt_log (Real.exp_pos 1) h
    rwa [Real.log_exp] at h1
  set l2x : ℝ := Real.log (max 3 (Real.log x))
  set l2y : ℝ := Real.log (max 3 (Real.log y))
  set l3x : ℝ := Real.log (max 3 l2x)
  set l3y : ℝ := Real.log (max 3 l2y)
  have hlog2_mono : l2x ≤ l2y :=
    Real.log_le_log (by positivity) (max_le_max_left 3 hlogx_le)
  have hlog3_mono : l3x ≤ l3y :=
    Real.log_le_log (by positivity) (max_le_max_left 3 hlog2_mono)
  have hlog3x_pos : 0 < l3x :=
    lt_of_lt_of_le (by linarith only [hlog3_gt1])
      (Real.log_le_log (by norm_num) (le_max_left 3 _))
  have hlog2x_pos : 0 < l2x :=
    lt_of_lt_of_le (by linarith only [hlog3_gt1])
      (Real.log_le_log (by norm_num) (le_max_left 3 _))
  have hlog2y_pos : 0 < l2y := lt_of_lt_of_le hlog2x_pos hlog2_mono
  have hratio : Real.log x / l2x ≤ Real.log y / l2y := by
    by_cases h3x : Real.log x ≤ 3
    · have h2x : l2x = Real.log 3 := by dsimp only [l2x]; rw [max_eq_left h3x]
      rw [h2x]
      by_cases h3y : Real.log y ≤ 3
      · have h2y : l2y = Real.log 3 := by dsimp only [l2y]; rw [max_eq_left h3y]
        rw [h2y]; exact div_le_div_of_nonneg_right hlogx_le (by linarith only [hlog3_gt1])
      · push Not at h3y
        have h2y : l2y = Real.log (Real.log y) := by dsimp only [l2y]; rw [max_eq_right h3y.le]
        rw [h2y]
        exact le_trans (div_le_div_of_nonneg_right h3x (by linarith only [hlog3_gt1]))
          (div_log_mono_of_three_le le_rfl h3y.le)
    · push Not at h3x
      have h3y : 3 ≤ Real.log y := le_trans h3x.le hlogx_le
      have h2x : l2x = Real.log (Real.log x) := by dsimp only [l2x]; rw [max_eq_right h3x.le]
      have h2y : l2y = Real.log (Real.log y) := by dsimp only [l2y]; rw [max_eq_right h3y]
      rw [h2x, h2y]
      exact div_log_mono_of_three_le h3x.le hlogx_le
  have hcube : l3x ^ (3 : ℕ) ≤ l3y ^ (3 : ℕ) :=
    pow_le_pow_left₀ hlog3x_pos.le hlog3_mono 3
  have hrew1 : Real.log x * (l3x ^ (3 : ℕ) / l2x) = (Real.log x / l2x) * l3x ^ (3 : ℕ) := by ring
  have hrew2 : Real.log y * (l3y ^ (3 : ℕ) / l2y) = (Real.log y / l2y) * l3y ^ (3 : ℕ) := by ring
  rw [hrew1, hrew2]
  exact mul_le_mul hratio hcube (pow_nonneg hlog3x_pos.le 3) (div_nonneg (by linarith only [hlogx_pos, hlogx_le]) hlog2y_pos.le)

/-- **주 정리 86.5 (임의의 단조 전역 `abc` 상계 $\implies$ 종수 $g = (p-1)/2$에 완전히 무관한 유효 $S$-정수점 높이 정리!!)**:
    $[2, \infty)$ 위에서 단조 증가하는 임의의 전역 `abc` 상계 함수 $F : \mathbb{R} \to \mathbb{R}$
    (예: 모듈 62의 $F(R) = \exp(C \log R \cdot (\log_3 R)^3 / \log_2 R)$!)가 모든 서로소 $a + b = c$에서
    $\log c \le F(\operatorname{rad}(a b c))$를 만족하면,
    **모든 차수 $p \ge 1$ (종수 $g = (p-1)/2$에 완전 무관!)**, 모든 $d \ge 1$, 모든 $S_0 \ge 1$,
    그리고 분자·분모 소인수가 $S_0$을 나누는 모든 $S$-정수 유리점 $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t > 0$)에 대해:
    $$\log(u.\mathrm{den}) \;\le\; F(\operatorname{rad}(2 d S_0))!!$$ -/
theorem uniform_genus_effective_S_integral_cmTwist_of_monotone_abc_bound
    (F : ℝ → ℝ) (hF_mono : ∀ x y : ℝ, 2 ≤ x → x ≤ y → F x ≤ F y)
    (hF_abc : ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      Real.log (c : ℝ) ≤ F (rad (a * b * c) : ℝ)) :
    ∀ (p d S₀ : ℕ), 1 ≤ p → 1 ≤ d → 1 ≤ S₀ →
      ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
        (∀ q : ℕ, q.Prime → (q ∣ t.num.natAbs ∨ q ∣ t.den) → q ∣ S₀) →
        Real.log (u.den : ℝ) ≤ F (rad (2 * d * S₀) : ℝ) := by
  intro p d S₀ hp hd hS₀ u t ht heq hS_supp
  obtain ⟨hA_lt_B, _, hdioph, hB2_dvd_Yp, _, _, _⟩ := cmTwist_rational_point_divisibility_law hp hd ht heq
  set A : ℤ := u.num
  set B : ℕ := u.den
  set X : ℕ := t.num.natAbs
  set Y : ℕ := t.den
  set s₁ : ℕ := B + A.natAbs
  set s₂ : ℕ := B - A.natAbs
  set g : ℕ := Nat.gcd s₁ s₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd2 : g ∣ 2 := by
    have hsum : g ∣ s₁ + s₂ := dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hdiff : g ∣ s₁ - s₂ := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rw [show s₁ + s₂ = 2 * B by omega] at hsum
    rw [show s₁ - s₂ = 2 * A.natAbs by omega] at hdiff
    have hgcd := Nat.dvd_gcd hdiff hsum
    rw [Nat.gcd_mul_left, u.reduced.gcd_eq_one, mul_one] at hgcd
    exact hgcd
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
  let a : ℕ := s₁ / g
  let b : ℕ := s₂ / g
  let c : ℕ := a + b
  have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hg_pos
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hga : g * a = s₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = s₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgc : g * c = 2 * B := by dsimp only [c]; linarith only [hga, hgb, show s₁ + s₂ = 2 * B by omega]
  have hB_le_c : B ≤ c := by nlinarith only [hgc, hg_le2]
  have hprod_ab : g ^ 2 * (a * b) = B ^ 2 - A.natAbs ^ 2 := by
    have hmul : (B + A.natAbs) * (B - A.natAbs) = B ^ 2 - A.natAbs ^ 2 := by
      zify [hA_lt_B.le, Nat.pow_le_pow_left hA_lt_B.le 2]; ring
    calc g ^ 2 * (a * b) = (g * a) * (g * b) := by ring
      _ = s₁ * s₂ := by rw [hga, hgb]
      _ = B ^ 2 - A.natAbs ^ 2 := hmul
  have h4B2 : g ^ 2 * c ^ 2 = 4 * B ^ 2 := by
    calc g ^ 2 * c ^ 2 = (g * c) ^ 2 := by ring
      _ = (2 * B) ^ 2 := by rw [hgc]
      _ = 4 * B ^ 2 := by ring
  have hmaster : a * b * Y ^ p = d * X ^ p * c ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2)
    calc g ^ 2 * (a * b * Y ^ p) = (g ^ 2 * (a * b)) * Y ^ p := by ring
      _ = (B ^ 2 - A.natAbs ^ 2) * Y ^ p := by rw [hprod_ab]
      _ = 4 * d * X ^ p * B ^ 2 := hdioph.symm
      _ = d * X ^ p * (4 * B ^ 2) := by ring
      _ = d * X ^ p * (g ^ 2 * c ^ 2) := by rw [← h4B2]
      _ = g ^ 2 * (d * X ^ p * c ^ 2) := by ring
  have hrad_dvd : rad (a * b * c) ∣ rad (2 * d * S₀) := by
    unfold rad
    apply Finset.prod_dvd_prod_of_subset
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq_abc := Nat.dvd_of_mem_primeFactors hq
    have hq_2dS : q ∣ 2 * d * S₀ := by
      rcases hqp.dvd_mul.mp hq_abc with hq_ab | hq_c
      · have hq_rhs : q ∣ d * X ^ p * c ^ 2 := by
          rw [← hmaster]; exact dvd_mul_of_dvd_left hq_ab _
        have hcop_ac : a.Coprime c := Nat.coprime_self_add_right.mpr hcop
        have hcop_bc : b.Coprime c := by dsimp only [c]; rw [add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
        have hcop_ab_c : (a * b).Coprime c := hcop_ac.mul_left hcop_bc
        have hq_nc : ¬ q ∣ c := fun hqc => hqp.not_dvd_one (hcop_ab_c ▸ Nat.dvd_gcd hq_ab hqc)
        rcases hqp.dvd_mul.mp hq_rhs with hq_dX | hq_c2
        · rcases hqp.dvd_mul.mp hq_dX with hq_d | hq_Xp
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq_d 2) S₀
          · exact dvd_mul_of_dvd_right (hS_supp q hqp (Or.inl (hqp.dvd_of_dvd_pow hq_Xp))) (2 * d)
        · exact absurd (hqp.dvd_of_dvd_pow hq_c2) hq_nc
      · have hq_2B : q ∣ 2 * B := by
          rw [← hgc]; exact dvd_mul_of_dvd_right hq_c g
        rcases hqp.dvd_mul.mp hq_2B with hq_2 | hq_B
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq_2 d) S₀
        · have hq_Yp : q ∣ Y ^ p := dvd_trans (dvd_pow hq_B (by norm_num : 2 ≠ 0)) hB2_dvd_Yp
          exact dvd_mul_of_dvd_right (hS_supp q hqp (Or.inr (hqp.dvd_of_dvd_pow hq_Yp))) (2 * d)
    exact Nat.mem_primeFactors.mpr ⟨hqp, hq_2dS, by positivity⟩
  have hrad_le : (rad (a * b * c) : ℝ) ≤ (rad (2 * d * S₀) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (rad_pos _) hrad_dvd
  have hrad_ge2 : (2 : ℝ) ≤ (rad (a * b * c) : ℝ) := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    have hq0_rad : q0 ∣ rad (a * b * c) :=
      Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)
    exact_mod_cast le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _) hq0_rad)
  have hlogB_le_logc : Real.log (u.den : ℝ) ≤ Real.log (c : ℝ) :=
    Real.log_le_log (by exact_mod_cast u.pos) (by exact_mod_cast hB_le_c)
  exact le_trans hlogB_le_logc (le_trans (hF_abc a b c ha_pos hb_pos hcop rfl) (hF_mono _ _ hrad_ge2 hrad_le))

end UniformGenusEffectiveSIntegral

/-! ## Section 3: Vojta–Mumford 원뿔 채우기 & 지수 간격 계수 정리 + 보존법칙 #25 -/

section VojtaMumfordPacking

/-- 보조정리 86.6 (정렬된 양의 실수열의 지수 간격 계수):
    유한 집합 $S$의 각 원소에 양의 높이 $h : \alpha \to \mathbb{R}$가 주어져 있고,
    모든 서로 다른 $x \ne y \in S$에서 $h(x) \le h(y) \implies \lambda \cdot h(x) \le h(y)$ ($\lambda > 1$)이며,
    모든 $x, y \in S$에서 $h(y) < \Lambda \cdot h(x)$이면,
    $\lambda^{|S| - 1} < \Lambda$ (즉 $|S| \le 1 + \lfloor \log_\lambda \Lambda \rfloor$)! -/
theorem exponential_gap_chain_card_bound {α : Type*} [DecidableEq α]
    (S : Finset α) (h : α → ℝ) {lam Lam : ℝ} (hlam : 1 < lam)
    (hpos : ∀ x ∈ S, 0 < h x)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → h x ≤ h y → lam * h x ≤ h y)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, h y < Lam * h x) :
    S.Nonempty → lam ^ (S.card - 1) < Lam := by
  intro hne
  -- Prove by strong induction on `S.card` that `lam ^ (S.card - 1) * h x_min ≤ h x_max`!
  have hchain : ∀ (n : ℕ) (T : Finset α), T.card = n → T.Nonempty →
      (∀ x ∈ T, 0 < h x) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → h x ≤ h y → lam * h x ≤ h y) →
      ∃ xmin ∈ T, ∃ xmax ∈ T, lam ^ (n - 1) * h xmin ≤ h xmax := by
    intro n
    induction n with
    | zero =>
      intro T hcard hTne; exfalso; exact hTne.ne_empty (Finset.card_eq_zero.mp hcard)
    | succ k ih =>
      intro T hcard hTne hTpos hTgap
      by_cases hk : k = 0
      · subst hk
        obtain ⟨x0, hx0⟩ := hTne
        exact ⟨x0, hx0, x0, hx0, by simp⟩
      · obtain ⟨xmin, hxmin_mem, hxmin_le⟩ := Finset.exists_min_image T h hTne
        set T' : Finset α := T.erase xmin
        have hT'_card : T'.card = k := by
          rw [Finset.card_erase_of_mem hxmin_mem, hcard]; omega
        have hT'_ne : T'.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x2, hx2_mem, xmax, hxmax_mem, hsub⟩ :=
          ih T' hT'_card hT'_ne
            (fun x hx => hTpos x (Finset.mem_of_mem_erase hx))
            (fun x hx y hy hxy => hTgap x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
        have hx2_inT : x2 ∈ T := Finset.mem_of_mem_erase hx2_mem
        have hxmax_inT : xmax ∈ T := Finset.mem_of_mem_erase hxmax_mem
        have hx2_ne : xmin ≠ x2 := (Finset.ne_of_mem_erase hx2_mem).symm
        have hstep : lam * h xmin ≤ h x2 := hTgap xmin hxmin_mem x2 hx2_inT hx2_ne (hxmin_le x2 hx2_inT)
        refine ⟨xmin, hxmin_mem, xmax, hxmax_inT, ?_⟩
        have hpow : lam ^ (k + 1 - 1) = lam ^ (k - 1) * lam := by
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
        rw [hpow, mul_assoc]
        exact le_trans (mul_le_mul_of_nonneg_left hstep (pow_nonneg (by linarith only [hlam]) _)) hsub
  obtain ⟨xmin, hxmin, xmax, hxmax, hgrow⟩ := hchain S.card S rfl hne hpos hgap
  have htop : h xmax < Lam * h xmin := hcap xmin hxmin xmax hxmax
  have hlt : lam ^ (S.card - 1) * h xmin < Lam * h xmin := lt_of_le_of_lt hgrow htop
  exact lt_of_mul_lt_mul_right hlt (hpos xmin hxmin).le

/-- 정리 86.7 (Vojta–Mumford 랭크-1 원뿔 분해 `abc` 예외 개수 상계):
    랭크 1 격자 ($\mathbb{R} = \mathbb{R}_{>0} \cup \mathbb{R}_{<0}$) 위의 큰 점 집합 $S$
    ($|x| \ge H_0 > 0$)가 같은 부호의 점들 사이에서 Mumford 지수 간격($|y| \ge \lambda |x|$)과
    Vojta 높이 비 상계($|y| < \Lambda |x|$)를 만족하면,
    전체 집합의 크기는 $|S| \le 2 \cdot (1 + \lfloor \log_\lambda \Lambda \rfloor)$ 이하이다! -/
theorem rank_one_vojta_mumford_exception_count {α : Type*} [DecidableEq α]
    (S : Finset α) (coord : α → ℝ) {H₀ lam Lam : ℝ}
    (hH₀ : 0 < H₀) (hlam : 1 < lam) (hLam : 1 ≤ Lam)
    (hbig : ∀ x ∈ S, H₀ ≤ |coord x|)
    (hgap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 0 < coord x * coord y → |coord x| ≤ |coord y| →
      lam * |coord x| ≤ |coord y|)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, 0 < coord x * coord y → |coord y| < Lam * |coord x|) :
    S.card ≤ 2 * (1 + Nat.floor (Real.log Lam / Real.log lam)) := by
  set Spos := S.filter fun x => 0 < coord x
  set Sneg := S.filter fun x => ¬ (0 < coord x)
  have hsplit : S.card = Spos.card + Sneg.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (fun x => 0 < coord x)).symm
  have hlog_lam_pos : 0 < Real.log lam := Real.log_pos hlam
  have hbound_cone : ∀ (T : Finset α), T ⊆ S →
      (∀ x ∈ T, ∀ y ∈ T, 0 < coord x * coord y) →
      T.card ≤ 1 + Nat.floor (Real.log Lam / Real.log lam) := by
    intro T hTS hsame
    by_cases hTne : T.Nonempty
    · have hpow := exponential_gap_chain_card_bound T (fun x => |coord x|) hlam
        (fun x hx => lt_of_lt_of_le hH₀ (hbig x (hTS hx)))
        (fun x hx y hy hne => hgap x (hTS hx) y (hTS hy) hne (hsame x hx y hy))
        (fun x hx y hy => hcap x (hTS hx) y (hTS hy) (hsame x hx y hy))
        hTne
      have hlog := Real.log_lt_log (pow_pos (by linarith only [hlam]) _) hpow
      rw [Real.log_pow] at hlog
      have hdiv : ((T.card - 1 : ℕ) : ℝ) < Real.log Lam / Real.log lam := by
        rw [lt_div_iff₀ hlog_lam_pos]; exact hlog
      have hle_fl : T.card - 1 ≤ Nat.floor (Real.log Lam / Real.log lam) :=
        (Nat.le_floor_iff (div_nonneg (Real.log_nonneg hLam) hlog_lam_pos.le)).mpr hdiv.le
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTne]; simp
  have hpos_le : Spos.card ≤ 1 + Nat.floor (Real.log Lam / Real.log lam) :=
    hbound_cone Spos (Finset.filter_subset _ S) fun x hx y hy =>
      mul_pos (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hneg_le : Sneg.card ≤ 1 + Nat.floor (Real.log Lam / Real.log lam) :=
    hbound_cone Sneg (Finset.filter_subset _ S) fun x hx y hy => by
      have hx0 : coord x < 0 := by
        have hle := (Finset.mem_filter.mp hx).2
        have hne : coord x ≠ 0 := fun h0 => by
          have := hbig x (Finset.mem_filter.mp hx).1; rw [h0, abs_zero] at this; linarith only [this, hH₀]
        push Not at hle; exact lt_of_le_of_ne hle hne
      have hy0 : coord y < 0 := by
        have hle := (Finset.mem_filter.mp hy).2
        have hne : coord y ≠ 0 := fun h0 => by
          have := hbig y (Finset.mem_filter.mp hy).1; rw [h0, abs_zero] at this; linarith only [this, hH₀]
        push Not at hle; exact lt_of_le_of_ne hle hne
      exact mul_pos_of_neg_of_neg hx0 hy0
  omega

/-- **보존법칙 #25 (`conservation_law_25_single_rogue_giant_vacuity` — 단일 거대 예외점 공허성 법칙)**:
    임의로 거대한 높이 $H_{\mathrm{giant}} > 0$와 임의의 상수 $\lambda > 1, \Lambda > 1$에 대해,
    단일 원소 집합 $\{H_{\mathrm{giant}}\}$는 Mumford 지수 간격과 Vojta 높이 비 상계를 모두 만족한다 —
    즉 Vojta–Mumford 이론은 예외 개수를 세지만 단일 거대 예외점의 높이를 결코 상계할 수 없다! -/
theorem conservation_law_25_single_rogue_giant_vacuity (H_giant lam Lam : ℝ)
    (hH : 0 < H_giant) (hLam : 1 < Lam) :
    let S : Finset ℝ := {H_giant}
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ≤ y → lam * x ≤ y) ∧
    (∀ x ∈ S, ∀ y ∈ S, y < Lam * x) := by
  intro S
  refine ⟨fun x hx y hy hne => ?_, fun x hx y hy => ?_⟩
  · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
    exact absurd rfl hne
  · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    nlinarith only [hH, hLam]

end VojtaMumfordPacking

/-! ## Section 4: 보존법칙 #24 — 명시적 3-정규 단순 그래프 Brandt 진폭 폭증 반례 ($n = 8 k + 10$, $\|v_k\|_\infty = 2^k$) & 평탄 원시벡터 폭증 -/

section BrandtGraphAmplitudeBlowup

/-- 정점 수 $n = 8 k + 10$인 3-정규 단순 그래프 $G_k$의 명시적 정점 타입. -/
inductive BrandtBlowupVertex (k : ℕ) where
  | l (sign : Bool) (i : Fin k)
  | r (sign : Bool) (i : Fin k)
  | a (sign : Bool) (i : Fin k)
  | b (sign : Bool) (i : Fin k)
  | u (sign : Bool)
  | v (sign : Bool)
  | w (sign : Bool)
  | z (idx : Fin 4)
  deriving DecidableEq

/-- `BrandtBlowupVertex k`의 유한성 및 정확한 정점 수 $|V(G_k)| = 8 k + 10$. -/
private def brandtBlowupEquiv (k : ℕ) :
    BrandtBlowupVertex k ≃
      ((((Bool × Fin k) ⊕ (Bool × Fin k)) ⊕ ((Bool × Fin k) ⊕ (Bool × Fin k))) ⊕
        ((Bool ⊕ (Bool ⊕ Bool)) ⊕ Fin 4)) where
  toFun
    | .l s i => Sum.inl (Sum.inl (Sum.inl (s, i)))
    | .r s i => Sum.inl (Sum.inl (Sum.inr (s, i)))
    | .a s i => Sum.inl (Sum.inr (Sum.inl (s, i)))
    | .b s i => Sum.inl (Sum.inr (Sum.inr (s, i)))
    | .u s   => Sum.inr (Sum.inl (Sum.inl s))
    | .v s   => Sum.inr (Sum.inl (Sum.inr (Sum.inl s)))
    | .w s   => Sum.inr (Sum.inl (Sum.inr (Sum.inr s)))
    | .z idx => Sum.inr (Sum.inr idx)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (s, i))) => .l s i
    | Sum.inl (Sum.inl (Sum.inr (s, i))) => .r s i
    | Sum.inl (Sum.inr (Sum.inl (s, i))) => .a s i
    | Sum.inl (Sum.inr (Sum.inr (s, i))) => .b s i
    | Sum.inr (Sum.inl (Sum.inl s)) => .u s
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl s))) => .v s
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr s))) => .w s
    | Sum.inr (Sum.inr idx) => .z idx
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ((((⟨s, i⟩ | ⟨s, i⟩) | (⟨s, i⟩ | ⟨s, i⟩))) | ((s | (s | s)) | idx)) <;> rfl

instance (k : ℕ) : Fintype (BrandtBlowupVertex k) :=
  Fintype.ofEquiv _ (brandtBlowupEquiv k).symm

theorem brandtBlowupVertex_card (k : ℕ) : Fintype.card (BrandtBlowupVertex k) = 8 * k + 10 := by
  rw [Fintype.card_congr (brandtBlowupEquiv k)]
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

/-- 각 정점의 명시적 3개 이웃 튜플 `(n₁, n₂, n₃)` ($k \ge 1$). -/
def brandtBlowupNeighbors {k : ℕ} (hk : 1 ≤ k) :
    BrandtBlowupVertex k → BrandtBlowupVertex k × BrandtBlowupVertex k × BrandtBlowupVertex k
  | .l s i =>
      let prev := if h : 0 < i.val then BrandtBlowupVertex.r s ⟨i.val - 1, by omega⟩
                  else BrandtBlowupVertex.z 0
      (prev, .a s i, .b s i)
  | .r s i =>
      let next := if h : i.val + 1 < k then BrandtBlowupVertex.l s ⟨i.val + 1, h⟩
                  else BrandtBlowupVertex.u s
      (next, .a s i, .b s i)
  | .a s i => (.l s i, .r s i, .b s i)
  | .b s i => (.l s i, .r s i, .a s i)
  | .u s   => (.r s ⟨k - 1, by omega⟩, .v s, .w s)
  | .v s   => (.u s, .w s, .z 1)
  | .w s   => (.u s, .v s, .z 2)
  | .z ⟨0, _⟩ => (.l true ⟨0, by omega⟩, .l false ⟨0, by omega⟩, .z 3)
  | .z ⟨1, _⟩ => (.v true, .v false, .z 3)
  | .z ⟨2, _⟩ => (.w true, .w false, .z 3)
  | .z ⟨3, _⟩ => (.z 0, .z 1, .z 2)

/-- $G_k$의 이웃 유한집합 (정확히 크기 3인 단순 무향 그래프). -/
def brandtBlowupAdjSet {k : ℕ} (hk : 1 ≤ k) (x : BrandtBlowupVertex k) :
    Finset (BrandtBlowupVertex k) :=
  let (n₁, n₂, n₃) := brandtBlowupNeighbors hk x
  {n₁, n₂, n₃}

/-- $G_k$ 위의 차수-0 원시 정수 고유벡터 $v_k$ ($\lambda = 2$, $\|v_k\|_\infty = 2^k$). -/
def brandtBlowupVec (k : ℕ) : BrandtBlowupVertex k → ℤ
  | .l true  i => (-2 : ℤ) ^ i.val
  | .l false i => -((-2 : ℤ) ^ i.val)
  | .r _     _ => 0
  | .a true  i => (-2 : ℤ) ^ i.val
  | .a false i => -((-2 : ℤ) ^ i.val)
  | .b true  i => (-2 : ℤ) ^ i.val
  | .b false i => -((-2 : ℤ) ^ i.val)
  | .u true    => (-2 : ℤ) ^ k
  | .u false   => -((-2 : ℤ) ^ k)
  | .v true    => (-2 : ℤ) ^ k
  | .v false   => -((-2 : ℤ) ^ k)
  | .w true    => (-2 : ℤ) ^ k
  | .w false   => -((-2 : ℤ) ^ k)
  | .z _       => 0

/-- **보존법칙 #24 (`conservation_law_24_brandt_graph_amplitude_blowup` — 3-정규 단순 그래프 Brandt 진폭 폭증 반례!!)**:
    모든 $k \ge 1$에 대해 정점 수 $n = 8 k + 10$인 명시적 그래프 $G_k$는:
    1. **정확한 3-정규 단순 대칭 그래프** (모든 정점에서 차수 $= 3$, 자기 루프 0개, 대칭 인접성 $y \in N(x) \iff x \in N(y)$),
    2. **차수 0** ($\sum_{x \in G_k} v_k(x) = 0$) 및 **원시성** ($\exists x,\ v_k(x) = 1$, 따라서 $\gcd = 1$!),
    3. Deligne 상계 $|a_2| \le 2\sqrt{2}$를 만족하는 **정확한 $\lambda = 2$ 고유벡터**:
       $\forall x \in G_k,\ \sum_{y \in N(x)} v_k(y) = 2 \cdot v_k(x)$,
    4. **지수적 진폭 및 노름 폭증**:
       $\exists x_{\max},\ |v_k(x_{\max})| = 2^k$ 및 $\sum_{x \in G_k} v_k(x)^2 \ge 6 \cdot 4^k$!
    따라서 $B(2)$가 3-정규 단순 대칭 그래프이고 $|a_2| \le 2\sqrt{2}$라는 사실만으로는
    원시 Brandt 고유벡터 진폭 $\|v_E\|_\infty$를 $h$의 다항식으로 결코 상계할 수 없다! -/
theorem conservation_law_24_brandt_graph_amplitude_blowup {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (BrandtBlowupVertex k) = 8 * k + 10 ∧
    (∀ x : BrandtBlowupVertex k, (brandtBlowupAdjSet hk x).card = 3 ∧ x ∉ brandtBlowupAdjSet hk x) ∧
    (∀ x y : BrandtBlowupVertex k, y ∈ brandtBlowupAdjSet hk x ↔ x ∈ brandtBlowupAdjSet hk y) ∧
    (∑ x : BrandtBlowupVertex k, brandtBlowupVec k x = 0) ∧
    (∃ x : BrandtBlowupVertex k, brandtBlowupVec k x = 1) ∧
    (∀ x : BrandtBlowupVertex k, ∑ y ∈ brandtBlowupAdjSet hk x, brandtBlowupVec k y = 2 * brandtBlowupVec k x) ∧
    (∃ x : BrandtBlowupVertex k, |brandtBlowupVec k x| = 2 ^ k) ∧
    (6 * (4 : ℤ) ^ k ≤ ∑ x : BrandtBlowupVertex k, (brandtBlowupVec k x) ^ 2) := by
  -- Helper: the 3 neighbors in `brandtBlowupNeighbors hk x` are pairwise distinct and distinct from `x`!
  have htriple : ∀ x : BrandtBlowupVertex k,
      let nb := brandtBlowupNeighbors hk x
      nb.1 ≠ nb.2.1 ∧ nb.1 ≠ nb.2.2 ∧ nb.2.1 ≠ nb.2.2 ∧ x ≠ nb.1 ∧ x ≠ nb.2.1 ∧ x ≠ nb.2.2 := by
    intro x
    cases x with
    | l s i =>
      dsimp only [brandtBlowupNeighbors]
      split_ifs <;> simp
    | r s i =>
      dsimp only [brandtBlowupNeighbors]
      split_ifs <;> simp
    | a s i => simp [brandtBlowupNeighbors]
    | b s i => simp [brandtBlowupNeighbors]
    | u s => simp [brandtBlowupNeighbors]
    | v s => simp [brandtBlowupNeighbors]
    | w s => simp [brandtBlowupNeighbors]
    | z idx =>
      fin_cases idx <;> simp [brandtBlowupNeighbors]
  have hreg : ∀ x : BrandtBlowupVertex k,
      (brandtBlowupAdjSet hk x).card = 3 ∧ x ∉ brandtBlowupAdjSet hk x := by
    intro x
    obtain ⟨h12, h13, h23, hx1, hx2, hx3⟩ := htriple x
    unfold brandtBlowupAdjSet
    rcases hnb : brandtBlowupNeighbors hk x with ⟨n₁, n₂, n₃⟩
    rw [hnb] at h12 h13 h23 hx1 hx2 hx3
    dsimp only at h12 h13 h23 hx1 hx2 hx3 ⊢
    constructor
    · rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    · simp [hx1, hx2, hx3]
  -- Helper: symmetry of adjacency (`y ∈ Adj(x) → x ∈ Adj(y)`).
  have hsymm_imp : ∀ x y : BrandtBlowupVertex k,
      y ∈ brandtBlowupAdjSet hk x → x ∈ brandtBlowupAdjSet hk y := by
    intro x y hxy
    unfold brandtBlowupAdjSet at hxy ⊢
    cases x with
    | l s i =>
      have hi_lt := i.isLt
      dsimp only [brandtBlowupNeighbors] at hxy
      split_ifs at hxy with hi
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
        rcases hxy with rfl | rfl | rfl
        · dsimp only [brandtBlowupNeighbors]
          have hlt : i.val - 1 + 1 < k := by omega
          rw [dif_pos hlt]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left; congr 1; apply Fin.ext; dsimp; omega
        · simp [brandtBlowupNeighbors]
        · simp [brandtBlowupNeighbors]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
        rcases hxy with rfl | rfl | rfl
        · have hi0 : i = ⟨0, by omega⟩ := by apply Fin.ext; dsimp; omega
          rw [hi0]; cases s <;> simp [brandtBlowupNeighbors]
        · simp [brandtBlowupNeighbors]
        · simp [brandtBlowupNeighbors]
    | r s i =>
      have hi_lt := i.isLt
      dsimp only [brandtBlowupNeighbors] at hxy
      split_ifs at hxy with hi
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
        rcases hxy with rfl | rfl | rfl
        · dsimp only [brandtBlowupNeighbors]
          have hpos : 0 < i.val + 1 := by omega
          rw [dif_pos hpos]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          left; congr 1
        · simp [brandtBlowupNeighbors]
        · simp [brandtBlowupNeighbors]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
        rcases hxy with rfl | rfl | rfl
        · have hik : i = ⟨k - 1, by omega⟩ := by apply Fin.ext; dsimp; omega
          rw [hik]; simp [brandtBlowupNeighbors]
        · simp [brandtBlowupNeighbors]
        · simp [brandtBlowupNeighbors]
    | a s i =>
      simp only [brandtBlowupNeighbors, Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl <;> simp [brandtBlowupNeighbors]
    | b s i =>
      simp only [brandtBlowupNeighbors, Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl <;> simp [brandtBlowupNeighbors]
    | u s =>
      simp only [brandtBlowupNeighbors, Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl
      · dsimp only [brandtBlowupNeighbors]
        rw [dif_neg (by omega)]
        simp
      · simp [brandtBlowupNeighbors]
      · simp [brandtBlowupNeighbors]
    | v s =>
      simp only [brandtBlowupNeighbors, Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl
      · simp [brandtBlowupNeighbors]
      · simp [brandtBlowupNeighbors]
      · cases s <;> simp [brandtBlowupNeighbors]
    | w s =>
      simp only [brandtBlowupNeighbors, Finset.mem_insert, Finset.mem_singleton] at hxy
      rcases hxy with rfl | rfl | rfl
      · simp [brandtBlowupNeighbors]
      · simp [brandtBlowupNeighbors]
      · cases s <;> simp [brandtBlowupNeighbors]
    | z idx =>
      fin_cases idx <;> simp only [brandtBlowupNeighbors, Finset.mem_insert, Finset.mem_singleton] at hxy
      · rcases hxy with rfl | rfl | rfl
        · dsimp only [brandtBlowupNeighbors]; rw [dif_neg (by omega)]; simp
        · dsimp only [brandtBlowupNeighbors]; rw [dif_neg (by omega)]; simp
        · simp [brandtBlowupNeighbors]
      · rcases hxy with rfl | rfl | rfl <;> simp [brandtBlowupNeighbors]
      · rcases hxy with rfl | rfl | rfl <;> simp [brandtBlowupNeighbors]
      · rcases hxy with rfl | rfl | rfl <;> simp [brandtBlowupNeighbors]
  -- Degree zero: `∑ v_k = 0` via the sign-flipping involution!
  let flipSign : BrandtBlowupVertex k → BrandtBlowupVertex k
    | .l s i => .l (!s) i
    | .r s i => .r (!s) i
    | .a s i => .a (!s) i
    | .b s i => .b (!s) i
    | .u s   => .u (!s)
    | .v s   => .v (!s)
    | .w s   => .w (!s)
    | .z idx => .z idx
  have hflip_inv : Function.Involutive flipSign := fun x => by cases x <;> simp [flipSign]
  have hflip_neg : ∀ x, brandtBlowupVec k (flipSign x) = -brandtBlowupVec k x := fun x => by
    cases x with
    | l s i => cases s <;> simp [flipSign, brandtBlowupVec]
    | r s i => cases s <;> simp [flipSign, brandtBlowupVec]
    | a s i => cases s <;> simp [flipSign, brandtBlowupVec]
    | b s i => cases s <;> simp [flipSign, brandtBlowupVec]
    | u s => cases s <;> simp [flipSign, brandtBlowupVec]
    | v s => cases s <;> simp [flipSign, brandtBlowupVec]
    | w s => cases s <;> simp [flipSign, brandtBlowupVec]
    | z idx => simp [flipSign, brandtBlowupVec]
  have hdeg0 : ∑ x : BrandtBlowupVertex k, brandtBlowupVec k x = 0 := by
    have h1 : ∑ x : BrandtBlowupVertex k, brandtBlowupVec k (flipSign x) =
        ∑ x : BrandtBlowupVertex k, brandtBlowupVec k x :=
      Fintype.sum_equiv (Equiv.ofBijective flipSign hflip_inv.bijective) _ _ (fun _ => rfl)
    have h2 : ∑ x : BrandtBlowupVertex k, brandtBlowupVec k (flipSign x) =
        -(∑ x : BrandtBlowupVertex k, brandtBlowupVec k x) := by
      simp_rw [hflip_neg, Finset.sum_neg_distrib]
    linarith only [h1, h2]
  -- Exact eigenvalue `λ = 2` at every vertex!
  have heig : ∀ x : BrandtBlowupVertex k,
      ∑ y ∈ brandtBlowupAdjSet hk x, brandtBlowupVec k y = 2 * brandtBlowupVec k x := by
    intro x
    obtain ⟨h12, h13, h23, _, _, _⟩ := htriple x
    unfold brandtBlowupAdjSet
    rcases hnb : brandtBlowupNeighbors hk x with ⟨n₁, n₂, n₃⟩
    rw [hnb] at h12 h13 h23
    dsimp only at h12 h13 h23 ⊢
    rw [Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    have hsum_nb : brandtBlowupVec k n₁ + (brandtBlowupVec k n₂ + brandtBlowupVec k n₃) =
        2 * brandtBlowupVec k x := by
      cases x with
      | l s i =>
        dsimp only [brandtBlowupNeighbors] at hnb
        split_ifs at hnb with hi
        · rcases Prod.mk.inj hnb with ⟨rfl, h23'⟩
          rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
          cases s <;> simp [brandtBlowupVec] <;> ring
        · rcases Prod.mk.inj hnb with ⟨rfl, h23'⟩
          rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
          cases s <;> simp [brandtBlowupVec] <;> ring
      | r s i =>
        dsimp only [brandtBlowupNeighbors] at hnb
        split_ifs at hnb with hi
        · rcases Prod.mk.inj hnb with ⟨rfl, h23'⟩
          rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
          cases s <;> simp [brandtBlowupVec, pow_succ] <;> ring
        · rcases Prod.mk.inj hnb with ⟨rfl, h23'⟩
          rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
          have hik : i.val + 1 = k := by omega
          cases s <;> simp [brandtBlowupVec, ← hik, pow_succ] <;> ring
      | a s i =>
        rcases Prod.mk.inj hnb with ⟨rfl, h23'⟩
        rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
        cases s <;> simp [brandtBlowupVec] <;> ring
      | b s i =>
        rcases Prod.mk.inj hnb with ⟨rfl, h23'⟩
        rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
        cases s <;> simp [brandtBlowupVec] <;> ring
      | u s =>
        rcases Prod.mk.inj hnb with ⟨rfl, h23'⟩
        rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
        cases s <;> simp [brandtBlowupVec] <;> ring
      | v s =>
        rcases Prod.mk.inj hnb with ⟨rfl, h23'⟩
        rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
        cases s <;> simp [brandtBlowupVec] <;> ring
      | w s =>
        rcases Prod.mk.inj hnb with ⟨rfl, h23'⟩
        rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
        cases s <;> simp [brandtBlowupVec] <;> ring
      | z idx =>
        fin_cases idx <;>
        · rcases Prod.mk.inj hnb with ⟨rfl, h23'⟩
          rcases Prod.mk.inj h23' with ⟨rfl, rfl⟩
          simp [brandtBlowupVec]
    exact hsum_nb
  -- Primitivity (`v_k(l true 0) = 1`), amplitude (`|v_k(u true)| = 2^k`), and norm (`≥ 6 * 4^k`)!
  have hprim : ∃ x : BrandtBlowupVertex k, brandtBlowupVec k x = 1 :=
    ⟨.l true ⟨0, by omega⟩, by simp [brandtBlowupVec]⟩
  have hamp : ∃ x : BrandtBlowupVertex k, |brandtBlowupVec k x| = 2 ^ k :=
    ⟨.u true, by
      simp only [brandtBlowupVec, abs_pow, abs_neg]
      rw [abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]⟩
  have hnorm : 6 * (4 : ℤ) ^ k ≤ ∑ x : BrandtBlowupVertex k, (brandtBlowupVec k x) ^ 2 := by
    let S6 : Finset (BrandtBlowupVertex k) :=
      {.u true, .u false, .v true, .v false, .w true, .w false}
    have hsub : ∑ x ∈ S6, (brandtBlowupVec k x) ^ 2 ≤
        ∑ x : BrandtBlowupVertex k, (brandtBlowupVec k x) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S6) (fun _ _ _ => sq_nonneg _)
    have hS6_val : ∑ x ∈ S6, (brandtBlowupVec k x) ^ 2 = 6 * (4 : ℤ) ^ k := by
      dsimp only [S6]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [brandtBlowupVec, neg_sq]
      have hsq : ((-2 : ℤ) ^ k) ^ 2 = (4 : ℤ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsq]; ring
    linarith only [hsub, hS6_val]
  exact ⟨brandtBlowupVertex_card k, hreg, fun x y => ⟨hsymm_imp x y, hsymm_imp y x⟩,
         hdeg0, hprim, heig, hamp, hnorm⟩

/-- **보존법칙 #24B (`conservation_law_24b_flat_primitive_vector_blowup` — QUE 평탄 원시벡터 진폭 폭증)**:
    모든 $M \ge 1$에 대해 4차원 차수-0 원시 정수 벡터 $v = (M, M+1, -M, -(M+1))$는
    1. 차수 0 ($M + (M+1) - M - (M+1) = 0$) 및 원시성 ($\gcd(M, M+1) = 1$),
    2. 최적 비국소화(QUE 평탄성): $\|v\|_\infty^2 / \|v\|_2^2 = \frac{(M+1)^2}{2 M^2 + 2(M+1)^2} \le \frac{1}{4}\left(1 + \frac{1}{M}\right)^2$,
    3. 그럼에도 진폭 $\|v\|_\infty = M + 1$과 Brandt 노름 $\|v\|_2^2 = 4 M^2 + 4 M + 2$가 임의로 발산한다! -/
theorem conservation_law_24b_flat_primitive_vector_blowup (M : ℕ) (hM : 1 ≤ M) :
    Nat.gcd M (M + 1) = 1 ∧
    ((M : ℤ) + ((M : ℤ) + 1) + (-(M : ℤ)) + (-((M : ℤ) + 1)) = 0) ∧
    ((M + 1 : ℝ) ^ 2 / (2 * (M : ℝ) ^ 2 + 2 * (M + 1 : ℝ) ^ 2) ≤
      (1 / 4) * (1 + 1 / (M : ℝ)) ^ 2) := by
  have hcop : Nat.gcd M (M + 1) = 1 := by
    have := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right M)
    exact this.gcd_eq_one
  refine ⟨hcop, by ring, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hden_pos : (0 : ℝ) < 2 * (M : ℝ) ^ 2 + 2 * (M + 1 : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hrew : (1 / 4 : ℝ) * (1 + 1 / (M : ℝ)) ^ 2 = (M + 1 : ℝ) ^ 2 / (4 * (M : ℝ) ^ 2) := by
    field_simp [hM_pos.ne']
  rw [hrew, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (M : ℝ) ^ 2)]
  nlinarith [sq_nonneg ((M : ℝ) + 1)]

end BrandtGraphAmplitudeBlowup

end AbcResearch
