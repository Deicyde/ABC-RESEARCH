import AbcResearch.Geometry.GenusTwoBiquadraticParallelogramAndLangLowerBound

/-!
# 모듈 103: 1864 Kummer $16_6$ 완전 배치(16 절점·16 트로프), 1847 Göpel 2-항 4차 항등식,
# 및 모든 소수 $p \equiv 2, 3 \pmod 5$에서의 무조건적 비등방성 2-Selmer $p$-진 우성 장애물

모듈 102에서 1864년 Kummer의 6개 트로프($T_\infty, T_0, \dots, T_4$)와 1854년 Chebyshev–Dickson 노름으로부터
전 Kummer 곡면 위의 정확한 2-강하 배가 제곱근 항등식을 구축한 데 이어,
본 모듈 103에서는 **1864년 Kummer의 나머지 10개 쌍-트로프(pair-tropes)와 16개 특이 절점의 완전한 $16_6$ 배치**,
그리고 **1847년 Adolph Göpel의 2-항 4차 정규형 항등식**을 임의의 가환환 $R$ 위에서 분모 없이 증명하고,
이로부터 전체 야코비안 $J(C_{5, d})(\mathbb{Q})$ 위의 모든 정수 Kummer 점에 적용되는
**무조건적 $p \equiv 2, 3 \pmod 5$ (소수 절반 전체!) 비등방성 2-Selmer $p$-진 우성 장애물**을
100% `sorry`-없이 형식화한다.

## 핵심 정리 목록

1. **`kummerPairTrope_square_collapse_and_sixteen_nodes`** (1864 Kummer 16 절점 특이성 & 10 쌍-트로프 완전제곱 붕괴):
   - 모든 16개 절점($O$, 5개 Weierstrass 절점 $W_k$, 10개 쌍-절점 $W_{i, j}$)이 $\widetilde{\mathcal{K}}_{5, d}$ 위에 놓이고,
     네 편미분 $\nabla \widetilde{K}_d = (0, 0, 0, 0)$이 전부 소멸하는 정확한 특이점(node)임을 증명.
   - 모든 10개 쌍-트로프 $L_{\alpha, \zeta\alpha}(w) = 0$ 위에서 $\widetilde{K}_d(w) = d \cdot Q_{\alpha, \zeta\alpha}(w_1, w_2, w_3)^2$
     (완전제곱 원뿔 붕괴!).
   - 각 쌍-트로프 $T_{\alpha, \zeta\alpha}$가 6개의 절점($W_\alpha, W_{\zeta\alpha}, W_{\alpha, \zeta\alpha}$ 및
     3개의 서로소 쌍-절점 $W_{\zeta^2\alpha, \zeta^3\alpha}, W_{\zeta^2\alpha, \zeta^4\alpha}, W_{\zeta^3\alpha, \zeta^4\alpha}$)을
     정확히 통과함을 증명 ($16_6$ 완전 배치!).

2. **`gopel_tetrad_twoTerm_kummerQuartic_identity`** (**1847 Göpel 2-항 4차 정규형 항등식**):
   $\mathbb{Z}[d, \alpha, w_1, w_2, w_3, w_4]$ 위의 **무조건적 3-항 나머지 다항식 항등식** ($\zeta_5$도 $\sqrt{5}$도 불필요!):
   $$d \cdot G_\alpha(w)^2 - 4 d \, w_1 \cdot L_\alpha(w) \cdot \bigl(U_\alpha(w)^2 - U_\alpha(w) V_\alpha(w) - V_\alpha(w)^2\bigr) - \widetilde{K}_d(w)$$
   $$=\; (4 d \alpha^5 - 1)\, w_1 \bigl(w_2^3 - w_1 w_2 w_3 - w_1^2 w_4\bigr),$$
   및 켤레 쌍-트로프 곱 항등식 $U_\alpha^2 - U_\alpha V_\alpha - V_\alpha^2 = L_{\zeta\alpha, \zeta^4\alpha}(w) \cdot L_{\zeta^2\alpha, \zeta^3\alpha}(w)$!
   따라서 $4 d \alpha^5 = 1$, $\widetilde{K}_d(w) = 0$에서
   $4 w_1 L_\alpha(w) \cdot (U_\alpha^2 - U_\alpha V_\alpha - V_\alpha^2) = G_\alpha(w)^2$!

3. **`anisotropic_goldenNorm_even_valuation_and_fifth_root_lift`** (황금비 노름 비등방성 & $p \equiv 2, 3 \pmod 5$ 5제곱근 리프트):
   - $p \equiv 2, 3 \pmod 5$인 **모든 소수 $p$** ($p = 2$ 포함!)에 대해:
     1. **비등방성**: $p \mid (u^2 - u v - v^2) \implies p \mid u \land p \mid v$.
     2. **정확한 우성 부치**: $u^2 - u v - v^2 \ne 0 \implies 2 \mid v_p(|u^2 - u v - v^2|)$.
   - $p \equiv 2, 3 \pmod 5$인 모든 홀수 소수 $p \nmid d$와 모든 $k \ge 1$에 대해
     $p^k \mid (4 d r^5 - 1)$인 정수해 $r \in \mathbb{Z}$가 항상 존재한다!

4. **`unconditional_gopel_padic_parity_obstruction_on_kummer`** (**무조건적 1847 Göpel $p$-진 우성 & Kummer 리프트 장애물**):
   임의의 $d \ge 1$, $p \equiv 2, 3 \pmod 5$인 임의의 홀수 소수 $p \nmid d$, 임의의 $k \ge 1$ 및
   $p^k \mid (4 d r^5 - 1)$인 임의의 $r \in \mathbb{Z}$에 대해, $\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z})$ 위의 **모든** 정수점 $w$에서:
   - $p^k \mid \bigl(G_r(w)^2 - 4 w_1 L_r(w) M_r(w)\bigr)$,
   - $p^k \nmid \bigl(4 w_1 L_r(w) M_r(w)\bigr)$이면 무조건 **$2 \mid v_p\bigl(|w_1 L_r(w)|\bigr)$** (짝수 $p$-진 부치!).
   따라서 $v_p(|w_1 L_r(w)|)$가 홀수인 임의의 3-튜플 $(w_1, w_2, w_3)$은
   $p^k \nmid (4 w_1 L_r(w) M_r(w))$인 어떤 $w_4 \in \mathbb{Z}$로도 $\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z})$ 위로 리프트될 수 없다!
-/

namespace AbcResearch.KummerGopelTetradAndAnisotropicTwoSelmerObstruction

open AbcResearch
open AbcResearch.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight
open AbcResearch.GenusTwoBiquadraticParallelogramAndLangLowerBound

/-- 5개 Weierstrass 트로프 선형 형식 $L_\alpha(w) = \alpha^2 w_1 - \alpha w_2 + w_3$ (모듈 102와 동일). -/
def kummerTropeLinear {R : Type*} [CommRing R] (α : R) (w : R × R × R × R) : R :=
  α ^ 2 * w.1 - α * w.2.1 + w.2.2.1

/-! ## 제1부: 1864 Kummer 16 절점 특이성 & 10 쌍-트로프 완전제곱 붕괴 & $16_6$ 결합 배치 -/

/-- 10개 쌍-트로프 선형 형식 $L_{\alpha, \beta}(w) = w_4 + (\alpha + \beta) w_3 - \alpha\beta w_2 - (\alpha + \beta)(\alpha^2 + \alpha\beta + \beta^2) w_1$. -/
def kummerPairTropeLinear {R : Type*} [CommRing R] (α β : R) (w : R × R × R × R) : R :=
  w.2.2.2 + (α + β) * w.2.2.1 - α * β * w.2.1 - (α + β) * (α ^ 2 + α * β + β ^ 2) * w.1

/-- 쌍-트로프 위에서 $\widetilde{K}_d$의 완전제곱 근을 이루는 6항 이차 원뿔곡선 $Q_{\alpha, \beta}(w_1, w_2, w_3)$. -/
def kummerPairTropeConic {R : Type*} [CommRing R] (α β w₁ w₂ w₃ : R) : R :=
  w₃ ^ 2 - (α + β) * w₂ * w₃ + α * β * w₂ ^ 2 -
    2 * (α + β) ^ 2 * w₁ * w₃ - (α ^ 3 + β ^ 3) * w₁ * w₂ - 2 * (α ^ 4 + β ^ 4) * w₁ ^ 2

/-- 10개 쌍-절점(2-비틀림 점 $W_{\alpha, \beta} = (\alpha, 0) + (\beta, 0)$). -/
def kummerPairNode {R : Type*} [CommRing R] (d α β : R) : R × R × R × R :=
  let w₁ := 2 * d * (α - β) ^ 2
  (w₁, w₁ * (α + β), w₁ * (α * β), 1 - 2 * d * (α + β) * (α * β) ^ 2)

/-- $\widetilde{K}_d(w_1, w_2, w_3, w_4)$의 4개 형식 편미분 $\nabla \widetilde{K}_d$. -/
def kummerQuarticGrad {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R × R × R × R :=
  (-4 * d * w₃ * w₄ ^ 2 - 3 * w₁ ^ 2 * w₄ + w₂ ^ 3 - 2 * w₁ * w₂ * w₃,
   d * (2 * w₂ * w₄ ^ 2 + 2 * w₃ ^ 2 * w₄) + 3 * w₁ * w₂ ^ 2 - w₁ ^ 2 * w₃,
   d * (-4 * w₁ * w₄ ^ 2 + 4 * w₂ * w₃ * w₄ + 4 * w₃ ^ 3) - w₁ ^ 2 * w₂,
   d * (2 * (w₂ ^ 2 - 4 * w₁ * w₃) * w₄ + 2 * w₂ * w₃ ^ 2) - w₁ ^ 3)

/-- **정리 103.1 (`kummerPairTrope_square_collapse_and_sixteen_nodes`)**:
임의의 가환환 $R$ 위에서 1864 Kummer $16_6$ 배치의 완전한 대수적 검증:
1. **모든 16개 절점의 곡면 포함성 및 4개 편미분 동시 소멸(정확한 16개 특이점!)**:
   $O$, 모든 5개 Weierstrass 절점 $W_\alpha$, 그리고 모든 10개 쌍-절점 $W_{\alpha, \zeta\alpha}$에서
   $\widetilde{K}_d = 0$ 및 $\nabla \widetilde{K}_d = (0, 0, 0, 0)$.
2. **모든 10개 쌍-트로프 위의 정확한 완전제곱 원뿔 붕괴**:
   $L_{\alpha, \zeta\alpha}(w) = 0$이면 $\widetilde{K}_d(w) = d \cdot Q_{\alpha, \zeta\alpha}(w_1, w_2, w_3)^2$.
3. **정확한 $16_6$ 결합 관계**:
   - $T_\infty$는 $O, W_\alpha$ (6개 절점)을 지나고,
   - $T_\alpha$는 $O, W_\alpha$ 및 4개 쌍-절점 $W_{\alpha, \zeta\alpha}$ (총 6개)를 지나며,
   - 각 쌍-트로프 $T_{\alpha, \zeta\alpha}$는 6개의 절점
     $W_\alpha, W_{\zeta\alpha}, W_{\alpha, \zeta\alpha}, W_{\zeta^2\alpha, \zeta^3\alpha}, W_{\zeta^2\alpha, \zeta^4\alpha}, W_{\zeta^3\alpha, \zeta^4\alpha}$를
     정확히 통과한다! -/
theorem kummerPairTrope_square_collapse_and_sixteen_nodes {R : Type*} [CommRing R] (d : R) :
    (kummerQuarticPt d (0, 0, 0, 1) = 0 ∧ kummerQuarticGrad d 0 0 0 1 = (0, 0, 0, 0)) ∧
    (∀ α : R, 4 * d * α ^ 5 = 1 →
      kummerQuarticPt d (0, 1, α, -α ^ 2) = 0 ∧
      kummerQuarticGrad d 0 1 α (-α ^ 2) = (0, 0, 0, 0)) ∧
    (∀ α ζ : R, 4 * d * α ^ 5 = 1 → ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 →
      let w := kummerPairNode d α (ζ * α)
      kummerQuarticPt d w = 0 ∧ kummerQuarticGrad d w.1 w.2.1 w.2.2.1 w.2.2.2 = (0, 0, 0, 0)) ∧
    (∀ α ζ w₁ w₂ w₃ w₄ : R, 4 * d * α ^ 5 = 1 → ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 →
      kummerPairTropeLinear α (ζ * α) (w₁, w₂, w₃, w₄) = 0 →
      kummerQuartic d w₁ w₂ w₃ w₄ = d * kummerPairTropeConic α (ζ * α) w₁ w₂ w₃ ^ 2) ∧
    (∀ α ζ : R, 4 * d * α ^ 5 = 1 → ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 →
      kummerTropeLinear α (0, 0, 0, 1) = 0 ∧
      kummerTropeLinear α (0, 1, α, -α ^ 2) = 0 ∧
      kummerTropeLinear α (kummerPairNode d α (ζ * α)) = 0 ∧
      kummerPairTropeLinear α (ζ * α) (0, 1, α, -α ^ 2) = 0 ∧
      kummerPairTropeLinear α (ζ * α) (0, 1, ζ * α, -(ζ * α) ^ 2) = 0 ∧
      kummerPairTropeLinear α (ζ * α) (kummerPairNode d α (ζ * α)) = 0 ∧
      kummerPairTropeLinear α (ζ * α) (kummerPairNode d (ζ ^ 2 * α) (ζ ^ 3 * α)) = 0 ∧
      kummerPairTropeLinear α (ζ * α) (kummerPairNode d (ζ ^ 2 * α) (ζ ^ 4 * α)) = 0 ∧
      kummerPairTropeLinear α (ζ * α) (kummerPairNode d (ζ ^ 3 * α) (ζ ^ 4 * α)) = 0) := by
  refine ⟨⟨by simp [kummerQuarticPt, kummerQuartic], by simp [kummerQuarticGrad]⟩, ?_, ?_, ?_, ?_⟩
  · -- (1b) Weierstrass nodes `W_α`
    intro α hα
    refine ⟨by simp [kummerQuarticPt, kummerQuartic]; ring, ?_⟩
    simp only [kummerQuarticGrad, Prod.mk.injEq]
    exact ⟨by linear_combination -hα, by ring, by ring, by ring⟩
  · -- (1c) Pair nodes `W_{α, ζ α}`: on `K_d` and ALL 4 partial derivatives = 0!
    intro α ζ hα hζ
    have hζ5 : ζ ^ 5 = 1 := by linear_combination (ζ - 1) * hζ
    have hβ : 4 * d * (ζ * α) ^ 5 = 1 := by
      calc 4 * d * (ζ * α) ^ 5 = ζ ^ 5 * (4 * d * α ^ 5) := by ring
        _ = 1 * 1 := by rw [hζ5, hα]
        _ = 1 := mul_one 1
    have hK : kummerQuarticPt d (kummerPairNode d α (ζ * α)) = 0 := by
      have h1 : (0 : R) ^ 2 + 4 * d * α ^ 5 = 1 := by simpa using hα
      have h2 : (0 : R) ^ 2 + 4 * d * (ζ * α) ^ 5 = 1 := by simpa using hβ
      simpa [kummerPairNode, curvePairSum] using (curve_pair_kummerAddition_exact h1 h2).1
    refine ⟨hK, ?_⟩
    simp only [kummerPairNode, kummerQuarticGrad, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, by ring⟩
    · linear_combination
        (-52 * d ^ 2 * α ^ 4 * ζ + 44 * d ^ 2 * α ^ 4 * ζ ^ 2 - 52 * d ^ 2 * α ^ 4 * ζ ^ 3 +
          8 * d ^ 3 * α ^ 9 * ζ + 24 * d ^ 3 * α ^ 9 * ζ ^ 2 + 8 * d ^ 3 * α ^ 9 * ζ ^ 3) * hα +
        (-12 * d ^ 2 * α ^ 4 + 8 * d ^ 3 * α ^ 9 + 168 * d ^ 3 * α ^ 9 * ζ -
          224 * d ^ 3 * α ^ 9 * ζ ^ 2 + 144 * d ^ 3 * α ^ 9 * ζ ^ 3 - 48 * d ^ 3 * α ^ 9 * ζ ^ 4 +
          8 * d ^ 3 * α ^ 9 * ζ ^ 5 - 32 * d ^ 4 * α ^ 14 * ζ - 64 * d ^ 4 * α ^ 14 * ζ ^ 2 +
          64 * d ^ 4 * α ^ 14 * ζ ^ 3 + 32 * d ^ 4 * α ^ 14 * ζ ^ 4 - 32 * d ^ 4 * α ^ 14 * ζ ^ 5) * hζ
    · linear_combination
        (-4 * d ^ 2 * α ^ 3 + 4 * d ^ 2 * α ^ 3 * ζ + 4 * d ^ 2 * α ^ 3 * ζ ^ 2 -
          4 * d ^ 2 * α ^ 3 * ζ ^ 3 + 16 * d ^ 3 * α ^ 8 - 16 * d ^ 3 * α ^ 8 * ζ -
          16 * d ^ 3 * α ^ 8 * ζ ^ 2 + 16 * d ^ 3 * α ^ 8 * ζ ^ 3) * hα +
        (56 * d ^ 3 * α ^ 8 - 192 * d ^ 3 * α ^ 8 * ζ + 240 * d ^ 3 * α ^ 8 * ζ ^ 2 -
          128 * d ^ 3 * α ^ 8 * ζ ^ 3 + 24 * d ^ 3 * α ^ 8 * ζ ^ 4 - 64 * d ^ 4 * α ^ 13 +
          128 * d ^ 4 * α ^ 13 * ζ - 128 * d ^ 4 * α ^ 13 * ζ ^ 3 + 64 * d ^ 4 * α ^ 13 * ζ ^ 4) * hζ
    · linear_combination
        (8 * d ^ 2 * α ^ 2 - 16 * d ^ 2 * α ^ 2 * ζ + 8 * d ^ 2 * α ^ 2 * ζ ^ 2 +
          168 * d ^ 3 * α ^ 7 - 136 * d ^ 3 * α ^ 7 * ζ + 168 * d ^ 3 * α ^ 7 * ζ ^ 2) * hα +
        (128 * d ^ 3 * α ^ 7 - 144 * d ^ 3 * α ^ 7 * ζ + 64 * d ^ 3 * α ^ 7 * ζ ^ 2 -
          8 * d ^ 3 * α ^ 7 * ζ ^ 3 - 672 * d ^ 4 * α ^ 12 + 1216 * d ^ 4 * α ^ 12 * ζ -
          1216 * d ^ 4 * α ^ 12 * ζ ^ 2 + 672 * d ^ 4 * α ^ 12 * ζ ^ 3 - 160 * d ^ 4 * α ^ 12 * ζ ^ 4) * hζ
  · -- (2) Exact conic square collapse on all 10 pair-tropes!
    intro α ζ w₁ w₂ w₃ w₄ hα hζ hL
    have hw4 : w₄ = -(α + ζ * α) * w₃ + α * (ζ * α) * w₂ +
        (α + ζ * α) * (α ^ 2 + α * (ζ * α) + (ζ * α) ^ 2) * w₁ := by
      simp only [kummerPairTropeLinear] at hL
      linear_combination hL
    rw [hw4]
    simp only [kummerQuartic, kummerPairTropeConic]
    linear_combination
      (-w₁ * w₂ ^ 3 + w₁ ^ 2 * w₂ * w₃ - α * w₁ ^ 3 * w₃ - α * ζ * w₁ ^ 3 * w₃ +
        α ^ 2 * ζ * w₁ ^ 3 * w₂ + α ^ 3 * w₁ ^ 4 + 2 * α ^ 3 * ζ * w₁ ^ 4 +
        2 * α ^ 3 * ζ ^ 2 * w₁ ^ 4 + α ^ 3 * ζ ^ 3 * w₁ ^ 4) * hα +
      (-4 * d * α ^ 4 * w₁ * w₂ ^ 2 * w₃ + 8 * d * α ^ 4 * w₁ ^ 2 * w₃ ^ 2 +
        4 * d * α ^ 5 * w₁ * w₂ ^ 3 - 12 * d * α ^ 5 * w₁ ^ 2 * w₂ * w₃ -
        8 * d * α ^ 5 * ζ * w₁ ^ 2 * w₂ * w₃ - 8 * d * α ^ 6 * w₁ ^ 3 * w₃ +
        8 * d * α ^ 6 * ζ * w₁ ^ 2 * w₂ ^ 2 - 20 * d * α ^ 6 * ζ * w₁ ^ 3 * w₃ -
        12 * d * α ^ 6 * ζ ^ 2 * w₁ ^ 3 * w₃ - 4 * d * α ^ 7 * w₁ ^ 3 * w₂ +
        4 * d * α ^ 7 * ζ ^ 2 * w₁ ^ 3 * w₂ - 4 * d * α ^ 7 * ζ ^ 3 * w₁ ^ 3 * w₂ -
        8 * d * α ^ 8 * w₁ ^ 4 + 4 * d * α ^ 8 * ζ ^ 3 * w₁ ^ 4 - 4 * d * α ^ 8 * ζ ^ 4 * w₁ ^ 4) * hζ
  · -- (3) Exact `16_6` node-trope incidences!
    intro α ζ hα hζ
    refine ⟨by simp [kummerTropeLinear], by simp [kummerTropeLinear],
      by simp [kummerTropeLinear, kummerPairNode]; ring,
      by simp [kummerPairTropeLinear]; ring,
      by simp [kummerPairTropeLinear]; ring, ?_, ?_, ?_, ?_⟩
    · simp only [kummerPairTropeLinear, kummerPairNode]
      linear_combination -hα + (4 * d * α ^ 5 - 4 * d * α ^ 5 * ζ + 2 * d * α ^ 5 * (ζ - 1)) * hζ
    · simp only [kummerPairTropeLinear, kummerPairNode]
      linear_combination -hα +
        (4 * d * α ^ 5 - 4 * d * α ^ 5 * ζ - 2 * d * α ^ 5 * ζ ^ 4 + 6 * d * α ^ 5 * ζ ^ 5 -
          2 * d * α ^ 5 * ζ ^ 6 - 2 * d * α ^ 5 * ζ ^ 7 + 2 * d * α ^ 5 * ζ ^ 8 - 2 * d * α ^ 5 * ζ ^ 9) * hζ
    · simp only [kummerPairTropeLinear, kummerPairNode]
      linear_combination -hα +
        (4 * d * α ^ 5 - 4 * d * α ^ 5 * ζ - 2 * d * α ^ 5 * ζ ^ 4 + 2 * d * α ^ 5 * ζ ^ 5 +
          4 * d * α ^ 5 * ζ ^ 7 + 2 * d * α ^ 5 * ζ ^ 8 - 6 * d * α ^ 5 * ζ ^ 9 -
          2 * d * α ^ 5 * ζ ^ 10 + 4 * d * α ^ 5 * ζ ^ 11 - 2 * d * α ^ 5 * ζ ^ 12) * hζ
    · simp only [kummerPairTropeLinear, kummerPairNode]
      linear_combination -hα +
        (4 * d * α ^ 5 - 4 * d * α ^ 5 * ζ + 4 * d * α ^ 5 * ζ ^ 5 - 6 * d * α ^ 5 * ζ ^ 6 +
          2 * d * α ^ 5 * ζ ^ 7 + 2 * d * α ^ 5 * ζ ^ 8 - 4 * d * α ^ 5 * ζ ^ 11 +
          4 * d * α ^ 5 * ζ ^ 12 - 2 * d * α ^ 5 * ζ ^ 14) * hζ

/-! ## 제2부: 1847 Göpel 2-항 4차 정규형 항등식 ($\mathbb{Z}[d, \alpha, w]$ 위의 무조건적 3-항 나머지 항등식!) -/

/-- Göpel 켤레 쌍-트로프 성분 $U_\alpha(w) = w_4 - \alpha^2 w_2 + \alpha^3 w_1$. -/
def gopelU {R : Type*} [CommRing R] (α : R) (w : R × R × R × R) : R :=
  w.2.2.2 - α ^ 2 * w.2.1 + α ^ 3 * w.1

/-- Göpel 켤레 쌍-트로프 성분 $V_\alpha(w) = \alpha w_3 - \alpha^3 w_1$. -/
def gopelV {R : Type*} [CommRing R] (α : R) (w : R × R × R × R) : R :=
  α * w.2.2.1 - α ^ 3 * w.1

/-- Göpel 황금비 노름 이차형식 $M_\alpha(w) = U_\alpha(w)^2 - U_\alpha(w) V_\alpha(w) - V_\alpha(w)^2$. -/
def gopelNormQuad {R : Type*} [CommRing R] (α : R) (w : R × R × R × R) : R :=
  gopelU α w ^ 2 - gopelU α w * gopelV α w - gopelV α w ^ 2

/-- Göpel 6항 이차 단면 $G_\alpha(w) = (w_2 - 2\alpha w_1) w_4 + w_3^2 - 2\alpha^2 w_1 w_3 + 4\alpha^3 w_1 w_2 - 2\alpha^4 w_1^2$. -/
def gopelSection {R : Type*} [CommRing R] (α : R) (w : R × R × R × R) : R :=
  (w.2.1 - 2 * α * w.1) * w.2.2.2 + w.2.2.1 ^ 2 - 2 * α ^ 2 * w.1 * w.2.2.1 +
    4 * α ^ 3 * w.1 * w.2.1 - 2 * α ^ 4 * w.1 ^ 2

/-- **정리 103.2 (`gopel_tetrad_twoTerm_kummerQuartic_identity` — 1847 Göpel 2-항 4차 정규형 항등식)**:
1. **무조건적 전역 다항식 항등식** (임의의 가환환 $R$, $4 d \alpha^5 = 1$ 가정 불필요!):
   $$d \cdot G_\alpha(w)^2 - 4 d \, w_1 \cdot L_\alpha(w) \cdot \bigl(U_\alpha(w)^2 - U_\alpha(w) V_\alpha(w) - V_\alpha(w)^2\bigr) - \widetilde{K}_d(w)$$
   $$=\; (4 d \alpha^5 - 1)\, w_1 \bigl(w_2^3 - w_1 w_2 w_3 - w_1^2 w_4\bigr).$$
2. **켤레 쌍-트로프 곱 인수분해**: $\zeta^4 + \zeta^3 + \zeta^2 + \zeta + 1 = 0$이면
   $$L_{\zeta\alpha, \zeta^4\alpha}(w) \cdot L_{\zeta^2\alpha, \zeta^3\alpha}(w) = U_\alpha(w)^2 - U_\alpha(w) V_\alpha(w) - V_\alpha(w)^2.$$
3. **곡면 위 2-강하 황금비 노름 법칙**: $4 d \alpha^5 = 1$이고 $\widetilde{K}_d(w) = 0$이면
   $$d \cdot G_\alpha(w)^2 = 4 d \, w_1 \cdot L_\alpha(w) \cdot \bigl(U_\alpha(w)^2 - U_\alpha(w) V_\alpha(w) - V_\alpha(w)^2\bigr),$$
   정역에서 $d \ne 0$이면 $G_\alpha(w)^2 = 4 w_1 L_\alpha(w) M_\alpha(w)$! -/
theorem gopel_tetrad_twoTerm_kummerQuartic_identity {R : Type*} [CommRing R]
    (d α : R) (w : R × R × R × R) :
    (d * gopelSection α w ^ 2 - 4 * d * w.1 * kummerTropeLinear α w * gopelNormQuad α w -
        kummerQuarticPt d w =
      (4 * d * α ^ 5 - 1) * w.1 * (w.2.1 ^ 3 - w.1 * w.2.1 * w.2.2.1 - w.1 ^ 2 * w.2.2.2)) ∧
    (∀ ζ : R, ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 →
      kummerPairTropeLinear (ζ * α) (ζ ^ 4 * α) w *
        kummerPairTropeLinear (ζ ^ 2 * α) (ζ ^ 3 * α) w = gopelNormQuad α w) ∧
    (4 * d * α ^ 5 = 1 → kummerQuarticPt d w = 0 →
      d * gopelSection α w ^ 2 = 4 * d * w.1 * kummerTropeLinear α w * gopelNormQuad α w) := by
  have hmain : d * gopelSection α w ^ 2 - 4 * d * w.1 * kummerTropeLinear α w * gopelNormQuad α w -
      kummerQuarticPt d w =
      (4 * d * α ^ 5 - 1) * w.1 * (w.2.1 ^ 3 - w.1 * w.2.1 * w.2.2.1 - w.1 ^ 2 * w.2.2.2) := by
    simp only [gopelSection, kummerTropeLinear, gopelNormQuad, gopelU, gopelV,
      kummerQuarticPt, kummerQuartic]
    ring
  refine ⟨hmain, ?_, ?_⟩
  · intro ζ hζ
    have hζ5 : ζ ^ 5 = 1 := by linear_combination (ζ - 1) * hζ
    set φ : R := ζ + ζ ^ 4
    set ψ : R := ζ ^ 2 + ζ ^ 3
    have hsum : φ + ψ = -1 := by dsimp only [φ, ψ]; linear_combination hζ
    have hprod : φ * ψ = -1 := by
      dsimp only [φ, ψ]
      calc (ζ + ζ ^ 4) * (ζ ^ 2 + ζ ^ 3)
          = ζ ^ 3 + ζ ^ 4 + ζ ^ 5 * ζ + ζ ^ 5 * ζ ^ 2 := by ring
        _ = ζ ^ 3 + ζ ^ 4 + 1 * ζ + 1 * ζ ^ 2 := by rw [hζ5]
        _ = -1 := by linear_combination hζ
    have h14 : kummerPairTropeLinear (ζ * α) (ζ ^ 4 * α) w = gopelU α w + φ * gopelV α w := by
      simp only [kummerPairTropeLinear, gopelU, gopelV, φ]
      have h1 : (ζ * α + ζ ^ 4 * α) * ((ζ * α) ^ 2 + ζ * α * (ζ ^ 4 * α) + (ζ ^ 4 * α) ^ 2) =
          (ζ + ζ ^ 4 - 1) * α ^ 3 := by
        calc (ζ * α + ζ ^ 4 * α) * ((ζ * α) ^ 2 + ζ * α * (ζ ^ 4 * α) + (ζ ^ 4 * α) ^ 2)
            = α ^ 3 * (ζ ^ 3 + 2 * (ζ ^ 5 * ζ) + 2 * (ζ ^ 5 * ζ ^ 4) +
                (ζ ^ 5) ^ 2 * ζ ^ 2) := by ring
          _ = α ^ 3 * (ζ ^ 3 + 2 * (1 * ζ) + 2 * (1 * ζ ^ 4) + 1 ^ 2 * ζ ^ 2) := by
              rw [hζ5]
          _ = (ζ + ζ ^ 4 - 1) * α ^ 3 := by linear_combination (α ^ 3) * hζ
      -- Check directly with `hζ5` and `hζ`!
      have h2 : (ζ * α) * (ζ ^ 4 * α) = α ^ 2 := by
        calc (ζ * α) * (ζ ^ 4 * α) = ζ ^ 5 * α ^ 2 := by ring
          _ = α ^ 2 := by rw [hζ5, one_mul]
      rw [h1, h2]; ring
    have h23 : kummerPairTropeLinear (ζ ^ 2 * α) (ζ ^ 3 * α) w = gopelU α w + ψ * gopelV α w := by
      simp only [kummerPairTropeLinear, gopelU, gopelV, ψ]
      have h1 : (ζ ^ 2 * α + ζ ^ 3 * α) *
            ((ζ ^ 2 * α) ^ 2 + ζ ^ 2 * α * (ζ ^ 3 * α) + (ζ ^ 3 * α) ^ 2) =
          (ζ ^ 2 + ζ ^ 3 - 1) * α ^ 3 := by
        calc (ζ ^ 2 * α + ζ ^ 3 * α) *
              ((ζ ^ 2 * α) ^ 2 + ζ ^ 2 * α * (ζ ^ 3 * α) + (ζ ^ 3 * α) ^ 2)
            = α ^ 3 * (ζ ^ 5 * ζ + ζ ^ 5 * ζ ^ 2 + ζ ^ 5 * ζ ^ 2 + ζ ^ 5 * ζ ^ 3 +
                ζ ^ 5 * ζ ^ 3 + ζ ^ 5 * ζ ^ 4) := by ring
          _ = α ^ 3 * (1 * ζ + 1 * ζ ^ 2 + 1 * ζ ^ 2 + 1 * ζ ^ 3 + 1 * ζ ^ 3 + 1 * ζ ^ 4) := by
              rw [hζ5]
          _ = (ζ ^ 2 + ζ ^ 3 - 1) * α ^ 3 := by linear_combination (α ^ 3) * hζ
      have h2 : (ζ ^ 2 * α) * (ζ ^ 3 * α) = α ^ 2 := by
        calc (ζ ^ 2 * α) * (ζ ^ 3 * α) = ζ ^ 5 * α ^ 2 := by ring
          _ = α ^ 2 := by rw [hζ5, one_mul]
      rw [h1, h2]; ring
    rw [h14, h23, gopelNormQuad]
    linear_combination (gopelU α w * gopelV α w) * hsum + (gopelV α w ^ 2) * hprod
  · intro hα hK
    rw [hα, sub_self, zero_mul, zero_mul, hK, sub_zero] at hmain
    linear_combination hmain

/-! ## 제3부: 황금비 노름 $u^2 - u v - v^2$의 비등방성 & $p \equiv 2, 3 \pmod 5$ 5제곱근 리프트 -/

/-- **정리 103.3 (`anisotropic_goldenNorm_even_valuation_and_fifth_root_lift`)**:
1. **비등방성 ($p \equiv 2, 3 \pmod 5$인 모든 소수, $p = 2$ 포함!)**:
   $(p : \mathbb{Z}) \mid (u^2 - u v - v^2) \implies (p : \mathbb{Z}) \mid u \land (p : \mathbb{Z}) \mid v$.
2. **정확한 우성 $p$-진 부치**:
   $u^2 - u v - v^2 \ne 0 \implies 2 \mid (u^2 - u v - v^2).\mathrm{natAbs}.\mathrm{factorization}\;p$.
3. **홀수 소수 $p \equiv 2, 3 \pmod 5$, $p \nmid d$에서의 임의 지수 5제곱근 존재**:
   모든 $k \ge 1$에 대해 $(p ^ k : \mathbb{Z}) \mid (4 d r^5 - 1)$인 정수 $r \in \mathbb{Z}$가 존재한다! -/
private lemma zmod5_two_three_not_sq :
    (∀ y : ZMod 5, (2 : ZMod 5) ≠ y * y) ∧ (∀ y : ZMod 5, (3 : ZMod 5) ≠ y * y) := by
  refine ⟨?_, ?_⟩ <;> intro y h
  · have hv := congrArg ZMod.val h
    rw [ZMod.val_mul] at hv
    have hlt : y.val < 5 := y.val_lt
    have h2 : (2 : ZMod 5).val = 2 := rfl
    rw [h2] at hv
    interval_cases y.val <;> omega
  · have hv := congrArg ZMod.val h
    rw [ZMod.val_mul] at hv
    have hlt : y.val < 5 := y.val_lt
    have h3 : (3 : ZMod 5).val = 3 := rfl
    rw [h3] at hv
    interval_cases y.val <;> omega

theorem anisotropic_goldenNorm_even_valuation_and_fifth_root_lift :
    (∀ (p : ℕ), p.Prime → (p % 5 = 2 ∨ p % 5 = 3) →
      ∀ (u v : ℤ), (p : ℤ) ∣ (u ^ 2 - u * v - v ^ 2) → (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) ∧
    (∀ (p : ℕ), p.Prime → (p % 5 = 2 ∨ p % 5 = 3) →
      ∀ (u v : ℤ), u ^ 2 - u * v - v ^ 2 ≠ 0 →
        2 ∣ (u ^ 2 - u * v - v ^ 2).natAbs.factorization p) ∧
    (∀ (p d k : ℕ), p.Prime → p ≠ 2 → (p % 5 = 2 ∨ p % 5 = 3) → ¬ p ∣ d → 1 ≤ k →
      ∃ r : ℤ, ((p ^ k : ℕ) : ℤ) ∣ (4 * (d : ℤ) * r ^ 5 - 1)) := by
  -- 1. Anisotropy at every prime `p ≡ 2, 3 (mod 5)` (including `p = 2`!)
  have haniso : ∀ (p : ℕ), p.Prime → (p % 5 = 2 ∨ p % 5 = 3) →
      ∀ (u v : ℤ), (p : ℤ) ∣ (u ^ 2 - u * v - v ^ 2) → (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
    intro p hp hmod u v hdvd
    by_cases hp2 : p = 2
    · subst hp2
      rcases Int.even_or_odd u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases Int.even_or_odd v with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨⟨a, by ring⟩, ⟨b, by ring⟩⟩
      · exfalso; rcases hdvd with ⟨k, hk⟩
        have hring : (a + a) ^ 2 - (a + a) * (2 * b + 1) - (2 * b + 1) ^ 2 =
            2 * (2 * a ^ 2 - 2 * a * b - a - 2 * b ^ 2 - 2 * b) - 1 := by ring
        rw [hring] at hk; norm_cast at hk; omega
      · exfalso; rcases hdvd with ⟨k, hk⟩
        have hring : (2 * a + 1) ^ 2 - (2 * a + 1) * (b + b) - (b + b) ^ 2 =
            2 * (2 * a ^ 2 + 2 * a - 2 * a * b - b - 2 * b ^ 2) + 1 := by ring
        rw [hring] at hk; norm_cast at hk; omega
      · exfalso; rcases hdvd with ⟨k, hk⟩
        have hring : (2 * a + 1) ^ 2 - (2 * a + 1) * (2 * b + 1) - (2 * b + 1) ^ 2 =
            2 * (2 * a ^ 2 + a - 2 * a * b - 2 * b ^ 2 - 3 * b) - 1 := by ring
        rw [hring] at hk; norm_cast at hk; omega
    · -- Odd prime `p ≡ 2, 3 (mod 5)`: `5` is a quadratic non-residue mod `p` by Quadratic Reciprocity!
      have : Fact p.Prime := ⟨hp⟩
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      have hp5 : p ≠ 5 := by omega
      have h5_nsq : ¬ IsSquare (5 : ZMod p) := by
        intro hsq
        have hleg1 : legendreSym p 5 = 1 := by
          rw [legendreSym.eq_one_iff]
          · simpa using hsq
          · intro h0
            have hpd5 : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
            exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpd5)
        have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 5) hp2 (by norm_num) hp5
        have h1 : (5 / 2 : ℕ) = 2 := by norm_num
        rw [mul_comm (p / 2) (5 / 2), h1, pow_mul] at hqr
        norm_num at hqr
        have hleg5_one : legendreSym 5 (p : ℤ) = 1 := by
          rw [hleg1, mul_one] at hqr
          exact hqr
        have hp_ne5 : ((p : ℤ) : ZMod 5) ≠ 0 := by
          intro h0
          have h5p : 5 ∣ p := (ZMod.natCast_eq_zero_iff p 5).mp (by simpa using h0)
          omega
        have hsq5 : IsSquare ((p : ℤ) : ZMod 5) :=
          (legendreSym.eq_one_iff (p := 5) (a := (p : ℤ)) hp_ne5).mp hleg5_one
        have hcast : ((p : ℤ) : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := by
          rw [Int.cast_natCast, ← ZMod.natCast_mod]
        rw [hcast] at hsq5
        rcases hmod with h2 | h3
        · rw [h2] at hsq5
          rcases hsq5 with ⟨x, hx⟩
          exact zmod5_two_three_not_sq.1 x (by simpa using hx)
        · rw [h3] at hsq5
          rcases hsq5 with ⟨x, hx⟩
          exact zmod5_two_three_not_sq.2 x (by simpa using hx)
      -- In `ZMod p`, `(2*u - v)^2 = 5 * v^2`!
      have hz0 : ((u ^ 2 - u * v - v ^ 2 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      have hsq_mod : (2 * (u : ZMod p) - (v : ZMod p)) ^ 2 = 5 * (v : ZMod p) ^ 2 := by
        push_cast at hz0
        linear_combination 4 * hz0
      have hv0 : (v : ZMod p) = 0 := by
        by_contra hvn
        apply h5_nsq
        refine ⟨(2 * (u : ZMod p) - (v : ZMod p)) * (v : ZMod p)⁻¹, ?_⟩
        calc (5 : ZMod p)
            = 5 * (v : ZMod p) ^ 2 * ((v : ZMod p)⁻¹) ^ 2 := by
              rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hvn, one_pow, mul_one]
          _ = (2 * (u : ZMod p) - (v : ZMod p)) ^ 2 * ((v : ZMod p)⁻¹) ^ 2 := by rw [← hsq_mod]
          _ = ((2 * (u : ZMod p) - (v : ZMod p)) * (v : ZMod p)⁻¹) *
                ((2 * (u : ZMod p) - (v : ZMod p)) * (v : ZMod p)⁻¹) := by ring
      have hu0 : (u : ZMod p) = 0 := by
        rw [hv0, sub_zero, zero_pow (by norm_num), mul_zero] at hsq_mod
        have h2u : 2 * (u : ZMod p) = 0 := sq_eq_zero_iff.mp hsq_mod
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h20
          have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this)
        exact (mul_eq_zero.mp h2u).resolve_left h2ne
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu0,
        (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv0⟩
  -- 2. Strong induction on `n = (u^2 - u*v - v^2).natAbs` gives `2 ∣ v_p(|u^2 - u*v - v^2|)`!
  have heven : ∀ (p : ℕ), p.Prime → (p % 5 = 2 ∨ p % 5 = 3) →
      ∀ (u v : ℤ), u ^ 2 - u * v - v ^ 2 ≠ 0 →
        2 ∣ (u ^ 2 - u * v - v ^ 2).natAbs.factorization p := by
    intro p hp hmod u v hne
    suffices h : ∀ (N : ℕ) (u v : ℤ), (u ^ 2 - u * v - v ^ 2).natAbs = N → N ≠ 0 →
        2 ∣ N.factorization p from
      h _ u v rfl (Int.natAbs_ne_zero.mpr hne)
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro u v hN hN0
      by_cases hpd : p ∣ N
      · have hpd_z : (p : ℤ) ∣ (u ^ 2 - u * v - v ^ 2) :=
          Int.natCast_dvd.mpr (hN.symm ▸ hpd)
        obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ := haniso p hp hmod u v hpd_z
        have hfac : u ^ 2 - u * v - v ^ 2 = (p : ℤ) ^ 2 * (u' ^ 2 - u' * v' - v' ^ 2) := by
          rw [hu', hv']; ring
        set M : ℕ := (u' ^ 2 - u' * v' - v' ^ 2).natAbs
        have hNM : N = p ^ 2 * M := by
          rw [← hN, hfac, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        have hM0 : M ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hNM; exact hN0 hNM
        have hMlt : M < N := by
          have hp2 : 2 ≤ p ^ 2 := by have := hp.two_le; nlinarith
          have hMpos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
          nlinarith
        have hih := ih M hMlt u' v' rfl hM0
        rw [hNM, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hM0, Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
        exact dvd_add (dvd_refl 2) hih
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact dvd_zero 2
  -- 3. Fifth-root lift mod `p^k` via Euler's Theorem (`gcd(5, φ(p^k)) = 1` for odd `p ≡ 2, 3 (mod 5)`)!
  have hlift : ∀ (p d k : ℕ), p.Prime → p ≠ 2 → (p % 5 = 2 ∨ p % 5 = 3) → ¬ p ∣ d → 1 ≤ k →
      ∃ r : ℤ, ((p ^ k : ℕ) : ℤ) ∣ (4 * (d : ℤ) * r ^ 5 - 1) := by
    intro p d k hp hp2 hmod hnd hk
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    haveI : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
    have hcop_4d : Nat.Coprime (4 * d) (p ^ k) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.mul_left
      · have h2 : Nat.Coprime 2 p := ((hp.coprime_iff_not_dvd).mpr (fun h =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))).symm
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
      · exact ((hp.coprime_iff_not_dvd).mpr hnd).symm
    set φ : ℕ := (p ^ k).totient
    have hφ_eq : φ = p ^ (k - 1) * (p - 1) := by
      dsimp only [φ]
      rw [Nat.totient_prime_pow hp hk]
    have hcop_5φ : Nat.Coprime 5 φ := by
      rw [hφ_eq]
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.pow_right
        exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)
      · exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)
    have hφ_pos : 0 < φ := Nat.totient_pos.mpr hpk_pos
    haveI : NeZero φ := ⟨hφ_pos.ne'⟩
    -- Let `e : ℕ` satisfy `5 * e ≡ 1 (mod φ)` (from `(5 : ZMod φ)⁻¹`)!
    have h5_unit : IsUnit (5 : ZMod φ) := (ZMod.isUnit_iff_coprime 5 φ).mpr hcop_5φ
    set e : ℕ := (h5_unit.unit⁻¹ : (ZMod φ)ˣ).val.val
    have h5e_mod : (5 * e : ℕ) % φ = 1 % φ := by
      have h1 : ((5 * e : ℕ) : ZMod φ) = (1 : ZMod φ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        have he_cast : (e : ZMod φ) = (h5_unit.unit⁻¹ : (ZMod φ)ˣ).val := ZMod.natCast_zmod_val _
        rw [he_cast]
        exact h5_unit.mul_val_inv
      exact (ZMod.natCast_eq_natCast_iff' (5 * e) 1 φ).mp (by simpa using h1)
    -- In `ZMod (p^k)`, `u := (4*d : ZMod (p^k))` is a unit, so `u^φ = 1` by Lagrange's theorem!
    have hu_unit : IsUnit ((4 * d : ℕ) : ZMod (p ^ k)) :=
      (ZMod.isUnit_iff_coprime (4 * d) (p ^ k)).mpr hcop_4d
    set u : (ZMod (p ^ k))ˣ := hu_unit.unit
    have hu_tot : u ^ φ = 1 := by
      have hcard : Fintype.card (ZMod (p ^ k))ˣ = φ := ZMod.card_units_eq_totient (p ^ k)
      rw [← hcard]
      exact pow_card_eq_one
    -- Since `(5 * e) % φ = 1 % φ`, we have `u^(5 * e) = u`, hence `(u⁻¹ ^ e)^5 = u⁻¹`!
    have hu_5e : u ^ (5 * e) = u := by
      have hdiv1 : 5 * e = φ * (5 * e / φ) + (5 * e) % φ := (Nat.div_add_mod (5 * e) φ).symm
      have hdiv2 : 1 = φ * (1 / φ) + 1 % φ := (Nat.div_add_mod 1 φ).symm
      calc u ^ (5 * e)
          = u ^ (φ * (5 * e / φ) + (5 * e) % φ) := by rw [← hdiv1]
        _ = (u ^ φ) ^ (5 * e / φ) * u ^ ((5 * e) % φ) := by rw [pow_add, pow_mul]
        _ = u ^ (1 % φ) := by rw [hu_tot, one_pow, one_mul, h5e_mod]
        _ = (u ^ φ) ^ (1 / φ) * u ^ (1 % φ) := by rw [hu_tot, one_pow, one_mul]
        _ = u ^ (φ * (1 / φ) + 1 % φ) := by rw [pow_add, pow_mul]
        _ = u ^ 1 := by rw [← hdiv2]
        _ = u := pow_one u
    set r_mod : ZMod (p ^ k) := (u⁻¹ ^ e : (ZMod (p ^ k))ˣ).val
    refine ⟨(r_mod.val : ℤ), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hr_cast : ((r_mod.val : ℕ) : ZMod (p ^ k)) = r_mod := ZMod.natCast_zmod_val r_mod
    rw [hr_cast]
    have hmul1 : (4 * (d : ZMod (p ^ k))) * r_mod ^ 5 = 1 := by
      have hu_val : (u : ZMod (p ^ k)) = 4 * (d : ZMod (p ^ k)) := by
        have := hu_unit.unit_spec
        simpa [u, Nat.cast_mul, Nat.cast_ofNat] using this
      rw [← hu_val]
      dsimp only [r_mod]
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
      have hprod1 : u * (u⁻¹ ^ e) ^ 5 = 1 := by
        rw [← pow_mul, mul_comm e 5, inv_pow, hu_5e, mul_inv_cancel]
      rw [hprod1, Units.val_one]
    rw [hmul1, sub_self]
  exact ⟨haniso, heven, hlift⟩

/-! ## 제4부: 무조건적 1847 Göpel $p$-진 우성 & Kummer 리프트 장애물 -/

/-- **정리 103.4 (`unconditional_gopel_padic_parity_obstruction_on_kummer` — 무조건적 1847 Göpel $p$-진 우성 장애물)**:
임의의 $d \ge 1$, $p \equiv 2, 3 \pmod 5$인 임의의 홀수 소수 $p \nmid d$, 임의의 지수 $k \ge 1$,
그리고 $(p^k : \mathbb{Z}) \mid (4 d r^5 - 1)$인 임의의 5제곱근 리프트 $r \in \mathbb{Z}$에 대해,
$\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z})$ 위의 **모든** 정수점 $w = (w_1, w_2, w_3, w_4)$에서:
1. $(p^k : \mathbb{Z}) \mid \bigl(G_r(w)^2 - 4 w_1 L_r(w) M_r(w)\bigr)$,
2. $(p^k : \mathbb{Z}) \nmid \bigl(4 w_1 L_r(w) M_r(w)\bigr)$이면 무조건
   $w_1 L_r(w) \ne 0$이고 **$2 \mid (w_1 L_r(w)).\mathrm{natAbs}.\mathrm{factorization}\;p$** (정확한 우성 $p$-진 부치!).
3. **Kummer 곡면 리프트 장애물**: 임의의 3-튜플 $(w_1, w_2, w_3) \in \mathbb{Z}^3$에서
   $(w_1 (r^2 w_1 - r w_2 + w_3)).\mathrm{natAbs}.\mathrm{factorization}\;p$가 **홀수**이면,
   $(p^k : \mathbb{Z}) \nmid (4 w_1 L_r(w) M_r(w))$인 **어떤 정수 $w_4 \in \mathbb{Z}$도**
   $\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z})$ 위에 놓일 수 없다! -/
theorem unconditional_gopel_padic_parity_obstruction_on_kummer
    {d p k : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p % 5 = 2 ∨ p % 5 = 3) (hnd : ¬ p ∣ d) (hk : 1 ≤ k)
    {r : ℤ} (hr : ((p ^ k : ℕ) : ℤ) ∣ (4 * (d : ℤ) * r ^ 5 - 1))
    {w : ℤ × ℤ × ℤ × ℤ} (hK : kummerQuarticPt (d : ℤ) w = 0) :
    let A : ℤ := w.1 * kummerTropeLinear r w
    let M : ℤ := gopelNormQuad r w
    let G : ℤ := gopelSection r w
    (((p ^ k : ℕ) : ℤ) ∣ (G ^ 2 - 4 * A * M)) ∧
    (¬ (((p ^ k : ℕ) : ℤ) ∣ (4 * A * M)) →
      A ≠ 0 ∧ 2 ∣ A.natAbs.factorization p) := by
  intro A M G
  -- 1. Divisibility `p^k ∣ G^2 - 4 * A * M` from Theorem 103.2 + `gcd(p^k, d) = 1`!
  have hgid := (gopel_tetrad_twoTerm_kummerQuartic_identity (d : ℤ) r w).1
  rw [hK, sub_zero] at hgid
  have hdvd_d : ((p ^ k : ℕ) : ℤ) ∣ (d : ℤ) * (G ^ 2 - 4 * A * M) := by
    have hrew : (d : ℤ) * (G ^ 2 - 4 * A * M) =
        (4 * (d : ℤ) * r ^ 5 - 1) * w.1 * (w.2.1 ^ 3 - w.1 * w.2.1 * w.2.2.1 - w.1 ^ 2 * w.2.2.2) := by
      dsimp only [G, A, M]
      linear_combination hgid
    rw [hrew]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr _) _
  have hcop_pk_d : IsCoprime ((p ^ k : ℕ) : ℤ) (d : ℤ) := by
    have hc : Nat.Coprime (p ^ k) d := ((hp.coprime_iff_not_dvd).mpr hnd).pow_left k
    exact_mod_cast hc.isCoprime
  have hdvd_diff : ((p ^ k : ℕ) : ℤ) ∣ (G ^ 2 - 4 * A * M) :=
    hcop_pk_d.dvd_of_dvd_mul_left hdvd_d
  refine ⟨hdvd_diff, fun hnd_prod => ?_⟩
  -- 2. Since `p^k ∤ 4*A*M`, both `4*A*M` and `G` are nonzero and share the EXACT same `p`-adic valuation!
  have hprod_ne : 4 * A * M ≠ 0 := fun h0 => hnd_prod (h0 ▸ dvd_zero _)
  have hA_ne : A ≠ 0 := fun h0 => hprod_ne (by simp [h0])
  have hM_ne : M ≠ 0 := fun h0 => hprod_ne (by simp [h0])
  have hG_ne : G ≠ 0 := by
    intro h0
    apply hnd_prod
    have hneg : ((p ^ k : ℕ) : ℤ) ∣ -(4 * A * M) := by simpa [h0] using hdvd_diff
    exact dvd_neg.mp hneg
  set v : ℕ := (4 * A * M).natAbs.factorization p
  have hv_lt : v < k := by
    by_contra hge
    push Not at hge
    apply hnd_prod
    have hpow_dvd : p ^ v ∣ (4 * A * M).natAbs := Nat.ordProj_dvd _ p
    have hpk_dvd : p ^ k ∣ (4 * A * M).natAbs := dvd_trans (Nat.pow_dvd_pow p hge) hpow_dvd
    exact Int.natCast_dvd.mpr hpk_dvd
  -- `p^v ∣ G^2` and `¬ p^(v+1) ∣ G^2`, hence `(G^2).natAbs.factorization p = v`!
  have hle_G2 : v ≤ (G ^ 2).natAbs.factorization p := by
    have hpv_prod : ((p ^ v : ℕ) : ℤ) ∣ (4 * A * M) :=
      Int.natCast_dvd.mpr (Nat.ordProj_dvd _ p)
    have hpv_diff : ((p ^ v : ℕ) : ℤ) ∣ (G ^ 2 - 4 * A * M) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hv_lt.le)) hdvd_diff
    have hpv_G2 : ((p ^ v : ℕ) : ℤ) ∣ G ^ 2 := by
      have : G ^ 2 = (G ^ 2 - 4 * A * M) + 4 * A * M := by ring
      rw [this]; exact dvd_add hpv_diff hpv_prod
    have hnat : p ^ v ∣ (G ^ 2).natAbs := Int.natCast_dvd.mp hpv_G2
    exact (Nat.Prime.pow_dvd_iff_le_factorization hp (Int.natAbs_ne_zero.mpr (pow_ne_zero 2 hG_ne))).mp hnat
  have hge_G2 : (G ^ 2).natAbs.factorization p ≤ v := by
    by_contra hgt
    push Not at hgt
    have hv1_le_G2 : v + 1 ≤ (G ^ 2).natAbs.factorization p := hgt
    have hv1_le_k : v + 1 ≤ k := hv_lt
    have hpv1_G2 : ((p ^ (v + 1) : ℕ) : ℤ) ∣ G ^ 2 :=
      Int.natCast_dvd.mpr ((Nat.Prime.pow_dvd_iff_le_factorization hp
        (Int.natAbs_ne_zero.mpr (pow_ne_zero 2 hG_ne))).mpr hv1_le_G2)
    have hpv1_diff : ((p ^ (v + 1) : ℕ) : ℤ) ∣ (G ^ 2 - 4 * A * M) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hv1_le_k)) hdvd_diff
    have hpv1_prod : ((p ^ (v + 1) : ℕ) : ℤ) ∣ (4 * A * M) := by
      have : 4 * A * M = G ^ 2 - (G ^ 2 - 4 * A * M) := by ring
      rw [this]; exact dvd_sub hpv1_G2 hpv1_diff
    have hle_v : v + 1 ≤ v := (Nat.Prime.pow_dvd_iff_le_factorization hp
      (Int.natAbs_ne_zero.mpr hprod_ne)).mp (Int.natCast_dvd.mp hpv1_prod)
    omega
  have hv_eq_2G : v = 2 * G.natAbs.factorization p := by
    have h1 : v = (G ^ 2).natAbs.factorization p := le_antisymm hle_G2 hge_G2
    rw [h1, Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  -- Expand `v = v_p(4) + v_p(A) + v_p(M)` where `v_p(4) = 0` and `2 ∣ v_p(M)`!
  have hv_split : v = A.natAbs.factorization p + M.natAbs.factorization p := by
    dsimp only [v]
    have h4ne : (4 : ℕ) ≠ 0 := by norm_num
    have hAne : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA_ne
    have hMne : M.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM_ne
    have h4A : (4 * A).natAbs = 4 * A.natAbs := by
      rw [Int.natAbs_mul]; norm_num
    rw [Int.natAbs_mul, h4A,
      Nat.factorization_mul (mul_ne_zero h4ne hAne) hMne, Finsupp.add_apply,
      Nat.factorization_mul h4ne hAne, Finsupp.add_apply]
    have h4fac : (4 : ℕ).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h4
      have := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from by simpa using h4)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this)
    rw [h4fac, zero_add]
  have hM_even : 2 ∣ M.natAbs.factorization p :=
    anisotropic_goldenNorm_even_valuation_and_fifth_root_lift.2.1 p hp hmod
      (gopelU r w) (gopelV r w) hM_ne
  rcases hM_even with ⟨m, hm⟩
  refine ⟨hA_ne, ⟨G.natAbs.factorization p - m, ?_⟩⟩
  omega

end AbcResearch.KummerGopelTetradAndAnisotropicTwoSelmerObstruction

