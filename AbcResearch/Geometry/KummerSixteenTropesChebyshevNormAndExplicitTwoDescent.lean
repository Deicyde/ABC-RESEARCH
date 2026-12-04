import Mathlib
import AbcResearch.Geometry.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight
import AbcResearch.Geometry.GenusTwoBiquadraticParallelogramAndLangLowerBound
import AbcResearch.Geometry.GenusTwoSqrtFiveKummerIsogenyAndFiveDescent

/-!
# 모듈 102: 1864 Kummer $16_6$ 트로프 평면, 1854 Chebyshev–Dickson 노름 이중피복,
# 및 $\widetilde{\mathcal{K}}_{5, d}$ 전 곡면 위의 명시적 2-강하(Cassels–Flynn 2-Selmer) 엔진

고전 19세기 대수기하의 두 보석 — **1864년 Kummer의 $16_6$ 트로프(trope) 배치**와
**1854년 Chebyshev–Dickson 다항식** — 을 종수-2 CM 초타원 곡선 $C_{5, d} : u^2 + 4 d t^5 = 1$의
정규화 Kummer 4차 곡면 $\widetilde{\mathcal{K}}_{5, d}$에 결합하여,
임의의 가환환 $R$ 위에서 분모 없이 성립하는 **명시적 전역 2-강하(2-descent) 대수 구조**와
그 무조건적 산술 2-Selmer 장애물 정리를 100% `sorry`-없이 형식화한다.

## 핵심 정리 목록

1. **`kummerTrope_square_and_chebyshevDickson_norm_exact`** (1864 Kummer 6-트로프 접평면 & 1854 Chebyshev–Dickson 이중피복 항등식):
   임의의 가환환 $R$ 위에서 5차 Chebyshev–Dickson 노름 다항식
   $$N_5(d, w_1, w_2, w_3) := w_1^5 - 4 d\bigl(w_2^5 - 5 w_1 w_2^3 w_3 + 5 w_1^2 w_2 w_3^2\bigr) + 16 d^2 w_3^5$$
   과 이중피복 판별식 단면 $Z(d, w) := 2 d (w_2^2 - 4 w_1 w_3) w_4 + 2 d w_2 w_3^2 - w_1^3$에 대해:
   - **정확한 이중피복 항등식**:
     $$Z(d, w)^2 - 4 d (w_2^2 - 4 w_1 w_3)\,\widetilde{K}_d(w) \;=\; w_1 \cdot N_5(d, w_1, w_2, w_3).$$
   - **6개 트로프 평면 접선성**: $w_1 = 0$ 위에서 $\widetilde{K}_d(0, w_2, w_3, w_4) = d (w_2 w_4 + w_3^2)^2$이고,
     $4 d \alpha^5 = 1$인 모든 5개 근 $\alpha$의 트로프 $L_\alpha(w) = \alpha^2 w_1 - \alpha w_2 + w_3 = 0$ 위에서
     $N_5 = 0$ 및 $4 d (w_2^2 - 4 w_1 w_3) \widetilde{K}_d(w) = Z(d, w)^2$ (완전제곱 붕괴!).
   - **5-트로프 곱 인수분해**: $\zeta^4 + \zeta^3 + \zeta^2 + \zeta + 1 = 0$, $4 d \alpha^5 = 1$이면
     $$(4 d)^2 \prod_{k=0}^4 L_{\zeta^k \alpha}(w) \;=\; N_5(d, w_1, w_2, w_3).$$
   - **곡면 위 자동 노름-제곱 법칙**: $\widetilde{K}_d(w) = 0 \implies w_1 \cdot N_5(d, w_1, w_2, w_3) = Z(d, w)^2$.

2. **`kummerDoubling_trope_exact_square_descent`** (**전 Kummer 곡면 위의 정확한 2-강하 핵 정리**):
   $4 d \alpha^5 = 1$을 만족하는 **임의의 가환환 $R$** 위에서, 순수 정수 계수 27항 다항식 $P_\alpha(d, w)$와
   28항 몫 다항식 $Q_\alpha(d, w)$ ($\alpha^2$-계수 $= 0$!)가 존재하여 **분모 없이 정확히**:
   $$D_1(d, w) \cdot L_\alpha\bigl(\widetilde{\delta}_d(w)\bigr)
     \;=\; P_\alpha(d, w)^2 + Q_\alpha(d, w) \cdot \widetilde{K}_d(w).$$
   따라서 $\widetilde{\mathcal{K}}_{5, d}(R)$ 위의 모든 점 $w$에서 2-강하 사상 $\delta_2(w) = w_1 L_\alpha(w)$는
   배가 상 $\widetilde{\delta}_d(w) = [2] w$를 **정확한 완전제곱 $P_\alpha(d, w)^2$**로 보낸다!
   특수화로 임의의 법 $n$의 `ZMod n` 위에서 명시적 모듈러 이차잉여 장애물을 얻는다.

3. **`kummerSqrtFive_and_addition_trope_homomorphism_exact`** ($[\sqrt{5}]$ 실곱셈 2-강하 불변성 & 곡선쌍 곱셈성):
   - $4 d \alpha^5 = 1$, $u^2 + 4 d t^5 = 1$인 임의의 가환환 $R$ 위에서 모듈 99의 차수-5 실곱셈 사상 $\widetilde{\mu}_{5, d} = [\sqrt{5}]$는
     $$L_\alpha\bigl(\widetilde{\mu}_{5, d}(0, 1, t, -t^2)\bigr)
       = 5 d^3 t^2 (t - \alpha)\bigl(t^3 + 2 \alpha^2 t + 2 \alpha^3\bigr)^2,$$
     $$(2 \alpha^3)^2 \cdot M_1(0, 1, t, -t^2) \cdot L_\alpha\bigl(\widetilde{\mu}_{5, d}(0, 1, t, -t^2)\bigr)
       = \alpha(\alpha - t) \cdot \bigl(5 d^2 t^2 u (t^3 + 2 \alpha^2 t + 2 \alpha^3)\bigr)^2$$
     를 만족하여 $[\sqrt{5}] \equiv \mathrm{id} \pmod 2$에 대응하는 2-강하 불변성 $\delta_2([\sqrt{5}] P) = \delta_2(P)$를 대수적으로 확증한다!
   - 두 곡선점 $P, Q$의 합/차 점 $w_\pm$에 대해
     $w_{\pm, 1} \cdot L_\alpha(w_\pm) = \bigl(2 d (t_1 - t_2)^2\bigr)^2 (\alpha - t_1)(\alpha - t_2)$
     (정확한 2-강하 준동형 곱셈성!).

4. **`unconditional_curve_twoSelmer_squarefree_denominator_and_parity`** (무조건적 2-Selmer 분모 제곱핵 유한성 & 모듈러 비-배가 판정법):
   - 임의의 $d \ge 1$과 모든 양수 유리점 $(u, t) \in C_{5, d}(\mathbb{Q})$에 대해:
     1. 모든 소수 $p \nmid 2 d$에서 $2 \mid v_p(t.\mathrm{den})$ 및 $2 \mid v_p(t.\mathrm{den}^5 - 4 d t.\mathrm{num}^5)$ (정확한 2-Selmer 국소 우성!).
     2. **분모 제곱핵 유한 상자 정리**: $t.\mathrm{den} = s \cdot y^2$ ($s$는 제곱인수자유이고 $s \mid \operatorname{rad}(2 d)$ — 최대 $2^{\omega(2 d)}$개 가능성!).
     3. **명시적 모듈러 비-배가(Non-Double) 판정법**: $w \in \widetilde{\mathcal{K}}_{5, d}(\mathbb{Z})$에 대해
        $4 d r^5 = 1$인 어떤 `ZMod n` 원소 $r$에서 $w_1 \cdot L_r(w)$가 비제곱(non-square)이면,
        임의의 가역 사영 척도 $\lambda$ ($(\lambda : \mathrm{ZMod}\;n)$가 단원)를 곱하더라도
        $\lambda \cdot w$는 절대 $\widetilde{\delta}_d(\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z}))$에 속할 수 없다!
-/

namespace AbcResearch.KummerSixteenTropesChebyshevNormAndExplicitTwoDescent

open AbcResearch
open AbcResearch.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight
open AbcResearch.GenusTwoBiquadraticParallelogramAndLangLowerBound
open AbcResearch.GenusTwoSqrtFiveKummerIsogenyAndFiveDescent

/-! ## 제1부: 1864 Kummer 6-트로프 평면 & 1854 Chebyshev–Dickson 노름 이중피복 -/

/-- 5차 Chebyshev–Dickson 노름 다항식
    $N_5(d, w_1, w_2, w_3) = w_1^5 - 4 d (w_2^5 - 5 w_1 w_2^3 w_3 + 5 w_1^2 w_2 w_3^2) + 16 d^2 w_3^5$. -/
def chebyshevDickson5Norm {R : Type*} [CommRing R] (d w₁ w₂ w₃ : R) : R :=
  w₁ ^ 5 - 4 * d * (w₂ ^ 5 - 5 * w₁ * w₂ ^ 3 * w₃ + 5 * w₁ ^ 2 * w₂ * w₃ ^ 2) + 16 * d ^ 2 * w₃ ^ 5

/-- Kummer 4차 곡면의 $w_4$-완전제곱 단면 $Z(d, w) = 2 d (w_2^2 - 4 w_1 w_3) w_4 + 2 d w_2 w_3^2 - w_1^3$. -/
def kummerDoubleCoverSec {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  2 * d * (w₂ ^ 2 - 4 * w₁ * w₃) * w₄ + 2 * d * w₂ * w₃ ^ 2 - w₁ ^ 3

/-- Weierstrass 트로프 선형 형식 $L_\alpha(w) = \alpha^2 w_1 - \alpha w_2 + w_3$. -/
def kummerTropeLinear {R : Type*} [CommRing R] (α : R) (w : R × R × R × R) : R :=
  α ^ 2 * w.1 - α * w.2.1 + w.2.2.1

/-- 5차 원분 다항식 위의 이차 순환 곱 항등식 (황금비 쌍 결합으로 즉시 증명!):
    $\zeta^4 + \zeta^3 + \zeta^2 + \zeta + 1 = 0$이면
    $\prod_{k=0}^4 (\zeta^{2k} a - \zeta^k b + c) = a^5 - b^5 + c^5 + 5 a b^3 c - 5 a^2 b c^2$. -/
private lemma cyclotomic5_quadratic_norm {R : Type*} [CommRing R] (ζ a b c : R)
    (hζ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) :
    (a - b + c) * (ζ ^ 2 * a - ζ * b + c) * (ζ ^ 4 * a - ζ ^ 2 * b + c) *
      (ζ ^ 6 * a - ζ ^ 3 * b + c) * (ζ ^ 8 * a - ζ ^ 4 * b + c) =
      a ^ 5 - b ^ 5 + c ^ 5 + 5 * a * b ^ 3 * c - 5 * a ^ 2 * b * c ^ 2 := by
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
  -- Pair conjugate factors `(k = 1, 4)` and `(k = 2, 3)`!
  have hpair14 : (ζ ^ 2 * a - ζ * b + c) * (ζ ^ 8 * a - ζ ^ 4 * b + c) =
      (a ^ 2 + b ^ 2 + c ^ 2) - φ * (a * b + b * c) + ψ * (a * c) := by
    dsimp only [φ, ψ]
    calc (ζ ^ 2 * a - ζ * b + c) * (ζ ^ 8 * a - ζ ^ 4 * b + c)
        = (ζ ^ 5) ^ 2 * a ^ 2 + ζ ^ 5 * b ^ 2 + c ^ 2 -
            (ζ ^ 5 * ζ + ζ ^ 5 * ζ ^ 4) * a * b - (ζ + ζ ^ 4) * b * c +
            (ζ ^ 2 + ζ ^ 5 * ζ ^ 3) * a * c := by ring
      _ = 1 ^ 2 * a ^ 2 + 1 * b ^ 2 + c ^ 2 -
            (1 * ζ + 1 * ζ ^ 4) * a * b - (ζ + ζ ^ 4) * b * c +
            (ζ ^ 2 + 1 * ζ ^ 3) * a * c := by rw [hζ5]
      _ = _ := by ring
  have hpair23 : (ζ ^ 4 * a - ζ ^ 2 * b + c) * (ζ ^ 6 * a - ζ ^ 3 * b + c) =
      (a ^ 2 + b ^ 2 + c ^ 2) - ψ * (a * b + b * c) + φ * (a * c) := by
    dsimp only [φ, ψ]
    calc (ζ ^ 4 * a - ζ ^ 2 * b + c) * (ζ ^ 6 * a - ζ ^ 3 * b + c)
        = (ζ ^ 5) ^ 2 * a ^ 2 + ζ ^ 5 * b ^ 2 + c ^ 2 -
            (ζ ^ 5 * ζ ^ 2 + ζ ^ 5 * ζ ^ 3) * a * b - (ζ ^ 2 + ζ ^ 3) * b * c +
            (ζ ^ 4 + ζ ^ 5 * ζ) * a * c := by ring
      _ = 1 ^ 2 * a ^ 2 + 1 * b ^ 2 + c ^ 2 -
            (1 * ζ ^ 2 + 1 * ζ ^ 3) * a * b - (ζ ^ 2 + ζ ^ 3) * b * c +
            (ζ ^ 4 + 1 * ζ) * a * c := by rw [hζ5]
      _ = _ := by ring
  -- Now multiply `(a - b + c) * pair14 * pair23` purely via `φ + ψ = -1`, `φ * ψ = -1`!
  have h1423 :
      ((a ^ 2 + b ^ 2 + c ^ 2) - φ * (a * b + b * c) + ψ * (a * c)) *
      ((a ^ 2 + b ^ 2 + c ^ 2) - ψ * (a * b + b * c) + φ * (a * c)) =
      (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) * (a * b + b * c - a * c) -
        (a * b + b * c) ^ 2 - (a * c) ^ 2 - 3 * (a * b + b * c) * (a * c) := by
    have hsq : φ ^ 2 + ψ ^ 2 = 3 := by linear_combination (φ + ψ - 1) * hsum - 2 * hprod
    linear_combination
      (-(a ^ 2 + b ^ 2 + c ^ 2) * (a * b + b * c) + (a ^ 2 + b ^ 2 + c ^ 2) * (a * c)) * hsum +
      ((a * b + b * c) ^ 2 + (a * c) ^ 2) * hprod -
      ((a * b + b * c) * (a * c)) * hsq
  calc (a - b + c) * (ζ ^ 2 * a - ζ * b + c) * (ζ ^ 4 * a - ζ ^ 2 * b + c) *
        (ζ ^ 6 * a - ζ ^ 3 * b + c) * (ζ ^ 8 * a - ζ ^ 4 * b + c)
      = (a - b + c) *
          (((ζ ^ 2 * a - ζ * b + c) * (ζ ^ 8 * a - ζ ^ 4 * b + c)) *
           ((ζ ^ 4 * a - ζ ^ 2 * b + c) * (ζ ^ 6 * a - ζ ^ 3 * b + c))) := by ring
    _ = (a - b + c) *
          ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) * (a * b + b * c - a * c) -
            (a * b + b * c) ^ 2 - (a * c) ^ 2 - 3 * (a * b + b * c) * (a * c)) := by
        rw [hpair14, hpair23, h1423]
    _ = a ^ 5 - b ^ 5 + c ^ 5 + 5 * a * b ^ 3 * c - 5 * a ^ 2 * b * c ^ 2 := by ring

/-- **정리 102.1 (`kummerTrope_square_and_chebyshevDickson_norm_exact`)**:
임의의 가환환 $R$ 위에서 1864 Kummer의 6개 트로프 평면과 1854 Chebyshev–Dickson 노름 이중피복 항등식이
분모 없이 정확히 성립한다! -/
theorem kummerTrope_square_and_chebyshevDickson_norm_exact {R : Type*} [CommRing R]
    (d w₁ w₂ w₃ w₄ : R) :
    (kummerDoubleCoverSec d w₁ w₂ w₃ w₄ ^ 2 -
        4 * d * (w₂ ^ 2 - 4 * w₁ * w₃) * kummerQuartic d w₁ w₂ w₃ w₄ =
      w₁ * chebyshevDickson5Norm d w₁ w₂ w₃) ∧
    (kummerQuartic d 0 w₂ w₃ w₄ = d * (w₂ * w₄ + w₃ ^ 2) ^ 2) ∧
    (∀ α : R, 4 * d * α ^ 5 = 1 → kummerTropeLinear α (w₁, w₂, w₃, w₄) = 0 →
      chebyshevDickson5Norm d w₁ w₂ w₃ = 0 ∧
        4 * d * (w₂ ^ 2 - 4 * w₁ * w₃) * kummerQuartic d w₁ w₂ w₃ w₄ =
          kummerDoubleCoverSec d w₁ w₂ w₃ w₄ ^ 2) ∧
    (∀ α ζ : R, 4 * d * α ^ 5 = 1 → ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 →
      (4 * d) ^ 2 * ∏ k : Fin 5, kummerTropeLinear (ζ ^ k.val * α) (w₁, w₂, w₃, w₄) =
        chebyshevDickson5Norm d w₁ w₂ w₃) ∧
    (kummerQuartic d w₁ w₂ w₃ w₄ = 0 →
      w₁ * chebyshevDickson5Norm d w₁ w₂ w₃ = kummerDoubleCoverSec d w₁ w₂ w₃ w₄ ^ 2) := by
  have hmain : kummerDoubleCoverSec d w₁ w₂ w₃ w₄ ^ 2 -
      4 * d * (w₂ ^ 2 - 4 * w₁ * w₃) * kummerQuartic d w₁ w₂ w₃ w₄ =
      w₁ * chebyshevDickson5Norm d w₁ w₂ w₃ := by
    simp only [kummerDoubleCoverSec, kummerQuartic, chebyshevDickson5Norm]
    ring
  have hrat : kummerQuartic d 0 w₂ w₃ w₄ = d * (w₂ * w₄ + w₃ ^ 2) ^ 2 := by
    simp only [kummerQuartic]; ring
  have htrope : ∀ α : R, 4 * d * α ^ 5 = 1 → kummerTropeLinear α (w₁, w₂, w₃, w₄) = 0 →
      chebyshevDickson5Norm d w₁ w₂ w₃ = 0 ∧
        4 * d * (w₂ ^ 2 - 4 * w₁ * w₃) * kummerQuartic d w₁ w₂ w₃ w₄ =
          kummerDoubleCoverSec d w₁ w₂ w₃ w₄ ^ 2 := by
    intro α hα hL
    have hw3 : w₃ = α * w₂ - α ^ 2 * w₁ := by
      simp only [kummerTropeLinear] at hL
      linear_combination hL
    have hN0 : chebyshevDickson5Norm d w₁ w₂ w₃ = 0 := by
      rw [hw3]
      simp only [chebyshevDickson5Norm]
      have hstep : w₁ ^ 5 -
          4 * d * (w₂ ^ 5 - 5 * w₁ * w₂ ^ 3 * (α * w₂ - α ^ 2 * w₁) +
            5 * w₁ ^ 2 * w₂ * (α * w₂ - α ^ 2 * w₁) ^ 2) +
          16 * d ^ 2 * (α * w₂ - α ^ 2 * w₁) ^ 5 =
          (1 - 4 * d * α ^ 5) *
            (w₁ ^ 5 + 4 * d * α ^ 5 * w₁ ^ 5 - 20 * d * α ^ 4 * w₁ ^ 4 * w₂ +
              40 * d * α ^ 3 * w₁ ^ 3 * w₂ ^ 2 - 40 * d * α ^ 2 * w₁ ^ 2 * w₂ ^ 3 +
              20 * d * α * w₁ * w₂ ^ 4 - 4 * d * w₂ ^ 5) := by ring
      rw [hstep, hα, sub_self, zero_mul]
    refine ⟨hN0, ?_⟩
    rw [hN0, mul_zero] at hmain
    linear_combination -hmain
  have hprod : ∀ α ζ : R, 4 * d * α ^ 5 = 1 → ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 →
      (4 * d) ^ 2 * ∏ k : Fin 5, kummerTropeLinear (ζ ^ k.val * α) (w₁, w₂, w₃, w₄) =
        chebyshevDickson5Norm d w₁ w₂ w₃ := by
    intro α ζ hα hζ
    rw [Fin.prod_univ_five]
    simp only [kummerTropeLinear, Fin.val_zero, Fin.val_one, Fin.val_two,
      pow_zero, one_mul, pow_one]
    change (4 * d) ^ 2 *
        ((α ^ 2 * w₁ - α * w₂ + w₃) * ((ζ * α) ^ 2 * w₁ - ζ * α * w₂ + w₃) *
          ((ζ ^ 2 * α) ^ 2 * w₁ - ζ ^ 2 * α * w₂ + w₃) *
          ((ζ ^ 3 * α) ^ 2 * w₁ - ζ ^ 3 * α * w₂ + w₃) *
          ((ζ ^ 4 * α) ^ 2 * w₁ - ζ ^ 4 * α * w₂ + w₃)) =
      chebyshevDickson5Norm d w₁ w₂ w₃
    have hrew :
        (α ^ 2 * w₁ - α * w₂ + w₃) *
        ((ζ * α) ^ 2 * w₁ - (ζ * α) * w₂ + w₃) *
        ((ζ ^ 2 * α) ^ 2 * w₁ - (ζ ^ 2 * α) * w₂ + w₃) *
        ((ζ ^ 3 * α) ^ 2 * w₁ - (ζ ^ 3 * α) * w₂ + w₃) *
        ((ζ ^ 4 * α) ^ 2 * w₁ - (ζ ^ 4 * α) * w₂ + w₃) =
        (α ^ 2 * w₁ - α * w₂ + w₃) *
        (ζ ^ 2 * (α ^ 2 * w₁) - ζ * (α * w₂) + w₃) *
        (ζ ^ 4 * (α ^ 2 * w₁) - ζ ^ 2 * (α * w₂) + w₃) *
        (ζ ^ 6 * (α ^ 2 * w₁) - ζ ^ 3 * (α * w₂) + w₃) *
        (ζ ^ 8 * (α ^ 2 * w₁) - ζ ^ 4 * (α * w₂) + w₃) := by ring
    rw [hrew, cyclotomic5_quadratic_norm ζ (α ^ 2 * w₁) (α * w₂) w₃ hζ]
    simp only [chebyshevDickson5Norm]
    calc (4 * d) ^ 2 *
          ((α ^ 2 * w₁) ^ 5 - (α * w₂) ^ 5 + w₃ ^ 5 +
            5 * (α ^ 2 * w₁) * (α * w₂) ^ 3 * w₃ -
            5 * (α ^ 2 * w₁) ^ 2 * (α * w₂) * w₃ ^ 2)
        = (4 * d * α ^ 5) ^ 2 * w₁ ^ 5 -
            4 * d * (4 * d * α ^ 5) * (w₂ ^ 5 - 5 * w₁ * w₂ ^ 3 * w₃ + 5 * w₁ ^ 2 * w₂ * w₃ ^ 2) +
            16 * d ^ 2 * w₃ ^ 5 := by ring
      _ = 1 ^ 2 * w₁ ^ 5 -
            4 * d * 1 * (w₂ ^ 5 - 5 * w₁ * w₂ ^ 3 * w₃ + 5 * w₁ ^ 2 * w₂ * w₃ ^ 2) +
            16 * d ^ 2 * w₃ ^ 5 := by rw [hα]
      _ = _ := by ring
  have hsurf : kummerQuartic d w₁ w₂ w₃ w₄ = 0 →
      w₁ * chebyshevDickson5Norm d w₁ w₂ w₃ = kummerDoubleCoverSec d w₁ w₂ w₃ w₄ ^ 2 := by
    intro hK
    rw [hK, mul_zero, sub_zero] at hmain
    exact hmain.symm
  exact ⟨hmain, hrat, htrope, hprod, hsurf⟩

/-! ## 제2부: 전 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d}$ 위의 정확한 2-강하 배가 제곱근 항등식 -/

/-- 2-강하 제곱근 $P_\alpha(d, w) = \sum_{r=0}^4 \alpha^r P_r(d, w)$의 5개 정수 계수 블록
    ($P_2 = 2 d P_2'$, $P_3 = 2 d P_3'$, $P_4 = 4 d^2 P_4'$로 정확히 분해되어 분모가 0!). -/
def twoDescP0 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  6 * d ^ 2 * w₃ ^ 2 * w₄ ^ 2 + 2 * d ^ 2 * w₂ * w₄ ^ 3 - d * w₂ ^ 3 * w₃ +
    2 * d * w₁ * w₂ * w₃ ^ 2 + 3 * d * w₁ * w₂ ^ 2 * w₄ + 2 * d * w₁ ^ 2 * w₃ * w₄

def twoDescP1 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  4 * d ^ 2 * w₃ ^ 3 * w₄ - 4 * d ^ 2 * w₁ * w₄ ^ 3 + d * w₂ ^ 4 -
    2 * d * w₁ * w₂ ^ 2 * w₃ - 4 * d * w₁ ^ 2 * w₂ * w₄

def twoDescP2Core {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  2 * d * w₃ ^ 4 + 2 * d * w₂ * w₃ ^ 2 * w₄ + 4 * d * w₁ * w₃ * w₄ ^ 2 +
    w₁ * w₂ ^ 3 + 2 * w₁ ^ 3 * w₄

def twoDescP3Core {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  2 * d * w₂ * w₃ ^ 3 + 2 * d * w₂ ^ 2 * w₃ * w₄ - 6 * d * w₁ * w₃ ^ 2 * w₄ +
    2 * d * w₁ * w₂ * w₄ ^ 2 + 3 * w₁ ^ 2 * w₂ ^ 2 - 2 * w₁ ^ 3 * w₃

def twoDescP4Core {R : Type*} [CommRing R] (w₁ w₂ w₃ w₄ : R) : R :=
  w₂ ^ 2 * w₃ ^ 2 + w₂ ^ 3 * w₄ - 2 * w₁ * w₃ ^ 3 - 6 * w₁ * w₂ * w₃ * w₄ + 2 * w₁ ^ 2 * w₄ ^ 2

/-- 정확한 2-강하 제곱근 다항식 $P_\alpha(d, w)$ (순수 정수 27항!). -/
def kummerTwoDescentSqrt {R : Type*} [CommRing R] (d α w₁ w₂ w₃ w₄ : R) : R :=
  twoDescP0 d w₁ w₂ w₃ w₄ +
    α * twoDescP1 d w₁ w₂ w₃ w₄ +
    α ^ 2 * (2 * d * twoDescP2Core d w₁ w₂ w₃ w₄) +
    α ^ 3 * (2 * d * twoDescP3Core d w₁ w₂ w₃ w₄) +
    α ^ 4 * (4 * d ^ 2 * twoDescP4Core w₁ w₂ w₃ w₄)

/-- 정확한 2-강하 몫 다항식 $Q_\alpha(d, w)$의 4개 블록 ($\alpha^2$-블록은 항등적으로 0!). -/
def twoDescQ0 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -4 * d ^ 3 * w₄ ^ 4 - 8 * d ^ 2 * w₂ * w₃ ^ 3 + 16 * d ^ 2 * w₂ ^ 2 * w₃ * w₄ +
    8 * d ^ 2 * w₁ * w₃ ^ 2 * w₄ + 8 * d ^ 2 * w₁ * w₂ * w₄ ^ 2 -
    4 * d * w₁ ^ 2 * w₂ ^ 2 - 8 * d * w₁ ^ 3 * w₃

def twoDescQ1 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -16 * d ^ 3 * w₃ * w₄ ^ 3 - 12 * d ^ 2 * w₂ ^ 2 * w₃ ^ 2 - 8 * d ^ 2 * w₂ ^ 3 * w₄ +
    16 * d ^ 2 * w₁ * w₃ ^ 3 - 24 * d ^ 2 * w₁ * w₂ * w₃ * w₄ +
    12 * d ^ 2 * w₁ ^ 2 * w₄ ^ 2 - 8 * d * w₁ ^ 3 * w₂

def twoDescQ3 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -32 * d ^ 3 * w₃ ^ 3 * w₄ - 16 * d ^ 3 * w₂ * w₃ * w₄ ^ 2 - 16 * d ^ 3 * w₁ * w₄ ^ 3 -
    4 * d ^ 2 * w₂ ^ 4 + 16 * d ^ 2 * w₁ * w₂ ^ 2 * w₃ -
    16 * d ^ 2 * w₁ ^ 2 * w₃ ^ 2 - 32 * d ^ 2 * w₁ ^ 2 * w₂ * w₄

def twoDescQ4 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -16 * d ^ 3 * w₃ ^ 4 - 32 * d ^ 3 * w₂ * w₃ ^ 2 * w₄ - 16 * d ^ 3 * w₂ ^ 2 * w₄ ^ 2 +
    64 * d ^ 3 * w₁ * w₃ * w₄ ^ 2 - 16 * d ^ 2 * w₁ * w₂ ^ 3 +
    16 * d ^ 2 * w₁ ^ 2 * w₂ * w₃ + 16 * d ^ 2 * w₁ ^ 3 * w₄

/-- 정확한 2-강하 몫 다항식 $Q_\alpha(d, w)$ (순수 정수 28항, $\alpha^2$-계수 $= 0$!). -/
def kummerTwoDescentQuot {R : Type*} [CommRing R] (d α w₁ w₂ w₃ w₄ : R) : R :=
  twoDescQ0 d w₁ w₂ w₃ w₄ +
    α * twoDescQ1 d w₁ w₂ w₃ w₄ +
    α ^ 3 * twoDescQ3 d w₁ w₂ w₃ w₄ +
    α ^ 4 * twoDescQ4 d w₁ w₂ w₃ w₄

-- 5개 α-계수별 순수 다항식 항등식 (각각 0.1초 이내 `ring` 완결!)
private lemma twoDesc_coeff0 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) :
    kummerDouble1 d w₁ w₂ w₃ w₄ * kummerDouble3 d w₁ w₂ w₃ w₄ =
      (twoDescP0 d w₁ w₂ w₃ w₄ ^ 2 +
        2 * d * twoDescP1 d w₁ w₂ w₃ w₄ * twoDescP4Core w₁ w₂ w₃ w₄ +
        2 * d * twoDescP2Core d w₁ w₂ w₃ w₄ * twoDescP3Core d w₁ w₂ w₃ w₄) +
      twoDescQ0 d w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄ := by
  simp only [kummerDouble1, kummerDouble3, twoDescP0, twoDescP1, twoDescP2Core, twoDescP3Core,
    twoDescP4Core, twoDescQ0, kummerQuartic]
  ring

private lemma twoDesc_coeff1 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) :
    -(kummerDouble1 d w₁ w₂ w₃ w₄ * kummerDouble2 d w₁ w₂ w₃ w₄) =
      (2 * twoDescP0 d w₁ w₂ w₃ w₄ * twoDescP1 d w₁ w₂ w₃ w₄ +
        4 * d ^ 2 * twoDescP2Core d w₁ w₂ w₃ w₄ * twoDescP4Core w₁ w₂ w₃ w₄ +
        d * twoDescP3Core d w₁ w₂ w₃ w₄ ^ 2) +
      twoDescQ1 d w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄ := by
  simp only [kummerDouble1, kummerDouble2, twoDescP0, twoDescP1, twoDescP2Core, twoDescP3Core,
    twoDescP4Core, twoDescQ1, kummerQuartic]
  ring

/-- 놀라운 곡면-외(OFF-SURFACE) 항등식 ($\widetilde{K}_d$ 몫이 0!):
    $D_1^2 = 4 d P_0 P_2' + P_1^2 + 4 d^2 P_3' P_4'$이 $\mathbb{Z}[d, w_1, w_2, w_3, w_4]$ 전체에서 성립! -/
private lemma twoDesc_coeff2 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) :
    kummerDouble1 d w₁ w₂ w₃ w₄ ^ 2 =
      2 * twoDescP0 d w₁ w₂ w₃ w₄ * (2 * d * twoDescP2Core d w₁ w₂ w₃ w₄) +
        twoDescP1 d w₁ w₂ w₃ w₄ ^ 2 +
        4 * d ^ 2 * twoDescP3Core d w₁ w₂ w₃ w₄ * twoDescP4Core w₁ w₂ w₃ w₄ := by
  simp only [kummerDouble1, twoDescP0, twoDescP1, twoDescP2Core, twoDescP3Core, twoDescP4Core]
  ring

private lemma twoDesc_coeff3 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) :
    (0 : R) =
      (2 * twoDescP0 d w₁ w₂ w₃ w₄ * (2 * d * twoDescP3Core d w₁ w₂ w₃ w₄) +
        2 * twoDescP1 d w₁ w₂ w₃ w₄ * (2 * d * twoDescP2Core d w₁ w₂ w₃ w₄) +
        4 * d ^ 3 * twoDescP4Core w₁ w₂ w₃ w₄ ^ 2) +
      twoDescQ3 d w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄ := by
  simp only [twoDescP0, twoDescP1, twoDescP2Core, twoDescP3Core, twoDescP4Core,
    twoDescQ3, kummerQuartic]
  ring

private lemma twoDesc_coeff4 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) :
    (0 : R) =
      (2 * twoDescP0 d w₁ w₂ w₃ w₄ * (4 * d ^ 2 * twoDescP4Core w₁ w₂ w₃ w₄) +
        2 * twoDescP1 d w₁ w₂ w₃ w₄ * (2 * d * twoDescP3Core d w₁ w₂ w₃ w₄) +
        (2 * d * twoDescP2Core d w₁ w₂ w₃ w₄) ^ 2) +
      twoDescQ4 d w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄ := by
  simp only [twoDescP0, twoDescP1, twoDescP2Core, twoDescP3Core, twoDescP4Core,
    twoDescQ4, kummerQuartic]
  ring

private lemma kummerDoubling_trope_poly_eq {R : Type*} [CommRing R] (d α w₁ w₂ w₃ w₄ : R)
    (hα : 4 * d * α ^ 5 = 1) :
    kummerDouble1 d w₁ w₂ w₃ w₄ *
        kummerTropeLinear α (kummerDouble d (w₁, w₂, w₃, w₄)) =
      kummerTwoDescentSqrt d α w₁ w₂ w₃ w₄ ^ 2 +
        kummerTwoDescentQuot d α w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄ := by
  set P0 := twoDescP0 d w₁ w₂ w₃ w₄
  set P1 := twoDescP1 d w₁ w₂ w₃ w₄
  set P2 := twoDescP2Core d w₁ w₂ w₃ w₄
  set P3 := twoDescP3Core d w₁ w₂ w₃ w₄
  set P4 := twoDescP4Core w₁ w₂ w₃ w₄
  have hPsq : kummerTwoDescentSqrt d α w₁ w₂ w₃ w₄ ^ 2 =
      (P0 ^ 2 + 2 * d * P1 * P4 + 2 * d * P2 * P3) +
      α * (2 * P0 * P1 + 4 * d ^ 2 * P2 * P4 + d * P3 ^ 2) +
      α ^ 2 * (2 * P0 * (2 * d * P2) + P1 ^ 2 + 4 * d ^ 2 * P3 * P4) +
      α ^ 3 * (2 * P0 * (2 * d * P3) + 2 * P1 * (2 * d * P2) + 4 * d ^ 3 * P4 ^ 2) +
      α ^ 4 * (2 * P0 * (4 * d ^ 2 * P4) + 2 * P1 * (2 * d * P3) + (2 * d * P2) ^ 2) := by
    simp only [kummerTwoDescentSqrt, P0, P1, P2, P3, P4]
    linear_combination
      (2 * d * P1 * P4 + 2 * d * P2 * P3 +
        α * (4 * d ^ 2 * P2 * P4 + d * P3 ^ 2) +
        α ^ 2 * (4 * d ^ 2 * P3 * P4) +
        α ^ 3 * (4 * d ^ 3 * P4 ^ 2)) * hα
  have hc0 := twoDesc_coeff0 d w₁ w₂ w₃ w₄
  have hc1 := twoDesc_coeff1 d w₁ w₂ w₃ w₄
  have hc2 := twoDesc_coeff2 d w₁ w₂ w₃ w₄
  have hc3 := twoDesc_coeff3 d w₁ w₂ w₃ w₄
  have hc4 := twoDesc_coeff4 d w₁ w₂ w₃ w₄
  simp only [kummerTropeLinear, kummerDouble]
  rw [hPsq, kummerTwoDescentQuot]
  linear_combination hc0 + α * hc1 + α ^ 2 * hc2 + α ^ 3 * hc3 + α ^ 4 * hc4

private lemma kummerDoubling_trope_surf_eq {R : Type*} [CommRing R] (d α : R) (w : R × R × R × R)
    (hα : 4 * d * α ^ 5 = 1) (hK : kummerQuarticPt d w = 0) :
    (kummerDouble d w).1 * kummerTropeLinear α (kummerDouble d w) =
      kummerTwoDescentSqrt d α w.1 w.2.1 w.2.2.1 w.2.2.2 ^ 2 := by
  rcases w with ⟨w₁, w₂, w₃, w₄⟩
  have h := kummerDoubling_trope_poly_eq d α w₁ w₂ w₃ w₄ hα
  simp only [kummerQuarticPt] at hK
  rw [hK, mul_zero, add_zero] at h
  simpa [kummerDouble] using h

/-- **정리 102.2 (`kummerDoubling_trope_exact_square_descent` — 전 Kummer 곡면 위의 정확한 2-강하 핵 정리)**:
$4 d \alpha^5 = 1$을 만족하는 **임의의 가환환 $R$** (표수 2, 3, 5 포함!) 위에서:
1. **분모 없는 전역 다항식 항등식**:
   $$D_1(d, w) \cdot L_\alpha\bigl(\widetilde{\delta}_d(w)\bigr)
     \;=\; P_\alpha(d, w)^2 + Q_\alpha(d, w) \cdot \widetilde{K}_d(w).$$
2. **곡면 위 정확한 완전제곱성 (2-강하 핵 정리)**:
   $\widetilde{K}_d(w) = 0$이면 $D_1(d, w) \cdot L_\alpha(\widetilde{\delta}_d(w)) = P_\alpha(d, w)^2$!
3. **모듈러 `ZMod n` 2-강하 이차잉여 장애물**:
   임의의 법 $n \in \mathbb{N}$, $4 d r^5 = 1$인 임의의 $r \in \mathrm{ZMod}\;n$, 그리고 $\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z})$ 위의
   임의의 배가 상 $w = \widetilde{\delta}_d(v)$에 대해,
   $(w_1 : \mathrm{ZMod}\;n) \cdot L_r(w)$는 **반드시 $\mathrm{ZMod}\;n$의 완전제곱**이다! -/
theorem kummerDoubling_trope_exact_square_descent {R : Type*} [CommRing R] :
    (∀ (d α w₁ w₂ w₃ w₄ : R),
      4 * d * α ^ 5 = 1 →
      kummerDouble1 d w₁ w₂ w₃ w₄ *
          kummerTropeLinear α (kummerDouble d (w₁, w₂, w₃, w₄)) =
        kummerTwoDescentSqrt d α w₁ w₂ w₃ w₄ ^ 2 +
          kummerTwoDescentQuot d α w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄) ∧
    (∀ (d α : R) (w : R × R × R × R),
      4 * d * α ^ 5 = 1 → kummerQuarticPt d w = 0 →
      (kummerDouble d w).1 * kummerTropeLinear α (kummerDouble d w) =
        kummerTwoDescentSqrt d α w.1 w.2.1 w.2.2.1 w.2.2.2 ^ 2) ∧
    (∀ (n : ℕ) (d : ℤ) (r : ZMod n) (v : ℤ × ℤ × ℤ × ℤ),
      4 * (d : ZMod n) * r ^ 5 = 1 → kummerQuarticPt d v = 0 →
      let w := kummerDouble d v
      IsSquare ((w.1 : ZMod n) *
        (r ^ 2 * (w.1 : ZMod n) - r * (w.2.1 : ZMod n) + (w.2.2.1 : ZMod n)))) := by
  refine ⟨kummerDoubling_trope_poly_eq, kummerDoubling_trope_surf_eq,
    fun n d r ⟨v₁, v₂, v₃, v₄⟩ hr hK => ?_⟩
  have hK_mod : kummerQuarticPt (d : ZMod n) ((v₁ : ZMod n), (v₂ : ZMod n), (v₃ : ZMod n), (v₄ : ZMod n)) = 0 := by
    have hcast : ((kummerQuarticPt d (v₁, v₂, v₃, v₄) : ℤ) : ZMod n) = 0 := by rw [hK]; simp
    simpa only [kummerQuarticPt, kummerQuartic, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat] using hcast
  have hsq := kummerDoubling_trope_surf_eq (d : ZMod n) r
    ((v₁ : ZMod n), (v₂ : ZMod n), (v₃ : ZMod n), (v₄ : ZMod n)) hr hK_mod
  have hD1 : ((kummerDouble1 d v₁ v₂ v₃ v₄ : ℤ) : ZMod n) =
      kummerDouble1 (d : ZMod n) (v₁ : ZMod n) (v₂ : ZMod n) (v₃ : ZMod n) (v₄ : ZMod n) := by
    simp only [kummerDouble1, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have hD2 : ((kummerDouble2 d v₁ v₂ v₃ v₄ : ℤ) : ZMod n) =
      kummerDouble2 (d : ZMod n) (v₁ : ZMod n) (v₂ : ZMod n) (v₃ : ZMod n) (v₄ : ZMod n) := by
    simp only [kummerDouble2, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat]
  have hD3 : ((kummerDouble3 d v₁ v₂ v₃ v₄ : ℤ) : ZMod n) =
      kummerDouble3 (d : ZMod n) (v₁ : ZMod n) (v₂ : ZMod n) (v₃ : ZMod n) (v₄ : ZMod n) := by
    simp only [kummerDouble3, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  refine ⟨kummerTwoDescentSqrt (d : ZMod n) r (v₁ : ZMod n) (v₂ : ZMod n) (v₃ : ZMod n) (v₄ : ZMod n), ?_⟩
  simp only [kummerDouble, kummerTropeLinear] at hsq ⊢
  rw [hD1, hD2, hD3, ← sq]
  exact hsq

/-! ## 제3부: $[\sqrt{5}]$ 실곱셈 2-강하 불변성 & 곡선쌍 2-강하 준동형 곱셈성 -/

/-- **정리 102.3 (`kummerSqrtFive_and_addition_trope_homomorphism_exact`)**:
$4 d \alpha^5 = 1$인 임의의 가환환 $R$ 위에서:
1. **$[\sqrt{5}]$ 실곱셈 트로프 인수분해**: $u^2 + 4 d t^5 = 1$인 곡선점 $P = (u, t)$에서
   $$L_\alpha\bigl(\widetilde{\mu}_{5, d}(0, 1, t, -t^2)\bigr)
     = 5 d^3 t^2 (t - \alpha)\bigl(t^3 + 2 \alpha^2 t + 2 \alpha^3\bigr)^2,$$
   $$(2 \alpha^3)^2 \cdot \bigl(\widetilde{\mu}_{5, d}(0, 1, t, -t^2)\bigr)_1 \cdot
       L_\alpha\bigl(\widetilde{\mu}_{5, d}(0, 1, t, -t^2)\bigr)
     = \alpha(\alpha - t) \cdot \bigl(5 d^2 t^2 u (t^3 + 2 \alpha^2 t + 2 \alpha^3)\bigr)^2.$$
   (즉 $[\sqrt{5}] \equiv \mathrm{id} \pmod 2$에 대응하는 2-강하 불변성 $\delta_2([\sqrt{5}] P) = \delta_2(P)$!)
2. **곡선쌍 합/차 2-강하 곱셈성**: 임의의 $u_1, t_1, u_2, t_2 \in R$에 대해
   $$(w_\pm)_1 \cdot L_\alpha(w_\pm) = \bigl(2 d (t_1 - t_2)^2\bigr)^2 \cdot (\alpha - t_1)(\alpha - t_2)$$
   ($w_+ = \mathrm{curvePairSum}$, $w_- = \mathrm{curvePairDiff}$)! -/
theorem kummerSqrtFive_and_addition_trope_homomorphism_exact {R : Type*} [CommRing R]
    (d α : R) (hα : 4 * d * α ^ 5 = 1) :
    (∀ u t : R, u ^ 2 + 4 * d * t ^ 5 = 1 →
      kummerTropeLinear α (kummerSqrtFive d (0, 1, t, -t ^ 2)) =
        5 * d ^ 3 * t ^ 2 * (t - α) * (t ^ 3 + 2 * α ^ 2 * t + 2 * α ^ 3) ^ 2 ∧
      (2 * α ^ 3) ^ 2 * (kummerSqrtFive d (0, 1, t, -t ^ 2)).1 *
          kummerTropeLinear α (kummerSqrtFive d (0, 1, t, -t ^ 2)) =
        α * (α - t) * (5 * d ^ 2 * t ^ 2 * u * (t ^ 3 + 2 * α ^ 2 * t + 2 * α ^ 3)) ^ 2) ∧
    (∀ u₁ t₁ u₂ t₂ : R,
      (curvePairSum d u₁ t₁ u₂ t₂).1 * kummerTropeLinear α (curvePairSum d u₁ t₁ u₂ t₂) =
        (2 * d * (t₁ - t₂) ^ 2) ^ 2 * (α - t₁) * (α - t₂) ∧
      (curvePairDiff d u₁ t₁ u₂ t₂).1 * kummerTropeLinear α (curvePairDiff d u₁ t₁ u₂ t₂) =
        (2 * d * (t₁ - t₂) ^ 2) ^ 2 * (α - t₁) * (α - t₂)) := by
  constructor
  · intro u t hcurve
    have hcur := (kummerSqrtFive_fiveTorsion_and_curveImage d u t hcurve).2.2.2
    have hL : kummerTropeLinear α (kummerSqrtFive d (0, 1, t, -t ^ 2)) =
        5 * d ^ 3 * t ^ 2 * (t - α) * (t ^ 3 + 2 * α ^ 2 * t + 2 * α ^ 3) ^ 2 := by
      rw [hcur]
      simp only [kummerTropeLinear]
      have hu2 : u ^ 2 = 1 - 4 * d * t ^ 5 := by linear_combination hcurve
      rw [hu2]
      linear_combination
        (5 * d ^ 2 * t ^ 2 * (α ^ 2 + α * t - t ^ 2)) * hα
    refine ⟨hL, ?_⟩
    have hM1 : (kummerSqrtFive d (0, 1, t, -t ^ 2)).1 = -5 * d ^ 2 * t ^ 2 * u ^ 2 := by
      rw [hcur]
    rw [hM1, hL]
    linear_combination
      (α * (α - t) * (5 * d ^ 2 * t ^ 2 * u * (t ^ 3 + 2 * α ^ 2 * t + 2 * α ^ 3)) ^ 2) * hα
  · intro u₁ t₁ u₂ t₂
    simp only [curvePairSum, curvePairDiff, kummerTropeLinear]
    exact ⟨by ring, by ring⟩

/-! ## 제4부: 무조건적 산술 2-Selmer 분모 제곱핵 유한성 & 모듈러 비-배가 판정법 -/

/-- **정리 102.4 (`unconditional_curve_twoSelmer_squarefree_denominator_and_parity`)**:
1. **무조건적 2-Selmer 국소 우성 (모든 $d \ge 1$, $t > 0$ 유리점)**:
   $C_{5, d}(\mathbb{Q})$ 위의 임의의 양수 유리점 $P = (u, t)$ ($u^2 + 4 d t^5 = 1$, $t > 0$)에서,
   $2 d$를 나누지 않는 **모든 소수 $p \nmid 2 d$**에 대해:
   - $2 \mid v_p(t.\mathrm{den})$ (분모 $D_t$는 $2 d$ 밖에서 완전제곱!),
   - $5 \mid v_p(u.\mathrm{den})$ (분모 $D_u$는 $2 d$ 밖에서 5제곱!),
   - $2 \mid v_p\bigl(t.\mathrm{den}^5 - 4 d\, t.\mathrm{num}.\mathrm{natAbs}^5\bigr)$
     (Chebyshev–Dickson 노름 $D_t^5 - 4 d N_t^5$의 $p$-진 부치는 $2 d$ 밖에서 항상 짝수!).
2. **분모 제곱핵 유한 상자 정리**:
   임의의 $d \ge 1$과 모든 양수 유리점 $(u, t) \in C_{5, d}(\mathbb{Q})$에 대해,
   제곱인수자유 자연수 $s$와 자연수 $y$가 존재하여
   $$t.\mathrm{den} = s \cdot y^2,\qquad \mathrm{Squarefree}\;s,\qquad s \mid \operatorname{rad}(2 d).$$
   (따라서 $t.\mathrm{den}$의 제곱인수자유 핵은 크기 $\le 2^{\omega(2 d)}$인 유한 2-Selmer 상자 안에 갇힌다!)
3. **명시적 모듈러 비-배가(Non-Double) 판정법**:
   $w \in \widetilde{\mathcal{K}}_{5, d}(\mathbb{Z})$에 대해 어떤 법 $n$과 $4 d r^5 = 1$인 $r \in \mathrm{ZMod}\;n$에서
   $(w_1 : \mathrm{ZMod}\;n) \cdot L_r(w)$가 비제곱(`¬ IsSquare`)이면,
   $(\lambda : \mathrm{ZMod}\;n)$가 단원인 임의의 사영 척도 $\lambda \in \mathbb{Z}$에 대해서도
   $\lambda \cdot w$는 절대 $\widetilde{\delta}_d(\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z}))$의 원소가 될 수 없다! -/
private lemma finsupp_sum_apply_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (p : ℕ) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

theorem unconditional_curve_twoSelmer_squarefree_denominator_and_parity :
    (∀ (d : ℕ), 1 ≤ d → ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
      ∀ (p : ℕ), p.Prime → ¬ p ∣ 2 * d →
        2 ∣ t.den.factorization p ∧
        5 ∣ u.den.factorization p ∧
        2 ∣ (t.den ^ 5 - 4 * d * t.num.natAbs ^ 5).factorization p) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
      ∃ s y : ℕ, t.den = s * y ^ 2 ∧ Squarefree s ∧ s ∣ rad (2 * d)) ∧
    (∀ (n : ℕ) (d : ℤ) (r : ZMod n) (w : ℤ × ℤ × ℤ × ℤ),
      4 * (d : ZMod n) * r ^ 5 = 1 →
      ¬ IsSquare ((w.1 : ZMod n) *
          (r ^ 2 * (w.1 : ZMod n) - r * (w.2.1 : ZMod n) + (w.2.2.1 : ZMod n))) →
      ∀ (lam : ℤ), IsUnit (lam : ZMod n) →
        ∀ (v : ℤ × ℤ × ℤ × ℤ), kummerQuarticPt d v = 0 →
          kummerDouble d v ≠ kummerScale lam w) := by
  -- 1. Exact `p`-adic parity away from `2 * d`
  have hparity : ∀ (d : ℕ), 1 ≤ d → ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
      ∀ (p : ℕ), p.Prime → ¬ p ∣ 2 * d →
        2 ∣ t.den.factorization p ∧
        5 ∣ u.den.factorization p ∧
        2 ∣ (t.den ^ 5 - 4 * d * t.num.natAbs ^ 5).factorization p := by
    intro d hd u t ht hcurve p hp hnd2d
    set Nt : ℕ := t.num.natAbs
    set Dt : ℕ := t.den
    set Nu : ℕ := u.num.natAbs
    set Du : ℕ := u.den
    have hDt_pos : 1 ≤ Dt := t.den_pos
    have hDu_pos : 1 ≤ Du := u.den_pos
    have hNt_pos : 0 < t.num := Rat.num_pos.mpr ht
    have hNt_cast : (Nt : ℤ) = t.num := Int.natAbs_of_nonneg hNt_pos.le
    have hcop_t : Nt.Coprime Dt := t.reduced
    have hcop_u : Nu.Coprime Du := u.reduced
    -- Integer equation `Nu^2 * Dt^5 + 4 * d * Nt^5 * Du^2 = Du^2 * Dt^5` in `ℕ`!
    have heq_nat : Nu ^ 2 * Dt ^ 5 + 4 * d * Nt ^ 5 * Du ^ 2 = Du ^ 2 * Dt ^ 5 := by
      have ht_q : t = (Nt : ℚ) / (Dt : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den t]
        dsimp only [Dt]; rw [← hNt_cast]; simp
      have hu2_q : u ^ 2 = (Nu : ℚ) ^ 2 / (Du : ℚ) ^ 2 := by
        have hu := (Rat.num_div_den u).symm
        rw [hu, div_pow]
        have hsq : (u.num : ℚ) ^ 2 = (Nu : ℚ) ^ 2 := by
          have : (u.num : ℤ) ^ 2 = (Nu : ℤ) ^ 2 := by dsimp only [Nu]; exact (Int.natAbs_sq u.num).symm
          exact_mod_cast this
        rw [hsq]
      rw [hu2_q, ht_q, div_pow] at hcurve
      have hDuq : (Du : ℚ) ≠ 0 := by exact_mod_cast (by omega : Du ≠ 0)
      have hDtq : (Dt : ℚ) ≠ 0 := by exact_mod_cast (by omega : Dt ≠ 0)
      have hq : ((Nu ^ 2 * Dt ^ 5 + 4 * d * Nt ^ 5 * Du ^ 2 : ℕ) : ℚ) =
          ((Du ^ 2 * Dt ^ 5 : ℕ) : ℚ) := by
        push_cast
        have := congrArg (fun x => x * ((Du : ℚ) ^ 2 * (Dt : ℚ) ^ 5)) hcurve
        field_simp [hDuq, hDtq] at this
        linarith only [this]
      exact_mod_cast hq
    have h4d_le : 4 * d * Nt ^ 5 ≤ Dt ^ 5 := by
      have hDu2_pos : 0 < Du ^ 2 := pow_pos (by omega) 2
      have h1 : (4 * d * Nt ^ 5) * Du ^ 2 ≤ Dt ^ 5 * Du ^ 2 := by
        calc (4 * d * Nt ^ 5) * Du ^ 2
            ≤ Nu ^ 2 * Dt ^ 5 + 4 * d * Nt ^ 5 * Du ^ 2 := Nat.le_add_left _ _
          _ = Du ^ 2 * Dt ^ 5 := heq_nat
          _ = Dt ^ 5 * Du ^ 2 := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right h1 hDu2_pos
    set M : ℕ := Dt ^ 5 - 4 * d * Nt ^ 5
    have hM_eq : Du ^ 2 * M = Nu ^ 2 * Dt ^ 5 := by
      have h1 : Du ^ 2 * (Dt ^ 5 - 4 * d * Nt ^ 5) + Du ^ 2 * (4 * d * Nt ^ 5) = Du ^ 2 * Dt ^ 5 := by
        rw [← mul_add, Nat.sub_add_cancel h4d_le]
      nlinarith only [heq_nat, h1]
    have hnd4d : ¬ p ∣ 4 * d := by
      intro h
      rcases hp.dvd_mul.mp h with h4 | hdd
      · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from by simpa using h4)
        exact hnd2d (dvd_mul_of_dvd_left hp2 d)
      · exact hnd2d (dvd_mul_of_dvd_right hdd 2)
    -- If `p ∣ Dt`, then `p ∤ M` (since `M + 4*d*Nt^5 = Dt^5` and `p ∤ 4*d`, `p ∤ Nt`)!
    by_cases hM0 : M = 0
    · -- `M = 0 ⇒ Nu = 0 ⇒ Du = 1` (since `u = 0` reduced!) and `Dt^5 = 4 * d * Nt^5`!
      have hNu0 : Nu = 0 := by
        have h1 : Nu ^ 2 * Dt ^ 5 = 0 := by rw [← hM_eq, hM0, mul_zero]
        have hDt5 : Dt ^ 5 ≠ 0 := pow_ne_zero 5 (by omega)
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_right hDt5)
      have hDu1 : Du = 1 := by
        rw [hNu0] at hcop_u
        simpa using hcop_u
      have hDt_nd : ¬ p ∣ Dt := by
        intro hpDt
        have h5 : p ∣ 4 * d * Nt ^ 5 := by
          have : 4 * d * Nt ^ 5 = Dt ^ 5 := by omega
          rw [this]; exact dvd_pow hpDt (by norm_num)
        rcases hp.dvd_mul.mp h5 with h4d | hNt5
        · exact hnd4d h4d
        · exact hp.not_dvd_one (hcop_t.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hNt5) hpDt)
      rw [Nat.factorization_eq_zero_of_not_dvd hDt_nd, hDu1, Nat.factorization_one, hM0,
        Nat.factorization_zero]
      simp
    · -- `M ≠ 0`, so `Nu ≠ 0` as well!
      have hNu_ne : Nu ≠ 0 := by
        intro h0
        have : Du ^ 2 * M = 0 := by rw [hM_eq, h0]; simp
        exact (mul_ne_zero (pow_ne_zero 2 (by omega)) hM0) this
      -- Compare `factorization p` on `Du^2 * M = Nu^2 * Dt^5`!
      have hval : 2 * Du.factorization p + M.factorization p =
          2 * Nu.factorization p + 5 * Dt.factorization p := by
        have h := congrArg (fun x => x.factorization p) hM_eq
        rw [Nat.factorization_mul (pow_ne_zero 2 (by omega)) hM0,
          Nat.factorization_mul (pow_ne_zero 2 hNu_ne) (pow_ne_zero 5 (by omega)),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
          smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
        exact h
      by_cases hpDt : p ∣ Dt
      · -- Case `p ∣ Dt`: then `p ∤ M` ⇒ `M.factorization p = 0`, and `p ∣ Du` ⇒ `p ∤ Nu` ⇒ `Nu.factorization p = 0`!
        have hpM : ¬ p ∣ M := by
          intro hpm
          have h5 : p ∣ 4 * d * Nt ^ 5 := by
            have hadd : M + 4 * d * Nt ^ 5 = Dt ^ 5 := Nat.sub_add_cancel h4d_le
            have hDt5 : p ∣ Dt ^ 5 := dvd_pow hpDt (by norm_num)
            exact (Nat.dvd_add_right hpm).mp (hadd.symm ▸ hDt5)
          rcases hp.dvd_mul.mp h5 with h4d | hNt5
          · exact hnd4d h4d
          · exact hp.not_dvd_one (hcop_t.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hNt5) hpDt)
        have hM_fac : M.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpM
        have hDt_pos_v : 0 < Dt.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp (by omega) hpDt
        have hpDu : p ∣ Du := by
          have h2Du_pos : 0 < 2 * Du.factorization p := by omega
          have hDu_pos_v : 0 < Du.factorization p := by omega
          exact Nat.dvd_of_factorization_pos hDu_pos_v.ne'
        have hpNu : ¬ p ∣ Nu := fun h =>
          hp.not_dvd_one (hcop_u.gcd_eq_one ▸ Nat.dvd_gcd h hpDu)
        have hNu_fac : Nu.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpNu
        have h25 : 2 * Du.factorization p = 5 * Dt.factorization p := by omega
        refine ⟨?_, ?_, ?_⟩
        · exact ⟨Du.factorization p - 2 * Dt.factorization p, by omega⟩
        · exact ⟨Dt.factorization p / 2, by omega⟩
        · rw [hM_fac]; exact dvd_zero 2
      · -- Case `p ∤ Dt`: then `Dt.factorization p = 0`, `p ∤ Du` (since `Du^2 ∣ Nu^2 * Dt^5` and `gcd(Du, Nu) = 1`)!
        have hDt_fac : Dt.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpDt
        have hpDu : ¬ p ∣ Du := by
          intro hpdu
          have hmul : p ∣ Nu ^ 2 * Dt ^ 5 := by
            rw [← hM_eq]
            exact dvd_mul_of_dvd_left (dvd_pow hpdu (by norm_num)) M
          rcases hp.dvd_mul.mp hmul with h1 | h2
          · exact hp.not_dvd_one (hcop_u.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow h1) hpdu)
          · exact hpDt (hp.dvd_of_dvd_pow h2)
        have hDu_fac : Du.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpDu
        refine ⟨?_, ?_, ?_⟩
        · rw [hDt_fac]; exact dvd_zero 2
        · rw [hDu_fac]; exact dvd_zero 5
        · exact ⟨Nu.factorization p, by omega⟩
  -- 2. Squarefree-core finiteness box `t.den = s * y^2` with `Squarefree s` and `s ∣ rad (2 * d)`!
  have hbox : ∀ (d : ℕ), 1 ≤ d → ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
      ∃ s y : ℕ, t.den = s * y ^ 2 ∧ Squarefree s ∧ s ∣ rad (2 * d) := by
    intro d hd u t ht hcurve
    set D : ℕ := t.den
    have hD_ne : D ≠ 0 := t.den_pos.ne'
    set S_odd : Finset ℕ := D.primeFactors.filter (fun p => ¬ 2 ∣ D.factorization p)
    set s : ℕ := ∏ p ∈ S_odd, p
    set y : ℕ := ∏ p ∈ D.primeFactors, p ^ (D.factorization p / 2)
    have hS_sub : S_odd ⊆ (2 * d).primeFactors := by
      intro p hpS
      rcases Finset.mem_filter.mp hpS with ⟨hpD, hodd⟩
      have hp : p.Prime := (Nat.mem_primeFactors.mp hpD).1
      have hpd : p ∣ 2 * d := by
        by_contra hnd
        exact hodd (hparity d hd u t ht hcurve p hp hnd).1
      exact Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
    have hs_pos : s ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hpS
      exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).1.ne_zero
    have hy_pos : y ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro p hpD
      exact pow_ne_zero _ (Nat.mem_primeFactors.mp hpD).1.ne_zero
    have hs_dvd_rad : s ∣ rad (2 * d) := by
      dsimp only [s, rad]
      exact Finset.prod_dvd_prod_of_subset S_odd (2 * d).primeFactors id hS_sub
    have hs_sqf : Squarefree s := by
      -- Every prime divides `rad (2 * d)` at most once, and `s ∣ rad (2 * d)`!
      have hrad_sqf : Squarefree (rad (2 * d)) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have hfac : (rad (2 * d)).factorization p ≤ 1 := by
          dsimp only [rad]
          rw [Nat.factorization_prod (fun q hq => (Nat.mem_primeFactors.mp hq).1.ne_zero),
            finsupp_sum_apply_nat]
          have hsum : ∑ q ∈ (2 * d).primeFactors, q.factorization p ≤
              ∑ q ∈ (2 * d).primeFactors, if q = p then 1 else 0 := by
            apply Finset.sum_le_sum
            intro q hq
            have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
            by_cases hqeq : q = p
            · subst hqeq; simp [hqp.factorization_self]
            · simp [hqeq, Nat.factorization_eq_zero_of_not_dvd
                (fun h => hqeq ((Nat.prime_dvd_prime_iff_eq hp hqp).mp h).symm)]
          refine le_trans hsum ?_
          simp only [Finset.sum_ite_eq']
          split_ifs <;> omega
        have hge2 : 2 ≤ (rad (2 * d)).factorization p := by
          have hrad_ne : rad (2 * d) ≠ 0 := rad_ne_zero (2 * d)
          exact (Nat.Prime.pow_dvd_iff_le_factorization hp hrad_ne).mp
            (show p ^ 2 ∣ rad (2 * d) from by simpa [sq] using hp2)
        omega
      exact hrad_sqf.squarefree_of_dvd hs_dvd_rad
    -- Compare prime factorizations of `D` and `s * y^2`!
    have hD_eq : D = s * y ^ 2 := by
      apply Nat.eq_of_factorization_eq hD_ne (mul_ne_zero hs_pos (pow_ne_zero 2 hy_pos))
      intro p
      by_cases hp : p.Prime
      · rw [Nat.factorization_mul hs_pos (pow_ne_zero 2 hy_pos), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hs_fac : s.factorization p = if p ∈ S_odd then 1 else 0 := by
          dsimp only [s]
          rw [Nat.factorization_prod (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1.ne_zero),
            finsupp_sum_apply_nat]
          have hterm : ∀ q ∈ S_odd, q.factorization p = if q = p then 1 else 0 := by
            intro q hq
            have hqp : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
            by_cases hqeq : q = p
            · subst hqeq; simp [hqp.factorization_self]
            · simp [hqeq, Nat.factorization_eq_zero_of_not_dvd
                (fun h => hqeq ((Nat.prime_dvd_prime_iff_eq hp hqp).mp h).symm)]
          rw [Finset.sum_congr rfl hterm]
          simp
        have hy_fac : y.factorization p = D.factorization p / 2 := by
          dsimp only [y]
          rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.mem_primeFactors.mp hq).1.ne_zero),
            finsupp_sum_apply_nat]
          have hterm : ∀ q ∈ D.primeFactors,
              (q ^ (D.factorization q / 2)).factorization p =
                if q = p then D.factorization p / 2 else 0 := by
            intro q hq
            have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            by_cases hqeq : q = p
            · subst hqeq; simp [hqp.factorization_self]
            · simp [hqeq, Nat.factorization_eq_zero_of_not_dvd
                (fun h => hqeq ((Nat.prime_dvd_prime_iff_eq hp hqp).mp h).symm)]
          rw [Finset.sum_congr rfl hterm]
          simp only [Finset.sum_ite_eq']
          by_cases hpD : p ∈ D.primeFactors
          · simp [hpD]
          · simp only [hpD, ite_false]
            have hnd : ¬ p ∣ D := fun hdvd => hpD (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hD_ne⟩)
            rw [Nat.factorization_eq_zero_of_not_dvd hnd]
            norm_num
        rw [hs_fac, hy_fac]
        by_cases hpS : p ∈ S_odd
        · simp only [hpS, ite_true]
          have hodd : ¬ 2 ∣ D.factorization p := (Finset.mem_filter.mp hpS).2
          omega
        · simp only [hpS, ite_false, zero_add]
          have heven : 2 ∣ D.factorization p := by
            by_cases hpD : p ∈ D.primeFactors
            · by_contra hodd
              exact hpS (Finset.mem_filter.mpr ⟨hpD, hodd⟩)
            · have hnd : ¬ p ∣ D := fun hdvd => hpD (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hD_ne⟩)
              rw [Nat.factorization_eq_zero_of_not_dvd hnd]; exact dvd_zero 2
          omega
      · rw [Nat.factorization_eq_zero_of_not_prime D hp,
          Nat.factorization_eq_zero_of_not_prime (s * y ^ 2) hp]
    exact ⟨s, y, hD_eq, hs_sqf, hs_dvd_rad⟩
  -- 3. Explicit modular non-double criterion (1-line consequence of Theorem 102.2!)
  refine ⟨hparity, hbox, fun n d r w hr hnsq lam hunit v hKv hEq => ?_⟩
  have hsq := (kummerDoubling_trope_exact_square_descent (R := ℤ)).2.2 n d r v hr hKv
  rw [hEq] at hsq
  simp only [kummerScale, Int.cast_mul] at hsq
  -- `(lam * w1) * (r^2 * (lam * w1) - r * (lam * w2) + lam * w3) = lam^2 * (w1 * L_r(w))`!
  have hscale :
      ((lam : ZMod n) * (w.1 : ZMod n)) *
        (r ^ 2 * ((lam : ZMod n) * (w.1 : ZMod n)) - r * ((lam : ZMod n) * (w.2.1 : ZMod n)) +
          (lam : ZMod n) * (w.2.2.1 : ZMod n)) =
      (lam : ZMod n) ^ 2 *
        ((w.1 : ZMod n) * (r ^ 2 * (w.1 : ZMod n) - r * (w.2.1 : ZMod n) + (w.2.2.1 : ZMod n))) := by
    ring
  rw [hscale] at hsq
  rcases hsq with ⟨z, hz⟩
  rcases hunit with ⟨u, hu⟩
  apply hnsq
  refine ⟨u.inv * z, ?_⟩
  have hu_mul : u.inv * (lam : ZMod n) = 1 := by rw [← hu]; exact u.inv_mul
  calc (w.1 : ZMod n) * (r ^ 2 * (w.1 : ZMod n) - r * (w.2.1 : ZMod n) + (w.2.2.1 : ZMod n))
      = (u.inv * (lam : ZMod n)) ^ 2 *
          ((w.1 : ZMod n) * (r ^ 2 * (w.1 : ZMod n) - r * (w.2.1 : ZMod n) + (w.2.2.1 : ZMod n))) := by
        rw [hu_mul]; ring
    _ = u.inv ^ 2 * ((lam : ZMod n) ^ 2 *
          ((w.1 : ZMod n) * (r ^ 2 * (w.1 : ZMod n) - r * (w.2.1 : ZMod n) + (w.2.2.1 : ZMod n)))) := by
        ring
    _ = u.inv ^ 2 * (z * z) := by rw [hz]
    _ = (u.inv * z) * (u.inv * z) := by ring

end AbcResearch.KummerSixteenTropesChebyshevNormAndExplicitTwoDescent
