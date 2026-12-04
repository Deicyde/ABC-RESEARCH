import Mathlib
import AbcResearch.Geometry.CommutingHeckeAlgebraBlowupAndGenusTwoReduction
import AbcResearch.Geometry.OrderStatisticTwoPrimeCollapseAndGenusTwoRealMultiplication

/-!
# 모듈 97: 종수-2 CM 초타원 곡선 $C_{5, d}$의 정규화 Kummer 곡면, 차수-4 배가 사상,
# 유효 Nullstellensatz, 및 비틀림-불변($d$-독립) 표준 높이 $\hat{h}_{5, d}$

모듈 91에서 단일 종수-2 가족 $C_{5, d} : u^2 + 4 d t^5 = 1$ 위의 유효 Mordell 상계가 전체 `AbcConjecture`를
함의함을 증명했고, 모듈 96에서 $C_{5, d}$의 실곱셈 $\mathbb{Z}[\frac{1+\sqrt{5}}{2}]$와 황금비 Lucas 높이 법칙을
형식화하였다. 본 모듈 97에서는 이 종수-2 야코비안 $J(C_{5, d})$의 **명시적 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d} \subset \mathbb{P}^3$**,
**정수 계수 차수-4 배가 사상 $\widetilde{\delta}_d$**, **차수-8 유효 Nullstellensatz**, 그리고 놀랍게도
**비틀림 매개변수 $d$에 전혀 의존하지 않는(ZERO $\log d$ 오차!) 전역 표준 높이 $\hat{h}_{5, d}$**를
100% `sorry`-없이 형식화한다.

## 핵심 수학적 발견 및 결과

1. **정규화 Kummer 4차 곡면 & 정수 계수 차수-4 배가 사상** (`kummerDouble_preserves_surface`, `kummer_embeddings_and_fiveTorsion_cycle`):
   $w_4 = \kappa_4 / (4 d)$ 정규화 하에 Kummer 곡면 방정식은 **$d$에 대해 선형**인 4차식
   $$\widetilde{K}_d(w_1, w_2, w_3, w_4) = d\bigl((w_2^2 - 4 w_1 w_3) w_4^2 + 2 w_2 w_3^2 w_4 + w_3^4\bigr)
     - w_1^3 w_4 + w_1 w_2 (w_2^2 - w_1 w_3) = 0$$
   가 되며, 배가 사상 $\widetilde{\delta}_d = (D_1, D_2, D_3, D_4)$는 모든 계수가 $[-4, 8]$ 안의 정수이고
   정확한 곡면 보존 항등식 $\widetilde{K}_d(\widetilde{\delta}_d(w)) = Q(d, w) \cdot \widetilde{K}_d(w)$를 만족한다.
   또한 곡선 매장 $w(P) = (0, 1, t_0, -t_0^2)$와 실곱셈 매장 $w(\phi(P)) = (1, \phi t_0, t_0^2, (\phi - 1) t_0^3)$는
   **$d$와 무관**하게 $\widetilde{\mathcal{K}}_{5, d}$ 위에 놓이며, 5-비틀림 점 $O = (0:0:0:1)$, $\pm T_1 = (0:1:0:0)$,
   $\pm T_2 = (1:0:0:0)$은 정확한 2-순환 $O \mapsto O,\ \pm T_1 \leftrightarrow \pm T_2$를 이룬다.

2. **차수-8 유효 Nullstellensatz & 기저점 부재** (`kummerDouble_effective_nullstellensatz_625`, `kummerDouble_basepoint_free`):
   임의의 가환환 $R$ 위에서 4개의 정확한 차수-8 항등식
   $$625 w_1^8,\quad 625 d w_2^8,\quad 1250 d^3 w_3^8,\quad 625 d^5 w_4^8 \;\in\; (D_1, D_2, D_3, D_4, \widetilde{K}_d)$$
   이 성립하여, $10 d \ne 0$인 정역 위에서 $\widetilde{\delta}_d : \widetilde{\mathcal{K}}_{5, d} \to \widetilde{\mathcal{K}}_{5, d}$가
   완전히 기저점 없는 사상임을 증명한다.

3. **$d$-독립 비틀림-불변 아델 높이 $h^{\mathrm{tw}}_d$와 전역 Flynn–Smart–Stoll 상계**
   (`kummerTwistHeight_duplication_universal_bounds`, `kummerCanonicalHeight_spec`):
   가중 동차성 $\mathrm{wt}(w_1, w_2, w_3, w_4, d) = (0, 1, 2, 3, -5)$을 무한소와 모든 유한 소수 $p$에 동시에 적용한
   **비틀림-불변 아델 높이** $h^{\mathrm{tw}}_d(w)$를 정의하면, 곱 공식으로 $\frac{1}{5} \log d$가 **정확히 상쇄**되어
   모든 $d \ge 1$과 $\widetilde{\mathcal{K}}_{5, d}(\mathbb{Z}) \setminus \{0\}$에 대해 **$d$와 완전히 무관한** 절대 상계
   $$-\log 53346 \;\le\; h^{\mathrm{tw}}_d(\widetilde{\delta}_d(w)) - 4 h^{\mathrm{tw}}_d(w) \;\le\; \log 33$$
   이 성립한다! 이로써 Tate 극한 $\hat{h}_{5, d}(w) = \lim_{n \to \infty} 4^{-n} h^{\mathrm{tw}}_d(\widetilde{\delta}_d^{[n]}(w))$가
   절대 상수 오차
   $$-\frac{\log 53346}{3} \;\le\; \hat{h}_{5, d}(w) - h^{\mathrm{tw}}_d(w) \;\le\; \frac{\log 33}{3}$$
   이내에서 존재하며, 이차성 $\hat{h}_{5, d}(\widetilde{\delta}_d(w)) = 4 \hat{h}_{5, d}(w)$, 척도 불변성, 비음성,
   5-비틀림 소멸성을 모두 만족한다.

4. **곡선점의 절대 상수 샌드위치 & 표준 Kummer 높이로부터 전체 `AbcConjecture`로의 직접 환원**
   (`curveKummerPoint_twistHeight_exact_and_sandwich`, `genusTwo_canonicalKummerHeight_implies_abc`,
   `abc_implies_genusTwo_canonicalKummerHeight`, `unconditional_genusTwo_canonicalKummerHeight_two_prime_polylog`):
   임의의 5제곱-인수-자유 $d \ge 1$과 모든 유리점 $(u, t) \in C_{5, d}(\mathbb{Q})$ ($t > 0$)에 대해:
   $$\frac{4}{5} \log(u.\mathrm{den}) - \frac{\log 53346}{3}
     \;\le\; \hat{h}_{5, d}(w_{\mathbb{Z}}(P))
     \;\le\; \frac{4}{5} \log(u.\mathrm{den}) + \frac{4}{5} \log 2 + \frac{\log 33}{3},$$
   따라서 $\hat{h}_{5, d}(w_{\mathbb{Z}}(P)) \le (\frac{4}{5} + \varepsilon)\log(\operatorname{rad}(2 d)) + C_\varepsilon$가
   **전체 `AbcConjecture`를 직접 함의**한다! 또한 모듈 96의 2-소수 순수 다항-로그 유효 Mordell을
   $\hat{h}_{5, d}$의 무조건적 순수 다항-로그 상계로 직접 이식한다.
-/

namespace AbcResearch.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight

open AbcResearch

/-! ## 제1부: 정규화 Kummer 4차 곡면 $\widetilde{\mathcal{K}}_{5, d}$와 정수 계수 차수-4 배가 사상 $\widetilde{\delta}_d$ -/

/-- $C_{5, d} : u^2 + 4 d t^5 = 1$의 정규화 Kummer 4차 곡면 방정식 ($d$에 대해 선형!). -/
def kummerQuartic {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  d * ((w₂ ^ 2 - 4 * w₁ * w₃) * w₄ ^ 2 + 2 * w₂ * w₃ ^ 2 * w₄ + w₃ ^ 4)
    - w₁ ^ 3 * w₄ + w₁ * w₂ * (w₂ ^ 2 - w₁ * w₃)

/-- 정규화 Kummer 배가 사상의 제1성분 $D_1(d, w)$ (차수 4, 가중치 $-1$). -/
def kummerDouble1 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  d * ((w₂ ^ 2 - 2 * w₁ * w₃) ^ 2 + 8 * w₁ ^ 2 * w₂ * w₄)
    + 4 * d ^ 2 * w₄ * (2 * w₃ ^ 3 + w₂ * w₃ * w₄ + w₁ * w₄ ^ 2)

/-- 정규화 Kummer 배가 사상의 제2성분 $D_2(d, w)$ (차수 4, 가중치 $0$). -/
def kummerDouble2 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -w₁ ^ 4
    + d * (4 * w₁ ^ 2 * w₃ * w₄ - 2 * w₁ * w₂ ^ 2 * w₄ + 2 * w₂ ^ 3 * w₃ + 8 * w₁ * w₂ * w₃ ^ 2)
    + 4 * d ^ 2 * w₄ ^ 2 * (w₂ * w₄ - w₃ ^ 2)

/-- 정규화 Kummer 배가 사상의 제3성분 $D_3(d, w)$ (차수 4, 가중치 $1$). -/
def kummerDouble3 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  2 * w₁ ^ 3 * w₂
    + d * (3 * w₂ ^ 2 * w₃ ^ 2 - 4 * w₁ * w₃ ^ 3 + 2 * w₂ ^ 3 * w₄
           + 6 * w₁ * w₂ * w₃ * w₄ - 3 * w₁ ^ 2 * w₄ ^ 2)
    + 4 * d ^ 2 * w₃ * w₄ ^ 3

/-- 정규화 Kummer 배가 사상의 제4성분 $D_4(d, w)$ (차수 4, 가중치 $2$). -/
def kummerDouble4 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  w₁ ^ 2 * (w₂ ^ 2 + 2 * w₁ * w₃)
    + d * (2 * w₂ * w₃ ^ 3 - 4 * w₂ ^ 2 * w₃ * w₄ - 2 * w₁ * w₃ ^ 2 * w₄ - 2 * w₁ * w₂ * w₄ ^ 2)
    + d ^ 2 * w₄ ^ 4

/-- 정규화 Kummer 곡면 위의 차수-4 배가 사상 $\widetilde{\delta}_d : R^4 \to R^4$. -/
def kummerDouble {R : Type*} [CommRing R] (d : R) (w : R × R × R × R) : R × R × R × R :=
  (kummerDouble1 d w.1 w.2.1 w.2.2.1 w.2.2.2,
   kummerDouble2 d w.1 w.2.1 w.2.2.1 w.2.2.2,
   kummerDouble3 d w.1 w.2.1 w.2.2.1 w.2.2.2,
   kummerDouble4 d w.1 w.2.1 w.2.2.1 w.2.2.2)

/-- 4-튜플 스칼라 곱. -/
def kummerScale {R : Type*} [Mul R] (c : R) (w : R × R × R × R) : R × R × R × R :=
  (c * w.1, c * w.2.1, c * w.2.2.1, c * w.2.2.2)

/-- Kummer 곡면 방정식 평가 단축 표기. -/
def kummerQuarticPt {R : Type*} [CommRing R] (d : R) (w : R × R × R × R) : R :=
  kummerQuartic d w.1 w.2.1 w.2.2.1 w.2.2.2

lemma kummerQuartic_homog {R : Type*} [CommRing R] (d c : R) (w : R × R × R × R) :
    kummerQuarticPt d (kummerScale c w) = c ^ 4 * kummerQuarticPt d w := by
  simp only [kummerQuarticPt, kummerScale, kummerQuartic]
  ring

lemma kummerDouble_homog {R : Type*} [CommRing R] (d c : R) (w : R × R × R × R) :
    kummerDouble d (kummerScale c w) = kummerScale (c ^ 4) (kummerDouble d w) := by
  simp only [kummerDouble, kummerScale, kummerDouble1, kummerDouble2, kummerDouble3, kummerDouble4,
    Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- 정확한 곡면 보존 몫 다항식 $Q(d, w) = \sum_{m=1}^8 d^m Q_m(w)$의 $d^m$-계수 블록들. -/
private def kq1 {R : Type*} [CommRing R] (w₁ w₂ _w₃ _w₄ : R) : R :=
  8 * w₁ ^ 11 * w₂

private def kq2 {R : Type*} [CommRing R] (w₁ w₂ w₃ w₄ : R) : R :=
  (-6 * w₁ ^ 6 * w₂ ^ 6 - 4 * w₁ ^ 7 * w₂ ^ 4 * w₃ + 244 * w₁ ^ 8 * w₂ ^ 2 * w₃ ^ 2) +
    (-8 * w₁ ^ 8 * w₂ ^ 3 * w₄ - 168 * w₁ ^ 9 * w₂ * w₃ * w₄ + 4 * w₁ ^ 10 * w₄ ^ 2)

private def kq3 {R : Type*} [CommRing R] (w₁ w₂ w₃ w₄ : R) : R :=
  ((-w₁ * w₂ ^ 11 + 5 * w₁ ^ 2 * w₂ ^ 9 * w₃ - 32 * w₁ ^ 3 * w₂ ^ 7 * w₃ ^ 2 - 27 * w₁ ^ 3 * w₂ ^ 8 * w₄) +
    (44 * w₁ ^ 4 * w₂ ^ 5 * w₃ ^ 3 + 96 * w₁ ^ 4 * w₂ ^ 6 * w₃ * w₄ + 928 * w₁ ^ 5 * w₂ ^ 3 * w₃ ^ 4 +
      244 * w₁ ^ 5 * w₂ ^ 4 * w₃ ^ 2 * w₄)) +
  ((-92 * w₁ ^ 5 * w₂ ^ 5 * w₄ ^ 2 + 1088 * w₁ ^ 6 * w₂ * w₃ ^ 5 - 320 * w₁ ^ 6 * w₂ ^ 2 * w₃ ^ 3 * w₄ +
      440 * w₁ ^ 6 * w₂ ^ 3 * w₃ * w₄ ^ 2) +
    (-64 * w₁ ^ 7 * w₃ ^ 4 * w₄ + 992 * w₁ ^ 7 * w₂ * w₃ ^ 2 * w₄ ^ 2 - 152 * w₁ ^ 7 * w₂ ^ 2 * w₄ ^ 3 -
      32 * w₁ ^ 8 * w₃ * w₄ ^ 3))

private def kq4 {R : Type*} [CommRing R] (w₁ w₂ w₃ w₄ : R) : R :=
  (((121 * w₂ ^ 8 * w₃ ^ 4 - 58 * w₂ ^ 9 * w₃ ^ 2 * w₄) +
      (7 * w₂ ^ 10 * w₄ ^ 2 + 48 * w₁ * w₂ ^ 6 * w₃ ^ 5 + 88 * w₁ * w₂ ^ 7 * w₃ ^ 3 * w₄)) +
    ((76 * w₁ * w₂ ^ 8 * w₃ * w₄ ^ 2 + 32 * w₁ ^ 2 * w₂ ^ 4 * w₃ ^ 6 + 1872 * w₁ ^ 2 * w₂ ^ 5 * w₃ ^ 4 * w₄) +
      (-428 * w₁ ^ 2 * w₂ ^ 6 * w₃ ^ 2 * w₄ ^ 2 + 192 * w₁ ^ 2 * w₂ ^ 7 * w₄ ^ 3 +
        2816 * w₁ ^ 3 * w₂ ^ 3 * w₃ ^ 5 * w₄))) +
  (((-80 * w₁ ^ 3 * w₂ ^ 4 * w₃ ^ 3 * w₄ ^ 2 + 1160 * w₁ ^ 3 * w₂ ^ 5 * w₃ * w₄ ^ 3 + 256 * w₁ ^ 4 * w₃ ^ 8) +
      (-512 * w₁ ^ 4 * w₂ * w₃ ^ 6 * w₄ + 800 * w₁ ^ 4 * w₂ ^ 2 * w₃ ^ 4 * w₄ ^ 2 +
        480 * w₁ ^ 4 * w₂ ^ 3 * w₃ ^ 2 * w₄ ^ 3)) +
    ((540 * w₁ ^ 4 * w₂ ^ 4 * w₄ ^ 4 + 256 * w₁ ^ 5 * w₃ ^ 5 * w₄ ^ 2 - 320 * w₁ ^ 5 * w₂ * w₃ ^ 3 * w₄ ^ 3) +
      (1312 * w₁ ^ 5 * w₂ ^ 2 * w₃ * w₄ ^ 4 + 32 * w₁ ^ 6 * w₃ ^ 2 * w₄ ^ 4 + 272 * w₁ ^ 6 * w₂ * w₄ ^ 5)))

private def kq5 {R : Type*} [CommRing R] (w₁ w₂ w₃ w₄ : R) : R :=
  (((-384 * w₂ ^ 4 * w₃ ^ 7 * w₄ + 880 * w₂ ^ 5 * w₃ ^ 5 * w₄ ^ 2) +
      (-576 * w₂ ^ 6 * w₃ ^ 3 * w₄ ^ 3 + 84 * w₂ ^ 7 * w₃ * w₄ ^ 4 + 512 * w₁ * w₂ ^ 2 * w₃ ^ 8 * w₄)) +
    ((-2176 * w₁ * w₂ ^ 3 * w₃ ^ 6 * w₄ ^ 2 - 1520 * w₁ * w₂ ^ 4 * w₃ ^ 4 * w₄ ^ 3) +
      (624 * w₁ * w₂ ^ 5 * w₃ ^ 2 * w₄ ^ 4 - 308 * w₁ * w₂ ^ 6 * w₄ ^ 5 - 768 * w₁ ^ 2 * w₂ * w₃ ^ 7 * w₄ ^ 2))) +
  (((-2816 * w₁ ^ 2 * w₂ ^ 2 * w₃ ^ 5 * w₄ ^ 3 - 3360 * w₁ ^ 2 * w₂ ^ 3 * w₃ ^ 3 * w₄ ^ 4) +
      (-1352 * w₁ ^ 2 * w₂ ^ 4 * w₃ * w₄ ^ 5 + 256 * w₁ ^ 3 * w₃ ^ 6 * w₄ ^ 3 -
        1280 * w₁ ^ 3 * w₂ * w₃ ^ 4 * w₄ ^ 4)) +
    ((-2592 * w₁ ^ 3 * w₂ ^ 2 * w₃ ^ 2 * w₄ ^ 5 - 768 * w₁ ^ 3 * w₂ ^ 3 * w₄ ^ 6) +
      (128 * w₁ ^ 4 * w₃ ^ 3 * w₄ ^ 5 - 752 * w₁ ^ 4 * w₂ * w₃ * w₄ ^ 6 - 16 * w₁ ^ 5 * w₄ ^ 7)))

private def kq6 {R : Type*} [CommRing R] (w₁ w₂ w₃ w₄ : R) : R :=
  ((-1024 * w₂ * w₃ ^ 8 * w₄ ^ 3 + 2880 * w₂ ^ 2 * w₃ ^ 6 * w₄ ^ 4 - 1024 * w₂ ^ 3 * w₃ ^ 4 * w₄ ^ 5) +
    (216 * w₂ ^ 4 * w₃ ^ 2 * w₄ ^ 6 + 88 * w₂ ^ 5 * w₄ ^ 7 + 1408 * w₁ * w₂ * w₃ ^ 5 * w₄ ^ 5)) +
  ((1856 * w₁ * w₂ ^ 2 * w₃ ^ 3 * w₄ ^ 6 + 32 * w₁ * w₂ ^ 3 * w₃ * w₄ ^ 7 + 192 * w₁ ^ 2 * w₃ ^ 4 * w₄ ^ 6) +
    (1280 * w₁ ^ 2 * w₂ * w₃ ^ 2 * w₄ ^ 7 - 32 * w₁ ^ 2 * w₂ ^ 2 * w₄ ^ 8 + 64 * w₁ ^ 3 * w₃ * w₄ ^ 8))

private def kq7 {R : Type*} [CommRing R] (w₁ w₂ w₃ w₄ : R) : R :=
  -192 * w₂ * w₃ ^ 3 * w₄ ^ 8 + 224 * w₂ ^ 2 * w₃ * w₄ ^ 9 +
    64 * w₁ * w₃ ^ 2 * w₄ ^ 9 + 128 * w₁ * w₂ * w₄ ^ 10

private def kq8 {R : Type*} [CommRing R] (_w₁ _w₂ _w₃ w₄ : R) : R :=
  16 * w₄ ^ 12

private def kummerDoubleQuot {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  (d * kq1 w₁ w₂ w₃ w₄ + d ^ 2 * kq2 w₁ w₂ w₃ w₄ + d ^ 3 * kq3 w₁ w₂ w₃ w₄ + d ^ 4 * kq4 w₁ w₂ w₃ w₄) +
    (d ^ 5 * kq5 w₁ w₂ w₃ w₄ + d ^ 6 * kq6 w₁ w₂ w₃ w₄ + d ^ 7 * kq7 w₁ w₂ w₃ w₄ + d ^ 8 * kq8 w₁ w₂ w₃ w₄)

/-- **정리 97.1 (`kummerDouble_preserves_surface` — Kummer 곡면 보존 항등식)**:
임의의 가환환 $R$ 위에서 차수-4 배가 사상 $\widetilde{\delta}_d$는 정규화 Kummer 4차 곡면 $\widetilde{\mathcal{K}}_{5, d}$를
자기 자신으로 정확히 사상한다:
$$\widetilde{K}_d\bigl(\widetilde{\delta}_d(w)\bigr) = Q(d, w) \cdot \widetilde{K}_d(w).$$ -/
theorem kummerDouble_preserves_surface {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) :
    kummerQuartic d
      (kummerDouble1 d w₁ w₂ w₃ w₄)
      (kummerDouble2 d w₁ w₂ w₃ w₄)
      (kummerDouble3 d w₁ w₂ w₃ w₄)
      (kummerDouble4 d w₁ w₂ w₃ w₄) =
    kummerDoubleQuot d w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄ := by
  -- Split by powers of `d` (`d^0` through `d^9`) for fast, memory-light ring verification!
  set a1 : R := (w₂ ^ 2 - 2 * w₁ * w₃) ^ 2 + 8 * w₁ ^ 2 * w₂ * w₄
  set b1 : R := 4 * w₄ * (2 * w₃ ^ 3 + w₂ * w₃ * w₄ + w₁ * w₄ ^ 2)
  set c2 : R := -w₁ ^ 4
  set a2 : R := 4 * w₁ ^ 2 * w₃ * w₄ - 2 * w₁ * w₂ ^ 2 * w₄ + 2 * w₂ ^ 3 * w₃ + 8 * w₁ * w₂ * w₃ ^ 2
  set b2 : R := 4 * w₄ ^ 2 * (w₂ * w₄ - w₃ ^ 2)
  set c3 : R := 2 * w₁ ^ 3 * w₂
  set a3 : R := 3 * w₂ ^ 2 * w₃ ^ 2 - 4 * w₁ * w₃ ^ 3 + 2 * w₂ ^ 3 * w₄ +
    6 * w₁ * w₂ * w₃ * w₄ - 3 * w₁ ^ 2 * w₄ ^ 2
  set b3 : R := 4 * w₃ * w₄ ^ 3
  set c4 : R := w₁ ^ 2 * (w₂ ^ 2 + 2 * w₁ * w₃)
  set a4 : R := 2 * w₂ * w₃ ^ 3 - 4 * w₂ ^ 2 * w₃ * w₄ - 2 * w₁ * w₃ ^ 2 * w₄ - 2 * w₁ * w₂ * w₄ ^ 2
  set b4 : R := w₄ ^ 4
  set K0 : R := -w₁ ^ 3 * w₄ + w₁ * w₂ * (w₂ ^ 2 - w₁ * w₃)
  set K1 : R := (w₂ ^ 2 - 4 * w₁ * w₃) * w₄ ^ 2 + 2 * w₂ * w₃ ^ 2 * w₄ + w₃ ^ 4
  have hD1 : kummerDouble1 d w₁ w₂ w₃ w₄ = d * a1 + d ^ 2 * b1 := by
    simp only [kummerDouble1, a1, b1]; ring
  have hD2 : kummerDouble2 d w₁ w₂ w₃ w₄ = c2 + d * a2 + d ^ 2 * b2 := by
    simp only [kummerDouble2, c2, a2, b2]; ring
  have hD3 : kummerDouble3 d w₁ w₂ w₃ w₄ = c3 + d * a3 + d ^ 2 * b3 := by
    simp only [kummerDouble3, c3, a3, b3]; ring
  have hD4 : kummerDouble4 d w₁ w₂ w₃ w₄ = c4 + d * a4 + d ^ 2 * b4 := by
    simp only [kummerDouble4, c4, a4, b4]
  have hK : kummerQuartic d w₁ w₂ w₃ w₄ = K0 + d * K1 := by
    simp only [kummerQuartic, K0, K1]; ring
  -- Expand LHS in powers of `d` symbolically using `a1..b4`!
  have hLHS : kummerQuartic d (d * a1 + d ^ 2 * b1) (c2 + d * a2 + d ^ 2 * b2)
      (c3 + d * a3 + d ^ 2 * b3) (c4 + d * a4 + d ^ 2 * b4) =
      (d * (c2 ^ 2 * c4 ^ 2 + 2 * c2 * c3 ^ 2 * c4 + c3 ^ 4 + a1 * c2 ^ 3) +
       d ^ 2 * (2 * c2 * a2 * c4 ^ 2 + 2 * c2 ^ 2 * c4 * a4 - 4 * a1 * c3 * c4 ^ 2 +
         2 * a2 * c3 ^ 2 * c4 + 4 * c2 * c3 * a3 * c4 + 2 * c2 * c3 ^ 2 * a4 + 4 * c3 ^ 3 * a3 +
         b1 * c2 ^ 3 + 3 * a1 * c2 ^ 2 * a2 - a1 ^ 2 * c2 * c3) +
       d ^ 3 * ((a2 ^ 2 + 2 * c2 * b2) * c4 ^ 2 + 4 * c2 * a2 * c4 * a4 + c2 ^ 2 * (a4 ^ 2 + 2 * c4 * b4) -
         4 * (b1 * c3 + a1 * a3) * c4 ^ 2 - 8 * a1 * c3 * c4 * a4 +
         2 * b2 * c3 ^ 2 * c4 + 4 * a2 * c3 * a3 * c4 + 2 * a2 * c3 ^ 2 * a4 +
         2 * c2 * (a3 ^ 2 + 2 * c3 * b3) * c4 + 4 * c2 * c3 * a3 * a4 + 2 * c2 * c3 ^ 2 * b4 +
         6 * c3 ^ 2 * a3 ^ 2 + 4 * c3 ^ 3 * b3 - a1 ^ 3 * c4 +
         3 * b1 * c2 ^ 2 * a2 + 3 * a1 * c2 * (a2 ^ 2 + c2 * b2) -
         a1 ^ 2 * (a2 * c3 + c2 * a3) - 2 * a1 * b1 * c2 * c3) +
       d ^ 4 * (2 * a2 * b2 * c4 ^ 2 + 2 * (a2 ^ 2 + 2 * c2 * b2) * c4 * a4 +
         2 * c2 * a2 * (a4 ^ 2 + 2 * c4 * b4) + 2 * c2 ^ 2 * a4 * b4 -
         4 * (b1 * a3 + a1 * b3) * c4 ^ 2 - 8 * (b1 * c3 + a1 * a3) * c4 * a4 -
         4 * a1 * c3 * (a4 ^ 2 + 2 * c4 * b4) +
         4 * b2 * c3 * a3 * c4 + 2 * b2 * c3 ^ 2 * a4 + 2 * a2 * (a3 ^ 2 + 2 * c3 * b3) * c4 +
         4 * a2 * c3 * a3 * a4 + 2 * a2 * c3 ^ 2 * b4 + 4 * c2 * a3 * b3 * c4 +
         2 * c2 * (a3 ^ 2 + 2 * c3 * b3) * a4 + 4 * c2 * c3 * a3 * b4 +
         4 * c3 * a3 ^ 3 + 12 * c3 ^ 2 * a3 * b3 - a1 ^ 3 * a4 - 3 * a1 ^ 2 * b1 * c4 +
         3 * b1 * c2 * (a2 ^ 2 + c2 * b2) + a1 * (a2 ^ 3 + 6 * c2 * a2 * b2) -
         a1 ^ 2 * (b2 * c3 + a2 * a3 + c2 * b3) - 2 * a1 * b1 * (a2 * c3 + c2 * a3) - b1 ^ 2 * c2 * c3) +
       d ^ 5 * (b2 ^ 2 * c4 ^ 2 + 4 * a2 * b2 * c4 * a4 + (a2 ^ 2 + 2 * c2 * b2) * (a4 ^ 2 + 2 * c4 * b4) +
         4 * c2 * a2 * a4 * b4 + c2 ^ 2 * b4 ^ 2 -
         4 * b1 * b3 * c4 ^ 2 - 8 * (b1 * a3 + a1 * b3) * c4 * a4 -
         4 * (b1 * c3 + a1 * a3) * (a4 ^ 2 + 2 * c4 * b4) - 8 * a1 * c3 * a4 * b4 +
         2 * b2 * (a3 ^ 2 + 2 * c3 * b3) * c4 + 4 * b2 * c3 * a3 * a4 + 2 * b2 * c3 ^ 2 * b4 +
         4 * a2 * a3 * b3 * c4 + 2 * a2 * (a3 ^ 2 + 2 * c3 * b3) * a4 + 4 * a2 * c3 * a3 * b4 +
         2 * c2 * b3 ^ 2 * c4 + 4 * c2 * a3 * b3 * a4 + 2 * c2 * (a3 ^ 2 + 2 * c3 * b3) * b4 +
         a3 ^ 4 + 12 * c3 * a3 ^ 2 * b3 + 6 * c3 ^ 2 * b3 ^ 2 -
         a1 ^ 3 * b4 - 3 * a1 ^ 2 * b1 * a4 - 3 * a1 * b1 ^ 2 * c4 +
         b1 * (a2 ^ 3 + 6 * c2 * a2 * b2) + 3 * a1 * (a2 ^ 2 * b2 + c2 * b2 ^ 2) -
         a1 ^ 2 * (b2 * a3 + a2 * b3) - 2 * a1 * b1 * (b2 * c3 + a2 * a3 + c2 * b3) -
         b1 ^ 2 * (a2 * c3 + c2 * a3))) +
      (d ^ 6 * (2 * b2 ^ 2 * c4 * a4 + 2 * a2 * b2 * (a4 ^ 2 + 2 * c4 * b4) +
         2 * (a2 ^ 2 + 2 * c2 * b2) * a4 * b4 + 2 * c2 * a2 * b4 ^ 2 -
         8 * b1 * b3 * c4 * a4 - 4 * (b1 * a3 + a1 * b3) * (a4 ^ 2 + 2 * c4 * b4) -
         8 * (b1 * c3 + a1 * a3) * a4 * b4 - 4 * a1 * c3 * b4 ^ 2 +
         4 * b2 * a3 * b3 * c4 + 2 * b2 * (a3 ^ 2 + 2 * c3 * b3) * a4 + 4 * b2 * c3 * a3 * b4 +
         2 * a2 * b3 ^ 2 * c4 + 4 * a2 * a3 * b3 * a4 + 2 * a2 * (a3 ^ 2 + 2 * c3 * b3) * b4 +
         2 * c2 * b3 ^ 2 * a4 + 4 * c2 * a3 * b3 * b4 +
         4 * a3 ^ 3 * b3 + 12 * c3 * a3 * b3 ^ 2 -
         3 * a1 ^ 2 * b1 * b4 - 3 * a1 * b1 ^ 2 * a4 - b1 ^ 3 * c4 +
         3 * b1 * (a2 ^ 2 * b2 + c2 * b2 ^ 2) + 3 * a1 * a2 * b2 ^ 2 -
         a1 ^ 2 * b2 * b3 - 2 * a1 * b1 * (b2 * a3 + a2 * b3) - b1 ^ 2 * (b2 * c3 + a2 * a3 + c2 * b3)) +
       d ^ 7 * (b2 ^ 2 * (a4 ^ 2 + 2 * c4 * b4) + 4 * a2 * b2 * a4 * b4 + (a2 ^ 2 + 2 * c2 * b2) * b4 ^ 2 -
         4 * b1 * b3 * (a4 ^ 2 + 2 * c4 * b4) - 8 * (b1 * a3 + a1 * b3) * a4 * b4 -
         4 * (b1 * c3 + a1 * a3) * b4 ^ 2 +
         2 * b2 * b3 ^ 2 * c4 + 4 * b2 * a3 * b3 * a4 + 2 * b2 * (a3 ^ 2 + 2 * c3 * b3) * b4 +
         2 * a2 * b3 ^ 2 * a4 + 4 * a2 * a3 * b3 * b4 + 2 * c2 * b3 ^ 2 * b4 +
         6 * a3 ^ 2 * b3 ^ 2 + 4 * c3 * b3 ^ 3 -
         3 * a1 * b1 ^ 2 * b4 - b1 ^ 3 * a4 +
         3 * b1 * a2 * b2 ^ 2 + a1 * b2 ^ 3 -
         2 * a1 * b1 * b2 * b3 - b1 ^ 2 * (b2 * a3 + a2 * b3)) +
       d ^ 8 * (2 * b2 ^ 2 * a4 * b4 + 2 * a2 * b2 * b4 ^ 2 -
         8 * b1 * b3 * a4 * b4 - 4 * (b1 * a3 + a1 * b3) * b4 ^ 2 +
         2 * b2 * b3 ^ 2 * a4 + 4 * b2 * a3 * b3 * b4 + 2 * a2 * b3 ^ 2 * b4 + 4 * a3 * b3 ^ 3 -
         b1 ^ 3 * b4 + b1 * b2 ^ 3 - b1 ^ 2 * b2 * b3) +
       d ^ 9 * (b2 ^ 2 * b4 ^ 2 - 4 * b1 * b3 * b4 ^ 2 + 2 * b2 * b3 ^ 2 * b4 + b3 ^ 4)) := by
    simp only [kummerQuartic]; ring
  have hRHS : kummerDoubleQuot d w₁ w₂ w₃ w₄ * (K0 + d * K1) =
      (d * (kq1 w₁ w₂ w₃ w₄ * K0) +
       d ^ 2 * (kq1 w₁ w₂ w₃ w₄ * K1 + kq2 w₁ w₂ w₃ w₄ * K0) +
       d ^ 3 * (kq2 w₁ w₂ w₃ w₄ * K1 + kq3 w₁ w₂ w₃ w₄ * K0) +
       d ^ 4 * (kq3 w₁ w₂ w₃ w₄ * K1 + kq4 w₁ w₂ w₃ w₄ * K0) +
       d ^ 5 * (kq4 w₁ w₂ w₃ w₄ * K1 + kq5 w₁ w₂ w₃ w₄ * K0)) +
      (d ^ 6 * (kq5 w₁ w₂ w₃ w₄ * K1 + kq6 w₁ w₂ w₃ w₄ * K0) +
       d ^ 7 * (kq6 w₁ w₂ w₃ w₄ * K1 + kq7 w₁ w₂ w₃ w₄ * K0) +
       d ^ 8 * (kq7 w₁ w₂ w₃ w₄ * K1 + kq8 w₁ w₂ w₃ w₄ * K0) +
       d ^ 9 * (kq8 w₁ w₂ w₃ w₄ * K1)) := by
    simp only [kummerDoubleQuot]; ring
  -- Verify each of the 9 `d`-coefficients individually!
  have hc1 : c2 ^ 2 * c4 ^ 2 + 2 * c2 * c3 ^ 2 * c4 + c3 ^ 4 + a1 * c2 ^ 3 =
      kq1 w₁ w₂ w₃ w₄ * K0 := by
    simp only [a1, c2, c3, c4, K0, kq1]; ring
  have hc2 : 2 * c2 * a2 * c4 ^ 2 + 2 * c2 ^ 2 * c4 * a4 - 4 * a1 * c3 * c4 ^ 2 +
      2 * a2 * c3 ^ 2 * c4 + 4 * c2 * c3 * a3 * c4 + 2 * c2 * c3 ^ 2 * a4 + 4 * c3 ^ 3 * a3 +
      b1 * c2 ^ 3 + 3 * a1 * c2 ^ 2 * a2 - a1 ^ 2 * c2 * c3 =
      kq1 w₁ w₂ w₃ w₄ * K1 + kq2 w₁ w₂ w₃ w₄ * K0 := by
    simp only [a1, b1, c2, a2, c3, a3, c4, a4, K0, K1, kq1, kq2]; ring
  have hc3 : (a2 ^ 2 + 2 * c2 * b2) * c4 ^ 2 + 4 * c2 * a2 * c4 * a4 + c2 ^ 2 * (a4 ^ 2 + 2 * c4 * b4) -
      4 * (b1 * c3 + a1 * a3) * c4 ^ 2 - 8 * a1 * c3 * c4 * a4 +
      2 * b2 * c3 ^ 2 * c4 + 4 * a2 * c3 * a3 * c4 + 2 * a2 * c3 ^ 2 * a4 +
      2 * c2 * (a3 ^ 2 + 2 * c3 * b3) * c4 + 4 * c2 * c3 * a3 * a4 + 2 * c2 * c3 ^ 2 * b4 +
      6 * c3 ^ 2 * a3 ^ 2 + 4 * c3 ^ 3 * b3 - a1 ^ 3 * c4 +
      3 * b1 * c2 ^ 2 * a2 + 3 * a1 * c2 * (a2 ^ 2 + c2 * b2) -
      a1 ^ 2 * (a2 * c3 + c2 * a3) - 2 * a1 * b1 * c2 * c3 =
      kq2 w₁ w₂ w₃ w₄ * K1 + kq3 w₁ w₂ w₃ w₄ * K0 := by
    simp only [a1, b1, c2, a2, b2, c3, a3, b3, c4, a4, b4, K0, K1, kq2, kq3]; ring
  have hc4 : 2 * a2 * b2 * c4 ^ 2 + 2 * (a2 ^ 2 + 2 * c2 * b2) * c4 * a4 +
      2 * c2 * a2 * (a4 ^ 2 + 2 * c4 * b4) + 2 * c2 ^ 2 * a4 * b4 -
      4 * (b1 * a3 + a1 * b3) * c4 ^ 2 - 8 * (b1 * c3 + a1 * a3) * c4 * a4 -
      4 * a1 * c3 * (a4 ^ 2 + 2 * c4 * b4) +
      4 * b2 * c3 * a3 * c4 + 2 * b2 * c3 ^ 2 * a4 + 2 * a2 * (a3 ^ 2 + 2 * c3 * b3) * c4 +
      4 * a2 * c3 * a3 * a4 + 2 * a2 * c3 ^ 2 * b4 + 4 * c2 * a3 * b3 * c4 +
      2 * c2 * (a3 ^ 2 + 2 * c3 * b3) * a4 + 4 * c2 * c3 * a3 * b4 +
      4 * c3 * a3 ^ 3 + 12 * c3 ^ 2 * a3 * b3 - a1 ^ 3 * a4 - 3 * a1 ^ 2 * b1 * c4 +
      3 * b1 * c2 * (a2 ^ 2 + c2 * b2) + a1 * (a2 ^ 3 + 6 * c2 * a2 * b2) -
      a1 ^ 2 * (b2 * c3 + a2 * a3 + c2 * b3) - 2 * a1 * b1 * (a2 * c3 + c2 * a3) - b1 ^ 2 * c2 * c3 =
      kq3 w₁ w₂ w₃ w₄ * K1 + kq4 w₁ w₂ w₃ w₄ * K0 := by
    simp only [a1, b1, c2, a2, b2, c3, a3, b3, c4, a4, b4, K0, K1, kq3, kq4]; ring
  have hc5 : b2 ^ 2 * c4 ^ 2 + 4 * a2 * b2 * c4 * a4 + (a2 ^ 2 + 2 * c2 * b2) * (a4 ^ 2 + 2 * c4 * b4) +
      4 * c2 * a2 * a4 * b4 + c2 ^ 2 * b4 ^ 2 -
      4 * b1 * b3 * c4 ^ 2 - 8 * (b1 * a3 + a1 * b3) * c4 * a4 -
      4 * (b1 * c3 + a1 * a3) * (a4 ^ 2 + 2 * c4 * b4) - 8 * a1 * c3 * a4 * b4 +
      2 * b2 * (a3 ^ 2 + 2 * c3 * b3) * c4 + 4 * b2 * c3 * a3 * a4 + 2 * b2 * c3 ^ 2 * b4 +
      4 * a2 * a3 * b3 * c4 + 2 * a2 * (a3 ^ 2 + 2 * c3 * b3) * a4 + 4 * a2 * c3 * a3 * b4 +
      2 * c2 * b3 ^ 2 * c4 + 4 * c2 * a3 * b3 * a4 + 2 * c2 * (a3 ^ 2 + 2 * c3 * b3) * b4 +
      a3 ^ 4 + 12 * c3 * a3 ^ 2 * b3 + 6 * c3 ^ 2 * b3 ^ 2 -
      a1 ^ 3 * b4 - 3 * a1 ^ 2 * b1 * a4 - 3 * a1 * b1 ^ 2 * c4 +
      b1 * (a2 ^ 3 + 6 * c2 * a2 * b2) + 3 * a1 * (a2 ^ 2 * b2 + c2 * b2 ^ 2) -
      a1 ^ 2 * (b2 * a3 + a2 * b3) - 2 * a1 * b1 * (b2 * c3 + a2 * a3 + c2 * b3) -
      b1 ^ 2 * (a2 * c3 + c2 * a3) =
      kq4 w₁ w₂ w₃ w₄ * K1 + kq5 w₁ w₂ w₃ w₄ * K0 := by
    simp only [a1, b1, c2, a2, b2, c3, a3, b3, c4, a4, b4, K0, K1, kq4, kq5]; ring
  have hc6 : 2 * b2 ^ 2 * c4 * a4 + 2 * a2 * b2 * (a4 ^ 2 + 2 * c4 * b4) +
      2 * (a2 ^ 2 + 2 * c2 * b2) * a4 * b4 + 2 * c2 * a2 * b4 ^ 2 -
      8 * b1 * b3 * c4 * a4 - 4 * (b1 * a3 + a1 * b3) * (a4 ^ 2 + 2 * c4 * b4) -
      8 * (b1 * c3 + a1 * a3) * a4 * b4 - 4 * a1 * c3 * b4 ^ 2 +
      4 * b2 * a3 * b3 * c4 + 2 * b2 * (a3 ^ 2 + 2 * c3 * b3) * a4 + 4 * b2 * c3 * a3 * b4 +
      2 * a2 * b3 ^ 2 * c4 + 4 * a2 * a3 * b3 * a4 + 2 * a2 * (a3 ^ 2 + 2 * c3 * b3) * b4 +
      2 * c2 * b3 ^ 2 * a4 + 4 * c2 * a3 * b3 * b4 +
      4 * a3 ^ 3 * b3 + 12 * c3 * a3 * b3 ^ 2 -
      3 * a1 ^ 2 * b1 * b4 - 3 * a1 * b1 ^ 2 * a4 - b1 ^ 3 * c4 +
      3 * b1 * (a2 ^ 2 * b2 + c2 * b2 ^ 2) + 3 * a1 * a2 * b2 ^ 2 -
      a1 ^ 2 * b2 * b3 - 2 * a1 * b1 * (b2 * a3 + a2 * b3) - b1 ^ 2 * (b2 * c3 + a2 * a3 + c2 * b3) =
      kq5 w₁ w₂ w₃ w₄ * K1 + kq6 w₁ w₂ w₃ w₄ * K0 := by
    simp only [a1, b1, c2, a2, b2, c3, a3, b3, c4, a4, b4, K0, K1, kq5, kq6]; ring
  have hc7 : b2 ^ 2 * (a4 ^ 2 + 2 * c4 * b4) + 4 * a2 * b2 * a4 * b4 + (a2 ^ 2 + 2 * c2 * b2) * b4 ^ 2 -
      4 * b1 * b3 * (a4 ^ 2 + 2 * c4 * b4) - 8 * (b1 * a3 + a1 * b3) * a4 * b4 -
      4 * (b1 * c3 + a1 * a3) * b4 ^ 2 +
      2 * b2 * b3 ^ 2 * c4 + 4 * b2 * a3 * b3 * a4 + 2 * b2 * (a3 ^ 2 + 2 * c3 * b3) * b4 +
      2 * a2 * b3 ^ 2 * a4 + 4 * a2 * a3 * b3 * b4 + 2 * c2 * b3 ^ 2 * b4 +
      6 * a3 ^ 2 * b3 ^ 2 + 4 * c3 * b3 ^ 3 -
      3 * a1 * b1 ^ 2 * b4 - b1 ^ 3 * a4 +
      3 * b1 * a2 * b2 ^ 2 + a1 * b2 ^ 3 -
      2 * a1 * b1 * b2 * b3 - b1 ^ 2 * (b2 * a3 + a2 * b3) =
      kq6 w₁ w₂ w₃ w₄ * K1 + kq7 w₁ w₂ w₃ w₄ * K0 := by
    simp only [a1, b1, c2, a2, b2, c3, a3, b3, c4, a4, b4, K0, K1, kq6, kq7]; ring
  have hc8 : 2 * b2 ^ 2 * a4 * b4 + 2 * a2 * b2 * b4 ^ 2 -
      8 * b1 * b3 * a4 * b4 - 4 * (b1 * a3 + a1 * b3) * b4 ^ 2 +
      2 * b2 * b3 ^ 2 * a4 + 4 * b2 * a3 * b3 * b4 + 2 * a2 * b3 ^ 2 * b4 + 4 * a3 * b3 ^ 3 -
      b1 ^ 3 * b4 + b1 * b2 ^ 3 - b1 ^ 2 * b2 * b3 =
      kq7 w₁ w₂ w₃ w₄ * K1 + kq8 w₁ w₂ w₃ w₄ * K0 := by
    simp only [a1, b1, a2, b2, a3, b3, a4, b4, K0, K1, kq7, kq8]; ring
  have hc9 : b2 ^ 2 * b4 ^ 2 - 4 * b1 * b3 * b4 ^ 2 + 2 * b2 * b3 ^ 2 * b4 + b3 ^ 4 =
      kq8 w₁ w₂ w₃ w₄ * K1 := by
    simp only [b1, b2, b3, b4, K1, kq8]; ring
  rw [hD1, hD2, hD3, hD4, hK, hLHS, hRHS, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]

lemma kummerDouble_preserves_zero {R : Type*} [CommRing R] {d : R} {w : R × R × R × R}
    (hw : kummerQuarticPt d w = 0) :
    kummerQuarticPt d (kummerDouble d w) = 0 := by
  simp only [kummerQuarticPt, kummerDouble] at hw ⊢
  rw [kummerDouble_preserves_surface, hw, mul_zero]

/-- **정리 97.2 (`kummer_embeddings_and_fiveTorsion_cycle` — 곡선/실곱셈 매장 및 5-비틀림 2-순환)**:
임의의 가환환 $R$ 위에서 다음이 성립한다:
1. 트로프 평면 $w_1 = 0$ 위에서 $\widetilde{K}_d(0, w_2, w_3, w_4) = d (w_2 w_4 + w_3^2)^2$로 완전제곱 분해된다.
2. 곡선 매장 $w(P) = (0, 1, t_0, -t_0^2)$는 모든 $d, t_0$에 대해 $\widetilde{\mathcal{K}}_{5, d}$ 위에 놓이고,
   $u_0^2 + 4 d t_0^5 = 1$일 때 배가 영상은
   $\widetilde{\delta}_d(0, 1, t_0, -t_0^2) = (d u_0^2,\ 2 d t_0 u_0^2,\ d t_0^2 u_0^2,\ d t_0^3 (6 + d t_0^5))$이다.
3. 실곱셈 $\phi^2 + \phi - 1 = 0$에 대한 매장 $w(\phi(P)) = (1, \phi t_0, t_0^2, (\phi - 1) t_0^3)$는
   **$d$와 무관하게** $\widetilde{\mathcal{K}}_{5, d}$ 위에 놓인다.
4. 5-비틀림 점 $O = (0, 0, 0, 1)$, $\pm T_1 = (0, 1, 0, 0)$, $\pm T_2 = (1, 0, 0, 0)$는 모두 $\widetilde{\mathcal{K}}_{5, d}$ 위의 점이며
   정확한 2-순환 $\widetilde{\delta}_d(O) = d^2 \cdot O$, $\widetilde{\delta}_d(T_1) = d \cdot T_2$, $\widetilde{\delta}_d(T_2) = (-1) \cdot T_1$을 이룬다! -/
theorem kummer_embeddings_and_fiveTorsion_cycle {R : Type*} [CommRing R] (d w₂ w₃ w₄ t₀ u₀ phi : R) :
    (kummerQuartic d 0 w₂ w₃ w₄ = d * (w₂ * w₄ + w₃ ^ 2) ^ 2) ∧
    (kummerQuartic d 0 1 t₀ (-(t₀ ^ 2)) = 0) ∧
    (u₀ ^ 2 + 4 * d * t₀ ^ 5 = 1 →
      kummerDouble d (0, 1, t₀, -(t₀ ^ 2)) =
        (d * u₀ ^ 2, 2 * d * t₀ * u₀ ^ 2, d * t₀ ^ 2 * u₀ ^ 2, d * t₀ ^ 3 * (6 + d * t₀ ^ 5))) ∧
    (phi ^ 2 + phi - 1 = 0 →
      kummerQuartic d 1 (phi * t₀) (t₀ ^ 2) ((phi - 1) * t₀ ^ 3) = 0) ∧
    (kummerQuartic d 0 0 0 1 = 0 ∧ kummerQuartic d 0 1 0 0 = 0 ∧ kummerQuartic d 1 0 0 0 = 0) ∧
    (kummerDouble d (0, 0, 0, 1) = kummerScale (d ^ 2) (0, 0, 0, 1) ∧
     kummerDouble d (0, 1, 0, 0) = kummerScale d (1, 0, 0, 0) ∧
     kummerDouble d (1, 0, 0, 0) = kummerScale (-1) (0, 1, 0, 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [kummerQuartic]; ring
  · simp only [kummerQuartic]; ring
  · intro hcurve
    have hu : u₀ ^ 2 = 1 - 4 * d * t₀ ^ 5 := eq_sub_of_add_eq hcurve
    simp only [kummerDouble, kummerDouble1, kummerDouble2, kummerDouble3, kummerDouble4,
      Prod.mk.injEq]
    rw [hu]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro hphi
    have hfac : kummerQuartic d 1 (phi * t₀) (t₀ ^ 2) ((phi - 1) * t₀ ^ 3) =
        (d * (phi ^ 2 - 3 * phi + 3) * t₀ ^ 8 + (phi - 1) * t₀ ^ 3) * (phi ^ 2 + phi - 1) := by
      simp only [kummerQuartic]; ring
    rw [hfac, hphi, mul_zero]
  · simp only [kummerQuartic]; exact ⟨by ring, by ring, by ring⟩
  · simp only [kummerDouble, kummerDouble1, kummerDouble2, kummerDouble3, kummerDouble4,
      kummerScale, Prod.mk.injEq]
    exact ⟨⟨by ring, by ring, by ring, by ring⟩,
           ⟨by ring, by ring, by ring, by ring⟩,
           ⟨by ring, by ring, by ring, by ring⟩⟩

/-! ## 제2부: 차수-8 유효 Nullstellensatz와 기저점 부재 -/

private def ns1_1 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -712 * d ^ 2 * w₃ * w₄ ^ 3 - 30 * d * w₂ ^ 2 * w₃ ^ 2 + 148 * d * w₂ ^ 3 * w₄ +
  520 * d * w₁ * w₃ ^ 3 + 84 * d * w₁ * w₂ * w₃ * w₄ + 166 * d * w₁ ^ 2 * w₄ ^ 2 - 140 * w₁ ^ 3 * w₂
private def ns1_2 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -588 * d ^ 2 * w₃ ^ 2 * w₄ ^ 2 - 84 * d ^ 2 * w₂ * w₄ ^ 3 + 126 * d * w₂ ^ 3 * w₃ -
  552 * d * w₁ * w₂ * w₃ ^ 2 + 354 * d * w₁ * w₂ ^ 2 * w₄ - 836 * d * w₁ ^ 2 * w₃ * w₄ - 625 * w₁ ^ 4
private def ns1_3 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  752 * d ^ 2 * w₃ ^ 3 * w₄ + 1048 * d ^ 2 * w₂ * w₃ * w₄ ^ 2 - 74 * d * w₂ ^ 4 +
  472 * d ^ 2 * w₁ * w₄ ^ 3 + 104 * d * w₁ * w₂ ^ 2 * w₃ + 648 * d * w₁ ^ 2 * w₃ ^ 2
private def ns1_4 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  256 * d ^ 2 * w₃ ^ 4 + 512 * d ^ 2 * w₂ * w₃ ^ 2 * w₄ + 256 * d ^ 2 * w₂ ^ 2 * w₄ ^ 2 +
  1280 * d ^ 2 * w₁ * w₃ * w₄ ^ 2 - 320 * d * w₁ * w₂ ^ 3 + 1856 * d * w₁ ^ 2 * w₂ * w₃ +
  832 * d * w₁ ^ 3 * w₄
private def ns1_K {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  80 * d ^ 3 * w₄ ^ 4 - 512 * d ^ 2 * w₂ * w₃ ^ 3 - 992 * d ^ 2 * w₂ ^ 2 * w₃ * w₄ -
  640 * d ^ 2 * w₁ * w₃ ^ 2 * w₄ - 2368 * d ^ 2 * w₁ * w₂ * w₄ ^ 2 + 608 * d * w₁ ^ 2 * w₂ ^ 2

private def ns2_1 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -168 * d * w₃ ^ 3 * w₄ - 708 * d * w₂ * w₃ * w₄ ^ 2 + 625 * w₂ ^ 4 + 252 * d * w₁ * w₄ ^ 3 +
  836 * w₁ * w₂ ^ 2 * w₃ + 588 * w₁ ^ 2 * w₃ ^ 2 - 552 * w₁ ^ 2 * w₂ * w₄
private def ns2_2 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -336 * d * w₃ ^ 4 - 2880 * d * w₂ * w₃ ^ 2 * w₄ - 864 * d * w₂ ^ 2 * w₄ ^ 2 +
  2016 * d * w₁ * w₃ * w₄ ^ 2 - 256 * w₁ * w₂ ^ 3 + 576 * w₁ ^ 2 * w₂ * w₃
private def ns2_3 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  816 * d ^ 2 * w₄ ^ 4 + 96 * d * w₂ * w₃ ^ 3 - 2080 * d * w₂ ^ 2 * w₃ * w₄ +
  1056 * d * w₁ * w₃ ^ 2 * w₄ - 1248 * d * w₁ * w₂ * w₄ ^ 2 - 128 * w₁ ^ 2 * w₂ ^ 2 + 288 * w₁ ^ 3 * w₃
private def ns2_4 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -3264 * d ^ 2 * w₃ * w₄ ^ 3 - 896 * d * w₂ ^ 2 * w₃ ^ 2 - 480 * d * w₂ ^ 3 * w₄ -
  768 * d * w₁ * w₃ ^ 3 - 3456 * d * w₁ * w₂ * w₃ * w₄ + 1440 * d * w₁ ^ 2 * w₄ ^ 2
private def ns2_K {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  2304 * d ^ 2 * w₂ * w₄ ^ 3 + 2176 * d * w₂ ^ 3 * w₃ + 4608 * d * w₁ * w₂ * w₃ ^ 2 -
  4224 * d * w₁ * w₂ ^ 2 * w₄

private def ns3_1 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  63 * d ^ 2 * w₄ ^ 4 - 146 * d * w₂ * w₃ ^ 3 + 36 * d * w₂ ^ 2 * w₃ * w₄ +
  402 * d * w₁ * w₃ ^ 2 * w₄ - 126 * d * w₁ * w₂ * w₄ ^ 2 + 63 * w₁ ^ 2 * w₂ ^ 2 - 18 * w₁ ^ 3 * w₃
private def ns3_2 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -408 * d ^ 2 * w₃ * w₄ ^ 3 - 194 * d * w₂ ^ 2 * w₃ ^ 2 - 252 * d * w₂ ^ 3 * w₄ +
  288 * d * w₁ * w₃ ^ 3 - 180 * d * w₁ * w₂ * w₃ * w₄ + 126 * d * w₁ ^ 2 * w₄ ^ 2
private def ns3_3 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -472 * d ^ 2 * w₃ ^ 2 * w₄ ^ 2 + 336 * d ^ 2 * w₂ * w₄ ^ 3 + 192 * d * w₂ ^ 3 * w₃ +
  296 * d * w₁ * w₂ * w₃ ^ 2 - 336 * d * w₁ * w₂ ^ 2 * w₄ + 96 * d * w₁ ^ 2 * w₃ * w₄
private def ns3_4 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -248 * d ^ 2 * w₃ ^ 3 * w₄ + 36 * d ^ 2 * w₂ * w₃ * w₄ ^ 2 - 21 * d * w₂ ^ 4 -
  252 * d ^ 2 * w₁ * w₄ ^ 3 - 468 * d * w₁ * w₂ ^ 2 * w₃ + 180 * d * w₁ ^ 2 * w₃ ^ 2
private def ns3_K {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  1250 * d ^ 2 * w₃ ^ 4 - 836 * d ^ 2 * w₂ * w₃ ^ 2 * w₄ + 294 * d ^ 2 * w₂ ^ 2 * w₄ ^ 2 +
  552 * d ^ 2 * w₁ * w₃ * w₄ ^ 2 - 42 * d * w₁ * w₂ ^ 3 + 354 * d * w₁ ^ 2 * w₂ * w₃ - 126 * d * w₁ ^ 3 * w₄

private def ns4_1 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  72 * d ^ 2 * w₃ ^ 2 * w₄ ^ 2 + 80 * d ^ 2 * w₂ * w₄ ^ 3 + 72 * d * w₂ ^ 3 * w₃ +
  36 * d * w₁ * w₂ * w₃ ^ 2 - 216 * d * w₁ ^ 2 * w₃ * w₄ - 15 * w₁ ^ 4
private def ns4_2 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  384 * d ^ 2 * w₂ * w₃ * w₄ ^ 2 - 36 * d * w₂ ^ 4 + 128 * d ^ 2 * w₁ * w₄ ^ 3 +
  144 * d * w₁ * w₂ ^ 2 * w₃ - 144 * d * w₁ ^ 2 * w₃ ^ 2
private def ns4_3 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  -252 * d ^ 2 * w₃ ^ 4 - 408 * d ^ 2 * w₂ * w₃ ^ 2 * w₄ - 16 * d ^ 2 * w₂ ^ 2 * w₄ ^ 2 +
  712 * d ^ 2 * w₁ * w₃ * w₄ ^ 2 - 84 * d * w₁ * w₂ ^ 3 - 84 * d * w₁ ^ 2 * w₂ * w₃ + 60 * d * w₁ ^ 3 * w₄
private def ns4_4 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  625 * d ^ 3 * w₄ ^ 4 + 126 * d ^ 2 * w₂ * w₃ ^ 3 + 276 * d ^ 2 * w₂ ^ 2 * w₃ * w₄ +
  354 * d ^ 2 * w₁ * w₃ ^ 2 * w₄ + 418 * d ^ 2 * w₁ * w₂ * w₄ ^ 2 + 147 * d * w₁ ^ 2 * w₂ ^ 2 -
  42 * d * w₁ ^ 3 * w₃
private def ns4_K {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) : R :=
  432 * d ^ 3 * w₃ * w₄ ^ 3 + 504 * d ^ 2 * w₂ ^ 2 * w₃ ^ 2 + 96 * d ^ 2 * w₂ ^ 3 * w₄ -
  1008 * d ^ 2 * w₁ * w₃ ^ 3 + 1152 * d ^ 2 * w₁ * w₂ * w₃ * w₄ - 368 * d ^ 2 * w₁ ^ 2 * w₄ ^ 2

/-- **정리 97.3 (`kummerDouble_effective_nullstellensatz_625` — 차수-8 유효 Nullstellensatz)**:
임의의 가환환 $R$ 위에서 4개의 정확한 차수-8 항등식이 성립한다:
$$625 w_1^8,\quad 625 d w_2^8,\quad 1250 d^3 w_3^8,\quad 625 d^5 w_4^8 \;\in\; (D_1, D_2, D_3, D_4, \widetilde{K}_d).$$ -/
theorem kummerDouble_effective_nullstellensatz_625 {R : Type*} [CommRing R] (d w₁ w₂ w₃ w₄ : R) :
    (625 * w₁ ^ 8 =
      ns1_1 d w₁ w₂ w₃ w₄ * kummerDouble1 d w₁ w₂ w₃ w₄ +
      ns1_2 d w₁ w₂ w₃ w₄ * kummerDouble2 d w₁ w₂ w₃ w₄ +
      ns1_3 d w₁ w₂ w₃ w₄ * kummerDouble3 d w₁ w₂ w₃ w₄ +
      ns1_4 d w₁ w₂ w₃ w₄ * kummerDouble4 d w₁ w₂ w₃ w₄ +
      ns1_K d w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄) ∧
    (625 * d * w₂ ^ 8 =
      ns2_1 d w₁ w₂ w₃ w₄ * kummerDouble1 d w₁ w₂ w₃ w₄ +
      ns2_2 d w₁ w₂ w₃ w₄ * kummerDouble2 d w₁ w₂ w₃ w₄ +
      ns2_3 d w₁ w₂ w₃ w₄ * kummerDouble3 d w₁ w₂ w₃ w₄ +
      ns2_4 d w₁ w₂ w₃ w₄ * kummerDouble4 d w₁ w₂ w₃ w₄ +
      ns2_K d w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄) ∧
    (1250 * d ^ 3 * w₃ ^ 8 =
      ns3_1 d w₁ w₂ w₃ w₄ * kummerDouble1 d w₁ w₂ w₃ w₄ +
      ns3_2 d w₁ w₂ w₃ w₄ * kummerDouble2 d w₁ w₂ w₃ w₄ +
      ns3_3 d w₁ w₂ w₃ w₄ * kummerDouble3 d w₁ w₂ w₃ w₄ +
      ns3_4 d w₁ w₂ w₃ w₄ * kummerDouble4 d w₁ w₂ w₃ w₄ +
      ns3_K d w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄) ∧
    (625 * d ^ 5 * w₄ ^ 8 =
      ns4_1 d w₁ w₂ w₃ w₄ * kummerDouble1 d w₁ w₂ w₃ w₄ +
      ns4_2 d w₁ w₂ w₃ w₄ * kummerDouble2 d w₁ w₂ w₃ w₄ +
      ns4_3 d w₁ w₂ w₃ w₄ * kummerDouble3 d w₁ w₂ w₃ w₄ +
      ns4_4 d w₁ w₂ w₃ w₄ * kummerDouble4 d w₁ w₂ w₃ w₄ +
      ns4_K d w₁ w₂ w₃ w₄ * kummerQuartic d w₁ w₂ w₃ w₄) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ns1_1, ns1_2, ns1_3, ns1_4, ns1_K, kummerDouble1, kummerDouble2, kummerDouble3,
      kummerDouble4, kummerQuartic]; ring
  · simp only [ns2_1, ns2_2, ns2_3, ns2_4, ns2_K, kummerDouble1, kummerDouble2, kummerDouble3,
      kummerDouble4, kummerQuartic]; ring
  · simp only [ns3_1, ns3_2, ns3_3, ns3_4, ns3_K, kummerDouble1, kummerDouble2, kummerDouble3,
      kummerDouble4, kummerQuartic]; ring
  · simp only [ns4_1, ns4_2, ns4_3, ns4_4, ns4_K, kummerDouble1, kummerDouble2, kummerDouble3,
      kummerDouble4, kummerQuartic]; ring

/-- **따름정리 97.4 (`kummerDouble_basepoint_free` — 배가 사상의 기저점 부재)**:
$10 d \ne 0$인 임의의 정역 $R$ 위에서 $\widetilde{\mathcal{K}}_{5, d}$ 위의 임의의 비영점 $w \ne (0,0,0,0)$은
$\widetilde{\delta}_d(w) \ne (0,0,0,0)$을 만족한다. -/
theorem kummerDouble_basepoint_free {R : Type*} [CommRing R] [IsDomain R]
    {d : R} (hd10 : (10 : R) * d ≠ 0)
    {w : R × R × R × R} (hon : kummerQuarticPt d w = 0) (hw : w ≠ (0, 0, 0, 0)) :
    kummerDouble d w ≠ (0, 0, 0, 0) := by
  intro hzero
  have hd_ne : d ≠ 0 := fun h => hd10 (by rw [h, mul_zero])
  have h10_ne : (10 : R) ≠ 0 := fun h => hd10 (by rw [h, zero_mul])
  have h2_ne : (2 : R) ≠ 0 := fun h => h10_ne (by calc (10 : R) = 2 * 5 := by norm_num
    _ = 0 := by rw [h, zero_mul])
  have h5_ne : (5 : R) ≠ 0 := fun h => h10_ne (by calc (10 : R) = 2 * 5 := by norm_num
    _ = 0 := by rw [h, mul_zero])
  have h625_ne : (625 : R) ≠ 0 := by
    have : (625 : R) = 5 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h5_ne
  have h1250_ne : (1250 : R) ≠ 0 := by
    have : (1250 : R) = 2 * 625 := by norm_num
    rw [this]; exact mul_ne_zero h2_ne h625_ne
  simp only [kummerDouble, Prod.mk.injEq] at hzero
  rcases hzero with ⟨hD1, hD2, hD3, hD4⟩
  rcases kummerDouble_effective_nullstellensatz_625 d w.1 w.2.1 w.2.2.1 w.2.2.2 with
    ⟨hns1, hns2, hns3, hns4⟩
  simp only [kummerQuarticPt] at hon
  rw [hD1, hD2, hD3, hD4, hon] at hns1 hns2 hns3 hns4
  simp only [mul_zero, add_zero] at hns1 hns2 hns3 hns4
  have hw1 : w.1 = 0 := by
    have := (mul_eq_zero.mp hns1).resolve_left h625_ne
    exact eq_zero_of_pow_eq_zero this
  have hw2 : w.2.1 = 0 := by
    have := (mul_eq_zero.mp hns2).resolve_left (mul_ne_zero h625_ne hd_ne)
    exact eq_zero_of_pow_eq_zero this
  have hw3 : w.2.2.1 = 0 := by
    have := (mul_eq_zero.mp hns3).resolve_left (mul_ne_zero h1250_ne (pow_ne_zero 3 hd_ne))
    exact eq_zero_of_pow_eq_zero this
  have hw4 : w.2.2.2 = 0 := by
    have := (mul_eq_zero.mp hns4).resolve_left (mul_ne_zero h625_ne (pow_ne_zero 5 hd_ne))
    exact eq_zero_of_pow_eq_zero this
  apply hw
  rcases w with ⟨a, b, c, e⟩
  simp only at hw1 hw2 hw3 hw4
  rw [hw1, hw2, hw3, hw4]

/-! ## 제3부: 비틀림-불변($d$-독립) 아델 높이 $h^{\mathrm{tw}}_d$와 전역 배가 상계 -/

/-- 4-튜플 정수 좌표 접근자. -/
def kummerCoord : Fin 4 → ℤ × ℤ × ℤ × ℤ → ℤ
  | 0, w => w.1
  | 1, w => w.2.1
  | 2, w => w.2.2.1
  | 3, w => w.2.2.2

/-- 4-튜플 정수의 최대공약수 $\gcd(|w_1|, |w_2|, |w_3|, |w_4|)$. -/
def kummerGcd (w : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  w.1.natAbs.gcd (w.2.1.natAbs.gcd (w.2.2.1.natAbs.gcd w.2.2.2.natAbs))

lemma kummerGcd_pos {w : ℤ × ℤ × ℤ × ℤ} (hw : w ≠ (0, 0, 0, 0)) : 1 ≤ kummerGcd w := by
  by_contra h
  have h0 : kummerGcd w = 0 := by omega
  simp only [kummerGcd, Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero] at h0
  rcases h0 with ⟨h1, h2, h3, h4⟩
  apply hw
  rcases w with ⟨a, b, c, e⟩
  simp only at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

lemma kummerGcd_scale (c : ℤ) (w : ℤ × ℤ × ℤ × ℤ) :
    kummerGcd (kummerScale c w) = c.natAbs * kummerGcd w := by
  simp only [kummerGcd, kummerScale, Int.natAbs_mul, Nat.gcd_mul_left]

lemma kummerGcd_dvd_coord (w : ℤ × ℤ × ℤ × ℤ) (j : Fin 4) :
    kummerGcd w ∣ (kummerCoord j w).natAbs := by
  fin_cases j <;> simp only [kummerCoord, kummerGcd]
  · exact Nat.gcd_dvd_left _ _
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

lemma exists_coord_ne_zero {w : ℤ × ℤ × ℤ × ℤ} (hw : w ≠ (0, 0, 0, 0)) :
    ∃ j : Fin 4, kummerCoord j w ≠ 0 := by
  by_contra hall
  push_neg at hall
  apply hw
  rcases w with ⟨a, b, c, e⟩
  have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
  simp only [kummerCoord] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

lemma kummerGcd_primitive_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    kummerGcd (0, (b : ℤ) ^ 2, (a : ℤ) * (b : ℤ), -((a : ℤ) ^ 2)) = 1 := by
  have hgcd : Nat.gcd (b ^ 2) (Nat.gcd (a * b) (a ^ 2)) = 1 := by
    apply Nat.eq_one_of_dvd_one
    have h1 : Nat.gcd (b ^ 2) (Nat.gcd (a * b) (a ^ 2)) ∣ b ^ 2 := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (b ^ 2) (Nat.gcd (a * b) (a ^ 2)) ∣ a ^ 2 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    have hcop2 : (b ^ 2).Coprime (a ^ 2) := (hcop.symm.pow_left 2).pow_right 2
    exact hcop2.gcd_eq_one ▸ Nat.dvd_gcd h1 h2
  simpa [kummerGcd, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_mul] using hgcd

/-- 비틀림-가중 아르키메데스 노름 $\|w\|_{\infty, d} = \max_{0 \le j \le 3} d^{j/5} |w_{j+1}|$. -/
noncomputable def kummerArchNorm (d : ℕ) (w : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  max (max |(w.1 : ℝ)| ((d : ℝ) ^ ((1 : ℝ) / 5) * |(w.2.1 : ℝ)|))
      (max ((d : ℝ) ^ ((2 : ℝ) / 5) * |(w.2.2.1 : ℝ)|)
           ((d : ℝ) ^ ((3 : ℝ) / 5) * |(w.2.2.2 : ℝ)|))

lemma kummerArchNorm_ge_coord (d : ℕ) (w : ℤ × ℤ × ℤ × ℤ) (j : Fin 4) :
    (d : ℝ) ^ ((j.val : ℝ) / 5) * |(kummerCoord j w : ℝ)| ≤ kummerArchNorm d w := by
  fin_cases j <;> simp only [kummerArchNorm, kummerCoord, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div, Real.rpow_zero, one_mul]
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma kummerArchNorm_pos {d : ℕ} (hd : 1 ≤ d) {w : ℤ × ℤ × ℤ × ℤ} (hw : w ≠ (0, 0, 0, 0)) :
    0 < kummerArchNorm d w := by
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hw
  have h1 : (0 : ℝ) < (d : ℝ) ^ ((j.val : ℝ) / 5) := Real.rpow_pos_of_pos (by exact_mod_cast hd) _
  have h2 : (0 : ℝ) < |(kummerCoord j w : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  exact lt_of_lt_of_le (mul_pos h1 h2) (kummerArchNorm_ge_coord d w j)

lemma kummerArchNorm_scale (d : ℕ) (c : ℤ) (w : ℤ × ℤ × ℤ × ℤ) :
    kummerArchNorm d (kummerScale c w) = |(c : ℝ)| * kummerArchNorm d w := by
  simp only [kummerArchNorm, kummerScale, Int.cast_mul, abs_mul]
  have hc : 0 ≤ |(c : ℝ)| := abs_nonneg _
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]
  congr 1 <;> congr 1 <;> ring

/-- 5배 가중 $p$-진 부치 $M_p(d, w) = \min_{j : w_{j+1} \ne 0} (5 v_p(w_{j+1}) + j \cdot v_p(d)) \in \mathbb{N}$. -/
noncomputable def kummerPadicWeight5 (d p : ℕ) (w : ℤ × ℤ × ℤ × ℤ) : ℕ :=
  if h : (Finset.univ.filter (fun j : Fin 4 => kummerCoord j w ≠ 0)).Nonempty then
    ((Finset.univ.filter (fun j : Fin 4 => kummerCoord j w ≠ 0)).image
      (fun j : Fin 4 => 5 * (kummerCoord j w).natAbs.factorization p + j.val * d.factorization p)).min'
      (h.image _)
  else 0

lemma kummerPadicWeight5_le (d p : ℕ) (w : ℤ × ℤ × ℤ × ℤ) {j : Fin 4}
    (hj : kummerCoord j w ≠ 0) :
    kummerPadicWeight5 d p w ≤
      5 * (kummerCoord j w).natAbs.factorization p + j.val * d.factorization p := by
  have hmem : j ∈ Finset.univ.filter (fun j : Fin 4 => kummerCoord j w ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hne : (Finset.univ.filter (fun j : Fin 4 => kummerCoord j w ≠ 0)).Nonempty := ⟨j, hmem⟩
  simp only [kummerPadicWeight5, dif_pos hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

lemma kummerPadicWeight5_exists_min (d p : ℕ) {w : ℤ × ℤ × ℤ × ℤ} (hw : w ≠ (0, 0, 0, 0)) :
    ∃ j : Fin 4, kummerCoord j w ≠ 0 ∧
      kummerPadicWeight5 d p w =
        5 * (kummerCoord j w).natAbs.factorization p + j.val * d.factorization p := by
  obtain ⟨j₀, hj₀⟩ := exists_coord_ne_zero hw
  have hne : (Finset.univ.filter (fun j : Fin 4 => kummerCoord j w ≠ 0)).Nonempty :=
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  simp only [kummerPadicWeight5, dif_pos hne]
  have hmem := Finset.min'_mem
    ((Finset.univ.filter (fun j : Fin 4 => kummerCoord j w ≠ 0)).image
      (fun j : Fin 4 => 5 * (kummerCoord j w).natAbs.factorization p + j.val * d.factorization p))
    (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨j, hjf, hjeq⟩
  exact ⟨j, (Finset.mem_filter.mp hjf).2, hjeq.symm⟩

lemma kummerPadicWeight5_scale (d p : ℕ) {c : ℤ} (hc : c ≠ 0) {w : ℤ × ℤ × ℤ × ℤ}
    (hw : w ≠ (0, 0, 0, 0)) :
    kummerPadicWeight5 d p (kummerScale c w) =
      5 * c.natAbs.factorization p + kummerPadicWeight5 d p w := by
  have hcw : kummerScale c w ≠ (0, 0, 0, 0) := by
    intro h
    obtain ⟨j, hj⟩ := exists_coord_ne_zero hw
    have hcj : kummerCoord j (kummerScale c w) = c * kummerCoord j w := by
      fin_cases j <;> rfl
    have h0 : kummerCoord j (kummerScale c w) = 0 := by rw [h]; fin_cases j <;> rfl
    exact mul_ne_zero hc hj (hcj.symm.trans h0)
  have hcoord : ∀ j : Fin 4, kummerCoord j (kummerScale c w) = c * kummerCoord j w := by
    intro j; fin_cases j <;> rfl
  apply le_antisymm
  · obtain ⟨j, hj_ne, hj_eq⟩ := kummerPadicWeight5_exists_min d p hw
    have hcj_ne : kummerCoord j (kummerScale c w) ≠ 0 := by
      rw [hcoord j]; exact mul_ne_zero hc hj_ne
    have hle := kummerPadicWeight5_le d p (kummerScale c w) hcj_ne
    rw [hcoord j, Int.natAbs_mul,
      Nat.factorization_mul (Int.natAbs_ne_zero.mpr hc) (Int.natAbs_ne_zero.mpr hj_ne),
      Finsupp.add_apply] at hle
    omega
  · obtain ⟨j, hcj_ne, hcj_eq⟩ := kummerPadicWeight5_exists_min d p hcw
    rw [hcoord j] at hcj_ne hcj_eq
    have hj_ne : kummerCoord j w ≠ 0 := right_ne_zero_of_mul hcj_ne
    have hle := kummerPadicWeight5_le d p w hj_ne
    rw [Int.natAbs_mul,
      Nat.factorization_mul (Int.natAbs_ne_zero.mpr hc) (Int.natAbs_ne_zero.mpr hj_ne),
      Finsupp.add_apply] at hcj_eq
    omega

lemma kummerPadicWeight5_eq_zero_of_not_dvd {d p : ℕ} (hp : p.Prime) {w : ℤ × ℤ × ℤ × ℤ}
    (hw : w ≠ (0, 0, 0, 0)) (hnd : ¬ (p ∣ d * kummerGcd w)) :
    kummerPadicWeight5 d p w = 0 := by
  have hnd_d : ¬ p ∣ d := fun h => hnd (dvd_mul_of_dvd_left h _)
  have hnd_g : ¬ p ∣ kummerGcd w := fun h => hnd (dvd_mul_of_dvd_right h _)
  have hfd : d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd_d
  have hex : ∃ j : Fin 4, ¬ p ∣ (kummerCoord j w).natAbs := by
    by_contra hall
    push_neg at hall
    apply hnd_g
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
    simp only [kummerCoord] at h0 h1 h2 h3
    exact Nat.dvd_gcd h0 (Nat.dvd_gcd h1 (Nat.dvd_gcd h2 h3))
  obtain ⟨j, hj_nd⟩ := hex
  have hj_ne : kummerCoord j w ≠ 0 := by
    intro h0; apply hj_nd; rw [h0, Int.natAbs_zero]; exact dvd_zero p
  have hfj : (kummerCoord j w).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hj_nd
  have hle := kummerPadicWeight5_le d p w hj_ne
  rw [hfj, hfd] at hle
  omega

/-- **비틀림-불변 아델 Kummer 높이 $h^{\mathrm{tw}}_d(w)$**:
$$h^{\mathrm{tw}}_d(w) := \log \|w\|_{\infty, d} - \frac{1}{5} \sum_{p \mid d \cdot \gcd(w)} M_p(d, w) \log p.$$ -/
noncomputable def kummerTwistHeight (d : ℕ) (w : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  Real.log (kummerArchNorm d w) -
    (1 / 5 : ℝ) * ∑ p ∈ (d * kummerGcd w).primeFactors,
      (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ)

lemma sum_kummerPadicWeight5_eq_of_subset {d : ℕ} (hd : 1 ≤ d) {w : ℤ × ℤ × ℤ × ℤ}
    (hw : w ≠ (0, 0, 0, 0)) {S : Finset ℕ}
    (hS_sub : (d * kummerGcd w).primeFactors ⊆ S)
    (hS_pr : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ (d * kummerGcd w).primeFactors, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ) := by
  apply Finset.sum_subset hS_sub
  intro p hpS hp_not
  have hp : p.Prime := hS_pr p hpS
  have hdg_ne : d * kummerGcd w ≠ 0 := mul_ne_zero (by omega) (by have := kummerGcd_pos hw; omega)
  have hnd : ¬ p ∣ d * kummerGcd w := fun hdvd =>
    hp_not (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hdg_ne⟩)
  rw [kummerPadicWeight5_eq_zero_of_not_dvd hp hw hnd]
  simp

lemma sum_factorization_mul_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) = Real.log (n : ℝ) := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n :=
    (Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)).symm
  have hcast : ((∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hfac
  rw [← hcast, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hpos : 0 < p ^ (n.factorization p) := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    exact_mod_cast hpos.ne'

lemma sum_factorization_mul_log_superset {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hsub : n.primeFactors ⊆ S) :
    ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) = Real.log (n : ℝ) := by
  rw [← sum_factorization_mul_log n hn]
  symm
  apply Finset.sum_subset hsub
  intro p _ hp_not
  have h0 : n.factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
    exact hp_not
  rw [h0]; simp

/-- 비틀림-불변 아델 높이의 정확한 척도 불변성: $h^{\mathrm{tw}}_d(\lambda w) = h^{\mathrm{tw}}_d(w)$. -/
theorem kummerTwistHeight_scale {d : ℕ} (hd : 1 ≤ d) {c : ℤ} (hc : c ≠ 0)
    {w : ℤ × ℤ × ℤ × ℤ} (hw : w ≠ (0, 0, 0, 0)) :
    kummerTwistHeight d (kummerScale c w) = kummerTwistHeight d w := by
  have hcw : kummerScale c w ≠ (0, 0, 0, 0) := by
    intro h
    obtain ⟨j, hj⟩ := exists_coord_ne_zero hw
    have hcj : kummerCoord j (kummerScale c w) = c * kummerCoord j w := by fin_cases j <;> rfl
    have h0 : kummerCoord j (kummerScale c w) = 0 := by rw [h]; fin_cases j <;> rfl
    exact mul_ne_zero hc hj (hcj.symm.trans h0)
  have hc_pos : (0 : ℝ) < |(c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have hc_nat_pos : 1 ≤ c.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hc)
  have harch_pos : 0 < kummerArchNorm d w := kummerArchNorm_pos hd hw
  set S : Finset ℕ := (d * kummerGcd (kummerScale c w)).primeFactors
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdg_ne : d * kummerGcd (kummerScale c w) ≠ 0 :=
    mul_ne_zero (by omega) (by have := kummerGcd_pos hcw; omega)
  have hsub_w : (d * kummerGcd w).primeFactors ⊆ S := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, hdg_ne⟩
    rw [kummerGcd_scale]
    exact dvd_trans hdvd ⟨c.natAbs, by ring⟩
  have hsub_c : c.natAbs.primeFactors ⊆ S := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, hdg_ne⟩
    rw [kummerGcd_scale]
    exact dvd_trans hdvd ⟨d * kummerGcd w, by ring⟩
  have hsum_cw :
      ∑ p ∈ S, (kummerPadicWeight5 d p (kummerScale c w) : ℝ) * Real.log (p : ℝ) =
        5 * Real.log |(c : ℝ)| +
          ∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ) := by
    have h1 : ∀ p ∈ S,
        (kummerPadicWeight5 d p (kummerScale c w) : ℝ) * Real.log (p : ℝ) =
          5 * ((c.natAbs.factorization p : ℝ) * Real.log (p : ℝ)) +
            (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ) := by
      intro p _
      rw [kummerPadicWeight5_scale d p hc hw]
      push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_factorization_mul_log_superset hc_nat_pos hsub_c]
    have habs : (c.natAbs : ℝ) = |(c : ℝ)| := by simp [Int.cast_abs]
    rw [habs]
  unfold kummerTwistHeight
  rw [kummerArchNorm_scale, Real.log_mul hc_pos.ne' harch_pos.ne',
    sum_kummerPadicWeight5_eq_of_subset hd hw hsub_w hS_pr, hsum_cw]
  ring

/-- 비틀림-불변 아델 높이의 비음성: 모든 $w \ne (0,0,0,0)$에 대해 $0 \le h^{\mathrm{tw}}_d(w)$. -/
theorem kummerTwistHeight_nonneg {d : ℕ} (hd : 1 ≤ d) {w : ℤ × ℤ × ℤ × ℤ}
    (hw : w ≠ (0, 0, 0, 0)) :
    0 ≤ kummerTwistHeight d w := by
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hw
  set x : ℕ := (kummerCoord j w).natAbs
  have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hj)
  set S : Finset ℕ := (d * kummerGcd w).primeFactors ∪ x.primeFactors
  have hS_pr : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
  have hsub_w : (d * kummerGcd w).primeFactors ⊆ S := Finset.subset_union_left
  have hsub_x : x.primeFactors ⊆ S := Finset.subset_union_right
  have hsub_d : d.primeFactors ⊆ S := by
    intro p hp
    refine Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _,
      mul_ne_zero (by omega) (by have := kummerGcd_pos hw; omega)⟩)
  have hsum_le :
      ∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ) ≤
        5 * Real.log (x : ℝ) + (j.val : ℝ) * Real.log (d : ℝ) := by
    calc ∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ S, ((5 * x.factorization p + j.val * d.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS_pr p hp).one_lt.le)
          have hle : (kummerPadicWeight5 d p w : ℝ) ≤
              ((5 * x.factorization p + j.val * d.factorization p : ℕ) : ℝ) := by
            exact_mod_cast kummerPadicWeight5_le d p w hj
          exact mul_le_mul_of_nonneg_right hle hlog_nn
      _ = 5 * (∑ p ∈ S, (x.factorization p : ℝ) * Real.log (p : ℝ)) +
            (j.val : ℝ) * (∑ p ∈ S, (d.factorization p : ℝ) * Real.log (p : ℝ)) := by
          simp_rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          norm_num
      _ = 5 * Real.log (x : ℝ) + (j.val : ℝ) * Real.log (d : ℝ) := by
          rw [sum_factorization_mul_log_superset hx_pos hsub_x,
            sum_factorization_mul_log_superset hd hsub_d]
  have hcoord_le : (d : ℝ) ^ ((j.val : ℝ) / 5) * (x : ℝ) ≤ kummerArchNorm d w := by
    have habs : (x : ℝ) = |(kummerCoord j w : ℝ)| := by simp [x, Int.cast_abs]
    rw [habs]; exact kummerArchNorm_ge_coord d w j
  have hlog_ge : (j.val : ℝ) / 5 * Real.log (d : ℝ) + Real.log (x : ℝ) ≤
      Real.log (kummerArchNorm d w) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hx_rpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
    have hmul_pos : 0 < (d : ℝ) ^ ((j.val : ℝ) / 5) * (x : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hd_pos _) hx_rpos
    have hlog := Real.log_le_log hmul_pos hcoord_le
    rw [Real.log_mul (Real.rpow_pos_of_pos hd_pos _).ne' hx_rpos.ne',
      Real.log_rpow hd_pos] at hlog
    exact hlog
  unfold kummerTwistHeight
  rw [sum_kummerPadicWeight5_eq_of_subset hd hw hsub_w hS_pr]
  linarith only [hsum_le, hlog_ge]

/-- 가중 $p$-진 부치 단항식 나누어떨어짐 보조정리 (배가 사상 및 Nullstellensatz 공통 엔진!). -/
private lemma kummer_monomial_pow_dvd {d p : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    {w : ℤ × ℤ × ℤ × ℤ} (q a k₁ k₂ k₃ k₄ : ℕ) (c : ℤ)
    (hwt : 5 * q + (k₂ + 2 * k₃ + 3 * k₄) * d.factorization p ≤
      5 * a * d.factorization p + (k₁ + k₂ + k₃ + k₄) * kummerPadicWeight5 d p w + 4) :
    ((p : ℤ) ^ q) ∣ c * (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄ := by
  by_cases h0 : (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄ = 0
  · rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    have hprod0 : c * ((d : ℤ) ^ a * (w.1 ^ k₁ * (w.2.1 ^ k₂ * (w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄)))) = 0 := by
      have : (d : ℤ) ^ a * (w.1 ^ k₁ * (w.2.1 ^ k₂ * (w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄))) = 0 := by
        linarith only [h0]
      rw [this, mul_zero]
    rw [hprod0]; exact dvd_zero _
  · set e := d.factorization p
    set M := kummerPadicWeight5 d p w
    have h1 : k₁ * M ≤ 5 * (k₁ * w.1.natAbs.factorization p) := by
      rcases Nat.eq_zero_or_pos k₁ with rfl | hk
      · simp
      · have hne : w.1 ≠ 0 := by
          intro hz; apply h0; rw [hz, zero_pow (by omega)]; ring
        have hle := kummerPadicWeight5_le d p w (j := 0) hne
        simp only [kummerCoord, Fin.val_zero, zero_mul, add_zero] at hle
        nlinarith only [hle]
    have h2 : k₂ * M ≤ 5 * (k₂ * w.2.1.natAbs.factorization p) + k₂ * e := by
      rcases Nat.eq_zero_or_pos k₂ with rfl | hk
      · simp
      · have hne : w.2.1 ≠ 0 := by
          intro hz; apply h0; rw [hz, zero_pow (by omega)]; ring
        have hle := kummerPadicWeight5_le d p w (j := 1) hne
        simp only [kummerCoord, Fin.val_one, one_mul] at hle
        nlinarith only [hle]
    have h3 : k₃ * M ≤ 5 * (k₃ * w.2.2.1.natAbs.factorization p) + 2 * k₃ * e := by
      rcases Nat.eq_zero_or_pos k₃ with rfl | hk
      · simp
      · have hne : w.2.2.1 ≠ 0 := by
          intro hz; apply h0; rw [hz, zero_pow (by omega)]; ring
        have hle := kummerPadicWeight5_le d p w (j := 2) hne
        simp only [kummerCoord, Fin.val_two] at hle
        nlinarith only [hle]
    have h4 : k₄ * M ≤ 5 * (k₄ * w.2.2.2.natAbs.factorization p) + 3 * k₄ * e := by
      rcases Nat.eq_zero_or_pos k₄ with rfl | hk
      · simp
      · have hne : w.2.2.2 ≠ 0 := by
          intro hz; apply h0; rw [hz, zero_pow (by omega)]; ring
        have hle := kummerPadicWeight5_le d p w (j := 3) hne
        change M ≤ 5 * w.2.2.2.natAbs.factorization p + 3 * e at hle
        nlinarith only [hle]
    set vtot : ℕ := a * e + k₁ * w.1.natAbs.factorization p + k₂ * w.2.1.natAbs.factorization p +
      k₃ * w.2.2.1.natAbs.factorization p + k₄ * w.2.2.2.natAbs.factorization p
    have hq_le : q ≤ vtot := by
      have hsum : 5 * q ≤ 5 * vtot + 4 := by
        dsimp only [vtot, e, M] at h1 h2 h3 h4 hwt ⊢
        nlinarith only [hwt, h1, h2, h3, h4]
      omega
    have hdvd_nat : ∀ (n : ℕ), p ^ (n.factorization p) ∣ n := fun n =>
      Nat.ordProj_dvd n p
    have hdvd_int : ∀ (z : ℤ), ((p : ℤ) ^ (z.natAbs.factorization p)) ∣ z := by
      intro z
      have hnat : ((p ^ (z.natAbs.factorization p) : ℕ) : ℤ) ∣ (z.natAbs : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hdvd_nat z.natAbs)
      rw [Nat.cast_pow] at hnat
      exact dvd_trans hnat (Int.natAbs_dvd.mpr dvd_rfl)
    have hpd : ((p : ℤ) ^ (a * e)) ∣ (d : ℤ) ^ a := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd (by exact_mod_cast hdvd_nat d) a
    have hp1 : ((p : ℤ) ^ (k₁ * w.1.natAbs.factorization p)) ∣ w.1 ^ k₁ := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hdvd_int w.1) k₁
    have hp2 : ((p : ℤ) ^ (k₂ * w.2.1.natAbs.factorization p)) ∣ w.2.1 ^ k₂ := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hdvd_int w.2.1) k₂
    have hp3 : ((p : ℤ) ^ (k₃ * w.2.2.1.natAbs.factorization p)) ∣ w.2.2.1 ^ k₃ := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hdvd_int w.2.2.1) k₃
    have hp4 : ((p : ℤ) ^ (k₄ * w.2.2.2.natAbs.factorization p)) ∣ w.2.2.2 ^ k₄ := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hdvd_int w.2.2.2) k₄
    have hprod_dvd : ((p : ℤ) ^ vtot) ∣
        (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄ := by
      dsimp only [vtot]
      rw [pow_add, pow_add, pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hpd hp1) hp2) hp3) hp4
    have hfull : ((p : ℤ) ^ vtot) ∣
        c * (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄ := by
      have : c * (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄ =
          c * ((d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hprod_dvd c
    exact dvd_trans (pow_dvd_pow (p : ℤ) hq_le) hfull

/-- 확장 단항식 보조정리: `(monomial of A_{i, r}) * D_{r+1}`에 대한 $p^q$ 나누어떨어짐. -/
private lemma kummer_ns_term_pow_dvd {d p : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    {w : ℤ × ℤ × ℤ × ℤ} (r : Fin 4) (q a k₁ k₂ k₃ k₄ : ℕ) (c : ℤ)
    (hwt : 5 * q + (k₂ + 2 * k₃ + 3 * k₄ + r.val) * d.factorization p ≤
      5 * a * d.factorization p + (k₁ + k₂ + k₃ + k₄) * kummerPadicWeight5 d p w +
      kummerPadicWeight5 d p (kummerDouble (d : ℤ) w) + 4) :
    ((p : ℤ) ^ q) ∣
      (c * (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄) *
        kummerCoord r (kummerDouble (d : ℤ) w) := by
  by_cases hD0 : kummerCoord r (kummerDouble (d : ℤ) w) = 0
  · rw [hD0, mul_zero]; exact dvd_zero _
  by_cases h0 : (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄ = 0
  · have : (c * (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄) *
        kummerCoord r (kummerDouble (d : ℤ) w) = 0 := by
      have hm : c * (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄ =
          c * ((d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄) := by ring
      rw [hm, h0, mul_zero, zero_mul]
    rw [this]; exact dvd_zero _
  · set e := d.factorization p
    set M := kummerPadicWeight5 d p w
    set M' := kummerPadicWeight5 d p (kummerDouble (d : ℤ) w)
    have hD_le := kummerPadicWeight5_le d p (kummerDouble (d : ℤ) w) hD0
    have h1 : k₁ * M ≤ 5 * (k₁ * w.1.natAbs.factorization p) := by
      rcases Nat.eq_zero_or_pos k₁ with rfl | hk
      · simp
      · have hne : w.1 ≠ 0 := fun hz => h0 (by rw [hz, zero_pow (by omega)]; ring)
        have hle := kummerPadicWeight5_le d p w (j := 0) hne
        simp only [kummerCoord, Fin.val_zero, zero_mul, add_zero] at hle
        nlinarith only [hle]
    have h2 : k₂ * M ≤ 5 * (k₂ * w.2.1.natAbs.factorization p) + k₂ * e := by
      rcases Nat.eq_zero_or_pos k₂ with rfl | hk
      · simp
      · have hne : w.2.1 ≠ 0 := fun hz => h0 (by rw [hz, zero_pow (by omega)]; ring)
        have hle := kummerPadicWeight5_le d p w (j := 1) hne
        simp only [kummerCoord, Fin.val_one, one_mul] at hle
        nlinarith only [hle]
    have h3 : k₃ * M ≤ 5 * (k₃ * w.2.2.1.natAbs.factorization p) + 2 * k₃ * e := by
      rcases Nat.eq_zero_or_pos k₃ with rfl | hk
      · simp
      · have hne : w.2.2.1 ≠ 0 := fun hz => h0 (by rw [hz, zero_pow (by omega)]; ring)
        have hle := kummerPadicWeight5_le d p w (j := 2) hne
        simp only [kummerCoord, Fin.val_two] at hle
        nlinarith only [hle]
    have h4 : k₄ * M ≤ 5 * (k₄ * w.2.2.2.natAbs.factorization p) + 3 * k₄ * e := by
      rcases Nat.eq_zero_or_pos k₄ with rfl | hk
      · simp
      · have hne : w.2.2.2 ≠ 0 := fun hz => h0 (by rw [hz, zero_pow (by omega)]; ring)
        have hle := kummerPadicWeight5_le d p w (j := 3) hne
        change M ≤ 5 * w.2.2.2.natAbs.factorization p + 3 * e at hle
        nlinarith only [hle]
    set vD := (kummerCoord r (kummerDouble (d : ℤ) w)).natAbs.factorization p
    set vtot : ℕ := a * e + k₁ * w.1.natAbs.factorization p + k₂ * w.2.1.natAbs.factorization p +
      k₃ * w.2.2.1.natAbs.factorization p + k₄ * w.2.2.2.natAbs.factorization p + vD
    have hq_le : q ≤ vtot := by
      have hsum : 5 * q ≤ 5 * vtot + 4 := by
        dsimp only [vtot, vD, e, M, M'] at h1 h2 h3 h4 hD_le hwt ⊢
        nlinarith only [hwt, h1, h2, h3, h4, hD_le]
      omega
    have hdvd_nat : ∀ (n : ℕ), p ^ (n.factorization p) ∣ n := fun n => Nat.ordProj_dvd n p
    have hdvd_int : ∀ (z : ℤ), ((p : ℤ) ^ (z.natAbs.factorization p)) ∣ z := by
      intro z
      have hnat : ((p ^ (z.natAbs.factorization p) : ℕ) : ℤ) ∣ (z.natAbs : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hdvd_nat z.natAbs)
      rw [Nat.cast_pow] at hnat
      exact dvd_trans hnat (Int.natAbs_dvd.mpr dvd_rfl)
    have hpd : ((p : ℤ) ^ (a * e)) ∣ (d : ℤ) ^ a := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (by exact_mod_cast hdvd_nat d) a
    have hp1 : ((p : ℤ) ^ (k₁ * w.1.natAbs.factorization p)) ∣ w.1 ^ k₁ := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hdvd_int w.1) k₁
    have hp2 : ((p : ℤ) ^ (k₂ * w.2.1.natAbs.factorization p)) ∣ w.2.1 ^ k₂ := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hdvd_int w.2.1) k₂
    have hp3 : ((p : ℤ) ^ (k₃ * w.2.2.1.natAbs.factorization p)) ∣ w.2.2.1 ^ k₃ := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hdvd_int w.2.2.1) k₃
    have hp4 : ((p : ℤ) ^ (k₄ * w.2.2.2.natAbs.factorization p)) ∣ w.2.2.2 ^ k₄ := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (hdvd_int w.2.2.2) k₄
    have hpD : ((p : ℤ) ^ vD) ∣ kummerCoord r (kummerDouble (d : ℤ) w) := hdvd_int _
    have hprod_dvd : ((p : ℤ) ^ vtot) ∣
        ((d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄) *
          kummerCoord r (kummerDouble (d : ℤ) w) := by
      dsimp only [vtot]
      rw [pow_add, pow_add, pow_add, pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hpd hp1) hp2) hp3) hp4) hpD
    have hfull : ((p : ℤ) ^ vtot) ∣
        (c * (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄) *
          kummerCoord r (kummerDouble (d : ℤ) w) := by
      have : (c * (d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄) *
            kummerCoord r (kummerDouble (d : ℤ) w) =
          c * (((d : ℤ) ^ a * w.1 ^ k₁ * w.2.1 ^ k₂ * w.2.2.1 ^ k₃ * w.2.2.2 ^ k₄) *
            kummerCoord r (kummerDouble (d : ℤ) w)) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hprod_dvd c
    exact dvd_trans (pow_dvd_pow (p : ℤ) hq_le) hfull

/-- $p^q \mid z$이고 $z \ne 0$이면 $q \le v_p(|z|)$. -/
private lemma le_factorization_of_int_pow_dvd {p q : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0)
    (hdvd : ((p : ℤ) ^ q) ∣ z) :
    q ≤ z.natAbs.factorization p := by
  have hnat : p ^ q ∣ z.natAbs := by
    have h1 : ((p ^ q : ℕ) : ℤ) ∣ z := by simpa using hdvd
    exact Int.natCast_dvd.mp h1
  exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)).mp hnat

/-- 가중 $p$-진 부치의 배가 하계: $4 M_p(d, w) + v_p(d) \le M_p(d, \widetilde{\delta}_d(w))$. -/
private lemma kummerPadicWeight5_double_ge {d p : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    {w : ℤ × ℤ × ℤ × ℤ} (hon : kummerQuarticPt (d : ℤ) w = 0) (hw : w ≠ (0, 0, 0, 0)) :
    4 * kummerPadicWeight5 d p w + d.factorization p ≤
      kummerPadicWeight5 d p (kummerDouble (d : ℤ) w) := by
  have hd10 : ((10 : ℤ) * (d : ℤ)) ≠ 0 := by positivity
  have hdw : kummerDouble (d : ℤ) w ≠ (0, 0, 0, 0) :=
    kummerDouble_basepoint_free hd10 hon hw
  obtain ⟨r, hr_ne, hr_eq⟩ := kummerPadicWeight5_exists_min d p hdw
  rw [hr_eq]
  set M := kummerPadicWeight5 d p w
  set e := d.factorization p
  by_cases htriv : 4 * M + e ≤ r.val * e
  · omega
  set q : ℕ := (4 * M + e - r.val * e + 4) / 5
  have h5q_ge : 4 * M + e ≤ 5 * q + r.val * e := by omega
  have h5q_le : 5 * q + r.val * e ≤ 4 * M + e + 4 := by omega
  have hdvd_D : ((p : ℤ) ^ q) ∣ kummerCoord r (kummerDouble (d : ℤ) w) := by
    fin_cases r
    · -- D₁ (r = 0)
      change ((p : ℤ) ^ q) ∣ kummerCoord 0 (kummerDouble (d : ℤ) w)
      have hexp : kummerCoord 0 (kummerDouble (d : ℤ) w) =
          1 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 4 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0 +
          (-4) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 2 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0 +
          4 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0 +
          8 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1 +
          8 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 3 * w.2.2.2 ^ 1 +
          4 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 2 +
          4 * (d : ℤ) ^ 2 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 3 := by
        simp only [kummerCoord, kummerDouble, kummerDouble1]; ring
      rw [hexp]
      repeat apply dvd_add
      all_goals exact kummer_monomial_pow_dvd hp hd q _ _ _ _ _ _ (by change 5 * q + 0 * d.factorization p ≤ 4 * kummerPadicWeight5 d p w + d.factorization p + 4 at h5q_le; linarith only [h5q_le])
    · -- D₂ (r = 1)
      change ((p : ℤ) ^ q) ∣ kummerCoord 1 (kummerDouble (d : ℤ) w)
      have hexp : kummerCoord 1 (kummerDouble (d : ℤ) w) =
          (-1) * (d : ℤ) ^ 0 * w.1 ^ 4 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0 +
          4 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1 +
          (-2) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 2 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1 +
          2 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 3 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0 +
          8 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0 +
          4 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 3 +
          (-4) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 2 := by
        simp only [kummerCoord, kummerDouble, kummerDouble2]; ring
      rw [hexp]
      repeat apply dvd_add
      all_goals exact kummer_monomial_pow_dvd hp hd q _ _ _ _ _ _ (by change 5 * q + 1 * d.factorization p ≤ 4 * kummerPadicWeight5 d p w + d.factorization p + 4 at h5q_le; linarith only [h5q_le])
    · -- D₃ (r = 2)
      change ((p : ℤ) ^ q) ∣ kummerCoord 2 (kummerDouble (d : ℤ) w)
      have hexp : kummerCoord 2 (kummerDouble (d : ℤ) w) =
          2 * (d : ℤ) ^ 0 * w.1 ^ 3 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0 +
          3 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0 +
          (-4) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 3 * w.2.2.2 ^ 0 +
          2 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 3 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1 +
          6 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1 +
          (-3) * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2 +
          4 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 3 := by
        simp only [kummerCoord, kummerDouble, kummerDouble3]; ring
      rw [hexp]
      repeat apply dvd_add
      all_goals exact kummer_monomial_pow_dvd hp hd q _ _ _ _ _ _ (by change 5 * q + 2 * d.factorization p ≤ 4 * kummerPadicWeight5 d p w + d.factorization p + 4 at h5q_le; linarith only [h5q_le])
    · -- D₄ (r = 3)
      change ((p : ℤ) ^ q) ∣ kummerCoord 3 (kummerDouble (d : ℤ) w)
      have hexp : kummerCoord 3 (kummerDouble (d : ℤ) w) =
          1 * (d : ℤ) ^ 0 * w.1 ^ 2 * w.2.1 ^ 2 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0 +
          2 * (d : ℤ) ^ 0 * w.1 ^ 3 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0 +
          2 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 3 * w.2.2.2 ^ 0 +
          (-4) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1 +
          (-2) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 1 +
          (-2) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2 +
          1 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 4 := by
        simp only [kummerCoord, kummerDouble, kummerDouble4]; ring
      rw [hexp]
      repeat apply dvd_add
      all_goals exact kummer_monomial_pow_dvd hp hd q _ _ _ _ _ _ (by dsimp only [M, e] at h5q_le; change 5 * q + 3 * d.factorization p ≤ 4 * kummerPadicWeight5 d p w + d.factorization p + 4 at h5q_le; linarith only [h5q_le])
  have hq_le := le_factorization_of_int_pow_dvd hp hr_ne hdvd_D
  omega

/-- 가중 $p$-진 부치의 배가 상계: $M_p(d, \widetilde{\delta}_d(w)) \le 4 M_p(d, w) + v_p(d) + 5 v_p(1250)$. -/
private lemma kummerPadicWeight5_double_le {d p : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    {w : ℤ × ℤ × ℤ × ℤ} (hon : kummerQuarticPt (d : ℤ) w = 0) (hw : w ≠ (0, 0, 0, 0)) :
    kummerPadicWeight5 d p (kummerDouble (d : ℤ) w) ≤
      4 * kummerPadicWeight5 d p w + d.factorization p + 5 * (1250 : ℕ).factorization p := by
  obtain ⟨i, hi_ne, hi_eq⟩ := kummerPadicWeight5_exists_min d p hw
  set M := kummerPadicWeight5 d p w
  set M' := kummerPadicWeight5 d p (kummerDouble (d : ℤ) w)
  set e := d.factorization p
  have hM'_ge : 4 * M + e ≤ M' := kummerPadicWeight5_double_ge hp hd hon hw
  rcases kummerDouble_effective_nullstellensatz_625 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 with
    ⟨hns1, hns2, hns3, hns4⟩
  simp only [kummerQuarticPt] at hon
  rw [hon, mul_zero, add_zero] at hns1 hns2 hns3 hns4
  have h625_dvd : (625 : ℕ).factorization p ≤ (1250 : ℕ).factorization p :=
    (Nat.factorization_le_iff_dvd (by norm_num) (by norm_num)).mpr ⟨2, by norm_num⟩ p
  have hD_coord0 : kummerDouble1 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 =
      kummerCoord 0 (kummerDouble (d : ℤ) w) := rfl
  have hD_coord1 : kummerDouble2 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 =
      kummerCoord 1 (kummerDouble (d : ℤ) w) := rfl
  have hD_coord2 : kummerDouble3 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 =
      kummerCoord 2 (kummerDouble (d : ℤ) w) := rfl
  have hD_coord3 : kummerDouble4 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 =
      kummerCoord 3 (kummerDouble (d : ℤ) w) := rfl
  have hfv3 : (3 : Fin 4).val = 3 := rfl
  fin_cases i
  · -- i = 0: 625 * w₁^8
    change w.1 ≠ 0 at hi_ne
    change M = 5 * w.1.natAbs.factorization p + 0 * e at hi_eq
    set q : ℕ := (4 * M + M' - e + 4) / 5
    have h5q_ge : 4 * M + M' ≤ 5 * q + e := by omega
    have h5q_le : 5 * q + e ≤ 4 * M + M' + 4 := by omega
    have hdvd : ((p : ℤ) ^ q) ∣ (625 : ℤ) * w.1 ^ 8 := by
      rw [hns1, hD_coord0, hD_coord1, hD_coord2, hD_coord3]
      have h1 : ns1_1 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 0 (kummerDouble (d : ℤ) w) =
          ((-712) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 3) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          ((-30) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (148 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 3 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (520 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 3 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (84 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (166 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          ((-140) * (d : ℤ) ^ 0 * w.1 ^ 3 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) := by
        simp only [ns1_1]; ring
      have h2 : ns1_2 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 1 (kummerDouble (d : ℤ) w) =
          ((-588) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 2) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-84) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 3) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          (126 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 3 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-552) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          (354 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 2 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-836) * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-625) * (d : ℤ) ^ 0 * w.1 ^ 4 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) := by
        simp only [ns1_2]; ring
      have h3 : ns1_3 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 2 (kummerDouble (d : ℤ) w) =
          (752 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 3 * w.2.2.2 ^ 1) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (1048 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 2) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          ((-74) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 4 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (472 * (d : ℤ) ^ 2 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 3) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (104 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 2 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (648 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) := by
        simp only [ns1_3]; ring
      have h4 : ns1_4 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 3 (kummerDouble (d : ℤ) w) =
          (256 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 4 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (512 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 2 * w.2.2.2 ^ 1) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (256 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (1280 * (d : ℤ) ^ 2 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 2) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          ((-320) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 3 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (1856 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (832 * (d : ℤ) ^ 1 * w.1 ^ 3 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1) * kummerCoord 3 (kummerDouble (d : ℤ) w) := by
        simp only [ns1_4]; ring
      rw [h1, h2, h3, h4]
      refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_ <;>
        · repeat apply dvd_add
          all_goals
            apply kummer_ns_term_pow_dvd hp hd
            dsimp only [M, M', e] at h5q_le
            try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]
            linarith only [h5q_le]
    have hne : (625 : ℤ) * w.1 ^ 8 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 8 hi_ne)
    have hq_le := le_factorization_of_int_pow_dvd hp hne hdvd
    rw [Int.natAbs_mul, Int.natAbs_pow,
      Nat.factorization_mul (by norm_num) (pow_ne_zero 8 (Int.natAbs_ne_zero.mpr hi_ne)),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hq_le
    change q ≤ (625 : ℕ).factorization p + 8 * w.1.natAbs.factorization p at hq_le
    omega
  · -- i = 1: 625 * d * w₂^8
    change w.2.1 ≠ 0 at hi_ne
    change M = 5 * w.2.1.natAbs.factorization p + 1 * e at hi_eq
    set q : ℕ := (4 * M + M' - 4 * e + 4) / 5
    have h5q_ge : 4 * M + M' ≤ 5 * q + 4 * e := by omega
    have h5q_le : 5 * q + 4 * e ≤ 4 * M + M' + 4 := by omega
    have hdvd : ((p : ℤ) ^ q) ∣ (625 : ℤ) * (d : ℤ) * w.2.1 ^ 8 := by
      rw [hns2, hD_coord0, hD_coord1, hD_coord2, hD_coord3]
      have h1 : ns2_1 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 0 (kummerDouble (d : ℤ) w) =
          ((-168) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 3 * w.2.2.2 ^ 1) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          ((-708) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 2) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (625 * (d : ℤ) ^ 0 * w.1 ^ 0 * w.2.1 ^ 4 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (252 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 3) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (836 * (d : ℤ) ^ 0 * w.1 ^ 1 * w.2.1 ^ 2 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (588 * (d : ℤ) ^ 0 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          ((-552) * (d : ℤ) ^ 0 * w.1 ^ 2 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1) * kummerCoord 0 (kummerDouble (d : ℤ) w) := by
        simp only [ns2_1]; ring
      have h2 : ns2_2 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 1 (kummerDouble (d : ℤ) w) =
          ((-336) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 4 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-2880) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 2 * w.2.2.2 ^ 1) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-864) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          (2016 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 2) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-256) * (d : ℤ) ^ 0 * w.1 ^ 1 * w.2.1 ^ 3 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          (576 * (d : ℤ) ^ 0 * w.1 ^ 2 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) := by
        simp only [ns2_2]; ring
      have h3 : ns2_3 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 2 (kummerDouble (d : ℤ) w) =
          (816 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 4) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (96 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 3 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          ((-2080) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (1056 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 1) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          ((-1248) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          ((-128) * (d : ℤ) ^ 0 * w.1 ^ 2 * w.2.1 ^ 2 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (288 * (d : ℤ) ^ 0 * w.1 ^ 3 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) := by
        simp only [ns2_3]; ring
      have h4 : ns2_4 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 3 (kummerDouble (d : ℤ) w) =
          ((-3264) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 3) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          ((-896) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          ((-480) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 3 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          ((-768) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 3 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          ((-3456) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (1440 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2) * kummerCoord 3 (kummerDouble (d : ℤ) w) := by
        simp only [ns2_4]; ring
      rw [h1, h2, h3, h4]
      refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_ <;>
        · repeat apply dvd_add
          all_goals
            apply kummer_ns_term_pow_dvd hp hd
            dsimp only [M, M', e] at h5q_le
            try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]
            linarith only [h5q_le]
    have hne : (625 : ℤ) * (d : ℤ) * w.2.1 ^ 8 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (pow_ne_zero 8 hi_ne)
    have hq_le := le_factorization_of_int_pow_dvd hp hne hdvd
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow,
      Nat.factorization_mul (mul_ne_zero (by norm_num) (by omega)) (pow_ne_zero 8 (Int.natAbs_ne_zero.mpr hi_ne)),
      Finsupp.add_apply, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hq_le
    change q ≤ (625 : ℕ).factorization p + e + 8 * w.2.1.natAbs.factorization p at hq_le
    omega
  · -- i = 2: 1250 * d^3 * w₃^8
    change w.2.2.1 ≠ 0 at hi_ne
    change M = 5 * w.2.2.1.natAbs.factorization p + 2 * e at hi_eq
    set q : ℕ := (4 * M + M' - 2 * e + 4) / 5
    have h5q_ge : 4 * M + M' ≤ 5 * q + 2 * e := by omega
    have h5q_le : 5 * q + 2 * e ≤ 4 * M + M' + 4 := by omega
    have hdvd : ((p : ℤ) ^ q) ∣ (1250 : ℤ) * (d : ℤ) ^ 3 * w.2.2.1 ^ 8 := by
      rw [hns3, hD_coord0, hD_coord1, hD_coord2, hD_coord3]
      have h1 : ns3_1 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 0 (kummerDouble (d : ℤ) w) =
          (63 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 4) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          ((-146) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 3 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (36 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (402 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 1) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          ((-126) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (63 * (d : ℤ) ^ 0 * w.1 ^ 2 * w.2.1 ^ 2 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          ((-18) * (d : ℤ) ^ 0 * w.1 ^ 3 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) := by
        simp only [ns3_1]; ring
      have h2 : ns3_2 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 1 (kummerDouble (d : ℤ) w) =
          ((-408) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 3) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-194) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-252) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 3 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          (288 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 3 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-180) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          (126 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2) * kummerCoord 1 (kummerDouble (d : ℤ) w) := by
        simp only [ns3_2]; ring
      have h3 : ns3_3 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 2 (kummerDouble (d : ℤ) w) =
          ((-472) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 2) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (336 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 3) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (192 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 3 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (296 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          ((-336) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 2 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (96 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1) * kummerCoord 2 (kummerDouble (d : ℤ) w) := by
        simp only [ns3_3]; ring
      have h4 : ns3_4 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 3 (kummerDouble (d : ℤ) w) =
          ((-248) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 3 * w.2.2.2 ^ 1) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (36 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 2) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          ((-21) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 4 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          ((-252) * (d : ℤ) ^ 2 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 3) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          ((-468) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 2 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (180 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) := by
        simp only [ns3_4]; ring
      rw [h1, h2, h3, h4]
      refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_ <;>
        · repeat apply dvd_add
          all_goals
            apply kummer_ns_term_pow_dvd hp hd
            dsimp only [M, M', e] at h5q_le
            try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]
            linarith only [h5q_le]
    have hne : (1250 : ℤ) * (d : ℤ) ^ 3 * w.2.2.1 ^ 8 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (by positivity))) (pow_ne_zero 8 hi_ne)
    have hq_le := le_factorization_of_int_pow_dvd hp hne hdvd
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast,
      Nat.factorization_mul (mul_ne_zero (by norm_num) (pow_ne_zero 3 (by omega)))
        (pow_ne_zero 8 (Int.natAbs_ne_zero.mpr hi_ne)),
      Finsupp.add_apply, Nat.factorization_mul (by norm_num) (pow_ne_zero 3 (by omega)),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hq_le
    change q ≤ (1250 : ℕ).factorization p + 3 * e + 8 * w.2.2.1.natAbs.factorization p at hq_le
    omega
  · -- i = 3: 625 * d^5 * w₄^8
    change w.2.2.2 ≠ 0 at hi_ne
    change M = 5 * w.2.2.2.natAbs.factorization p + 3 * e at hi_eq
    set q : ℕ := (4 * M + M' + 4) / 5
    have h5q_ge : 4 * M + M' ≤ 5 * q := by omega
    have h5q_le : 5 * q ≤ 4 * M + M' + 4 := by omega
    have hdvd : ((p : ℤ) ^ q) ∣ (625 : ℤ) * (d : ℤ) ^ 5 * w.2.2.2 ^ 8 := by
      rw [hns4, hD_coord0, hD_coord1, hD_coord2, hD_coord3]
      have h1 : ns4_1 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 0 (kummerDouble (d : ℤ) w) =
          (72 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 2) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (80 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 3) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (72 * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 3 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          (36 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          ((-216) * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1) * kummerCoord 0 (kummerDouble (d : ℤ) w) +
          ((-15) * (d : ℤ) ^ 0 * w.1 ^ 4 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 0 (kummerDouble (d : ℤ) w) := by
        simp only [ns4_1]; ring
      have h2 : ns4_2 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 1 (kummerDouble (d : ℤ) w) =
          (384 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 2) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-36) * (d : ℤ) ^ 1 * w.1 ^ 0 * w.2.1 ^ 4 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          (128 * (d : ℤ) ^ 2 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 3) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          (144 * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 2 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) +
          ((-144) * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 0) * kummerCoord 1 (kummerDouble (d : ℤ) w) := by
        simp only [ns4_2]; ring
      have h3 : ns4_3 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 2 (kummerDouble (d : ℤ) w) =
          ((-252) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 4 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          ((-408) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 2 * w.2.2.2 ^ 1) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          ((-16) * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (712 * (d : ℤ) ^ 2 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 2) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          ((-84) * (d : ℤ) ^ 1 * w.1 ^ 1 * w.2.1 ^ 3 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          ((-84) * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 1 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 2 (kummerDouble (d : ℤ) w) +
          (60 * (d : ℤ) ^ 1 * w.1 ^ 3 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 1) * kummerCoord 2 (kummerDouble (d : ℤ) w) := by
        simp only [ns4_3]; ring
      have h4 : ns4_4 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 * kummerCoord 3 (kummerDouble (d : ℤ) w) =
          (625 * (d : ℤ) ^ 3 * w.1 ^ 0 * w.2.1 ^ 0 * w.2.2.1 ^ 0 * w.2.2.2 ^ 4) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (126 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 1 * w.2.2.1 ^ 3 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (276 * (d : ℤ) ^ 2 * w.1 ^ 0 * w.2.1 ^ 2 * w.2.2.1 ^ 1 * w.2.2.2 ^ 1) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (354 * (d : ℤ) ^ 2 * w.1 ^ 1 * w.2.1 ^ 0 * w.2.2.1 ^ 2 * w.2.2.2 ^ 1) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (418 * (d : ℤ) ^ 2 * w.1 ^ 1 * w.2.1 ^ 1 * w.2.2.1 ^ 0 * w.2.2.2 ^ 2) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          (147 * (d : ℤ) ^ 1 * w.1 ^ 2 * w.2.1 ^ 2 * w.2.2.1 ^ 0 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) +
          ((-42) * (d : ℤ) ^ 1 * w.1 ^ 3 * w.2.1 ^ 0 * w.2.2.1 ^ 1 * w.2.2.2 ^ 0) * kummerCoord 3 (kummerDouble (d : ℤ) w) := by
        simp only [ns4_4]; ring
      rw [h1, h2, h3, h4]
      refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_ <;>
        · repeat apply dvd_add
          all_goals
            apply kummer_ns_term_pow_dvd hp hd
            dsimp only [M, M', e] at h5q_le
            try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]
            linarith only [h5q_le]
    have hne : (625 : ℤ) * (d : ℤ) ^ 5 * w.2.2.2 ^ 8 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 (by positivity))) (pow_ne_zero 8 hi_ne)
    have hq_le := le_factorization_of_int_pow_dvd hp hne hdvd
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast,
      Nat.factorization_mul (mul_ne_zero (by norm_num) (pow_ne_zero 5 (by omega)))
        (pow_ne_zero 8 (Int.natAbs_ne_zero.mpr hi_ne)),
      Finsupp.add_apply, Nat.factorization_mul (by norm_num) (pow_ne_zero 5 (by omega)),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hq_le
    change q ≤ (625 : ℕ).factorization p + 5 * e + 8 * w.2.2.2.natAbs.factorization p at hq_le
    omega

/-- 가중 동차성 ($d = 1$로의 아르키메데스 환원): $y_j = d^{(j-1)/5} w_j$. -/
private lemma kummerArchNorm_duplication_bounds {d : ℕ} (hd : 1 ≤ d)
    {w : ℤ × ℤ × ℤ × ℤ} (hon : kummerQuarticPt (d : ℤ) w = 0) (hw : w ≠ (0, 0, 0, 0)) :
    (625 / 26673 : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 5) * kummerArchNorm d w ^ 4 ≤
      kummerArchNorm d (kummerDouble (d : ℤ) w) ∧
    kummerArchNorm d (kummerDouble (d : ℤ) w) ≤
      33 * (d : ℝ) ^ ((1 : ℝ) / 5) * kummerArchNorm d w ^ 4 := by
  set α : ℝ := (d : ℝ) ^ ((1 : ℝ) / 5)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hd_pos _
  have hα5 : α ^ 5 = (d : ℝ) := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
    norm_num
  have hα2 : α ^ 2 = (d : ℝ) ^ ((2 : ℝ) / 5) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  have hα3 : α ^ 3 = (d : ℝ) ^ ((3 : ℝ) / 5) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  set y₁ : ℝ := (w.1 : ℝ)
  set y₂ : ℝ := α * (w.2.1 : ℝ)
  set y₃ : ℝ := α ^ 2 * (w.2.2.1 : ℝ)
  set y₄ : ℝ := α ^ 3 * (w.2.2.2 : ℝ)
  set M : ℝ := kummerArchNorm d w
  have hM_pos : 0 < M := kummerArchNorm_pos hd hw
  have hy1 : |y₁| ≤ M := by
    have h := kummerArchNorm_ge_coord d w 0
    simpa [y₁, M, kummerCoord] using h
  have hy2 : |y₂| ≤ M := by
    have h := kummerArchNorm_ge_coord d w 1
    change α * |(w.2.1 : ℝ)| ≤ M at h
    dsimp only [y₂]; rw [abs_mul, abs_of_pos hα_pos]; exact h
  have hy3 : |y₃| ≤ M := by
    have h := kummerArchNorm_ge_coord d w 2
    change (d : ℝ) ^ ((2 : ℝ) / 5) * |(w.2.2.1 : ℝ)| ≤ M at h
    dsimp only [y₃]; rw [abs_mul, abs_of_pos (pow_pos hα_pos 2), hα2]; exact h
  have hy4 : |y₄| ≤ M := by
    have h := kummerArchNorm_ge_coord d w 3
    change (d : ℝ) ^ ((3 : ℝ) / 5) * |(w.2.2.2 : ℝ)| ≤ M at h
    dsimp only [y₄]; rw [abs_mul, abs_of_pos (pow_pos hα_pos 3), hα3]; exact h
  -- Express `kummerDouble` at `d` via `d = 1` at `(y₁, y₂, y₃, y₄)`!
  set D1y : ℝ := kummerDouble1 1 y₁ y₂ y₃ y₄
  set D2y : ℝ := kummerDouble2 1 y₁ y₂ y₃ y₄
  set D3y : ℝ := kummerDouble3 1 y₁ y₂ y₃ y₄
  set D4y : ℝ := kummerDouble4 1 y₁ y₂ y₃ y₄
  have hK1_zero : kummerQuartic 1 y₁ y₂ y₃ y₄ = 0 := by
    have hcast : kummerQuartic (d : ℝ) (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2.1 : ℝ) (w.2.2.2 : ℝ) = 0 := by
      have h := congrArg (Int.cast : ℤ → ℝ) hon
      simpa [kummerQuarticPt, kummerQuartic] using h
    have hrel : kummerQuartic 1 y₁ y₂ y₃ y₄ =
        α ^ 3 * kummerQuartic (α ^ 5) (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2.1 : ℝ) (w.2.2.2 : ℝ) := by
      simp only [kummerQuartic, y₁, y₂, y₃, y₄]; ring
    rw [hrel, hα5, hcast, mul_zero]
  have hD1_eq : ((kummerDouble1 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ) = α * D1y := by
    have hrel : kummerDouble1 (α ^ 5) (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2.1 : ℝ) (w.2.2.2 : ℝ) = α * D1y := by
      simp only [D1y, kummerDouble1, y₁, y₂, y₃, y₄]; ring
    rw [← hrel, hα5]; simp [kummerDouble1]
  have hD2_eq : α * ((kummerDouble2 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ) = α * D2y := by
    have hrel : α * kummerDouble2 (α ^ 5) (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2.1 : ℝ) (w.2.2.2 : ℝ) = α * D2y := by
      simp only [D2y, kummerDouble2, y₁, y₂, y₃, y₄]; ring
    rw [← hrel, hα5]; simp [kummerDouble2]
  have hD3_eq : α ^ 2 * ((kummerDouble3 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ) = α * D3y := by
    have hrel : α ^ 2 * kummerDouble3 (α ^ 5) (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2.1 : ℝ) (w.2.2.2 : ℝ) = α * D3y := by
      simp only [D3y, kummerDouble3, y₁, y₂, y₃, y₄]; ring
    rw [← hrel, hα5]; simp [kummerDouble3]
  have hD4_eq : α ^ 3 * ((kummerDouble4 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ) = α * D4y := by
    have hrel : α ^ 3 * kummerDouble4 (α ^ 5) (w.1 : ℝ) (w.2.1 : ℝ) (w.2.2.1 : ℝ) (w.2.2.2 : ℝ) = α * D4y := by
      simp only [D4y, kummerDouble4, y₁, y₂, y₃, y₄]; ring
    rw [← hrel, hα5]; simp [kummerDouble4]
  set MD : ℝ := max (max |D1y| |D2y|) (max |D3y| |D4y|)
  have harchD_eq : kummerArchNorm d (kummerDouble (d : ℤ) w) = α * MD := by
    simp only [kummerArchNorm, kummerDouble, MD, ← hα2, ← hα3]
    have h1 : |((kummerDouble1 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ)| = α * |D1y| := by
      rw [hD1_eq, abs_mul, abs_of_pos hα_pos]
    have h2 : α * |((kummerDouble2 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ)| = α * |D2y| := by
      rw [← abs_of_pos hα_pos, ← abs_mul, hD2_eq, abs_mul, abs_of_pos hα_pos]
    have h3 : α ^ 2 * |((kummerDouble3 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ)| = α * |D3y| := by
      rw [← abs_of_pos (pow_pos hα_pos 2), ← abs_mul, hD3_eq, abs_mul, abs_of_pos hα_pos]
    have h4 : α ^ 3 * |((kummerDouble4 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ)| = α * |D4y| := by
      rw [← abs_of_pos (pow_pos hα_pos 3), ← abs_mul, hD4_eq, abs_mul, abs_of_pos hα_pos]
    change max (max |((kummerDouble1 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ)|
        (α * |((kummerDouble2 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ)|))
      (max (α ^ 2 * |((kummerDouble3 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ)|)
        (α ^ 3 * |((kummerDouble4 (d : ℤ) w.1 w.2.1 w.2.2.1 w.2.2.2 : ℤ) : ℝ)|)) = _
    rw [h1, h2, h3, h4, mul_max_of_nonneg _ _ hα_pos.le, mul_max_of_nonneg _ _ hα_pos.le,
      mul_max_of_nonneg _ _ hα_pos.le]
  -- Helper for degree-4 monomial triangle bound
  have hmon4 : ∀ (a b c e : ℝ), |a| ≤ M → |b| ≤ M → |c| ≤ M → |e| ≤ M → |a * b * c * e| ≤ M ^ 4 := by
    intro a b c e ha hb hc he
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := mul_le_mul ha hb (abs_nonneg b) hM_pos.le
    have h2 := mul_le_mul h1 hc (abs_nonneg c) (mul_nonneg hM_pos.le hM_pos.le)
    have h3 := mul_le_mul h2 he (abs_nonneg e) (mul_nonneg (mul_nonneg hM_pos.le hM_pos.le) hM_pos.le)
    have h4 : M * M * M * M = M ^ 4 := by ring
    linarith only [h3, h4]
  have hpow4 : ∀ (a : ℝ), |a| ≤ M → |a ^ 4| ≤ M ^ 4 := fun a ha => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg a) ha 4
  have hpow3 : ∀ (a b : ℝ), |a| ≤ M → |b| ≤ M → |a ^ 3 * b| ≤ M ^ 4 := fun a b ha hb => by
    rw [show a ^ 3 * b = a * a * a * b by ring]; exact hmon4 a a a b ha ha ha hb
  have hpow22 : ∀ (a b : ℝ), |a| ≤ M → |b| ≤ M → |a ^ 2 * b ^ 2| ≤ M ^ 4 := fun a b ha hb => by
    rw [show a ^ 2 * b ^ 2 = a * a * b * b by ring]; exact hmon4 a a b b ha ha hb hb
  have hpow211 : ∀ (a b c : ℝ), |a| ≤ M → |b| ≤ M → |c| ≤ M → |a ^ 2 * b * c| ≤ M ^ 4 := fun a b c ha hb hc => by
    rw [show a ^ 2 * b * c = a * a * b * c by ring]; exact hmon4 a a b c ha ha hb hc
  have hterm : ∀ (k : ℝ) (t : ℝ), |t| ≤ M ^ 4 → |k * t| ≤ |k| * M ^ 4 := fun k t ht => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg k)
  have hM4_nn : 0 ≤ M ^ 4 := pow_nonneg hM_pos.le 4
  -- Tiny triangle-sum helpers (0-context `linarith only`!)
  have htri7 : ∀ (t₁ t₂ t₃ t₄ t₅ t₆ t₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ),
      |t₁| ≤ b₁ → |t₂| ≤ b₂ → |t₃| ≤ b₃ → |t₄| ≤ b₄ → |t₅| ≤ b₅ → |t₆| ≤ b₆ → |t₇| ≤ b₇ →
      |t₁ + t₂ + t₃ + t₄ + t₅ + t₆ + t₇| ≤ b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ := by
    intro t₁ t₂ t₃ t₄ t₅ t₆ t₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ h1 h2 h3 h4 h5 h6 h7
    linarith only [h1, h2, h3, h4, h5, h6, h7,
      abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅ + t₆) t₇, abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅) t₆,
      abs_add_le (t₁ + t₂ + t₃ + t₄) t₅, abs_add_le (t₁ + t₂ + t₃) t₄,
      abs_add_le (t₁ + t₂) t₃, abs_add_le t₁ t₂]
  have htri6 : ∀ (t₁ t₂ t₃ t₄ t₅ t₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℝ),
      |t₁| ≤ b₁ → |t₂| ≤ b₂ → |t₃| ≤ b₃ → |t₄| ≤ b₄ → |t₅| ≤ b₅ → |t₆| ≤ b₆ →
      |t₁ + t₂ + t₃ + t₄ + t₅ + t₆| ≤ b₁ + b₂ + b₃ + b₄ + b₅ + b₆ := by
    intro t₁ t₂ t₃ t₄ t₅ t₆ b₁ b₂ b₃ b₄ b₅ b₆ h1 h2 h3 h4 h5 h6
    linarith only [h1, h2, h3, h4, h5, h6,
      abs_add_le (t₁ + t₂ + t₃ + t₄ + t₅) t₆, abs_add_le (t₁ + t₂ + t₃ + t₄) t₅,
      abs_add_le (t₁ + t₂ + t₃) t₄, abs_add_le (t₁ + t₂) t₃, abs_add_le t₁ t₂]
  have htri5 : ∀ (t₁ t₂ t₃ t₄ t₅ b₁ b₂ b₃ b₄ b₅ : ℝ),
      |t₁| ≤ b₁ → |t₂| ≤ b₂ → |t₃| ≤ b₃ → |t₄| ≤ b₄ → |t₅| ≤ b₅ →
      |t₁ + t₂ + t₃ + t₄ + t₅| ≤ b₁ + b₂ + b₃ + b₄ + b₅ := by
    intro t₁ t₂ t₃ t₄ t₅ b₁ b₂ b₃ b₄ b₅ h1 h2 h3 h4 h5
    linarith only [h1, h2, h3, h4, h5,
      abs_add_le (t₁ + t₂ + t₃ + t₄) t₅, abs_add_le (t₁ + t₂ + t₃) t₄,
      abs_add_le (t₁ + t₂) t₃, abs_add_le t₁ t₂]
  -- Upper bound: MD ≤ 33 * M^4
  have hMD_le : MD ≤ 33 * M ^ 4 := by
    have hD1_le : |D1y| ≤ 33 * M ^ 4 := by
      have hexp : D1y = 1 * y₂ ^ 4 + (-4) * (y₂ ^ 2 * y₁ * y₃) + 4 * (y₁ ^ 2 * y₃ ^ 2) +
          8 * (y₁ ^ 2 * y₂ * y₄) + 8 * (y₃ ^ 3 * y₄) + 4 * (y₄ ^ 2 * y₂ * y₃) + 4 * (y₄ ^ 3 * y₁) := by
        simp only [D1y, kummerDouble1]; ring
      rw [hexp]
      have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hterm 1 _ (hpow4 y₂ hy2)) (hterm (-4) _ (hpow211 y₂ y₁ y₃ hy2 hy1 hy3))
        (hterm 4 _ (hpow22 y₁ y₃ hy1 hy3)) (hterm 8 _ (hpow211 y₁ y₂ y₄ hy1 hy2 hy4))
        (hterm 8 _ (hpow3 y₃ y₄ hy3 hy4)) (hterm 4 _ (hpow211 y₄ y₂ y₃ hy4 hy2 hy3))
        (hterm 4 _ (hpow3 y₄ y₁ hy4 hy1))
      refine le_trans h ?_; norm_num; linarith only [hM4_nn]
    have hD2_le : |D2y| ≤ 33 * M ^ 4 := by
      have hexp : D2y = (-1) * y₁ ^ 4 + 4 * (y₁ ^ 2 * y₃ * y₄) + (-2) * (y₂ ^ 2 * y₁ * y₄) +
          2 * (y₂ ^ 3 * y₃) + 8 * (y₃ ^ 2 * y₁ * y₂) + 4 * (y₄ ^ 3 * y₂) + (-4) * (y₃ ^ 2 * y₄ ^ 2) := by
        simp only [D2y, kummerDouble2]; ring
      rw [hexp]
      have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hterm (-1) _ (hpow4 y₁ hy1)) (hterm 4 _ (hpow211 y₁ y₃ y₄ hy1 hy3 hy4))
        (hterm (-2) _ (hpow211 y₂ y₁ y₄ hy2 hy1 hy4)) (hterm 2 _ (hpow3 y₂ y₃ hy2 hy3))
        (hterm 8 _ (hpow211 y₃ y₁ y₂ hy3 hy1 hy2)) (hterm 4 _ (hpow3 y₄ y₂ hy4 hy2))
        (hterm (-4) _ (hpow22 y₃ y₄ hy3 hy4))
      refine le_trans h ?_; norm_num; linarith only [hM4_nn]
    have hD3_le : |D3y| ≤ 33 * M ^ 4 := by
      have hexp : D3y = 2 * (y₁ ^ 3 * y₂) + 3 * (y₂ ^ 2 * y₃ ^ 2) + (-4) * (y₃ ^ 3 * y₁) +
          2 * (y₂ ^ 3 * y₄) + 6 * (y₁ * y₂ * y₃ * y₄) + (-3) * (y₁ ^ 2 * y₄ ^ 2) + 4 * (y₄ ^ 3 * y₃) := by
        simp only [D3y, kummerDouble3]; ring
      rw [hexp]
      have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hterm 2 _ (hpow3 y₁ y₂ hy1 hy2)) (hterm 3 _ (hpow22 y₂ y₃ hy2 hy3))
        (hterm (-4) _ (hpow3 y₃ y₁ hy3 hy1)) (hterm 2 _ (hpow3 y₂ y₄ hy2 hy4))
        (hterm 6 _ (hmon4 y₁ y₂ y₃ y₄ hy1 hy2 hy3 hy4)) (hterm (-3) _ (hpow22 y₁ y₄ hy1 hy4))
        (hterm 4 _ (hpow3 y₄ y₃ hy4 hy3))
      refine le_trans h ?_; norm_num; linarith only [hM4_nn]
    have hD4_le : |D4y| ≤ 33 * M ^ 4 := by
      have hexp : D4y = 1 * (y₁ ^ 2 * y₂ ^ 2) + 2 * (y₁ ^ 3 * y₃) + 2 * (y₃ ^ 3 * y₂) +
          (-4) * (y₂ ^ 2 * y₃ * y₄) + (-2) * (y₃ ^ 2 * y₁ * y₄) + (-2) * (y₄ ^ 2 * y₁ * y₂) + 1 * y₄ ^ 4 := by
        simp only [D4y, kummerDouble4]; ring
      rw [hexp]
      have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (hterm 1 _ (hpow22 y₁ y₂ hy1 hy2)) (hterm 2 _ (hpow3 y₁ y₃ hy1 hy3))
        (hterm 2 _ (hpow3 y₃ y₂ hy3 hy2)) (hterm (-4) _ (hpow211 y₂ y₃ y₄ hy2 hy3 hy4))
        (hterm (-2) _ (hpow211 y₃ y₁ y₄ hy3 hy1 hy4)) (hterm (-2) _ (hpow211 y₄ y₁ y₂ hy4 hy1 hy2))
        (hterm 1 _ (hpow4 y₄ hy4))
      refine le_trans h ?_; norm_num; linarith only [hM4_nn]
    exact max_le (max_le hD1_le hD2_le) (max_le hD3_le hD4_le)
  -- Lower bound: (625 / 26673) * M^4 ≤ MD via the degree-8 Nullstellensatz at `d = 1`!
  have hMD_ge : (625 / 26673 : ℝ) * M ^ 4 ≤ MD := by
    rcases kummerDouble_effective_nullstellensatz_625 (1 : ℝ) y₁ y₂ y₃ y₄ with ⟨hns1, hns2, hns3, hns4⟩
    rw [hK1_zero, mul_zero, add_zero] at hns1 hns2 hns3 hns4
    have hMD_nn : 0 ≤ MD := le_trans (abs_nonneg D1y) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hD1M : |D1y| ≤ MD := le_trans (le_max_left _ _) (le_max_left _ _)
    have hD2M : |D2y| ≤ MD := le_trans (le_max_right _ _) (le_max_left _ _)
    have hD3M : |D3y| ≤ MD := le_trans (le_max_left _ _) (le_max_right _ _)
    have hD4M : |D4y| ≤ MD := le_trans (le_max_right _ _) (le_max_right _ _)
    have hsum4_le : ∀ (a₁ a₂ a₃ a₄ c₁ c₂ c₃ c₄ : ℝ),
        |a₁| ≤ c₁ * M ^ 4 → |a₂| ≤ c₂ * M ^ 4 → |a₃| ≤ c₃ * M ^ 4 → |a₄| ≤ c₄ * M ^ 4 →
        |a₁ * D1y + a₂ * D2y + a₃ * D3y + a₄ * D4y| ≤ (c₁ + c₂ + c₃ + c₄) * M ^ 4 * MD := by
      intro a₁ a₂ a₃ a₄ c₁ c₂ c₃ c₄ ha₁ ha₂ ha₃ ha₄
      have p1 : |a₁ * D1y| ≤ c₁ * M ^ 4 * MD := by rw [abs_mul]; exact mul_le_mul ha₁ hD1M (abs_nonneg _) (le_trans (abs_nonneg _) ha₁)
      have p2 : |a₂ * D2y| ≤ c₂ * M ^ 4 * MD := by rw [abs_mul]; exact mul_le_mul ha₂ hD2M (abs_nonneg _) (le_trans (abs_nonneg _) ha₂)
      have p3 : |a₃ * D3y| ≤ c₃ * M ^ 4 * MD := by rw [abs_mul]; exact mul_le_mul ha₃ hD3M (abs_nonneg _) (le_trans (abs_nonneg _) ha₃)
      have p4 : |a₄ * D4y| ≤ c₄ * M ^ 4 * MD := by rw [abs_mul]; exact mul_le_mul ha₄ hD4M (abs_nonneg _) (le_trans (abs_nonneg _) ha₄)
      have htri := abs_add_le (a₁ * D1y + a₂ * D2y + a₃ * D3y) (a₄ * D4y)
      have htri2 := abs_add_le (a₁ * D1y + a₂ * D2y) (a₃ * D3y)
      have htri3 := abs_add_le (a₁ * D1y) (a₂ * D2y)
      have hdist : (c₁ + c₂ + c₃ + c₄) * M ^ 4 * MD =
          c₁ * M ^ 4 * MD + c₂ * M ^ 4 * MD + c₃ * M ^ 4 * MD + c₄ * M ^ 4 * MD := by ring
      linarith only [p1, p2, p3, p4, htri, htri2, htri3, hdist]
    -- Show `625 * y_i^8 ≤ 26673 * M^4 * MD` for each coordinate attaining `M`!
    have hM_eq : M = max (max |y₁| |y₂|) (max |y₃| |y₄|) := by
      dsimp only [M, kummerArchNorm, y₁, y₂, y₃, y₄]
      rw [abs_mul, abs_of_pos hα_pos, abs_mul, abs_of_pos (pow_pos hα_pos 2),
        abs_mul, abs_of_pos (pow_pos hα_pos 3), hα2, hα3]
    have h625_M8 : 625 * M ^ 8 ≤ 26673 * M ^ 4 * MD := by
      have hcase : M = |y₁| ∨ M = |y₂| ∨ M = |y₃| ∨ M = |y₄| := by
        rw [hM_eq]
        rcases max_choice (max |y₁| |y₂|) (max |y₃| |y₄|) with h | h
        · rw [h]; rcases max_choice |y₁| |y₂| with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
        · rw [h]; rcases max_choice |y₃| |y₄| with h1 | h1
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr h1))
      have hM4MD_nn : 0 ≤ M ^ 4 * MD := mul_nonneg hM4_nn hMD_nn
      rcases hcase with hM1 | hM2 | hM3 | hM4
      · -- M = |y₁|, L1 = 13375 ≤ 26673
        have b1 : |ns1_1 1 y₁ y₂ y₃ y₄| ≤ 1800 * M ^ 4 := by
          have hexp : ns1_1 1 y₁ y₂ y₃ y₄ = (-712) * (y₄ ^ 3 * y₃) + (-30) * (y₂ ^ 2 * y₃ ^ 2) +
              148 * (y₂ ^ 3 * y₄) + 520 * (y₃ ^ 3 * y₁) + 84 * (y₁ * y₂ * y₃ * y₄) +
              166 * (y₁ ^ 2 * y₄ ^ 2) + (-140) * (y₁ ^ 3 * y₂) := by simp only [ns1_1]; ring
          rw [hexp]
          have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hterm (-712) _ (hpow3 y₄ y₃ hy4 hy3)) (hterm (-30) _ (hpow22 y₂ y₃ hy2 hy3))
            (hterm 148 _ (hpow3 y₂ y₄ hy2 hy4)) (hterm 520 _ (hpow3 y₃ y₁ hy3 hy1))
            (hterm 84 _ (hmon4 y₁ y₂ y₃ y₄ hy1 hy2 hy3 hy4)) (hterm 166 _ (hpow22 y₁ y₄ hy1 hy4))
            (hterm (-140) _ (hpow3 y₁ y₂ hy1 hy2))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b2 : |ns1_2 1 y₁ y₂ y₃ y₄| ≤ 3165 * M ^ 4 := by
          have hexp : ns1_2 1 y₁ y₂ y₃ y₄ = (-588) * (y₃ ^ 2 * y₄ ^ 2) + (-84) * (y₄ ^ 3 * y₂) +
              126 * (y₂ ^ 3 * y₃) + (-552) * (y₃ ^ 2 * y₁ * y₂) + 354 * (y₂ ^ 2 * y₁ * y₄) +
              (-836) * (y₁ ^ 2 * y₃ * y₄) + (-625) * y₁ ^ 4 := by simp only [ns1_2]; ring
          rw [hexp]
          have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hterm (-588) _ (hpow22 y₃ y₄ hy3 hy4)) (hterm (-84) _ (hpow3 y₄ y₂ hy4 hy2))
            (hterm 126 _ (hpow3 y₂ y₃ hy2 hy3)) (hterm (-552) _ (hpow211 y₃ y₁ y₂ hy3 hy1 hy2))
            (hterm 354 _ (hpow211 y₂ y₁ y₄ hy2 hy1 hy4)) (hterm (-836) _ (hpow211 y₁ y₃ y₄ hy1 hy3 hy4))
            (hterm (-625) _ (hpow4 y₁ hy1))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b3 : |ns1_3 1 y₁ y₂ y₃ y₄| ≤ 3098 * M ^ 4 := by
          have hexp : ns1_3 1 y₁ y₂ y₃ y₄ = 752 * (y₃ ^ 3 * y₄) + 1048 * (y₄ ^ 2 * y₂ * y₃) +
              (-74) * y₂ ^ 4 + 472 * (y₄ ^ 3 * y₁) + 104 * (y₂ ^ 2 * y₁ * y₃) +
              648 * (y₁ ^ 2 * y₃ ^ 2) := by simp only [ns1_3]; ring
          rw [hexp]
          have h := htri6 _ _ _ _ _ _ _ _ _ _ _ _
            (hterm 752 _ (hpow3 y₃ y₄ hy3 hy4)) (hterm 1048 _ (hpow211 y₄ y₂ y₃ hy4 hy2 hy3))
            (hterm (-74) _ (hpow4 y₂ hy2)) (hterm 472 _ (hpow3 y₄ y₁ hy4 hy1))
            (hterm 104 _ (hpow211 y₂ y₁ y₃ hy2 hy1 hy3)) (hterm 648 _ (hpow22 y₁ y₃ hy1 hy3))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b4 : |ns1_4 1 y₁ y₂ y₃ y₄| ≤ 5312 * M ^ 4 := by
          have hexp : ns1_4 1 y₁ y₂ y₃ y₄ = 256 * y₃ ^ 4 + 512 * (y₃ ^ 2 * y₂ * y₄) +
              256 * (y₂ ^ 2 * y₄ ^ 2) + 1280 * (y₄ ^ 2 * y₁ * y₃) + (-320) * (y₂ ^ 3 * y₁) +
              1856 * (y₁ ^ 2 * y₂ * y₃) + 832 * (y₁ ^ 3 * y₄) := by simp only [ns1_4]; ring
          rw [hexp]
          have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hterm 256 _ (hpow4 y₃ hy3)) (hterm 512 _ (hpow211 y₃ y₂ y₄ hy3 hy2 hy4))
            (hterm 256 _ (hpow22 y₂ y₄ hy2 hy4)) (hterm 1280 _ (hpow211 y₄ y₁ y₃ hy4 hy1 hy3))
            (hterm (-320) _ (hpow3 y₂ y₁ hy2 hy1)) (hterm 1856 _ (hpow211 y₁ y₂ y₃ hy1 hy2 hy3))
            (hterm 832 _ (hpow3 y₁ y₄ hy1 hy4))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have htot := hsum4_le _ _ _ _ 1800 3165 3098 5312 b1 b2 b3 b4
        have hLHS : 625 * M ^ 8 = |625 * y₁ ^ 8| := by
          rw [hM1, ← abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 625)]
        rw [hLHS, hns1]
        change |ns1_1 1 y₁ y₂ y₃ y₄ * D1y + ns1_2 1 y₁ y₂ y₃ y₄ * D2y +
          ns1_3 1 y₁ y₂ y₃ y₄ * D3y + ns1_4 1 y₁ y₂ y₃ y₄ * D4y| ≤ _
        linarith only [htot, hM4MD_nn]
      · -- M = |y₂|, L1 = 26673
        have b1 : |ns2_1 1 y₁ y₂ y₃ y₄| ≤ 3729 * M ^ 4 := by
          have hexp : ns2_1 1 y₁ y₂ y₃ y₄ = (-168) * (y₃ ^ 3 * y₄) + (-708) * (y₄ ^ 2 * y₂ * y₃) +
              625 * y₂ ^ 4 + 252 * (y₄ ^ 3 * y₁) + 836 * (y₂ ^ 2 * y₁ * y₃) +
              588 * (y₁ ^ 2 * y₃ ^ 2) + (-552) * (y₁ ^ 2 * y₂ * y₄) := by simp only [ns2_1]; ring
          rw [hexp]
          have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hterm (-168) _ (hpow3 y₃ y₄ hy3 hy4)) (hterm (-708) _ (hpow211 y₄ y₂ y₃ hy4 hy2 hy3))
            (hterm 625 _ (hpow4 y₂ hy2)) (hterm 252 _ (hpow3 y₄ y₁ hy4 hy1))
            (hterm 836 _ (hpow211 y₂ y₁ y₃ hy2 hy1 hy3)) (hterm 588 _ (hpow22 y₁ y₃ hy1 hy3))
            (hterm (-552) _ (hpow211 y₁ y₂ y₄ hy1 hy2 hy4))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b2 : |ns2_2 1 y₁ y₂ y₃ y₄| ≤ 6928 * M ^ 4 := by
          have hexp : ns2_2 1 y₁ y₂ y₃ y₄ = (-336) * y₃ ^ 4 + (-2880) * (y₃ ^ 2 * y₂ * y₄) +
              (-864) * (y₂ ^ 2 * y₄ ^ 2) + 2016 * (y₄ ^ 2 * y₁ * y₃) + (-256) * (y₂ ^ 3 * y₁) +
              576 * (y₁ ^ 2 * y₂ * y₃) := by simp only [ns2_2]; ring
          rw [hexp]
          have h := htri6 _ _ _ _ _ _ _ _ _ _ _ _
            (hterm (-336) _ (hpow4 y₃ hy3)) (hterm (-2880) _ (hpow211 y₃ y₂ y₄ hy3 hy2 hy4))
            (hterm (-864) _ (hpow22 y₂ y₄ hy2 hy4)) (hterm 2016 _ (hpow211 y₄ y₁ y₃ hy4 hy1 hy3))
            (hterm (-256) _ (hpow3 y₂ y₁ hy2 hy1)) (hterm 576 _ (hpow211 y₁ y₂ y₃ hy1 hy2 hy3))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b3 : |ns2_3 1 y₁ y₂ y₃ y₄| ≤ 5712 * M ^ 4 := by
          have hexp : ns2_3 1 y₁ y₂ y₃ y₄ = 816 * y₄ ^ 4 + 96 * (y₃ ^ 3 * y₂) +
              (-2080) * (y₂ ^ 2 * y₃ * y₄) + 1056 * (y₃ ^ 2 * y₁ * y₄) + (-1248) * (y₄ ^ 2 * y₁ * y₂) +
              (-128) * (y₁ ^ 2 * y₂ ^ 2) + 288 * (y₁ ^ 3 * y₃) := by simp only [ns2_3]; ring
          rw [hexp]
          have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hterm 816 _ (hpow4 y₄ hy4)) (hterm 96 _ (hpow3 y₃ y₂ hy3 hy2))
            (hterm (-2080) _ (hpow211 y₂ y₃ y₄ hy2 hy3 hy4)) (hterm 1056 _ (hpow211 y₃ y₁ y₄ hy3 hy1 hy4))
            (hterm (-1248) _ (hpow211 y₄ y₁ y₂ hy4 hy1 hy2)) (hterm (-128) _ (hpow22 y₁ y₂ hy1 hy2))
            (hterm 288 _ (hpow3 y₁ y₃ hy1 hy3))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b4 : |ns2_4 1 y₁ y₂ y₃ y₄| ≤ 10304 * M ^ 4 := by
          have hexp : ns2_4 1 y₁ y₂ y₃ y₄ = (-3264) * (y₄ ^ 3 * y₃) + (-896) * (y₂ ^ 2 * y₃ ^ 2) +
              (-480) * (y₂ ^ 3 * y₄) + (-768) * (y₃ ^ 3 * y₁) + (-3456) * (y₁ * y₂ * y₃ * y₄) +
              1440 * (y₁ ^ 2 * y₄ ^ 2) := by simp only [ns2_4]; ring
          rw [hexp]
          have h := htri6 _ _ _ _ _ _ _ _ _ _ _ _
            (hterm (-3264) _ (hpow3 y₄ y₃ hy4 hy3)) (hterm (-896) _ (hpow22 y₂ y₃ hy2 hy3))
            (hterm (-480) _ (hpow3 y₂ y₄ hy2 hy4)) (hterm (-768) _ (hpow3 y₃ y₁ hy3 hy1))
            (hterm (-3456) _ (hmon4 y₁ y₂ y₃ y₄ hy1 hy2 hy3 hy4)) (hterm 1440 _ (hpow22 y₁ y₄ hy1 hy4))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have htot := hsum4_le _ _ _ _ 3729 6928 5712 10304 b1 b2 b3 b4
        have hLHS : 625 * M ^ 8 = |625 * 1 * y₂ ^ 8| := by
          rw [hM2, mul_one, ← abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 625)]
        rw [hLHS, hns2]
        change |ns2_1 1 y₁ y₂ y₃ y₄ * D1y + ns2_2 1 y₁ y₂ y₃ y₄ * D2y +
          ns2_3 1 y₁ y₂ y₃ y₄ * D3y + ns2_4 1 y₁ y₂ y₃ y₄ * D4y| ≤ _
        linarith only [htot, hM4MD_nn]
      · -- M = |y₃|, 1250 * M^8 ≤ 5235 * M^4 * MD ⇒ 625 * M^8 ≤ 26673 * M^4 * MD
        have b1 : |ns3_1 1 y₁ y₂ y₃ y₄| ≤ 854 * M ^ 4 := by
          have hexp : ns3_1 1 y₁ y₂ y₃ y₄ = 63 * y₄ ^ 4 + (-146) * (y₃ ^ 3 * y₂) +
              36 * (y₂ ^ 2 * y₃ * y₄) + 402 * (y₃ ^ 2 * y₁ * y₄) + (-126) * (y₄ ^ 2 * y₁ * y₂) +
              63 * (y₁ ^ 2 * y₂ ^ 2) + (-18) * (y₁ ^ 3 * y₃) := by simp only [ns3_1]; ring
          rw [hexp]
          have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hterm 63 _ (hpow4 y₄ hy4)) (hterm (-146) _ (hpow3 y₃ y₂ hy3 hy2))
            (hterm 36 _ (hpow211 y₂ y₃ y₄ hy2 hy3 hy4)) (hterm 402 _ (hpow211 y₃ y₁ y₄ hy3 hy1 hy4))
            (hterm (-126) _ (hpow211 y₄ y₁ y₂ hy4 hy1 hy2)) (hterm 63 _ (hpow22 y₁ y₂ hy1 hy2))
            (hterm (-18) _ (hpow3 y₁ y₃ hy1 hy3))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b2 : |ns3_2 1 y₁ y₂ y₃ y₄| ≤ 1448 * M ^ 4 := by
          have hexp : ns3_2 1 y₁ y₂ y₃ y₄ = (-408) * (y₄ ^ 3 * y₃) + (-194) * (y₂ ^ 2 * y₃ ^ 2) +
              (-252) * (y₂ ^ 3 * y₄) + 288 * (y₃ ^ 3 * y₁) + (-180) * (y₁ * y₂ * y₃ * y₄) +
              126 * (y₁ ^ 2 * y₄ ^ 2) := by simp only [ns3_2]; ring
          rw [hexp]
          have h := htri6 _ _ _ _ _ _ _ _ _ _ _ _
            (hterm (-408) _ (hpow3 y₄ y₃ hy4 hy3)) (hterm (-194) _ (hpow22 y₂ y₃ hy2 hy3))
            (hterm (-252) _ (hpow3 y₂ y₄ hy2 hy4)) (hterm 288 _ (hpow3 y₃ y₁ hy3 hy1))
            (hterm (-180) _ (hmon4 y₁ y₂ y₃ y₄ hy1 hy2 hy3 hy4)) (hterm 126 _ (hpow22 y₁ y₄ hy1 hy4))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b3 : |ns3_3 1 y₁ y₂ y₃ y₄| ≤ 1728 * M ^ 4 := by
          have hexp : ns3_3 1 y₁ y₂ y₃ y₄ = (-472) * (y₃ ^ 2 * y₄ ^ 2) + 336 * (y₄ ^ 3 * y₂) +
              192 * (y₂ ^ 3 * y₃) + 296 * (y₃ ^ 2 * y₁ * y₂) + (-336) * (y₂ ^ 2 * y₁ * y₄) +
              96 * (y₁ ^ 2 * y₃ * y₄) := by simp only [ns3_3]; ring
          rw [hexp]
          have h := htri6 _ _ _ _ _ _ _ _ _ _ _ _
            (hterm (-472) _ (hpow22 y₃ y₄ hy3 hy4)) (hterm 336 _ (hpow3 y₄ y₂ hy4 hy2))
            (hterm 192 _ (hpow3 y₂ y₃ hy2 hy3)) (hterm 296 _ (hpow211 y₃ y₁ y₂ hy3 hy1 hy2))
            (hterm (-336) _ (hpow211 y₂ y₁ y₄ hy2 hy1 hy4)) (hterm 96 _ (hpow211 y₁ y₃ y₄ hy1 hy3 hy4))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b4 : |ns3_4 1 y₁ y₂ y₃ y₄| ≤ 1205 * M ^ 4 := by
          have hexp : ns3_4 1 y₁ y₂ y₃ y₄ = (-248) * (y₃ ^ 3 * y₄) + 36 * (y₄ ^ 2 * y₂ * y₃) +
              (-21) * y₂ ^ 4 + (-252) * (y₄ ^ 3 * y₁) + (-468) * (y₂ ^ 2 * y₁ * y₃) +
              180 * (y₁ ^ 2 * y₃ ^ 2) := by simp only [ns3_4]; ring
          rw [hexp]
          have h := htri6 _ _ _ _ _ _ _ _ _ _ _ _
            (hterm (-248) _ (hpow3 y₃ y₄ hy3 hy4)) (hterm 36 _ (hpow211 y₄ y₂ y₃ hy4 hy2 hy3))
            (hterm (-21) _ (hpow4 y₂ hy2)) (hterm (-252) _ (hpow3 y₄ y₁ hy4 hy1))
            (hterm (-468) _ (hpow211 y₂ y₁ y₃ hy2 hy1 hy3)) (hterm 180 _ (hpow22 y₁ y₃ hy1 hy3))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have htot := hsum4_le _ _ _ _ 854 1448 1728 1205 b1 b2 b3 b4
        have hLHS : 1250 * M ^ 8 = |1250 * (1 : ℝ) ^ 3 * y₃ ^ 8| := by
          rw [hM3, one_pow, mul_one, ← abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1250)]
        have h1250 : 1250 * M ^ 8 ≤ (854 + 1448 + 1728 + 1205) * M ^ 4 * MD := by
          rw [hLHS, hns3]; exact htot
        have hM8_nn : 0 ≤ M ^ 8 := pow_nonneg hM_pos.le 8
        linarith only [h1250, hM4MD_nn, hM8_nn]
      · -- M = |y₄|, L1 = 4931 ≤ 26673
        have b1 : |ns4_1 1 y₁ y₂ y₃ y₄| ≤ 491 * M ^ 4 := by
          have hexp : ns4_1 1 y₁ y₂ y₃ y₄ = 72 * (y₃ ^ 2 * y₄ ^ 2) + 80 * (y₄ ^ 3 * y₂) +
              72 * (y₂ ^ 3 * y₃) + 36 * (y₃ ^ 2 * y₁ * y₂) + (-216) * (y₁ ^ 2 * y₃ * y₄) +
              (-15) * y₁ ^ 4 := by simp only [ns4_1]; ring
          rw [hexp]
          have h := htri6 _ _ _ _ _ _ _ _ _ _ _ _
            (hterm 72 _ (hpow22 y₃ y₄ hy3 hy4)) (hterm 80 _ (hpow3 y₄ y₂ hy4 hy2))
            (hterm 72 _ (hpow3 y₂ y₃ hy2 hy3)) (hterm 36 _ (hpow211 y₃ y₁ y₂ hy3 hy1 hy2))
            (hterm (-216) _ (hpow211 y₁ y₃ y₄ hy1 hy3 hy4)) (hterm (-15) _ (hpow4 y₁ hy1))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b2 : |ns4_2 1 y₁ y₂ y₃ y₄| ≤ 836 * M ^ 4 := by
          have hexp : ns4_2 1 y₁ y₂ y₃ y₄ = 384 * (y₄ ^ 2 * y₂ * y₃) + (-36) * y₂ ^ 4 +
              128 * (y₄ ^ 3 * y₁) + 144 * (y₂ ^ 2 * y₁ * y₃) + (-144) * (y₁ ^ 2 * y₃ ^ 2) := by
            simp only [ns4_2]; ring
          rw [hexp]
          have h := htri5 _ _ _ _ _ _ _ _ _ _
            (hterm 384 _ (hpow211 y₄ y₂ y₃ hy4 hy2 hy3)) (hterm (-36) _ (hpow4 y₂ hy2))
            (hterm 128 _ (hpow3 y₄ y₁ hy4 hy1)) (hterm 144 _ (hpow211 y₂ y₁ y₃ hy2 hy1 hy3))
            (hterm (-144) _ (hpow22 y₁ y₃ hy1 hy3))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b3 : |ns4_3 1 y₁ y₂ y₃ y₄| ≤ 1616 * M ^ 4 := by
          have hexp : ns4_3 1 y₁ y₂ y₃ y₄ = (-252) * y₃ ^ 4 + (-408) * (y₃ ^ 2 * y₂ * y₄) +
              (-16) * (y₂ ^ 2 * y₄ ^ 2) + 712 * (y₄ ^ 2 * y₁ * y₃) + (-84) * (y₂ ^ 3 * y₁) +
              (-84) * (y₁ ^ 2 * y₂ * y₃) + 60 * (y₁ ^ 3 * y₄) := by simp only [ns4_3]; ring
          rw [hexp]
          have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hterm (-252) _ (hpow4 y₃ hy3)) (hterm (-408) _ (hpow211 y₃ y₂ y₄ hy3 hy2 hy4))
            (hterm (-16) _ (hpow22 y₂ y₄ hy2 hy4)) (hterm 712 _ (hpow211 y₄ y₁ y₃ hy4 hy1 hy3))
            (hterm (-84) _ (hpow3 y₂ y₁ hy2 hy1)) (hterm (-84) _ (hpow211 y₁ y₂ y₃ hy1 hy2 hy3))
            (hterm 60 _ (hpow3 y₁ y₄ hy1 hy4))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have b4 : |ns4_4 1 y₁ y₂ y₃ y₄| ≤ 1988 * M ^ 4 := by
          have hexp : ns4_4 1 y₁ y₂ y₃ y₄ = 625 * y₄ ^ 4 + 126 * (y₃ ^ 3 * y₂) +
              276 * (y₂ ^ 2 * y₃ * y₄) + 354 * (y₃ ^ 2 * y₁ * y₄) + 418 * (y₄ ^ 2 * y₁ * y₂) +
              147 * (y₁ ^ 2 * y₂ ^ 2) + (-42) * (y₁ ^ 3 * y₃) := by simp only [ns4_4]; ring
          rw [hexp]
          have h := htri7 _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (hterm 625 _ (hpow4 y₄ hy4)) (hterm 126 _ (hpow3 y₃ y₂ hy3 hy2))
            (hterm 276 _ (hpow211 y₂ y₃ y₄ hy2 hy3 hy4)) (hterm 354 _ (hpow211 y₃ y₁ y₄ hy3 hy1 hy4))
            (hterm 418 _ (hpow211 y₄ y₁ y₂ hy4 hy1 hy2)) (hterm 147 _ (hpow22 y₁ y₂ hy1 hy2))
            (hterm (-42) _ (hpow3 y₁ y₃ hy1 hy3))
          refine le_trans h ?_; norm_num; linarith only [hM4_nn]
        have htot := hsum4_le _ _ _ _ 491 836 1616 1988 b1 b2 b3 b4
        have hLHS : 625 * M ^ 8 = |625 * (1 : ℝ) ^ 5 * y₄ ^ 8| := by
          rw [hM4, one_pow, mul_one, ← abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 625)]
        rw [hLHS, hns4]
        change |ns4_1 1 y₁ y₂ y₃ y₄ * D1y + ns4_2 1 y₁ y₂ y₃ y₄ * D2y +
          ns4_3 1 y₁ y₂ y₃ y₄ * D3y + ns4_4 1 y₁ y₂ y₃ y₄ * D4y| ≤ _
        linarith only [htot, hM4MD_nn]
    have hM4_pos : 0 < M ^ 4 := pow_pos hM_pos 4
    have h8_eq : 625 * M ^ 8 = (625 * M ^ 4) * M ^ 4 := by ring
    have hstep : 625 * M ^ 4 ≤ 26673 * MD := by
      nlinarith only [h625_M8, h8_eq, hM4_pos]
    linarith only [hstep]
  rw [harchD_eq]
  constructor
  · calc (625 / 26673 : ℝ) * α * M ^ 4 = α * ((625 / 26673 : ℝ) * M ^ 4) := by ring
      _ ≤ α * MD := mul_le_mul_of_nonneg_left hMD_ge hα_pos.le
  · calc α * MD ≤ α * (33 * M ^ 4) := mul_le_mul_of_nonneg_left hMD_le hα_pos.le
      _ = 33 * α * M ^ 4 := by ring

/-- **주 정리 97.5 (`kummerTwistHeight_duplication_universal_bounds` — $d$-독립 전역 Flynn–Smart–Stoll 상계!!)**:
임의의 $d \ge 1$과 정규화 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d}$ 위의 임의의 정수 비영점 $w \ne (0,0,0,0)$에 대해,
**$d$에 전혀 의존하지 않는(ZERO $\log d$ 오차!)** 절대 상계
$$-\log 53346 \;\le\; h^{\mathrm{tw}}_d(\widetilde{\delta}_d(w)) - 4 h^{\mathrm{tw}}_d(w) \;\le\; \log 33$$
가 무조건적으로 성립한다! -/
theorem kummerTwistHeight_duplication_universal_bounds {d : ℕ} (hd : 1 ≤ d)
    {w : ℤ × ℤ × ℤ × ℤ} (hon : kummerQuarticPt (d : ℤ) w = 0) (hw : w ≠ (0, 0, 0, 0)) :
    -Real.log 53346 ≤ kummerTwistHeight d (kummerDouble (d : ℤ) w) - 4 * kummerTwistHeight d w ∧
    kummerTwistHeight d (kummerDouble (d : ℤ) w) - 4 * kummerTwistHeight d w ≤ Real.log 33 := by
  have hd10 : ((10 : ℤ) * (d : ℤ)) ≠ 0 := by positivity
  have hdw : kummerDouble (d : ℤ) w ≠ (0, 0, 0, 0) := kummerDouble_basepoint_free hd10 hon hw
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hM_pos : 0 < kummerArchNorm d w := kummerArchNorm_pos hd hw
  have hMD_pos : 0 < kummerArchNorm d (kummerDouble (d : ℤ) w) := kummerArchNorm_pos hd hdw
  -- 1. Archimedean log bounds
  obtain ⟨harch_lo, harch_hi⟩ := kummerArchNorm_duplication_bounds hd hon hw
  have hlog_arch_lo : Real.log (625 / 26673 : ℝ) + (1 / 5 : ℝ) * Real.log (d : ℝ) ≤
      Real.log (kummerArchNorm d (kummerDouble (d : ℤ) w)) - 4 * Real.log (kummerArchNorm d w) := by
    have hpos : 0 < (625 / 26673 : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 5) * kummerArchNorm d w ^ 4 := by
      positivity
    have h := Real.log_le_log hpos harch_lo
    rw [Real.log_mul (by positivity) (pow_pos hM_pos 4).ne',
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hd_pos _).ne',
      Real.log_rpow hd_pos, Real.log_pow] at h
    linarith only [h]
  have hlog_arch_hi :
      Real.log (kummerArchNorm d (kummerDouble (d : ℤ) w)) - 4 * Real.log (kummerArchNorm d w) ≤
      Real.log 33 + (1 / 5 : ℝ) * Real.log (d : ℝ) := by
    have h := Real.log_le_log hMD_pos harch_hi
    rw [Real.log_mul (by positivity) (pow_pos hM_pos 4).ne',
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hd_pos _).ne',
      Real.log_rpow hd_pos, Real.log_pow] at h
    linarith only [h]
  -- 2. Non-archimedean sum over common prime support S
  set S : Finset ℕ := (d * kummerGcd w).primeFactors ∪
    (d * kummerGcd (kummerDouble (d : ℤ) w)).primeFactors ∪ (1250 : ℕ).primeFactors
  have hS_pr : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · rcases Finset.mem_union.mp h1 with h | h <;> exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h2
  have hsub_w : (d * kummerGcd w).primeFactors ⊆ S :=
    Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hsub_dw : (d * kummerGcd (kummerDouble (d : ℤ) w)).primeFactors ⊆ S :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  have hsub_1250 : (1250 : ℕ).primeFactors ⊆ S := Finset.subset_union_right
  have hsub_d : d.primeFactors ⊆ S := by
    intro p hp
    apply hsub_w
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _,
      mul_ne_zero (by omega) (by have := kummerGcd_pos hw; omega)⟩
  have hpadic_lo :
      4 * (∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ)) + Real.log (d : ℝ) ≤
      ∑ p ∈ S, (kummerPadicWeight5 d p (kummerDouble (d : ℤ) w) : ℝ) * Real.log (p : ℝ) := by
    calc 4 * (∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ)) + Real.log (d : ℝ)
        = ∑ p ∈ S, ((4 * kummerPadicWeight5 d p w + d.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
          rw [← sum_factorization_mul_log_superset hd hsub_d, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          push_cast; ring
      _ ≤ ∑ p ∈ S, (kummerPadicWeight5 d p (kummerDouble (d : ℤ) w) : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS_pr p hp).one_lt.le)
          have hle : ((4 * kummerPadicWeight5 d p w + d.factorization p : ℕ) : ℝ) ≤
              (kummerPadicWeight5 d p (kummerDouble (d : ℤ) w) : ℝ) := by
            exact_mod_cast kummerPadicWeight5_double_ge (hS_pr p hp) hd hon hw
          exact mul_le_mul_of_nonneg_right hle hlog_nn
  have hpadic_hi :
      ∑ p ∈ S, (kummerPadicWeight5 d p (kummerDouble (d : ℤ) w) : ℝ) * Real.log (p : ℝ) ≤
      4 * (∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ)) + Real.log (d : ℝ) +
        5 * Real.log (1250 : ℝ) := by
    calc ∑ p ∈ S, (kummerPadicWeight5 d p (kummerDouble (d : ℤ) w) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ S, ((4 * kummerPadicWeight5 d p w + d.factorization p +
            5 * (1250 : ℕ).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS_pr p hp).one_lt.le)
          have hle : (kummerPadicWeight5 d p (kummerDouble (d : ℤ) w) : ℝ) ≤
              ((4 * kummerPadicWeight5 d p w + d.factorization p +
                5 * (1250 : ℕ).factorization p : ℕ) : ℝ) := by
            exact_mod_cast kummerPadicWeight5_double_le (hS_pr p hp) hd hon hw
          exact mul_le_mul_of_nonneg_right hle hlog_nn
      _ = 4 * (∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ)) + Real.log (d : ℝ) +
            5 * Real.log (1250 : ℝ) := by
          have h1250 : (1250 : ℝ) = ((1250 : ℕ) : ℝ) := by norm_num
          rw [h1250, ← sum_factorization_mul_log_superset (by norm_num : 1 ≤ 1250) hsub_1250,
            ← sum_factorization_mul_log_superset hd hsub_d,
            Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          push_cast; ring
  -- 3. Combine! `(1/5) * log d` cancels identically!
  have hlog_const : Real.log (625 / 26673 : ℝ) - Real.log (1250 : ℝ) = -Real.log 53346 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h1250 : Real.log (1250 : ℝ) = Real.log 2 + Real.log 625 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h53346 : Real.log (53346 : ℝ) = Real.log 2 + Real.log 26673 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith only [h1250, h53346]
  unfold kummerTwistHeight
  rw [sum_kummerPadicWeight5_eq_of_subset hd hw hsub_w hS_pr,
    sum_kummerPadicWeight5_eq_of_subset hd hdw hsub_dw hS_pr]
  constructor <;> linarith only [hlog_arch_lo, hlog_arch_hi, hpadic_lo, hpadic_hi, hlog_const]

/-! ## 제4부: 정규화 Kummer 곡면 위의 정확한 Tate 표준 높이 $\hat{h}_{5, d}$ -/

/-- 배가 사상의 $n$회 반복 $\widetilde{\delta}_d^{[n]}(w)$. -/
def kummerIter (d : ℤ) (n : ℕ) (w : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (kummerDouble d)^[n] w

lemma kummerIter_zero (d : ℤ) (w : ℤ × ℤ × ℤ × ℤ) : kummerIter d 0 w = w := rfl

lemma kummerIter_succ (d : ℤ) (n : ℕ) (w : ℤ × ℤ × ℤ × ℤ) :
    kummerIter d (n + 1) w = kummerDouble d (kummerIter d n w) :=
  Function.iterate_succ_apply' (kummerDouble d) n w

lemma kummerIter_succ_right (d : ℤ) (n : ℕ) (w : ℤ × ℤ × ℤ × ℤ) :
    kummerIter d (n + 1) w = kummerIter d n (kummerDouble d w) :=
  Function.iterate_succ_apply (kummerDouble d) n w

lemma kummerIter_on_surface_and_ne_zero {d : ℕ} (hd : 1 ≤ d)
    {w : ℤ × ℤ × ℤ × ℤ} (hon : kummerQuarticPt (d : ℤ) w = 0) (hw : w ≠ (0, 0, 0, 0)) :
    ∀ n : ℕ, kummerQuarticPt (d : ℤ) (kummerIter (d : ℤ) n w) = 0 ∧
      kummerIter (d : ℤ) n w ≠ (0, 0, 0, 0) := by
  intro n
  induction n with
  | zero => exact ⟨hon, hw⟩
  | succ n ih =>
    rw [kummerIter_succ]
    have hd10 : ((10 : ℤ) * (d : ℤ)) ≠ 0 := by positivity
    exact ⟨kummerDouble_preserves_zero ih.1, kummerDouble_basepoint_free hd10 ih.1 ih.2⟩

lemma kummerIter_scale (d c : ℤ) (n : ℕ) (w : ℤ × ℤ × ℤ × ℤ) :
    kummerIter d n (kummerScale c w) = kummerScale (c ^ (4 ^ n)) (kummerIter d n w) := by
  induction n with
  | zero => simp [kummerIter_zero]
  | succ n ih =>
    rw [kummerIter_succ, kummerIter_succ, ih, kummerDouble_homog, ← pow_mul, ← pow_succ]

/-- Tate 표준 높이 근사열 $a_n(w) = 4^{-n} h^{\mathrm{tw}}_d(\widetilde{\delta}_d^{[n]}(w))$. -/
noncomputable def kummerHeightSeq (d : ℕ) (w : ℤ × ℤ × ℤ × ℤ) (n : ℕ) : ℝ :=
  ((4 : ℝ)⁻¹) ^ n * kummerTwistHeight d (kummerIter (d : ℤ) n w)

/-- **종수-2 Kummer 표준 높이 $\hat{h}_{5, d}(w) := \lim_{n \to \infty} 4^{-n} h^{\mathrm{tw}}_d(\widetilde{\delta}_d^{[n]}(w))$**. -/
noncomputable def kummerCanonicalHeight (d : ℕ) (w : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  Filter.limUnder Filter.atTop (kummerHeightSeq d w)

private lemma kummerHeightSeq_step_bounds {d : ℕ} (hd : 1 ≤ d)
    {w : ℤ × ℤ × ℤ × ℤ} (hon : kummerQuarticPt (d : ℤ) w = 0) (hw : w ≠ (0, 0, 0, 0)) (n : ℕ) :
    -((4 : ℝ)⁻¹) ^ (n + 1) * Real.log 53346 ≤
      kummerHeightSeq d w (n + 1) - kummerHeightSeq d w n ∧
    kummerHeightSeq d w (n + 1) - kummerHeightSeq d w n ≤
      ((4 : ℝ)⁻¹) ^ (n + 1) * Real.log 33 := by
  have hn := kummerIter_on_surface_and_ne_zero hd hon hw n
  have hstep := kummerTwistHeight_duplication_universal_bounds hd hn.1 hn.2
  have hdiff : kummerHeightSeq d w (n + 1) - kummerHeightSeq d w n =
      ((4 : ℝ)⁻¹) ^ (n + 1) *
        (kummerTwistHeight d (kummerDouble (d : ℤ) (kummerIter (d : ℤ) n w)) -
          4 * kummerTwistHeight d (kummerIter (d : ℤ) n w)) := by
    simp only [kummerHeightSeq, kummerIter_succ, pow_succ]
    ring
  rw [hdiff]
  have hpos : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ (n + 1) := by positivity
  constructor
  · calc -((4 : ℝ)⁻¹) ^ (n + 1) * Real.log 53346
        = ((4 : ℝ)⁻¹) ^ (n + 1) * (-Real.log 53346) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep.1 hpos
  · exact mul_le_mul_of_nonneg_left hstep.2 hpos

private lemma kummerHeightSeq_cauchy {d : ℕ} (hd : 1 ≤ d)
    {w : ℤ × ℤ × ℤ × ℤ} (hon : kummerQuarticPt (d : ℤ) w = 0) (hw : w ≠ (0, 0, 0, 0)) :
    CauchySeq (kummerHeightSeq d w) := by
  refine cauchySeq_of_le_geometric (1 / 4 : ℝ) (Real.log 53346 / 4) (by norm_num) ?_
  intro n
  have hst := kummerHeightSeq_step_bounds hd hon hw n
  have hlog_le : Real.log (33 : ℝ) ≤ Real.log (53346 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.dist_eq, abs_sub_comm]
  have hpow : ((4 : ℝ)⁻¹) ^ (n + 1) = (1 / 4 : ℝ) ^ n / 4 := by
    rw [pow_succ]; ring
  rw [hpow] at hst
  have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n / 4 := by positivity
  rw [abs_le]
  constructor
  · linarith only [hst.1]
  · calc kummerHeightSeq d w (n + 1) - kummerHeightSeq d w n
        ≤ (1 / 4 : ℝ) ^ n / 4 * Real.log 33 := hst.2
      _ ≤ (1 / 4 : ℝ) ^ n / 4 * Real.log 53346 := mul_le_mul_of_nonneg_left hlog_le hnn
      _ = Real.log 53346 / 4 * (1 / 4 : ℝ) ^ n := by ring

/-- **주 정리 97.6 (`kummerCanonicalHeight_spec` — $d$-독립 종수-2 표준 높이의 완전한 성질)**:
모든 $d \ge 1$과 $\widetilde{\mathcal{K}}_{5, d}$ 위의 정수 비영점 $w \ne (0,0,0,0)$에 대해:
1. 수렴성: $4^{-n} h^{\mathrm{tw}}_d(\widetilde{\delta}_d^{[n]}(w)) \to \hat{h}_{5, d}(w)$.
2. **$d$-독립 전역 차이 상계**: $-\frac{\log 53346}{3} \le \hat{h}_{5, d}(w) - h^{\mathrm{tw}}_d(w) \le \frac{\log 33}{3}$.
3. 정확한 이차성: $\hat{h}_{5, d}(\widetilde{\delta}_d(w)) = 4 \hat{h}_{5, d}(w)$.
4. 정확한 척도 불변성: $\hat{h}_{5, d}(\lambda w) = \hat{h}_{5, d}(w)$ ($\forall \lambda \in \mathbb{Z} \setminus \{0\}$).
5. 비음성: $0 \le \hat{h}_{5, d}(w)$.
6. 5-비틀림 소멸성: $\hat{h}_{5, d}(0, 0, 0, 1) = \hat{h}_{5, d}(0, 1, 0, 0) = \hat{h}_{5, d}(1, 0, 0, 0) = 0$. -/
theorem kummerCanonicalHeight_spec {d : ℕ} (hd : 1 ≤ d)
    {w : ℤ × ℤ × ℤ × ℤ} (hon : kummerQuarticPt (d : ℤ) w = 0) (hw : w ≠ (0, 0, 0, 0)) :
    Filter.Tendsto (kummerHeightSeq d w) Filter.atTop (nhds (kummerCanonicalHeight d w)) ∧
    (-Real.log 53346 / 3 ≤ kummerCanonicalHeight d w - kummerTwistHeight d w ∧
      kummerCanonicalHeight d w - kummerTwistHeight d w ≤ Real.log 33 / 3) ∧
    (kummerCanonicalHeight d (kummerDouble (d : ℤ) w) = 4 * kummerCanonicalHeight d w) ∧
    (∀ c : ℤ, c ≠ 0 → kummerCanonicalHeight d (kummerScale c w) = kummerCanonicalHeight d w) ∧
    (0 ≤ kummerCanonicalHeight d w) := by
  have hcauchy := kummerHeightSeq_cauchy hd hon hw
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim_eq : kummerCanonicalHeight d w = L := hL.limUnder_eq
  have htend : Filter.Tendsto (kummerHeightSeq d w) Filter.atTop (nhds (kummerCanonicalHeight d w)) := by
    rwa [hlim_eq]
  -- 2. Telescoping difference bounds for every N
  have hgeom_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ (k + 1) ≤ 1 / 3 := by
    intro N
    have hsum : ∑ k ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ (k + 1) = (1 - ((4 : ℝ)⁻¹) ^ N) / 3 := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [hsum]
    have hnn : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ N := by positivity
    linarith only [hnn]
  have hdiff_N : ∀ N : ℕ,
      -Real.log 53346 / 3 ≤ kummerHeightSeq d w N - kummerTwistHeight d w ∧
      kummerHeightSeq d w N - kummerTwistHeight d w ≤ Real.log 33 / 3 := by
    intro N
    have hteles : kummerHeightSeq d w N - kummerTwistHeight d w =
        ∑ k ∈ Finset.range N, (kummerHeightSeq d w (k + 1) - kummerHeightSeq d w k) := by
      rw [Finset.sum_range_sub (kummerHeightSeq d w) N]
      simp [kummerHeightSeq, kummerIter_zero]
    rw [hteles]
    have hlog53346_nn : 0 ≤ Real.log (53346 : ℝ) := Real.log_nonneg (by norm_num)
    have hlog33_nn : 0 ≤ Real.log (33 : ℝ) := Real.log_nonneg (by norm_num)
    constructor
    · calc -Real.log 53346 / 3 = -(1 / 3 : ℝ) * Real.log 53346 := by ring
        _ ≤ -(∑ k ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ (k + 1)) * Real.log 53346 := by
            nlinarith only [hgeom_sum N, hlog53346_nn]
        _ = ∑ k ∈ Finset.range N, (-((4 : ℝ)⁻¹) ^ (k + 1) * Real.log 53346) := by
            rw [← Finset.sum_mul, Finset.sum_neg_distrib]
        _ ≤ ∑ k ∈ Finset.range N, (kummerHeightSeq d w (k + 1) - kummerHeightSeq d w k) :=
            Finset.sum_le_sum fun k _ => (kummerHeightSeq_step_bounds hd hon hw k).1
    · calc ∑ k ∈ Finset.range N, (kummerHeightSeq d w (k + 1) - kummerHeightSeq d w k)
          ≤ ∑ k ∈ Finset.range N, (((4 : ℝ)⁻¹) ^ (k + 1) * Real.log 33) :=
            Finset.sum_le_sum fun k _ => (kummerHeightSeq_step_bounds hd hon hw k).2
        _ = (∑ k ∈ Finset.range N, ((4 : ℝ)⁻¹) ^ (k + 1)) * Real.log 33 := by rw [Finset.sum_mul]
        _ ≤ (1 / 3 : ℝ) * Real.log 33 := mul_le_mul_of_nonneg_right (hgeom_sum N) hlog33_nn
        _ = Real.log 33 / 3 := by ring
  have hdiff_lim :
      -Real.log 53346 / 3 ≤ kummerCanonicalHeight d w - kummerTwistHeight d w ∧
      kummerCanonicalHeight d w - kummerTwistHeight d w ≤ Real.log 33 / 3 := by
    have htend_sub : Filter.Tendsto (fun n => kummerHeightSeq d w n - kummerTwistHeight d w)
        Filter.atTop (nhds (kummerCanonicalHeight d w - kummerTwistHeight d w)) :=
      htend.sub tendsto_const_nhds
    exact ⟨ge_of_tendsto htend_sub (Filter.Eventually.of_forall fun n => (hdiff_N n).1),
           le_of_tendsto htend_sub (Filter.Eventually.of_forall fun n => (hdiff_N n).2)⟩
  -- 3. Quadraticity: `kummerHeightSeq d (δ w) n = 4 * kummerHeightSeq d w (n + 1)`
  have hquad : kummerCanonicalHeight d (kummerDouble (d : ℤ) w) = 4 * kummerCanonicalHeight d w := by
    have hseq_eq : kummerHeightSeq d (kummerDouble (d : ℤ) w) =
        fun n => 4 * kummerHeightSeq d w (n + 1) := by
      ext n
      simp only [kummerHeightSeq, ← kummerIter_succ_right, pow_succ]
      ring
    have htend_shift : Filter.Tendsto (fun n => 4 * kummerHeightSeq d w (n + 1))
        Filter.atTop (nhds (4 * kummerCanonicalHeight d w)) :=
      (htend.comp (Filter.tendsto_add_atTop_nat 1)).const_mul 4
    rw [kummerCanonicalHeight, hseq_eq]
    exact htend_shift.limUnder_eq
  -- 4. Scale-invariance
  have hscale : ∀ c : ℤ, c ≠ 0 →
      kummerCanonicalHeight d (kummerScale c w) = kummerCanonicalHeight d w := by
    intro c hc
    have hseq_eq : kummerHeightSeq d (kummerScale c w) = kummerHeightSeq d w := by
      ext n
      simp only [kummerHeightSeq, kummerIter_scale]
      have hn := (kummerIter_on_surface_and_ne_zero hd hon hw n).2
      rw [kummerTwistHeight_scale hd (pow_ne_zero _ hc) hn]
    rw [kummerCanonicalHeight, hseq_eq, kummerCanonicalHeight]
  -- 5. Non-negativity
  have hnn : 0 ≤ kummerCanonicalHeight d w := by
    refine ge_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
    have hn := (kummerIter_on_surface_and_ne_zero hd hon hw n).2
    exact mul_nonneg (by positivity) (kummerTwistHeight_nonneg hd hn)
  exact ⟨htend, hdiff_lim, hquad, hscale, hnn⟩

/-- **따름정리 97.6b (`kummerCanonicalHeight_fiveTorsion_eq_zero` — 모든 5-비틀림 점의 표준 높이 소멸)**:
모든 $d \ge 1$에 대해 5-비틀림 점 $O = (0,0,0,1)$, $\pm T_1 = (0,1,0,0)$, $\pm T_2 = (1,0,0,0)$의
표준 Kummer 높이는 정확히 $0$이다! -/
theorem kummerCanonicalHeight_fiveTorsion_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    kummerCanonicalHeight d (0, 0, 0, 1) = 0 ∧
    kummerCanonicalHeight d (0, 1, 0, 0) = 0 ∧
    kummerCanonicalHeight d (1, 0, 0, 0) = 0 := by
  have hd_ne : (d : ℤ) ≠ 0 := by positivity
  have h5 := kummer_embeddings_and_fiveTorsion_cycle (d : ℤ) 0 0 0 0 0 0
  have honO : kummerQuarticPt (d : ℤ) (0, 0, 0, 1) = 0 := h5.2.2.2.2.1.1
  have honT1 : kummerQuarticPt (d : ℤ) (0, 1, 0, 0) = 0 := h5.2.2.2.2.1.2.1
  have honT2 : kummerQuarticPt (d : ℤ) (1, 0, 0, 0) = 0 := h5.2.2.2.2.1.2.2
  have hneO : ((0, 0, 0, 1) : ℤ × ℤ × ℤ × ℤ) ≠ (0, 0, 0, 0) := by decide
  have hneT1 : ((0, 1, 0, 0) : ℤ × ℤ × ℤ × ℤ) ≠ (0, 0, 0, 0) := by decide
  have hneT2 : ((1, 0, 0, 0) : ℤ × ℤ × ℤ × ℤ) ≠ (0, 0, 0, 0) := by decide
  have hspO := kummerCanonicalHeight_spec hd honO hneO
  have hspT1 := kummerCanonicalHeight_spec hd honT1 hneT1
  have hspT2 := kummerCanonicalHeight_spec hd honT2 hneT2
  have hO : kummerCanonicalHeight d (0, 0, 0, 1) = 0 := by
    have h1 := hspO.2.2.1
    rw [h5.2.2.2.2.2.1, hspO.2.2.2.1 ((d : ℤ) ^ 2) (pow_ne_zero 2 hd_ne)] at h1
    linarith only [h1]
  have hT12 : kummerCanonicalHeight d (1, 0, 0, 0) = 4 * kummerCanonicalHeight d (0, 1, 0, 0) := by
    have h1 := hspT1.2.2.1
    rw [h5.2.2.2.2.2.2.1, hspT2.2.2.2.1 (d : ℤ) hd_ne] at h1
    exact h1
  have hT21 : kummerCanonicalHeight d (0, 1, 0, 0) = 4 * kummerCanonicalHeight d (1, 0, 0, 0) := by
    have h1 := hspT2.2.2.1
    rw [h5.2.2.2.2.2.2.2, hspT1.2.2.2.1 (-1) (by norm_num)] at h1
    exact h1
  exact ⟨hO, by linarith only [hT12, hT21], by linarith only [hT12, hT21]⟩

/-! ## 제5부: 곡선점 $w_{\mathbb{Z}}(P)$의 정확 공식, 절대 상수 샌드위치, 및 `AbcConjecture` 직접 환원 -/

/-- 곡선점 $(u, t) \in C_{5, d}(\mathbb{Q})$의 원시 정수 Kummer 좌표
$w_{\mathbb{Z}}(P) = (0,\ D_t^2,\ N_t D_t,\ -N_t^2)$. -/
def curveKummerPoint (t : ℚ) : ℤ × ℤ × ℤ × ℤ :=
  (0, (t.den : ℤ) ^ 2, t.num * (t.den : ℤ), -(t.num ^ 2))

/-- 5제곱-인수-자유(5th-power-free) 조건: 모든 소수 $p$에서 $v_p(d) \le 4$. -/
def FifthPowerFree (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → d.factorization p ≤ 4

lemma fifthPowerFree_of_squarefree {d : ℕ} (hsqf : Squarefree d) : FifthPowerFree d := by
  intro p hp
  have h1 : d.factorization p ≤ 1 := by
    by_contra h
    have hge2 : 2 ≤ d.factorization p := by omega
    have hp2 : p * p ∣ d := by
      have := Nat.ordProj_dvd d p
      exact dvd_trans (by rw [← sq]; exact pow_dvd_pow p hge2) this
    exact hp.not_isUnit (hsqf p hp2)
  omega

/-- 임의의 $d \ge 1$을 $d = m^5 \cdot d_0$ ($d_0$는 5제곱-인수-자유, $d_0 \mid d$)로 분해. -/
lemma exists_fifthPowerFree_factorization {d : ℕ} (hd : 1 ≤ d) :
    ∃ m d₀ : ℕ, 1 ≤ m ∧ 1 ≤ d₀ ∧ FifthPowerFree d₀ ∧ d = m ^ 5 * d₀ ∧ d₀ ∣ d := by
  set m : ℕ := ∏ p ∈ d.primeFactors, p ^ (d.factorization p / 5)
  set d₀ : ℕ := ∏ p ∈ d.primeFactors, p ^ (d.factorization p % 5)
  have hm_pos : 1 ≤ m := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hd0_pos : 1 ≤ d₀ := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have heq : m ^ 5 * d₀ = d := by
    calc m ^ 5 * d₀
        = (∏ p ∈ d.primeFactors, (p ^ (d.factorization p / 5)) ^ 5) *
            (∏ p ∈ d.primeFactors, p ^ (d.factorization p % 5)) := by
          dsimp only [m, d₀]; rw [Finset.prod_pow]
      _ = ∏ p ∈ d.primeFactors, ((p ^ (d.factorization p / 5)) ^ 5 * p ^ (d.factorization p % 5)) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ p ∈ d.primeFactors, p ^ (d.factorization p) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_mul, ← pow_add, show d.factorization p / 5 * 5 + d.factorization p % 5 =
            d.factorization p by omega]
      _ = d := (Nat.prod_primeFactors_pow_factorization (by omega : d ≠ 0)).symm
  have hfpf : FifthPowerFree d₀ := by
    intro q hq
    have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) (x : ℕ),
        (∑ p ∈ s, f p) x = ∑ p ∈ s, f p x := by
      classical
      intro s f x
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
    have hfac_d0 : d₀.factorization q = if q ∈ d.primeFactors then d.factorization q % 5 else 0 := by
      dsimp only [d₀]
      rw [Nat.factorization_prod (fun p hp => (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'),
        hsum_app]
      have hdisj : ∀ {p : ℕ}, p.Prime → p ≠ q → p.factorization q = 0 := fun hp hne =>
        Nat.factorization_eq_zero_of_not_dvd (fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm)
      by_cases hqm : q ∈ d.primeFactors
      · rw [if_pos hqm, Finset.sum_eq_single q]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.factorization_self, mul_one]
        · intro p hp hne
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hdisj (Nat.prime_of_mem_primeFactors hp) hne, mul_zero]
        · intro h; exact absurd hqm h
      · rw [if_neg hqm]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hne : p ≠ q := fun h => hqm (h ▸ hp)
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hdisj (Nat.prime_of_mem_primeFactors hp) hne, mul_zero]
    rw [hfac_d0]
    split_ifs <;> omega
  exact ⟨m, d₀, hm_pos, hd0_pos, hfpf, heq.symm, ⟨m ^ 5, by linarith only [heq]⟩⟩

/-- **주 정리 97.7 (`curveKummerPoint_twistHeight_exact_and_sandwich` — 곡선점의 정확 공식 및 절대 상수 샌드위치!!)**:
임의의 5제곱-인수-자유 $d \ge 1$과 $C_{5, d} : u^2 + 4 d t^5 = 1$ 위의 임의의 유리점 $(u, t) \in C_{5, d}(\mathbb{Q})$ ($t > 0$)에 대해:
1. $w_{\mathbb{Z}}(P) = (0, D_t^2, N_t D_t, -N_t^2)$는 $\widetilde{\mathcal{K}}_{5, d}$ 위의 원시 비영점이다.
2. 정확한 비틀림-불변 높이 공식:
   $$h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(P)) = 2 \log(t.\mathrm{den}) -
     \frac{2}{5} \sum_{p \in (t.\mathrm{den}.\mathrm{gcd}\ d).\mathrm{primeFactors}} (d.\mathrm{factorization}\ p) \log p.$$
3. **$d$와 완전히 무관한 절대 상수 샌드위치**:
   $$\frac{4}{5} \log(u.\mathrm{den}) \;\le\; h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(P))
     \;\le\; \frac{4}{5} \log(u.\mathrm{den}) + \frac{4}{5} \log 2,$$
   $$\frac{4}{5} \log(u.\mathrm{den}) - \frac{\log 53346}{3} \;\le\; \hat{h}_{5, d}(w_{\mathbb{Z}}(P))
     \;\le\; \frac{4}{5} \log(u.\mathrm{den}) + \frac{4}{5} \log 2 + \frac{\log 33}{3}!$$ -/
theorem curveKummerPoint_twistHeight_exact_and_sandwich
    {d : ℕ} (hd : 1 ≤ d) (hfpf : FifthPowerFree d)
    {u t : ℚ} (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1) (ht_pos : 0 < t) :
    (kummerQuarticPt (d : ℤ) (curveKummerPoint t) = 0 ∧ curveKummerPoint t ≠ (0, 0, 0, 0)) ∧
    (kummerTwistHeight d (curveKummerPoint t) =
      2 * Real.log (t.den : ℝ) -
        (2 / 5 : ℝ) * ∑ p ∈ (t.den.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ)) ∧
    ((4 / 5 : ℝ) * Real.log (u.den : ℝ) ≤ kummerTwistHeight d (curveKummerPoint t) ∧
      kummerTwistHeight d (curveKummerPoint t) ≤ (4 / 5 : ℝ) * Real.log (u.den : ℝ) + (4 / 5 : ℝ) * Real.log 2) ∧
    ((4 / 5 : ℝ) * Real.log (u.den : ℝ) - Real.log 53346 / 3 ≤ kummerCanonicalHeight d (curveKummerPoint t) ∧
      kummerCanonicalHeight d (curveKummerPoint t) ≤
        (4 / 5 : ℝ) * Real.log (u.den : ℝ) + (4 / 5 : ℝ) * Real.log 2 + Real.log 33 / 3) := by
  set Nt : ℕ := t.num.natAbs
  set Dt : ℕ := t.den
  set Nu : ℕ := u.num.natAbs
  set Du : ℕ := u.den
  have hDt_pos : 1 ≤ Dt := t.den_pos
  have hDu_pos : 1 ≤ Du := u.den_pos
  have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
  have hNt_pos : 1 ≤ Nt := by omega
  have hNt_cast : (Nt : ℤ) = t.num := Int.natAbs_of_nonneg ht_num_pos.le
  have hcop_t : Nt.Coprime Dt := t.reduced
  have hcop_u : Nu.Coprime Du := u.reduced
  -- 1. Surface & non-zero & primitivity
  have hon : kummerQuarticPt (d : ℤ) (curveKummerPoint t) = 0 := by
    simp only [kummerQuarticPt, curveKummerPoint, kummerQuartic]; ring
  have hne : curveKummerPoint t ≠ (0, 0, 0, 0) := by
    intro h
    simp only [curveKummerPoint, Prod.mk.injEq] at h
    have h0 : (Dt : ℤ) ^ 2 = 0 := h.2.1
    have hDt0 : (Dt : ℤ) = 0 := eq_zero_of_pow_eq_zero h0
    omega
  have hgcd1 : kummerGcd (curveKummerPoint t) = 1 := by
    have heq : curveKummerPoint t = (0, (Dt : ℤ) ^ 2, (Nt : ℤ) * (Dt : ℤ), -((Nt : ℤ) ^ 2)) := by
      dsimp only [curveKummerPoint, Dt]; rw [hNt_cast]
    rw [heq]; exact kummerGcd_primitive_of_coprime hcop_t
  -- 2. Archimedean norm is EXACTLY `d^{1/5} * Dt^2` because `d * (Nt/Dt)^5 ≤ 1/4 < 1 ⇒ d^{1/5} * Nt < Dt`!
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hDt_rpos : (0 : ℝ) < (Dt : ℝ) := by exact_mod_cast hDt_pos
  have hNt_rpos : (0 : ℝ) < (Nt : ℝ) := by exact_mod_cast hNt_pos
  have hdNt5_lt : (d : ℝ) * (Nt : ℝ) ^ 5 < (Dt : ℝ) ^ 5 := by
    have h4dt : 4 * (d : ℚ) * t ^ 5 ≤ 1 := by
      have hu2 : (0 : ℚ) ≤ u ^ 2 := sq_nonneg u
      linarith only [hcurve, hu2]
    have ht_eq : t = (Nt : ℚ) / (Dt : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den t]
      dsimp only [Dt]; rw [← hNt_cast]; simp
    rw [ht_eq, div_pow] at h4dt
    have hDt5_q : (0 : ℚ) < (Dt : ℚ) ^ 5 := pow_pos (by exact_mod_cast hDt_pos) 5
    have h4dt' : (4 * (d : ℚ) * (Nt : ℚ) ^ 5) / (Dt : ℚ) ^ 5 ≤ 1 := by
      have hre : (4 * (d : ℚ) * (Nt : ℚ) ^ 5) / (Dt : ℚ) ^ 5 = 4 * (d : ℚ) * ((Nt : ℚ) ^ 5 / (Dt : ℚ) ^ 5) := by ring
      linarith only [h4dt, hre]
    have hq_le : 4 * (d : ℚ) * (Nt : ℚ) ^ 5 ≤ (Dt : ℚ) ^ 5 := by
      have := (div_le_iff₀ hDt5_q).mp h4dt'
      linarith only [this]
    have hr_le : 4 * (d : ℝ) * (Nt : ℝ) ^ 5 ≤ (Dt : ℝ) ^ 5 := by exact_mod_cast hq_le
    have hpos : 0 < (d : ℝ) * (Nt : ℝ) ^ 5 := by positivity
    linarith only [hr_le, hpos]
  set α : ℝ := (d : ℝ) ^ ((1 : ℝ) / 5)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hd_pos _
  have hα5 : α ^ 5 = (d : ℝ) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  have hα2 : α ^ 2 = (d : ℝ) ^ ((2 : ℝ) / 5) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  have hα3 : α ^ 3 = (d : ℝ) ^ ((3 : ℝ) / 5) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  have hαNt_lt_Dt : α * (Nt : ℝ) < (Dt : ℝ) := by
    by_contra h
    push_neg at h
    have h5 : (Dt : ℝ) ^ 5 ≤ (α * (Nt : ℝ)) ^ 5 := pow_le_pow_left₀ hDt_rpos.le h 5
    rw [mul_pow, hα5] at h5
    linarith only [h5, hdNt5_lt]
  have harch_exact : kummerArchNorm d (curveKummerPoint t) = α * (Dt : ℝ) ^ 2 := by
    simp only [kummerArchNorm, curveKummerPoint, ← hα2, ← hα3, ← hNt_cast]
    have c0 : |((0 : ℤ) : ℝ)| = 0 := by simp
    have c1 : |(((Dt : ℤ) ^ 2 : ℤ) : ℝ)| = (Dt : ℝ) ^ 2 := by
      rw [Int.cast_pow, Int.cast_natCast, abs_of_pos (pow_pos hDt_rpos 2)]
    have c2 : |(((Nt : ℤ) * (Dt : ℤ) : ℤ) : ℝ)| = (Nt : ℝ) * (Dt : ℝ) := by
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, abs_of_pos (mul_pos hNt_rpos hDt_rpos)]
    have c3 : |((-((Nt : ℤ) ^ 2) : ℤ) : ℝ)| = (Nt : ℝ) ^ 2 := by
      rw [Int.cast_neg, Int.cast_pow, Int.cast_natCast, abs_neg, abs_of_pos (pow_pos hNt_rpos 2)]
    rw [c0, c1, c2, c3]
    have h1 : (0 : ℝ) ≤ α * (Dt : ℝ) ^ 2 := by positivity
    have h2 : α ^ 2 * ((Nt : ℝ) * (Dt : ℝ)) ≤ α * (Dt : ℝ) ^ 2 := by
      have hαDt : 0 < α * (Dt : ℝ) := mul_pos hα_pos hDt_rpos
      have : α ^ 2 * ((Nt : ℝ) * (Dt : ℝ)) = (α * (Dt : ℝ)) * (α * (Nt : ℝ)) := by ring
      have : α * (Dt : ℝ) ^ 2 = (α * (Dt : ℝ)) * (Dt : ℝ) := by ring
      nlinarith only [hαNt_lt_Dt, hαDt, ‹α ^ 2 * ((Nt : ℝ) * (Dt : ℝ)) = _›, ‹α * (Dt : ℝ) ^ 2 = _›]
    have h3 : α ^ 3 * (Nt : ℝ) ^ 2 ≤ α * (Dt : ℝ) ^ 2 := by
      have : α ^ 3 * (Nt : ℝ) ^ 2 = α * (α * (Nt : ℝ)) ^ 2 := by ring
      rw [this]
      have hsq : (α * (Nt : ℝ)) ^ 2 ≤ (Dt : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hα_pos.le hNt_rpos.le) hαNt_lt_Dt.le 2
      exact mul_le_mul_of_nonneg_left hsq hα_pos.le
    rw [max_eq_right h1, max_eq_left (max_le h2 h3)]
  -- 3. Exact `kummerPadicWeight5` at every prime `p | d`!
  have hMp_exact : ∀ p ∈ d.primeFactors,
      kummerPadicWeight5 d p (curveKummerPoint t) =
        if p ∣ Dt then 3 * d.factorization p else d.factorization p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hfpf_p : d.factorization p ≤ 4 := hfpf p hpr
    have heq_w : curveKummerPoint t = (0, (Dt : ℤ) ^ 2, (Nt : ℤ) * (Dt : ℤ), -((Nt : ℤ) ^ 2)) := by
      dsimp only [curveKummerPoint, Dt]; rw [hNt_cast]
    have hv1 : (kummerCoord 1 (curveKummerPoint t)).natAbs.factorization p = 2 * Dt.factorization p := by
      rw [heq_w]; simp [kummerCoord, Int.natAbs_pow, Nat.factorization_pow]
    have hv2 : (kummerCoord 2 (curveKummerPoint t)).natAbs.factorization p =
        Nt.factorization p + Dt.factorization p := by
      rw [heq_w]
      change ((Nt : ℤ) * (Dt : ℤ)).natAbs.factorization p = Nt.factorization p + Dt.factorization p
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have hv3 : (kummerCoord 3 (curveKummerPoint t)).natAbs.factorization p = 2 * Nt.factorization p := by
      rw [heq_w]; simp [kummerCoord, Int.natAbs_neg, Int.natAbs_pow, Nat.factorization_pow]
    have hne1 : kummerCoord 1 (curveKummerPoint t) ≠ 0 := by
      rw [heq_w]; simp [kummerCoord]; positivity
    have hne3 : kummerCoord 3 (curveKummerPoint t) ≠ 0 := by
      rw [heq_w]; simp [kummerCoord]; positivity
    split_ifs with hpDt
    · -- p ∣ Dt ⇒ p ∤ Nt (coprime!), so v_p(Nt) = 0, v_p(Dt) ≥ 1 ⇒ min is j = 3 giving 3 * e!
      have hpNt : ¬ p ∣ Nt := fun h => hpr.not_dvd_one (hcop_t.gcd_eq_one ▸ Nat.dvd_gcd h hpDt)
      have hvNt : Nt.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpNt
      have hvDt : 1 ≤ Dt.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
          rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hpr, hpDt, by omega⟩))
      apply le_antisymm
      · have hle := kummerPadicWeight5_le d p (curveKummerPoint t) hne3
        change kummerPadicWeight5 d p (curveKummerPoint t) ≤
          5 * (kummerCoord 3 (curveKummerPoint t)).natAbs.factorization p + 3 * d.factorization p at hle
        rw [hv3, hvNt] at hle; omega
      · obtain ⟨j, hj_ne, hj_eq⟩ := kummerPadicWeight5_exists_min d p hne
        rw [hj_eq]
        fin_cases j
        · exact absurd rfl hj_ne
        · change 3 * d.factorization p ≤ 5 * (kummerCoord 1 (curveKummerPoint t)).natAbs.factorization p + 1 * d.factorization p
          rw [hv1]; omega
        · change 3 * d.factorization p ≤ 5 * (kummerCoord 2 (curveKummerPoint t)).natAbs.factorization p + 2 * d.factorization p
          rw [hv2, hvNt]; omega
        · change 3 * d.factorization p ≤ 5 * (kummerCoord 3 (curveKummerPoint t)).natAbs.factorization p + 3 * d.factorization p
          rw [hv3, hvNt]; omega
    · -- p ∤ Dt ⇒ v_p(Dt) = 0 ⇒ min is j = 1 giving 1 * e!
      have hvDt : Dt.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpDt
      apply le_antisymm
      · have hle := kummerPadicWeight5_le d p (curveKummerPoint t) hne1
        change kummerPadicWeight5 d p (curveKummerPoint t) ≤
          5 * (kummerCoord 1 (curveKummerPoint t)).natAbs.factorization p + 1 * d.factorization p at hle
        rw [hv1, hvDt] at hle; omega
      · obtain ⟨j, hj_ne, hj_eq⟩ := kummerPadicWeight5_exists_min d p hne
        rw [hj_eq]
        fin_cases j
        · exact absurd rfl hj_ne
        · change d.factorization p ≤ 5 * (kummerCoord 1 (curveKummerPoint t)).natAbs.factorization p + 1 * d.factorization p
          rw [hv1, hvDt]; omega
        · change d.factorization p ≤ 5 * (kummerCoord 2 (curveKummerPoint t)).natAbs.factorization p + 2 * d.factorization p
          rw [hv2, hvDt]; omega
        · change d.factorization p ≤ 5 * (kummerCoord 3 (curveKummerPoint t)).natAbs.factorization p + 3 * d.factorization p
          rw [hv3]; omega
  -- 4. Exact formula for `kummerTwistHeight d (curveKummerPoint t)`!
  have hgcd_sub : (Dt.gcd d).primeFactors ⊆ d.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_right Dt d), by omega⟩
  have hgcd_mem : ∀ p ∈ d.primeFactors, p ∈ (Dt.gcd d).primeFactors ↔ p ∣ Dt := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hg_ne : Dt.gcd d ≠ 0 := (Nat.gcd_pos_of_pos_left d hDt_pos).ne'
    constructor
    · intro h; exact dvd_trans (Nat.dvd_of_mem_primeFactors h) (Nat.gcd_dvd_left Dt d)
    · intro h; exact Nat.mem_primeFactors.mpr ⟨hpr, Nat.dvd_gcd h hpd, hg_ne⟩
  have htwist_exact :
      kummerTwistHeight d (curveKummerPoint t) =
        2 * Real.log (Dt : ℝ) -
          (2 / 5 : ℝ) * ∑ p ∈ (Dt.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) := by
    unfold kummerTwistHeight
    rw [hgcd1, mul_one, harch_exact, Real.log_mul hα_pos.ne' (pow_pos hDt_rpos 2).ne',
      Real.log_rpow hd_pos, Real.log_pow]
    have hsum_split :
        ∑ p ∈ d.primeFactors, (kummerPadicWeight5 d p (curveKummerPoint t) : ℝ) * Real.log (p : ℝ) =
          Real.log (d : ℝ) +
            2 * ∑ p ∈ (Dt.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) := by
      have h1 : ∀ p ∈ d.primeFactors,
          (kummerPadicWeight5 d p (curveKummerPoint t) : ℝ) * Real.log (p : ℝ) =
            (d.factorization p : ℝ) * Real.log (p : ℝ) +
              if p ∈ (Dt.gcd d).primeFactors then 2 * ((d.factorization p : ℝ) * Real.log (p : ℝ)) else 0 := by
        intro p hp
        rw [hMp_exact p hp]
        by_cases hpDt : p ∣ Dt
        · have hmem : p ∈ (Dt.gcd d).primeFactors := (hgcd_mem p hp).mpr hpDt
          rw [if_pos hpDt, if_pos hmem]; push_cast; ring
        · have hmem : p ∉ (Dt.gcd d).primeFactors := fun h => hpDt ((hgcd_mem p hp).mp h)
          rw [if_neg hpDt, if_neg hmem]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, sum_factorization_mul_log d hd,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hgcd_sub,
        ← Finset.mul_sum]
    rw [hsum_split]
    ring
  -- 5. Exact valuation comparison between `u.den` and `t.den` from `Nu^2 * Dt^5 + 4 * d * Nt^5 * Du^2 = Du^2 * Dt^5`!
  have hdioph : Nu ^ 2 * Dt ^ 5 + 4 * d * Nt ^ 5 * Du ^ 2 = Du ^ 2 * Dt ^ 5 := by
    have hu_eq : u ^ 2 = (Nu : ℚ) ^ 2 / (Du : ℚ) ^ 2 := by
      have h1 : (u.num : ℚ) ^ 2 = (Nu : ℚ) ^ 2 := by exact_mod_cast (Int.natAbs_sq u.num).symm
      conv_lhs => rw [← Rat.num_div_den u]
      rw [div_pow, h1]
    have ht_eq : t ^ 5 = (Nt : ℚ) ^ 5 / (Dt : ℚ) ^ 5 := by
      conv_lhs => rw [← Rat.num_div_den t]
      dsimp only [Dt]; rw [div_pow, ← hNt_cast]; simp
    rw [hu_eq, ht_eq] at hcurve
    have hDu_q : (Du : ℚ) ≠ 0 := by exact_mod_cast (by omega : Du ≠ 0)
    have hDt_q : (Dt : ℚ) ≠ 0 := by exact_mod_cast (by omega : Dt ≠ 0)
    have hq : (Nu : ℚ) ^ 2 * (Dt : ℚ) ^ 5 + 4 * (d : ℚ) * (Nt : ℚ) ^ 5 * (Du : ℚ) ^ 2 =
        (Du : ℚ) ^ 2 * (Dt : ℚ) ^ 5 := by
      field_simp [hDu_q, hDt_q] at hcurve; linarith only [hcurve]
    exact_mod_cast hq
  -- Every prime `p | Du` divides `Dt` (since `Du^2 | Dt^5`)!
  have hDu2_dvd_Dt5 : Du ^ 2 ∣ Dt ^ 5 := by
    have h1 : Du ^ 2 ∣ Nu ^ 2 * Dt ^ 5 :=
      ⟨Dt ^ 5 - 4 * d * Nt ^ 5, by
        have hle : 4 * d * Nt ^ 5 * Du ^ 2 ≤ Du ^ 2 * Dt ^ 5 := by omega
        have hle2 : 4 * d * Nt ^ 5 ≤ Dt ^ 5 := by nlinarith only [hle, hDu_pos]
        zify [hle2] at hdioph ⊢; linarith only [hdioph]⟩
    exact ((hcop_u.pow_left 2).pow_right 2).symm.dvd_of_dvd_mul_left h1
  have hDu_sub_Dt : Du.primeFactors ⊆ Dt.primeFactors := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpDu2 : p ∣ Du ^ 2 := dvd_pow (Nat.dvd_of_mem_primeFactors hp) (by norm_num)
    exact Nat.mem_primeFactors.mpr ⟨hpr, hpr.dvd_of_dvd_pow (dvd_trans hpDu2 hDu2_dvd_Dt5), by omega⟩
  -- For every prime `p | Dt`, prove exact p-adic relation between `2 * v_p(Du)` and `5 * v_p(Dt) - v_p(d)`!
  have hval_bounds : ∀ p ∈ Dt.primeFactors,
      2 * Du.factorization p ≤ 5 * Dt.factorization p - d.factorization p ∧
      5 * Dt.factorization p - d.factorization p ≤
        2 * Du.factorization p + (if p = 2 then 2 else 0) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpDt : p ∣ Dt := Nat.dvd_of_mem_primeFactors hp
    have hvDt_pos : 1 ≤ Dt.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hfpf_p : d.factorization p ≤ 4 := hfpf p hpr
    have hpNt : ¬ p ∣ Nt := fun h => hpr.not_dvd_one (hcop_t.gcd_eq_one ▸ Nat.dvd_gcd h hpDt)
    have hvNt : Nt.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpNt
    -- Rewritten as `4 * d * Nt^5 * Du^2 = (Du^2 - Nu^2) * Dt^5`
    have hNu_lt_Du : Nu < Du := by
      have h1 : Nu ^ 2 * Dt ^ 5 < Du ^ 2 * Dt ^ 5 := by
        have hpos : 0 < 4 * d * Nt ^ 5 * Du ^ 2 := by positivity
        omega
      have h2 : Nu ^ 2 < Du ^ 2 := lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
      nlinarith only [h2]
    have hdiff_eq : 4 * d * Nt ^ 5 * Du ^ 2 = (Du ^ 2 - Nu ^ 2) * Dt ^ 5 := by
      have hsq_le : Nu ^ 2 ≤ Du ^ 2 := Nat.pow_le_pow_left hNu_lt_Du.le 2
      zify [hsq_le] at hdioph ⊢; linarith only [hdioph]
    have hdiff_pos : 1 ≤ Du ^ 2 - Nu ^ 2 := by
      have hsq : Nu ^ 2 < Du ^ 2 := Nat.pow_lt_pow_left hNu_lt_Du (by norm_num)
      omega
    have hfac_eq : (4 : ℕ).factorization p + d.factorization p + 2 * Du.factorization p =
        (Du ^ 2 - Nu ^ 2).factorization p + 5 * Dt.factorization p := by
      have hlhs_ne : 4 * d * Nt ^ 5 * Du ^ 2 ≠ 0 := by positivity
      have hrhs_ne : (Du ^ 2 - Nu ^ 2) * Dt ^ 5 ≠ 0 := by positivity
      have h := congrArg (fun n => n.factorization p) hdiff_eq
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by norm_num) (by omega),
        Nat.factorization_mul (by omega) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hvNt, mul_zero, add_zero] at h
      exact h
    have h4_fac : (4 : ℕ).factorization p = if p = 2 then 2 else 0 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      split_ifs with hp2
      · subst hp2; rw [Nat.Prime.factorization_self Nat.prime_two]
      · have h0 : (2 : ℕ).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h))
        rw [h0]
    by_cases hpDu : p ∣ Du
    · -- p ∣ Du ⇒ p ∤ Nu ⇒ p ∤ (Du^2 - Nu^2) ⇒ v_p(Du^2 - Nu^2) = 0!
      have hpNu : ¬ p ∣ Nu := fun h => hpr.not_dvd_one (hcop_u.gcd_eq_one ▸ Nat.dvd_gcd h hpDu)
      have hp_ndvd_diff : ¬ p ∣ Du ^ 2 - Nu ^ 2 := by
        intro hdiv
        have hDu2 : p ∣ Du ^ 2 := dvd_pow hpDu (by norm_num)
        have hNu2 : p ∣ Nu ^ 2 := by
          have hsub : Du ^ 2 - (Du ^ 2 - Nu ^ 2) = Nu ^ 2 := by
            have : Nu ^ 2 ≤ Du ^ 2 := Nat.pow_le_pow_left hNu_lt_Du.le 2
            omega
          rw [← hsub]; exact Nat.dvd_sub hDu2 hdiv
        exact hpNu (hpr.dvd_of_dvd_pow hNu2)
      have hvdiff0 : (Du ^ 2 - Nu ^ 2).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd_diff
      rw [hvdiff0, zero_add, h4_fac] at hfac_eq
      split_ifs at hfac_eq ⊢ <;> omega
    · -- p ∤ Du ⇒ v_p(Du) = 0!
      have hvDu0 : Du.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpDu
      rw [hvDu0, mul_zero, add_zero, h4_fac] at hfac_eq
      split_ifs at hfac_eq ⊢ <;> omega
  -- 6. Sum over `Dt.primeFactors` to obtain the exact universal sandwich!
  have hgcd_sub_Dt : (Dt.gcd d).primeFactors ⊆ Dt.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_left Dt d), by omega⟩
  have hsum_gcd_eq :
      ∑ p ∈ (Dt.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ Dt.primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_subset hgcd_sub_Dt
    intro p hpDt hp_not
    have hpr := Nat.prime_of_mem_primeFactors hpDt
    have hp_d : ¬ p ∣ d := fun hdvd =>
      hp_not (Nat.mem_primeFactors.mpr ⟨hpr, Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpDt) hdvd,
        (Nat.gcd_pos_of_pos_left d hDt_pos).ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hp_d]; simp
  have hsum_2 :
      ∑ p ∈ Dt.primeFactors, (if p = 2 then (2 : ℝ) else 0) * Real.log (p : ℝ) ≤ 2 * Real.log 2 := by
    by_cases h2 : 2 ∈ Dt.primeFactors
    · rw [Finset.sum_eq_single 2]
      · simp
      · intro p _ hne; simp [hne]
      · intro h; exact absurd h2 h
    · have hzero : ∑ p ∈ Dt.primeFactors, (if p = 2 then (2 : ℝ) else 0) * Real.log (p : ℝ) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hne : p ≠ 2 := fun h => h2 (h ▸ hp)
          simp [hne]
      rw [hzero]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith only [hlog2]
  have hlo_sum :
      2 * Real.log (Du : ℝ) ≤
        5 * Real.log (Dt : ℝ) -
          ∑ p ∈ (Dt.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [hsum_gcd_eq, ← sum_factorization_mul_log_superset hDu_pos hDu_sub_Dt,
      ← sum_factorization_mul_log Dt hDt_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    have hv := (hval_bounds p hp).1
    have hvDt_ge : d.factorization p ≤ 5 * Dt.factorization p := by
      have h1 : 1 ≤ Dt.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      have h2 := hfpf p (Nat.prime_of_mem_primeFactors hp)
      omega
    have hcoeff : (2 * Du.factorization p : ℝ) ≤ (5 * Dt.factorization p : ℝ) - (d.factorization p : ℝ) := by
      have : ((2 * Du.factorization p : ℕ) : ℝ) ≤ ((5 * Dt.factorization p - d.factorization p : ℕ) : ℝ) := by
        exact_mod_cast hv
      rw [Nat.cast_sub hvDt_ge] at this
      push_cast at this; exact this
    have hmul := mul_le_mul_of_nonneg_right hcoeff hlog_nn
    linarith only [hmul]
  have hhi_sum :
      5 * Real.log (Dt : ℝ) -
          ∑ p ∈ (Dt.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) ≤
        2 * Real.log (Du : ℝ) + 2 * Real.log 2 := by
    rw [hsum_gcd_eq, ← sum_factorization_mul_log_superset hDu_pos hDu_sub_Dt,
      ← sum_factorization_mul_log Dt hDt_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hstep :
        ∑ p ∈ Dt.primeFactors,
          (5 * ((Dt.factorization p : ℝ) * Real.log (p : ℝ)) -
            (d.factorization p : ℝ) * Real.log (p : ℝ)) ≤
        ∑ p ∈ Dt.primeFactors,
          (2 * ((Du.factorization p : ℝ) * Real.log (p : ℝ)) +
            (if p = 2 then (2 : ℝ) else 0) * Real.log (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      have hv := (hval_bounds p hp).2
      have hvDt_ge : d.factorization p ≤ 5 * Dt.factorization p := by
        have h1 : 1 ≤ Dt.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
        have h2 := hfpf p (Nat.prime_of_mem_primeFactors hp)
        omega
      have hcoeff : (5 * Dt.factorization p : ℝ) - (d.factorization p : ℝ) ≤
          (2 * Du.factorization p : ℝ) + (if p = 2 then (2 : ℝ) else 0) := by
        have : ((5 * Dt.factorization p - d.factorization p : ℕ) : ℝ) ≤
            ((2 * Du.factorization p + (if p = 2 then 2 else 0) : ℕ) : ℝ) := by
          exact_mod_cast hv
        rw [Nat.cast_sub hvDt_ge, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at this
        split_ifs at this ⊢ <;> norm_num at this ⊢ <;> linarith only [this]
      have hmul := mul_le_mul_of_nonneg_right hcoeff hlog_nn
      linarith only [hmul]
    rw [Finset.sum_add_distrib] at hstep
    linarith only [hstep, hsum_2]
  have htw_lo : (4 / 5 : ℝ) * Real.log (Du : ℝ) ≤ kummerTwistHeight d (curveKummerPoint t) := by
    rw [htwist_exact]; linarith only [hlo_sum]
  have htw_hi : kummerTwistHeight d (curveKummerPoint t) ≤
      (4 / 5 : ℝ) * Real.log (Du : ℝ) + (4 / 5 : ℝ) * Real.log 2 := by
    rw [htwist_exact]; linarith only [hhi_sum]
  have hspec := (kummerCanonicalHeight_spec hd hon hne).2.1
  exact ⟨⟨hon, hne⟩, htwist_exact, ⟨htw_lo, htw_hi⟩,
    ⟨by linarith only [htw_lo, hspec.1], by linarith only [htw_hi, hspec.2]⟩⟩

/-- **주 정리 97.8 (`genusTwo_canonicalKummerHeight_implies_abc` — 단일 종수-2 표준 Kummer 높이 상계 $\implies$ 전체 `AbcConjecture`!!)**:
임의의 $\varepsilon > 0$에 대해 상수 $C_\varepsilon \in \mathbb{R}$가 존재하여, 모든 **5제곱-인수-자유** $d \ge 1$과
$C_{5, d} : u^2 + 4 d t^5 = 1$ 위의 모든 유리점 $(u, t) \in C_{5, d}(\mathbb{Q})$ ($t > 0$)가
$$\hat{h}_{5, d}\bigl(w_{\mathbb{Z}}(P)\bigr) \;\le\; \Bigl(\frac{4}{5} + \varepsilon\Bigr) \log(\operatorname{rad}(2 d)) + C_\varepsilon$$
를 만족하면 **전체 `AbcConjecture`가 무조건적으로 성립한다**! -/
theorem genusTwo_canonicalKummerHeight_implies_abc
    (hKummer : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
      ∀ (d : ℕ), 1 ≤ d → FifthPowerFree d →
        ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
          kummerCanonicalHeight d (curveKummerPoint t) ≤
            ((4 / 5 : ℝ) + ε) * Real.log (rad (2 * d) : ℝ) + C) :
    AbcConjecture := by
  apply genus_two_cmTwist_sharp_mordell_implies_abc
  intro ε hε
  obtain ⟨C, hC⟩ := hKummer ((4 / 5 : ℝ) * ε) (by positivity)
  set B : ℝ := (5 / 4 : ℝ) * (C + Real.log 53346 / 3)
  refine ⟨Real.exp B + 1, by positivity, fun d hd u t ht hcurve => ?_⟩
  -- Factor `d = m^5 * d₀` with `d₀` fifth-power-free, absorbing `m` into `t' = m * t`!
  obtain ⟨m, d₀, hm_pos, hd0_pos, hfpf0, hd_eq, hd0_dvd⟩ := exists_fifthPowerFree_factorization hd
  set t' : ℚ := (m : ℚ) * t
  have ht'_pos : 0 < t' := mul_pos (by exact_mod_cast hm_pos) ht
  have hcurve' : u ^ 2 + 4 * (d₀ : ℚ) * t' ^ 5 = 1 := by
    have hd_q : (d : ℚ) = (m : ℚ) ^ 5 * (d₀ : ℚ) := by exact_mod_cast hd_eq
    calc u ^ 2 + 4 * (d₀ : ℚ) * t' ^ 5
        = u ^ 2 + 4 * ((m : ℚ) ^ 5 * (d₀ : ℚ)) * t ^ 5 := by dsimp only [t']; ring
      _ = u ^ 2 + 4 * (d : ℚ) * t ^ 5 := by rw [← hd_q]
      _ = 1 := hcurve
  have hsand := (curveKummerPoint_twistHeight_exact_and_sandwich hd0_pos hfpf0 hcurve' ht'_pos).2.2.2.1
  have hkh := hC d₀ hd0_pos hfpf0 u t' ht'_pos hcurve'
  have hrad_le : rad (2 * d₀) ≤ rad (2 * d) := by
    have hsub : (2 * d₀).primeFactors ⊆ (2 * d).primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_trans (Nat.dvd_of_mem_primeFactors hp) (mul_dvd_mul_left 2 hd0_dvd), by omega⟩
    exact Nat.le_of_dvd (rad_pos (2 * d)) (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hlog_rad_le : Real.log (rad (2 * d₀) : ℝ) ≤ Real.log (rad (2 * d) : ℝ) :=
    Real.log_le_log (by exact_mod_cast rad_pos (2 * d₀)) (by exact_mod_cast hrad_le)
  have hlog_u : Real.log (u.den : ℝ) ≤ (1 + ε) * Real.log (rad (2 * d) : ℝ) + B := by
    have h1 : (4 / 5 : ℝ) * Real.log (u.den : ℝ) ≤
        ((4 / 5 : ℝ) + (4 / 5 : ℝ) * ε) * Real.log (rad (2 * d) : ℝ) + C + Real.log 53346 / 3 := by
      have hpos_coeff : (0 : ℝ) ≤ (4 / 5 : ℝ) + (4 / 5 : ℝ) * ε := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlog_rad_le hpos_coeff
      linarith only [hsand, hkh, hmul]
    dsimp only [B]
    linarith only [h1]
  have hrad_pos : (0 : ℝ) < (rad (2 * d) : ℝ) := by exact_mod_cast rad_pos (2 * d)
  have hu_pos : (0 : ℝ) < (u.den : ℝ) := by exact_mod_cast u.den_pos
  have hexp_bound : (u.den : ℝ) ≤ Real.exp B * (rad (2 * d) : ℝ) ^ (1 + ε) := by
    calc (u.den : ℝ) = Real.exp (Real.log (u.den : ℝ)) := (Real.exp_log hu_pos).symm
      _ ≤ Real.exp ((1 + ε) * Real.log (rad (2 * d) : ℝ) + B) := Real.exp_le_exp.mpr hlog_u
      _ = Real.exp B * Real.exp ((1 + ε) * Real.log (rad (2 * d) : ℝ)) := by rw [add_comm, Real.exp_add]
      _ = Real.exp B * (rad (2 * d) : ℝ) ^ (1 + ε) := by
          rw [mul_comm (1 + ε), ← Real.rpow_def_of_pos hrad_pos]
  have hrpow_pos : 0 < (rad (2 * d) : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hrad_pos _
  linarith only [hexp_bound, hrpow_pos]

/-- **정리 97.9 (`abc_implies_genusTwo_canonicalKummerHeight` — 역방향 함의: `AbcConjecture` $\implies$ $\hat{h}_{5, d} \le (4 + \varepsilon)\log(\operatorname{rad}(2 d)) + C_\varepsilon$)**:
`AbcConjecture`가 성립하면 모든 5제곱-인수-자유 $d \ge 1$과 모든 $(u, t) \in C_{5, d}(\mathbb{Q})$ ($t > 0$)에 대해
$$\hat{h}_{5, d}\bigl(w_{\mathbb{Z}}(P)\bigr) \;\le\; (4 + \varepsilon) \log(\operatorname{rad}(2 d)) + C_\varepsilon$$
가 성립한다! -/
theorem abc_implies_genusTwo_canonicalKummerHeight (habc : AbcConjecture) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
      ∀ (d : ℕ), 1 ≤ d → FifthPowerFree d →
        ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
          kummerCanonicalHeight d (curveKummerPoint t) ≤
            (4 + ε) * Real.log (rad (2 * d) : ℝ) + C := by
  intro ε hε
  obtain ⟨K, hK_pos, hK⟩ :=
    abc_implies_cmTwist_effective_mordell (p := 5) (by norm_num) habc ((5 / 4 : ℝ) * ε) (by positivity)
  refine ⟨(4 / 5 : ℝ) * Real.log K + (4 / 5 : ℝ) * Real.log 2 + Real.log 33 / 3,
    fun d hd hfpf u t ht hcurve => ?_⟩
  have hbound := hK d hd u t ht hcurve
  have hsand := (curveKummerPoint_twistHeight_exact_and_sandwich hd hfpf hcurve ht).2.2.2.2
  have hu_pos : (0 : ℝ) < (u.den : ℝ) := by exact_mod_cast u.den_pos
  have hrad_pos : (0 : ℝ) < (rad (2 * d) : ℝ) := by exact_mod_cast rad_pos (2 * d)
  have hlog_u : Real.log (u.den : ℝ) ≤ Real.log K + (5 + (5 / 4 : ℝ) * ε) * Real.log (rad (2 * d) : ℝ) := by
    have h1 := Real.log_le_log hu_pos hbound.le
    rw [Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos hrad_pos _).ne',
      Real.log_rpow hrad_pos] at h1
    have hexp : ((5 : ℕ) : ℝ) / (((5 : ℕ) : ℝ) - 4) = 5 := by norm_num
    rw [hexp] at h1
    exact h1
  linarith only [hsand, hlog_u]

/-- **주 정리 97.10 (`unconditional_genusTwo_canonicalKummerHeight_two_prime_polylog` — 종수-2 표준 Kummer 높이의 무조건적 순수 다항-로그 상계!!)**:
임의의 무제곱 $d \ge 1$ ($\omega(d) \to \infty$ 무제한!), 임의의 두 거대 소수 $r_1, r_2$, 그리고
$C_{5, d} : u^2 + 4 d t^5 = 1$ 위의 모든 유리점 $(u, t) \in C_{5, d}(\mathbb{Q})$ ($t > 0$)이
$t$의 분자·분모가 $\{r_1, r_2\}$로만 지지되면, **완전히 무조건적으로** 표준 Kummer 높이가 순수 다항-로그 상계를 만족한다:
$$\hat{h}_{5, d}\bigl(w_{\mathbb{Z}}(P)\bigr) \;\le\;
  3277 \cdot \bigl(4 \cdot (\log(2 d r_1 r_2) + 2)\bigr)^{7800} + 2!$$ -/
theorem unconditional_genusTwo_canonicalKummerHeight_two_prime_polylog
    {d r₁ r₂ : ℕ} (hd : 1 ≤ d) (hd_sqf : Squarefree d)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {u t : ℚ} (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1) (ht_pos : 0 < t)
    (hsupp : ∀ ℓ : ℕ, Nat.Prime ℓ → (ℓ ∣ t.num.natAbs ∨ ℓ ∣ t.den) → ℓ = r₁ ∨ ℓ = r₂) :
    kummerCanonicalHeight d (curveKummerPoint t) ≤
      3277 * (4 * (Real.log ((2 * d * r₁ * r₂ : ℕ) : ℝ) + 2)) ^ (7800 : ℕ) + 2 := by
  have hpoly := unconditional_uniform_genus_cmTwist_two_prime_unit_pure_polylog
    (p := 5) (by norm_num) hd hd_sqf hr₁ hr₂ hcurve ht_pos hsupp
  have hsand := (curveKummerPoint_twistHeight_exact_and_sandwich
    hd (fifthPowerFree_of_squarefree hd_sqf) hcurve ht_pos).2.2.2.2
  have hlog2_lt : Real.log (2 : ℝ) < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact h2
  have hlog33_lt : Real.log (33 : ℝ) < 3.6 := by
    have h33 : (33 : ℝ) < Real.exp 3.6 := by
      have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h36 : Real.exp 3.6 = Real.exp 1 ^ 3 * Real.exp 0.6 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; norm_num
      have hpow : (2.71 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [h36]
      have he06_better : (1.78 : ℝ) ≤ Real.exp 0.6 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
        norm_num at this; linarith only [this]
      nlinarith only [hpow, he06_better]
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact h33
  have hlog_nn : 0 ≤ Real.log ((2 * d * r₁ * r₂ : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hd) hr₁) hr₂)
  have hP_nn : 0 ≤ (4 * (Real.log ((2 * d * r₁ * r₂ : ℕ) : ℝ) + 2)) ^ (7800 : ℕ) :=
    pow_nonneg (by linarith only [hlog_nn]) 7800
  have hconst : (4 / 5 : ℝ) * Real.log 2 + Real.log 33 / 3 ≤ 2 := by
    linarith only [hlog2_lt, hlog33_lt]
  have hsand' : kummerCanonicalHeight d (curveKummerPoint t) ≤
      (4 / 5 : ℝ) * Real.log (u.den : ℝ) + ((4 / 5 : ℝ) * Real.log 2 + Real.log 33 / 3) := by
    linarith only [hsand]
  have hcomb : ∀ (H L P : ℝ), 0 ≤ P →
      L ≤ 4096 * P → H ≤ (4 / 5 : ℝ) * L + ((4 / 5 : ℝ) * Real.log 2 + Real.log 33 / 3) →
      H ≤ 3277 * P + 2 := by
    intro H L P hP hL hH
    linarith only [hP, hL, hH, hconst]
  exact hcomb _ _ _ hP_nn hpoly hsand'

end AbcResearch.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight
