import Mathlib
import AbcResearch.Geometry.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight

/-!
# 모듈 98: 종수-2 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d}$의 10개 쌍이차 덧셈 형식 $B_{ij}$,
# $d$-독립 평행사변형 법칙, 및 무조건적 Lang–Silverman 표준 높이 하계

모듈 97에서 단일 종수-2 가족 $C_{5, d} : u^2 + 4 d t^5 = 1$의 정규화 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d}$와
비틀림 매개변수 $d$에 완전히 무관한(ZERO $\log d$ 오차) 전역 표준 높이 $\hat{h}_{5, d}$를 구축하였다.
본 모듈 98에서는 이 Kummer 기하 구조를 완성하는 **세 가지 새로운 핵심 정리**를 100% `sorry`-없이 형식화한다:

1. **10개 정수 계수 쌍이차 덧셈 형식 $B_{ij}(d, w, w')$와 곡선쌍 정확한 덧셈 법칙**
   (`kummerBiquad_symmetry_and_diagonal`, `curve_pair_kummerAddition_exact`):
   모든 계수가 $[-8, 4]$ 안의 작은 정수인 대칭 쌍이차 형식 $B_{ij}(d, w, w')$ ($0 \le i, j \le 3$)를 구성하고,
   - 대각선 위에서 $B_{11}=B_{12}=B_{23}=B_{33}=0$, $B_{13}=-2 d \widetilde{K}_d$, $B_{22}=4 d \widetilde{K}_d$,
     $B_{14}=D_1$, $B_{24}=D_2$, $B_{34}=D_3$, $B_{44}=2 D_4$로 Kummer 방정식과 차수-4 배가 사상을 **정확히 복원**함을 증명한다.
   - 항등점 $O=(0,0,0,1)$에서 $B_{ij}(w, O) = 2 d^2 w_i w_j$, 5-비틀림 $(T_1, T_2)$에서 $B_{01}(T_1, T_2) = -d$ (나머지 $0$)을 증명한다.
   - $C_{5, d}$ 위의 임의의 두 점 $P = (u_1, t_1)$, $Q = (u_2, t_2)$에 대해 명시적 합/차 점
     $$w_\pm = \bigl(2 d (t_1 - t_2)^2,\; 2 d (t_1 - t_2)^2 (t_1 + t_2),\; 2 d (t_1 - t_2)^2 t_1 t_2,\; 1 - 2 d (t_1 + t_2) t_1^2 t_2^2 \mp u_1 u_2\bigr)$$
     이 모두 $\widetilde{\mathcal{K}}_{5, d}$ 위에 놓이고 모든 $16$개 성분에서 정확한 계수-2 Kummer 덧셈 항등식
     $$(w_+)_i (w_-)_j + (w_+)_j (w_-)_i = 4 (t_1 - t_2)^2 \cdot B_{ij}\bigl(w(P), w(Q)\bigr)$$
     을 만족함을 증명한다!

2. **$d$-독립 전역 평행사변형 부등식 & 표준 높이 평행사변형 법칙**
   (`kummerTwistHeight_parallelogram_universal_upper`, `kummerCanonicalHeight_exact_parallelogram_law`,
   `curve_pair_kummerTwistHeight_parallelogram_unconditional`):
   임의의 Kummer 덧셈 사중항 $(w, w', w_+, w_-)$에 대해 무한소와 모든 유한 소수 $p$에서
   척도 인자 $\lambda$와 가중 인자 $d^{4/5}$가 곱 공식으로 **정확히 상쇄**되어,
   **$d$와 $\lambda$에 완전히 무관한** 절대 상계
   $$h^{\mathrm{tw}}_d(w_+) + h^{\mathrm{tw}}_d(w_-) \;\le\; 2 h^{\mathrm{tw}}_d(w) + 2 h^{\mathrm{tw}}_d(w') + \log 208$$
   이 성립한다! 이로부터 Tate 극한에서 정확한 평행사변형 법칙
   $$\hat{h}_{5, d}(w_+) + \hat{h}_{5, d}(w_-) = 2 \hat{h}_{5, d}(w) + 2 \hat{h}_{5, d}(w')$$
   이 단 몇 줄 만에 도출된다!

3. **무조건적 명시적 Lang–Silverman 표준 높이 하계 & 거대 $d$ 비비틀림 정리**
   (`unconditional_lang_silverman_kummerHeight_lower_bound`, `unconditional_curve_point_infinite_order_of_large_d`):
   모든 5제곱-인수-자유 $d \ge 1$과 모든 유리점 $P = (u, t) \in C_{5, d}(\mathbb{Q})$ ($t > 0$)에 대해:
   $$\hat{h}_{5, d}\bigl(w_{\mathbb{Z}}(P)\bigr) \;\ge\; \frac{2}{25} \log(4 d) - \frac{\log 53346}{3}$$
   (무제곱 $d \ge 1$에서는 4배 더 날카로운 $\hat{h}_{5, d}(w_{\mathbb{Z}}(P)) \ge \frac{8}{25} \log(4 d) - \frac{\log 53346}{3}$!)
   따라서 **모든 무제곱 $d \ge 22000$** (및 모든 5제곱-인수-자유 $d \ge 10^{20}$)에서
   $C_{5, d}(\mathbb{Q})$ 위의 모든 $t > 0$ 유리점은 $\hat{h}_{5, d}(w_{\mathbb{Z}}(P)) > 0$인 **무한 위수 비비틀림 점**임이
   무조건적으로 증명된다!
-/

namespace AbcResearch.GenusTwoBiquadraticParallelogramAndLangLowerBound

open AbcResearch
open AbcResearch.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight

/-! ## 제1부: 10개 정수 계수 쌍이차 덧셈 형식 $B_{ij}(d, w, w')$와 대각선·곡선쌍 항등식 -/

/-- 쌍이차 덧셈 형식 $B_{00}(d, w, u)$ (차수 $(2, 2)$, 가중치 $-4$, $L_1 = 32$). -/
def kb00 {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) : R :=
  2 * d ^ 2 * (w.1 ^ 2 * u.2.2.2 ^ 2 + u.1 ^ 2 * w.2.2.2 ^ 2 +
    2 * (w.1 * w.2.1 * u.2.2.1 * u.2.2.2 + u.1 * u.2.1 * w.2.2.1 * w.2.2.2) -
    2 * (w.1 * w.2.2.1 * u.2.1 * u.2.2.2 + u.1 * u.2.2.1 * w.2.1 * w.2.2.2) -
    2 * w.1 * w.2.2.2 * u.1 * u.2.2.2 +
    w.2.1 ^ 2 * u.2.2.1 ^ 2 + u.2.1 ^ 2 * w.2.2.1 ^ 2 -
    2 * w.2.1 * w.2.2.1 * u.2.1 * u.2.2.1)

/-- 쌍이차 덧셈 형식 $B_{01}(d, w, u)$ (가중치 $-3$, $L_1 = 36$). -/
def kb01 {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) : R :=
  d * (-(w.1 ^ 2 * u.2.1 ^ 2 + u.1 ^ 2 * w.2.1 ^ 2) + 2 * w.1 * w.2.1 * u.1 * u.2.1) +
  2 * d ^ 2 * ((w.1 * w.2.1 * u.2.2.2 ^ 2 + u.1 * u.2.1 * w.2.2.2 ^ 2) +
    2 * (w.1 * w.2.2.1 * u.2.2.1 * u.2.2.2 + u.1 * u.2.2.1 * w.2.2.1 * w.2.2.2) -
    (w.1 * w.2.2.2 * u.2.1 * u.2.2.2 + u.1 * u.2.2.2 * w.2.1 * w.2.2.2) -
    2 * (w.1 * w.2.2.2 * u.2.2.1 ^ 2 + u.1 * u.2.2.2 * w.2.2.1 ^ 2) -
    (w.2.1 ^ 2 * u.2.2.1 * u.2.2.2 + u.2.1 ^ 2 * w.2.2.1 * w.2.2.2) +
    (w.2.1 * w.2.2.1 * u.2.1 * u.2.2.2 + u.2.1 * u.2.2.1 * w.2.1 * w.2.2.2))

/-- 쌍이차 덧셈 형식 $B_{02}(d, w, u)$ (가중치 $-2$, $L_1 = 22$). -/
def kb02 {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) : R :=
  d * ((w.1 ^ 2 * u.1 * u.2.2.2 + u.1 ^ 2 * w.1 * w.2.2.2) +
    (w.1 ^ 2 * u.2.1 * u.2.2.1 + u.1 ^ 2 * w.2.1 * w.2.2.1) -
    (w.1 * w.2.1 * u.2.1 ^ 2 + u.1 * u.2.1 * w.2.1 ^ 2)) +
  2 * d ^ 2 * ((w.1 * w.2.2.1 * u.2.2.2 ^ 2 + u.1 * u.2.2.1 * w.2.2.2 ^ 2) +
    (w.1 * w.2.2.2 * u.2.2.1 * u.2.2.2 + u.1 * u.2.2.2 * w.2.2.1 * w.2.2.2) -
    (w.2.1 * w.2.2.1 * u.2.2.1 * u.2.2.2 + u.2.1 * u.2.2.1 * w.2.2.1 * w.2.2.2) -
    w.2.1 * w.2.2.2 * u.2.1 * u.2.2.2 - w.2.2.1 ^ 2 * u.2.2.1 ^ 2)

/-- 쌍이차 덧셈 형식 $B_{03}(d, w, u)$ (가중치 $-1$, $L_1 = 33$; 대각선 $= D_1$). -/
def kb03 {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) : R :=
  d * ((w.1 ^ 2 * u.2.1 * u.2.2.2 + u.1 ^ 2 * w.2.1 * w.2.2.2) +
    (w.1 ^ 2 * u.2.2.1 ^ 2 + u.1 ^ 2 * w.2.2.1 ^ 2) +
    3 * (w.1 * w.2.1 * u.1 * u.2.2.2 + u.1 * u.2.1 * w.1 * w.2.2.2) -
    (w.1 * w.2.1 * u.2.1 * u.2.2.1 + u.1 * u.2.1 * w.2.1 * w.2.2.1) +
    2 * w.1 * w.2.2.1 * u.1 * u.2.2.1 -
    (w.1 * w.2.2.1 * u.2.1 ^ 2 + u.1 * u.2.2.1 * w.2.1 ^ 2) +
    w.2.1 ^ 2 * u.2.1 ^ 2) +
  2 * d ^ 2 * ((w.1 * w.2.2.2 * u.2.2.2 ^ 2 + u.1 * u.2.2.2 * w.2.2.2 ^ 2) +
    (w.2.1 * w.2.2.2 * u.2.2.1 * u.2.2.2 + u.2.1 * u.2.2.2 * w.2.2.1 * w.2.2.2) +
    2 * (w.2.2.1 ^ 2 * u.2.2.1 * u.2.2.2 + u.2.2.1 ^ 2 * w.2.2.1 * w.2.2.2))

/-- 쌍이차 덧셈 형식 $B_{11}(d, w, u)$ (가중치 $-2$, $L_1 = 52$). -/
def kb11 {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) : R :=
  2 * d * (-(w.1 ^ 2 * u.1 * u.2.2.2 + u.1 ^ 2 * w.1 * w.2.2.2) +
    (w.1 ^ 2 * u.2.1 * u.2.2.1 + u.1 ^ 2 * w.2.1 * w.2.2.1) -
    2 * (w.1 * w.2.1 * u.1 * u.2.2.1 + u.1 * u.2.1 * w.1 * w.2.2.1) +
    (w.1 * w.2.1 * u.2.1 ^ 2 + u.1 * u.2.1 * w.2.1 ^ 2)) +
  2 * d ^ 2 * (-4 * (w.1 * w.2.2.2 * u.2.2.1 * u.2.2.2 + u.1 * u.2.2.2 * w.2.2.1 * w.2.2.2) +
    (w.2.1 ^ 2 * u.2.2.2 ^ 2 + u.2.1 ^ 2 * w.2.2.2 ^ 2) +
    2 * (w.2.1 * w.2.2.2 * u.2.2.1 ^ 2 + u.2.1 * u.2.2.2 * w.2.2.1 ^ 2) +
    2 * w.2.2.1 ^ 2 * u.2.2.1 ^ 2)

/-- 쌍이차 덧셈 형식 $B_{12}(d, w, u)$ (가중치 $-1$, $L_1 = 20$). -/
def kb12 {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) : R :=
  d * ((w.1 ^ 2 * u.2.1 * u.2.2.2 + u.1 ^ 2 * w.2.1 * w.2.2.2) -
    (w.1 ^ 2 * u.2.2.1 ^ 2 + u.1 ^ 2 * w.2.2.1 ^ 2) -
    (w.1 * w.2.1 * u.1 * u.2.2.2 + u.1 * u.2.1 * w.1 * w.2.2.2) -
    (w.1 * w.2.1 * u.2.1 * u.2.2.1 + u.1 * u.2.1 * w.2.1 * w.2.2.1) +
    2 * w.1 * w.2.2.1 * u.1 * u.2.2.1 +
    (w.1 * w.2.2.1 * u.2.1 ^ 2 + u.1 * u.2.2.1 * w.2.1 ^ 2)) +
  2 * d ^ 2 * ((w.2.1 * w.2.2.1 * u.2.2.2 ^ 2 + u.2.1 * u.2.2.1 * w.2.2.2 ^ 2) -
    (w.2.1 * w.2.2.2 * u.2.2.1 * u.2.2.2 + u.2.1 * u.2.2.2 * w.2.2.1 * w.2.2.2))

/-- 쌍이차 덧셈 형식 $B_{13}(d, w, u)$ (가중치 $0$, $L_1 = 25$; 대각선 $= D_2$). -/
def kb13 {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) : R :=
  -(w.1 ^ 2 * u.1 ^ 2) +
  d * (2 * (w.1 * w.2.1 * u.2.2.1 ^ 2 + u.1 * u.2.1 * w.2.2.1 ^ 2) +
    2 * (w.1 * w.2.2.1 * u.1 * u.2.2.2 + u.1 * u.2.2.1 * w.1 * w.2.2.2) +
    2 * (w.1 * w.2.2.1 * u.2.1 * u.2.2.1 + u.1 * u.2.2.1 * w.2.1 * w.2.2.1) -
    (w.1 * w.2.2.2 * u.2.1 ^ 2 + u.1 * u.2.2.2 * w.2.1 ^ 2) +
    (w.2.1 ^ 2 * u.2.1 * u.2.2.1 + u.2.1 ^ 2 * w.2.1 * w.2.2.1)) +
  2 * d ^ 2 * ((w.2.1 * w.2.2.2 * u.2.2.2 ^ 2 + u.2.1 * u.2.2.2 * w.2.2.2 ^ 2) -
    2 * w.2.2.1 * w.2.2.2 * u.2.2.1 * u.2.2.2)

/-- 쌍이차 덧셈 형식 $B_{22}(d, w, u)$ (가중치 $0$, $L_1 = 32$). -/
def kb22 {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) : R :=
  2 * d * (-(w.1 ^ 2 * u.2.2.1 * u.2.2.2 + u.1 ^ 2 * w.2.2.1 * w.2.2.2) +
    (w.1 * w.2.1 * u.2.1 * u.2.2.2 + u.1 * u.2.1 * w.2.1 * w.2.2.2) +
    (w.1 * w.2.1 * u.2.2.1 ^ 2 + u.1 * u.2.1 * w.2.2.1 ^ 2) +
    (w.1 * w.2.2.1 * u.1 * u.2.2.2 + u.1 * u.2.2.1 * w.1 * w.2.2.2) -
    (w.1 * w.2.2.1 * u.2.1 * u.2.2.1 + u.1 * u.2.2.1 * w.2.1 * w.2.2.1) -
    (w.1 * w.2.2.2 * u.2.1 ^ 2 + u.1 * u.2.2.2 * w.2.1 ^ 2)) +
  2 * d ^ 2 * ((w.2.2.1 ^ 2 * u.2.2.2 ^ 2 + u.2.2.1 ^ 2 * w.2.2.2 ^ 2) -
    2 * w.2.2.1 * w.2.2.2 * u.2.2.1 * u.2.2.2)

/-- 쌍이차 덧셈 형식 $B_{23}(d, w, u)$ (가중치 $1$, $L_1 = 24$; 대각선 $= D_3$). -/
def kb23 {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) : R :=
  (w.1 ^ 2 * u.1 * u.2.1 + u.1 ^ 2 * w.1 * w.2.1) +
  d * (2 * (w.1 * w.2.1 * u.2.2.1 * u.2.2.2 + u.1 * u.2.1 * w.2.2.1 * w.2.2.2) -
    2 * (w.1 * w.2.2.1 * u.2.2.1 ^ 2 + u.1 * u.2.2.1 * w.2.2.1 ^ 2) -
    3 * w.1 * w.2.2.2 * u.1 * u.2.2.2 +
    (w.1 * w.2.2.2 * u.2.1 * u.2.2.1 + u.1 * u.2.2.2 * w.2.1 * w.2.2.1) +
    (w.2.1 ^ 2 * u.2.1 * u.2.2.2 + u.2.1 ^ 2 * w.2.1 * w.2.2.2) +
    (w.2.1 ^ 2 * u.2.2.1 ^ 2 + u.2.1 ^ 2 * w.2.2.1 ^ 2) +
    w.2.1 * w.2.2.1 * u.2.1 * u.2.2.1) +
  2 * d ^ 2 * (w.2.2.1 * w.2.2.2 * u.2.2.2 ^ 2 + u.2.2.1 * u.2.2.2 * w.2.2.2 ^ 2)

/-- 쌍이차 덧셈 형식 $B_{33}(d, w, u)$ (가중치 $2$, $L_1 = 28$; 대각선 $= 2 D_4$). -/
def kb33 {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) : R :=
  2 * (w.1 ^ 2 * u.1 * u.2.2.1 + u.1 ^ 2 * w.1 * w.2.2.1 + w.1 * w.2.1 * u.1 * u.2.1) +
  2 * d * (-(w.1 * w.2.2.2 * u.2.1 * u.2.2.2 + u.1 * u.2.2.2 * w.2.1 * w.2.2.2) -
    (w.1 * w.2.2.2 * u.2.2.1 ^ 2 + u.1 * u.2.2.2 * w.2.2.1 ^ 2) -
    (w.2.1 ^ 2 * u.2.2.1 * u.2.2.2 + u.2.1 ^ 2 * w.2.2.1 * w.2.2.2) -
    (w.2.1 * w.2.2.1 * u.2.1 * u.2.2.2 + u.2.1 * u.2.2.1 * w.2.1 * w.2.2.2) +
    (w.2.1 * w.2.2.1 * u.2.2.1 ^ 2 + u.2.1 * u.2.2.1 * w.2.2.1 ^ 2)) +
  2 * d ^ 2 * w.2.2.2 ^ 2 * u.2.2.2 ^ 2

/-- 대칭 $4 \times 4$ 쌍이차 덧셈 행렬 $B_{ij}(d, w, u)$ ($i, j \in \mathrm{Fin}\ 4$). -/
def kummerBiquad {R : Type*} [CommRing R] (d : R) :
    Fin 4 → Fin 4 → R × R × R × R → R × R × R × R → R
  | 0, 0, w, u => kb00 d w u
  | 0, 1, w, u => kb01 d w u
  | 0, 2, w, u => kb02 d w u
  | 0, 3, w, u => kb03 d w u
  | 1, 0, w, u => kb01 d w u
  | 1, 1, w, u => kb11 d w u
  | 1, 2, w, u => kb12 d w u
  | 1, 3, w, u => kb13 d w u
  | 2, 0, w, u => kb02 d w u
  | 2, 1, w, u => kb12 d w u
  | 2, 2, w, u => kb22 d w u
  | 2, 3, w, u => kb23 d w u
  | 3, 0, w, u => kb03 d w u
  | 3, 1, w, u => kb13 d w u
  | 3, 2, w, u => kb23 d w u
  | 3, 3, w, u => kb33 d w u

/-- 임의의 가환환 $R$ 위에서 4-튜플 좌표 접근자. -/
def kummerCoordR {R : Type*} : Fin 4 → R × R × R × R → R
  | 0, w => w.1
  | 1, w => w.2.1
  | 2, w => w.2.2.1
  | 3, w => w.2.2.2

/-- **정리 98.1 (`kummerBiquad_symmetry_and_diagonal` — 쌍이차 덧셈 형식의 대칭성·대각선·5-비틀림 법칙)**:
임의의 가환환 $R$ 위에서 10개 쌍이차 덧셈 형식 $B_{ij}(d, w, u)$는 다음을 모두 만족한다:
1. 완전 대칭성: $B_{ij}(w, u) = B_{ji}(w, u) = B_{ij}(u, w)$.
2. 대각선 붕괴 (Kummer 곡면 및 차수-4 배가 사상 정확한 복원!):
   - $B_{00}(w, w) = B_{01}(w, w) = B_{12}(w, w) = B_{22}(w, w) = 0$,
   - $B_{02}(w, w) = -2 d \widetilde{K}_d(w)$, $B_{11}(w, w) = 4 d \widetilde{K}_d(w)$,
   - $B_{03}(w, w) = D_1(w)$, $B_{13}(w, w) = D_2(w)$, $B_{23}(w, w) = D_3(w)$, $B_{33}(w, w) = 2 D_4(w)$.
3. 항등점 법칙: $B_{ij}(w, (0, 0, 0, 1)) = 2 d^2 w_i w_j$ ($\forall i, j$).
4. 5-비틀림 덧셈 법칙: $B_{ij}((0, 1, 0, 0), (1, 0, 0, 0)) = -d$ ($\{i, j\} = \{0, 1\}$), 나머지 $0$. -/
theorem kummerBiquad_symmetry_and_diagonal {R : Type*} [CommRing R] (d : R) (w u : R × R × R × R) :
    (∀ i j : Fin 4, kummerBiquad d i j w u = kummerBiquad d j i w u ∧
      kummerBiquad d i j w u = kummerBiquad d i j u w) ∧
    (kb00 d w w = 0 ∧ kb01 d w w = 0 ∧ kb12 d w w = 0 ∧ kb22 d w w = 0 ∧
      kb02 d w w = -2 * d * kummerQuarticPt d w ∧
      kb11 d w w = 4 * d * kummerQuarticPt d w ∧
      kb03 d w w = kummerDouble1 d w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
      kb13 d w w = kummerDouble2 d w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
      kb23 d w w = kummerDouble3 d w.1 w.2.1 w.2.2.1 w.2.2.2 ∧
      kb33 d w w = 2 * kummerDouble4 d w.1 w.2.1 w.2.2.1 w.2.2.2) ∧
    (∀ i j : Fin 4, kummerBiquad d i j w (0, 0, 0, 1) =
      2 * d ^ 2 * kummerCoordR i w * kummerCoordR j w) ∧
    (∀ i j : Fin 4, kummerBiquad d i j (0, 1, 0, 0) (1, 0, 0, 0) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -d else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      exact ⟨rfl, by simp only [kummerBiquad, kb00, kb01, kb02, kb03, kb11, kb12, kb13, kb22, kb23, kb33]; ring⟩
  · simp only [kb00, kb01, kb02, kb03, kb11, kb12, kb13, kb22, kb23, kb33,
      kummerQuarticPt, kummerQuartic, kummerDouble1, kummerDouble2, kummerDouble3, kummerDouble4]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [kummerBiquad, kummerCoordR, kb00, kb01, kb02, kb03, kb11, kb12, kb13, kb22, kb23, kb33]; ring)
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [kummerBiquad, kb00, kb01, kb02, kb03, kb11, kb12, kb13, kb22, kb23, kb33]; simp; try ring)

/-- 두 곡선점 $P = (u_1, t_1)$, $Q = (u_2, t_2) \in C_{5, d}$의 합/차 Kummer 좌표 $w(P \pm Q)$. -/
def curvePairSum {R : Type*} [CommRing R] (d u₁ t₁ u₂ t₂ : R) : R × R × R × R :=
  (2 * d * (t₁ - t₂) ^ 2,
   2 * d * (t₁ - t₂) ^ 2 * (t₁ + t₂),
   2 * d * (t₁ - t₂) ^ 2 * (t₁ * t₂),
   1 - 2 * d * (t₁ + t₂) * (t₁ * t₂) ^ 2 - u₁ * u₂)

def curvePairDiff {R : Type*} [CommRing R] (d u₁ t₁ u₂ t₂ : R) : R × R × R × R :=
  (2 * d * (t₁ - t₂) ^ 2,
   2 * d * (t₁ - t₂) ^ 2 * (t₁ + t₂),
   2 * d * (t₁ - t₂) ^ 2 * (t₁ * t₂),
   1 - 2 * d * (t₁ + t₂) * (t₁ * t₂) ^ 2 + u₁ * u₂)

/-- **정리 98.2 (`curve_pair_kummerAddition_exact` — 곡선쌍의 정확한 계수-2 Kummer 덧셈 정리!!)**:
임의의 가환환 $R$ 위에서 $u_1^2 + 4 d t_1^5 = 1$, $u_2^2 + 4 d t_2^5 = 1$을 만족하는 임의의 두 점
$P = (u_1, t_1)$, $Q = (u_2, t_2) \in C_{5, d}(R)$에 대해:
1. $w_+ = w(P + Q)$와 $w_- = w(P - Q)$는 모두 정규화 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d}$ 위에 놓인다.
2. 모든 $16$개 성분 $(i, j) \in \mathrm{Fin}\ 4 \times \mathrm{Fin}\ 4$에서 정확한 쌍이차 덧셈 항등식이 성립한다:
   $$(w_+)_i (w_-)_j + (w_+)_j (w_-)_i = 4 (t_1 - t_2)^2 \cdot B_{ij}\bigl((0, 1, t_1, -t_1^2),\ (0, 1, t_2, -t_2^2)\bigr)!$$ -/
theorem curve_pair_kummerAddition_exact {R : Type*} [CommRing R] {d u₁ t₁ u₂ t₂ : R}
    (h1 : u₁ ^ 2 + 4 * d * t₁ ^ 5 = 1) (h2 : u₂ ^ 2 + 4 * d * t₂ ^ 5 = 1) :
    kummerQuarticPt d (curvePairSum d u₁ t₁ u₂ t₂) = 0 ∧
    kummerQuarticPt d (curvePairDiff d u₁ t₁ u₂ t₂) = 0 ∧
    ∀ i j : Fin 4,
      kummerCoordR i (curvePairSum d u₁ t₁ u₂ t₂) * kummerCoordR j (curvePairDiff d u₁ t₁ u₂ t₂) +
      kummerCoordR j (curvePairSum d u₁ t₁ u₂ t₂) * kummerCoordR i (curvePairDiff d u₁ t₁ u₂ t₂) =
        4 * (t₁ - t₂) ^ 2 * kummerBiquad d i j (0, 1, t₁, -(t₁ ^ 2)) (0, 1, t₂, -(t₂ ^ 2)) := by
  have hu1 : u₁ ^ 2 = 1 - 4 * d * t₁ ^ 5 := eq_sub_of_add_eq h1
  have hu2 : u₂ ^ 2 = 1 - 4 * d * t₂ ^ 5 := eq_sub_of_add_eq h2
  have hu12 : (u₁ * u₂) ^ 2 = (1 - 4 * d * t₁ ^ 5) * (1 - 4 * d * t₂ ^ 5) := by
    rw [mul_pow, hu1, hu2]
  have hK_poly : ∀ s : R, s ^ 2 = (1 - 4 * d * t₁ ^ 5) * (1 - 4 * d * t₂ ^ 5) →
      kummerQuartic d
        (2 * d * (t₁ - t₂) ^ 2)
        (2 * d * (t₁ - t₂) ^ 2 * (t₁ + t₂))
        (2 * d * (t₁ - t₂) ^ 2 * (t₁ * t₂))
        (1 - 2 * d * (t₁ + t₂) * (t₁ * t₂) ^ 2 + s) = 0 := by
    intro s hs
    have hfac :
        kummerQuartic d
          (2 * d * (t₁ - t₂) ^ 2)
          (2 * d * (t₁ - t₂) ^ 2 * (t₁ + t₂))
          (2 * d * (t₁ - t₂) ^ 2 * (t₁ * t₂))
          (1 - 2 * d * (t₁ + t₂) * (t₁ * t₂) ^ 2 + s) =
        4 * d ^ 3 * (t₁ - t₂) ^ 6 * (s ^ 2 - (1 - 4 * d * t₁ ^ 5) * (1 - 4 * d * t₂ ^ 5)) := by
      simp only [kummerQuartic]; ring
    rw [hfac, hs, sub_self, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · have hneg : (-(u₁ * u₂)) ^ 2 = (1 - 4 * d * t₁ ^ 5) * (1 - 4 * d * t₂ ^ 5) := by
      rw [neg_sq]; exact hu12
    have h := hK_poly (-(u₁ * u₂)) hneg
    simpa only [kummerQuarticPt, curvePairSum, sub_eq_add_neg] using h
  · exact hK_poly (u₁ * u₂) hu12
  · intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [kummerCoordR, curvePairSum, curvePairDiff, kummerBiquad,
        kb00, kb01, kb02, kb03, kb11, kb12, kb13, kb22, kb23, kb33];
       ring_nf; try rw [hu1]; try rw [hu2]; ring)

/-! ## 제2부: $d$-독립 평행사변형 부등식과 표준 높이 평행사변형 법칙 -/

/-- 정수 Kummer 덧셈 사중항:
$(w_+)_i (w_-)_j + (w_+)_j (w_-)_i = \lambda \cdot B_{ij}(d, w, w')$ ($\lambda \in \mathbb{Z} \setminus \{0\}$). -/
def IsKummerAddQuad (d : ℤ) (w w' wPlus wMinus : ℤ × ℤ × ℤ × ℤ) : Prop :=
  ∃ lam : ℤ, lam ≠ 0 ∧ ∀ i j : Fin 4,
    kummerCoord i wPlus * kummerCoord j wMinus + kummerCoord j wPlus * kummerCoord i wMinus =
      lam * kummerBiquad d i j w w'

/-- 3줄 아르키메데스 대칭-외적 하계:
임의의 실벡터 $u, v \in \mathbb{R}^4$에 대해 $\max_{i,j} |u_i v_j + u_j v_i| \ge \frac{1}{2} \|u\|_\infty \|v\|_\infty$. -/
private lemma exists_pair_sym_prod_ge_half (u v : Fin 4 → ℝ) :
    let Mu := max (max |u 0| |u 1|) (max |u 2| |u 3|)
    let Mv := max (max |v 0| |v 1|) (max |v 2| |v 3|)
    ∃ i j : Fin 4, (1 / 2 : ℝ) * Mu * Mv ≤ |u i * v j + u j * v i| := by
  intro Mu Mv
  have hex_max : ∀ f : Fin 4 → ℝ,
      ∃ k : Fin 4, |f k| = max (max |f 0| |f 1|) (max |f 2| |f 3|) := by
    intro f
    rcases max_choice (max |f 0| |f 1|) (max |f 2| |f 3|) with h | h
    · rcases max_choice |f 0| |f 1| with h1 | h1
      · exact ⟨0, by rw [h, h1]⟩
      · exact ⟨1, by rw [h, h1]⟩
    · rcases max_choice |f 2| |f 3| with h1 | h1
      · exact ⟨2, by rw [h, h1]⟩
      · exact ⟨3, by rw [h, h1]⟩
  obtain ⟨i, hi⟩ := hex_max u
  obtain ⟨j, hj⟩ := hex_max v
  have hMu_nn : 0 ≤ Mu := by dsimp only [Mu]; rw [← hi]; exact abs_nonneg (u i)
  have hMv_nn : 0 ≤ Mv := by dsimp only [Mv]; rw [← hj]; exact abs_nonneg (v j)
  have hle_u : ∀ k : Fin 4, |u k| ≤ Mu := fun k => by
    fin_cases k
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hle_v : ∀ k : Fin 4, |v k| ≤ Mv := fun k => by
    fin_cases k
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hboth : (1 / 2 : ℝ) * Mu ≤ |u j| ∧ (1 / 2 : ℝ) * Mv ≤ |v i|
  · refine ⟨i, i, ?_⟩
    have hdiag : |u i * v i + u i * v i| = 2 * |u i| * |v i| := by
      rw [show u i * v i + u i * v i = 2 * (u i * v i) by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    rw [hdiag, hi]
    nlinarith only [hboth.2, hMu_nn, hMv_nn]
  · refine ⟨i, j, ?_⟩
    have hcross : |u j * v i| ≤ (1 / 2 : ℝ) * Mu * Mv := by
      rw [abs_mul]
      by_cases hu : |u j| ≤ (1 / 2 : ℝ) * Mu
      · calc |u j| * |v i| ≤ ((1 / 2 : ℝ) * Mu) * Mv :=
              mul_le_mul hu (hle_v i) (abs_nonneg _) (by linarith only [hMu_nn])
          _ = (1 / 2 : ℝ) * Mu * Mv := by ring
      · have hv : |v i| ≤ (1 / 2 : ℝ) * Mv := by
          by_contra h
          exact hboth ⟨by linarith only [hu], by linarith only [h]⟩
        calc |u j| * |v i| ≤ Mu * ((1 / 2 : ℝ) * Mv) :=
              mul_le_mul (hle_u j) hv (abs_nonneg _) hMu_nn
          _ = (1 / 2 : ℝ) * Mu * Mv := by ring
    have htri : |u i * v j| - |u j * v i| ≤ |u i * v j + u j * v i| := by
      have h1 := abs_add_le (u i * v j + u j * v i) (-(u j * v i))
      rw [add_neg_cancel_right, abs_neg] at h1
      linarith only [h1]
    have hmain : |u i * v j| = Mu * Mv := by rw [abs_mul, hi, hj]
    linarith only [htri, hmain, hcross]

/-- 모든 $10$개 쌍이차 덧셈 형식의 $d = 1$ 아르키메데스 $L_1$ 상계: $|B_{ij}(1, y, y')| \le 52 M^2 (M')^2$. -/
private lemma kummerBiquad_unit_abs_le {y y' : ℝ × ℝ × ℝ × ℝ} {M M' : ℝ}
    (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hy1 : |y.1| ≤ M) (hy2 : |y.2.1| ≤ M) (hy3 : |y.2.2.1| ≤ M) (hy4 : |y.2.2.2| ≤ M)
    (hu1 : |y'.1| ≤ M') (hu2 : |y'.2.1| ≤ M') (hu3 : |y'.2.2.1| ≤ M') (hu4 : |y'.2.2.2| ≤ M')
    (i j : Fin 4) :
    |kummerBiquad (1 : ℝ) i j y y'| ≤ 52 * M ^ 2 * M' ^ 2 := by
  set B : ℝ := M ^ 2 * M' ^ 2
  have hB_nn : 0 ≤ B := mul_nonneg (sq_nonneg M) (sq_nonneg M')
  have hp : ∀ (a b c e : ℝ), |a| ≤ M → |b| ≤ M → |c| ≤ M' → |e| ≤ M' → |a * b * c * e| ≤ B := by
    intro a b c e ha hb hc he
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |a| * |b| ≤ M ^ 2 := by
      rw [sq]; exact mul_le_mul ha hb (abs_nonneg b) hM
    have h2 : |c| * |e| ≤ M' ^ 2 := by
      rw [sq]; exact mul_le_mul hc he (abs_nonneg e) hM'
    have h3 : (|a| * |b|) * (|c| * |e|) ≤ M ^ 2 * M' ^ 2 :=
      mul_le_mul h1 h2 (mul_nonneg (abs_nonneg c) (abs_nonneg e)) (sq_nonneg M)
    have h4 : |a| * |b| * |c| * |e| = (|a| * |b|) * (|c| * |e|) := by ring
    dsimp only [B]; linarith only [h3, h4]
  have hp2 : ∀ (a b c e : ℝ), |a| ≤ M → |b| ≤ M → |c| ≤ M' → |e| ≤ M' → |a * b * (c * e)| ≤ B := by
    intro a b c e ha hb hc he
    rw [← mul_assoc]; exact hp a b c e ha hb hc he
  have hsq : ∀ (a c : ℝ), |a| ≤ M → |c| ≤ M' → |a ^ 2 * c ^ 2| ≤ B := fun a c ha hc => by
    rw [show a ^ 2 * c ^ 2 = a * a * c * c by ring]; exact hp a a c c ha ha hc hc
  have hsqL : ∀ (a c e : ℝ), |a| ≤ M → |c| ≤ M' → |e| ≤ M' → |a ^ 2 * c * e| ≤ B := fun a c e ha hc he => by
    rw [show a ^ 2 * c * e = a * a * c * e by ring]; exact hp a a c e ha ha hc he
  have hsqR : ∀ (a b c : ℝ), |a| ≤ M → |b| ≤ M → |c| ≤ M' → |a * b * c ^ 2| ≤ B := fun a b c ha hb hc => by
    rw [show a * b * c ^ 2 = a * b * c * c by ring]; exact hp a b c c ha hb hc hc
  have hsym : ∀ (t₁ t₂ : ℝ), |t₁| ≤ B → |t₂| ≤ B → |t₁ + t₂| ≤ 2 * B := fun t₁ t₂ h1 h2 => by
    linarith only [abs_add_le t₁ t₂, h1, h2]
  have hadd : ∀ (x z bx bz : ℝ), |x| ≤ bx * B → |z| ≤ bz * B → |x + z| ≤ (bx + bz) * B := by
    intro x z bx bz hx hz
    have h1 := abs_add_le x z
    have h2 : (bx + bz) * B = bx * B + bz * B := by ring
    linarith only [h1, hx, hz, h2]
  have hsub : ∀ (x z bx bz : ℝ), |x| ≤ bx * B → |z| ≤ bz * B → |x - z| ≤ (bx + bz) * B := by
    intro x z bx bz hx hz
    have h1 := abs_sub x z
    have h2 : (bx + bz) * B = bx * B + bz * B := by ring
    linarith only [h1, hx, hz, h2]
  have hmulc : ∀ (c x bx : ℝ), |x| ≤ bx * B → |c * x| ≤ (|c| * bx) * B := fun c x bx hx => by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg c)
  have hneg : ∀ (x bx : ℝ), |x| ≤ bx * B → |-x| ≤ bx * B := fun x bx hx => by rwa [abs_neg]
  have h1B : ∀ x : ℝ, |x| ≤ B → |x| ≤ 1 * B := fun x hx => by linarith only [hx]
  have hpR : ∀ (a b c e : ℝ), |a| ≤ M → |b| ≤ M → |c| ≤ M' → |e| ≤ M' → |c * e * a * b| ≤ B := fun a b c e ha hb hc he => by
    rw [show c * e * a * b = a * b * c * e by ring]; exact hp a b c e ha hb hc he
  have hsq' : ∀ (a c : ℝ), |a| ≤ M → |c| ≤ M' → |c ^ 2 * a ^ 2| ≤ B := fun a c ha hc => by
    rw [mul_comm]; exact hsq a c ha hc
  have hsqL' : ∀ (a b c : ℝ), |a| ≤ M → |b| ≤ M → |c| ≤ M' → |c ^ 2 * a * b| ≤ B := fun a b c ha hb hc => by
    rw [show c ^ 2 * a * b = a * b * c ^ 2 by ring]; exact hsqR a b c ha hb hc
  have hsqR' : ∀ (a c e : ℝ), |a| ≤ M → |c| ≤ M' → |e| ≤ M' → |c * e * a ^ 2| ≤ B := fun a c e ha hc he => by
    rw [show c * e * a ^ 2 = a ^ 2 * c * e by ring]; exact hsqL a c e ha hc he
  -- Prove the 10 upper-triangular bounds once and reuse by symmetry!
  have hb00 : |kb00 1 y y'| ≤ 52 * B := by
    dsimp only [kb00]
    have t1 := hsym _ _ (hsq y.1 y'.2.2.2 hy1 hu4) (hsq' y.2.2.2 y'.1 hy4 hu1)
    have t2 := hsym _ _ (hp y.1 y.2.1 y'.2.2.1 y'.2.2.2 hy1 hy2 hu3 hu4) (hpR y.2.2.1 y.2.2.2 y'.1 y'.2.1 hy3 hy4 hu1 hu2)
    have t3 := hsym _ _ (hp y.1 y.2.2.1 y'.2.1 y'.2.2.2 hy1 hy3 hu2 hu4) (hpR y.2.1 y.2.2.2 y'.1 y'.2.2.1 hy2 hy4 hu1 hu3)
    have t4 : |2 * y.1 * y.2.2.2 * y'.1 * y'.2.2.2| ≤ 2 * B := by
      rw [show 2 * y.1 * y.2.2.2 * y'.1 * y'.2.2.2 = 2 * (y.1 * y.2.2.2 * y'.1 * y'.2.2.2) by ring]
      exact le_trans (hmulc 2 _ 1 (h1B _ (hp y.1 y.2.2.2 y'.1 y'.2.2.2 hy1 hy4 hu1 hu4))) (by norm_num)
    have t5 := h1B _ (hsq y.2.1 y'.2.2.1 hy2 hu3)
    have t6 := h1B _ (hsq' y.2.2.1 y'.2.1 hy3 hu2)
    have t7 : |2 * y.2.1 * y.2.2.1 * y'.2.1 * y'.2.2.1| ≤ 2 * B := by
      rw [show 2 * y.2.1 * y.2.2.1 * y'.2.1 * y'.2.2.1 = 2 * (y.2.1 * y.2.2.1 * y'.2.1 * y'.2.2.1) by ring]
      exact le_trans (hmulc 2 _ 1 (h1B _ (hp y.2.1 y.2.2.1 y'.2.1 y'.2.2.1 hy2 hy3 hu2 hu3))) (by norm_num)
    have h2t2 := le_trans (hmulc 2 _ 2 t2) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have h2t3 := le_trans (hmulc 2 _ 2 t3) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have hall := hmulc (2 * (1 : ℝ) ^ 2) _ _
      (hsub _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hadd _ _ _ _ t1 h2t2) h2t3) t4) t5) t6) t7)
    refine le_trans hall ?_; norm_num; linarith only [hB_nn]
  have hb01 : |kb01 1 y y'| ≤ 52 * B := by
    dsimp only [kb01]
    have s1 := hneg _ 2 (hsym _ _ (hsq y.1 y'.2.1 hy1 hu2) (hsq' y.2.1 y'.1 hy2 hu1))
    have s2 : |2 * y.1 * y.2.1 * y'.1 * y'.2.1| ≤ 2 * B := by
      rw [show 2 * y.1 * y.2.1 * y'.1 * y'.2.1 = 2 * (y.1 * y.2.1 * y'.1 * y'.2.1) by ring]
      exact le_trans (hmulc 2 _ 1 (h1B _ (hp y.1 y.2.1 y'.1 y'.2.1 hy1 hy2 hu1 hu2))) (by norm_num)
    have pA := hmulc 1 _ _ (hadd _ _ _ _ s1 s2)
    have q1 := hsym _ _ (hsqR y.1 y.2.1 y'.2.2.2 hy1 hy2 hu4) (hsqR' y.2.2.2 y'.1 y'.2.1 hy4 hu1 hu2)
    have q2 := le_trans (hmulc 2 _ 2 (hsym _ _ (hp y.1 y.2.2.1 y'.2.2.1 y'.2.2.2 hy1 hy3 hu3 hu4)
      (hpR y.2.2.1 y.2.2.2 y'.1 y'.2.2.1 hy3 hy4 hu1 hu3))) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have q3 := hsym _ _ (hp y.1 y.2.2.2 y'.2.1 y'.2.2.2 hy1 hy4 hu2 hu4) (hpR y.2.1 y.2.2.2 y'.1 y'.2.2.2 hy2 hy4 hu1 hu4)
    have q4 := le_trans (hmulc 2 _ 2 (hsym _ _ (hsqR y.1 y.2.2.2 y'.2.2.1 hy1 hy4 hu3)
      (hsqR' y.2.2.1 y'.1 y'.2.2.2 hy3 hu1 hu4))) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have q5 := hsym _ _ (hsqL y.2.1 y'.2.2.1 y'.2.2.2 hy2 hu3 hu4) (hsqL' y.2.2.1 y.2.2.2 y'.2.1 hy3 hy4 hu2)
    have q6 := hsym _ _ (hp y.2.1 y.2.2.1 y'.2.1 y'.2.2.2 hy2 hy3 hu2 hu4) (hpR y.2.1 y.2.2.2 y'.2.1 y'.2.2.1 hy2 hy4 hu2 hu3)
    have pB := hmulc (2 * (1 : ℝ) ^ 2) _ _ (hadd _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hadd _ _ _ _ q1 q2) q3) q4) q5) q6)
    refine le_trans (hadd _ _ _ _ pA pB) ?_; norm_num; linarith only [hB_nn]
  have hb02 : |kb02 1 y y'| ≤ 52 * B := by
    dsimp only [kb02]
    have s1 := hsym _ _ (hsqL y.1 y'.1 y'.2.2.2 hy1 hu1 hu4) (hsqL' y.1 y.2.2.2 y'.1 hy1 hy4 hu1)
    have s2 := hsym _ _ (hsqL y.1 y'.2.1 y'.2.2.1 hy1 hu2 hu3) (hsqL' y.2.1 y.2.2.1 y'.1 hy2 hy3 hu1)
    have s3 := hsym _ _ (hsqR y.1 y.2.1 y'.2.1 hy1 hy2 hu2) (hsqR' y.2.1 y'.1 y'.2.1 hy2 hu1 hu2)
    have pA := hmulc 1 _ _ (hsub _ _ _ _ (hadd _ _ _ _ s1 s2) s3)
    have q1 := hsym _ _ (hsqR y.1 y.2.2.1 y'.2.2.2 hy1 hy3 hu4) (hsqR' y.2.2.2 y'.1 y'.2.2.1 hy4 hu1 hu3)
    have q2 := hsym _ _ (hp y.1 y.2.2.2 y'.2.2.1 y'.2.2.2 hy1 hy4 hu3 hu4) (hpR y.2.2.1 y.2.2.2 y'.1 y'.2.2.2 hy3 hy4 hu1 hu4)
    have q3 := hsym _ _ (hp y.2.1 y.2.2.1 y'.2.2.1 y'.2.2.2 hy2 hy3 hu3 hu4) (hpR y.2.2.1 y.2.2.2 y'.2.1 y'.2.2.1 hy3 hy4 hu2 hu3)
    have q4 := h1B _ (hp y.2.1 y.2.2.2 y'.2.1 y'.2.2.2 hy2 hy4 hu2 hu4)
    have q5 := h1B _ (hsq y.2.2.1 y'.2.2.1 hy3 hu3)
    have pB := hmulc (2 * (1 : ℝ) ^ 2) _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hadd _ _ _ _ q1 q2) q3) q4) q5)
    refine le_trans (hadd _ _ _ _ pA pB) ?_; norm_num; linarith only [hB_nn]
  have hb03 : |kb03 1 y y'| ≤ 52 * B := by
    dsimp only [kb03]
    have s1 := hsym _ _ (hsqL y.1 y'.2.1 y'.2.2.2 hy1 hu2 hu4) (hsqL' y.2.1 y.2.2.2 y'.1 hy2 hy4 hu1)
    have s2 := hsym _ _ (hsq y.1 y'.2.2.1 hy1 hu3) (hsq' y.2.2.1 y'.1 hy3 hu1)
    have s3 := le_trans (hmulc 3 _ 2 (hsym _ _ (hp y.1 y.2.1 y'.1 y'.2.2.2 hy1 hy2 hu1 hu4)
      (hpR y.1 y.2.2.2 y'.1 y'.2.1 hy1 hy4 hu1 hu2))) (by norm_num : (|(3 : ℝ)| * 2) * B ≤ 6 * B)
    have s4 := hsym _ _ (hp y.1 y.2.1 y'.2.1 y'.2.2.1 hy1 hy2 hu2 hu3) (hpR y.2.1 y.2.2.1 y'.1 y'.2.1 hy2 hy3 hu1 hu2)
    have s5 : |2 * y.1 * y.2.2.1 * y'.1 * y'.2.2.1| ≤ 2 * B := by
      rw [show 2 * y.1 * y.2.2.1 * y'.1 * y'.2.2.1 = 2 * (y.1 * y.2.2.1 * y'.1 * y'.2.2.1) by ring]
      exact le_trans (hmulc 2 _ 1 (h1B _ (hp y.1 y.2.2.1 y'.1 y'.2.2.1 hy1 hy3 hu1 hu3))) (by norm_num)
    have s6 := hsym _ _ (hsqR y.1 y.2.2.1 y'.2.1 hy1 hy3 hu2) (hsqR' y.2.1 y'.1 y'.2.2.1 hy2 hu1 hu3)
    have s7 := h1B _ (hsq y.2.1 y'.2.1 hy2 hu2)
    have pA := hmulc 1 _ _ (hadd _ _ _ _ (hsub _ _ _ _ (hadd _ _ _ _ (hsub _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ s1 s2) s3) s4) s5) s6) s7)
    have q1 := hsym _ _ (hsqR y.1 y.2.2.2 y'.2.2.2 hy1 hy4 hu4) (hsqR' y.2.2.2 y'.1 y'.2.2.2 hy4 hu1 hu4)
    have q2 := hsym _ _ (hp y.2.1 y.2.2.2 y'.2.2.1 y'.2.2.2 hy2 hy4 hu3 hu4) (hpR y.2.2.1 y.2.2.2 y'.2.1 y'.2.2.2 hy3 hy4 hu2 hu4)
    have q3 := le_trans (hmulc 2 _ 2 (hsym _ _ (hsqL y.2.2.1 y'.2.2.1 y'.2.2.2 hy3 hu3 hu4)
      (hsqL' y.2.2.1 y.2.2.2 y'.2.2.1 hy3 hy4 hu3))) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have pB := hmulc (2 * (1 : ℝ) ^ 2) _ _ (hadd _ _ _ _ (hadd _ _ _ _ q1 q2) q3)
    refine le_trans (hadd _ _ _ _ pA pB) ?_; norm_num; linarith only [hB_nn]
  have hb11 : |kb11 1 y y'| ≤ 52 * B := by
    dsimp only [kb11]
    have s1 := hneg _ 2 (hsym _ _ (hsqL y.1 y'.1 y'.2.2.2 hy1 hu1 hu4) (hsqL' y.1 y.2.2.2 y'.1 hy1 hy4 hu1))
    have s2 := hsym _ _ (hsqL y.1 y'.2.1 y'.2.2.1 hy1 hu2 hu3) (hsqL' y.2.1 y.2.2.1 y'.1 hy2 hy3 hu1)
    have s3 := le_trans (hmulc 2 _ 2 (hsym _ _ (hp y.1 y.2.1 y'.1 y'.2.2.1 hy1 hy2 hu1 hu3)
      (hpR y.1 y.2.2.1 y'.1 y'.2.1 hy1 hy3 hu1 hu2))) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have s4 := hsym _ _ (hsqR y.1 y.2.1 y'.2.1 hy1 hy2 hu2) (hsqR' y.2.1 y'.1 y'.2.1 hy2 hu1 hu2)
    have pA := hmulc (2 * (1 : ℝ)) _ _ (hadd _ _ _ _ (hsub _ _ _ _ (hadd _ _ _ _ s1 s2) s3) s4)
    have q1 := le_trans (hmulc (-4) _ 2 (hsym _ _ (hp y.1 y.2.2.2 y'.2.2.1 y'.2.2.2 hy1 hy4 hu3 hu4)
      (hpR y.2.2.1 y.2.2.2 y'.1 y'.2.2.2 hy3 hy4 hu1 hu4))) (by norm_num : (|(-4 : ℝ)| * 2) * B ≤ 8 * B)
    have q2 := hsym _ _ (hsq y.2.1 y'.2.2.2 hy2 hu4) (hsq' y.2.2.2 y'.2.1 hy4 hu2)
    have q3 := le_trans (hmulc 2 _ 2 (hsym _ _ (hsqR y.2.1 y.2.2.2 y'.2.2.1 hy2 hy4 hu3)
      (hsqR' y.2.2.1 y'.2.1 y'.2.2.2 hy3 hu2 hu4))) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have q4 : |2 * y.2.2.1 ^ 2 * y'.2.2.1 ^ 2| ≤ 2 * B := by
      rw [show 2 * y.2.2.1 ^ 2 * y'.2.2.1 ^ 2 = 2 * (y.2.2.1 ^ 2 * y'.2.2.1 ^ 2) by ring]
      exact le_trans (hmulc 2 _ 1 (h1B _ (hsq y.2.2.1 y'.2.2.1 hy3 hu3))) (by norm_num)
    have pB := hmulc (2 * (1 : ℝ) ^ 2) _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ q1 q2) q3) q4)
    refine le_trans (hadd _ _ _ _ pA pB) ?_; norm_num
  have hb12 : |kb12 1 y y'| ≤ 52 * B := by
    dsimp only [kb12]
    have s1 := hsym _ _ (hsqL y.1 y'.2.1 y'.2.2.2 hy1 hu2 hu4) (hsqL' y.2.1 y.2.2.2 y'.1 hy2 hy4 hu1)
    have s2 := hsym _ _ (hsq y.1 y'.2.2.1 hy1 hu3) (hsq' y.2.2.1 y'.1 hy3 hu1)
    have s3 := hsym _ _ (hp y.1 y.2.1 y'.1 y'.2.2.2 hy1 hy2 hu1 hu4) (hpR y.1 y.2.2.2 y'.1 y'.2.1 hy1 hy4 hu1 hu2)
    have s4 := hsym _ _ (hp y.1 y.2.1 y'.2.1 y'.2.2.1 hy1 hy2 hu2 hu3) (hpR y.2.1 y.2.2.1 y'.1 y'.2.1 hy2 hy3 hu1 hu2)
    have s5 : |2 * y.1 * y.2.2.1 * y'.1 * y'.2.2.1| ≤ 2 * B := by
      rw [show 2 * y.1 * y.2.2.1 * y'.1 * y'.2.2.1 = 2 * (y.1 * y.2.2.1 * y'.1 * y'.2.2.1) by ring]
      exact le_trans (hmulc 2 _ 1 (h1B _ (hp y.1 y.2.2.1 y'.1 y'.2.2.1 hy1 hy3 hu1 hu3))) (by norm_num)
    have s6 := hsym _ _ (hsqR y.1 y.2.2.1 y'.2.1 hy1 hy3 hu2) (hsqR' y.2.1 y'.1 y'.2.2.1 hy2 hu1 hu3)
    have pA := hmulc 1 _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ s1 s2) s3) s4) s5) s6)
    have q1 := hsym _ _ (hsqR y.2.1 y.2.2.1 y'.2.2.2 hy2 hy3 hu4) (hsqR' y.2.2.2 y'.2.1 y'.2.2.1 hy4 hu2 hu3)
    have q2 := hsym _ _ (hp y.2.1 y.2.2.2 y'.2.2.1 y'.2.2.2 hy2 hy4 hu3 hu4) (hpR y.2.2.1 y.2.2.2 y'.2.1 y'.2.2.2 hy3 hy4 hu2 hu4)
    have pB := hmulc (2 * (1 : ℝ) ^ 2) _ _ (hsub _ _ _ _ q1 q2)
    refine le_trans (hadd _ _ _ _ pA pB) ?_; norm_num; linarith only [hB_nn]
  have hb13 : |kb13 1 y y'| ≤ 52 * B := by
    dsimp only [kb13]
    have p0 : |-(y.1 ^ 2 * y'.1 ^ 2)| ≤ 1 * B := hneg _ 1 (h1B _ (hsq y.1 y'.1 hy1 hu1))
    have s1 := le_trans (hmulc 2 _ 2 (hsym _ _ (hsqR y.1 y.2.1 y'.2.2.1 hy1 hy2 hu3)
      (hsqR' y.2.2.1 y'.1 y'.2.1 hy3 hu1 hu2))) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have s2 := le_trans (hmulc 2 _ 2 (hsym _ _ (hp y.1 y.2.2.1 y'.1 y'.2.2.2 hy1 hy3 hu1 hu4)
      (hpR y.1 y.2.2.2 y'.1 y'.2.2.1 hy1 hy4 hu1 hu3))) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have s3 := le_trans (hmulc 2 _ 2 (hsym _ _ (hp y.1 y.2.2.1 y'.2.1 y'.2.2.1 hy1 hy3 hu2 hu3)
      (hpR y.2.1 y.2.2.1 y'.1 y'.2.2.1 hy2 hy3 hu1 hu3))) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have s4 := hsym _ _ (hsqR y.1 y.2.2.2 y'.2.1 hy1 hy4 hu2) (hsqR' y.2.1 y'.1 y'.2.2.2 hy2 hu1 hu4)
    have s5 := hsym _ _ (hsqL y.2.1 y'.2.1 y'.2.2.1 hy2 hu2 hu3) (hsqL' y.2.1 y.2.2.1 y'.2.1 hy2 hy3 hu2)
    have pA := hmulc 1 _ _ (hadd _ _ _ _ (hsub _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ s1 s2) s3) s4) s5)
    have q1 := hsym _ _ (hsqR y.2.1 y.2.2.2 y'.2.2.2 hy2 hy4 hu4) (hsqR' y.2.2.2 y'.2.1 y'.2.2.2 hy4 hu2 hu4)
    have q2 : |2 * y.2.2.1 * y.2.2.2 * y'.2.2.1 * y'.2.2.2| ≤ 2 * B := by
      rw [show 2 * y.2.2.1 * y.2.2.2 * y'.2.2.1 * y'.2.2.2 = 2 * (y.2.2.1 * y.2.2.2 * y'.2.2.1 * y'.2.2.2) by ring]
      exact le_trans (hmulc 2 _ 1 (h1B _ (hp y.2.2.1 y.2.2.2 y'.2.2.1 y'.2.2.2 hy3 hy4 hu3 hu4))) (by norm_num)
    have pB := hmulc (2 * (1 : ℝ) ^ 2) _ _ (hsub _ _ _ _ q1 q2)
    refine le_trans (hadd _ _ _ _ (hadd _ _ _ _ p0 pA) pB) ?_; norm_num; linarith only [hB_nn]
  have hb22 : |kb22 1 y y'| ≤ 52 * B := by
    dsimp only [kb22]
    have s1 := hneg _ 2 (hsym _ _ (hsqL y.1 y'.2.2.1 y'.2.2.2 hy1 hu3 hu4) (hsqL' y.2.2.1 y.2.2.2 y'.1 hy3 hy4 hu1))
    have s2 := hsym _ _ (hp y.1 y.2.1 y'.2.1 y'.2.2.2 hy1 hy2 hu2 hu4) (hpR y.2.1 y.2.2.2 y'.1 y'.2.1 hy2 hy4 hu1 hu2)
    have s3 := hsym _ _ (hsqR y.1 y.2.1 y'.2.2.1 hy1 hy2 hu3) (hsqR' y.2.2.1 y'.1 y'.2.1 hy3 hu1 hu2)
    have s4 := hsym _ _ (hp y.1 y.2.2.1 y'.1 y'.2.2.2 hy1 hy3 hu1 hu4) (hpR y.1 y.2.2.2 y'.1 y'.2.2.1 hy1 hy4 hu1 hu3)
    have s5 := hsym _ _ (hp y.1 y.2.2.1 y'.2.1 y'.2.2.1 hy1 hy3 hu2 hu3) (hpR y.2.1 y.2.2.1 y'.1 y'.2.2.1 hy2 hy3 hu1 hu3)
    have s6 := hsym _ _ (hsqR y.1 y.2.2.2 y'.2.1 hy1 hy4 hu2) (hsqR' y.2.1 y'.1 y'.2.2.2 hy2 hu1 hu4)
    have pA := hmulc (2 * (1 : ℝ)) _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ s1 s2) s3) s4) s5) s6)
    have q1 := hsym _ _ (hsq y.2.2.1 y'.2.2.2 hy3 hu4) (hsq' y.2.2.2 y'.2.2.1 hy4 hu3)
    have q2 : |2 * y.2.2.1 * y.2.2.2 * y'.2.2.1 * y'.2.2.2| ≤ 2 * B := by
      rw [show 2 * y.2.2.1 * y.2.2.2 * y'.2.2.1 * y'.2.2.2 = 2 * (y.2.2.1 * y.2.2.2 * y'.2.2.1 * y'.2.2.2) by ring]
      exact le_trans (hmulc 2 _ 1 (h1B _ (hp y.2.2.1 y.2.2.2 y'.2.2.1 y'.2.2.2 hy3 hy4 hu3 hu4))) (by norm_num)
    have pB := hmulc (2 * (1 : ℝ) ^ 2) _ _ (hsub _ _ _ _ q1 q2)
    refine le_trans (hadd _ _ _ _ pA pB) ?_; norm_num; linarith only [hB_nn]
  have hb23 : |kb23 1 y y'| ≤ 52 * B := by
    dsimp only [kb23]
    have p0 := hsym _ _ (hsqL y.1 y'.1 y'.2.1 hy1 hu1 hu2) (hsqL' y.1 y.2.1 y'.1 hy1 hy2 hu1)
    have s1 := le_trans (hmulc 2 _ 2 (hsym _ _ (hp y.1 y.2.1 y'.2.2.1 y'.2.2.2 hy1 hy2 hu3 hu4)
      (hpR y.2.2.1 y.2.2.2 y'.1 y'.2.1 hy3 hy4 hu1 hu2))) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have s2 := le_trans (hmulc 2 _ 2 (hsym _ _ (hsqR y.1 y.2.2.1 y'.2.2.1 hy1 hy3 hu3)
      (hsqR' y.2.2.1 y'.1 y'.2.2.1 hy3 hu1 hu3))) (by norm_num : (|(2 : ℝ)| * 2) * B ≤ 4 * B)
    have s3 : |3 * y.1 * y.2.2.2 * y'.1 * y'.2.2.2| ≤ 3 * B := by
      rw [show 3 * y.1 * y.2.2.2 * y'.1 * y'.2.2.2 = 3 * (y.1 * y.2.2.2 * y'.1 * y'.2.2.2) by ring]
      exact le_trans (hmulc 3 _ 1 (h1B _ (hp y.1 y.2.2.2 y'.1 y'.2.2.2 hy1 hy4 hu1 hu4))) (by norm_num)
    have s4 := hsym _ _ (hp y.1 y.2.2.2 y'.2.1 y'.2.2.1 hy1 hy4 hu2 hu3) (hpR y.2.1 y.2.2.1 y'.1 y'.2.2.2 hy2 hy3 hu1 hu4)
    have s5 := hsym _ _ (hsqL y.2.1 y'.2.1 y'.2.2.2 hy2 hu2 hu4) (hsqL' y.2.1 y.2.2.2 y'.2.1 hy2 hy4 hu2)
    have s6 := hsym _ _ (hsq y.2.1 y'.2.2.1 hy2 hu3) (hsq' y.2.2.1 y'.2.1 hy3 hu2)
    have s7 := h1B _ (hp y.2.1 y.2.2.1 y'.2.1 y'.2.2.1 hy2 hy3 hu2 hu3)
    have pA := hmulc 1 _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hadd _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ s1 s2) s3) s4) s5) s6) s7)
    have q1 := hsym _ _ (hsqR y.2.2.1 y.2.2.2 y'.2.2.2 hy3 hy4 hu4) (hsqR' y.2.2.2 y'.2.2.1 y'.2.2.2 hy4 hu3 hu4)
    have pB := hmulc (2 * (1 : ℝ) ^ 2) _ _ q1
    refine le_trans (hadd _ _ _ _ (hadd _ _ _ _ p0 pA) pB) ?_; norm_num; linarith only [hB_nn]
  have hb33 : |kb33 1 y y'| ≤ 52 * B := by
    dsimp only [kb33]
    have r1 := h1B _ (hsqL y.1 y'.1 y'.2.2.1 hy1 hu1 hu3)
    have r2 := h1B _ (hsqL' y.1 y.2.2.1 y'.1 hy1 hy3 hu1)
    have r3 := h1B _ (hp y.1 y.2.1 y'.1 y'.2.1 hy1 hy2 hu1 hu2)
    have p0 := hmulc 2 _ _ (hadd _ _ _ _ (hadd _ _ _ _ r1 r2) r3)
    have s1 := hneg _ 2 (hsym _ _ (hp y.1 y.2.2.2 y'.2.1 y'.2.2.2 hy1 hy4 hu2 hu4) (hpR y.2.1 y.2.2.2 y'.1 y'.2.2.2 hy2 hy4 hu1 hu4))
    have s2 := hsym _ _ (hsqR y.1 y.2.2.2 y'.2.2.1 hy1 hy4 hu3) (hsqR' y.2.2.1 y'.1 y'.2.2.2 hy3 hu1 hu4)
    have s3 := hsym _ _ (hsqL y.2.1 y'.2.2.1 y'.2.2.2 hy2 hu3 hu4) (hsqL' y.2.2.1 y.2.2.2 y'.2.1 hy3 hy4 hu2)
    have s4 := hsym _ _ (hp y.2.1 y.2.2.1 y'.2.1 y'.2.2.2 hy2 hy3 hu2 hu4) (hpR y.2.1 y.2.2.2 y'.2.1 y'.2.2.1 hy2 hy4 hu2 hu3)
    have s5 := hsym _ _ (hsqR y.2.1 y.2.2.1 y'.2.2.1 hy2 hy3 hu3) (hsqR' y.2.2.1 y'.2.1 y'.2.2.1 hy3 hu2 hu3)
    have pA := hmulc (2 * (1 : ℝ)) _ _ (hadd _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ (hsub _ _ _ _ s1 s2) s3) s4) s5)
    have pB : |2 * (1 : ℝ) ^ 2 * y.2.2.2 ^ 2 * y'.2.2.2 ^ 2| ≤ 2 * B := by
      rw [show 2 * (1 : ℝ) ^ 2 * y.2.2.2 ^ 2 * y'.2.2.2 ^ 2 = 2 * (y.2.2.2 ^ 2 * y'.2.2.2 ^ 2) by ring]
      exact le_trans (hmulc 2 _ 1 (h1B _ (hsq y.2.2.2 y'.2.2.2 hy4 hu4))) (by norm_num)
    refine le_trans (hadd _ _ _ _ (hadd _ _ _ _ p0 pA) pB) ?_; norm_num; linarith only [hB_nn]
  have hgoal : 52 * B = 52 * M ^ 2 * M' ^ 2 := by dsimp only [B]; ring
  rw [← hgoal]
  fin_cases i <;> fin_cases j <;>
    simp only [kummerBiquad] <;>
    first | exact hb00 | exact hb01 | exact hb02 | exact hb03 | exact hb11
          | exact hb12 | exact hb13 | exact hb22 | exact hb23 | exact hb33

/-- 쌍이차 덧셈 형식의 가중 $p$-진 단항식 나누어떨어짐 보조정리. -/
private lemma kummer_biquad_monomial_pow_dvd {d p : ℕ}
    {w w' : ℤ × ℤ × ℤ × ℤ} (q a : ℕ) (p₁ p₂ q₁ q₂ : Fin 4) (c : ℤ)
    (hwt : 5 * q + (p₁.val + p₂.val + q₁.val + q₂.val) * d.factorization p ≤
      5 * a * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4) :
    ((p : ℤ) ^ q) ∣ c * (d : ℤ) ^ a *
      kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w' := by
  by_cases h0 : kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w' = 0
  · have : c * (d : ℤ) ^ a * kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w' = 0 := by
      have hr : c * (d : ℤ) ^ a * kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w' =
          c * (d : ℤ) ^ a * (kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w') := by ring
      rw [hr, h0, mul_zero]
    rw [this]; exact dvd_zero _
  · have hp1 : kummerCoord p₁ w ≠ 0 := fun h => h0 (by rw [h]; ring)
    have hp2 : kummerCoord p₂ w ≠ 0 := fun h => h0 (by rw [h]; ring)
    have hq1 : kummerCoord q₁ w' ≠ 0 := fun h => h0 (by rw [h]; ring)
    have hq2 : kummerCoord q₂ w' ≠ 0 := fun h => h0 (by rw [h]; ring)
    have h1 := kummerPadicWeight5_le d p w hp1
    have h2 := kummerPadicWeight5_le d p w hp2
    have h3 := kummerPadicWeight5_le d p w' hq1
    have h4 := kummerPadicWeight5_le d p w' hq2
    set vtot : ℕ := a * d.factorization p +
      (kummerCoord p₁ w).natAbs.factorization p + (kummerCoord p₂ w).natAbs.factorization p +
      (kummerCoord q₁ w').natAbs.factorization p + (kummerCoord q₂ w').natAbs.factorization p
    have hq_le : q ≤ vtot := by
      have h5 : 5 * q ≤ 5 * vtot + 4 := by
        dsimp only [vtot]
        nlinarith only [hwt, h1, h2, h3, h4]
      omega
    have hdvd_nat : ∀ n : ℕ, p ^ (n.factorization p) ∣ n := fun n => Nat.ordProj_dvd n p
    have hdvd_int : ∀ z : ℤ, ((p : ℤ) ^ (z.natAbs.factorization p)) ∣ z := fun z => by
      have hnat : ((p ^ (z.natAbs.factorization p) : ℕ) : ℤ) ∣ (z.natAbs : ℤ) :=
        Int.natCast_dvd_natCast.mpr (hdvd_nat z.natAbs)
      rw [Nat.cast_pow] at hnat
      exact dvd_trans hnat (Int.natAbs_dvd.mpr dvd_rfl)
    have hpd : ((p : ℤ) ^ (a * d.factorization p)) ∣ (d : ℤ) ^ a := by
      rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd (by exact_mod_cast hdvd_nat d) a
    have hprod : ((p : ℤ) ^ vtot) ∣ (d : ℤ) ^ a *
        kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w' := by
      dsimp only [vtot]; rw [pow_add, pow_add, pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hpd (hdvd_int _)) (hdvd_int _)) (hdvd_int _)) (hdvd_int _)
    have hfull : ((p : ℤ) ^ vtot) ∣ c * (d : ℤ) ^ a *
        kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w' := by
      have hr : c * (d : ℤ) ^ a * kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w' =
          c * ((d : ℤ) ^ a * kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w') := by ring
      rw [hr]; exact dvd_mul_of_dvd_right hprod c
    exact dvd_trans (pow_dvd_pow (p : ℤ) hq_le) hfull

/-- 대칭 쌍 단항식 나누어떨어짐 보조정리 (`w_p1 w_p2 w'_q1 w'_q2 + w'_p1 w'_p2 w_q1 w_q2`). -/
private lemma kummer_biquad_sym_pow_dvd {d p : ℕ}
    {w w' : ℤ × ℤ × ℤ × ℤ} (q a : ℕ) (p₁ p₂ q₁ q₂ : Fin 4) (c : ℤ)
    (hwt : 5 * q + (p₁.val + p₂.val + q₁.val + q₂.val) * d.factorization p ≤
      5 * a * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4) :
    ((p : ℤ) ^ q) ∣ c * (d : ℤ) ^ a *
      (kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w' +
       kummerCoord p₁ w' * kummerCoord p₂ w' * kummerCoord q₁ w * kummerCoord q₂ w) := by
  have hre : c * (d : ℤ) ^ a *
      (kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w' +
       kummerCoord p₁ w' * kummerCoord p₂ w' * kummerCoord q₁ w * kummerCoord q₂ w) =
      (c * (d : ℤ) ^ a * kummerCoord p₁ w * kummerCoord p₂ w * kummerCoord q₁ w' * kummerCoord q₂ w') +
      (c * (d : ℤ) ^ a * kummerCoord q₁ w * kummerCoord q₂ w * kummerCoord p₁ w' * kummerCoord p₂ w') := by ring
  rw [hre]
  exact dvd_add
    (kummer_biquad_monomial_pow_dvd q a p₁ p₂ q₁ q₂ c hwt)
    (kummer_biquad_monomial_pow_dvd q a q₁ q₂ p₁ p₂ c (by linarith only [hwt]))

set_option maxHeartbeats 600000 in
/-- 모든 $i, j \in \mathrm{Fin}\ 4$에 대해 $B_{ij}(d, w, w')$의 정확한 가중 $p$-진 나누어떨어짐. -/
private lemma kummerBiquad_pow_dvd {d p : ℕ}
    {w w' : ℤ × ℤ × ℤ × ℤ} (i j : Fin 4) (q : ℕ)
    (hwt : 5 * q + (i.val + j.val) * d.factorization p ≤
      4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4) :
    ((p : ℤ) ^ q) ∣ kummerBiquad (d : ℤ) i j w w' := by
  have hfv3 : (3 : Fin 4).val = 3 := rfl
  -- Helper lemmas for each of the 10 upper-triangular forms
  have h00 : ∀ q' : ℕ,
      5 * q' ≤ 4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4 →
      ((p : ℤ) ^ q') ∣ kb00 (d : ℤ) w w' := by
    intro q' hq
    have hexp : kb00 (d : ℤ) w w' =
        2 * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 3 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 3 w * kummerCoord 3 w) +
        4 * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 2 w * kummerCoord 3 w) +
        (-4) * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 2 w * kummerCoord 1 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 2 w' * kummerCoord 1 w * kummerCoord 3 w) +
        (-4) * (d : ℤ) ^ 2 * kummerCoord 0 w * kummerCoord 3 w * kummerCoord 0 w' * kummerCoord 3 w' +
        2 * (d : ℤ) ^ 2 * (kummerCoord 1 w * kummerCoord 1 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 1 w' * kummerCoord 1 w' * kummerCoord 2 w * kummerCoord 2 w) +
        (-4) * (d : ℤ) ^ 2 * kummerCoord 1 w * kummerCoord 2 w * kummerCoord 1 w' * kummerCoord 2 w' := by
      simp only [kb00, kummerCoord]; ring
    rw [hexp]; repeat apply dvd_add
    all_goals first
      | (apply kummer_biquad_sym_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
      | (apply kummer_biquad_monomial_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
  have h01 : ∀ q' : ℕ,
      5 * q' + 1 * d.factorization p ≤
        4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4 →
      ((p : ℤ) ^ q') ∣ kb01 (d : ℤ) w w' := by
    intro q' hq
    have hexp : kb01 (d : ℤ) w w' =
        (-1) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 1 w' * kummerCoord 1 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 1 w * kummerCoord 1 w) +
        2 * (d : ℤ) ^ 1 * kummerCoord 0 w * kummerCoord 1 w * kummerCoord 0 w' * kummerCoord 1 w' +
        2 * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 3 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 3 w * kummerCoord 3 w) +
        4 * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 2 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 2 w' * kummerCoord 2 w * kummerCoord 3 w) +
        (-2) * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 3 w * kummerCoord 1 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 3 w' * kummerCoord 1 w * kummerCoord 3 w) +
        (-4) * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 3 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 3 w' * kummerCoord 2 w * kummerCoord 2 w) +
        (-2) * (d : ℤ) ^ 2 * (kummerCoord 1 w * kummerCoord 1 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 1 w' * kummerCoord 2 w * kummerCoord 3 w) +
        2 * (d : ℤ) ^ 2 * (kummerCoord 1 w * kummerCoord 2 w * kummerCoord 1 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 2 w' * kummerCoord 1 w * kummerCoord 3 w) := by
      simp only [kb01, kummerCoord]; ring
    rw [hexp]; repeat apply dvd_add
    all_goals first
      | (apply kummer_biquad_sym_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
      | (apply kummer_biquad_monomial_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
  have h02 : ∀ q' : ℕ,
      5 * q' + 2 * d.factorization p ≤
        4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4 →
      ((p : ℤ) ^ q') ∣ kb02 (d : ℤ) w w' := by
    intro q' hq
    have hexp : kb02 (d : ℤ) w w' =
        1 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 0 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 0 w * kummerCoord 3 w) +
        1 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 1 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 1 w * kummerCoord 2 w) +
        (-1) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 1 w' * kummerCoord 1 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 1 w * kummerCoord 1 w) +
        2 * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 2 w * kummerCoord 3 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 2 w' * kummerCoord 3 w * kummerCoord 3 w) +
        2 * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 3 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 3 w' * kummerCoord 2 w * kummerCoord 3 w) +
        (-2) * (d : ℤ) ^ 2 * (kummerCoord 1 w * kummerCoord 2 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 2 w' * kummerCoord 2 w * kummerCoord 3 w) +
        (-2) * (d : ℤ) ^ 2 * kummerCoord 1 w * kummerCoord 3 w * kummerCoord 1 w' * kummerCoord 3 w' +
        (-2) * (d : ℤ) ^ 2 * kummerCoord 2 w * kummerCoord 2 w * kummerCoord 2 w' * kummerCoord 2 w' := by
      simp only [kb02, kummerCoord]; ring
    rw [hexp]; repeat apply dvd_add
    all_goals first
      | (apply kummer_biquad_sym_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
      | (apply kummer_biquad_monomial_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
  have h03 : ∀ q' : ℕ,
      5 * q' + 3 * d.factorization p ≤
        4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4 →
      ((p : ℤ) ^ q') ∣ kb03 (d : ℤ) w w' := by
    intro q' hq
    have hexp : kb03 (d : ℤ) w w' =
        1 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 1 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 1 w * kummerCoord 3 w) +
        1 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 2 w * kummerCoord 2 w) +
        3 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 0 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 0 w * kummerCoord 3 w) +
        (-1) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 1 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 1 w * kummerCoord 2 w) +
        2 * (d : ℤ) ^ 1 * kummerCoord 0 w * kummerCoord 2 w * kummerCoord 0 w' * kummerCoord 2 w' +
        (-1) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 2 w * kummerCoord 1 w' * kummerCoord 1 w' +
          kummerCoord 0 w' * kummerCoord 2 w' * kummerCoord 1 w * kummerCoord 1 w) +
        1 * (d : ℤ) ^ 1 * kummerCoord 1 w * kummerCoord 1 w * kummerCoord 1 w' * kummerCoord 1 w' +
        2 * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 3 w * kummerCoord 3 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 3 w' * kummerCoord 3 w * kummerCoord 3 w) +
        2 * (d : ℤ) ^ 2 * (kummerCoord 1 w * kummerCoord 3 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 3 w' * kummerCoord 2 w * kummerCoord 3 w) +
        4 * (d : ℤ) ^ 2 * (kummerCoord 2 w * kummerCoord 2 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 2 w' * kummerCoord 2 w' * kummerCoord 2 w * kummerCoord 3 w) := by
      simp only [kb03, kummerCoord]; ring
    rw [hexp]; repeat apply dvd_add
    all_goals first
      | (apply kummer_biquad_sym_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
      | (apply kummer_biquad_monomial_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
  have h11 : ∀ q' : ℕ,
      5 * q' + 2 * d.factorization p ≤
        4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4 →
      ((p : ℤ) ^ q') ∣ kb11 (d : ℤ) w w' := by
    intro q' hq
    have hexp : kb11 (d : ℤ) w w' =
        (-2) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 0 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 0 w * kummerCoord 3 w) +
        2 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 1 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 1 w * kummerCoord 2 w) +
        (-4) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 0 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 0 w * kummerCoord 2 w) +
        2 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 1 w' * kummerCoord 1 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 1 w * kummerCoord 1 w) +
        (-8) * (d : ℤ) ^ 2 * (kummerCoord 0 w * kummerCoord 3 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 3 w' * kummerCoord 2 w * kummerCoord 3 w) +
        2 * (d : ℤ) ^ 2 * (kummerCoord 1 w * kummerCoord 1 w * kummerCoord 3 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 1 w' * kummerCoord 3 w * kummerCoord 3 w) +
        4 * (d : ℤ) ^ 2 * (kummerCoord 1 w * kummerCoord 3 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 1 w' * kummerCoord 3 w' * kummerCoord 2 w * kummerCoord 2 w) +
        4 * (d : ℤ) ^ 2 * kummerCoord 2 w * kummerCoord 2 w * kummerCoord 2 w' * kummerCoord 2 w' := by
      simp only [kb11, kummerCoord]; ring
    rw [hexp]; repeat apply dvd_add
    all_goals first
      | (apply kummer_biquad_sym_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
      | (apply kummer_biquad_monomial_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
  have h12 : ∀ q' : ℕ,
      5 * q' + 3 * d.factorization p ≤
        4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4 →
      ((p : ℤ) ^ q') ∣ kb12 (d : ℤ) w w' := by
    intro q' hq
    have hexp : kb12 (d : ℤ) w w' =
        1 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 1 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 1 w * kummerCoord 3 w) +
        (-1) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 2 w * kummerCoord 2 w) +
        (-1) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 0 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 0 w * kummerCoord 3 w) +
        (-1) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 1 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 1 w * kummerCoord 2 w) +
        2 * (d : ℤ) ^ 1 * kummerCoord 0 w * kummerCoord 2 w * kummerCoord 0 w' * kummerCoord 2 w' +
        1 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 2 w * kummerCoord 1 w' * kummerCoord 1 w' +
          kummerCoord 0 w' * kummerCoord 2 w' * kummerCoord 1 w * kummerCoord 1 w) +
        2 * (d : ℤ) ^ 2 * (kummerCoord 1 w * kummerCoord 2 w * kummerCoord 3 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 2 w' * kummerCoord 3 w * kummerCoord 3 w) +
        (-2) * (d : ℤ) ^ 2 * (kummerCoord 1 w * kummerCoord 3 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 3 w' * kummerCoord 2 w * kummerCoord 3 w) := by
      simp only [kb12, kummerCoord]; ring
    rw [hexp]; repeat apply dvd_add
    all_goals first
      | (apply kummer_biquad_sym_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
      | (apply kummer_biquad_monomial_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
  have h13 : ∀ q' : ℕ,
      5 * q' + 4 * d.factorization p ≤
        4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4 →
      ((p : ℤ) ^ q') ∣ kb13 (d : ℤ) w w' := by
    intro q' hq
    have hexp : kb13 (d : ℤ) w w' =
        (-1) * (d : ℤ) ^ 0 * kummerCoord 0 w * kummerCoord 0 w * kummerCoord 0 w' * kummerCoord 0 w' +
        2 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 2 w * kummerCoord 2 w) +
        2 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 2 w * kummerCoord 0 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 2 w' * kummerCoord 0 w * kummerCoord 3 w) +
        2 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 2 w * kummerCoord 1 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 2 w' * kummerCoord 1 w * kummerCoord 2 w) +
        (-1) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 3 w * kummerCoord 1 w' * kummerCoord 1 w' +
          kummerCoord 0 w' * kummerCoord 3 w' * kummerCoord 1 w * kummerCoord 1 w) +
        1 * (d : ℤ) ^ 1 * (kummerCoord 1 w * kummerCoord 1 w * kummerCoord 1 w' * kummerCoord 2 w' +
          kummerCoord 1 w' * kummerCoord 1 w' * kummerCoord 1 w * kummerCoord 2 w) +
        2 * (d : ℤ) ^ 2 * (kummerCoord 1 w * kummerCoord 3 w * kummerCoord 3 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 3 w' * kummerCoord 3 w * kummerCoord 3 w) +
        (-4) * (d : ℤ) ^ 2 * kummerCoord 2 w * kummerCoord 3 w * kummerCoord 2 w' * kummerCoord 3 w' := by
      simp only [kb13, kummerCoord]; ring
    rw [hexp]; repeat apply dvd_add
    all_goals first
      | (apply kummer_biquad_sym_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
      | (apply kummer_biquad_monomial_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
  have h22 : ∀ q' : ℕ,
      5 * q' + 4 * d.factorization p ≤
        4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4 →
      ((p : ℤ) ^ q') ∣ kb22 (d : ℤ) w w' := by
    intro q' hq
    have hexp : kb22 (d : ℤ) w w' =
        (-2) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 2 w * kummerCoord 3 w) +
        2 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 1 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 1 w * kummerCoord 3 w) +
        2 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 2 w * kummerCoord 2 w) +
        2 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 2 w * kummerCoord 0 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 2 w' * kummerCoord 0 w * kummerCoord 3 w) +
        (-2) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 2 w * kummerCoord 1 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 2 w' * kummerCoord 1 w * kummerCoord 2 w) +
        (-2) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 3 w * kummerCoord 1 w' * kummerCoord 1 w' +
          kummerCoord 0 w' * kummerCoord 3 w' * kummerCoord 1 w * kummerCoord 1 w) +
        2 * (d : ℤ) ^ 2 * (kummerCoord 2 w * kummerCoord 2 w * kummerCoord 3 w' * kummerCoord 3 w' +
          kummerCoord 2 w' * kummerCoord 2 w' * kummerCoord 3 w * kummerCoord 3 w) +
        (-4) * (d : ℤ) ^ 2 * kummerCoord 2 w * kummerCoord 3 w * kummerCoord 2 w' * kummerCoord 3 w' := by
      simp only [kb22, kummerCoord]; ring
    rw [hexp]; repeat apply dvd_add
    all_goals first
      | (apply kummer_biquad_sym_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
      | (apply kummer_biquad_monomial_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
  have h23 : ∀ q' : ℕ,
      5 * q' + 5 * d.factorization p ≤
        4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4 →
      ((p : ℤ) ^ q') ∣ kb23 (d : ℤ) w w' := by
    intro q' hq
    have hexp : kb23 (d : ℤ) w w' =
        1 * (d : ℤ) ^ 0 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 0 w' * kummerCoord 1 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 0 w * kummerCoord 1 w) +
        2 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 1 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 1 w' * kummerCoord 2 w * kummerCoord 3 w) +
        (-2) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 2 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 2 w' * kummerCoord 2 w * kummerCoord 2 w) +
        (-3) * (d : ℤ) ^ 1 * kummerCoord 0 w * kummerCoord 3 w * kummerCoord 0 w' * kummerCoord 3 w' +
        1 * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 3 w * kummerCoord 1 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 3 w' * kummerCoord 1 w * kummerCoord 2 w) +
        1 * (d : ℤ) ^ 1 * (kummerCoord 1 w * kummerCoord 1 w * kummerCoord 1 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 1 w' * kummerCoord 1 w * kummerCoord 3 w) +
        1 * (d : ℤ) ^ 1 * (kummerCoord 1 w * kummerCoord 1 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 1 w' * kummerCoord 1 w' * kummerCoord 2 w * kummerCoord 2 w) +
        1 * (d : ℤ) ^ 1 * kummerCoord 1 w * kummerCoord 2 w * kummerCoord 1 w' * kummerCoord 2 w' +
        2 * (d : ℤ) ^ 2 * (kummerCoord 2 w * kummerCoord 3 w * kummerCoord 3 w' * kummerCoord 3 w' +
          kummerCoord 2 w' * kummerCoord 3 w' * kummerCoord 3 w * kummerCoord 3 w) := by
      simp only [kb23, kummerCoord]; ring
    rw [hexp]; repeat apply dvd_add
    all_goals first
      | (apply kummer_biquad_sym_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
      | (apply kummer_biquad_monomial_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
  have h33 : ∀ q' : ℕ,
      5 * q' + 6 * d.factorization p ≤
        4 * d.factorization p + 2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' + 4 →
      ((p : ℤ) ^ q') ∣ kb33 (d : ℤ) w w' := by
    intro q' hq
    have hexp : kb33 (d : ℤ) w w' =
        2 * (d : ℤ) ^ 0 * (kummerCoord 0 w * kummerCoord 0 w * kummerCoord 0 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 0 w' * kummerCoord 0 w * kummerCoord 2 w) +
        2 * (d : ℤ) ^ 0 * kummerCoord 0 w * kummerCoord 1 w * kummerCoord 0 w' * kummerCoord 1 w' +
        (-2) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 3 w * kummerCoord 1 w' * kummerCoord 3 w' +
          kummerCoord 0 w' * kummerCoord 3 w' * kummerCoord 1 w * kummerCoord 3 w) +
        (-2) * (d : ℤ) ^ 1 * (kummerCoord 0 w * kummerCoord 3 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 0 w' * kummerCoord 3 w' * kummerCoord 2 w * kummerCoord 2 w) +
        (-2) * (d : ℤ) ^ 1 * (kummerCoord 1 w * kummerCoord 1 w * kummerCoord 2 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 1 w' * kummerCoord 2 w * kummerCoord 3 w) +
        (-2) * (d : ℤ) ^ 1 * (kummerCoord 1 w * kummerCoord 2 w * kummerCoord 1 w' * kummerCoord 3 w' +
          kummerCoord 1 w' * kummerCoord 2 w' * kummerCoord 1 w * kummerCoord 3 w) +
        2 * (d : ℤ) ^ 1 * (kummerCoord 1 w * kummerCoord 2 w * kummerCoord 2 w' * kummerCoord 2 w' +
          kummerCoord 1 w' * kummerCoord 2 w' * kummerCoord 2 w * kummerCoord 2 w) +
        2 * (d : ℤ) ^ 2 * kummerCoord 3 w * kummerCoord 3 w * kummerCoord 3 w' * kummerCoord 3 w' := by
      simp only [kb33, kummerCoord]; ring
    rw [hexp]; repeat apply dvd_add
    all_goals first
      | (apply kummer_biquad_sym_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
      | (apply kummer_biquad_monomial_pow_dvd; try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3]; linarith only [hq])
  fin_cases i <;> fin_cases j <;>
    (try simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3] at hwt) <;>
    first
      | exact h00 q (by linarith only [hwt])
      | exact h01 q (by linarith only [hwt])
      | exact h02 q (by linarith only [hwt])
      | exact h03 q (by linarith only [hwt])
      | exact h11 q (by linarith only [hwt])
      | exact h12 q (by linarith only [hwt])
      | exact h13 q (by linarith only [hwt])
      | exact h22 q (by linarith only [hwt])
      | exact h23 q (by linarith only [hwt])
      | exact h33 q (by linarith only [hwt])

/-- 쌍이차 덧셈 형식의 가중 동차성: $\alpha^{i+j} B_{ij}(\alpha^5, w, w') = \alpha^4 B_{ij}(1, y, y')$. -/
private lemma kummerBiquad_weight_homog (α : ℝ) (w w' : ℝ × ℝ × ℝ × ℝ) (i j : Fin 4) :
    α ^ (i.val + j.val) * kummerBiquad (α ^ 5) i j w w' =
      α ^ 4 * kummerBiquad (1 : ℝ) i j
        (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by
  have h00 : α ^ (0 + 0) * kb00 (α ^ 5) w w' =
      α ^ 4 * kb00 1 (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by simp only [kb00]; ring
  have h01 : α ^ (0 + 1) * kb01 (α ^ 5) w w' =
      α ^ 4 * kb01 1 (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by simp only [kb01]; ring
  have h02 : α ^ (0 + 2) * kb02 (α ^ 5) w w' =
      α ^ 4 * kb02 1 (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by simp only [kb02]; ring
  have h03 : α ^ (0 + 3) * kb03 (α ^ 5) w w' =
      α ^ 4 * kb03 1 (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by simp only [kb03]; ring
  have h11 : α ^ (1 + 1) * kb11 (α ^ 5) w w' =
      α ^ 4 * kb11 1 (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by simp only [kb11]; ring
  have h12 : α ^ (1 + 2) * kb12 (α ^ 5) w w' =
      α ^ 4 * kb12 1 (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by simp only [kb12]; ring
  have h13 : α ^ (1 + 3) * kb13 (α ^ 5) w w' =
      α ^ 4 * kb13 1 (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by simp only [kb13]; ring
  have h22 : α ^ (2 + 2) * kb22 (α ^ 5) w w' =
      α ^ 4 * kb22 1 (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by simp only [kb22]; ring
  have h23 : α ^ (2 + 3) * kb23 (α ^ 5) w w' =
      α ^ 4 * kb23 1 (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by simp only [kb23]; ring
  have h33 : α ^ (3 + 3) * kb33 (α ^ 5) w w' =
      α ^ 4 * kb33 1 (w.1, α * w.2.1, α ^ 2 * w.2.2.1, α ^ 3 * w.2.2.2)
        (w'.1, α * w'.2.1, α ^ 2 * w'.2.2.1, α ^ 3 * w'.2.2.2) := by simp only [kb33]; ring
  fin_cases i <;> fin_cases j <;>
    first | exact h00 | exact h01 | exact h02 | exact h03 | exact h11
          | exact h12 | exact h13 | exact h22 | exact h23 | exact h33
          | (rw [add_comm]; exact h01) | (rw [add_comm]; exact h02) | (rw [add_comm]; exact h03)
          | (rw [add_comm]; exact h12) | (rw [add_comm]; exact h13) | (rw [add_comm]; exact h23)

/-- **주 정리 98.3 (`kummerTwistHeight_parallelogram_universal_upper` — $d$-독립 전역 평행사변형 상계!!)**:
임의의 $d \ge 1$과 임의의 비영 정수 Kummer 덧셈 사중항 `IsKummerAddQuad (d : ℤ) w w' wPlus wMinus`에 대해,
**$d$와 척도 인자 $\lambda$에 완전히 무관한** 절대 상계
$$h^{\mathrm{tw}}_d(w_+) + h^{\mathrm{tw}}_d(w_-) \;\le\; 2 h^{\mathrm{tw}}_d(w) + 2 h^{\mathrm{tw}}_d(w') + \log 208$$
가 무조건적으로 성립한다! -/
theorem kummerTwistHeight_parallelogram_universal_upper {d : ℕ} (hd : 1 ≤ d)
    {w w' wPlus wMinus : ℤ × ℤ × ℤ × ℤ}
    (hw : w ≠ (0, 0, 0, 0)) (hw' : w' ≠ (0, 0, 0, 0))
    (hP : wPlus ≠ (0, 0, 0, 0)) (hM : wMinus ≠ (0, 0, 0, 0))
    (hquad : IsKummerAddQuad (d : ℤ) w w' wPlus wMinus) :
    kummerTwistHeight d wPlus + kummerTwistHeight d wMinus ≤
      2 * kummerTwistHeight d w + 2 * kummerTwistHeight d w' + Real.log 208 := by
  obtain ⟨lam, hlam_ne, hadd⟩ := hquad
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlam_pos : (0 : ℝ) < |(lam : ℝ)| := abs_pos.mpr (by exact_mod_cast hlam_ne)
  have hlam_nat : 1 ≤ lam.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hlam_ne)
  -- 1. Archimedean bound: `‖w+‖ * ‖w-‖ ≤ 104 * |λ| * d^{4/5} * ‖w‖^2 * ‖w'‖^2`!
  set α : ℝ := (d : ℝ) ^ ((1 : ℝ) / 5)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hd_pos _
  have hα5 : α ^ 5 = (d : ℝ) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  have hα2 : α ^ 2 = (d : ℝ) ^ ((2 : ℝ) / 5) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  have hα3 : α ^ 3 = (d : ℝ) ^ ((3 : ℝ) / 5) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  have hα4 : α ^ 4 = (d : ℝ) ^ ((4 : ℝ) / 5) := by
    dsimp only [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
  set y : ℝ × ℝ × ℝ × ℝ := ((w.1 : ℝ), α * (w.2.1 : ℝ), α ^ 2 * (w.2.2.1 : ℝ), α ^ 3 * (w.2.2.2 : ℝ))
  set y' : ℝ × ℝ × ℝ × ℝ := ((w'.1 : ℝ), α * (w'.2.1 : ℝ), α ^ 2 * (w'.2.2.1 : ℝ), α ^ 3 * (w'.2.2.2 : ℝ))
  set uVec : Fin 4 → ℝ := fun i => α ^ i.val * (kummerCoord i wPlus : ℝ)
  set vVec : Fin 4 → ℝ := fun j => α ^ j.val * (kummerCoord j wMinus : ℝ)
  have hfv3 : (3 : Fin 4).val = 3 := rfl
  have hMu_eq : max (max |uVec 0| |uVec 1|) (max |uVec 2| |uVec 3|) = kummerArchNorm d wPlus := by
    dsimp only [uVec, kummerArchNorm, kummerCoord]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3, pow_zero, pow_one, one_mul, abs_mul,
      hα2, hα3, abs_of_pos hα_pos, abs_of_pos (Real.rpow_pos_of_pos hd_pos _)]; rfl
  have hMv_eq : max (max |vVec 0| |vVec 1|) (max |vVec 2| |vVec 3|) = kummerArchNorm d wMinus := by
    dsimp only [vVec, kummerArchNorm, kummerCoord]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hfv3, pow_zero, pow_one, one_mul, abs_mul,
      hα2, hα3, abs_of_pos hα_pos, abs_of_pos (Real.rpow_pos_of_pos hd_pos _)]; rfl
  -- Weight-homogeneity of `kummerBiquad` at `α^5 = d`!
  have hB_wt : ∀ i j : Fin 4,
      α ^ (i.val + j.val) * ((kummerBiquad (d : ℤ) i j w w' : ℤ) : ℝ) =
        α ^ 4 * kummerBiquad (1 : ℝ) i j y y' := by
    intro i j
    have hcast : ((kummerBiquad (d : ℤ) i j w w' : ℤ) : ℝ) =
        kummerBiquad (α ^ 5) i j ((w.1 : ℝ), (w.2.1 : ℝ), (w.2.2.1 : ℝ), (w.2.2.2 : ℝ))
          ((w'.1 : ℝ), (w'.2.1 : ℝ), (w'.2.2.1 : ℝ), (w'.2.2.2 : ℝ)) := by
      rw [hα5]
      fin_cases i <;> fin_cases j <;>
        simp [kummerBiquad, kb00, kb01, kb02, kb03, kb11, kb12, kb13, kb22, kb23, kb33]
    rw [hcast]
    exact kummerBiquad_weight_homog α _ _ i j
  have harch_bound :
      kummerArchNorm d wPlus * kummerArchNorm d wMinus ≤
        104 * |(lam : ℝ)| * α ^ 4 * kummerArchNorm d w ^ 2 * kummerArchNorm d w' ^ 2 := by
    obtain ⟨i, j, hij⟩ := exists_pair_sym_prod_ge_half uVec vVec
    rw [hMu_eq, hMv_eq] at hij
    have hpair_eq : uVec i * vVec j + uVec j * vVec i =
        (lam : ℝ) * (α ^ 4 * kummerBiquad (1 : ℝ) i j y y') := by
      have hcast := congrArg (Int.cast : ℤ → ℝ) (hadd i j)
      push_cast at hcast
      have h1 : uVec i * vVec j + uVec j * vVec i =
          α ^ (i.val + j.val) *
            ((kummerCoord i wPlus : ℝ) * (kummerCoord j wMinus : ℝ) +
             (kummerCoord j wPlus : ℝ) * (kummerCoord i wMinus : ℝ)) := by
        dsimp only [uVec, vVec]; rw [pow_add]; ring
      rw [h1, hcast]
      have h2 : α ^ (i.val + j.val) * ((lam : ℝ) * ((kummerBiquad (d : ℤ) i j w w' : ℤ) : ℝ)) =
          (lam : ℝ) * (α ^ (i.val + j.val) * ((kummerBiquad (d : ℤ) i j w w' : ℤ) : ℝ)) := by ring
      rw [h2, hB_wt i j]
    have hy1 : |y.1| ≤ kummerArchNorm d w := by simpa [y, kummerCoord] using kummerArchNorm_ge_coord d w 0
    have hy2 : |y.2.1| ≤ kummerArchNorm d w := by
      have h := kummerArchNorm_ge_coord d w 1; change α * |(w.2.1 : ℝ)| ≤ _ at h
      dsimp only [y]; rw [abs_mul, abs_of_pos hα_pos]; exact h
    have hy3 : |y.2.2.1| ≤ kummerArchNorm d w := by
      have h := kummerArchNorm_ge_coord d w 2; change (d : ℝ) ^ ((2 : ℝ) / 5) * |(w.2.2.1 : ℝ)| ≤ _ at h
      dsimp only [y]; rw [abs_mul, abs_of_pos (pow_pos hα_pos 2), hα2]; exact h
    have hy4 : |y.2.2.2| ≤ kummerArchNorm d w := by
      have h := kummerArchNorm_ge_coord d w 3; change (d : ℝ) ^ ((3 : ℝ) / 5) * |(w.2.2.2 : ℝ)| ≤ _ at h
      dsimp only [y]; rw [abs_mul, abs_of_pos (pow_pos hα_pos 3), hα3]; exact h
    have hu1 : |y'.1| ≤ kummerArchNorm d w' := by simpa [y', kummerCoord] using kummerArchNorm_ge_coord d w' 0
    have hu2 : |y'.2.1| ≤ kummerArchNorm d w' := by
      have h := kummerArchNorm_ge_coord d w' 1; change α * |(w'.2.1 : ℝ)| ≤ _ at h
      dsimp only [y']; rw [abs_mul, abs_of_pos hα_pos]; exact h
    have hu3 : |y'.2.2.1| ≤ kummerArchNorm d w' := by
      have h := kummerArchNorm_ge_coord d w' 2; change (d : ℝ) ^ ((2 : ℝ) / 5) * |(w'.2.2.1 : ℝ)| ≤ _ at h
      dsimp only [y']; rw [abs_mul, abs_of_pos (pow_pos hα_pos 2), hα2]; exact h
    have hu4 : |y'.2.2.2| ≤ kummerArchNorm d w' := by
      have h := kummerArchNorm_ge_coord d w' 3; change (d : ℝ) ^ ((3 : ℝ) / 5) * |(w'.2.2.2 : ℝ)| ≤ _ at h
      dsimp only [y']; rw [abs_mul, abs_of_pos (pow_pos hα_pos 3), hα3]; exact h
    have hB_le := kummerBiquad_unit_abs_le (kummerArchNorm_pos hd hw).le (kummerArchNorm_pos hd hw').le
      hy1 hy2 hy3 hy4 hu1 hu2 hu3 hu4 i j
    rw [hpair_eq, abs_mul, abs_mul, abs_of_pos (pow_pos hα_pos 4)] at hij
    have hmul := mul_le_mul_of_nonneg_left hB_le (mul_nonneg hlam_pos.le (pow_pos hα_pos 4).le)
    linarith only [hij, hmul]
  have hlog_arch :
      Real.log (kummerArchNorm d wPlus) + Real.log (kummerArchNorm d wMinus) ≤
        2 * Real.log (kummerArchNorm d w) + 2 * Real.log (kummerArchNorm d w') +
          Real.log |(lam : ℝ)| + (4 / 5 : ℝ) * Real.log (d : ℝ) + Real.log 104 := by
    have hP_pos := kummerArchNorm_pos hd hP
    have hM_pos := kummerArchNorm_pos hd hM
    have hw_pos := kummerArchNorm_pos hd hw
    have hw'_pos := kummerArchNorm_pos hd hw'
    have h := Real.log_le_log (mul_pos hP_pos hM_pos) harch_bound
    rw [Real.log_mul hP_pos.ne' hM_pos.ne',
      Real.log_mul (by positivity) (pow_pos hw'_pos 2).ne',
      Real.log_mul (by positivity) (pow_pos hw_pos 2).ne',
      Real.log_mul (by positivity) (pow_pos hα_pos 4).ne',
      Real.log_mul (by norm_num) hlam_pos.ne',
      hα4, Real.log_rpow hd_pos, Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith only [h]
  -- 2. Non-archimedean bound at EVERY prime p!
  have hpadic_p : ∀ p : ℕ, p.Prime →
      5 * lam.natAbs.factorization p + 4 * d.factorization p +
        2 * kummerPadicWeight5 d p w + 2 * kummerPadicWeight5 d p w' ≤
      kummerPadicWeight5 d p wPlus + kummerPadicWeight5 d p wMinus + 5 * (2 : ℕ).factorization p := by
    intro p hp
    set e := d.factorization p
    set Mw := kummerPadicWeight5 d p w
    set Mw' := kummerPadicWeight5 d p w'
    set MP := kummerPadicWeight5 d p wPlus
    set MM := kummerPadicWeight5 d p wMinus
    set vlam := lam.natAbs.factorization p
    obtain ⟨i, hi_ne, hi_eq⟩ := kummerPadicWeight5_exists_min d p hP
    obtain ⟨j, hj_ne, hj_eq⟩ := kummerPadicWeight5_exists_min d p hM
    set vP := (kummerCoord i wPlus).natAbs.factorization p
    set vM := (kummerCoord j wMinus).natAbs.factorization p
    have hdvd_lam : ((p : ℤ) ^ vlam) ∣ lam := by
      have h1 : ((p ^ vlam : ℕ) : ℤ) ∣ (lam.natAbs : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd lam.natAbs p)
      rw [Nat.cast_pow] at h1
      exact dvd_trans h1 (Int.natAbs_dvd.mpr dvd_rfl)
    have hval_le_of_dvd : ∀ {z : ℤ} {k : ℕ}, z ≠ 0 → ((p : ℤ) ^ k) ∣ z → k ≤ z.natAbs.factorization p := by
      intro z k hz hdvd
      have hnat : p ^ k ∣ z.natAbs := Int.natCast_dvd.mp (by simpa using hdvd)
      exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)).mp hnat
    have hdvd_pair : ∀ (a b : Fin 4) (q : ℕ),
        5 * q + (a.val + b.val) * e ≤ 5 * vlam + 4 * e + 2 * Mw + 2 * Mw' + 4 →
        ((p : ℤ) ^ q) ∣ (kummerCoord a wPlus * kummerCoord b wMinus +
          kummerCoord b wPlus * kummerCoord a wMinus) := by
      intro a b q hq
      rw [hadd a b]
      by_cases hqv : q ≤ vlam
      · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (p : ℤ) hqv) hdvd_lam) _
      · set q' : ℕ := q - vlam
        have hq_eq : q = vlam + q' := by omega
        rw [hq_eq, pow_add]
        exact mul_dvd_mul hdvd_lam (kummerBiquad_pow_dvd a b q' (by
          dsimp only [e, Mw, Mw'] at hq; omega))
    -- Case split on whether the cross-term `w+_j * w-_i` strictly loses valuation or ties!
    by_cases htie : kummerCoord j wPlus ≠ 0 ∧ kummerCoord i wMinus ≠ 0 ∧
        (kummerCoord j wPlus).natAbs.factorization p + (kummerCoord i wMinus).natAbs.factorization p ≤ vP + vM
    · -- Case 2 (tie): evaluate at diagonal `(i, i)`!
      rcases htie with ⟨hjP_ne, hiM_ne, htie_le⟩
      have h1 := kummerPadicWeight5_le d p wPlus hjP_ne
      have h2 := kummerPadicWeight5_le d p wMinus hiM_ne
      have hiM_eq : MM = 5 * (kummerCoord i wMinus).natAbs.factorization p + i.val * e := by
        dsimp only [MP, MM, e, vP, vM] at hi_eq hj_eq h1 h2 htie_le ⊢; omega
      have h2ie : (i.val + i.val) * e = i.val * e + i.val * e := by ring
      by_cases htriv : 5 * vlam + 4 * e + 2 * Mw + 2 * Mw' ≤ i.val * e + i.val * e
      · dsimp only [MP, MM, e] at hi_eq hiM_eq htriv ⊢; omega
      set q : ℕ := (5 * vlam + 4 * e + 2 * Mw + 2 * Mw' - (i.val * e + i.val * e) + 4) / 5
      have h5q_ge : 5 * vlam + 4 * e + 2 * Mw + 2 * Mw' ≤ 5 * q + (i.val * e + i.val * e) := by omega
      have h5q_le : 5 * q + (i.val + i.val) * e ≤ 5 * vlam + 4 * e + 2 * Mw + 2 * Mw' + 4 := by
        rw [h2ie]; omega
      have hdvd := hdvd_pair i i q h5q_le
      have hdiag : kummerCoord i wPlus * kummerCoord i wMinus + kummerCoord i wPlus * kummerCoord i wMinus =
          2 * (kummerCoord i wPlus * kummerCoord i wMinus) := by ring
      rw [hdiag] at hdvd
      have hne : (2 : ℤ) * (kummerCoord i wPlus * kummerCoord i wMinus) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_ne_zero hi_ne hiM_ne)
      have hq_le := hval_le_of_dvd hne hdvd
      rw [Int.natAbs_mul, Int.natAbs_mul,
        Nat.factorization_mul (by norm_num) (mul_ne_zero (Int.natAbs_ne_zero.mpr hi_ne) (Int.natAbs_ne_zero.mpr hiM_ne)),
        Finsupp.add_apply, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hi_ne) (Int.natAbs_ne_zero.mpr hiM_ne),
        Finsupp.add_apply] at hq_le
      rw [show (2 : ℤ).natAbs = 2 from rfl] at hq_le
      dsimp only [MP, MM, e, vP] at hi_eq hiM_eq h5q_ge hq_le ⊢; omega
    · -- Case 1 (no tie): `p^(vP + vM + 1) ∣ cross`, `p^(vP + vM + 1) ∤ main` ⇒ sum ≠ 0 and val ≤ vP + vM!
      have hije : (i.val + j.val) * e = i.val * e + j.val * e := by ring
      by_cases htriv : 5 * vlam + 4 * e + 2 * Mw + 2 * Mw' ≤ i.val * e + j.val * e
      · dsimp only [MP, MM, e] at hi_eq hj_eq htriv ⊢; omega
      set q : ℕ := (5 * vlam + 4 * e + 2 * Mw + 2 * Mw' - (i.val * e + j.val * e) + 4) / 5
      have h5q_ge : 5 * vlam + 4 * e + 2 * Mw + 2 * Mw' ≤ 5 * q + (i.val * e + j.val * e) := by omega
      have h5q_le : 5 * q + (i.val + j.val) * e ≤ 5 * vlam + 4 * e + 2 * Mw + 2 * Mw' + 4 := by
        rw [hije]; omega
      have hdvd := hdvd_pair i j q h5q_le
      have hcross_dvd : ((p : ℤ) ^ (vP + vM + 1)) ∣ (kummerCoord j wPlus * kummerCoord i wMinus) := by
        by_cases hjP0 : kummerCoord j wPlus = 0
        · rw [hjP0, zero_mul]; exact dvd_zero _
        by_cases hiM0 : kummerCoord i wMinus = 0
        · rw [hiM0, mul_zero]; exact dvd_zero _
        have hgt : vP + vM + 1 ≤
            (kummerCoord j wPlus).natAbs.factorization p + (kummerCoord i wMinus).natAbs.factorization p := by
          by_contra h; exact htie ⟨hjP0, hiM0, by omega⟩
        have hdvd_int : ∀ z : ℤ, ((p : ℤ) ^ (z.natAbs.factorization p)) ∣ z := fun z => by
          have hnat : ((p ^ (z.natAbs.factorization p) : ℕ) : ℤ) ∣ (z.natAbs : ℤ) :=
            Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd z.natAbs p)
          rw [Nat.cast_pow] at hnat
          exact dvd_trans hnat (Int.natAbs_dvd.mpr dvd_rfl)
        exact dvd_trans (pow_dvd_pow (p : ℤ) hgt) (by rw [pow_add]; exact mul_dvd_mul (hdvd_int _) (hdvd_int _))
      have hmain_ndvd : ¬ (((p : ℤ) ^ (vP + vM + 1)) ∣ (kummerCoord i wPlus * kummerCoord j wMinus)) := by
        intro hdiv
        have hne_main : kummerCoord i wPlus * kummerCoord j wMinus ≠ 0 := mul_ne_zero hi_ne hj_ne
        have hle := hval_le_of_dvd hne_main hdiv
        rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hi_ne) (Int.natAbs_ne_zero.mpr hj_ne),
          Finsupp.add_apply] at hle
        change vP + vM + 1 ≤ vP + vM at hle
        omega
      have hq_le : q ≤ vP + vM := by
        by_contra h
        have hq_ge : vP + vM + 1 ≤ q := by omega
        have hsum_dvd : ((p : ℤ) ^ (vP + vM + 1)) ∣
            (kummerCoord i wPlus * kummerCoord j wMinus + kummerCoord j wPlus * kummerCoord i wMinus) :=
          dvd_trans (pow_dvd_pow (p : ℤ) hq_ge) hdvd
        exact hmain_ndvd (by
          have hsub := dvd_sub hsum_dvd hcross_dvd
          rwa [add_sub_cancel_right] at hsub)
      dsimp only [MP, MM, e, vP, vM] at hi_eq hj_eq h5q_ge ⊢; omega
  -- 3. Sum over common prime support `S` and combine with `hlog_arch`: `|λ|` and `d^{4/5}` cancel identically!
  set S : Finset ℕ := (d * kummerGcd w).primeFactors ∪ (d * kummerGcd w').primeFactors ∪
    (d * kummerGcd wPlus).primeFactors ∪ (d * kummerGcd wMinus).primeFactors ∪
    lam.natAbs.primeFactors ∪ (2 : ℕ).primeFactors
  have hS_pr : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, Finset.mem_union] at hp
    rcases hp with (((((h | h) | h) | h) | h) | h) <;> exact Nat.prime_of_mem_primeFactors h
  have hsub_w : (d * kummerGcd w).primeFactors ⊆ S := fun p hp => by simp [S, hp]
  have hsub_w' : (d * kummerGcd w').primeFactors ⊆ S := fun p hp => by simp [S, hp]
  have hsub_P : (d * kummerGcd wPlus).primeFactors ⊆ S := fun p hp => by simp [S, hp]
  have hsub_M : (d * kummerGcd wMinus).primeFactors ⊆ S := fun p hp => by simp [S, hp]
  have hsub_lam : lam.natAbs.primeFactors ⊆ S := fun p hp => by simp [S, hp]
  have hsub_2 : (2 : ℕ).primeFactors ⊆ S := fun p hp => by simp [S, hp]
  have hsub_d : d.primeFactors ⊆ S := fun p hp =>
    hsub_w (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) _,
      mul_ne_zero (by omega) (by have := kummerGcd_pos hw; omega)⟩)
  have hsum_padic :
      5 * Real.log |(lam : ℝ)| + 4 * Real.log (d : ℝ) +
        2 * (∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ)) +
        2 * (∑ p ∈ S, (kummerPadicWeight5 d p w' : ℝ) * Real.log (p : ℝ)) ≤
      (∑ p ∈ S, (kummerPadicWeight5 d p wPlus : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ S, (kummerPadicWeight5 d p wMinus : ℝ) * Real.log (p : ℝ)) +
        5 * Real.log (2 : ℝ) := by
    have hlam_abs : (lam.natAbs : ℝ) = |(lam : ℝ)| := by simp [Int.cast_abs]
    have h2_cast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [← hlam_abs, ← sum_factorization_mul_log_superset hlam_nat hsub_lam,
      ← sum_factorization_mul_log_superset hd hsub_d,
      ← h2_cast, ← sum_factorization_mul_log_superset (by norm_num : 1 ≤ 2) hsub_2]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hS_pr p hp).one_lt.le)
    have hnat := hpadic_p p (hS_pr p hp)
    have hr : (5 * (lam.natAbs.factorization p : ℝ) + 4 * (d.factorization p : ℝ) +
        2 * (kummerPadicWeight5 d p w : ℝ) + 2 * (kummerPadicWeight5 d p w' : ℝ)) ≤
        (kummerPadicWeight5 d p wPlus : ℝ) + (kummerPadicWeight5 d p wMinus : ℝ) +
        5 * ((2 : ℕ).factorization p : ℝ) := by
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hr hlog_nn
    calc 5 * ((lam.natAbs.factorization p : ℝ) * Real.log (p : ℝ)) +
          4 * ((d.factorization p : ℝ) * Real.log (p : ℝ)) +
          2 * ((kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ)) +
          2 * ((kummerPadicWeight5 d p w' : ℝ) * Real.log (p : ℝ))
        = (5 * (lam.natAbs.factorization p : ℝ) + 4 * (d.factorization p : ℝ) +
            2 * (kummerPadicWeight5 d p w : ℝ) + 2 * (kummerPadicWeight5 d p w' : ℝ)) *
            Real.log (p : ℝ) := by ring
      _ ≤ ((kummerPadicWeight5 d p wPlus : ℝ) + (kummerPadicWeight5 d p wMinus : ℝ) +
            5 * ((2 : ℕ).factorization p : ℝ)) * Real.log (p : ℝ) := hmul
      _ = (kummerPadicWeight5 d p wPlus : ℝ) * Real.log (p : ℝ) +
          (kummerPadicWeight5 d p wMinus : ℝ) * Real.log (p : ℝ) +
          5 * (((2 : ℕ).factorization p : ℝ) * Real.log (p : ℝ)) := by ring
  have hlog208 : Real.log (104 : ℝ) + Real.log (2 : ℝ) = Real.log (208 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  unfold kummerTwistHeight
  rw [sum_kummerPadicWeight5_eq_of_subset hd hw hsub_w hS_pr,
    sum_kummerPadicWeight5_eq_of_subset hd hw' hsub_w' hS_pr,
    sum_kummerPadicWeight5_eq_of_subset hd hP hsub_P hS_pr,
    sum_kummerPadicWeight5_eq_of_subset hd hM hsub_M hS_pr]
  linarith only [hlog_arch, hsum_padic, hlog208]

/-- **주 정리 98.4 (`kummerCanonicalHeight_exact_parallelogram_law` — 표준 높이 정확한 평행사변형 법칙!!)**:
1. 배가 호환 Kummer 덧셈 사중항 `(∀ n, IsKummerAddQuad d (δ^[n] w) (δ^[n] w') (δ^[n] w_+) (δ^[n] w_-))`에 대해:
   $$\hat{h}_{5, d}(w_+) + \hat{h}_{5, d}(w_-) \;\le\; 2 \hat{h}_{5, d}(w) + 2 \hat{h}_{5, d}(w').$$
2. 쌍대 사중항 `(w_+, w_-; δ w, δ w')`도 배가 호환이면 **정확한 평행사변형 등식**이 성립한다:
   $$\hat{h}_{5, d}(w_+) + \hat{h}_{5, d}(w_-) \;=\; 2 \hat{h}_{5, d}(w) + 2 \hat{h}_{5, d}(w')!$$ -/
theorem kummerCanonicalHeight_exact_parallelogram_law {d : ℕ} (hd : 1 ≤ d)
    {w w' wPlus wMinus : ℤ × ℤ × ℤ × ℤ}
    (hon_w : kummerQuarticPt (d : ℤ) w = 0) (hw : w ≠ (0, 0, 0, 0))
    (hon_w' : kummerQuarticPt (d : ℤ) w' = 0) (hw' : w' ≠ (0, 0, 0, 0))
    (hon_P : kummerQuarticPt (d : ℤ) wPlus = 0) (hP : wPlus ≠ (0, 0, 0, 0))
    (hon_M : kummerQuarticPt (d : ℤ) wMinus = 0) (hM : wMinus ≠ (0, 0, 0, 0))
    (hcompat : ∀ n : ℕ, IsKummerAddQuad (d : ℤ)
      (kummerIter (d : ℤ) n w) (kummerIter (d : ℤ) n w')
      (kummerIter (d : ℤ) n wPlus) (kummerIter (d : ℤ) n wMinus)) :
    (kummerCanonicalHeight d wPlus + kummerCanonicalHeight d wMinus ≤
      2 * kummerCanonicalHeight d w + 2 * kummerCanonicalHeight d w') ∧
    ((∀ n : ℕ, IsKummerAddQuad (d : ℤ)
      (kummerIter (d : ℤ) n wPlus) (kummerIter (d : ℤ) n wMinus)
      (kummerIter (d : ℤ) n (kummerDouble (d : ℤ) w))
      (kummerIter (d : ℤ) n (kummerDouble (d : ℤ) w'))) →
      kummerCanonicalHeight d wPlus + kummerCanonicalHeight d wMinus =
        2 * kummerCanonicalHeight d w + 2 * kummerCanonicalHeight d w') := by
  have hle_gen : ∀ {a b c e : ℤ × ℤ × ℤ × ℤ},
      kummerQuarticPt (d : ℤ) a = 0 → a ≠ (0, 0, 0, 0) →
      kummerQuarticPt (d : ℤ) b = 0 → b ≠ (0, 0, 0, 0) →
      kummerQuarticPt (d : ℤ) c = 0 → c ≠ (0, 0, 0, 0) →
      kummerQuarticPt (d : ℤ) e = 0 → e ≠ (0, 0, 0, 0) →
      (∀ n : ℕ, IsKummerAddQuad (d : ℤ)
        (kummerIter (d : ℤ) n a) (kummerIter (d : ℤ) n b)
        (kummerIter (d : ℤ) n c) (kummerIter (d : ℤ) n e)) →
      kummerCanonicalHeight d c + kummerCanonicalHeight d e ≤
        2 * kummerCanonicalHeight d a + 2 * kummerCanonicalHeight d b := by
    intro a b c e ha_on ha hb_on hb hc_on hc he_on he hq
    have hta := (kummerCanonicalHeight_spec hd ha_on ha).1
    have htb := (kummerCanonicalHeight_spec hd hb_on hb).1
    have htc := (kummerCanonicalHeight_spec hd hc_on hc).1
    have hte := (kummerCanonicalHeight_spec hd he_on he).1
    have hlimL : Filter.Tendsto (fun n => kummerHeightSeq d c n + kummerHeightSeq d e n)
        Filter.atTop (nhds (kummerCanonicalHeight d c + kummerCanonicalHeight d e)) := htc.add hte
    have hlimR : Filter.Tendsto
        (fun n => 2 * kummerHeightSeq d a n + 2 * kummerHeightSeq d b n + ((4 : ℝ)⁻¹) ^ n * Real.log 208)
        Filter.atTop (nhds (2 * kummerCanonicalHeight d a + 2 * kummerCanonicalHeight d b + 0)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n * Real.log 208) Filter.atTop (nhds (0 * Real.log 208)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul tendsto_const_nhds
      rw [zero_mul] at h0
      exact ((hta.const_mul 2).add (htb.const_mul 2)).add h0
    rw [add_zero] at hlimR
    refine le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall fun n => ?_)
    have hna := (kummerIter_on_surface_and_ne_zero hd ha_on ha n).2
    have hnb := (kummerIter_on_surface_and_ne_zero hd hb_on hb n).2
    have hnc := (kummerIter_on_surface_and_ne_zero hd hc_on hc n).2
    have hne := (kummerIter_on_surface_and_ne_zero hd he_on he n).2
    have hpar := kummerTwistHeight_parallelogram_universal_upper hd hna hnb hnc hne (hq n)
    have hpos : (0 : ℝ) ≤ ((4 : ℝ)⁻¹) ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpar hpos
    dsimp only [kummerHeightSeq]
    linarith only [hmul]
  have h1 := hle_gen hon_w hw hon_w' hw' hon_P hP hon_M hM hcompat
  refine ⟨h1, fun hdual => ?_⟩
  have hd10 : ((10 : ℤ) * (d : ℤ)) ≠ 0 := by positivity
  have hdw_on := kummerDouble_preserves_zero hon_w
  have hdw_ne := kummerDouble_basepoint_free hd10 hon_w hw
  have hdw'_on := kummerDouble_preserves_zero hon_w'
  have hdw'_ne := kummerDouble_basepoint_free hd10 hon_w' hw'
  have h2 := hle_gen hon_P hP hon_M hM hdw_on hdw_ne hdw'_on hdw'_ne hdual
  have hq1 := (kummerCanonicalHeight_spec hd hon_w hw).2.2.1
  have hq2 := (kummerCanonicalHeight_spec hd hon_w' hw').2.2.1
  linarith only [h1, h2, hq1, hq2]

/-- **따름정리 98.4b (`curve_pair_kummerTwistHeight_parallelogram_unconditional` — 두 유리 곡선점의 무조건적 평행사변형 상계)**:
임의의 $d \ge 1$과 $C_{5, d}(\mathbb{Q})$ 위의 임의의 두 서로 다른 유리점 $P = (u_1, t_1)$, $Q = (u_2, t_2)$
($t_1 \ne t_2$)에 대해, 분모를 정리한 정수 합/차 점 $w_{\mathbb{Z}}(P \pm Q)$가 존재하여
$\widetilde{\mathcal{K}}_{5, d}$ 위의 비영점이고 무조건적으로
$$h^{\mathrm{tw}}_d\bigl(w_{\mathbb{Z}}(P + Q)\bigr) + h^{\mathrm{tw}}_d\bigl(w_{\mathbb{Z}}(P - Q)\bigr)
  \;\le\; 2 h^{\mathrm{tw}}_d\bigl(w_{\mathbb{Z}}(P)\bigr) + 2 h^{\mathrm{tw}}_d\bigl(w_{\mathbb{Z}}(Q)\bigr) + \log 208$$
를 만족한다! -/
theorem curve_pair_kummerTwistHeight_parallelogram_unconditional
    {d : ℕ} (hd : 1 ≤ d) {u₁ t₁ u₂ t₂ : ℚ}
    (h1 : u₁ ^ 2 + 4 * (d : ℚ) * t₁ ^ 5 = 1) (h2 : u₂ ^ 2 + 4 * (d : ℚ) * t₂ ^ 5 = 1)
    (hne : t₁ ≠ t₂) :
    ∃ wPlus wMinus : ℤ × ℤ × ℤ × ℤ,
      kummerQuarticPt (d : ℤ) wPlus = 0 ∧ wPlus ≠ (0, 0, 0, 0) ∧
      kummerQuarticPt (d : ℤ) wMinus = 0 ∧ wMinus ≠ (0, 0, 0, 0) ∧
      IsKummerAddQuad (d : ℤ) (curveKummerPoint t₁) (curveKummerPoint t₂) wPlus wMinus ∧
      kummerTwistHeight d wPlus + kummerTwistHeight d wMinus ≤
        2 * kummerTwistHeight d (curveKummerPoint t₁) +
          2 * kummerTwistHeight d (curveKummerPoint t₂) + Real.log 208 := by
  -- Clear denominators with common positive integer `M = (t₁.den * t₂.den)^3 * u₁.den * u₂.den`!
  set D1 : ℤ := (t₁.den : ℤ)
  set N1 : ℤ := t₁.num
  set D2 : ℤ := (t₂.den : ℤ)
  set N2 : ℤ := t₂.num
  set U1 : ℤ := (u₁.den : ℤ)
  set M1 : ℤ := u₁.num
  set U2 : ℤ := (u₂.den : ℤ)
  set M2 : ℤ := u₂.num
  have hD1_pos : (0 : ℤ) < D1 := by dsimp only [D1]; exact_mod_cast t₁.den_pos
  have hD2_pos : (0 : ℤ) < D2 := by dsimp only [D2]; exact_mod_cast t₂.den_pos
  have hU1_pos : (0 : ℤ) < U1 := by dsimp only [U1]; exact_mod_cast u₁.den_pos
  have hU2_pos : (0 : ℤ) < U2 := by dsimp only [U2]; exact_mod_cast u₂.den_pos
  set L : ℤ := D1 ^ 3 * D2 ^ 3 * U1 * U2
  have hL_pos : (0 : ℤ) < L := by positivity
  -- Explicit cleared integer coordinates `wPlus = L * curvePairSum`, `wMinus = L * curvePairDiff`!
  set c12 : ℤ := N1 * D2 - N2 * D1
  have hc12_ne : c12 ≠ 0 := by
    intro h0
    apply hne
    have hq1 : t₁ = (N1 : ℚ) / (D1 : ℚ) := (Rat.num_div_den t₁).symm
    have hq2 : t₂ = (N2 : ℚ) / (D2 : ℚ) := (Rat.num_div_den t₂).symm
    rw [hq1, hq2, div_eq_div_iff (by positivity) (by positivity)]
    have hcast : (N1 : ℚ) * (D2 : ℚ) - (N2 : ℚ) * (D1 : ℚ) = 0 := by exact_mod_cast h0
    linarith only [hcast]
  set base1 : ℤ := 2 * (d : ℤ) * c12 ^ 2 * D1 * D2 * U1 * U2
  set wPlus : ℤ × ℤ × ℤ × ℤ :=
    (base1,
     2 * (d : ℤ) * c12 ^ 2 * (N1 * D2 + N2 * D1) * U1 * U2,
     2 * (d : ℤ) * c12 ^ 2 * N1 * N2 * U1 * U2,
     D1 ^ 3 * D2 ^ 3 * U1 * U2 - 2 * (d : ℤ) * (N1 * D2 + N2 * D1) * N1 ^ 2 * N2 ^ 2 * U1 * U2 -
       M1 * M2 * D1 ^ 3 * D2 ^ 3)
  set wMinus : ℤ × ℤ × ℤ × ℤ :=
    (base1,
     2 * (d : ℤ) * c12 ^ 2 * (N1 * D2 + N2 * D1) * U1 * U2,
     2 * (d : ℤ) * c12 ^ 2 * N1 * N2 * U1 * U2,
     D1 ^ 3 * D2 ^ 3 * U1 * U2 - 2 * (d : ℤ) * (N1 * D2 + N2 * D1) * N1 ^ 2 * N2 ^ 2 * U1 * U2 +
       M1 * M2 * D1 ^ 3 * D2 ^ 3)
  have hcast_P : ∀ i : Fin 4,
      (kummerCoord i wPlus : ℚ) = (L : ℚ) * kummerCoordR i (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂) := by
    have ht1 : t₁ = (N1 : ℚ) / (D1 : ℚ) := (Rat.num_div_den t₁).symm
    have ht2 : t₂ = (N2 : ℚ) / (D2 : ℚ) := (Rat.num_div_den t₂).symm
    have hu1 : u₁ = (M1 : ℚ) / (U1 : ℚ) := (Rat.num_div_den u₁).symm
    have hu2 : u₂ = (M2 : ℚ) / (U2 : ℚ) := (Rat.num_div_den u₂).symm
    have hD1q : (D1 : ℚ) ≠ 0 := by exact_mod_cast hD1_pos.ne'
    have hD2q : (D2 : ℚ) ≠ 0 := by exact_mod_cast hD2_pos.ne'
    have hU1q : (U1 : ℚ) ≠ 0 := by exact_mod_cast hU1_pos.ne'
    have hU2q : (U2 : ℚ) ≠ 0 := by exact_mod_cast hU2_pos.ne'
    intro i; fin_cases i <;>
      (dsimp only [kummerCoord, kummerCoordR, wPlus, base1, c12, L, curvePairSum];
       rw [ht1, ht2]; try rw [hu1, hu2]
       push_cast; field_simp [hD1q, hD2q, hU1q, hU2q]; try ring)
  have hcast_M : ∀ i : Fin 4,
      (kummerCoord i wMinus : ℚ) = (L : ℚ) * kummerCoordR i (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂) := by
    have ht1 : t₁ = (N1 : ℚ) / (D1 : ℚ) := (Rat.num_div_den t₁).symm
    have ht2 : t₂ = (N2 : ℚ) / (D2 : ℚ) := (Rat.num_div_den t₂).symm
    have hu1 : u₁ = (M1 : ℚ) / (U1 : ℚ) := (Rat.num_div_den u₁).symm
    have hu2 : u₂ = (M2 : ℚ) / (U2 : ℚ) := (Rat.num_div_den u₂).symm
    have hD1q : (D1 : ℚ) ≠ 0 := by exact_mod_cast hD1_pos.ne'
    have hD2q : (D2 : ℚ) ≠ 0 := by exact_mod_cast hD2_pos.ne'
    have hU1q : (U1 : ℚ) ≠ 0 := by exact_mod_cast hU1_pos.ne'
    have hU2q : (U2 : ℚ) ≠ 0 := by exact_mod_cast hU2_pos.ne'
    intro i; fin_cases i <;>
      (dsimp only [kummerCoord, kummerCoordR, wMinus, base1, c12, L, curvePairDiff];
       rw [ht1, ht2]; try rw [hu1, hu2]
       push_cast; field_simp [hD1q, hD2q, hU1q, hU2q]; try ring)
  have hpair := curve_pair_kummerAddition_exact h1 h2
  have hon_P : kummerQuarticPt (d : ℤ) wPlus = 0 := by
    have hq : ((kummerQuarticPt (d : ℤ) wPlus : ℤ) : ℚ) = 0 := by
      have h0 := hcast_P 0; have h1' := hcast_P 1; have h2' := hcast_P 2; have h3' := hcast_P 3
      dsimp only [kummerCoord, kummerCoordR] at h0 h1' h2' h3'
      have hK : ((kummerQuarticPt (d : ℤ) wPlus : ℤ) : ℚ) =
          kummerQuarticPt (d : ℚ) (kummerScale (L : ℚ) (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂)) := by
        simp only [kummerQuarticPt, kummerScale, kummerQuartic]; push_cast
        rw [h0, h1', h2', h3']
      rw [hK, kummerQuartic_homog, hpair.1, mul_zero]
    exact_mod_cast hq
  have hon_M : kummerQuarticPt (d : ℤ) wMinus = 0 := by
    have hq : ((kummerQuarticPt (d : ℤ) wMinus : ℤ) : ℚ) = 0 := by
      have h0 := hcast_M 0; have h1' := hcast_M 1; have h2' := hcast_M 2; have h3' := hcast_M 3
      dsimp only [kummerCoord, kummerCoordR] at h0 h1' h2' h3'
      have hK : ((kummerQuarticPt (d : ℤ) wMinus : ℤ) : ℚ) =
          kummerQuarticPt (d : ℚ) (kummerScale (L : ℚ) (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂)) := by
        simp only [kummerQuarticPt, kummerScale, kummerQuartic]; push_cast
        rw [h0, h1', h2', h3']
      rw [hK, kummerQuartic_homog, hpair.2.1, mul_zero]
    exact_mod_cast hq
  have hbase_ne : base1 ≠ 0 := by
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    dsimp only [base1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) hd_ne) (pow_ne_zero 2 hc12_ne)) hD1_pos.ne') hD2_pos.ne') hU1_pos.ne') hU2_pos.ne'
  have hP_ne : wPlus ≠ (0, 0, 0, 0) := fun h => hbase_ne (congrArg Prod.fst h)
  have hM_ne : wMinus ≠ (0, 0, 0, 0) := fun h => hbase_ne (congrArg Prod.fst h)
  have hcp1_ne : curveKummerPoint t₁ ≠ (0, 0, 0, 0) := by
    intro h; simp only [curveKummerPoint, Prod.mk.injEq] at h
    have := eq_zero_of_pow_eq_zero h.2.1; exact t₁.den_nz (by exact_mod_cast this)
  have hcp2_ne : curveKummerPoint t₂ ≠ (0, 0, 0, 0) := by
    intro h; simp only [curveKummerPoint, Prod.mk.injEq] at h
    have := eq_zero_of_pow_eq_zero h.2.1; exact t₂.den_nz (by exact_mod_cast this)
  -- Exact integer scale factor `lam = 4 * c12^2 * U1^2 * U2^2`!
  set lam : ℤ := 4 * c12 ^ 2 * U1 ^ 2 * U2 ^ 2
  have hlam_ne : lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc12_ne))
      (pow_ne_zero 2 hU1_pos.ne')) (pow_ne_zero 2 hU2_pos.ne')
  have hquad : IsKummerAddQuad (d : ℤ) (curveKummerPoint t₁) (curveKummerPoint t₂) wPlus wMinus := by
    refine ⟨lam, hlam_ne, fun i j => ?_⟩
    have hq : ((kummerCoord i wPlus * kummerCoord j wMinus +
        kummerCoord j wPlus * kummerCoord i wMinus : ℤ) : ℚ) =
        ((lam * kummerBiquad (d : ℤ) i j (curveKummerPoint t₁) (curveKummerPoint t₂) : ℤ) : ℚ) := by
      push_cast
      rw [hcast_P i, hcast_M j, hcast_P j, hcast_M i]
      have hfacL : (L : ℚ) * kummerCoordR i (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂) *
            ((L : ℚ) * kummerCoordR j (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂)) +
          (L : ℚ) * kummerCoordR j (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂) *
            ((L : ℚ) * kummerCoordR i (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂)) =
          (L : ℚ) ^ 2 * (kummerCoordR i (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂) *
              kummerCoordR j (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂) +
            kummerCoordR j (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂) *
              kummerCoordR i (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂)) := by ring
      rw [hfacL, hpair.2.2 i j]
      -- Express `kummerBiquad d i j (curveKummerPoint t₁) (curveKummerPoint t₂)` via `(D1^2)^2 * (D2^2)^2`!
      have hB_scale :
          ((kummerBiquad (d : ℤ) i j (curveKummerPoint t₁) (curveKummerPoint t₂) : ℤ) : ℚ) =
            (D1 : ℚ) ^ 4 * (D2 : ℚ) ^ 4 *
              kummerBiquad (d : ℚ) i j (0, 1, t₁, -(t₁ ^ 2)) (0, 1, t₂, -(t₂ ^ 2)) := by
        have ht1 : (N1 : ℚ) = (D1 : ℚ) * t₁ := by
          have h1 : (N1 : ℚ) / (D1 : ℚ) = t₁ := Rat.num_div_den t₁
          have hD1q : (D1 : ℚ) ≠ 0 := by exact_mod_cast hD1_pos.ne'
          exact (div_eq_iff hD1q).mp h1 |> fun h => by linarith only [h]
        have ht2 : (N2 : ℚ) = (D2 : ℚ) * t₂ := by
          have h2 : (N2 : ℚ) / (D2 : ℚ) = t₂ := Rat.num_div_den t₂
          have hD2q : (D2 : ℚ) ≠ 0 := by exact_mod_cast hD2_pos.ne'
          exact (div_eq_iff hD2q).mp h2 |> fun h => by linarith only [h]
        have hc1 : (((curveKummerPoint t₁).1 : ℤ) : ℚ) = 0 := rfl
        have hc2 : (((curveKummerPoint t₁).2.1 : ℤ) : ℚ) = (D1 : ℚ) ^ 2 := by simp [curveKummerPoint, D1]
        have hc3 : (((curveKummerPoint t₁).2.2.1 : ℤ) : ℚ) = (D1 : ℚ) ^ 2 * t₁ := by
          simp only [curveKummerPoint, Int.cast_mul]; change (N1 : ℚ) * (D1 : ℚ) = _; rw [ht1]; ring
        have hc4 : (((curveKummerPoint t₁).2.2.2 : ℤ) : ℚ) = (D1 : ℚ) ^ 2 * (-(t₁ ^ 2)) := by
          simp only [curveKummerPoint, Int.cast_neg, Int.cast_pow]; change -((N1 : ℚ) ^ 2) = _; rw [ht1]; ring
        have hd1 : (((curveKummerPoint t₂).1 : ℤ) : ℚ) = 0 := rfl
        have hd2 : (((curveKummerPoint t₂).2.1 : ℤ) : ℚ) = (D2 : ℚ) ^ 2 := by simp [curveKummerPoint, D2]
        have hd3 : (((curveKummerPoint t₂).2.2.1 : ℤ) : ℚ) = (D2 : ℚ) ^ 2 * t₂ := by
          simp only [curveKummerPoint, Int.cast_mul]; change (N2 : ℚ) * (D2 : ℚ) = _; rw [ht2]; ring
        have hd4 : (((curveKummerPoint t₂).2.2.2 : ℤ) : ℚ) = (D2 : ℚ) ^ 2 * (-(t₂ ^ 2)) := by
          simp only [curveKummerPoint, Int.cast_neg, Int.cast_pow]; change -((N2 : ℚ) ^ 2) = _; rw [ht2]; ring
        fin_cases i <;> fin_cases j <;>
          (simp only [kummerBiquad, kb00, kb01, kb02, kb03, kb11, kb12, kb13, kb22, kb23, kb33];
           push_cast; rw [hc1, hc2, hc3, hc4, hd1, hd2, hd3, hd4]; ring)
      rw [hB_scale]
      have hcoeff : (L : ℚ) ^ 2 * (4 * (t₁ - t₂) ^ 2) = (lam : ℚ) * ((D1 : ℚ) ^ 4 * (D2 : ℚ) ^ 4) := by
        have ht1 : t₁ = (N1 : ℚ) / (D1 : ℚ) := (Rat.num_div_den t₁).symm
        have ht2 : t₂ = (N2 : ℚ) / (D2 : ℚ) := (Rat.num_div_den t₂).symm
        have hD1q : (D1 : ℚ) ≠ 0 := by exact_mod_cast hD1_pos.ne'
        have hD2q : (D2 : ℚ) ≠ 0 := by exact_mod_cast hD2_pos.ne'
        dsimp only [L, lam, c12]; rw [ht1, ht2]; push_cast; field_simp [hD1q, hD2q]; try ring
      calc (L : ℚ) ^ 2 * (4 * (t₁ - t₂) ^ 2 *
              kummerBiquad (d : ℚ) i j (0, 1, t₁, -(t₁ ^ 2)) (0, 1, t₂, -(t₂ ^ 2)))
          = ((L : ℚ) ^ 2 * (4 * (t₁ - t₂) ^ 2)) *
              kummerBiquad (d : ℚ) i j (0, 1, t₁, -(t₁ ^ 2)) (0, 1, t₂, -(t₂ ^ 2)) := by ring
        _ = ((lam : ℚ) * ((D1 : ℚ) ^ 4 * (D2 : ℚ) ^ 4)) *
              kummerBiquad (d : ℚ) i j (0, 1, t₁, -(t₁ ^ 2)) (0, 1, t₂, -(t₂ ^ 2)) := by rw [hcoeff]
        _ = (lam : ℚ) * ((D1 : ℚ) ^ 4 * (D2 : ℚ) ^ 4 *
              kummerBiquad (d : ℚ) i j (0, 1, t₁, -(t₁ ^ 2)) (0, 1, t₂, -(t₂ ^ 2))) := by ring
    exact_mod_cast hq
  exact ⟨wPlus, wMinus, hon_P, hP_ne, hon_M, hM_ne, hquad,
    kummerTwistHeight_parallelogram_universal_upper hd hcp1_ne hcp2_ne hP_ne hM_ne hquad⟩

/-! ## 제3부: 무조건적 명시적 Lang–Silverman 표준 높이 하계 및 거대 $d$ 비비틀림 정리 -/

/-- **주 정리 98.5 (`unconditional_lang_silverman_kummerHeight_lower_bound` — 무조건적 명시적 Lang–Silverman 하계!!)**:
임의의 5제곱-인수-자유 $d \ge 1$과 $C_{5, d} : u^2 + 4 d t^5 = 1$ 위의 임의의 유리점 $(u, t) \in C_{5, d}(\mathbb{Q})$ ($t > 0$)에 대해:
1. **일반 5제곱-인수-자유 $d$**:
   $$h^{\mathrm{tw}}_d\bigl(w_{\mathbb{Z}}(P)\bigr) \;\ge\; \frac{2}{5} \log(t.\mathrm{den}) \;\ge\; \frac{2}{25} \log(4 d),$$
   $$\hat{h}_{5, d}\bigl(w_{\mathbb{Z}}(P)\bigr) \;\ge\; \frac{2}{25} \log(4 d) - \frac{\log 53346}{3}.$$
2. **무제곱 $d$** (4배 더 날카로운 기울기!):
   $$h^{\mathrm{tw}}_d\bigl(w_{\mathbb{Z}}(P)\bigr) \;\ge\; \frac{8}{5} \log(t.\mathrm{den}) \;\ge\; \frac{8}{25} \log(4 d),$$
   $$\hat{h}_{5, d}\bigl(w_{\mathbb{Z}}(P)\bigr) \;\ge\; \frac{8}{25} \log(4 d) - \frac{\log 53346}{3}!$$ -/
theorem unconditional_lang_silverman_kummerHeight_lower_bound
    {d : ℕ} (hd : 1 ≤ d) (hfpf : FifthPowerFree d)
    {u t : ℚ} (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1) (ht_pos : 0 < t) :
    ((2 / 5 : ℝ) * Real.log (t.den : ℝ) ≤ kummerTwistHeight d (curveKummerPoint t) ∧
      (2 / 25 : ℝ) * Real.log (4 * (d : ℝ)) ≤ kummerTwistHeight d (curveKummerPoint t) ∧
      (2 / 25 : ℝ) * Real.log (4 * (d : ℝ)) - Real.log 53346 / 3 ≤
        kummerCanonicalHeight d (curveKummerPoint t)) ∧
    (Squarefree d →
      (8 / 5 : ℝ) * Real.log (t.den : ℝ) ≤ kummerTwistHeight d (curveKummerPoint t) ∧
      (8 / 25 : ℝ) * Real.log (4 * (d : ℝ)) ≤ kummerTwistHeight d (curveKummerPoint t) ∧
      (8 / 25 : ℝ) * Real.log (4 * (d : ℝ)) - Real.log 53346 / 3 ≤
        kummerCanonicalHeight d (curveKummerPoint t)) := by
  have hsand := curveKummerPoint_twistHeight_exact_and_sandwich hd hfpf hcurve ht_pos
  have hexact := hsand.2.1
  have hspec := (kummerCanonicalHeight_spec hd hsand.1.1 hsand.1.2).2.1.1
  -- 1. `4 * d ≤ t.den^5` ⇒ `(1/5) * log(4 * d) ≤ log(t.den)`!
  have hlogDt_ge : (1 / 5 : ℝ) * Real.log (4 * (d : ℝ)) ≤ Real.log (t.den : ℝ) := by
    have h4dt : 4 * (d : ℚ) * t ^ 5 ≤ 1 := by
      have hu2 : (0 : ℚ) ≤ u ^ 2 := sq_nonneg u
      linarith only [hcurve, hu2]
    have ht_num_pos : 0 < t.num := Rat.num_pos.mpr ht_pos
    have hNt_ge1 : (1 : ℚ) ≤ (t.num : ℚ) := by exact_mod_cast ht_num_pos
    have hDt_pos_q : (0 : ℚ) < (t.den : ℚ) := by exact_mod_cast t.den_pos
    have ht_eq : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
    rw [ht_eq, div_pow] at h4dt
    have h4d_le_q : 4 * (d : ℚ) ≤ (t.den : ℚ) ^ 5 := by
      have h1 : 4 * (d : ℚ) * (t.num : ℚ) ^ 5 ≤ (t.den : ℚ) ^ 5 := by
        have hre : (4 * (d : ℚ) * (t.num : ℚ) ^ 5) / (t.den : ℚ) ^ 5 ≤ 1 := by
          have : (4 * (d : ℚ) * (t.num : ℚ) ^ 5) / (t.den : ℚ) ^ 5 =
              4 * (d : ℚ) * ((t.num : ℚ) ^ 5 / (t.den : ℚ) ^ 5) := by ring
          linarith only [h4dt, this]
        have := (div_le_iff₀ (pow_pos hDt_pos_q 5)).mp hre
        linarith only [this]
      have hnum5 : (1 : ℚ) ≤ (t.num : ℚ) ^ 5 := one_le_pow₀ hNt_ge1
      have h4d_nn : (0 : ℚ) ≤ 4 * (d : ℚ) := by positivity
      nlinarith only [h1, hnum5, h4d_nn]
    have h4d_le_r : 4 * (d : ℝ) ≤ (t.den : ℝ) ^ 5 := by exact_mod_cast h4d_le_q
    have hlog := Real.log_le_log (by positivity) h4d_le_r
    rw [Real.log_pow] at hlog
    push_cast at hlog; linarith only [hlog]
  -- 2. General `k`-power-free bound: if `∀ p prime, d.factorization p ≤ k`, then `∑_{p | gcd(Dt, d)} v_p(d) log p ≤ k * log(Dt)`!
  have hsum_bound : ∀ k : ℕ, (∀ p : ℕ, p.Prime → d.factorization p ≤ k) →
      ∑ p ∈ (t.den.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) ≤
        (k : ℝ) * Real.log (t.den : ℝ) := by
    intro k hk
    have hsub : (t.den.gcd d).primeFactors ⊆ t.den.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_left t.den d), t.den_nz⟩
    calc ∑ p ∈ (t.den.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ (t.den.gcd d).primeFactors, ((k : ℝ) * ((t.den.factorization p : ℝ) * Real.log (p : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
          have hvDt : 1 ≤ t.den.factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
              rw [Nat.support_factorization]; exact hsub hp))
          have hkd : d.factorization p ≤ k * t.den.factorization p :=
            le_trans (hk p hpr) (Nat.le_mul_of_pos_right k hvDt)
          have hkd_r : (d.factorization p : ℝ) ≤ (k : ℝ) * (t.den.factorization p : ℝ) := by
            exact_mod_cast hkd
          have hmul := mul_le_mul_of_nonneg_right hkd_r hlog_nn
          linarith only [hmul]
      _ ≤ ∑ p ∈ t.den.primeFactors, ((k : ℝ) * ((t.den.factorization p : ℝ) * Real.log (p : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
          have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
          positivity
      _ = (k : ℝ) * Real.log (t.den : ℝ) := by
          rw [← Finset.mul_sum, sum_factorization_mul_log t.den t.den_pos]
  -- 3. Combine for `k = 4` (general fifth-power-free) and `k = 1` (squarefree)!
  have hsum4 := hsum_bound 4 hfpf
  have htw4_Dt : (2 / 5 : ℝ) * Real.log (t.den : ℝ) ≤ kummerTwistHeight d (curveKummerPoint t) := by
    rw [hexact]; norm_num at hsum4; linarith only [hsum4]
  have htw4_d : (2 / 25 : ℝ) * Real.log (4 * (d : ℝ)) ≤ kummerTwistHeight d (curveKummerPoint t) := by
    linarith only [htw4_Dt, hlogDt_ge]
  refine ⟨⟨htw4_Dt, htw4_d, by linarith only [htw4_d, hspec]⟩, fun hsqf => ?_⟩
  have h1 : ∀ p : ℕ, p.Prime → d.factorization p ≤ 1 := by
    intro p hp
    by_contra h
    have hge2 : 2 ≤ d.factorization p := by omega
    have hp2 : p * p ∣ d := by
      have := Nat.ordProj_dvd d p
      exact dvd_trans (by rw [← sq]; exact pow_dvd_pow p hge2) this
    exact hp.not_isUnit (hsqf p hp2)
  have hsum1 := hsum_bound 1 h1
  have htw1_Dt : (8 / 5 : ℝ) * Real.log (t.den : ℝ) ≤ kummerTwistHeight d (curveKummerPoint t) := by
    rw [hexact]; norm_num at hsum1; linarith only [hsum1]
  have htw1_d : (8 / 25 : ℝ) * Real.log (4 * (d : ℝ)) ≤ kummerTwistHeight d (curveKummerPoint t) := by
    linarith only [htw1_Dt, hlogDt_ge]
  exact ⟨htw1_Dt, htw1_d, by linarith only [htw1_d, hspec]⟩

/-- **따름정리 98.6 (`unconditional_curve_point_infinite_order_of_large_d` — 거대 $d$ 무조건적 비비틀림 정리!!)**:
1. 모든 **무제곱 $d \ge 22000$**에 대해 $C_{5, d}(\mathbb{Q})$ 위의 모든 유리점 $(u, t)$ ($t > 0$)는
   $\hat{h}_{5, d}(w_{\mathbb{Z}}(P)) > 0$을 만족한다 (따라서 $J(C_{5, d})(\mathbb{Q})$에서 무한 위수 비비틀림 점!).
2. 모든 **5제곱-인수-자유 $d \ge 10^{20}$**에 대해서도 $C_{5, d}(\mathbb{Q})$ 위의 모든 유리점 $(u, t)$ ($t > 0$)는
   $\hat{h}_{5, d}(w_{\mathbb{Z}}(P)) > 0$을 만족한다! -/
theorem unconditional_curve_point_infinite_order_of_large_d :
    (∀ (d : ℕ), 22000 ≤ d → Squarefree d →
      ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
        0 < kummerCanonicalHeight d (curveKummerPoint t)) ∧
    (∀ (d : ℕ), 10 ^ 20 ≤ d → FifthPowerFree d →
      ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
        0 < kummerCanonicalHeight d (curveKummerPoint t)) := by
  constructor
  · intro d hd hsqf u t ht hcurve
    have hlow := (unconditional_lang_silverman_kummerHeight_lower_bound
      (by omega : 1 ≤ d) (fifthPowerFree_of_squarefree hsqf) hcurve ht).2 hsqf |>.2.2
    have h4d_ge : (88000 : ℝ) ≤ 4 * (d : ℝ) := by
      have : (22000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [this]
    have hlog_ge : Real.log (88000 : ℝ) ≤ Real.log (4 * (d : ℝ)) :=
      Real.log_le_log (by norm_num) h4d_ge
    have hstrict : Real.log (53346 : ℝ) / 3 < (8 / 25 : ℝ) * Real.log (88000 : ℝ) := by
      have hpow : (53346 : ℝ) ^ (25 : ℕ) < (88000 : ℝ) ^ (24 : ℕ) := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog; linarith only [hlog]
    linarith only [hlow, hlog_ge, hstrict]
  · intro d hd hfpf u t ht hcurve
    have hlow := (unconditional_lang_silverman_kummerHeight_lower_bound
      (by omega : 1 ≤ d) hfpf hcurve ht).1.2.2
    have h4d_ge : (400000000000000000000 : ℝ) ≤ 4 * (d : ℝ) := by
      have : (100000000000000000000 : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (by simpa using hd : 100000000000000000000 ≤ d)
      linarith only [this]
    have hlog_ge : Real.log (400000000000000000000 : ℝ) ≤ Real.log (4 * (d : ℝ)) :=
      Real.log_le_log (by norm_num) h4d_ge
    have hstrict : Real.log (53346 : ℝ) / 3 < (2 / 25 : ℝ) * Real.log (400000000000000000000 : ℝ) := by
      have hpow : (53346 : ℝ) ^ (25 : ℕ) < (400000000000000000000 : ℝ) ^ (6 : ℕ) := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog; linarith only [hlog]
    linarith only [hlow, hlog_ge, hstrict]

/-- **정리 98.7 (`unconditional_genusTwo_twoPrime_canonicalHeight_twoSided` — 무제곱 2-소수 유리점 표준 높이의 무조건적 양면 포위 정리!!)**:
임의의 무제곱 $d \ge 1$, 임의의 두 소수 $r_1, r_2$, 그리고 $C_{5, d}(\mathbb{Q})$ 위의 임의의 유리점 $(u, t)$ ($t > 0$,
$t$의 분자·분모가 $\{r_1, r_2\}$로만 지지됨)에 대해, 표준 Kummer 높이 $\hat{h}_{5, d}(w_{\mathbb{Z}}(P))$는
**완전히 무조건적으로** 양면에서 명시적 상·하계로 포위된다:
$$\frac{8}{25} \log(4 d) - \frac{\log 53346}{3}
  \;\le\; \hat{h}_{5, d}\bigl(w_{\mathbb{Z}}(P)\bigr)
  \;\le\; 3277 \cdot \bigl(4 \cdot (\log(2 d r_1 r_2) + 2)\bigr)^{7800} + 2!$$ -/
theorem unconditional_genusTwo_twoPrime_canonicalHeight_twoSided
    {d r₁ r₂ : ℕ} (hd : 1 ≤ d) (hd_sqf : Squarefree d)
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    {u t : ℚ} (hcurve : u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1) (ht_pos : 0 < t)
    (hsupp : ∀ ℓ : ℕ, Nat.Prime ℓ → (ℓ ∣ t.num.natAbs ∨ ℓ ∣ t.den) → ℓ = r₁ ∨ ℓ = r₂) :
    (8 / 25 : ℝ) * Real.log (4 * (d : ℝ)) - Real.log 53346 / 3 ≤
      kummerCanonicalHeight d (curveKummerPoint t) ∧
    kummerCanonicalHeight d (curveKummerPoint t) ≤
      3277 * (4 * (Real.log ((2 * d * r₁ * r₂ : ℕ) : ℝ) + 2)) ^ (7800 : ℕ) + 2 :=
  ⟨((unconditional_lang_silverman_kummerHeight_lower_bound hd
      (fifthPowerFree_of_squarefree hd_sqf) hcurve ht_pos).2 hd_sqf).2.2,
   unconditional_genusTwo_canonicalKummerHeight_two_prime_polylog
     hd hd_sqf hr₁ hr₂ hcurve ht_pos hsupp⟩

end AbcResearch.GenusTwoBiquadraticParallelogramAndLangLowerBound
