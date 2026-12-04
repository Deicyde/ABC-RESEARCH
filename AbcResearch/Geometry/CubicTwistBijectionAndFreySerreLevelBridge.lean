import Mathlib
import AbcResearch.Geometry.ExactCMTwistBijectionAndAbcEquivalence
import AbcResearch.Geometry.SexticMordellPairSplittingAndInfiniteOrder

/-!
# 모듈 84: 3차 CM 뒤틀림 $j = 0$ 정확한 양방향 전단사 $E^{(3)}(d_3)$ · 4차 $j = 1728$ 2-동종사상 · CM 초타원–Frey–Ribet Serre 준위 강하 가교 (`CubicTwistBijectionAndFreySerreLevelBridge`)

이 모듈은 `abc` 세 쌍의 두 핵심 영역(**순수 $\mathbb{Q}$-유리점 CM 뒤틀림 탑**과 **Frey 타원곡선 모듈러·Serre 준위 강하**)을
직접 연결하는 네 개의 완전히 형식화된 정리를 증명한다 (`sorry` 0개):

## 핵심 정리 (`sorry` 0개)
1. **3차 $j = 0$ 타원곡선 $E^{(3)}(d) : Y^2 = X^3 + 16 d^2$의 보편 3-비틀림 잉여류 군법칙 & 정확한 양방향 전단사**:
   - 모든 $d \ge 1$과 $P = (x, y) \in E^{(3)}(d)(\mathbb{Q})$ ($x \ne 0$)에 대해, 3-비틀림 점 $T = (0, 4 d)$의 평행이동
     $P \pm T$는 다시 $E^{(3)}(d)$ 위에 놓이며 (`cubicTwist_torsionTranslate_on_curve`), 보편 항등식
     $$X(P) \cdot X(P + T) \cdot X(P - T) = -64 d^2, \qquad
       \frac{1}{X(P)} + \frac{1}{X(P + T)} + \frac{1}{X(P - T)} = 0$$
     을 만족한다 (`cubicTwist_coset_x_prod`, `cubicTwist_coset_inv_x_sum_zero`).
   - 모든 서로소 $a + b = c$ ($a b c = d_3 w_3^3$)는 단일 곡선 $E^{(3)}(d_3)$ 위의 3-비틀림 잉여류
     $\{P_a, P_b, P_c\}$ ($P_a + P_b = T$, $P_a + P_c = -T$)로 매립되며 (`abc_gives_cubicTwist_triple_points`),
     모듈 83의 6차 분해 인자 $E_1(d_6)$은 $\mathbb{Q}$ 위에서 정확히 $E^{(3)}(d_3)$와 동형이다 (`sextic_E1_isomorphic_to_cubicTwist`).
   - **역방향 재구성 (`cubicTwist_point_reconstructs_abc_triple`)**: 역으로 $E^{(3)}(d)(\mathbb{Q})$ 위의 모든 점
     $(x, y)$ ($x \ne 0$)는 서로소 `abc` 세 쌍 $a + b = c$를 재구성하며, $d$가 3제곱 무관이면
     정확히 $\mathrm{kummerCore}\ 3\ a\ b\ c = d$가 성립한다!
2. **최첨예 지수-2 분모 지배 정리 & 무조건 비-비틀림 강성 (`abc_c_and_prod_le_cubicTwist_den_mul_rad_sq`, `abc_cubicTwist_point_not_torsion_order_1_2_3_6`)**:
   - 모든 서로소 $a + b = c$에 대해 무조건
     $$c^2 \;\le\; 64 \cdot (X_c.\mathrm{den})^3 \cdot \operatorname{rad}(c)^4, \qquad
       (a b c)^2 \;\le\; 64 \cdot (X_a.\mathrm{den} \cdot X_b.\mathrm{den} \cdot X_c.\mathrm{den})^3 \cdot \operatorname{rad}(a b c)^4.$$
   - 또한 $(a, b, c) \ne (1, 1, 2)$인 모든 서로소 `abc` 세 쌍에서 $X(P_c) < 0$, $Y(P_c) \ne 0$, $X(2 P_c) > 0$이므로
     $P_c$는 결코 위수 $1, 2, 3, 6$의 비틀림 점이 될 수 없다 (Fueter–Nagell과 결합 시 무조건 $\operatorname{rank} E^{(3)}(d_3)(\mathbb{Q}) \ge 1$!).
3. **4차 $j = 1728$ CM 타원곡선 $E^{(4)}(-d_4') : Y^2 = X^3 + 4 d_4' X$와 예외 없는 지수-3 지배 + 쌍대 2-동종사상 원상**:
   - 모든 서로소 $a + b = c$에서 예외 소수 0개로 $b \cdot c \le (X_4.\mathrm{den})^2 \cdot \operatorname{rad}(b c)^3$
     (`abc_bc_le_quartic_X_den_sq_mul_rad_cube`), 그리고 $P^{(4)}$는 항상 쌍대 2-동종사상
     $\widehat{\phi} : \widehat{E}^{(4)}(-d_4') \to E^{(4)}(-d_4')$의 상에 놓인다 (`abc_gives_quartic_cm_point_and_dual_2isogeny`).
4. **핵심 영역 A $\leftrightarrow$ B 가교 — CM 초타원 유리점의 Frey–Ribet $p$-가분성 및 Serre 준위 강하 (`cmTwist_point_reconstructs_serre_level_lowered_abc`)**:
   - 임의의 홀수 $p \ge 3$ ($\gcd(p, 2) = 1$), $d \ge 1$, 및 $C_{p, d}(\mathbb{Q})$ 위의 유리점 $(u, t)$ ($t > 0$)가 재구성하는 서로소 $a + b = c$에서,
     $d$를 나누지 않는 **모든** 소수 $\ell$에 대해 $p \mid v_\ell(a b c)$이며, 특히 $\ell \ne 2, \ell \nmid d$이면
     Frey 곡선 판별식 $\Delta(E_{a,b}) = 16 (a b c)^2$에 대해 $p \mid v_\ell(|\Delta(E_{a,b})|)$!
   - 따라서 정확한 홀수 Serre 분기 근기 $\operatorname{freyOddSerreRad}(p, a, b, c) \mid \operatorname{rad}(d)$가 무조건 성립한다.
-/

namespace AbcResearch

open Finset

/-! ## Section 1: 3차 CM 타원곡선 $E^{(3)}(d) : Y^2 = X^3 + 16 d^2$의 3-비틀림 잉여류 군법칙 & 정확한 양방향 전단사 -/

section CubicTwistBijection

/-- 3차 뒤틀림 곡선 $E^{(3)}(d) : Y^2 = X^3 + 16 d^2$ 위의 3-비틀림 점 $T = (0, 4 d)$에 의한 평행이동 $P + T$의 $X$-좌표. -/
def cubicTwistShiftX (d : ℕ) (x y : ℚ) : ℚ :=
  8 * (d : ℚ) * (4 * (d : ℚ) - y) / x ^ 2

/-- $P + T$의 $Y$-좌표. -/
def cubicTwistShiftY (d : ℕ) (x y : ℚ) : ℚ :=
  4 * (d : ℚ) * (x ^ 3 + 64 * (d : ℚ) ^ 2 - 16 * (d : ℚ) * y) / x ^ 3

/-- $P - T$의 $X$-좌표 (즉 $T' = (0, -4 d)$에 의한 평행이동). -/
def cubicTwistNegShiftX (d : ℕ) (x y : ℚ) : ℚ :=
  8 * (d : ℚ) * (4 * (d : ℚ) + y) / x ^ 2

/-- 정리 84.1 (보편 3-비틀림 평행이동 보존):
    $y^2 = x^3 + 16 d^2$ ($x \ne 0$)이면 $P + T = (\mathrm{cubicTwistShiftX}, \mathrm{cubicTwistShiftY})$ 역시
    정확히 $E^{(3)}(d)$ 위에 놓인다! -/
theorem cubicTwist_torsionTranslate_on_curve {d : ℕ} {x y : ℚ}
    (hx : x ≠ 0) (hon : y ^ 2 = x ^ 3 + 16 * (d : ℚ) ^ 2) :
    (cubicTwistShiftY d x y) ^ 2 = (cubicTwistShiftX d x y) ^ 3 + 16 * (d : ℚ) ^ 2 := by
  unfold cubicTwistShiftX cubicTwistShiftY
  field_simp [hx]
  have h1 : x ^ 3 = y ^ 2 - 16 * (d : ℚ) ^ 2 := by linarith only [hon]
  have h6 : x ^ 6 = (y ^ 2 - 16 * (d : ℚ) ^ 2) ^ 2 := by
    rw [show x ^ 6 = (x ^ 3) ^ 2 by ring, h1]
  rw [h1, h6]
  ring

/-- 정리 84.2 (보편 3-비틀림 잉여류 $X$-좌표 곱 항등식):
    $X(P) \cdot X(P + T) \cdot X(P - T) = -64 d^2$. -/
theorem cubicTwist_coset_x_prod {d : ℕ} {x y : ℚ}
    (hx : x ≠ 0) (hon : y ^ 2 = x ^ 3 + 16 * (d : ℚ) ^ 2) :
    x * cubicTwistShiftX d x y * cubicTwistNegShiftX d x y = -64 * (d : ℚ) ^ 2 := by
  unfold cubicTwistShiftX cubicTwistNegShiftX
  field_simp [hx]
  linear_combination -64 * (d : ℚ) ^ 2 * hon

/-- 정리 84.3 (보편 3-비틀림 잉여류 역수 합 소멸 항등식 — 본질적으로 $a + b = c$!):
    $d \ge 1$, $x \ne 0$, $y^2 = x^3 + 16 d^2$이면
    $$\frac{1}{X(P)} + \frac{1}{X(P + T)} + \frac{1}{X(P - T)} = 0.$$ -/
theorem cubicTwist_coset_inv_x_sum_zero {d : ℕ} (hd : 1 ≤ d) {x y : ℚ}
    (hx : x ≠ 0) (hon : y ^ 2 = x ^ 3 + 16 * (d : ℚ) ^ 2) :
    1 / x + 1 / cubicTwistShiftX d x y + 1 / cubicTwistNegShiftX d x y = 0 := by
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hsub_ne : 4 * (d : ℚ) - y ≠ 0 := by
    intro h0
    have hy : y = 4 * (d : ℚ) := by linarith only [h0]
    have hx3 : x ^ 3 = 0 := by rw [hy] at hon; linarith only [hon]
    exact hx (eq_zero_of_pow_eq_zero hx3)
  have hadd_ne : 4 * (d : ℚ) + y ≠ 0 := by
    intro h0
    have hy : y = -(4 * (d : ℚ)) := by linarith only [h0]
    have hx3 : x ^ 3 = 0 := by rw [hy] at hon; linarith only [hon]
    exact hx (eq_zero_of_pow_eq_zero hx3)
  have h1_ne : 8 * (d : ℚ) * (4 * (d : ℚ) - y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hd_ne) hsub_ne
  have h2_ne : 8 * (d : ℚ) * (4 * (d : ℚ) + y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hd_ne) hadd_ne
  unfold cubicTwistShiftX cubicTwistNegShiftX
  rw [one_div_div, one_div_div]
  have hpair : x ^ 2 / (8 * (d : ℚ) * (4 * (d : ℚ) - y)) +
      x ^ 2 / (8 * (d : ℚ) * (4 * (d : ℚ) + y)) = -(1 / x) := by
    rw [div_add_div _ _ h1_ne h2_ne, div_eq_iff (mul_ne_zero h1_ne h2_ne)]
    field_simp [hx]
    linear_combination -8 * (d : ℚ) * hon
  rw [add_assoc, hpair, add_neg_cancel]

/-- `abc` 세 쌍의 3차 뒤틀림 $E^{(3)}(d_3) : Y^2 = X^3 + 16 d_3^2$ 위의 대칭 3-비틀림 잉여류 좌표 $P_a, P_b, P_c$. -/
def cubicTwistXa (a b c : ℕ) : ℚ := 4 * (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) / (a : ℚ)
def cubicTwistYa (a b c : ℕ) : ℚ := 4 * (kummerCore 3 a b c : ℚ) * ((c : ℚ) + (b : ℚ)) / (a : ℚ)

def cubicTwistXb (a b c : ℕ) : ℚ := 4 * (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) / (b : ℚ)
def cubicTwistYb (a b c : ℕ) : ℚ := 4 * (kummerCore 3 a b c : ℚ) * ((c : ℚ) + (a : ℚ)) / (b : ℚ)

def cubicTwistXc (a b c : ℕ) : ℚ := -(4 * (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ)) / (c : ℚ)
def cubicTwistYc (a b c : ℕ) : ℚ := 4 * (kummerCore 3 a b c : ℚ) * ((a : ℚ) - (b : ℚ)) / (c : ℚ)

/-- 정리 84.4 (`abc` 대칭 3-점 매립 및 정확한 3-비틀림 잉여류 관계):
    모든 $a, b \ge 1, a + b = c$에 대해 $P_a, P_b, P_c$ 모두 단일 곡선 $E^{(3)}(d_3)$ 위에 놓이며,
    정확히 $X(P_c) = X(P_a + T)$ 및 $X(P_b) = X(P_a - T)$ (즉 $P_a + P_b = T$, $P_a + P_c = -T$의 부호 대응)가 성립한다! -/
theorem abc_gives_cubicTwist_triple_points {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    let d := kummerCore 3 a b c
    (cubicTwistYa a b c) ^ 2 = (cubicTwistXa a b c) ^ 3 + 16 * (d : ℚ) ^ 2 ∧
    (cubicTwistYb a b c) ^ 2 = (cubicTwistXb a b c) ^ 3 + 16 * (d : ℚ) ^ 2 ∧
    (cubicTwistYc a b c) ^ 2 = (cubicTwistXc a b c) ^ 3 + 16 * (d : ℚ) ^ 2 ∧
    cubicTwistShiftX d (cubicTwistXa a b c) (cubicTwistYa a b c) = cubicTwistXc a b c ∧
    cubicTwistNegShiftX d (cubicTwistXa a b c) (cubicTwistYa a b c) = cubicTwistXb a b c := by
  have hc : 1 ≤ c := by omega
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb_ne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hd_ne : (kummerCore 3 a b c : ℚ) ≠ 0 := by exact_mod_cast (kummerCore_pos 3 a b c).ne'
  have hw_ne : (kummerRoot 3 a b c : ℚ) ≠ 0 := by exact_mod_cast (kummerRoot_pos 3 a b c).ne'
  have hdecomp : (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) ^ 3 =
      (a : ℚ) * (b : ℚ) * (c : ℚ) := by
    have h := kummerCore_mul_pow_eq 3 ha hb hc
    have h1 : kummerCore 3 a b c * kummerRoot 3 a b c ^ 3 = a * b * c := by simpa using h
    exact_mod_cast h1
  have habc_q : (c : ℚ) = (a : ℚ) + (b : ℚ) := by exact_mod_cast habc.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold cubicTwistXa cubicTwistYa
    field_simp [ha_ne]
    rw [show (4 : ℚ) ^ 3 * (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) ^ 3 =
      64 * ((kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) ^ 3) by ring, hdecomp, habc_q]
    ring
  · unfold cubicTwistXb cubicTwistYb
    field_simp [hb_ne]
    rw [show (4 : ℚ) ^ 3 * (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) ^ 3 =
      64 * ((kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) ^ 3) by ring, hdecomp, habc_q]
    ring
  · unfold cubicTwistXc cubicTwistYc
    field_simp [hc_ne]
    rw [show (4 : ℚ) ^ 3 * (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) ^ 3 =
      64 * ((kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) ^ 3) by ring, hdecomp, habc_q]
    ring
  · unfold cubicTwistShiftX cubicTwistXa cubicTwistYa cubicTwistXc
    field_simp [ha_ne, hc_ne, hd_ne, hw_ne]
    linear_combination 16 * hdecomp - 8 * (a : ℚ) * (c : ℚ) * habc_q
  · unfold cubicTwistNegShiftX cubicTwistXa cubicTwistYa cubicTwistXb
    field_simp [ha_ne, hb_ne, hd_ne, hw_ne]
    linear_combination -16 * hdecomp - 8 * (a : ℚ) * (b : ℚ) * habc_q

/-- 정리 84.5 (모듈 83의 6차 분해 인자 $E_1(d_6)$과 3차 뒤틀림 $E^{(3)}(d_3)$의 정확한 $\mathbb{Q}$-동형):
    스케일 인자 $u = c \cdot w_3 / w_6^2 \in \mathbb{Q}^\times$에 대해 정확히
    $d_6 = u^3 d_3$, $X_1 = u^2 X_c$, $Y_1 = u^3 Y_c$가 성립한다! -/
theorem sextic_E1_isomorphic_to_cubicTwist {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    let u : ℚ := (c : ℚ) * (kummerRoot 3 a b c : ℚ) / (kummerRoot 6 a b c : ℚ) ^ 2
    (kummerCore 6 a b c : ℚ) = u ^ 3 * (kummerCore 3 a b c : ℚ) ∧
    mordellE1X a b c = u ^ 2 * cubicTwistXc a b c ∧
    mordellE1Y a b c = u ^ 3 * cubicTwistYc a b c := by
  have hc : 1 ≤ c := by omega
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hw6_ne : (kummerRoot 6 a b c : ℚ) ≠ 0 := by exact_mod_cast (kummerRoot_pos 6 a b c).ne'
  have h3 : (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) ^ 3 = (a : ℚ) * (b : ℚ) * (c : ℚ) := by
    have h := kummerCore_mul_pow_eq 3 ha hb hc
    have h1 : kummerCore 3 a b c * kummerRoot 3 a b c ^ 3 = a * b * c := by simpa using h
    exact_mod_cast h1
  have h6 : (kummerCore 6 a b c : ℚ) * (kummerRoot 6 a b c : ℚ) ^ 6 = (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 4 := by
    exact_mod_cast kummerCore_mul_pow_eq 6 ha hb hc
  have hd_rel : (kummerCore 6 a b c : ℚ) =
      ((c : ℚ) * (kummerRoot 3 a b c : ℚ) / (kummerRoot 6 a b c : ℚ) ^ 2) ^ 3 *
        (kummerCore 3 a b c : ℚ) := by
    field_simp [hw6_ne]
    linear_combination h6 - (c : ℚ) ^ 3 * h3
  refine ⟨hd_rel, ?_, ?_⟩
  · unfold mordellE1X cubicTwistXc
    rw [hd_rel]
    field_simp [hc_ne, hw6_ne]
  · unfold mordellE1Y cubicTwistYc
    rw [hd_rel]
    field_simp [hc_ne, hw6_ne]

/-- 정리 84.6 (3차 뒤틀림 $E^{(3)}(d)$ 유리점의 정확한 `abc` 역방향 재구성):
    임의의 3제곱 무관 $d \ge 1$과 $E^{(3)}(d)(\mathbb{Q})$ 위의 임의의 비-3-비틀림 유리점
    $(x, y)$ ($x \ne 0$, $y^2 = x^3 + 16 d^2$)는
    서로소 `abc` 세 쌍 $a + b = c$ ($a, b \ge 1$)를 재구성하며,
    정확히 $\mathrm{kummerCore}\ 3\ a\ b\ c = d$가 성립한다! -/
theorem cubicTwist_point_reconstructs_abc_triple {d : ℕ} (hd : 1 ≤ d)
    (hd_free : ∀ q : ℕ, q.Prime → d.factorization q < 3)
    {x y : ℚ} (hx : x ≠ 0) (hon : y ^ 2 = x ^ 3 + 16 * (d : ℚ) ^ 2) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a.Coprime b ∧ a + b = c ∧
      kummerCore 3 a b c = d := by
  set r₁ : ℚ := 1 / x
  set r₂ : ℚ := 1 / cubicTwistShiftX d x y
  set r₃ : ℚ := 1 / cubicTwistNegShiftX d x y
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hsum : r₁ + r₂ + r₃ = 0 := cubicTwist_coset_inv_x_sum_zero hd hx hon
  have hprod_x : x * cubicTwistShiftX d x y * cubicTwistNegShiftX d x y = -64 * (d : ℚ) ^ 2 :=
    cubicTwist_coset_x_prod hx hon
  have hprod_x_ne : x * cubicTwistShiftX d x y * cubicTwistNegShiftX d x y ≠ 0 := by
    rw [hprod_x]; positivity
  have hx2_ne : cubicTwistShiftX d x y ≠ 0 := fun h => hprod_x_ne (by simp [h])
  have hx3_ne : cubicTwistNegShiftX d x y ≠ 0 := fun h => hprod_x_ne (by simp [h])
  have hprod : r₁ * r₂ * r₃ = -(1 / (64 * (d : ℚ) ^ 2)) := by
    dsimp only [r₁, r₂, r₃]
    have : (1 / x) * (1 / cubicTwistShiftX d x y) * (1 / cubicTwistNegShiftX d x y) =
        1 / (x * cubicTwistShiftX d x y * cubicTwistNegShiftX d x y) := by ring
    rw [this, hprod_x]; ring
  have hprod_neg : r₁ * r₂ * r₃ < 0 := by
    rw [hprod]; have : (0 : ℚ) < 64 * (d : ℚ) ^ 2 := by positivity
    linarith [one_div_pos.mpr this]
  have hr₁_ne : r₁ ≠ 0 := by dsimp only [r₁]; positivity
  have hr₂_ne : r₂ ≠ 0 := one_div_ne_zero hx2_ne
  have hr₃_ne : r₃ ≠ 0 := one_div_ne_zero hx3_ne
  -- Since `r₁ + r₂ + r₃ = 0` and `r₁ * r₂ * r₃ < 0`, exactly two are positive and one is negative!
  have htwo_pos : ∃ p₁ p₂ n₁ : ℚ, 0 < p₁ ∧ 0 < p₂ ∧ 0 < n₁ ∧
      p₁ + p₂ = n₁ ∧ p₁ * p₂ * n₁ = 1 / (64 * (d : ℚ) ^ 2) := by
    rcases lt_or_gt_of_ne hr₁_ne with h1 | h1 <;>
    rcases lt_or_gt_of_ne hr₂_ne with h2 | h2 <;>
    rcases lt_or_gt_of_ne hr₃_ne with h3 | h3
    · linarith only [hsum, h1, h2, h3]
    · have : 0 < r₁ * r₂ * r₃ := mul_pos (mul_pos_of_neg_of_neg h1 h2) h3
      linarith only [this, hprod_neg]
    · have : 0 < r₁ * r₂ * r₃ := by
        have h13 : 0 < r₁ * r₃ := mul_pos_of_neg_of_neg h1 h3
        have : r₁ * r₂ * r₃ = (r₁ * r₃) * r₂ := by ring
        rw [this]; exact mul_pos h13 h2
      linarith only [this, hprod_neg]
    · exact ⟨r₂, r₃, -r₁, h2, h3, neg_pos.mpr h1, by linarith only [hsum], by
        have : r₂ * r₃ * -r₁ = -(r₁ * r₂ * r₃) := by ring
        rw [this, hprod]; ring⟩
    · have : 0 < r₁ * r₂ * r₃ := by
        have h23 : 0 < r₂ * r₃ := mul_pos_of_neg_of_neg h2 h3
        have : r₁ * r₂ * r₃ = r₁ * (r₂ * r₃) := by ring
        rw [this]; exact mul_pos h1 h23
      linarith only [this, hprod_neg]
    · exact ⟨r₁, r₃, -r₂, h1, h3, neg_pos.mpr h2, by linarith only [hsum], by
        have : r₁ * r₃ * -r₂ = -(r₁ * r₂ * r₃) := by ring
        rw [this, hprod]; ring⟩
    · exact ⟨r₁, r₂, -r₃, h1, h2, neg_pos.mpr h3, by linarith only [hsum], by
        have : r₁ * r₂ * -r₃ = -(r₁ * r₂ * r₃) := by ring
        rw [this, hprod]; ring⟩
    · linarith only [hsum, h1, h2, h3]
  obtain ⟨p₁, p₂, n₁, hp₁, hp₂, hn₁, hpn_sum, hpn_prod⟩ := htwo_pos
  -- Clear common positive denominator `M := p₁.den * p₂.den * n₁.den`.
  set M : ℕ := p₁.den * p₂.den * n₁.den
  have hM_pos : 0 < M := mul_pos (mul_pos p₁.pos p₂.pos) n₁.pos
  have hp₁_num_pos : 0 < p₁.num := Rat.num_pos.mpr hp₁
  have hp₂_num_pos : 0 < p₂.num := Rat.num_pos.mpr hp₂
  have hn₁_num_pos : 0 < n₁.num := Rat.num_pos.mpr hn₁
  set A : ℕ := p₁.num.natAbs * (p₂.den * n₁.den)
  set B : ℕ := p₂.num.natAbs * (p₁.den * n₁.den)
  set C : ℕ := n₁.num.natAbs * (p₁.den * p₂.den)
  have hA_q : (A : ℚ) = (M : ℚ) * p₁ := by
    have hnum : ((p₁.num.natAbs : ℕ) : ℚ) = (p₁.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp₁_num_pos.le]
    dsimp only [A, M]; push_cast; rw [hnum]
    have hmul : p₁ * (p₁.den : ℚ) = (p₁.num : ℚ) := Rat.mul_den_eq_num p₁
    calc (p₁.num : ℚ) * ((p₂.den : ℚ) * (n₁.den : ℚ))
        = (p₁ * (p₁.den : ℚ)) * ((p₂.den : ℚ) * (n₁.den : ℚ)) := by rw [hmul]
      _ = (p₁.den : ℚ) * (p₂.den : ℚ) * (n₁.den : ℚ) * p₁ := by ring
  have hB_q : (B : ℚ) = (M : ℚ) * p₂ := by
    have hnum : ((p₂.num.natAbs : ℕ) : ℚ) = (p₂.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp₂_num_pos.le]
    dsimp only [B, M]; push_cast; rw [hnum]
    have hmul : p₂ * (p₂.den : ℚ) = (p₂.num : ℚ) := Rat.mul_den_eq_num p₂
    calc (p₂.num : ℚ) * ((p₁.den : ℚ) * (n₁.den : ℚ))
        = (p₂ * (p₂.den : ℚ)) * ((p₁.den : ℚ) * (n₁.den : ℚ)) := by rw [hmul]
      _ = (p₁.den : ℚ) * (p₂.den : ℚ) * (n₁.den : ℚ) * p₂ := by ring
  have hC_q : (C : ℚ) = (M : ℚ) * n₁ := by
    have hnum : ((n₁.num.natAbs : ℕ) : ℚ) = (n₁.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn₁_num_pos.le]
    dsimp only [C, M]; push_cast; rw [hnum]
    have hmul : n₁ * (n₁.den : ℚ) = (n₁.num : ℚ) := Rat.mul_den_eq_num n₁
    calc (n₁.num : ℚ) * ((p₁.den : ℚ) * (p₂.den : ℚ))
        = (n₁ * (n₁.den : ℚ)) * ((p₁.den : ℚ) * (p₂.den : ℚ)) := by rw [hmul]
      _ = (p₁.den : ℚ) * (p₂.den : ℚ) * (n₁.den : ℚ) * n₁ := by ring
  have hA_pos : 1 ≤ A := by
    have : (0 : ℚ) < (A : ℚ) := by rw [hA_q]; positivity
    exact_mod_cast this
  have hB_pos : 1 ≤ B := by
    have : (0 : ℚ) < (B : ℚ) := by rw [hB_q]; positivity
    exact_mod_cast this
  have hABC_sum : A + B = C := by
    have hq : (A : ℚ) + (B : ℚ) = (C : ℚ) := by
      rw [hA_q, hB_q, hC_q]; linear_combination (M : ℚ) * hpn_sum
    exact_mod_cast hq
  set g : ℕ := Nat.gcd A B
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B (by omega)
  let a : ℕ := A / g
  let b : ℕ := B / g
  let c : ℕ := a + b
  have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left A B)) hg_pos
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right A B)) hg_pos
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hga : g * a = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have hgb : g * b = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have hgc : g * c = C := by dsimp only [c]; linarith only [hga, hgb, hABC_sum]
  -- Now `64 * d^2 * (a * b * c) * g^3 = M^3`!
  have hcube_nat : 64 * d ^ 2 * (a * b * c) * g ^ 3 = M ^ 3 := by
    have hq : (64 : ℚ) * (d : ℚ) ^ 2 * ((a : ℚ) * (b : ℚ) * (c : ℚ)) * (g : ℚ) ^ 3 = (M : ℚ) ^ 3 := by
      have hABC_prod : (A : ℚ) * (B : ℚ) * (C : ℚ) = (M : ℚ) ^ 3 * (1 / (64 * (d : ℚ) ^ 2)) := by
        rw [hA_q, hB_q, hC_q, ← hpn_prod]; ring
      have hga_q : (g : ℚ) * (a : ℚ) = (A : ℚ) := by exact_mod_cast hga
      have hgb_q : (g : ℚ) * (b : ℚ) = (B : ℚ) := by exact_mod_cast hgb
      have hgc_q : (g : ℚ) * (c : ℚ) = (C : ℚ) := by exact_mod_cast hgc
      have hprod_eq : (A : ℚ) * (B : ℚ) * (C : ℚ) = (a : ℚ) * (b : ℚ) * (c : ℚ) * (g : ℚ) ^ 3 := by
        rw [← hga_q, ← hgb_q, ← hgc_q]; ring
      rw [hprod_eq] at hABC_prod
      field_simp [hd_ne] at hABC_prod
      linarith only [hABC_prod]
    exact_mod_cast hq
  -- Hence at every prime `q`, `(a * b * c).factorization q % 3 = d.factorization q`!
  have hc_pos : 1 ≤ c := by omega
  have hcore_eq : kummerCore 3 a b c = d := by
    have habc_ne : a * b * c ≠ 0 := by positivity
    have hd_ne0 : d ≠ 0 := by omega
    have hcore_ne0 : kummerCore 3 a b c ≠ 0 := (kummerCore_pos 3 a b c).ne'
    apply Nat.eq_of_factorization_eq hcore_ne0 hd_ne0
    intro q
    by_cases hqp : q.Prime
    · have hfac_core : (kummerCore 3 a b c).factorization q = (a * b * c).factorization q % 3 := by
        have hdecomp := kummerCore_mul_pow_eq 3 ha_pos hb_pos hc_pos
        have h1 : kummerCore 3 a b c * kummerRoot 3 a b c ^ 3 = a * b * c := by simpa using hdecomp
        have hlt : (kummerCore 3 a b c).factorization q < 3 :=
          (kummerCore_pFree_and_le (p := 3) (by omega) ha_pos hb_pos hc_pos).1 q
        have hsum_f : (kummerCore 3 a b c).factorization q + 3 * (kummerRoot 3 a b c).factorization q =
            (a * b * c).factorization q := by
          have := congrArg (fun n => n.factorization q) h1
          rw [Nat.factorization_mul hcore_ne0 (pow_ne_zero 3 (kummerRoot_pos 3 a b c).ne'),
              Nat.factorization_pow] at this
          simpa using this
        omega
      rw [hfac_core]
      have hfac_cube := congrArg (fun n => n.factorization q) hcube_nat
      rw [Nat.factorization_mul (by positivity) (pow_ne_zero 3 hg_pos.ne'),
          Nat.factorization_mul (by positivity) habc_ne,
          Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hd_ne0),
          Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow] at hfac_cube
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfac_cube
      have h64 : (64 : ℕ).factorization q % 3 = 0 := by
        have h64_eq : (64 : ℕ) = 4 ^ 3 := by norm_num
        rw [h64_eq, Nat.factorization_pow]; simp
      have hd_lt3 : d.factorization q < 3 := hd_free q hqp
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ hqp, Nat.factorization_eq_zero_of_not_prime _ hqp]
  exact ⟨a, b, c, ha_pos, hb_pos, hcop, rfl, hcore_eq⟩

end CubicTwistBijection

/-! ## Section 2: 최첨예 지수-2 분모 지배 정리 & 무조건 비-비틀림 강성 -/

section CubicTwistDominationAndNonTorsion

/-- 핵심 보조정리 84.7 (단일 성분 $n \in \{a, b, c\}$에 대한 정확한 지수-2 분모 지배):
    $n, m \ge 1$, $\gcd(n, m) = 1$, $d w^3 = n m$ ($d$ 3제곱 무관)이면,
    $X = \pm 4 d w / n$에 대해 $n \text{ 홀수} \implies n^2 \le X.\mathrm{den}^3 \cdot \operatorname{rad}(n)^4$,
    일반 $n \implies n^2 \le 64 \cdot X.\mathrm{den}^3 \cdot \operatorname{rad}(n)^4$! -/
private lemma single_comp_sq_le_cubicX_den_cube_mul_rad_pow_four
    {n m d w : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (hcop : n.Coprime m) (hdecomp : d * w ^ 3 = n * m)
    (hd_free : ∀ q : ℕ, q.Prime → d.factorization q < 3)
    {s : ℤ} (hs : s = 4 ∨ s = -4) :
    let X : ℚ := (s : ℚ) * (d : ℚ) * (w : ℚ) / (n : ℚ)
    (n.Coprime 2 → n ^ 2 ≤ X.den ^ 3 * (rad n) ^ 4) ∧
    n ^ 2 ≤ 64 * X.den ^ 3 * (rad n) ^ 4 := by
  intro X
  have hn_ne : n ≠ 0 := by omega
  have hd_ne : d ≠ 0 := by omega
  have hw_ne : w ≠ 0 := by omega
  -- Cross-multiply `X.num / X.den = (s * d * w) / n` and take `natAbs`!
  have hcross_nat : X.num.natAbs * n = X.den * (4 * d * w) := by
    have hX_eq : (X.num : ℚ) / (X.den : ℚ) = (s : ℚ) * (d : ℚ) * (w : ℚ) / (n : ℚ) := Rat.num_div_den X
    have hXden_ne : (X.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr X.den_nz
    have hn_q_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn_ne
    have hcz : (X.num : ℚ) * (n : ℚ) = (X.den : ℚ) * ((s : ℚ) * (d : ℚ) * (w : ℚ)) := by
      field_simp [hXden_ne, hn_q_ne] at hX_eq
      linarith only [hX_eq]
    have hcz_int : X.num * (n : ℤ) = (X.den : ℤ) * (s * (d : ℤ) * (w : ℤ)) := by
      exact_mod_cast hcz
    have habs := congrArg Int.natAbs hcz_int
    have hs_abs : s.natAbs = 4 := by rcases hs with rfl | rfl <;> rfl
    simp only [Int.natAbs_mul, Int.natAbs_natCast, hs_abs] at habs
    exact habs
  have hnum_ne : X.num.natAbs ≠ 0 := by
    intro h0
    have : 0 = X.den * (4 * d * w) := by simpa [h0] using hcross_nat
    have hpos : 0 < X.den * (4 * d * w) := by have := X.pos; positivity
    omega
  -- At every prime `q ∣ n`: `v_q(d) = e % 3` and `v_q(w) = e / 3`, where `e = v_q(n)`.
  have hval_dw : ∀ q : ℕ, q.Prime → q ∣ n →
      d.factorization q = n.factorization q % 3 ∧
      w.factorization q = n.factorization q / 3 := by
    intro q hq hqn
    have hqm : ¬ q ∣ m := fun hm_d => hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqn hm_d)
    have hfac := congrArg (fun k => k.factorization q) hdecomp
    rw [Nat.factorization_mul hd_ne (pow_ne_zero 3 hw_ne),
        Nat.factorization_pow,
        Nat.factorization_mul hn_ne (by omega)] at hfac
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hqm, add_zero] at hfac
    have hd_lt : d.factorization q < 3 := hd_free q hq
    omega
  have h4_val : ∀ q : ℕ, q.Prime →
      (q ≠ 2 → (4 : ℕ).factorization q = 0) ∧ (q = 2 → (4 : ℕ).factorization q = 2) := by
    intro q hq
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hq4
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num] at hq4
      have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow hq4
      exact hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
    · rw [heq, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.factorization_pow]
      simp [Nat.prime_two.factorization_self]
  -- Core valuation inequality at every prime `q ∣ n` via `hcross_nat` + `X.reduced`!
  have hden_fac : ∀ q : ℕ, q.Prime → q ∣ n →
      (q ≠ 2 → 2 * (n.factorization q / 3) ≤ X.den.factorization q) ∧
      (q = 2 → 2 * (n.factorization q / 3) ≤ X.den.factorization q + 2) := by
    intro q hq hqn
    obtain ⟨hdq, hwq⟩ := hval_dw q hq hqn
    have hfac := congrArg (fun k => k.factorization q) hcross_nat
    rw [Nat.factorization_mul hnum_ne hn_ne,
        Nat.factorization_mul X.den_nz (by positivity),
        Nat.factorization_mul (by positivity) hw_ne,
        Nat.factorization_mul (by norm_num) hd_ne] at hfac
    simp only [Finsupp.coe_add, Pi.add_apply] at hfac
    have hnum_or_den : X.num.natAbs.factorization q = 0 ∨ X.den.factorization q = 0 := by
      by_cases hqd : q ∣ X.den
      · left
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hqn_abs
        exact hq.not_dvd_one (X.reduced ▸ Nat.dvd_gcd hqn_abs hqd)
      · right; exact Nat.factorization_eq_zero_of_not_dvd hqd
    have h40 := (h4_val q hq).1
    have h42 := (h4_val q hq).2
    constructor
    · intro hne
      have := h40 hne
      rcases hnum_or_den with h0 | h0 <;> omega
    · intro heq
      have := h42 heq
      rcases hnum_or_den with h0 | h0 <;> omega
  have hden_pos : 0 < X.den := X.pos
  have hdvd_odd : n.Coprime 2 → n ^ 2 ∣ X.den ^ 3 * (rad n) ^ 4 := by
    intro hodd
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hn_ne)
      (mul_ne_zero (pow_ne_zero 3 hden_pos.ne') (pow_ne_zero 4 (rad_pos n).ne'))]
    intro q
    by_cases hqn : q ∈ n.primeFactors
    · have hqp := Nat.prime_of_mem_primeFactors hqn
      have hqdvd := Nat.dvd_of_mem_primeFactors hqn
      have hqne2 : q ≠ 2 := by
        intro h2; subst h2
        exact hqp.not_dvd_one (hodd ▸ Nat.dvd_gcd hqdvd dvd_rfl)
      have hden_ge := (hden_fac q hqp hqdvd).1 hqne2
      have hrad_ge1 : 1 ≤ (rad n).factorization q :=
        hqp.factorization_pos_of_dvd (rad_pos n).ne' (Finset.dvd_prod_of_mem id hqn)
      rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero 3 hden_pos.ne')
          (pow_ne_zero 4 (rad_pos n).ne'), Nat.factorization_pow, Nat.factorization_pow]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    · have h0 : n.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hqn
      rw [Nat.factorization_pow]; simp [h0]
  have hdvd_all : n ^ 2 ∣ 64 * X.den ^ 3 * (rad n) ^ 4 := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hn_ne)
      (by have := rad_pos n; positivity)]
    intro q
    by_cases hqn : q ∈ n.primeFactors
    · have hqp := Nat.prime_of_mem_primeFactors hqn
      have hqdvd := Nat.dvd_of_mem_primeFactors hqn
      have hrad_ge1 : 1 ≤ (rad n).factorization q :=
        hqp.factorization_pos_of_dvd (rad_pos n).ne' (Finset.dvd_prod_of_mem id hqn)
      rw [Nat.factorization_pow,
          Nat.factorization_mul (by positivity) (pow_ne_zero 4 (rad_pos n).ne'),
          Nat.factorization_mul (by norm_num) (pow_ne_zero 3 hden_pos.ne'),
          Nat.factorization_pow, Nat.factorization_pow]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hq2 : q = 2
      · subst hq2
        have hden_ge := (hden_fac 2 hqp hqdvd).2 rfl
        have h64_2 : (64 : ℕ).factorization 2 = 6 := by
          rw [show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.factorization_pow]
          simp [Nat.prime_two.factorization_self]
        rw [h64_2]
        omega
      · have hden_ge := (hden_fac q hqp hqdvd).1 hq2
        omega
    · have h0 : n.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hqn
      rw [Nat.factorization_pow]; simp [h0]
  exact ⟨fun hodd => Nat.le_of_dvd (by have := rad_pos n; positivity) (hdvd_odd hodd),
         Nat.le_of_dvd (by have := rad_pos n; positivity) hdvd_all⟩

/-- 정리 84.8 (단일 3차 CM 곡선 $E^{(3)}(d_3)$의 최첨예 지수-2 `abc` 지배 정리):
    모든 서로소 $a + b = c$ ($a, b \ge 1$)에 대해 무조건:
    1. $c^2 \le 64 \cdot (X_c.\mathrm{den})^3 \cdot \operatorname{rad}(c)^4$ (즉 $c \le 8 \cdot (X_c.\mathrm{den})^{3/2} \cdot \operatorname{rad}(c)^2$),
    2. $(a b c)^2 \le 64 \cdot (X_a.\mathrm{den} \cdot X_b.\mathrm{den} \cdot X_c.\mathrm{den})^3 \cdot \operatorname{rad}(a b c)^4$
       (홀짝성으로 인수 64가 단 한 번만 등장!). -/
theorem abc_c_and_prod_le_cubicTwist_den_mul_rad_sq {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c) :
    c ^ 2 ≤ 64 * (cubicTwistXc a b c).den ^ 3 * (rad c) ^ 4 ∧
    (a * b * c) ^ 2 ≤ 64 * ((cubicTwistXa a b c).den * (cubicTwistXb a b c).den *
        (cubicTwistXc a b c).den) ^ 3 * (rad (a * b * c)) ^ 4 := by
  have hc : 1 ≤ c := by omega
  have hdecomp : kummerCore 3 a b c * kummerRoot 3 a b c ^ 3 = a * b * c := by
    simpa using kummerCore_mul_pow_eq 3 ha hb hc
  have hd_free : ∀ q : ℕ, q.Prime → (kummerCore 3 a b c).factorization q < 3 := fun q _ =>
    (kummerCore_pFree_and_le (p := 3) (by omega) ha hb hc).1 q
  have hcop_ac : a.Coprime c := habc ▸ Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc, add_comm]; exact Nat.coprime_self_add_right.mpr hcop.symm
  have hcop_a_bc : a.Coprime (b * c) := hcop.mul_right hcop_ac
  have hcop_b_ac : b.Coprime (a * c) := hcop.symm.mul_right hcop_bc
  have hcop_c_ab : c.Coprime (a * b) := hcop_ac.symm.mul_right hcop_bc.symm
  have hXa_eq : cubicTwistXa a b c =
      ((4 : ℤ) : ℚ) * (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) / (a : ℚ) := by
    unfold cubicTwistXa; norm_num
  have hXb_eq : cubicTwistXb a b c =
      ((4 : ℤ) : ℚ) * (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) / (b : ℚ) := by
    unfold cubicTwistXb; norm_num
  have hXc_eq : cubicTwistXc a b c =
      ((-4 : ℤ) : ℚ) * (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) / (c : ℚ) := by
    unfold cubicTwistXc; push_cast; ring
  have hbc1 : 1 ≤ b * c := Nat.mul_pos (by omega) (by omega)
  have hac1 : 1 ≤ a * c := Nat.mul_pos (by omega) (by omega)
  have hab1 : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
  have hA := single_comp_sq_le_cubicX_den_cube_mul_rad_pow_four ha hbc1
    (kummerCore_pos 3 a b c) (kummerRoot_pos 3 a b c) hcop_a_bc (by linarith only [hdecomp])
    hd_free (Or.inl rfl)
  have hB := single_comp_sq_le_cubicX_den_cube_mul_rad_pow_four hb hac1
    (kummerCore_pos 3 a b c) (kummerRoot_pos 3 a b c) hcop_b_ac (by linarith only [hdecomp])
    hd_free (Or.inl rfl)
  have hC := single_comp_sq_le_cubicX_den_cube_mul_rad_pow_four hc hab1
    (kummerCore_pos 3 a b c) (kummerRoot_pos 3 a b c) hcop_c_ab (by linarith only [hdecomp])
    hd_free (Or.inr rfl)
  rw [← hXa_eq] at hA; rw [← hXb_eq] at hB; rw [← hXc_eq] at hC
  refine ⟨hC.2, ?_⟩
  have hrad_mul : rad a * rad b * rad c = rad (a * b * c) := by
    rw [rad_mul_of_coprime hcop_c_ab.symm, rad_mul_of_coprime hcop]
  have hmul_id : ∀ (dA dB dC : ℕ),
      (dA ^ 3 * (rad a) ^ 4) * (dB ^ 3 * (rad b) ^ 4) * (dC ^ 3 * (rad c) ^ 4) =
      (dA * dB * dC) ^ 3 * (rad (a * b * c)) ^ 4 := by
    intro dA dB dC; rw [← hrad_mul]; ring
  by_cases ha_even : 2 ∣ a
  · have hb_odd : b.Coprime 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact fun hb2 => Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_even hb2)
    have hc_odd : c.Coprime 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact fun hc2 => Nat.prime_two.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd ha_even hc2)
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hA.2 (hB.1 hb_odd)) (hC.1 hc_odd)
    calc (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by ring
      _ ≤ (64 * (cubicTwistXa a b c).den ^ 3 * (rad a) ^ 4) *
            ((cubicTwistXb a b c).den ^ 3 * (rad b) ^ 4) *
            ((cubicTwistXc a b c).den ^ 3 * (rad c) ^ 4) := h1
      _ = 64 * ((cubicTwistXa a b c).den ^ 3 * (rad a) ^ 4 *
            ((cubicTwistXb a b c).den ^ 3 * (rad b) ^ 4) *
            ((cubicTwistXc a b c).den ^ 3 * (rad c) ^ 4)) := by ring
      _ = 64 * ((cubicTwistXa a b c).den * (cubicTwistXb a b c).den *
            (cubicTwistXc a b c).den) ^ 3 * (rad (a * b * c)) ^ 4 := by
          rw [hmul_id]; ring
  · have ha_odd : a.Coprime 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; exact ha_even
    by_cases hb_even : 2 ∣ b
    · have hc_odd : c.Coprime 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        exact fun hc2 => Nat.prime_two.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hb_even hc2)
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (hA.1 ha_odd) hB.2) (hC.1 hc_odd)
      calc (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by ring
        _ ≤ ((cubicTwistXa a b c).den ^ 3 * (rad a) ^ 4) *
              (64 * (cubicTwistXb a b c).den ^ 3 * (rad b) ^ 4) *
              ((cubicTwistXc a b c).den ^ 3 * (rad c) ^ 4) := h1
        _ = 64 * ((cubicTwistXa a b c).den ^ 3 * (rad a) ^ 4 *
              ((cubicTwistXb a b c).den ^ 3 * (rad b) ^ 4) *
              ((cubicTwistXc a b c).den ^ 3 * (rad c) ^ 4)) := by ring
        _ = 64 * ((cubicTwistXa a b c).den * (cubicTwistXb a b c).den *
              (cubicTwistXc a b c).den) ^ 3 * (rad (a * b * c)) ^ 4 := by
            rw [hmul_id]; ring
    · have hb_odd : b.Coprime 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; exact hb_even
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (hA.1 ha_odd) (hB.1 hb_odd)) hC.2
      calc (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 := by ring
        _ ≤ ((cubicTwistXa a b c).den ^ 3 * (rad a) ^ 4) *
              ((cubicTwistXb a b c).den ^ 3 * (rad b) ^ 4) *
              (64 * (cubicTwistXc a b c).den ^ 3 * (rad c) ^ 4) := h1
        _ = 64 * ((cubicTwistXa a b c).den ^ 3 * (rad a) ^ 4 *
              ((cubicTwistXb a b c).den ^ 3 * (rad b) ^ 4) *
              ((cubicTwistXc a b c).den ^ 3 * (rad c) ^ 4)) := by ring
        _ = 64 * ((cubicTwistXa a b c).den * (cubicTwistXb a b c).den *
              (cubicTwistXc a b c).den) ^ 3 * (rad (a * b * c)) ^ 4 := by
            rw [hmul_id]; ring

/-- 정리 84.9 (무조건 비-비틀림 강성 — $P_c \notin E^{(3)}(d_3)[6]$):
    $(a, b, c) \ne (1, 1, 2)$인 모든 서로소 `abc` 세 쌍 ($a, b \ge 1$)에 대해,
    $P_c \in E^{(3)}(d_3)(\mathbb{Q})$는 정확히
    $X(P_c) < 0$ (위수 3 불가), $Y(P_c) \ne 0$ (위수 2 불가),
    그리고 $2 P_c$의 $X$-좌표 $X(2 P_c) = \frac{X_c (X_c^3 - 128 d_3^2)}{4 Y_c^2} > 0$ (위수 6 불가!)를 만족한다! -/
theorem abc_cubicTwist_point_not_torsion_order_1_2_3_6 {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hne : ¬ (a = 1 ∧ b = 1)) :
    let d := kummerCore 3 a b c
    let x := cubicTwistXc a b c
    let y := cubicTwistYc a b c
    x < 0 ∧ y ≠ 0 ∧ 0 < x * (x ^ 3 - 128 * (d : ℚ) ^ 2) / (4 * y ^ 2) := by
  have hc : 1 ≤ c := by omega
  have hd_pos : (0 : ℚ) < (kummerCore 3 a b c : ℚ) := by exact_mod_cast kummerCore_pos 3 a b c
  have hw_pos : (0 : ℚ) < (kummerRoot 3 a b c : ℚ) := by exact_mod_cast kummerRoot_pos 3 a b c
  have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hx_neg : cubicTwistXc a b c < 0 := by
    unfold cubicTwistXc
    exact div_neg_of_neg_of_pos (by nlinarith [hd_pos, hw_pos]) hc_pos
  have hab_ne : a ≠ b := by
    intro heq; subst heq
    have h1 : a = 1 := by simpa using hcop
    exact hne ⟨h1, h1⟩
  have hy_ne : cubicTwistYc a b c ≠ 0 := by
    unfold cubicTwistYc
    have hdiff : (a : ℚ) - (b : ℚ) ≠ 0 := by
      intro h0
      have : (a : ℚ) = (b : ℚ) := sub_eq_zero.mp h0
      exact hab_ne (by exact_mod_cast this)
    exact div_ne_zero (mul_ne_zero (by positivity) hdiff) hc_pos.ne'
  have hx3_neg : (cubicTwistXc a b c) ^ 3 < 0 := by
    have hsq : 0 < (cubicTwistXc a b c) ^ 2 := sq_pos_of_neg hx_neg
    nlinarith only [hx_neg, hsq]
  have hfac_neg : (cubicTwistXc a b c) ^ 3 - 128 * (kummerCore 3 a b c : ℚ) ^ 2 < 0 := by
    have : (0 : ℚ) < 128 * (kummerCore 3 a b c : ℚ) ^ 2 := by positivity
    linarith only [hx3_neg, this]
  have hnum_pos : 0 < cubicTwistXc a b c *
      ((cubicTwistXc a b c) ^ 3 - 128 * (kummerCore 3 a b c : ℚ) ^ 2) :=
    mul_pos_of_neg_of_neg hx_neg hfac_neg
  have hden_pos : 0 < 4 * (cubicTwistYc a b c) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hy_ne)
  exact ⟨hx_neg, hy_ne, div_pos hnum_pos hden_pos⟩

end CubicTwistDominationAndNonTorsion

/-! ## Section 3: 4차 $j = 1728$ CM 타원곡선 $E^{(4)}(-d_4') : Y^2 = X^3 + 4 d_4' X$ · 예외 없는 지수-3 지배 · 쌍대 2-동종사상 원상 -/

section QuarticCMCurveAndTwoIsogeny

/-- 음부호 4차 $j = 1728$ CM 타원곡선 $E^{(4)}(-d_4') : Y^2 = X^3 + 4 d_4' X$ 위의 유리점 좌표. -/
def quarticCMX (a b c : ℕ) : ℚ := (a : ℚ) ^ 2 / (kummerRoot 4 b c a : ℚ) ^ 2
def quarticCMY (a b c : ℕ) : ℚ := ((c : ℚ) + (b : ℚ)) * (a : ℚ) ^ 2 / (kummerRoot 4 b c a : ℚ) ^ 3

/-- 쌍대 2-동종 곡선 $\widehat{E}^{(4)}(-d_4') : Y_0^2 = X_0^3 - 16 d_4' X_0$ 위의 명시적 원상 $Q_{a,b}$. -/
def quarticDualX (a b c : ℕ) : ℚ := 4 * (a : ℚ) * (c : ℚ) / (kummerRoot 4 b c a : ℚ) ^ 2
def quarticDualY (a b c : ℕ) : ℚ := 8 * (a : ℚ) ^ 2 * (c : ℚ) / (kummerRoot 4 b c a : ℚ) ^ 3

/-- 정리 84.10 (4차 $j = 1728$ CM 곡선 매립 및 쌍대 2-동종사상 원상 정리):
    모든 $a, b \ge 1, a + b = c$에 대해:
    1. $P^{(4)} = (X_4, Y_4)$는 $E^{(4)}(-d_4') : Y^2 = X^3 + 4 d_4' X$ 위에 놓이고,
    2. $Q_{a,b} = (X_0, Y_0)$는 쌍대 곡선 $\widehat{E}^{(4)}(-d_4') : Y_0^2 = X_0^3 - 16 d_4' X_0$ 위에 놓이며,
    3. 쌍대 2-동종사상 $\widehat{\phi}(X_0, Y_0) = \left(\frac{Y_0^2}{4 X_0^2}, \frac{Y_0(X_0^2 + 16 d_4')}{8 X_0^2}\right)$는
       정확히 $\widehat{\phi}(Q_{a,b}) = P^{(4)}$를 만족한다! -/
theorem abc_gives_quartic_cm_point_and_dual_2isogeny {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    let d4 := kummerCore 4 b c a
    (quarticCMY a b c) ^ 2 = (quarticCMX a b c) ^ 3 + 4 * (d4 : ℚ) * quarticCMX a b c ∧
    (quarticDualY a b c) ^ 2 = (quarticDualX a b c) ^ 3 - 16 * (d4 : ℚ) * quarticDualX a b c ∧
    (quarticDualY a b c) ^ 2 / (4 * (quarticDualX a b c) ^ 2) = quarticCMX a b c ∧
    quarticDualY a b c * ((quarticDualX a b c) ^ 2 + 16 * (d4 : ℚ)) /
      (8 * (quarticDualX a b c) ^ 2) = quarticCMY a b c := by
  have hc : 1 ≤ c := by omega
  have ha_ne : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hw_ne : (kummerRoot 4 b c a : ℚ) ≠ 0 := by exact_mod_cast (kummerRoot_pos 4 b c a).ne'
  have hdecomp : (kummerCore 4 b c a : ℚ) * (kummerRoot 4 b c a : ℚ) ^ 4 =
      (b : ℚ) * (c : ℚ) * (a : ℚ) ^ 2 := by
    exact_mod_cast kummerCore_mul_pow_eq 4 hb hc ha
  have habc_q : (c : ℚ) = (a : ℚ) + (b : ℚ) := by exact_mod_cast habc.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold quarticCMX quarticCMY
    field_simp [hw_ne]
    rw [show (kummerRoot 4 b c a : ℚ) ^ 4 * 4 * (kummerCore 4 b c a : ℚ) =
      4 * ((kummerCore 4 b c a : ℚ) * (kummerRoot 4 b c a : ℚ) ^ 4) by ring, hdecomp, habc_q]
    ring
  · unfold quarticDualX quarticDualY
    field_simp [hw_ne]
    rw [show (kummerRoot 4 b c a : ℚ) ^ 4 * 16 * (kummerCore 4 b c a : ℚ) =
      16 * ((kummerCore 4 b c a : ℚ) * (kummerRoot 4 b c a : ℚ) ^ 4) by ring, hdecomp, habc_q]
    ring
  · unfold quarticDualX quarticDualY quarticCMX
    field_simp [ha_ne, hc_ne, hw_ne]
    ring
  · unfold quarticDualX quarticDualY quarticCMY
    field_simp [ha_ne, hc_ne, hw_ne]
    rw [show (kummerRoot 4 b c a : ℚ) ^ 4 * 16 * (kummerCore 4 b c a : ℚ) =
      16 * ((kummerCore 4 b c a : ℚ) * (kummerRoot 4 b c a : ℚ) ^ 4) by ring, hdecomp, habc_q]
    ring

/-- 정리 84.11 (4차 $j = 1728$ CM 곡선의 예외 없는 지수-3 지배 정리):
    모든 서로소 $a + b = c$ ($a, b \ge 1$)에 대해, **$\ell = 2$를 포함한 예외 소수 0개로 무조건**
    $$b \cdot c \;\le\; (X_4.\mathrm{den})^2 \cdot \operatorname{rad}(b c)^3!!$$ -/
theorem abc_bc_le_quartic_X_den_sq_mul_rad_cube {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c) :
    b * c ≤ (quarticCMX a b c).den ^ 2 * (rad (b * c)) ^ 3 := by
  have hc : 1 ≤ c := by omega
  have hcop_ac : a.Coprime c := habc ▸ Nat.coprime_self_add_right.mpr hcop
  have hcop_bc_a : (b * c).Coprime a := hcop.symm.mul_left hcop_ac.symm
  set w : ℕ := kummerRoot 4 b c a
  set X : ℚ := quarticCMX a b c
  have hw_pos : 0 < w := kummerRoot_pos 4 b c a
  have hbc_ne : b * c ≠ 0 := by positivity
  -- Cross-multiply `X.num.natAbs * w^2 = X.den * a^2` via `Rat.num_div_den X`!
  have hcross_nat : X.num.natAbs * w ^ 2 = X.den * a ^ 2 := by
    have hX_eq : (X.num : ℚ) / (X.den : ℚ) = (a : ℚ) ^ 2 / (w : ℚ) ^ 2 := Rat.num_div_den X
    have hXden_ne : (X.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr X.den_nz
    have hw_ne : (w : ℚ) ≠ 0 := by exact_mod_cast hw_pos.ne'
    have hcz : (X.num : ℚ) * (w : ℚ) ^ 2 = (X.den : ℚ) * (a : ℚ) ^ 2 := by
      field_simp [hXden_ne, hw_ne] at hX_eq; exact hX_eq
    have hcz_int : X.num * ((w ^ 2 : ℕ) : ℤ) = (X.den : ℤ) * ((a ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hcz
    have habs := congrArg Int.natAbs hcz_int
    simpa [Int.natAbs_mul] using habs
  have hdvd : b * c ∣ X.den ^ 2 * (rad (b * c)) ^ 3 := by
    rw [← Nat.factorization_le_iff_dvd hbc_ne
      (mul_ne_zero (pow_ne_zero 2 X.pos.ne') (pow_ne_zero 3 (rad_pos (b * c)).ne'))]
    intro q
    by_cases hq_mem : q ∈ (b * c).primeFactors
    · have hqp := Nat.prime_of_mem_primeFactors hq_mem
      have hqdvd := Nat.dvd_of_mem_primeFactors hq_mem
      have hqa : ¬ q ∣ a := fun hda => hqp.not_dvd_one (hcop_bc_a ▸ Nat.dvd_gcd hqdvd hda)
      have hdecomp := kummerCore_mul_pow_eq 4 hb hc ha
      have hd_lt4 : (kummerCore 4 b c a).factorization q < 4 :=
        (kummerCore_pFree_and_le (p := 4) (by omega) hb hc ha).1 q
      have hfac := congrArg (fun k => k.factorization q) hdecomp
      rw [Nat.factorization_mul (kummerCore_pos 4 b c a).ne' (pow_ne_zero 4 hw_pos.ne'),
          Nat.factorization_pow,
          Nat.factorization_mul hbc_ne (pow_ne_zero 2 (by omega)),
          Nat.factorization_pow] at hfac
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hqa, mul_zero, add_zero] at hfac
      have hw_val : w.factorization q = (b * c).factorization q / 4 := by omega
      -- From `hcross_nat` and `¬ q ∣ a`: `q^(2 * w.factorization q) ∣ X.den`!
      have hdvd_prod : q ^ (2 * w.factorization q) ∣ X.den * a ^ 2 := by
        rw [← hcross_nat]
        have h1 : q ^ w.factorization q ∣ w := Nat.ordProj_dvd w q
        have h2 : q ^ (2 * w.factorization q) ∣ w ^ 2 := by
          rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h1 2
        exact dvd_mul_of_dvd_right h2 _
      have hcop_a2 : Nat.Coprime (q ^ (2 * w.factorization q)) (a ^ 2) :=
        ((hqp.coprime_iff_not_dvd.mpr hqa).pow_left _).pow_right 2
      have hdvd_Xden : q ^ (2 * w.factorization q) ∣ X.den :=
        hcop_a2.dvd_of_dvd_mul_right hdvd_prod
      have hX_val : 2 * ((b * c).factorization q / 4) ≤ X.den.factorization q := by
        have := (hqp.pow_dvd_iff_le_factorization X.den_nz).mp hdvd_Xden
        rwa [hw_val] at this
      have hrad_ge1 : 1 ≤ (rad (b * c)).factorization q :=
        hqp.factorization_pos_of_dvd (rad_pos (b * c)).ne' (Finset.dvd_prod_of_mem id hq_mem)
      rw [Nat.factorization_mul (pow_ne_zero 2 X.pos.ne') (pow_ne_zero 3 (rad_pos (b * c)).ne'),
          Nat.factorization_pow, Nat.factorization_pow]
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    · have h0 : (b * c).factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hq_mem
      simp [h0]
  exact Nat.le_of_dvd (mul_pos (pow_pos X.pos 2) (pow_pos (rad_pos (b * c)) 3)) hdvd

end QuarticCMCurveAndTwoIsogeny

/-! ## Section 4: 핵심 영역 A $\leftrightarrow$ B 가교 — CM 초타원 유리점의 Frey–Ribet $p$-가분성 및 Serre 준위 강하 -/

section FreySerreLevelBridge

/-- 홀수 $p$에 대한 Frey 곡선 $\bar{\rho}_{E_{a,b}, p}$의 정확한 홀수 Serre 분기 근기:
    $a b c$의 홀수 소인수 중 $p \nmid v_\ell(a b c)$인 소수들의 곱! -/
def freyOddSerreRad (p a b c : ℕ) : ℕ :=
  ∏ q ∈ (a * b * c).primeFactors.filter (fun q => q ≠ 2 ∧ ¬ p ∣ (a * b * c).factorization q), q

/-- 정리 84.12 (핵심 영역 A $\leftrightarrow$ B 가교 — CM 초타원 유리점의 정확한 Frey–Ribet $p$-가분성 & Serre 준위 강하):
    임의의 홀수 $p \ge 3$ ($\gcd(p, 2) = 1$), 임의의 $d \ge 1$, 및
    $C_{p, d}(\mathbb{Q})$ 위의 임의의 유리점 $(u, t)$ ($t > 0$, $u^2 + 4 d t^p = 1$)는
    서로소 $a + b = c$ ($a, b \ge 1$, $u.\mathrm{den} \le c$)를 재구성하며:
    1. **$d$를 나누지 않는 모든 소수 $\ell$**에 대해 $p \mid v_\ell(a b c)$,
    2. **$2 d$를 나누지 않는 모든 소수 $\ell$**에 대해 Frey 곡선 판별식 $\Delta(E_{a,b}) = 16 (a b c)^2$의 지수가
       $p \mid v_\ell(|\Delta(E_{a,b})|)$를 만족하며,
    3. 따라서 Frey 곡선의 홀수 Serre 분기 근기가 정확히
       $$\operatorname{freyOddSerreRad}(p, a, b, c) \;\mid\; \operatorname{rad}(d)$$
       를 만족한다! -/
theorem cmTwist_point_reconstructs_serre_level_lowered_abc {p d : ℕ}
    (hp_ge : 3 ≤ p) (hp_odd : p.Coprime 2) (hd : 1 ≤ d)
    {u t : ℚ} (ht : 0 < t) (heq : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a.Coprime b ∧ a + b = c ∧
      u.den ≤ c ∧
      (∀ q : ℕ, q.Prime → ¬ q ∣ d → p ∣ (a * b * c).factorization q) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ d → p ∣ (freyCurve a b).Δ.natAbs.factorization q) ∧
      freyOddSerreRad p a b c ∣ rad d := by
  obtain ⟨hA_lt_B, hX_pos, hdioph, _, _, _, _⟩ :=
    cmTwist_rational_point_divisibility_law (by omega : 1 ≤ p) hd ht heq
  set A : ℤ := u.num
  set B : ℕ := u.den
  set X : ℕ := t.num.natAbs
  set Y : ℕ := t.den
  have hB_pos : 0 < B := u.pos
  have hY_pos : 0 < Y := t.pos
  have hX_ne : X ≠ 0 := by omega
  have hd_ne : d ≠ 0 := by omega
  set s₁ : ℕ := B + A.natAbs
  set s₂ : ℕ := B - A.natAbs
  have hs₁_pos : 1 ≤ s₁ := by omega
  have hs₂_pos : 1 ≤ s₂ := by omega
  set g : ℕ := Nat.gcd s₁ s₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd2 : g ∣ 2 := by
    have hsum : g ∣ s₁ + s₂ := dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2B : s₁ + s₂ = 2 * B := by omega
    rw [h2B] at hsum
    have hdiff : g ∣ s₁ - s₂ := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2A : s₁ - s₂ = 2 * A.natAbs := by omega
    rw [h2A] at hdiff
    have hgcd := Nat.dvd_gcd hdiff hsum
    rw [Nat.gcd_mul_left, u.reduced.gcd_eq_one, mul_one] at hgcd
    exact hgcd
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
  let a : ℕ := s₁ / g
  let b : ℕ := s₂ / g
  let c : ℕ := a + b
  have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hg_pos
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
  have hc_pos : 1 ≤ c := by omega
  have hcop_ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hga : g * a = s₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = s₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgc : g * c = 2 * B := by dsimp only [c]; linarith only [hga, hgb, show s₁ + s₂ = 2 * B by omega]
  have hB_le_c : B ≤ c := by nlinarith only [hgc, hg_le2]
  -- Exact Diophantine cancellation: `a * b * Y^p = d * X^p * c^2`!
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
    have hg2_pos : 0 < g ^ 2 := pow_pos hg_pos 2
    apply Nat.eq_of_mul_eq_mul_left hg2_pos
    calc g ^ 2 * (a * b * Y ^ p) = (g ^ 2 * (a * b)) * Y ^ p := by ring
      _ = (B ^ 2 - A.natAbs ^ 2) * Y ^ p := by rw [hprod_ab]
      _ = 4 * d * X ^ p * B ^ 2 := hdioph.symm
      _ = d * X ^ p * (4 * B ^ 2) := by ring
      _ = d * X ^ p * (g ^ 2 * c ^ 2) := by rw [← h4B2]
      _ = g ^ 2 * (d * X ^ p * c ^ 2) := by ring
  have hcop_ac : a.Coprime c := Nat.coprime_self_add_right.mpr hcop_ab
  have hcop_bc : b.Coprime c := by dsimp only [c]; rw [add_comm]; exact Nat.coprime_self_add_right.mpr hcop_ab.symm
  have hcop_ab_c : (a * b).Coprime c := hcop_ac.mul_left hcop_bc
  -- Proof of (1): for every prime `q ∤ d`, `p ∣ (a * b * c).factorization q`!
  have hp_dvd_abc : ∀ q : ℕ, q.Prime → ¬ q ∣ d → p ∣ (a * b * c).factorization q := by
    intro q hqp hqd
    have hfac := congrArg (fun n => n.factorization q) hmaster
    have hab_ne : a * b ≠ 0 := by positivity
    have hdXp_ne : d * X ^ p ≠ 0 := mul_ne_zero hd_ne (pow_ne_zero p hX_ne)
    rw [Nat.factorization_mul hab_ne (pow_ne_zero p hY_pos.ne'),
        Nat.factorization_pow,
        Nat.factorization_mul hdXp_ne (pow_ne_zero 2 (by omega)),
        Nat.factorization_mul hd_ne (pow_ne_zero p hX_ne),
        Nat.factorization_pow, Nat.factorization_pow] at hfac
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hqd, zero_add] at hfac
    rw [Nat.factorization_mul hab_ne (by omega)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    by_cases hqc : q ∣ c
    · have hqab : ¬ q ∣ a * b := fun h => hqp.not_dvd_one (hcop_ab_c ▸ Nat.dvd_gcd h hqc)
      have hab0 : (a * b).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqab
      rw [hab0, zero_add] at hfac ⊢
      have h2c_dvd : p ∣ 2 * c.factorization q := by
        have hle : p * X.factorization q ≤ p * Y.factorization q := by omega
        have hsub : 2 * c.factorization q = p * (Y.factorization q - X.factorization q) := by
          zify [Nat.le_of_mul_le_mul_left hle (by omega : 0 < p)]
          linarith only [hfac]
        exact ⟨Y.factorization q - X.factorization q, hsub⟩
      exact hp_odd.dvd_of_dvd_mul_left h2c_dvd
    · have hc0 : c.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqc
      rw [hc0, mul_zero, add_zero] at hfac
      rw [hc0, add_zero]
      have hle : p * Y.factorization q ≤ p * X.factorization q := by omega
      have hsub : (a * b).factorization q = p * (X.factorization q - Y.factorization q) := by
        zify [Nat.le_of_mul_le_mul_left hle (by omega : 0 < p)]
        linarith only [hfac]
      exact ⟨X.factorization q - Y.factorization q, hsub⟩
  -- Proof of (2): for every odd prime `q ∤ d`, `p ∣ (freyCurve a b).Δ.natAbs.factorization q`!
  have hp_dvd_Δ : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ d →
      p ∣ (freyCurve a b).Δ.natAbs.factorization q := by
    intro q hqp hq2 hqd
    have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
      rw [freyCurve_Δ (rfl : a + b = c)]
      rw [show (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ)
        by push_cast; ring, Int.natAbs_natCast]
    rw [hΔ_eq, Nat.factorization_mul (by norm_num) (pow_ne_zero 2 (by positivity)),
        Nat.factorization_pow]
    have h16_0 : (16 : ℕ).factorization q = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hq16
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num] at hq16
      have hq2' : q ∣ 2 := hqp.dvd_of_dvd_pow hq16
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hq2')
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h16_0, zero_add]
    exact dvd_mul_of_dvd_right (hp_dvd_abc q hqp hqd) 2
  -- Proof of (3): `freyOddSerreRad p a b c ∣ rad d`!
  have hserre_dvd : freyOddSerreRad p a b c ∣ rad d := by
    unfold freyOddSerreRad rad
    apply Finset.prod_dvd_prod_of_subset
    intro q hq
    rw [Finset.mem_filter] at hq
    have hqp := Nat.prime_of_mem_primeFactors hq.1
    have hqd : q ∣ d := by
      by_contra hnd
      exact hq.2.2 (hp_dvd_abc q hqp hnd)
    exact Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩
  exact ⟨a, b, c, ha_pos, hb_pos, hcop_ab, rfl, hB_le_c, hp_dvd_abc, hp_dvd_Δ, hserre_dvd⟩

/-- 따름정리 84.13 (Serre 준위 강하에 의한 CM 초타원 유리점 소멸 원리 — Fermat/Kraus–Ribet의 일반화):
    고정된 홀수 $p \ge 3$과 $d \ge 1$에서, 홀수 Serre 분기 근기가 $\operatorname{rad}(d)$를 나누는
    서로소 `abc` 세 쌍이 존재하지 않으면 (예: $d = 1$일 때 $\operatorname{freyOddSerreRad} = 1$,
    즉 페르마의 마지막 정리!), $C_{p, d}(\mathbb{Q})$에는 비자명 유리점($t > 0$)이 단 하나도 존재하지 않는다! -/
theorem serre_level_lowering_kills_cmTwist {p d : ℕ}
    (hp_ge : 3 ≤ p) (hp_odd : p.Coprime 2) (hd : 1 ≤ d)
    (hno_abc : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      freyOddSerreRad p a b c ∣ rad d → False) :
    ∀ u t : ℚ, 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 → False := by
  intro u t ht heq
  obtain ⟨a, b, c, ha, hb, hcop, habc, _, _, _, hserre⟩ :=
    cmTwist_point_reconstructs_serre_level_lowered_abc hp_ge hp_odd hd ht heq
  exact hno_abc a b c ha hb hcop habc hserre

end FreySerreLevelBridge

end AbcResearch
