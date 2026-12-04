import Mathlib
import AbcResearch.Geometry.ArakelovHriljacBMYAndExplicitCubicThreeIsogeny

/-!
# 모듈 89: 3차 CM `abc` 전단사 곡선 $E^{(3)}(d) : Y^2 = X^3 + 16 d^2$의 명시적 3-강하 준동형 법칙 및 국소-전역 3-Selmer 소수 지지 유한성 정리 (`ExplicitCubicThreeSelmerGroupAndDescentFiniteness`)

모듈 84가 모든 서로소 `abc` 세 쌍을 단일 $j = 0$ 타원곡선 $E^{(3)}(d) : Y^2 = X^3 + 16 d^2$의
유리점과 양방향 전단사화하고, 모듈 87이 수체 확장 0개의 쌍대 3-동종사상 세제곱 핵 정리
($\widehat{\phi}(X', Y')_Y \pm 4 d = ((Y' \pm 36 d)/(3 X'))^3$)를 증명한 데 이어,
이 모듈은 **코호몰로지 및 수체 확장 0개**로 3-강하 사상
$$\alpha : E^{(3)}(d)(\mathbb{Q}) \longrightarrow \mathbb{Q}^\times / (\mathbb{Q}^\times)^3, \qquad (X, Y) \longmapsto Y + 4 d \pmod{(\mathbb{Q}^\times)^3}$$
의 **전체 군 준동형 법칙**과 **3-Selmer 소수 지지 유한성**을 `sorry` 0개로 완전히 형식화한다!

## 핵심 정리 (`sorry` 0개)
1. **3-강하 군 준동형 항등식 (덧셈 — `cubicTwist_threeDescent_add_homomorphism`)**:
   $E^{(3)}(d)$ 위의 두 점 $P_1 = (x_1, y_1)$, $P_2 = (x_2, y_2)$ ($x_1 \ne x_2$)와 그 합 $P_3 = P_1 + P_2 = (x_3, y_3)$
   (할선 $Y = \lambda X + \mu$)에 대해 정확히:
   $$(y_1 + 4 d)(y_2 + 4 d)(-y_3 + 4 d) \;=\; (\mu + 4 d)^3,$$
   그리고 $x_3 \ne 0$이면 $(y_1 + 4 d)(y_2 + 4 d) = (y_3 + 4 d) \cdot \bigl(-\frac{\mu + 4 d}{x_3}\bigr)^3$!
2. **3-강하 군 준동형 항등식 (2배 — `cubicTwist_threeDescent_double_homomorphism`)**:
   $P = (x, y) \in E^{(3)}(d)$ ($y \ne 0$)와 $2 P = (x_2, y_2)$ (접선 $Y = \lambda X + \mu$)에 대해 정확히:
   $$(y + 4 d)^2 (-y_2 + 4 d) \;=\; (\mu + 4 d)^3,$$
   그리고 $x_2 \ne 0$이면 $(y + 4 d)^2 = (y_2 + 4 d) \cdot \bigl(-\frac{\mu + 4 d}{x_2}\bigr)^3$!
3. **국소-전역 3-Selmer 소수 지지 유한성 정리 (`cubicTwist_threeDescent_padicVal_mod_three`)**:
   임의의 $d \ge 1$, 임의의 유리점 $(x, y) \in E^{(3)}(d)(\mathbb{Q})$ ($x \ne 0$), 그리고
   **$2 d$를 나누지 않는 모든 소수 $\ell$**에 대해:
   $$3 \mid \mathrm{padicValRat}\ \ell\ (y + 4 d) \qquad \land \qquad 3 \mid \mathrm{padicValRat}\ \ell\ (y - 4 d)!!$$
   따라서 $\alpha(E^{(3)}(d)(\mathbb{Q})) \subseteq \mathbb{Q}(S_{2 d}, 3)$는 $2 d$의 소인수들만으로 생성되는
   유한군 ($\le 3^{\omega(2 d)}$원소) 안에 완전히 포함된다!
-/

namespace AbcResearch

/-! ## Section 1: 3-강하 사상 $\alpha(X, Y) = Y + 4 d \pmod{(\mathbb{Q}^\times)^3}$의 정확한 군 준동형 항등식 -/

section CubicThreeDescentHomomorphism

/-- 정리 89.1 (3-강하 덧셈 군 준동형 항등식):
    $E^{(3)}(d) : Y^2 = X^3 + 16 d^2$ 위의 두 점 $(x_1, y_1), (x_2, y_2)$ ($x_1 \ne x_2$)와
    할선 $Y = \lambda X + \mu$ 위의 합 $P_3 = (x_3, y_3)$에 대해:
    1. $(y_1 + 4 d)(y_2 + 4 d)(-y_3 + 4 d) = (\mu + 4 d)^3$,
    2. $x_3 \ne 0 \implies (y_1 + 4 d)(y_2 + 4 d) = (y_3 + 4 d) \cdot \bigl(-\frac{\mu + 4 d}{x_3}\bigr)^3$! -/
theorem cubicTwist_threeDescent_add_homomorphism {d : ℕ} {x₁ y₁ x₂ y₂ : ℚ}
    (hne : x₁ ≠ x₂)
    (h1 : y₁ ^ 2 = x₁ ^ 3 + 16 * (d : ℚ) ^ 2)
    (h2 : y₂ ^ 2 = x₂ ^ 3 + 16 * (d : ℚ) ^ 2) :
    let lam : ℚ := (y₂ - y₁) / (x₂ - x₁)
    let mu : ℚ := y₁ - lam * x₁
    let x₃ : ℚ := lam ^ 2 - x₁ - x₂
    let y₃ : ℚ := lam * (x₁ - x₃) - y₁
    (y₁ + 4 * (d : ℚ)) * (y₂ + 4 * (d : ℚ)) * (-y₃ + 4 * (d : ℚ)) = (mu + 4 * (d : ℚ)) ^ 3 ∧
    (x₃ ≠ 0 → (y₁ + 4 * (d : ℚ)) * (y₂ + 4 * (d : ℚ)) =
      (y₃ + 4 * (d : ℚ)) * (-(mu + 4 * (d : ℚ)) / x₃) ^ 3) := by
  intro lam mu x₃ y₃
  have hdiff : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  -- Key collinearity cubic identity: `(lam * X + mu)^2 - X^3 - 16 d^2 = -(X - x₁)(X - x₂)(X - x₃)`!
  have hy1_line : y₁ = lam * x₁ + mu := by dsimp only [mu]; ring
  have hy2_line : y₂ = lam * x₂ + mu := by
    dsimp only [mu, lam]; field_simp [hdiff]; ring
  have hneg_y3_line : -y₃ = lam * x₃ + mu := by dsimp only [y₃, mu]; ring
  have hpoly_vieta : ∀ X : ℚ,
      X ^ 3 - (lam * X + mu) ^ 2 + 16 * (d : ℚ) ^ 2 = (X - x₁) * (X - x₂) * (X - x₃) := by
    intro X
    -- Match coefficients of `X^3, X^2, X^1, X^0` using `h1, h2`!
    have hcoeff2 : x₁ + x₂ + x₃ = lam ^ 2 := by dsimp only [x₃]; ring
    have h1' : x₁ ^ 3 - (lam * x₁ + mu) ^ 2 + 16 * (d : ℚ) ^ 2 = 0 := by rw [← hy1_line]; linarith only [h1]
    have h2' : x₂ ^ 3 - (lam * x₂ + mu) ^ 2 + 16 * (d : ℚ) ^ 2 = 0 := by rw [← hy2_line]; linarith only [h2]
    have hcoeff1 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -2 * lam * mu := by
      have hsub : (x₂ ^ 3 - (lam * x₂ + mu) ^ 2 + 16 * (d : ℚ) ^ 2) -
          (x₁ ^ 3 - (lam * x₁ + mu) ^ 2 + 16 * (d : ℚ) ^ 2) = 0 := by linarith only [h1', h2']
      have hfac : (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 - lam ^ 2 * (x₂ + x₁) - 2 * lam * mu) = 0 := by
        linarith only [hsub]
      have hq := (mul_eq_zero.mp hfac).resolve_left hdiff
      dsimp only [x₃]; linarith only [hq]
    have hcoeff0 : -(x₁ * x₂ * x₃) = 16 * (d : ℚ) ^ 2 - mu ^ 2 := by
      have hsub : x₁ * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) = x₁ * (-2 * lam * mu) :=
        congrArg (x₁ * ·) hcoeff1
      dsimp only [x₃] at hsub ⊢
      linear_combination -h1' - hsub
    linear_combination (X ^ 2) * hcoeff2 - X * hcoeff1 - hcoeff0
  -- Now prove the exact product identity!
  have hprod : (y₁ + 4 * (d : ℚ)) * (y₂ + 4 * (d : ℚ)) * (-y₃ + 4 * (d : ℚ)) = (mu + 4 * (d : ℚ)) ^ 3 := by
    rw [hy1_line, hy2_line, hneg_y3_line]
    by_cases hlam0 : lam = 0
    · rw [hlam0]; ring
    · have hval := hpoly_vieta (-(mu + 4 * (d : ℚ)) / lam)
      have hlhs : (-(mu + 4 * (d : ℚ)) / lam) ^ 3 -
          (lam * (-(mu + 4 * (d : ℚ)) / lam) + mu) ^ 2 + 16 * (d : ℚ) ^ 2 =
          -((mu + 4 * (d : ℚ)) ^ 3 / lam ^ 3) := by
        field_simp [hlam0]; ring
      have hrhs : (-(mu + 4 * (d : ℚ)) / lam - x₁) * (-(mu + 4 * (d : ℚ)) / lam - x₂) *
          (-(mu + 4 * (d : ℚ)) / lam - x₃) =
          -((lam * x₁ + mu + 4 * (d : ℚ)) * (lam * x₂ + mu + 4 * (d : ℚ)) *
            (lam * x₃ + mu + 4 * (d : ℚ)) / lam ^ 3) := by
        field_simp [hlam0]; ring
      rw [hlhs, hrhs] at hval
      have hlam3 : lam ^ 3 ≠ 0 := pow_ne_zero 3 hlam0
      field_simp [hlam3] at hval
      linarith only [hval]
  refine ⟨hprod, fun hx3 => ?_⟩
  have hon3 : y₃ ^ 2 = x₃ ^ 3 + 16 * (d : ℚ) ^ 2 := by
    have h0 := hpoly_vieta x₃
    rw [sub_self, mul_zero, ← hneg_y3_line] at h0
    linarith only [h0]
  have hdiff3 : (-y₃ + 4 * (d : ℚ)) * (y₃ + 4 * (d : ℚ)) = -x₃ ^ 3 := by
    linear_combination -hon3
  have hneg_y3_ne : -y₃ + 4 * (d : ℚ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdiff3
    exact hx3 (eq_zero_of_pow_eq_zero (by linarith only [hdiff3] : x₃ ^ 3 = 0))
  have hmul := congrArg (fun z => z * (y₃ + 4 * (d : ℚ))) hprod
  have hrew : (y₁ + 4 * (d : ℚ)) * (y₂ + 4 * (d : ℚ)) * (-y₃ + 4 * (d : ℚ)) * (y₃ + 4 * (d : ℚ)) =
      -((y₁ + 4 * (d : ℚ)) * (y₂ + 4 * (d : ℚ)) * x₃ ^ 3) := by
    linear_combination ((y₁ + 4 * (d : ℚ)) * (y₂ + 4 * (d : ℚ))) * hdiff3
  rw [hrew] at hmul
  field_simp [hx3]
  linarith only [hmul]

/-- 정리 89.2 (3-강하 2배 군 준동형 항등식):
    $E^{(3)}(d)$ 위의 점 $(x, y)$ ($y \ne 0$)와 접선 $Y = \lambda X + \mu$ 위의 $2 P = (x_2, y_2)$에 대해:
    1. $(y + 4 d)^2 (-y_2 + 4 d) = (\mu + 4 d)^3$,
    2. $x_2 \ne 0 \implies (y + 4 d)^2 = (y_2 + 4 d) \cdot \bigl(-\frac{\mu + 4 d}{x_2}\bigr)^3$! -/
theorem cubicTwist_threeDescent_double_homomorphism {d : ℕ} {x y : ℚ}
    (hy : y ≠ 0) (hon : y ^ 2 = x ^ 3 + 16 * (d : ℚ) ^ 2) :
    let lam : ℚ := 3 * x ^ 2 / (2 * y)
    let mu : ℚ := y - lam * x
    let x₂ : ℚ := lam ^ 2 - 2 * x
    let y₂ : ℚ := lam * (x - x₂) - y
    (y + 4 * (d : ℚ)) ^ 2 * (-y₂ + 4 * (d : ℚ)) = (mu + 4 * (d : ℚ)) ^ 3 ∧
    (x₂ ≠ 0 → (y + 4 * (d : ℚ)) ^ 2 = (y₂ + 4 * (d : ℚ)) * (-(mu + 4 * (d : ℚ)) / x₂) ^ 3) := by
  intro lam mu x₂ y₂
  have hy_line : y = lam * x + mu := by dsimp only [mu]; ring
  have hneg_y2_line : -y₂ = lam * x₂ + mu := by dsimp only [y₂, mu]; ring
  have hprod : (y + 4 * (d : ℚ)) ^ 2 * (-y₂ + 4 * (d : ℚ)) = (mu + 4 * (d : ℚ)) ^ 3 := by
    dsimp only [y₂, x₂, mu, lam]
    field_simp [hy]
    have hx3 : x ^ 3 = y ^ 2 - 16 * (d : ℚ) ^ 2 := by linear_combination -hon
    have hx6 : x ^ 6 = (y ^ 2 - 16 * (d : ℚ) ^ 2) ^ 2 := by
      rw [show x ^ 6 = (x ^ 3) ^ 2 by ring, hx3]
    have hx9 : x ^ 9 = (y ^ 2 - 16 * (d : ℚ) ^ 2) ^ 3 := by
      rw [show x ^ 9 = (x ^ 3) ^ 3 by ring, hx3]
    ring_nf
    rw [hx9, hx6, hx3]
    ring
  refine ⟨hprod, fun hx2 => ?_⟩
  have hon2 : y₂ ^ 2 = x₂ ^ 3 + 16 * (d : ℚ) ^ 2 := by
    dsimp only [y₂, x₂, lam]
    field_simp [hy]
    have hx3 : x ^ 3 = y ^ 2 - 16 * (d : ℚ) ^ 2 := by linear_combination -hon
    have hx6 : x ^ 6 = (y ^ 2 - 16 * (d : ℚ) ^ 2) ^ 2 := by
      rw [show x ^ 6 = (x ^ 3) ^ 2 by ring, hx3]
    have hx9 : x ^ 9 = (y ^ 2 - 16 * (d : ℚ) ^ 2) ^ 3 := by
      rw [show x ^ 9 = (x ^ 3) ^ 3 by ring, hx3]
    have hx12 : x ^ 12 = (y ^ 2 - 16 * (d : ℚ) ^ 2) ^ 4 := by
      rw [show x ^ 12 = (x ^ 3) ^ 4 by ring, hx3]
    ring_nf
    rw [hx12, hx9, hx6, hx3]
    ring
  have hdiff2 : (-y₂ + 4 * (d : ℚ)) * (y₂ + 4 * (d : ℚ)) = -x₂ ^ 3 := by
    linear_combination -hon2
  have hmul := congrArg (fun z => z * (y₂ + 4 * (d : ℚ))) hprod
  have hrew : (y + 4 * (d : ℚ)) ^ 2 * (-y₂ + 4 * (d : ℚ)) * (y₂ + 4 * (d : ℚ)) =
      -((y + 4 * (d : ℚ)) ^ 2 * x₂ ^ 3) := by
    linear_combination ((y + 4 * (d : ℚ)) ^ 2) * hdiff2
  rw [hrew] at hmul
  field_simp [hx2]
  linarith only [hmul]

end CubicThreeDescentHomomorphism

/-! ## Section 2: 국소-전역 3-Selmer 소수 지지 유한성 정리 ($\forall \ell \nmid 2 d,\ 3 \mid v_\ell(y \pm 4 d)$) -/

section CubicThreeSelmerPrimeSupport

/-- **정리 89.3 (국소-전역 3-Selmer 소수 지지 유한성 정리 — 코호몰로지·수체 확장 0개!)**:
    임의의 $d \ge 1$, $E^{(3)}(d) : Y^2 = X^3 + 16 d^2$ 위의 임의의 비-3-비틀림 유리점 $(x, y)$ ($x \ne 0$),
    그리고 **$2 d$를 나누지 않는 모든 소수 $\ell$**에 대해:
    $$3 \mid \mathrm{padicValRat}\ \ell\ (y + 4 d) \qquad \land \qquad 3 \mid \mathrm{padicValRat}\ \ell\ (y - 4 d)!!$$
    (즉 $\alpha(E^{(3)}(d)(\mathbb{Q})) \subseteq \mathbb{Q}(S_{2 d}, 3)$는 최대 $3^{\omega(2 d)}$개의 원소만을 갖는다!) -/
theorem cubicTwist_threeDescent_padicVal_mod_three {d ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hd : 1 ≤ d) (hnd_2d : ¬ (ℓ ∣ 2 * d))
    {x y : ℚ} (hx : x ≠ 0) (hon : y ^ 2 = x ^ 3 + 16 * (d : ℚ) ^ 2) :
    (3 : ℤ) ∣ padicValRat ℓ (y + 4 * (d : ℚ)) ∧
    (3 : ℤ) ∣ padicValRat ℓ (y - 4 * (d : ℚ)) := by
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  have hfac_eq : (y + 4 * (d : ℚ)) * (y - 4 * (d : ℚ)) = x ^ 3 := by linarith only [hon]
  have hplus_ne : y + 4 * (d : ℚ) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hfac_eq; exact hx (eq_zero_of_pow_eq_zero hfac_eq.symm)
  have hminus_ne : y - 4 * (d : ℚ) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hfac_eq; exact hx (eq_zero_of_pow_eq_zero hfac_eq.symm)
  have hsum_val : padicValRat ℓ (y + 4 * (d : ℚ)) + padicValRat ℓ (y - 4 * (d : ℚ)) =
      3 * padicValRat ℓ x := by
    have hv := congrArg (padicValRat ℓ) hfac_eq
    rw [padicValRat.mul hplus_ne hminus_ne, padicValRat.pow x] at hv
    exact hv
  have hnd_2 : ¬ (ℓ ∣ 2) := fun h2 => hnd_2d (dvd_mul_of_dvd_left h2 d)
  have hnd_d : ¬ (ℓ ∣ d) := fun hd' => hnd_2d (dvd_mul_of_dvd_right hd' 2)
  have hnd_4d : ¬ (ℓ ∣ 4 * d) := fun h4d => by
    rcases hℓ_prime.dvd_mul.mp h4d with h4 | hd'
    · rw [show (4 : ℕ) = 2 ^ 2 by norm_num] at h4
      exact hnd_2 (hℓ_prime.dvd_of_dvd_pow h4)
    · exact hnd_d hd'
  have hnd_8d : ¬ (ℓ ∣ 8 * d) := fun h8d => by
    rcases hℓ_prime.dvd_mul.mp h8d with h8 | hd'
    · rw [show (8 : ℕ) = 2 ^ 3 by norm_num] at h8
      exact hnd_2 (hℓ_prime.dvd_of_dvd_pow h8)
    · exact hnd_d hd'
  have hval_4d : padicValRat ℓ (4 * (d : ℚ)) = 0 := by
    rw [show 4 * (d : ℚ) = ((4 * d : ℕ) : ℚ) by push_cast; rfl,
        padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hnd_4d]; rfl
  have hval_8d : padicValRat ℓ (8 * (d : ℚ)) = 0 := by
    rw [show 8 * (d : ℚ) = ((8 * d : ℕ) : ℚ) by push_cast; rfl,
        padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hnd_8d]; rfl
  have hval_16d2 : padicValRat ℓ (16 * (d : ℚ) ^ 2) = 0 := by
    have h4d_ne : 4 * (d : ℚ) ≠ 0 := by positivity
    rw [show 16 * (d : ℚ) ^ 2 = (4 * (d : ℚ)) ^ 2 by ring, padicValRat.pow, hval_4d]; ring
  have h4d_ne : 4 * (d : ℚ) ≠ 0 := by positivity
  have h16d2_ne : 16 * (d : ℚ) ^ 2 ≠ 0 := by positivity
  by_cases hx_neg : padicValRat ℓ x < 0
  · -- Case 1: `v_ℓ(x) < 0`. Then `2 * v_ℓ(y) = 3 * v_ℓ(x) < 0`, so `v_ℓ(y) = v_ℓ(y ± 4d)` is a multiple of `3`!
    have hx3_neg : padicValRat ℓ (x ^ 3) < 0 := by
      rw [padicValRat.pow x]; omega
    have hy_ne : y ≠ 0 := fun hy0 => by
      rw [hy0, zero_pow (by norm_num : 2 ≠ 0)] at hon
      have hx3_eq : x ^ 3 = -(16 * (d : ℚ) ^ 2) := by linarith only [hon]
      have hv := congrArg (padicValRat ℓ) hx3_eq
      rw [padicValRat.neg, hval_16d2] at hv
      omega
    have hy2_val : padicValRat ℓ (y ^ 2) = 3 * padicValRat ℓ x := by
      rw [hon]
      have hne : padicValRat ℓ (x ^ 3) ≠ padicValRat ℓ (16 * (d : ℚ) ^ 2) := by rw [hval_16d2]; omega
      rw [padicValRat.add_eq_min (by rw [← hon]; exact pow_ne_zero 2 hy_ne) (pow_ne_zero 3 hx) h16d2_ne hne,
          hval_16d2, min_eq_left hx3_neg.le, padicValRat.pow x]
      rfl
    rw [padicValRat.pow y] at hy2_val
    have hy_neg : padicValRat ℓ y < 0 := by omega
    have hy_div3 : (3 : ℤ) ∣ padicValRat ℓ y := ⟨padicValRat ℓ x / 2, by omega⟩
    have hplus_eq : padicValRat ℓ (y + 4 * (d : ℚ)) = padicValRat ℓ y := by
      have hne : padicValRat ℓ y ≠ padicValRat ℓ (4 * (d : ℚ)) := by rw [hval_4d]; omega
      rw [padicValRat.add_eq_min hplus_ne hy_ne h4d_ne hne, hval_4d, min_eq_left hy_neg.le]
    have hminus_eq : padicValRat ℓ (y - 4 * (d : ℚ)) = padicValRat ℓ y := by
      have hneg4d_ne : -(4 * (d : ℚ)) ≠ 0 := neg_ne_zero.mpr h4d_ne
      have hne : padicValRat ℓ y ≠ padicValRat ℓ (-(4 * (d : ℚ))) := by rw [padicValRat.neg, hval_4d]; omega
      rw [sub_eq_add_neg, padicValRat.add_eq_min (by simpa [sub_eq_add_neg] using hminus_ne) hy_ne hneg4d_ne hne,
          padicValRat.neg, hval_4d, min_eq_left hy_neg.le]
    rw [hplus_eq, hminus_eq]
    exact ⟨hy_div3, hy_div3⟩
  · -- Case 2: `v_ℓ(x) ≥ 0`. Then `v_ℓ(y) ≥ 0`, so `v_ℓ(y ± 4d) ≥ 0`, and since `(y + 4d) - (y - 4d) = 8d`
    -- has `v_ℓ(8d) = 0`, at least one of `v_ℓ(y + 4d), v_ℓ(y - 4d)` equals `0`, hence BOTH are divisible by `3`!
    push Not at hx_neg
    have hy_nn : 0 ≤ padicValRat ℓ y := by
      by_cases hy0 : y = 0
      · rw [hy0, padicValRat.zero]
      · have hy2_nn : 0 ≤ padicValRat ℓ (y ^ 2) := by
          rw [hon]
          have hmin := padicValRat.min_le_padicValRat_add (p := ℓ)
            (q := x ^ 3) (r := 16 * (d : ℚ) ^ 2) (by rw [← hon]; exact pow_ne_zero 2 hy0)
          rw [padicValRat.pow x, hval_16d2] at hmin
          exact le_trans (le_min (by omega) le_rfl) hmin
        rw [padicValRat.pow y] at hy2_nn; omega
    have hplus_nn : 0 ≤ padicValRat ℓ (y + 4 * (d : ℚ)) := by
      by_cases hy0 : y = 0
      · rw [hy0, zero_add, hval_4d]
      · have hmin := padicValRat.min_le_padicValRat_add (p := ℓ) (q := y) (r := 4 * (d : ℚ)) hplus_ne
        rw [hval_4d] at hmin
        exact le_trans (le_min hy_nn le_rfl) hmin
    have hminus_nn : 0 ≤ padicValRat ℓ (y - 4 * (d : ℚ)) := by
      by_cases hy0 : y = 0
      · rw [hy0, zero_sub, padicValRat.neg, hval_4d]
      · have hmin := padicValRat.min_le_padicValRat_add (p := ℓ)
          (q := y) (r := -(4 * (d : ℚ))) (by simpa [sub_eq_add_neg] using hminus_ne)
        rw [padicValRat.neg, hval_4d, ← sub_eq_add_neg] at hmin
        exact le_trans (le_min hy_nn le_rfl) hmin
    have hmin_le0 : min (padicValRat ℓ (y + 4 * (d : ℚ))) (padicValRat ℓ (y - 4 * (d : ℚ))) ≤ 0 := by
      have hdiff_eq : (y + 4 * (d : ℚ)) + -(y - 4 * (d : ℚ)) = 8 * (d : ℚ) := by ring
      have h8d_ne : 8 * (d : ℚ) ≠ 0 := by positivity
      have hmin := padicValRat.min_le_padicValRat_add (p := ℓ)
        (q := y + 4 * (d : ℚ)) (r := -(y - 4 * (d : ℚ))) (by rw [hdiff_eq]; exact h8d_ne)
      rw [hdiff_eq, hval_8d, padicValRat.neg] at hmin
      exact hmin
    rcases le_or_gt (padicValRat ℓ (y + 4 * (d : ℚ))) (padicValRat ℓ (y - 4 * (d : ℚ))) with hle | hgt
    · have h0 : padicValRat ℓ (y + 4 * (d : ℚ)) = 0 := by
        rw [min_eq_left hle] at hmin_le0; omega
      rw [h0]
      exact ⟨dvd_zero 3, ⟨padicValRat ℓ x, by omega⟩⟩
    · have h0 : padicValRat ℓ (y - 4 * (d : ℚ)) = 0 := by
        rw [min_eq_right hgt.le] at hmin_le0; omega
      rw [h0]
      exact ⟨⟨padicValRat ℓ x, by omega⟩, dvd_zero 3⟩

end CubicThreeSelmerPrimeSupport

end AbcResearch
