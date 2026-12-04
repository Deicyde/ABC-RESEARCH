import AbcResearch.Pade.PadeRepulsion

/-!
# 모듈 10: 2차 세제곱 초기하 파데 반발 사다리 (`PadeDegree2.lean`)

`PadeRepulsion.lean`의 1차 파데 반발 반경 `4 * q * a₁^3 ≤ c₁^2`을
**2차 세제곱 파데 다항식**
* `P₂(a, c) = 54 * c^2 - 63 * a * c + 14 * a^2`
* `Q₂(a, c) = 54 * c^2 - 45 * a * c + 5 * a^2`
으로 끌어올린다.

2차 파데는 `a^5` 차수까지 소거되므로 오차가 `O(a₁^5 / c₁^4)`로 급감하며,
반발 반경이 **`c₁^2 / a₁^3`에서 `c₁^3 / a₁^5`로 도약**한다 (`c₂` 상한이 `c₁^5`에서 `c₁^8` 규모로 확장!).

## 주요 정리 (모두 `sorry` 없이 증명)
1. `pade2_cubic_identity` :
   `c * (54c^2 - 63ac + 14a^2)^3 - (c - a) * (54c^2 - 45ac + 5a^2)^3 = a^5 * (756c^2 - 756ac + 125a^2)`.
2. `pade2_cubic_master_identity` :
   같은 세제곱 핵 공유 시 2차 파데 정수 `I₂ = q * P₂(a₁, c₁) - p * Q₂(a₁, c₁)`의 정확한 정수 항등식.
3. `cubic_deg2_repulsion` :
   `I₂ ≠ 0`일 때 `25 * b₂ * c₁^3 ≤ (W₁ * V₂) * (756 * b₂ * a₁^5 + 157464 * a₂ * b₁ * c₁^4)`.
4. `cubic_deg2_repulsion_radius` :
   확장 반발 반경 `61 * (W₁ * V₂) * a₁^5 ≤ c₁^3` 안에서
   `b₂ ≤ 12598 * (W₁ * V₂) * c₁ * b₁ * a₂`!
-/

namespace AbcResearch

/-- 2차 세제곱 파데 다항식 `P₂(a, c)`. -/
def cubicP2 (a c : ℤ) : ℤ := 54 * c ^ 2 - 63 * a * c + 14 * a ^ 2

/-- 2차 세제곱 파데 다항식 `Q₂(a, c)`. -/
def cubicQ2 (a c : ℤ) : ℤ := 54 * c ^ 2 - 45 * a * c + 5 * a ^ 2

/-- **정리 10.1 (2차 세제곱 파데 정확 항등식 — 5차 소거 `a^5`)**: -/
theorem pade2_cubic_identity (a c : ℤ) :
    c * cubicP2 a c ^ 3 - (c - a) * cubicQ2 a c ^ 3 =
      a ^ 5 * (756 * c ^ 2 - 756 * a * c + 125 * a ^ 2) := by
  unfold cubicP2 cubicQ2
  ring

/-- **정리 10.2 (2차 세제곱 공유-핵 파데 마스터 항등식)**: -/
theorem pade2_cubic_master_identity {a₁ b₁ c₁ a₂ b₂ c₂ p q : ℤ}
    (h1 : a₁ + b₁ = c₁) (h2 : a₂ + b₂ = c₂)
    (hcross : b₁ * c₂ * q ^ 3 = c₁ * b₂ * p ^ 3) :
    c₁ * b₂ * (q * cubicP2 a₁ c₁ - p * cubicQ2 a₁ c₁) *
      ((q * cubicP2 a₁ c₁) ^ 2 + (q * cubicP2 a₁ c₁) * (p * cubicQ2 a₁ c₁) +
        (p * cubicQ2 a₁ c₁) ^ 2) =
      q ^ 3 * (b₂ * a₁ ^ 5 * (756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2) -
        a₂ * b₁ * cubicQ2 a₁ c₁ ^ 3) := by
  have hb₁ : b₁ = c₁ - a₁ := by linarith
  have hc₂ : c₂ = b₂ + a₂ := by linarith
  set X : ℤ := q * cubicP2 a₁ c₁
  set Y : ℤ := p * cubicQ2 a₁ c₁
  have hdiff : (X - Y) * (X ^ 2 + X * Y + Y ^ 2) = X ^ 3 - Y ^ 3 := by ring
  calc
    c₁ * b₂ * (X - Y) * (X ^ 2 + X * Y + Y ^ 2)
        = c₁ * b₂ * (X ^ 3 - Y ^ 3) := by rw [mul_assoc, hdiff]
    _ = c₁ * b₂ * q ^ 3 * cubicP2 a₁ c₁ ^ 3 - (c₁ * b₂ * p ^ 3) * cubicQ2 a₁ c₁ ^ 3 := by
          dsimp [X, Y]; ring
    _ = c₁ * b₂ * q ^ 3 * cubicP2 a₁ c₁ ^ 3 - (b₁ * c₂ * q ^ 3) * cubicQ2 a₁ c₁ ^ 3 := by
          rw [← hcross]
    _ = q ^ 3 * (b₂ * (c₁ * cubicP2 a₁ c₁ ^ 3 - (c₁ - a₁) * cubicQ2 a₁ c₁ ^ 3) -
          a₂ * b₁ * cubicQ2 a₁ c₁ ^ 3) := by
          rw [hc₂, hb₁]; ring
    _ = q ^ 3 * (b₂ * a₁ ^ 5 * (756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2) -
          a₂ * b₁ * cubicQ2 a₁ c₁ ^ 3) := by
          rw [pade2_cubic_identity]; ring

/-- 2차 파데 다항식의 균일 양수 하계/상계 (`0 < a < c`). -/
lemma cubicP2_ge {a c : ℤ} (ha : 0 < a) (hac : a < c) :
    5 * c ^ 2 ≤ cubicP2 a c := by
  unfold cubicP2
  -- 54 c^2 - 63 a c + 14 a^2 - 5 c^2 = 49 c^2 - 63 a c + 14 a^2 = 7 (c - a) (7 c - 2 a) > 0!
  have hfac : 54 * c ^ 2 - 63 * a * c + 14 * a ^ 2 - 5 * c ^ 2 =
      7 * (c - a) * (7 * c - 2 * a) := by ring
  have hpos : 0 < 7 * (c - a) * (7 * c - 2 * a) := by nlinarith
  linarith

lemma cubicQ2_pos {a c : ℤ} (ha : 0 < a) (hac : a < c) :
    0 < cubicQ2 a c := by
  unfold cubicQ2
  have hfac : 54 * c ^ 2 - 45 * a * c + 5 * a ^ 2 =
      9 * c * (6 * c - 5 * a) + 5 * a ^ 2 := by ring
  nlinarith

lemma cubicQ2_le {a c : ℤ} (ha : 0 < a) (hac : a < c) :
    cubicQ2 a c ≤ 54 * c ^ 2 := by
  unfold cubicQ2
  nlinarith

/-- 순수 정수 버전의 2차 세제곱 파데 반발 부등식. -/
theorem cubic_deg2_repulsion_int {a₁ b₁ c₁ a₂ b₂ c₂ p q : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hp : 0 < p) (hq : 0 < q)
    (h1 : a₁ + b₁ = c₁) (h2 : a₂ + b₂ = c₂)
    (hcross : b₁ * c₂ * q ^ 3 = c₁ * b₂ * p ^ 3)
    (hI₂ : q * cubicP2 a₁ c₁ - p * cubicQ2 a₁ c₁ ≠ 0) :
    25 * b₂ * c₁ ^ 3 ≤ q * (756 * b₂ * a₁ ^ 5 + 157464 * a₂ * b₁ * c₁ ^ 4) := by
  have hc₁ : 0 < c₁ := by linarith
  have hac : a₁ < c₁ := by linarith
  have hmaster := pade2_cubic_master_identity h1 h2 hcross
  set X : ℤ := q * cubicP2 a₁ c₁
  set Y : ℤ := p * cubicQ2 a₁ c₁
  set I₂ : ℤ := X - Y
  set Qquad : ℤ := X ^ 2 + X * Y + Y ^ 2
  have hP2_ge : 5 * c₁ ^ 2 ≤ cubicP2 a₁ c₁ := cubicP2_ge ha₁ hac
  have hQ2_pos : 0 < cubicQ2 a₁ c₁ := cubicQ2_pos ha₁ hac
  have hQ2_le : cubicQ2 a₁ c₁ ≤ 54 * c₁ ^ 2 := cubicQ2_le ha₁ hac
  have hX_ge : 5 * q * c₁ ^ 2 ≤ X := by
    have h := mul_le_mul_of_nonneg_left hP2_ge hq.le
    dsimp [X]
    linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
  have hY_pos : 0 < Y := mul_pos hp hQ2_pos
  have hQ_ge : 25 * q ^ 2 * c₁ ^ 4 ≤ Qquad := by
    have hsq : (5 * q * c₁ ^ 2) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hX_ge 2
    have hxy : 0 ≤ X * Y := mul_nonneg hX_pos.le hY_pos.le
    have hy2 : 0 ≤ Y ^ 2 := sq_nonneg Y
    have hmul_sq : 25 * q ^ 2 * c₁ ^ 4 = (5 * q * c₁ ^ 2) ^ 2 := by ring
    dsimp [Qquad]
    linarith
  have hQ_pos : 0 < Qquad := lt_of_lt_of_le (by positivity) hQ_ge
  have hI_abs : (1 : ℤ) ≤ |I₂| := Int.one_le_abs hI₂
  have hlhs_ge : c₁ * b₂ * (25 * q ^ 2 * c₁ ^ 4) ≤ |c₁ * b₂ * I₂ * Qquad| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc₁, abs_of_pos hb₂, abs_of_pos hQ_pos]
    have hcb : 0 < c₁ * b₂ := mul_pos hc₁ hb₂
    have hIQ : 25 * q ^ 2 * c₁ ^ 4 ≤ |I₂| * Qquad := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hIQ hcb.le
    linarith
  have hrhs_le :
      |q ^ 3 * (b₂ * a₁ ^ 5 * (756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2) -
        a₂ * b₁ * cubicQ2 a₁ c₁ ^ 3)| ≤
      q ^ 3 * (756 * b₂ * a₁ ^ 5 * c₁ ^ 2 + 157464 * a₂ * b₁ * c₁ ^ 6) := by
    rw [abs_mul, abs_of_pos (pow_pos hq 3)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq.le 3)
    have hpoly_nn : 0 ≤ 756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2 := by
      have hfac : 756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2 =
          756 * c₁ * (c₁ - a₁) + 125 * a₁ ^ 2 := by ring
      nlinarith
    have hpoly_le : 756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2 ≤ 756 * c₁ ^ 2 := by
      nlinarith
    have hA_nn : 0 ≤ b₂ * a₁ ^ 5 * (756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2) :=
      mul_nonneg (mul_nonneg hb₂.le (pow_nonneg ha₁.le 5)) hpoly_nn
    have hB_nn : 0 ≤ a₂ * b₁ * cubicQ2 a₁ c₁ ^ 3 :=
      mul_nonneg (mul_nonneg ha₂.le hb₁.le) (pow_nonneg hQ2_pos.le 3)
    have htri : |b₂ * a₁ ^ 5 * (756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2) -
        a₂ * b₁ * cubicQ2 a₁ c₁ ^ 3| ≤
        b₂ * a₁ ^ 5 * (756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2) +
          a₂ * b₁ * cubicQ2 a₁ c₁ ^ 3 := by
      have h := abs_sub (b₂ * a₁ ^ 5 * (756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2))
        (a₂ * b₁ * cubicQ2 a₁ c₁ ^ 3)
      rwa [abs_of_nonneg hA_nn, abs_of_nonneg hB_nn] at h
    have hA_le : b₂ * a₁ ^ 5 * (756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2) ≤
        756 * b₂ * a₁ ^ 5 * c₁ ^ 2 := by
      have hba : 0 ≤ b₂ * a₁ ^ 5 := mul_nonneg hb₂.le (pow_nonneg ha₁.le 5)
      nlinarith
    have hB_le : a₂ * b₁ * cubicQ2 a₁ c₁ ^ 3 ≤ 157464 * a₂ * b₁ * c₁ ^ 6 := by
      have hQ3 : cubicQ2 a₁ c₁ ^ 3 ≤ (54 * c₁ ^ 2) ^ 3 :=
        pow_le_pow_left₀ hQ2_pos.le hQ2_le 3
      have hab : 0 ≤ a₂ * b₁ := mul_nonneg ha₂.le hb₁.le
      have hmul := mul_le_mul_of_nonneg_left hQ3 hab
      have h54 : a₂ * b₁ * (54 * c₁ ^ 2) ^ 3 = 157464 * a₂ * b₁ * c₁ ^ 6 := by ring
      linarith
    linarith
  have hcomb : c₁ * b₂ * (25 * q ^ 2 * c₁ ^ 4) ≤
      q ^ 3 * (756 * b₂ * a₁ ^ 5 * c₁ ^ 2 + 157464 * a₂ * b₁ * c₁ ^ 6) := by
    calc
      c₁ * b₂ * (25 * q ^ 2 * c₁ ^ 4)
          ≤ |c₁ * b₂ * I₂ * Qquad| := hlhs_ge
      _ = |q ^ 3 * (b₂ * a₁ ^ 5 * (756 * c₁ ^ 2 - 756 * a₁ * c₁ + 125 * a₁ ^ 2) -
            a₂ * b₁ * cubicQ2 a₁ c₁ ^ 3)| := by rw [hmaster]
      _ ≤ q ^ 3 * (756 * b₂ * a₁ ^ 5 * c₁ ^ 2 + 157464 * a₂ * b₁ * c₁ ^ 6) := hrhs_le
  have hfactor : q ^ 2 * c₁ ^ 2 * (25 * b₂ * c₁ ^ 3) ≤
      q ^ 2 * c₁ ^ 2 * (q * (756 * b₂ * a₁ ^ 5 + 157464 * a₂ * b₁ * c₁ ^ 4)) := by
    have hl : q ^ 2 * c₁ ^ 2 * (25 * b₂ * c₁ ^ 3) = c₁ * b₂ * (25 * q ^ 2 * c₁ ^ 4) := by ring
    have hr : q ^ 2 * c₁ ^ 2 * (q * (756 * b₂ * a₁ ^ 5 + 157464 * a₂ * b₁ * c₁ ^ 4)) =
        q ^ 3 * (756 * b₂ * a₁ ^ 5 * c₁ ^ 2 + 157464 * a₂ * b₁ * c₁ ^ 6) := by ring
    rw [hl, hr]
    exact hcomb
  exact le_of_mul_le_mul_left hfactor (mul_pos (pow_pos hq 2) (pow_pos hc₁ 2))

/-- **정리 10.3 (확장된 2차 파데 반발 반경 — `c₁^3 / a₁^5` 도약!)**:
반발 반경 `61 * (W₁ * V₂) * a₁^5 ≤ c₁^3` 안에서 `I₂ ≠ 0`이면
`b₂ ≤ 12598 * (W₁ * V₂) * c₁ * b₁ * a₂` (즉 `B₀ * V₂^2 ≤ 12598 * W₁ * c₁ * b₁ * a₂`)! -/
theorem cubic_deg2_repulsion_radius {B₀ C₀ a₁ b₁ c₁ a₂ b₂ c₂ V₁ W₁ V₂ W₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁_pos : 0 < b₁) (ha₂ : 0 < a₂) (hb₂_pos : 0 < b₂)
    (hV₁ : 0 < V₁) (hW₁ : 0 < W₁) (hV₂ : 0 < V₂) (hW₂ : 0 < W₂)
    (h1 : a₁ + b₁ = c₁) (h2 : a₂ + b₂ = c₂)
    (hb₁ : b₁ = B₀ * V₁ ^ 3) (hc₁ : c₁ = C₀ * W₁ ^ 3)
    (hb₂ : b₂ = B₀ * V₂ ^ 3) (hc₂ : c₂ = C₀ * W₂ ^ 3)
    (hI₂ : ((W₁ * V₂ : ℕ) : ℤ) * cubicP2 (a₁ : ℤ) (c₁ : ℤ) -
           ((V₁ * W₂ : ℕ) : ℤ) * cubicQ2 (a₁ : ℤ) (c₁ : ℤ) ≠ 0)
    (hradius : 61 * (W₁ * V₂) * a₁ ^ 5 ≤ c₁ ^ 3) :
    B₀ * V₂ ^ 2 ≤ 12598 * W₁ * c₁ * b₁ * a₂ := by
  have hcross : (b₁ : ℤ) * (c₂ : ℤ) * ((W₁ * V₂ : ℕ) : ℤ) ^ 3 =
      (c₁ : ℤ) * (b₂ : ℤ) * ((V₁ * W₂ : ℕ) : ℤ) ^ 3 := by
    exact_mod_cast shared_core_cross_eq hb₁ hc₁ hb₂ hc₂
  have hresZ := cubic_deg2_repulsion_int
    (a₁ := (a₁ : ℤ)) (b₁ := (b₁ : ℤ)) (c₁ := (c₁ : ℤ))
    (a₂ := (a₂ : ℤ)) (b₂ := (b₂ : ℤ)) (c₂ := (c₂ : ℤ))
    (p := ((V₁ * W₂ : ℕ) : ℤ)) (q := ((W₁ * V₂ : ℕ) : ℤ))
    (by exact_mod_cast ha₁) (by exact_mod_cast hb₁_pos)
    (by exact_mod_cast ha₂) (by exact_mod_cast hb₂_pos)
    (by exact_mod_cast Nat.mul_pos hV₁ hW₂)
    (by exact_mod_cast Nat.mul_pos hW₁ hV₂)
    (by exact_mod_cast h1) (by exact_mod_cast h2)
    hcross hI₂
  have hres : 25 * b₂ * c₁ ^ 3 ≤
      (W₁ * V₂) * (756 * b₂ * a₁ ^ 5 + 157464 * a₂ * b₁ * c₁ ^ 4) := by
    exact_mod_cast hresZ
  have hc₁_pos : 0 < c₁ := by omega
  have hc3_pos : 0 < c₁ ^ 3 := pow_pos hc₁_pos 3
  -- 61 * q * a₁^5 ≤ c₁^3 ⇒ 756 * q * b₂ * a₁^5 ≤ 12.5 * b₂ * c₁^3 (정확히는 2 * 756 = 1512 ≤ 25 * 61 = 1525!)
  have hkill : 2 * ((W₁ * V₂) * (756 * b₂ * a₁ ^ 5)) ≤ 25 * b₂ * c₁ ^ 3 := by
    have hmul : 61 * (W₁ * V₂) * a₁ ^ 5 * (25 * b₂) ≤ c₁ ^ 3 * (25 * b₂) :=
      Nat.mul_le_mul_right (25 * b₂) hradius
    calc
      2 * ((W₁ * V₂) * (756 * b₂ * a₁ ^ 5)) = 1512 * ((W₁ * V₂) * b₂ * a₁ ^ 5) := by ring
      _ ≤ 1525 * ((W₁ * V₂) * b₂ * a₁ ^ 5) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 61 * (W₁ * V₂) * a₁ ^ 5 * (25 * b₂) := by ring
      _ ≤ c₁ ^ 3 * (25 * b₂) := hmul
      _ = 25 * b₂ * c₁ ^ 3 := by ring
  have h25 : 25 * b₂ * c₁ ^ 3 ≤ 2 * ((W₁ * V₂) * (157464 * a₂ * b₁ * c₁ ^ 4)) := by
    linarith
  have hdiv : b₂ * c₁ ^ 3 ≤ (12598 * (W₁ * V₂) * c₁ * b₁ * a₂) * c₁ ^ 3 := by
    -- 2 * 157464 = 314928 ≤ 25 * 12598 = 314950
    have h25_mul : 25 * (b₂ * c₁ ^ 3) ≤ 25 * ((12598 * (W₁ * V₂) * c₁ * b₁ * a₂) * c₁ ^ 3) := by
      have hrew : 2 * ((W₁ * V₂) * (157464 * a₂ * b₁ * c₁ ^ 4)) =
          314928 * ((W₁ * V₂) * c₁ * b₁ * a₂ * c₁ ^ 3) := by ring
      have hrew2 : 25 * ((12598 * (W₁ * V₂) * c₁ * b₁ * a₂) * c₁ ^ 3) =
          314950 * ((W₁ * V₂) * c₁ * b₁ * a₂ * c₁ ^ 3) := by ring
      rw [hrew] at h25
      rw [hrew2]
      have hle_c : 314928 * ((W₁ * V₂) * c₁ * b₁ * a₂ * c₁ ^ 3) ≤
          314950 * ((W₁ * V₂) * c₁ * b₁ * a₂ * c₁ ^ 3) :=
        Nat.mul_le_mul_right _ (by norm_num)
      linarith [h25, hle_c]
    exact Nat.le_of_mul_le_mul_left h25_mul (by norm_num)
  have hb₂_le : b₂ ≤ 12598 * (W₁ * V₂) * c₁ * b₁ * a₂ :=
    Nat.le_of_mul_le_mul_right hdiv hc3_pos
  have hV₂_mul : (B₀ * V₂ ^ 2) * V₂ ≤ (12598 * W₁ * c₁ * b₁ * a₂) * V₂ := by
    calc
      (B₀ * V₂ ^ 2) * V₂ = B₀ * V₂ ^ 3 := by ring
      _ = b₂ := hb₂.symm
      _ ≤ 12598 * (W₁ * V₂) * c₁ * b₁ * a₂ := hb₂_le
      _ = (12598 * W₁ * c₁ * b₁ * a₂) * V₂ := by ring
  exact Nat.le_of_mul_le_mul_right hV₂_mul hV₂

/-- **정리 10.4 (완전 무조건적 2차 세제곱 파데 반발 정리 — `I₂ ≠ 0` 가정 완전 제거!)**:
확장 반발 반경 `61 * (W₁ * V₂) * a₁^5 ≤ c₁^3` 안에서, `I₂ ≠ 0` 조건 없이 무조건적으로
`b₂ ≤ 12598 * max (W₁ * V₂) (c₁ ^ 3) * c₁ * b₁ * a₂`가 성립한다! -/
theorem cubic_deg2_repulsion_unconditional {B₀ C₀ a₁ b₁ c₁ a₂ b₂ c₂ V₁ W₁ V₂ W₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁_pos : 0 < b₁) (ha₂ : 0 < a₂) (hb₂_pos : 0 < b₂)
    (hV₁ : 0 < V₁) (hW₁ : 0 < W₁) (hV₂ : 0 < V₂) (hW₂ : 0 < W₂)
    (h1 : a₁ + b₁ = c₁) (h2 : a₂ + b₂ = c₂)
    (hb₁ : b₁ = B₀ * V₁ ^ 3) (hc₁ : c₁ = C₀ * W₁ ^ 3)
    (hb₂ : b₂ = B₀ * V₂ ^ 3) (hc₂ : c₂ = C₀ * W₂ ^ 3)
    (hradius : 61 * (W₁ * V₂) * a₁ ^ 5 ≤ c₁ ^ 3) :
    b₂ ≤ 12598 * max (W₁ * V₂) (c₁ ^ 3) * c₁ * b₁ * a₂ := by
  by_cases hI₂ : ((W₁ * V₂ : ℕ) : ℤ) * cubicP2 (a₁ : ℤ) (c₁ : ℤ) -
      ((V₁ * W₂ : ℕ) : ℤ) * cubicQ2 (a₁ : ℤ) (c₁ : ℤ) = 0
  · -- Case 1: I₂ = 0 ⇒ RHS = 0 ⇒ 125 * b₂ * a₁^5 * c₁^2 ≤ 157464 * a₂ * b₁ * c₁^6
    have hcross : (b₁ : ℤ) * (c₂ : ℤ) * ((W₁ * V₂ : ℕ) : ℤ) ^ 3 =
        (c₁ : ℤ) * (b₂ : ℤ) * ((V₁ * W₂ : ℕ) : ℤ) ^ 3 := by
      exact_mod_cast shared_core_cross_eq hb₁ hc₁ hb₂ hc₂
    have hmaster := pade2_cubic_master_identity
      (a₁ := (a₁ : ℤ)) (b₁ := (b₁ : ℤ)) (c₁ := (c₁ : ℤ))
      (a₂ := (a₂ : ℤ)) (b₂ := (b₂ : ℤ)) (c₂ := (c₂ : ℤ))
      (p := ((V₁ * W₂ : ℕ) : ℤ)) (q := ((W₁ * V₂ : ℕ) : ℤ))
      (by exact_mod_cast h1) (by exact_mod_cast h2) hcross
    rw [hI₂, mul_zero, zero_mul] at hmaster
    have hq_ne : (((W₁ * V₂ : ℕ) : ℤ) ^ 3) ≠ 0 := by
      have : 0 < W₁ * V₂ := Nat.mul_pos hW₁ hV₂
      positivity
    have hrhs0 := (mul_eq_zero.mp hmaster.symm).resolve_left hq_ne
    have heq : (b₂ : ℤ) * (a₁ : ℤ) ^ 5 * (756 * (c₁ : ℤ) ^ 2 - 756 * (a₁ : ℤ) * (c₁ : ℤ) + 125 * (a₁ : ℤ) ^ 2) =
        (a₂ : ℤ) * (b₁ : ℤ) * cubicQ2 (a₁ : ℤ) (c₁ : ℤ) ^ 3 := sub_eq_zero.mp hrhs0
    have hc₁_pos : (0 : ℤ) < (c₁ : ℤ) := by omega
    have hac : (a₁ : ℤ) < (c₁ : ℤ) := by omega
    have ha₁Z : (0 : ℤ) < (a₁ : ℤ) := by exact_mod_cast ha₁
    have hpoly_ge : 125 * (c₁ : ℤ) ^ 2 ≤
        756 * (c₁ : ℤ) ^ 2 - 756 * (a₁ : ℤ) * (c₁ : ℤ) + 125 * (a₁ : ℤ) ^ 2 := by
      have hfac : 756 * (c₁ : ℤ) ^ 2 - 756 * (a₁ : ℤ) * (c₁ : ℤ) + 125 * (a₁ : ℤ) ^ 2 - 125 * (c₁ : ℤ) ^ 2 =
          ((c₁ : ℤ) - (a₁ : ℤ)) * (631 * (c₁ : ℤ) - 125 * (a₁ : ℤ)) := by ring
      have hpos : 0 < ((c₁ : ℤ) - (a₁ : ℤ)) * (631 * (c₁ : ℤ) - 125 * (a₁ : ℤ)) := by nlinarith
      linarith
    have hlow : 125 * (b₂ : ℤ) * (a₁ : ℤ) ^ 5 * (c₁ : ℤ) ^ 2 ≤
        (b₂ : ℤ) * (a₁ : ℤ) ^ 5 * (756 * (c₁ : ℤ) ^ 2 - 756 * (a₁ : ℤ) * (c₁ : ℤ) + 125 * (a₁ : ℤ) ^ 2) := by
      have hba : (0 : ℤ) ≤ (b₂ : ℤ) * (a₁ : ℤ) ^ 5 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hpoly_ge hba
      linarith
    have hQ2_pos : 0 < cubicQ2 (a₁ : ℤ) (c₁ : ℤ) := cubicQ2_pos ha₁Z hac
    have hQ2_le : cubicQ2 (a₁ : ℤ) (c₁ : ℤ) ≤ 54 * (c₁ : ℤ) ^ 2 := cubicQ2_le ha₁Z hac
    have hhigh : (a₂ : ℤ) * (b₁ : ℤ) * cubicQ2 (a₁ : ℤ) (c₁ : ℤ) ^ 3 ≤
        157464 * (a₂ : ℤ) * (b₁ : ℤ) * (c₁ : ℤ) ^ 6 := by
      have hQ3 : cubicQ2 (a₁ : ℤ) (c₁ : ℤ) ^ 3 ≤ (54 * (c₁ : ℤ) ^ 2) ^ 3 :=
        pow_le_pow_left₀ hQ2_pos.le hQ2_le 3
      have hab : (0 : ℤ) ≤ (a₂ : ℤ) * (b₁ : ℤ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hQ3 hab
      have h54 : (a₂ : ℤ) * (b₁ : ℤ) * (54 * (c₁ : ℤ) ^ 2) ^ 3 =
          157464 * (a₂ : ℤ) * (b₁ : ℤ) * (c₁ : ℤ) ^ 6 := by ring
      linarith
    have hcomb : (c₁ : ℤ) ^ 2 * (125 * (b₂ : ℤ) * (a₁ : ℤ) ^ 5) ≤
        (c₁ : ℤ) ^ 2 * (157464 * (a₂ : ℤ) * (b₁ : ℤ) * (c₁ : ℤ) ^ 4) := by
      linarith
    have hlinZ : 125 * (b₂ : ℤ) * (a₁ : ℤ) ^ 5 ≤ 157464 * (a₂ : ℤ) * (b₁ : ℤ) * (c₁ : ℤ) ^ 4 :=
      le_of_mul_le_mul_left hcomb (pow_pos hc₁_pos 2)
    have hlin : 125 * b₂ * a₁ ^ 5 ≤ 157464 * a₂ * b₁ * c₁ ^ 4 := by exact_mod_cast hlinZ
    have hb2_le : 125 * b₂ ≤ 125 * b₂ * a₁ ^ 5 := Nat.le_mul_of_pos_right (125 * b₂) (pow_pos ha₁ 5)
    have h125_le : 125 * b₂ ≤ 125 * (12598 * c₁ ^ 3 * c₁ * b₁ * a₂) := by
      have h1 : 157464 * a₂ * b₁ * c₁ ^ 4 = 157464 * (c₁ ^ 3 * c₁ * b₁ * a₂) := by ring
      have h2 : 125 * (12598 * c₁ ^ 3 * c₁ * b₁ * a₂) = 1574750 * (c₁ ^ 3 * c₁ * b₁ * a₂) := by ring
      rw [h1] at hlin
      rw [h2]
      have hle_c : 157464 * (c₁ ^ 3 * c₁ * b₁ * a₂) ≤ 1574750 * (c₁ ^ 3 * c₁ * b₁ * a₂) :=
        Nat.mul_le_mul_right _ (by norm_num)
      exact hb2_le.trans (hlin.trans hle_c)
    have hb2_c : b₂ ≤ 12598 * c₁ ^ 3 * c₁ * b₁ * a₂ :=
      Nat.le_of_mul_le_mul_left h125_le (by norm_num)
    have hmax_le : c₁ ^ 3 ≤ max (W₁ * V₂) (c₁ ^ 3) := le_max_right _ _
    calc
      b₂ ≤ 12598 * c₁ ^ 3 * c₁ * b₁ * a₂ := hb2_c
      _ ≤ 12598 * max (W₁ * V₂) (c₁ ^ 3) * c₁ * b₁ * a₂ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ hmax_le)))
  · -- Case 2: I₂ ≠ 0 ⇒ cubic_deg2_repulsion_radius 적용
    have hrad := cubic_deg2_repulsion_radius ha₁ hb₁_pos ha₂ hb₂_pos hV₁ hW₁ hV₂ hW₂
      h1 h2 hb₁ hc₁ hb₂ hc₂ hI₂ hradius
    have hb₂_le : b₂ ≤ 12598 * (W₁ * V₂) * c₁ * b₁ * a₂ := by
      calc
        b₂ = (B₀ * V₂ ^ 2) * V₂ := by rw [hb₂]; ring
        _ ≤ (12598 * W₁ * c₁ * b₁ * a₂) * V₂ := Nat.mul_le_mul_right V₂ hrad
        _ = 12598 * (W₁ * V₂) * c₁ * b₁ * a₂ := by ring
    have hmax_le : W₁ * V₂ ≤ max (W₁ * V₂) (c₁ ^ 3) := le_max_left _ _
    calc
      b₂ ≤ 12598 * (W₁ * V₂) * c₁ * b₁ * a₂ := hb₂_le
      _ ≤ 12598 * max (W₁ * V₂) (c₁ ^ 3) * c₁ * b₁ * a₂ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ hmax_le)))

end AbcResearch
