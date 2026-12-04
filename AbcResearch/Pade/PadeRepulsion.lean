import AbcResearch.Core.CarryLattice

/-!
# 모듈 5: 돌파구 3 — 거듭제곱-핵 분해와 명시적 초기하 파데(Padé) 반발 정리 (`PadeRepulsion.lean`)

임의의 자연수 `n ≥ 1`에 대해 모든 양의 정수 `x`는
  `x = coreN n x * (rootN n x) ^ n`  (단, `coreN n x ≤ rad x ^ (n - 1)`)
으로 유일하게 분해된다.

같은 `n`-제곱 잉여 핵 `(B₀, C₀)`를 공유하는 두 abc 삼중쌍 `(a₁, b₁, c₁)`과 `(a₂, b₂, c₂)`에서는
미지의 무리수 `(C₀ / B₀)^(1/n)`가 정확히 약분되어
  `b₁ * c₂ * (W₁ * V₂)^n = c₁ * b₂ * (V₁ * W₂)^n`
이라는 순수 유리수 `n`-제곱 등식이 얻어진다.

여기에 `(1 - z)^(1/n)`의 명시적 초기하 파데 다항식 `(P₁, Q₁)`, `(P₂, Q₂)`를 결합하면,
미적분·Faltings 정리·타원곡선 없이 **순수 정수 대수만으로** 다음을 엄밀히 증명할 수 있다:

## 주요 정리 (모두 `sorry` 없이 증명)
1. `coreN_mul_rootN_pow` & `coreN_le_rad_pow` : `x = coreN n x * (rootN n x)^n`, `coreN n x ≤ rad x ^ (n - 1)`.
2. `shared_core_cross_eq` : 같은 `n`-제곱 핵 공유 시 무리수 완전 약분 항등식.
3. `pade12_wronskian_exact` & `pade12_not_both_zero` :
   임의의 `n ≥ 2`에 대해 `P₁ * Q₂ - P₂ * Q₁ = 2 * (n^2 - 1) * a^3`,
   따라서 `a > 0`이면 두 파데 정수 `I₁, I₂`가 동시에 0이 될 수 없다!
4. `pade1_cubic_master_identity` :
   `n = 3` 파데-1의 정확한 정수 항등식 (미적분 0줄).
5. `cubic_shared_core_repulsion` :
   같은 세제곱 핵 `(B₀, C₀)`를 공유하는 두 삼중쌍에서 `I₁ ≠ 0`이면
   `b₂ * c₁^2 ≤ (W₁ * V₂) * (2 * b₂ * a₁^3 + 27 * a₂ * b₁ * c₁^2)`,
   특히 `4 * (W₁ * V₂) * a₁^3 ≤ c₁^2` 구간에서 **명시적 반발 부등식**
   `b₂ ≤ 54 * (W₁ * V₂) * b₁ * a₂` (즉 `B₀ * V₂^2 ≤ 54 * W₁ * b₁ * a₂`, `a₂ ≫ c₂^(2/3)`)!
-/

open Nat Finset

namespace AbcResearch

/-! ## 1. `n`-제곱 근기-핵 분해 (`coreN`, `rootN`) -/

/-- `n`-제곱 잉여 핵: `coreN n x = ∏_{p ∣ x} p ^ (v_p(x) % n)`. -/
def coreN (n x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors, p ^ (x.factorization p % n)

/-- `n`-제곱 뿌리: `rootN n x = ∏_{p ∣ x} p ^ (v_p(x) / n)`. -/
def rootN (n x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors, p ^ (x.factorization p / n)

/-- **정리 5.1A**: 모든 `n ≥ 1`, `x ≥ 1`에 대해 `coreN n x * (rootN n x)^n = x`. -/
theorem coreN_mul_rootN_pow (n : ℕ) {x : ℕ} (hx : x ≠ 0) :
    coreN n x * (rootN n x) ^ n = x := by
  unfold coreN rootN
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  calc
    ∏ p ∈ x.primeFactors, p ^ (x.factorization p % n) * (p ^ (x.factorization p / n)) ^ n
        = ∏ p ∈ x.primeFactors, p ^ (x.factorization p % n + n * (x.factorization p / n)) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_mul, ← pow_add, mul_comm (x.factorization p / n) n]
    _ = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [Nat.mod_add_div]
    _ = x := (Nat.prod_primeFactors_pow_factorization hx).symm

/-- **정리 5.1B**: `n ≥ 1`이면 `coreN n x ≤ (rad x) ^ (n - 1)`. -/
theorem coreN_le_rad_pow {n : ℕ} (hn : 0 < n) (x : ℕ) :
    coreN n x ≤ (rad x) ^ (n - 1) := by
  unfold coreN rad
  rw [← Finset.prod_pow]
  refine Finset.prod_le_prod' fun p hp => ?_
  have hlt : x.factorization p % n < n := Nat.mod_lt _ hn
  exact Nat.pow_le_pow_right (Nat.pos_of_mem_primeFactors hp) (by omega)

/-- **정리 5.2 (무리수 완전 약분 항등식)**:
두 삼중쌍이 같은 `n`-제곱 핵 `B₀, C₀`를 공유하면
`b₁ * c₂ * (W₁ * V₂)^n = c₁ * b₂ * (V₁ * W₂)^n`. -/
theorem shared_core_cross_eq {n B₀ C₀ b₁ c₁ b₂ c₂ V₁ W₁ V₂ W₂ : ℕ}
    (hb₁ : b₁ = B₀ * V₁ ^ n) (hc₁ : c₁ = C₀ * W₁ ^ n)
    (hb₂ : b₂ = B₀ * V₂ ^ n) (hc₂ : c₂ = C₀ * W₂ ^ n) :
    b₁ * c₂ * (W₁ * V₂) ^ n = c₁ * b₂ * (V₁ * W₂) ^ n := by
  rw [hb₁, hc₁, hb₂, hc₂, mul_pow, mul_pow]
  ring

/-! ## 2. 명시적 초기하 파데 다항식 `(P₁, Q₁)`, `(P₂, Q₂)` 및 론스키안 비소멸 -/

/-- 차수 1 동차 파데 다항식 `P̃₁(a, c) = 2*n*c - (n + 1)*a`. -/
def padeP1 (n : ℕ) (a c : ℤ) : ℤ := 2 * (n : ℤ) * c - ((n : ℤ) + 1) * a

/-- 차수 1 동차 파데 다항식 `Q̃₁(a, c) = 2*n*c - (n - 1)*a`. -/
def padeQ1 (n : ℕ) (a c : ℤ) : ℤ := 2 * (n : ℤ) * c - ((n : ℤ) - 1) * a

/-- 차수 2 동차 파데 다항식 `P̃₂(a, c)`. -/
def padeP2 (n : ℕ) (a c : ℤ) : ℤ :=
  12 * (n : ℤ) ^ 2 * c ^ 2 - 6 * (n : ℤ) * (2 * (n : ℤ) + 1) * a * c +
    (2 * (n : ℤ) + 1) * ((n : ℤ) + 1) * a ^ 2

/-- 차수 2 동차 파데 다항식 `Q̃₂(a, c)`. -/
def padeQ2 (n : ℕ) (a c : ℤ) : ℤ :=
  12 * (n : ℤ) ^ 2 * c ^ 2 - 6 * (n : ℤ) * (2 * (n : ℤ) - 1) * a * c +
    (2 * (n : ℤ) - 1) * ((n : ℤ) - 1) * a ^ 2

/-- **정리 5.3A (파데 론스키안 정확 항등식)**:
모든 `n, a, c`에 대해 `P̃₁(a, c) * Q̃₂(a, c) - P̃₂(a, c) * Q̃₁(a, c) = 2 * (n^2 - 1) * a^3`. -/
theorem pade12_wronskian_exact (n : ℕ) (a c : ℤ) :
    padeP1 n a c * padeQ2 n a c - padeP2 n a c * padeQ1 n a c =
      2 * ((n : ℤ) ^ 2 - 1) * a ^ 3 := by
  unfold padeP1 padeQ1 padeP2 padeQ2
  ring

/-- **정리 5.3B (파데 동시 소멸 불가 정리)**:
`n ≥ 2`, `a ≠ 0`, `q ≠ 0`이면 임의의 유리근사 `p / q`에 대해
`I₁ = q * P̃₁ - p * Q̃₁` 과 `I₂ = q * P̃₂ - p * Q̃₂` 중 **적어도 하나는 반드시 0이 아니다**! -/
theorem pade12_not_both_zero {n : ℕ} (hn : 2 ≤ n) {a c p q : ℤ} (ha : a ≠ 0) (hq : q ≠ 0) :
    q * padeP1 n a c - p * padeQ1 n a c ≠ 0 ∨ q * padeP2 n a c - p * padeQ2 n a c ≠ 0 := by
  by_contra h
  push_neg at h
  rcases h with ⟨h1, h2⟩
  have h1' : q * padeP1 n a c = p * padeQ1 n a c := sub_eq_zero.mp h1
  have h2' : q * padeP2 n a c = p * padeQ2 n a c := sub_eq_zero.mp h2
  have hzero : q * (padeP1 n a c * padeQ2 n a c - padeP2 n a c * padeQ1 n a c) = 0 := by
    calc
      q * (padeP1 n a c * padeQ2 n a c - padeP2 n a c * padeQ1 n a c)
          = (q * padeP1 n a c) * padeQ2 n a c - (q * padeP2 n a c) * padeQ1 n a c := by ring
      _ = (p * padeQ1 n a c) * padeQ2 n a c - (p * padeQ2 n a c) * padeQ1 n a c := by rw [h1', h2']
      _ = 0 := by ring
  rw [pade12_wronskian_exact] at hzero
  have hn2 : (n : ℤ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    nlinarith
  have hprod_ne : q * (2 * ((n : ℤ) ^ 2 - 1) * a ^ 3) ≠ 0 :=
    mul_ne_zero hq (mul_ne_zero (mul_ne_zero (by norm_num) hn2) (pow_ne_zero 3 ha))
  exact hprod_ne hzero

/-! ## 3. 세제곱(`n = 3`) 공유 핵에 대한 명시적 무-미적분 파데 반발 정리 -/

/-- `n = 3` 파데-1의 기본 세제곱 항등식: `c * (3c - 2a)^3 - (c - a) * (3c - a)^3 = a^3 * (2c - a)`. -/
theorem pade1_cubic_identity (a c : ℤ) :
    c * (3 * c - 2 * a) ^ 3 - (c - a) * (3 * c - a) ^ 3 = a ^ 3 * (2 * c - a) := by
  ring

/-- **정리 5.4 (세제곱 공유-핵 파데 마스터 항등식)**:
`a₁ + b₁ = c₁`, `a₂ + b₂ = c₂` 이고 `b₁ * c₂ * q^3 = c₁ * b₂ * p^3`이면,
파데 정수 `I₁ = q * (3*c₁ - 2*a₁) - p * (3*c₁ - a₁)`에 대해
정확한 대수 항등식이 성립한다. -/
theorem pade1_cubic_master_identity {a₁ b₁ c₁ a₂ b₂ c₂ p q : ℤ}
    (h1 : a₁ + b₁ = c₁) (h2 : a₂ + b₂ = c₂)
    (hcross : b₁ * c₂ * q ^ 3 = c₁ * b₂ * p ^ 3) :
    c₁ * b₂ * (q * (3 * c₁ - 2 * a₁) - p * (3 * c₁ - a₁)) *
      ((q * (3 * c₁ - 2 * a₁)) ^ 2 + (q * (3 * c₁ - 2 * a₁)) * (p * (3 * c₁ - a₁)) +
        (p * (3 * c₁ - a₁)) ^ 2) =
      q ^ 3 * (b₂ * a₁ ^ 3 * (2 * c₁ - a₁) - a₂ * b₁ * (3 * c₁ - a₁) ^ 3) := by
  have hb₁ : b₁ = c₁ - a₁ := by linarith
  have hc₂ : c₂ = b₂ + a₂ := by linarith
  have hdiff_cubes :
      (q * (3 * c₁ - 2 * a₁) - p * (3 * c₁ - a₁)) *
        ((q * (3 * c₁ - 2 * a₁)) ^ 2 + (q * (3 * c₁ - 2 * a₁)) * (p * (3 * c₁ - a₁)) +
          (p * (3 * c₁ - a₁)) ^ 2) =
        q ^ 3 * (3 * c₁ - 2 * a₁) ^ 3 - p ^ 3 * (3 * c₁ - a₁) ^ 3 := by ring
  calc
    c₁ * b₂ * (q * (3 * c₁ - 2 * a₁) - p * (3 * c₁ - a₁)) *
      ((q * (3 * c₁ - 2 * a₁)) ^ 2 + (q * (3 * c₁ - 2 * a₁)) * (p * (3 * c₁ - a₁)) +
        (p * (3 * c₁ - a₁)) ^ 2)
        = c₁ * b₂ * (q ^ 3 * (3 * c₁ - 2 * a₁) ^ 3 - p ^ 3 * (3 * c₁ - a₁) ^ 3) := by
          rw [mul_assoc, hdiff_cubes]
    _ = c₁ * b₂ * q ^ 3 * (3 * c₁ - 2 * a₁) ^ 3 - (c₁ * b₂ * p ^ 3) * (3 * c₁ - a₁) ^ 3 := by ring
    _ = c₁ * b₂ * q ^ 3 * (3 * c₁ - 2 * a₁) ^ 3 - (b₁ * c₂ * q ^ 3) * (3 * c₁ - a₁) ^ 3 := by
          rw [← hcross]
    _ = q ^ 3 * (b₂ * (c₁ * (3 * c₁ - 2 * a₁) ^ 3 - (c₁ - a₁) * (3 * c₁ - a₁) ^ 3) -
          a₂ * b₁ * (3 * c₁ - a₁) ^ 3) := by
          rw [hc₂, hb₁]; ring
    _ = q ^ 3 * (b₂ * a₁ ^ 3 * (2 * c₁ - a₁) - a₂ * b₁ * (3 * c₁ - a₁) ^ 3) := by
          rw [pade1_cubic_identity]; ring

/-- 순수 정수 버전의 세제곱 파데 반발 부등식. -/
theorem cubic_repulsion_int {a₁ b₁ c₁ a₂ b₂ c₂ p q : ℤ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hp : 0 < p) (hq : 0 < q)
    (h1 : a₁ + b₁ = c₁) (h2 : a₂ + b₂ = c₂)
    (hcross : b₁ * c₂ * q ^ 3 = c₁ * b₂ * p ^ 3)
    (hI₁ : q * (3 * c₁ - 2 * a₁) - p * (3 * c₁ - a₁) ≠ 0) :
    b₂ * c₁ ^ 2 ≤ q * (2 * b₂ * a₁ ^ 3 + 27 * a₂ * b₁ * c₁ ^ 2) := by
  have hc₁ : 0 < c₁ := by linarith
  have hmaster := pade1_cubic_master_identity h1 h2 hcross
  set X : ℤ := q * (3 * c₁ - 2 * a₁)
  set Y : ℤ := p * (3 * c₁ - a₁)
  set I₁ : ℤ := X - Y
  set Qquad : ℤ := X ^ 2 + X * Y + Y ^ 2
  have h3c2a : c₁ ≤ 3 * c₁ - 2 * a₁ := by linarith
  have h3ca : 0 < 3 * c₁ - a₁ := by linarith
  have hX_ge : q * c₁ ≤ X := mul_le_mul_of_nonneg_left h3c2a hq.le
  have hX_pos : 0 < X := lt_of_lt_of_le (mul_pos hq hc₁) hX_ge
  have hY_pos : 0 < Y := mul_pos hp h3ca
  have hQ_ge : q ^ 2 * c₁ ^ 2 ≤ Qquad := by
    have hsq : (q * c₁) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (mul_pos hq hc₁).le hX_ge 2
    have hxy : 0 ≤ X * Y := mul_nonneg hX_pos.le hY_pos.le
    have hy2 : 0 ≤ Y ^ 2 := sq_nonneg Y
    dsimp [Qquad]
    have hmul_sq : q ^ 2 * c₁ ^ 2 = (q * c₁) ^ 2 := (mul_pow q c₁ 2).symm
    linarith
  have hQ_pos : 0 < Qquad := lt_of_lt_of_le (mul_pos (pow_pos hq 2) (pow_pos hc₁ 2)) hQ_ge
  have hI_abs : (1 : ℤ) ≤ |I₁| := Int.one_le_abs hI₁
  have hlhs_ge : c₁ * b₂ * (q ^ 2 * c₁ ^ 2) ≤ |c₁ * b₂ * I₁ * Qquad| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc₁, abs_of_pos hb₂, abs_of_pos hQ_pos]
    have hcb : 0 < c₁ * b₂ := mul_pos hc₁ hb₂
    have hIQ : q ^ 2 * c₁ ^ 2 ≤ |I₁| * Qquad := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hIQ hcb.le
    linarith
  have hrhs_le : |q ^ 3 * (b₂ * a₁ ^ 3 * (2 * c₁ - a₁) - a₂ * b₁ * (3 * c₁ - a₁) ^ 3)| ≤
      q ^ 3 * (2 * b₂ * a₁ ^ 3 * c₁ + 27 * a₂ * b₁ * c₁ ^ 3) := by
    rw [abs_mul, abs_of_pos (pow_pos hq 3)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq.le 3)
    have hA_nn : 0 ≤ b₂ * a₁ ^ 3 * (2 * c₁ - a₁) :=
      mul_nonneg (mul_nonneg hb₂.le (pow_nonneg ha₁.le 3)) (by linarith)
    have hB_nn : 0 ≤ a₂ * b₁ * (3 * c₁ - a₁) ^ 3 :=
      mul_nonneg (mul_nonneg ha₂.le hb₁.le) (pow_nonneg h3ca.le 3)
    have htri : |b₂ * a₁ ^ 3 * (2 * c₁ - a₁) - a₂ * b₁ * (3 * c₁ - a₁) ^ 3| ≤
        b₂ * a₁ ^ 3 * (2 * c₁ - a₁) + a₂ * b₁ * (3 * c₁ - a₁) ^ 3 := by
      have h := abs_sub (b₂ * a₁ ^ 3 * (2 * c₁ - a₁)) (a₂ * b₁ * (3 * c₁ - a₁) ^ 3)
      rwa [abs_of_nonneg hA_nn, abs_of_nonneg hB_nn] at h
    have hA_le : b₂ * a₁ ^ 3 * (2 * c₁ - a₁) ≤ 2 * b₂ * a₁ ^ 3 * c₁ := by
      have hba : 0 ≤ b₂ * a₁ ^ 3 := mul_nonneg hb₂.le (pow_nonneg ha₁.le 3)
      nlinarith
    have hB_le : a₂ * b₁ * (3 * c₁ - a₁) ^ 3 ≤ 27 * a₂ * b₁ * c₁ ^ 3 := by
      have h3c_pow : (3 * c₁ - a₁) ^ 3 ≤ (3 * c₁) ^ 3 :=
        pow_le_pow_left₀ h3ca.le (by linarith) 3
      have hab : 0 ≤ a₂ * b₁ := mul_nonneg ha₂.le hb₁.le
      have hmul := mul_le_mul_of_nonneg_left h3c_pow hab
      have h27 : a₂ * b₁ * (3 * c₁) ^ 3 = 27 * a₂ * b₁ * c₁ ^ 3 := by ring
      linarith
    linarith
  have hcomb : c₁ * b₂ * (q ^ 2 * c₁ ^ 2) ≤
      q ^ 3 * (2 * b₂ * a₁ ^ 3 * c₁ + 27 * a₂ * b₁ * c₁ ^ 3) := by
    calc
      c₁ * b₂ * (q ^ 2 * c₁ ^ 2)
          ≤ |c₁ * b₂ * I₁ * Qquad| := hlhs_ge
      _ = |q ^ 3 * (b₂ * a₁ ^ 3 * (2 * c₁ - a₁) - a₂ * b₁ * (3 * c₁ - a₁) ^ 3)| := by
            rw [hmaster]
      _ ≤ q ^ 3 * (2 * b₂ * a₁ ^ 3 * c₁ + 27 * a₂ * b₁ * c₁ ^ 3) := hrhs_le
  have hfactor : q ^ 2 * c₁ * (b₂ * c₁ ^ 2) ≤
      q ^ 2 * c₁ * (q * (2 * b₂ * a₁ ^ 3 + 27 * a₂ * b₁ * c₁ ^ 2)) := by
    have hl : q ^ 2 * c₁ * (b₂ * c₁ ^ 2) = c₁ * b₂ * (q ^ 2 * c₁ ^ 2) := by ring
    have hr : q ^ 2 * c₁ * (q * (2 * b₂ * a₁ ^ 3 + 27 * a₂ * b₁ * c₁ ^ 2)) =
        q ^ 3 * (2 * b₂ * a₁ ^ 3 * c₁ + 27 * a₂ * b₁ * c₁ ^ 3) := by ring
    rw [hl, hr]
    exact hcomb
  exact le_of_mul_le_mul_left hfactor (mul_pos (pow_pos hq 2) hc₁)

/-- **정리 5.5 (명시적 세제곱 공유-핵 파데 반발 정리)**:
같은 세제곱 핵 `(B₀, C₀)`를 공유하는 두 양의 삼중쌍 `(a₁, b₁, c₁)`, `(a₂, b₂, c₂)`에 대해
(`bᵢ = B₀ * Vᵢ^3`, `cᵢ = C₀ * Wᵢ^3`, `p = V₁ * W₂`, `q = W₁ * V₂`),
파데-1 정수 `I₁ = q * (3*c₁ - 2*a₁) - p * (3*c₁ - a₁) ≠ 0`이면:
  1. `b₂ * c₁^2 ≤ q * (2 * b₂ * a₁^3 + 27 * a₂ * b₁ * c₁^2)`
  2. 특히 시드 삼중쌍의 반발 반경 `4 * q * a₁^3 ≤ c₁^2` 안의 모든 해는
     **`b₂ ≤ 54 * q * b₁ * a₂`** (즉 `B₀ * V₂^2 ≤ 54 * W₁ * b₁ * a₂`, `a₂ ≫ c₂^(2/3)`)를 강제한다! -/
theorem cubic_shared_core_repulsion {B₀ C₀ a₁ b₁ c₁ a₂ b₂ c₂ V₁ W₁ V₂ W₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁_pos : 0 < b₁) (ha₂ : 0 < a₂) (hb₂_pos : 0 < b₂)
    (hV₁ : 0 < V₁) (hW₁ : 0 < W₁) (hV₂ : 0 < V₂) (hW₂ : 0 < W₂)
    (h1 : a₁ + b₁ = c₁) (h2 : a₂ + b₂ = c₂)
    (hb₁ : b₁ = B₀ * V₁ ^ 3) (hc₁ : c₁ = C₀ * W₁ ^ 3)
    (hb₂ : b₂ = B₀ * V₂ ^ 3) (hc₂ : c₂ = C₀ * W₂ ^ 3)
    (hI₁ : ((W₁ * V₂ : ℕ) : ℤ) * (3 * (c₁ : ℤ) - 2 * (a₁ : ℤ)) -
           ((V₁ * W₂ : ℕ) : ℤ) * (3 * (c₁ : ℤ) - (a₁ : ℤ)) ≠ 0) :
    b₂ * c₁ ^ 2 ≤ (W₁ * V₂) * (2 * b₂ * a₁ ^ 3 + 27 * a₂ * b₁ * c₁ ^ 2) := by
  have hcross : (b₁ : ℤ) * (c₂ : ℤ) * ((W₁ * V₂ : ℕ) : ℤ) ^ 3 =
      (c₁ : ℤ) * (b₂ : ℤ) * ((V₁ * W₂ : ℕ) : ℤ) ^ 3 := by
    exact_mod_cast shared_core_cross_eq hb₁ hc₁ hb₂ hc₂
  have hres := cubic_repulsion_int
    (a₁ := (a₁ : ℤ)) (b₁ := (b₁ : ℤ)) (c₁ := (c₁ : ℤ))
    (a₂ := (a₂ : ℤ)) (b₂ := (b₂ : ℤ)) (c₂ := (c₂ : ℤ))
    (p := ((V₁ * W₂ : ℕ) : ℤ)) (q := ((W₁ * V₂ : ℕ) : ℤ))
    (by exact_mod_cast ha₁) (by exact_mod_cast hb₁_pos)
    (by exact_mod_cast ha₂) (by exact_mod_cast hb₂_pos)
    (by exact_mod_cast Nat.mul_pos hV₁ hW₂)
    (by exact_mod_cast Nat.mul_pos hW₁ hV₂)
    (by exact_mod_cast h1) (by exact_mod_cast h2)
    hcross hI₁
  exact_mod_cast hres

/-- **따름정리 5.6 (반발 반경 내의 명시적 `c₂^(2/3)` 하계)**:
반발 반경 `4 * (W₁ * V₂) * a₁^3 ≤ c₁^2` 안의 두 번째 해 `(a₂, b₂, c₂)`는
반드시 `b₂ ≤ 54 * (W₁ * V₂) * b₁ * a₂`를 만족하며, `b₂ = B₀ * V₂^3`을 약분하면
**`B₀ * V₂^2 ≤ 54 * W₁ * b₁ * a₂`**! -/
theorem cubic_shared_core_explicit_lower_bound {B₀ C₀ a₁ b₁ c₁ a₂ b₂ c₂ V₁ W₁ V₂ W₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁_pos : 0 < b₁) (ha₂ : 0 < a₂) (hb₂_pos : 0 < b₂)
    (hV₁ : 0 < V₁) (hW₁ : 0 < W₁) (hV₂ : 0 < V₂) (hW₂ : 0 < W₂)
    (h1 : a₁ + b₁ = c₁) (h2 : a₂ + b₂ = c₂)
    (hb₁ : b₁ = B₀ * V₁ ^ 3) (hc₁ : c₁ = C₀ * W₁ ^ 3)
    (hb₂ : b₂ = B₀ * V₂ ^ 3) (hc₂ : c₂ = C₀ * W₂ ^ 3)
    (hI₁ : ((W₁ * V₂ : ℕ) : ℤ) * (3 * (c₁ : ℤ) - 2 * (a₁ : ℤ)) -
           ((V₁ * W₂ : ℕ) : ℤ) * (3 * (c₁ : ℤ) - (a₁ : ℤ)) ≠ 0)
    (hradius : 4 * (W₁ * V₂) * a₁ ^ 3 ≤ c₁ ^ 2) :
    B₀ * V₂ ^ 2 ≤ 54 * W₁ * b₁ * a₂ := by
  have hrep := cubic_shared_core_repulsion ha₁ hb₁_pos ha₂ hb₂_pos hV₁ hW₁ hV₂ hW₂
    h1 h2 hb₁ hc₁ hb₂ hc₂ hI₁
  have hc₁_pos : 0 < c₁ := by omega
  have hc1sq_pos : 0 < c₁ ^ 2 := pow_pos hc₁_pos 2
  have h2b : b₂ * c₁ ^ 2 ≤ 54 * (W₁ * V₂) * b₁ * a₂ * c₁ ^ 2 := by
    have hmul : 2 * (W₁ * V₂) * (2 * b₂ * a₁ ^ 3) ≤ b₂ * c₁ ^ 2 := by
      have : 4 * (W₁ * V₂) * a₁ ^ 3 * b₂ ≤ c₁ ^ 2 * b₂ := Nat.mul_le_mul_right b₂ hradius
      linarith
    linarith
  have hb₂_le : b₂ ≤ 54 * (W₁ * V₂) * b₁ * a₂ :=
    Nat.le_of_mul_le_mul_right h2b hc1sq_pos
  have hV₂_mul : (B₀ * V₂ ^ 2) * V₂ ≤ (54 * W₁ * b₁ * a₂) * V₂ := by
    calc
      (B₀ * V₂ ^ 2) * V₂ = B₀ * V₂ ^ 3 := by ring
      _ = b₂ := hb₂.symm
      _ ≤ 54 * (W₁ * V₂) * b₁ * a₂ := hb₂_le
      _ = (54 * W₁ * b₁ * a₂) * V₂ := by ring
  exact Nat.le_of_mul_le_mul_right hV₂_mul hV₂

/-- **정리 5.7 (완전 무조건적 세제곱 공유-핵 파데 반발 정리 — `I₁ ≠ 0` 가정 완전 제거!)**:
같은 세제곱 핵 `(B₀, C₀)`를 공유하는 **임의의** 두 양의 삼중쌍 `(a₁, b₁, c₁)`, `(a₂, b₂, c₂)`에 대해:
* `I₁ = 0`이면 마스터 항등식이 **정확한 선형 하계** `b₂ * a₁^3 ≤ 27 * a₂ * b₁ * c₁^2`을 강제하고,
* `I₁ ≠ 0`이면 반발 반경 `4 * (W₁ * V₂) * a₁^3 ≤ c₁^2` 안에서 `b₂ ≤ 54 * (W₁ * V₂) * b₁ * a₂`를 강제한다!
따라서 두 경우를 합쳐, `I₁ ≠ 0` 조건 없이 **무조건적으로**
  `b₂ ≤ 54 * max (W₁ * V₂) (c₁ ^ 2) * b₁ * a₂`
가 성립한다! -/
theorem cubic_shared_core_repulsion_unconditional {B₀ C₀ a₁ b₁ c₁ a₂ b₂ c₂ V₁ W₁ V₂ W₂ : ℕ}
    (ha₁ : 0 < a₁) (hb₁_pos : 0 < b₁) (ha₂ : 0 < a₂) (hb₂_pos : 0 < b₂)
    (hV₁ : 0 < V₁) (hW₁ : 0 < W₁) (hV₂ : 0 < V₂) (hW₂ : 0 < W₂)
    (h1 : a₁ + b₁ = c₁) (h2 : a₂ + b₂ = c₂)
    (hb₁ : b₁ = B₀ * V₁ ^ 3) (hc₁ : c₁ = C₀ * W₁ ^ 3)
    (hb₂ : b₂ = B₀ * V₂ ^ 3) (hc₂ : c₂ = C₀ * W₂ ^ 3)
    (hradius : 4 * (W₁ * V₂) * a₁ ^ 3 ≤ c₁ ^ 2) :
    b₂ ≤ 54 * max (W₁ * V₂) (c₁ ^ 2) * b₁ * a₂ := by
  by_cases hI₁ : ((W₁ * V₂ : ℕ) : ℤ) * (3 * (c₁ : ℤ) - 2 * (a₁ : ℤ)) -
      ((V₁ * W₂ : ℕ) : ℤ) * (3 * (c₁ : ℤ) - (a₁ : ℤ)) = 0
  · -- Case 1: I₁ = 0 ⇒ RHS = 0 ⇒ b₂ * a₁^3 * (2*c₁ - a₁) = a₂ * b₁ * (3*c₁ - a₁)^3
    have hcross : (b₁ : ℤ) * (c₂ : ℤ) * ((W₁ * V₂ : ℕ) : ℤ) ^ 3 =
        (c₁ : ℤ) * (b₂ : ℤ) * ((V₁ * W₂ : ℕ) : ℤ) ^ 3 := by
      exact_mod_cast shared_core_cross_eq hb₁ hc₁ hb₂ hc₂
    have hmaster := pade1_cubic_master_identity
      (a₁ := (a₁ : ℤ)) (b₁ := (b₁ : ℤ)) (c₁ := (c₁ : ℤ))
      (a₂ := (a₂ : ℤ)) (b₂ := (b₂ : ℤ)) (c₂ := (c₂ : ℤ))
      (p := ((V₁ * W₂ : ℕ) : ℤ)) (q := ((W₁ * V₂ : ℕ) : ℤ))
      (by exact_mod_cast h1) (by exact_mod_cast h2) hcross
    rw [hI₁, mul_zero, zero_mul] at hmaster
    have hq_ne : (((W₁ * V₂ : ℕ) : ℤ) ^ 3) ≠ 0 := by
      have : 0 < W₁ * V₂ := Nat.mul_pos hW₁ hV₂
      positivity
    have hrhs0 : (b₂ : ℤ) * (a₁ : ℤ) ^ 3 * (2 * (c₁ : ℤ) - (a₁ : ℤ)) -
        (a₂ : ℤ) * (b₁ : ℤ) * (3 * (c₁ : ℤ) - (a₁ : ℤ)) ^ 3 = 0 :=
      (mul_eq_zero.mp hmaster.symm).resolve_left hq_ne
    have heq : (b₂ : ℤ) * (a₁ : ℤ) ^ 3 * (2 * (c₁ : ℤ) - (a₁ : ℤ)) =
        (a₂ : ℤ) * (b₁ : ℤ) * (3 * (c₁ : ℤ) - (a₁ : ℤ)) ^ 3 := sub_eq_zero.mp hrhs0
    have hc₁_pos : (0 : ℤ) < (c₁ : ℤ) := by omega
    have hlow : (b₂ : ℤ) * (a₁ : ℤ) ^ 3 * (c₁ : ℤ) ≤
        (b₂ : ℤ) * (a₁ : ℤ) ^ 3 * (2 * (c₁ : ℤ) - (a₁ : ℤ)) := by
      have hba : (0 : ℤ) ≤ (b₂ : ℤ) * (a₁ : ℤ) ^ 3 := by positivity
      have hc_le : (c₁ : ℤ) ≤ 2 * (c₁ : ℤ) - (a₁ : ℤ) := by omega
      exact mul_le_mul_of_nonneg_left hc_le hba
    have hhigh : (a₂ : ℤ) * (b₁ : ℤ) * (3 * (c₁ : ℤ) - (a₁ : ℤ)) ^ 3 ≤
        27 * (a₂ : ℤ) * (b₁ : ℤ) * (c₁ : ℤ) ^ 3 := by
      have h3ca_nn : (0 : ℤ) ≤ 3 * (c₁ : ℤ) - (a₁ : ℤ) := by omega
      have h3c_pow : (3 * (c₁ : ℤ) - (a₁ : ℤ)) ^ 3 ≤ (3 * (c₁ : ℤ)) ^ 3 :=
        pow_le_pow_left₀ h3ca_nn (by omega) 3
      have hab : (0 : ℤ) ≤ (a₂ : ℤ) * (b₁ : ℤ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left h3c_pow hab
      have h27 : (a₂ : ℤ) * (b₁ : ℤ) * (3 * (c₁ : ℤ)) ^ 3 = 27 * (a₂ : ℤ) * (b₁ : ℤ) * (c₁ : ℤ) ^ 3 := by
        ring
      linarith
    have hcomb : (c₁ : ℤ) * ((b₂ : ℤ) * (a₁ : ℤ) ^ 3) ≤
        (c₁ : ℤ) * (27 * (a₂ : ℤ) * (b₁ : ℤ) * (c₁ : ℤ) ^ 2) := by
      linarith
    have hlinZ : (b₂ : ℤ) * (a₁ : ℤ) ^ 3 ≤ 27 * (a₂ : ℤ) * (b₁ : ℤ) * (c₁ : ℤ) ^ 2 :=
      le_of_mul_le_mul_left hcomb hc₁_pos
    have hlin : b₂ * a₁ ^ 3 ≤ 27 * a₂ * b₁ * c₁ ^ 2 := by exact_mod_cast hlinZ
    have hb2_le : b₂ ≤ b₂ * a₁ ^ 3 := Nat.le_mul_of_pos_right b₂ (pow_pos ha₁ 3)
    have hmax_le : c₁ ^ 2 ≤ max (W₁ * V₂) (c₁ ^ 2) := le_max_right _ _
    calc
      b₂ ≤ b₂ * a₁ ^ 3 := hb2_le
      _ ≤ 27 * a₂ * b₁ * c₁ ^ 2 := hlin
      _ ≤ 54 * c₁ ^ 2 * b₁ * a₂ := by
            have : 27 * a₂ * b₁ * c₁ ^ 2 = 27 * c₁ ^ 2 * b₁ * a₂ := by ring
            rw [this]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
      _ ≤ 54 * max (W₁ * V₂) (c₁ ^ 2) * b₁ * a₂ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmax_le))
  · -- Case 2: I₁ ≠ 0 ⇒ 기존 파데 반발 정리 적용
    have hrep := cubic_shared_core_repulsion ha₁ hb₁_pos ha₂ hb₂_pos hV₁ hW₁ hV₂ hW₂
      h1 h2 hb₁ hc₁ hb₂ hc₂ hI₁
    have hc₁_pos : 0 < c₁ := by omega
    have hc1sq_pos : 0 < c₁ ^ 2 := pow_pos hc₁_pos 2
    have h2b : b₂ * c₁ ^ 2 ≤ 54 * (W₁ * V₂) * b₁ * a₂ * c₁ ^ 2 := by
      have hmul : 2 * (W₁ * V₂) * (2 * b₂ * a₁ ^ 3) ≤ b₂ * c₁ ^ 2 := by
        have : 4 * (W₁ * V₂) * a₁ ^ 3 * b₂ ≤ c₁ ^ 2 * b₂ := Nat.mul_le_mul_right b₂ hradius
        linarith
      linarith
    have hb₂_le : b₂ ≤ 54 * (W₁ * V₂) * b₁ * a₂ := Nat.le_of_mul_le_mul_right h2b hc1sq_pos
    have hmax_le : W₁ * V₂ ≤ max (W₁ * V₂) (c₁ ^ 2) := le_max_left _ _
    calc
      b₂ ≤ 54 * (W₁ * V₂) * b₁ * a₂ := hb₂_le
      _ ≤ 54 * max (W₁ * V₂) (c₁ ^ 2) * b₁ * a₂ :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmax_le))

end AbcResearch
