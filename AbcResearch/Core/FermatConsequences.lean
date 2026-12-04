import AbcResearch.Core.Reductions
import AbcResearch.AbcBounds.PolynomialAbc

/-!
# 모듈 11: 페르마의 마지막 정리 귀결 (다항식 무조건 증명 + 정수 점근 정리)

1. `poly_fermat_last_theorem`:
   우리의 `mason_stothers` 정리로부터 표수 0인 임의의 체 `K` 위의 **다항식 페르마의 마지막 정리**
   (`n ≥ 3`, 서로소 `a^n + b^n = c^n` ⇒ `a, b, c` 모두 상수!)를 단 몇 줄로 무조건 증명한다.
2. `abc_implies_asymptotic_flt`:
   `AbcConjecture`로부터 **정수 점근 페르마의 마지막 정리**
   (`∃ N, ∀ n ≥ N, ∀ x y z > 0, x.Coprime y → x^n + y^n ≠ z^n`)를 완전 증명한다.
-/

open Polynomial Nat

namespace AbcResearch

/-! ## 1. 다항식 페르마의 마지막 정리 (무조건 완전 증명) -/

lemma polyRad_pow_le_natDegree {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {f : K[X]} (hf : f ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (polyRad (f ^ n)).natDegree ≤ f.natDegree := by
  -- f^(n-1) ∣ f^n 이고 (f^n)' = n * f^(n-1) * f' 이므로 f^(n-1) ∣ gcd(f^n, (f^n)') = polyDefect(f^n)
  have hd1 : f ^ (n - 1) ∣ f ^ n := pow_dvd_pow f (by omega)
  have hd2 : f ^ (n - 1) ∣ Polynomial.derivative (f ^ n) := by
    rw [Polynomial.derivative_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
  have hdef : f ^ (n - 1) ∣ polyDefect (f ^ n) :=
    EuclideanDomain.dvd_gcd hd1 hd2
  have hdeg_le : (f ^ (n - 1)).natDegree ≤ (polyDefect (f ^ n)).natDegree :=
    Polynomial.natDegree_le_of_dvd hdef (polyDefect_ne_zero (pow_ne_zero n hf))
  have hsum := natDegree_polyDefect_add_polyRad (pow_ne_zero n hf)
  rw [Polynomial.natDegree_pow] at hdeg_le
  rw [Polynomial.natDegree_pow] at hsum
  have hmul : (n - 1) * f.natDegree + f.natDegree = n * f.natDegree := by
    have : (n - 1 + 1) * f.natDegree = n * f.natDegree := by
      congr 1; omega
    linarith
  omega

/-- **정리 11.1 (다항식 페르마의 마지막 정리 — 무조건 완전 증명)**:
표수 0인 체 `K` 위에서 `n ≥ 3`이고 서로소 비영 다항식 `a, b, c ∈ K[X]`가 `a^n + b^n = c^n`을
만족하면, `a, b, c`는 모두 상수(`natDegree = 0`)이다! -/
theorem poly_fermat_last_theorem {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {a b c : K[X]} {n : ℕ} (hn : 3 ≤ n) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsCoprime a b) (heq : a ^ n + b ^ n = c ^ n) :
    a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0 := by
  by_contra hnot
  have hnc : 0 < (a ^ n).natDegree ∨ 0 < (b ^ n).natDegree ∨ 0 < (c ^ n).natDegree := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
    by_cases ha0 : a.natDegree = 0
    · by_cases hb0 : b.natDegree = 0
      · by_cases hc0 : c.natDegree = 0
        · exact absurd ⟨ha0, hb0, hc0⟩ hnot
        · exact Or.inr (Or.inr (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hc0)))
      · exact Or.inr (Or.inl (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hb0)))
    · exact Or.inl (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero ha0))
  have hcop_pow : IsCoprime (a ^ n) (b ^ n) := (hab.pow_left).pow_right
  have hms := mason_stothers (pow_ne_zero n ha) (pow_ne_zero n hb) (pow_ne_zero n hc)
    hcop_pow heq hnc
  have hac_pow : IsCoprime (a ^ n) (c ^ n) := by
    rw [← heq]; rcases hcop_pow with ⟨u, v, huv⟩; exact ⟨u - v, v, by linear_combination huv⟩
  have hbc_pow : IsCoprime (b ^ n) (c ^ n) := by
    rw [← heq]; rcases hcop_pow with ⟨u, v, huv⟩; exact ⟨v - u, u, by linear_combination huv⟩
  have hrad_split : (polyRad (a ^ n * b ^ n * c ^ n)).natDegree =
      (polyRad (a ^ n)).natDegree + (polyRad (b ^ n)).natDegree + (polyRad (c ^ n)).natDegree := by
    rw [natDegree_polyRad_mul_of_coprime (mul_ne_zero (pow_ne_zero n ha) (pow_ne_zero n hb))
          (pow_ne_zero n hc) (hac_pow.mul_left hbc_pow),
        natDegree_polyRad_mul_of_coprime (pow_ne_zero n ha) (pow_ne_zero n hb) hcop_pow]
  have hra := polyRad_pow_le_natDegree ha (by omega : 1 ≤ n)
  have hrb := polyRad_pow_le_natDegree hb (by omega : 1 ≤ n)
  have hrc := polyRad_pow_le_natDegree hc (by omega : 1 ≤ n)
  rw [hrad_split, Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hms
  set M := max a.natDegree (max b.natDegree c.natDegree)
  have hM_eq : max (n * a.natDegree) (max (n * b.natDegree) (n * c.natDegree)) = n * M := by
    dsimp [M]
    rw [← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left]
  rw [hM_eq] at hms
  have hle_3M : a.natDegree + b.natDegree + c.natDegree ≤ 3 * M := by
    have h1 : a.natDegree ≤ M := le_max_left _ _
    have h2 : b.natDegree ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : c.natDegree ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  have h3M_le_nM : 3 * M ≤ n * M := Nat.mul_le_mul_right M hn
  omega

/-! ## 2. `AbcConjecture` ⇒ 정수 점근 페르마의 마지막 정리 -/

lemma rad_pow_eq {x n : ℕ} (hn : 0 < n) : rad (x ^ n) = rad x := by
  unfold rad
  rw [Nat.primeFactors_pow x hn.ne']

/-- **정리 11.2 (`AbcConjecture` ⇒ 점근 페르마의 마지막 정리)**:
`AbcConjecture`가 성립하면, 충분히 큰 모든 지수 `n ≥ N`에 대해
서로소 양의 정수 `x, y, z`가 `x^n + y^n = z^n`을 만족할 수 없다. -/
theorem abc_implies_asymptotic_flt (habc : AbcConjecture) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      x.Coprime y → x ^ n + y ^ n ≠ z ^ n := by
  rcases habc (1 / 3 : ℝ) (by norm_num) with ⟨K, hKpos, hK⟩
  -- ε = 1/3 ⇒ 1 + ε = 4/3, rad(x^n * y^n * z^n) = rad(xyz) ≤ xyz < z^3
  -- ⇒ z^n < K * (z^3)^(4/3) = K * z^4 ⇒ z^(n - 4) < K.
  -- z ≥ 2 이므로 2^(n - 4) ≤ z^(n - 4) < K ⇒ n < N!
  rcases exists_nat_gt K with ⟨M, hM⟩
  refine ⟨M + 5, fun n hn x y z hx hy hz hcop heq => ?_⟩
  have hn_pos : 0 < n := by omega
  have hcop_pow : (x ^ n).Coprime (y ^ n) := (hcop.pow_left n).pow_right n
  have hlt := hK (x ^ n) (y ^ n) (z ^ n) (pow_pos hx n) (pow_pos hy n) (pow_pos hz n) hcop_pow heq
  -- z ≥ 2 (왜냐하면 x^n ≥ 1, y^n ≥ 1 ⇒ z^n ≥ 2 ⇒ z ≥ 2)
  have hz2 : 2 ≤ z := by
    by_contra hlt2
    have hz1 : z = 1 := by omega
    rw [hz1, one_pow] at heq
    have hx1 : 1 ≤ x ^ n := Nat.one_le_pow n x hx
    have hy1 : 1 ≤ y ^ n := Nat.one_le_pow n y hy
    omega
  have hx_lt_z : x < z := by
    by_contra hge
    push_neg at hge
    have : z ^ n ≤ x ^ n := Nat.pow_le_pow_left hge n
    have : 0 < y ^ n := pow_pos hy n
    omega
  have hy_lt_z : y < z := by
    by_contra hge
    push_neg at hge
    have : z ^ n ≤ y ^ n := Nat.pow_le_pow_left hge n
    have : 0 < x ^ n := pow_pos hx n
    omega
  -- rad(x^n * y^n * z^n) = rad((x * y * z)^n) = rad(x * y * z) ≤ x * y * z ≤ z^3
  have hrad_le : rad (x ^ n * y ^ n * z ^ n) ≤ z ^ 3 := by
    have hmul : x ^ n * y ^ n * z ^ n = (x * y * z) ^ n := by ring
    rw [hmul, rad_pow_eq hn_pos]
    have h1 : rad (x * y * z) ≤ x * y * z :=
      Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hx hy) hz) (rad_dvd _)
    have h2 : x * y * z ≤ z * z * z :=
      Nat.mul_le_mul_right z (Nat.mul_le_mul hx_lt_z.le hy_lt_z.le)
    calc
      rad (x * y * z) ≤ x * y * z := h1
      _ ≤ z * z * z := h2
      _ = z ^ 3 := by ring
  have hRpos : (0 : ℝ) < (rad (x ^ n * y ^ n * z ^ n) : ℝ) := by
    exact_mod_cast rad_pos (x ^ n * y ^ n * z ^ n)
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hR_le_z3 : (rad (x ^ n * y ^ n * z ^ n) : ℝ) ≤ (z : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast hrad_le
  have hRpow : (rad (x ^ n * y ^ n * z ^ n) : ℝ) ^ (1 + (1 / 3 : ℝ)) ≤ (z : ℝ) ^ (4 : ℕ) := by
    calc
      (rad (x ^ n * y ^ n * z ^ n) : ℝ) ^ (1 + (1 / 3 : ℝ))
          ≤ ((z : ℝ) ^ (3 : ℕ)) ^ (1 + (1 / 3 : ℝ)) :=
        Real.rpow_le_rpow hRpos.le hR_le_z3 (by norm_num)
      _ = (z : ℝ) ^ ((3 : ℝ) * (1 + (1 / 3 : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hzR.le]
        norm_num
      _ = (z : ℝ) ^ (4 : ℕ) := by
        norm_num
  have hzn_lt : (z : ℝ) ^ n < K * (z : ℝ) ^ (4 : ℕ) := by
    have hcast : ((z ^ n : ℕ) : ℝ) = (z : ℝ) ^ n := by push_cast; rfl
    rw [hcast] at hlt
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hRpow hKpos.le)
  have hn_split : (z : ℝ) ^ n = (z : ℝ) ^ (n - 4) * (z : ℝ) ^ (4 : ℕ) := by
    rw [← pow_add]; congr 1; omega
  rw [hn_split] at hzn_lt
  have hzn4_lt_K : (z : ℝ) ^ (n - 4) < K :=
    lt_of_mul_lt_mul_right hzn_lt (pow_nonneg hzR.le 4)
  have h2_le_zn4 : (M : ℝ) < (z : ℝ) ^ (n - 4) := by
    have h1 : M < 2 ^ (n - 4) := by
      have hlt_exp : n - 4 < 2 ^ (n - 4) := Nat.lt_two_pow_self
      omega
    have h2 : 2 ^ (n - 4) ≤ z ^ (n - 4) := Nat.pow_le_pow_left hz2 (n - 4)
    have h3 : M < z ^ (n - 4) := lt_of_lt_of_le h1 h2
    exact_mod_cast h3
  linarith

end AbcResearch
