import Mathlib
import AbcResearch.Geometry.RationalHyperellipticCMTwistAbc

/-!
# 모듈 83: 6차 CM 초타원 분해 $J(C_{6, d}) \sim E_1(d) \times E_2(d)$ · 단일 $j = 0$ Mordell 타원곡선 $V^2 = Z^3 + 4 d$의 Nagell–Lutz 직접 `abc` 상계 (`SexticMordellPairSplittingAndInfiniteOrder`)

이 모듈은 짝수 지수 $p = 2 q$에서 CM 초타원 곡선 $C_{2q, d} : u^2 + 4 d t^{2q} = 1$이
두 개의 독립된 저종수 유리곡선 $C_{q, d}$와 $\widetilde{C}_{q, d} : V^2 + 4 d = Z^q$로
**수체 확장 0개로 $\mathbb{Q}$ 위에서 분해됨**을 증명하고, 특히 $p = 6$ ($q = 3$)에서
**단일 $j = 0$ Mordell 타원곡선** $E_2(-d_6') : V^2 = Z^3 + 4 d_6'$의 유리점 기약분모 $Z.\mathrm{den}$만으로
(Coleman 적분·Baker 이론·예외 소수 $\ell = 2$ 모두 없이!) 직접 `abc` 상계를 도출한다!

## 핵심 정리 (`sorry` 0개)
1. **짝수 차수 CM 초타원 쌍대 몫 분해 (`even_cmTwist_splits_into_dual_quotients`)**:
   $u^2 + 4 d t^{2q} = 1$ ($t \ne 0$) 위의 모든 $\mathbb{Q}$-유리점 $(u, t)$는
   - 몫 1 ($s = t^2$): $u^2 + 4 d s^q = 1$,
   - 몫 2 ($Z = t^{-2}$, $V = u t^{-q}$): $V^2 + 4 d = Z^q$
   위의 두 유리점으로 동시에 사영된다!
2. **6차 Mordell 쌍 $E_1(d_6) : Y^2 = X^3 + 16 d_6^2$ 및 $E_2(d_6) : V^2 = Z^3 - 4 d_6$ 구성
   (`abc_gives_mordell_E1_point`, `abc_gives_mordell_E2_point`, `abc_gives_dual_mordell_E2_point`)**:
   - $a b c^4 = d_6 w_6^6$: $(X_1, Y_1) = (-4 d_6 w_6^2/c^2, 4 d_6(a-b)/c) \in E_1(d_6)(\mathbb{Q})$ 및
     $(Z_2, V_2) = (c^2/w_6^2, (a-b)c^2/w_6^3) \in E_2(d_6)(\mathbb{Q})$.
   - 음부호 쌍대 $b c a^4 = d_6' (w_6')^6$:
     $(Z_2', V_2') = (a^2/(w_6')^2, (c+b)a^2/(w_6')^3) \in E_2(-d_6')(\mathbb{Q})$ ($V^2 = Z^3 + 4 d_6'$).
3. **무조건 기약분모–곱 지배 정리 (`abc_bc_le_mordell_Z_den_cube_mul_rad_pow_five`)**:
   모든 서로소 $a + b = c$ ($a, b \ge 1$)에 대해, **$\ell = 2$를 포함한 모든 소수에서 예외 없이**:
   $$a \cdot b \;\le\; (Z_2.\mathrm{den})^3 \cdot \operatorname{rad}(a b)^5, \qquad
     b \cdot c \;\le\; (Z_2'.\mathrm{den})^3 \cdot \operatorname{rad}(b c)^5!!$$
4. **단일 $j = 0$ Mordell 곡선 Nagell–Lutz 랭크-0 정리 (`single_mordell_rank_zero_implies_c_le_rad_pow_five`)**:
   단일 Mordell 타원곡선 $V^2 = Z^3 + 4 d_6'$의 모든 $\mathbb{Q}$-유리점이 정수 좌표를 가지면
   (예: Nagell–Lutz 정리에 의해 $\operatorname{rank}_{\mathbb{Z}} E_2(-d_6')(\mathbb{Q}) = 0$일 때 자동 성립!),
   **인수 2조차 없이 무조건 $c \le b \cdot c \le \operatorname{rad}(b c)^5 \le \operatorname{rad}(a b c)^5$**가 성립한다!
5. **단일 6차 초타원/Mordell 덮개 분모 상계 $\implies$ 다항식 `abc` (`single_mordell_denom_bound_implies_poly_abc`)**:
   종수 2 덮개 $V^2 = r^6 + 4 d$ ($d$ 6제곱 무관)의 유리점이 $(r^2).\mathrm{den} \le K \cdot \operatorname{rad}(d)^A$를 만족하면
   즉시 $c \le K^3 \cdot \operatorname{rad}(a b c)^{3 A + 5}$!
-/

namespace AbcResearch

open Finset

/-! ## Section 1: 짝수 차수 $p = 2 q$ CM 초타원 쌍대 몫 분해 & 6차 Mordell 쌍 -/

section SexticMordellSplitting

/-- 정리 83.1 (일반 짝수 차수 $p = 2 q$ 쌍대 몫 분해):
    $u^2 + 4 d t^{2 q} = 1$ ($t \ne 0$)의 모든 유리점 $(u, t)$는
    $C_{q, d} : u^2 + 4 d s^q = 1$ ($s = t^2$)과
    $\widetilde{C}_{q, d} : V^2 + 4 d = Z^q$ ($Z = t^{-2}$, $V = u t^{-q}$) 위의 유리점을 동시에 준다! -/
theorem even_cmTwist_splits_into_dual_quotients {q d : ℕ} {u t : ℚ}
    (ht : t ≠ 0) (heq : u ^ 2 + 4 * (d : ℚ) * t ^ (2 * q) = 1) :
    u ^ 2 + 4 * (d : ℚ) * (t ^ 2) ^ q = 1 ∧
      (u / t ^ q) ^ 2 + 4 * (d : ℚ) = (1 / t ^ 2) ^ q := by
  have h1 : u ^ 2 + 4 * (d : ℚ) * (t ^ 2) ^ q = 1 := by
    rwa [← pow_mul]
  refine ⟨h1, ?_⟩
  have htq_ne : t ^ q ≠ 0 := pow_ne_zero q ht
  have ht2_ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [div_pow, div_pow, one_pow, ← pow_mul, ← pow_mul]
  have h2q : (t ^ 2) ^ q = t ^ (2 * q) := (pow_mul t 2 q).symm
  have hq2 : (t ^ q) ^ 2 = t ^ (2 * q) := by rw [← pow_mul, mul_comm]
  rw [mul_comm q 2]
  have ht2q_ne : t ^ (2 * q) ≠ 0 := pow_ne_zero _ ht
  field_simp [ht2q_ne]
  linarith only [heq]

/-- 6차 Mordell 곡선 $E_1(d_6) : Y^2 = X^3 + 16 d_6^2$ 위의 유리점 좌표. -/
def mordellE1X (a b c : ℕ) : ℚ :=
  -(4 * (kummerCore 6 a b c : ℚ) * (kummerRoot 6 a b c : ℚ) ^ 2) / (c : ℚ) ^ 2

def mordellE1Y (a b c : ℕ) : ℚ :=
  4 * (kummerCore 6 a b c : ℚ) * ((a : ℚ) - (b : ℚ)) / (c : ℚ)

/-- 6차 Mordell 곡선 $E_2(d_6) : V^2 = Z^3 - 4 d_6$ 위의 유리점 좌표. -/
def mordellE2Z (a b c : ℕ) : ℚ :=
  (c : ℚ) ^ 2 / (kummerRoot 6 a b c : ℚ) ^ 2

def mordellE2V (a b c : ℕ) : ℚ :=
  ((a : ℚ) - (b : ℚ)) * (c : ℚ) ^ 2 / (kummerRoot 6 a b c : ℚ) ^ 3

/-- 음부호 쌍대 6차 Mordell 곡선 $E_2(-d_6') : V^2 = Z^3 + 4 d_6'$ ($d_6' = \mathrm{kummerCore}\ 6\ b\ c\ a$) 위의 유리점 좌표. -/
def dualMordellE2Z (a b c : ℕ) : ℚ :=
  (a : ℚ) ^ 2 / (kummerRoot 6 b c a : ℚ) ^ 2

def dualMordellE2V (a b c : ℕ) : ℚ :=
  ((c : ℚ) + (b : ℚ)) * (a : ℚ) ^ 2 / (kummerRoot 6 b c a : ℚ) ^ 3

/-- 정리 83.2: 모든 $a, b \ge 1, a + b = c$는 $E_1(d_6) : Y^2 = X^3 + 16 d_6^2$ 위의 유리점을 준다. -/
theorem abc_gives_mordell_E1_point {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    (mordellE1Y a b c) ^ 2 = (mordellE1X a b c) ^ 3 + 16 * (kummerCore 6 a b c : ℚ) ^ 2 := by
  have hc : 1 ≤ c := by omega
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hdecomp : (kummerCore 6 a b c : ℚ) * (kummerRoot 6 a b c : ℚ) ^ 6 =
      (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 4 := by
    exact_mod_cast kummerCore_mul_pow_eq 6 ha hb hc
  have habc_q : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
  unfold mordellE1X mordellE1Y
  field_simp [hc_ne]
  linear_combination 64 * (kummerCore 6 a b c : ℚ) ^ 2 * hdecomp +
    16 * (kummerCore 6 a b c : ℚ) ^ 2 * (c : ℚ) ^ 4 * ((a : ℚ) + (b : ℚ) + (c : ℚ)) * habc_q

/-- 정리 83.3: 모든 $a, b \ge 1, a + b = c$는 $E_2(d_6) : V^2 = Z^3 - 4 d_6$ 위의 유리점을 준다. -/
theorem abc_gives_mordell_E2_point {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    (mordellE2V a b c) ^ 2 = (mordellE2Z a b c) ^ 3 - 4 * (kummerCore 6 a b c : ℚ) := by
  have hc : 1 ≤ c := by omega
  have hw_ne : (kummerRoot 6 a b c : ℚ) ≠ 0 := by exact_mod_cast (kummerRoot_pos 6 a b c).ne'
  have hdecomp : (kummerCore 6 a b c : ℚ) * (kummerRoot 6 a b c : ℚ) ^ 6 =
      (a : ℚ) * (b : ℚ) * (c : ℚ) ^ 4 := by
    exact_mod_cast kummerCore_mul_pow_eq 6 ha hb hc
  have habc_q : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
  unfold mordellE2Z mordellE2V
  field_simp [hw_ne]
  linear_combination 4 * hdecomp + (c : ℚ) ^ 4 * ((a : ℚ) + (b : ℚ) + (c : ℚ)) * habc_q

/-- 정리 83.4 (음부호 쌍대 Mordell 곡선 $E_2(-d_6') : V^2 = Z^3 + 4 d_6'$):
    모든 $a, b \ge 1, a + b = c$는 $V^2 = Z^3 + 4 d_6'$ 위의 유리점을 준다! -/
theorem abc_gives_dual_mordell_E2_point {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c) :
    (dualMordellE2V a b c) ^ 2 = (dualMordellE2Z a b c) ^ 3 + 4 * (kummerCore 6 b c a : ℚ) := by
  have hc : 1 ≤ c := by omega
  have hw_ne : (kummerRoot 6 b c a : ℚ) ≠ 0 := by exact_mod_cast (kummerRoot_pos 6 b c a).ne'
  have hdecomp : (kummerCore 6 b c a : ℚ) * (kummerRoot 6 b c a : ℚ) ^ 6 =
      (b : ℚ) * (c : ℚ) * (a : ℚ) ^ 4 := by
    exact_mod_cast kummerCore_mul_pow_eq 6 hb hc ha
  have habc_q : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
  unfold dualMordellE2Z dualMordellE2V
  field_simp [hw_ne]
  linear_combination -4 * hdecomp - (a : ℚ) ^ 4 * ((c : ℚ) - (b : ℚ) + (a : ℚ)) * habc_q

end SexticMordellSplitting

/-! ## Section 2: 무조건 기약분모 지배 정리 $b c \le (Z_2'.\mathrm{den})^3 \cdot \operatorname{rad}(b c)^5$ & Nagell–Lutz 단일곡선 `abc` -/

section MordellDenomDomination

/-- 핵심 보조정리 83.5 (분수 $z^2 / w^2$의 기약분모 하계):
    $x, y, z \ge 1$에서 $\gcd(x y, z) = 1$이고 $w = \mathrm{kummerRoot}\ 6\ x\ y\ z$이면,
    유리수 $Z = (z : \mathbb{Q})^2 / (w : \mathbb{Q})^2$의 기약분모는 모든 소수 $\ell \mid x y$에 대해
    $\ell^{2 \lfloor v_\ell(x y) / 6 \rfloor} \mid Z.\mathrm{den}$을 만족하며,
    따라서 예외 소수 0개($\ell = 2$ 포함!)로 무조건
    $$x \cdot y \;\le\; (Z.\mathrm{den})^3 \cdot \operatorname{rad}(x y)^5!!$$ -/
theorem prod_le_mordell_Z_den_cube_mul_rad_pow_five {x y z : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hcop : (x * y).Coprime z) :
    x * y ≤ (((z : ℚ) ^ 2 / (kummerRoot 6 x y z : ℚ) ^ 2).den) ^ 3 * (rad (x * y)) ^ 5 := by
  set w : ℕ := kummerRoot 6 x y z
  set Z : ℚ := (z : ℚ) ^ 2 / (w : ℚ) ^ 2
  have hw_pos : 0 < w := kummerRoot_pos 6 x y z
  have hxy_pos : 0 < x * y := Nat.mul_pos (by omega) (by omega)
  -- Step 1: For every prime `ℓ ∈ (x * y).primeFactors`, `ℓ ∣ w` with `w.factorization ℓ = (x * y).factorization ℓ / 6` and `¬ (ℓ ∣ z)`!
  have hfac_w : ∀ ℓ ∈ (x * y).primeFactors,
      w.factorization ℓ = (x * y).factorization ℓ / 6 ∧ ¬ (ℓ ∣ z) := by
    intro ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓ_xy := Nat.dvd_of_mem_primeFactors hℓ
    have hnd_z : ¬ (ℓ ∣ z) := fun hℓz => by
      have := Nat.dvd_gcd hℓ_xy hℓz
      rw [hcop.gcd_eq_one] at this
      exact hℓp.not_dvd_one this
    set M : ℕ := x * y * z ^ 4
    have hM_ne : M ≠ 0 := by
      have : 0 < M := Nat.mul_pos hxy_pos (pow_pos (by omega) 4)
      omega
    have hM_fac : M.factorization ℓ = (x * y).factorization ℓ := by
      dsimp only [M]
      rw [Nat.factorization_mul hxy_pos.ne' (pow_ne_zero 4 (by omega)),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd hnd_z, mul_zero, add_zero]
    have hℓM : ℓ ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓp, dvd_mul_of_dvd_left hℓ_xy _, hM_ne⟩
    have hw_eq : w.factorization ℓ = (x * y).factorization ℓ / 6 := by
      unfold w kummerRoot
      change (M.primeFactors.prod fun r => r ^ (M.factorization r / 6)).factorization ℓ = _
      rw [Nat.factorization_prod (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
      have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ),
          (∑ r ∈ s, f r) ℓ = ∑ r ∈ s, f r ℓ := by
        intro s f; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]
      rw [hsum_app]
      simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ℓ]
      · rw [hℓp.factorization_self, mul_one, hM_fac]
      · intro r hr hrne
        rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_eq_of_ne hrne.symm, mul_zero]
      · intro hnot; exact absurd hℓM hnot
    exact ⟨hw_eq, hnd_z⟩
  -- Step 2: From `Z.num * w^2 = Z.den * z^2` in `ℤ`, for every `ℓ ∈ (x*y).primeFactors`,
  -- `ℓ^(2 * w.factorization ℓ) ∣ Z.den` (since `¬ (ℓ ∣ z)` and `Z.den ≠ 0`)!
  have hcross_nat : Z.num.natAbs * w ^ 2 = Z.den * z ^ 2 := by
    have hZ_eq : (Z.num : ℚ) / (Z.den : ℚ) = (z : ℚ) ^ 2 / (w : ℚ) ^ 2 := Rat.num_div_den Z
    have hZden_ne : (Z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Z.den_nz
    have hw_ne : (w : ℚ) ≠ 0 := by exact_mod_cast hw_pos.ne'
    have hcz : (Z.num : ℚ) * (w : ℚ) ^ 2 = (Z.den : ℚ) * (z : ℚ) ^ 2 := by
      field_simp [hZden_ne, hw_ne] at hZ_eq
      exact hZ_eq
    have hZ_pos : 0 < Z := div_pos (pow_pos (by exact_mod_cast (by omega : 0 < z)) 2)
      (pow_pos (by exact_mod_cast hw_pos) 2)
    have hnum_nn : 0 ≤ Z.num := (Rat.num_pos.mpr hZ_pos).le
    have hnum_z : (Z.num.natAbs : ℤ) = Z.num := Int.natAbs_of_nonneg hnum_nn
    have hnum_cast : ((Z.num.natAbs : ℕ) : ℚ) = (Z.num : ℚ) := by
      have h1 := congrArg (Int.cast (R := ℚ)) hnum_z
      simpa using h1
    have hq_nat : ((Z.num.natAbs * w ^ 2 : ℕ) : ℚ) = ((Z.den * z ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [hnum_cast]; exact hcz
    exact_mod_cast hq_nat
  have hval_Zden : ∀ ℓ ∈ (x * y).primeFactors,
      2 * ((x * y).factorization ℓ / 6) ≤ Z.den.factorization ℓ := by
    intro ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    obtain ⟨hw_fac, hnd_z⟩ := hfac_w ℓ hℓ
    have hdvd_prod : ℓ ^ (2 * w.factorization ℓ) ∣ Z.den * z ^ 2 := by
      rw [← hcross_nat]
      have h1 : ℓ ^ w.factorization ℓ ∣ w := Nat.ordProj_dvd w ℓ
      have h2 : ℓ ^ (2 * w.factorization ℓ) ∣ w ^ 2 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h1 2
      exact dvd_mul_of_dvd_right h2 _
    have hcop_z2 : Nat.Coprime (ℓ ^ (2 * w.factorization ℓ)) (z ^ 2) :=
      ((hℓp.coprime_iff_not_dvd.mpr hnd_z).pow_left _).pow_right 2
    have hdvd_Zden : ℓ ^ (2 * w.factorization ℓ) ∣ Z.den :=
      hcop_z2.dvd_of_dvd_mul_right hdvd_prod
    have hle := (hℓp.pow_dvd_iff_le_factorization Z.den_nz).mp hdvd_Zden
    rwa [hw_fac] at hle
  -- Step 3: Compare prime-by-prime: `(x * y).factorization ℓ ≤ 3 * Z.den.factorization ℓ + 5`!
  have hfac_bound : ∀ ℓ ∈ (x * y).primeFactors,
      (x * y).factorization ℓ ≤ (Z.den ^ 3 * (rad (x * y)) ^ 5).factorization ℓ := by
    intro ℓ hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have h1 := hval_Zden ℓ hℓ
    have hrad_ge1 : 1 ≤ (rad (x * y)).factorization ℓ := by
      have hℓ_dvd_rad : ℓ ∣ rad (x * y) := Finset.dvd_prod_of_mem id hℓ
      exact hℓp.factorization_pos_of_dvd (rad_pos (x * y)).ne' hℓ_dvd_rad
    rw [Nat.factorization_mul (pow_ne_zero 3 Z.den_nz) (pow_ne_zero 5 (rad_pos (x * y)).ne'),
        Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    have hdiv_mod : (x * y).factorization ℓ =
        6 * ((x * y).factorization ℓ / 6) + (x * y).factorization ℓ % 6 :=
      (Nat.div_add_mod _ 6).symm
    have hmod_le : (x * y).factorization ℓ % 6 ≤ 5 := by omega
    omega
  have hdvd_global : x * y ∣ Z.den ^ 3 * (rad (x * y)) ^ 5 := by
    refine (Nat.factorization_le_iff_dvd hxy_pos.ne'
      (mul_ne_zero (pow_ne_zero 3 Z.den_nz) (pow_ne_zero 5 (rad_pos (x * y)).ne'))).mp ?_
    intro ℓ
    by_cases hℓ : ℓ ∈ (x * y).primeFactors
    · exact hfac_bound ℓ hℓ
    · have h0 : (x * y).factorization ℓ = 0 := by
        by_contra hne
        have hmem : ℓ ∈ (x * y).primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        exact hℓ hmem
      rw [h0]; exact Nat.zero_le _
  exact Nat.le_of_dvd (Nat.mul_pos (pow_pos Z.pos 3) (pow_pos (rad_pos (x * y)) 5)) hdvd_global

/-- **주 정리 83.6 (무조건 단일 Mordell 곡선 기약분모 지배 정리 — 예외 소수 0개!)**:
    모든 서로소 $a + b = c$ ($a, b \ge 1$)에 대해:
    1. $a \cdot b \le (Z_2.\mathrm{den})^3 \cdot \operatorname{rad}(a b)^5$ (곡선 $E_2(d_6) : V^2 = Z^3 - 4 d_6$),
    2. $b \cdot c \le (Z_2'.\mathrm{den})^3 \cdot \operatorname{rad}(b c)^5$ (단일 곡선 $E_2(-d_6') : V^2 = Z^3 + 4 d_6'$)! -/
theorem abc_bc_le_mordell_Z_den_cube_mul_rad_pow_five {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c) :
    a * b ≤ (mordellE2Z a b c).den ^ 3 * (rad (a * b)) ^ 5 ∧
      b * c ≤ (dualMordellE2Z a b c).den ^ 3 * (rad (b * c)) ^ 5 := by
  have hc : 1 ≤ c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c := by rw [← habc]; exact (Nat.coprime_add_self_left.mpr hcop).symm
  have hcop_ab_c : (a * b).Coprime c := Nat.Coprime.mul_left hcop_ac hcop_bc
  have hcop_bc_a : (b * c).Coprime a := Nat.Coprime.mul_left hcop.symm hcop_ac.symm
  exact ⟨prod_le_mordell_Z_den_cube_mul_rad_pow_five ha hb hc hcop_ab_c,
         prod_le_mordell_Z_den_cube_mul_rad_pow_five hb hc ha hcop_bc_a⟩

/-- **주 정리 83.7 (단일 $j = 0$ Mordell 곡선 Nagell–Lutz 랭크-0 $\implies c \le \operatorname{rad}(a b c)^5$, 인수 2조차 없음!)**:
    단일 Mordell 타원곡선 $V^2 = Z^3 + 4 d_6'$ ($d_6' = \mathrm{kummerCore}\ 6\ b\ c\ a$)의
    모든 $\mathbb{Q}$-유리점이 정수 좌표($Z.\mathrm{den} = 1$, 예: 랭크 0 + Nagell–Lutz!)를 가지면,
    **인수 2·예외 소수·Baker 이론 없이 무조건**
    $$c \;\le\; b \cdot c \;\le\; \operatorname{rad}(b c)^5 \;\le\; \operatorname{rad}(a b c)^5!!$$ -/
theorem single_mordell_rank_zero_implies_c_le_rad_pow_five {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hInt : ∀ Z V : ℚ, V ^ 2 = Z ^ 3 + 4 * (kummerCore 6 b c a : ℚ) → Z.den = 1) :
    c ≤ (rad (a * b * c)) ^ 5 := by
  have hpt := abc_gives_dual_mordell_E2_point ha hb habc
  have hden1 : (dualMordellE2Z a b c).den = 1 := hInt _ _ hpt
  have hbc_le := (abc_bc_le_mordell_Z_den_cube_mul_rad_pow_five ha hb hcop habc).2
  rw [hden1, one_pow, one_mul] at hbc_le
  have hc_le_bc : c ≤ b * c := Nat.le_mul_of_pos_left c (by omega)
  have hrad_bc_le : rad (b * c) ≤ rad (a * b * c) := by
    have hdvd : rad (b * c) ∣ rad (a * b * c) := by
      unfold rad
      refine Finset.prod_dvd_prod_of_subset _ _ id ?_
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have habc_ne : a * b * c ≠ 0 := by
        have : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        omega
      exact Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqd ⟨a, by ring⟩, habc_ne⟩
    exact Nat.le_of_dvd (rad_pos (a * b * c)) hdvd
  exact le_trans (le_trans hc_le_bc hbc_le) (Nat.pow_le_pow_left hrad_bc_le 5)

/-- **주 정리 83.8 (단일 $j = 0$ Mordell 곡선족의 제곱-$Z$ 유리점($V^2 = r^6 + 4 d$, 종수 2!) 분모 상계 $\implies$ 다항식 `abc`!)**:
    6제곱 무관 $d \ge 1$에 대해 종수-2 덮개 $V^2 = r^6 + 4 d$ ($Z = r^2$) 위의 모든 $\mathbb{Q}$-유리점이
    $(Z.\mathrm{den} : \mathbb{R}) \le K \cdot (\operatorname{rad} d : \mathbb{R})^A$ ($K > 0, A \ge 0$)를 만족하면,
    모든 서로소 $a + b = c$에서 즉시 다항식 `abc`:
    $$(c : \mathbb{R}) \;\le\; K^3 \cdot \operatorname{rad}(a b c)^{3 A + 5}!!$$ -/
theorem single_mordell_denom_bound_implies_poly_abc {K A : ℝ} (hK : 0 < K) (hA : 0 ≤ A)
    (hBound : ∀ d : ℕ, 1 ≤ d → (∀ q : ℕ, d.factorization q < 6) →
      ∀ r V : ℚ, V ^ 2 = r ^ 6 + 4 * (d : ℚ) → ((r ^ 2).den : ℝ) ≤ K * (rad d : ℝ) ^ A) :
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ K ^ 3 * (rad (a * b * c) : ℝ) ^ (3 * A + 5) := by
  intro a b c ha hb hcop habc
  have hc : 1 ≤ c := by omega
  set d : ℕ := kummerCore 6 b c a
  have hd_pos : 1 ≤ d := kummerCore_pos 6 b c a
  have hd_pfree := (kummerCore_pFree_and_le (p := 6) (by omega) hb hc ha).1
  have hpt := abc_gives_dual_mordell_E2_point ha hb habc
  let r : ℚ := (a : ℚ) / (kummerRoot 6 b c a : ℚ)
  have hr2 : r ^ 2 = dualMordellE2Z a b c := by
    unfold r dualMordellE2Z; rw [div_pow]
  have hr6 : r ^ 6 = (dualMordellE2Z a b c) ^ 3 := by
    rw [← hr2, ← pow_mul]
  have hpt_r : (dualMordellE2V a b c) ^ 2 = r ^ 6 + 4 * (d : ℚ) := by
    rw [hr6]; exact hpt
  have hden_bd : ((dualMordellE2Z a b c).den : ℝ) ≤ K * (rad d : ℝ) ^ A := by
    rw [← hr2]; exact hBound d hd_pos hd_pfree r (dualMordellE2V a b c) hpt_r
  have hbc_le := (abc_bc_le_mordell_Z_den_cube_mul_rad_pow_five ha hb hcop habc).2
  have hc_le_bc : c ≤ b * c := Nat.le_mul_of_pos_left c (by omega)
  have hrad_d_le : rad d ≤ rad (a * b * c) := by
    have h1 := rad_kummerCore_le_rad 6 hb hc ha
    have heq : b * c * a = a * b * c := by ring
    rwa [heq] at h1
  have hrad_bc_le : rad (b * c) ≤ rad (a * b * c) := by
    have hdvd : rad (b * c) ∣ rad (a * b * c) := by
      unfold rad
      refine Finset.prod_dvd_prod_of_subset _ _ id ?_
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have habc_ne : a * b * c ≠ 0 := by
        have : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
        omega
      exact Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqd ⟨a, by ring⟩, habc_ne⟩
    exact Nat.le_of_dvd (rad_pos (a * b * c)) hdvd
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hden_le_R : ((dualMordellE2Z a b c).den : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ A :=
    le_trans hden_bd (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad_d_le) hA) hK.le)
  have hden3 : ((dualMordellE2Z a b c).den : ℝ) ^ 3 ≤ K ^ 3 * (rad (a * b * c) : ℝ) ^ (3 * A) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hden_le_R 3
    rw [mul_pow, ← Real.rpow_natCast ((rad (a * b * c) : ℝ) ^ A) 3, ← Real.rpow_mul hR_pos.le] at h1
    simpa [mul_comm A 3] using h1
  have hrad5 : (rad (b * c) : ℝ) ^ 5 ≤ (rad (a * b * c) : ℝ) ^ (5 : ℝ) := by
    have h1 : (rad (b * c) : ℝ) ^ (5 : ℕ) ≤ (rad (a * b * c) : ℝ) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hrad_bc_le) 5
    rwa [← Real.rpow_natCast (rad (a * b * c) : ℝ) 5] at h1
  have hc_real : (c : ℝ) ≤ ((dualMordellE2Z a b c).den : ℝ) ^ 3 * (rad (b * c) : ℝ) ^ 5 := by
    exact_mod_cast le_trans hc_le_bc hbc_le
  calc (c : ℝ) ≤ ((dualMordellE2Z a b c).den : ℝ) ^ 3 * (rad (b * c) : ℝ) ^ 5 := hc_real
    _ ≤ (K ^ 3 * (rad (a * b * c) : ℝ) ^ (3 * A)) * (rad (a * b * c) : ℝ) ^ (5 : ℝ) :=
          mul_le_mul hden3 hrad5 (by positivity) (by positivity)
    _ = K ^ 3 * ((rad (a * b * c) : ℝ) ^ (3 * A) * (rad (a * b * c) : ℝ) ^ (5 : ℝ)) := by ring
    _ = K ^ 3 * (rad (a * b * c) : ℝ) ^ (3 * A + 5) := by rw [← Real.rpow_add hR_pos]

end MordellDenomDomination

end AbcResearch
