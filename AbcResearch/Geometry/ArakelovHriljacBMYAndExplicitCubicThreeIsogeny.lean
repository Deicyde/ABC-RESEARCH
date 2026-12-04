import Mathlib
import AbcResearch.Geometry.CubicTwistBijectionAndFreySerreLevelBridge

/-!
# 모듈 87: 3차 CM 곡선 $E^{(3)}(d)$의 명시적 $\mathbb{Q}$-유리 3-동종사상·쌍대 3-동종사상 세제곱 강하 · Arakelov–Hriljac 높이 항등식 & Parshin 산술 Bogomolov–Miyaoka–Yau $\implies$ 완전 `AbcConjecture` (`ArakelovHriljacBMYAndExplicitCubicThreeIsogeny`)

이 모듈은 두 개의 정밀한 산술기하 엔진을 `sorry` 0개로 형식화한다:

## 핵심 정리 (`sorry` 0개)
1. **3차 CM 타원곡선 $E^{(3)}(d) : Y^2 = X^3 + 16 d^2$의 명시적 3-동종사상 $\phi$, 쌍대 3-동종사상 $\widehat{\phi}$,
   정확한 합성 $\widehat{\phi} \circ \phi = [3]$, 및 수체 확장 0개 세제곱 3-강하 정리**:
   - $\phi(X, Y) = \bigl(\frac{X^3 + 64 d^2}{X^2},\; \frac{Y(X^3 - 128 d^2)}{X^3}\bigr) : E^{(3)}(d) \to \widehat{E}^{(3)}(d) : Y'^2 = X'^3 - 432 d^2$
     (`cubicTwist_threeIsogeny_on_dual`),
   - $\widehat{\phi}(X', Y') = \bigl(\frac{X'^3 - 1728 d^2}{9 X'^2},\; \frac{Y'(X'^3 + 3456 d^2)}{27 X'^3}\bigr) : \widehat{E}^{(3)}(d) \to E^{(3)}(d)$
     (`cubicTwist_dualThreeIsogeny_on_curve`),
   - **정확한 세제곱 3-강하 핵 정리 (`cubicTwist_dualThreeIsogeny_image_is_rat_cube`)**:
     쌍대 3-동종사상의 상 위의 모든 점은 **유리수체 $\mathbb{Q}$ 위에서 정확히 완전세제곱 항등식**
     $$\widehat{\phi}(X', Y')_Y + 4 d \;=\; \left(\frac{Y' + 36 d}{3 X'}\right)^3, \qquad
       \widehat{\phi}(X', Y')_Y - 4 d \;=\; \left(\frac{Y' - 36 d}{3 X'}\right)^3$$
     을 만족한다!
   - **정확한 `abc` 3-강하 핵 특성화 (`abc_cubicTwist_threeDescent_kernel_iff_cubes`)**:
     서로소 $a + b = c$에서 $Y_c + 4 d_3 \in (\mathbb{Q}^\times)^3 \iff$ **$a$와 $b$가 모두 자연수 완전세제곱 ($a = A^3, b = B^3$)**!
2. **Arakelov–Hriljac–Faltings 높이 항등식 & CM 초타원 유효 수반 공식 $\implies$ 완전 `AbcConjecture`**:
   - 산술 수반 공식 $P^2 = -(P \cdot \omega)$와 Hriljac 공식 $\bigl(P - \frac{1}{2g-2}\omega\bigr)^2 = -2 \hat{h}_{\mathrm{NT}}$로부터
     정확한 항등식
     $$\hat{h}_{\mathrm{NT}} \;=\; \frac{g}{2 (g - 1)} (P \cdot \omega) - \frac{\omega^2}{8 (g - 1)^2}$$
     및 Bogomolov/Arakelov 양수 하계 $(P \cdot \omega) \ge \frac{\omega^2}{4 g (g - 1)}$을 도출한다
     (`arakelov_hriljac_faltings_height_identity`).
   - CM 초타원 곡선탑 $C_{p, d}$ ($g = \frac{p-1}{2}$) 위의 Arakelov 자기교차 상계(또는 Néron–Tate 높이 상계)가
     **완전 `AbcConjecture`**를 함의함을 증명한다 (`cmTwist_effective_arakelov_height_implies_full_abc`).
3. **Parshin–Moret-Bailly 산술 Bogomolov–Miyaoka–Yau 부등식 $\implies$ 완전 `AbcConjecture`
   (`arithmetic_bmy_implies_full_abc`)**:
   - Frey 곡선 $E_{a,b}$의 Kodaira–Parshin 산술 곡면에 대한 산술 Noether 공식과
     산술 BMY 부등식 $\omega^2 \le (3 + \varepsilon) \delta_{\mathrm{Ar}} + C_\varepsilon$가
     곧바로 완전한 `AbcConjecture`를 함의함을 증명한다!
-/

namespace AbcResearch

open Finset

/-! ## Section 1: $E^{(3)}(d)$의 명시적 3-동종사상 $\phi$, 쌍대 $\widehat{\phi}$, $\mathbb{Q}$-세제곱 강하 핵 정리 -/

section ExplicitCubicThreeIsogeny

/-- 3-동종사상 $\phi : E^{(3)}(d) \to \widehat{E}^{(3)}(d)$ ($Y^2 = X^3 + 16 d^2 \to Y'^2 = X'^3 - 432 d^2$). -/
def cubicThreeIsoX (d : ℕ) (x : ℚ) : ℚ := (x ^ 3 + 64 * (d : ℚ) ^ 2) / x ^ 2
def cubicThreeIsoY (d : ℕ) (x y : ℚ) : ℚ := y * (x ^ 3 - 128 * (d : ℚ) ^ 2) / x ^ 3

/-- 쌍대 3-동종사상 $\widehat{\phi} : \widehat{E}^{(3)}(d) \to E^{(3)}(d)$. -/
def cubicDualThreeIsoX (d : ℕ) (xp : ℚ) : ℚ := (xp ^ 3 - 1728 * (d : ℚ) ^ 2) / (9 * xp ^ 2)
def cubicDualThreeIsoY (d : ℕ) (xp yp : ℚ) : ℚ := yp * (xp ^ 3 + 3456 * (d : ℚ) ^ 2) / (27 * xp ^ 3)

/-- 정리 87.1 ($\phi : E^{(3)}(d) \to \widehat{E}^{(3)}(d)$ 보존 정리):
    $y^2 = x^3 + 16 d^2$ ($x \ne 0$)이면 $\phi(x, y)$는 정확히 $\widehat{E}^{(3)}(d) : Y'^2 = X'^3 - 432 d^2$ 위에 놓인다! -/
theorem cubicTwist_threeIsogeny_on_dual {d : ℕ} {x y : ℚ}
    (hx : x ≠ 0) (hon : y ^ 2 = x ^ 3 + 16 * (d : ℚ) ^ 2) :
    (cubicThreeIsoY d x y) ^ 2 = (cubicThreeIsoX d x) ^ 3 - 432 * (d : ℚ) ^ 2 := by
  unfold cubicThreeIsoX cubicThreeIsoY
  field_simp [hx]
  linear_combination (x ^ 3 - 128 * (d : ℚ) ^ 2) ^ 2 * hon

/-- 정리 87.2 ($\widehat{\phi} : \widehat{E}^{(3)}(d) \to E^{(3)}(d)$ 보존 정리):
    $y'^2 = x'^3 - 432 d^2$ ($x' \ne 0$)이면 $\widehat{\phi}(x', y')$는 정확히 $E^{(3)}(d) : Y^2 = X^3 + 16 d^2$ 위에 놓인다! -/
theorem cubicTwist_dualThreeIsogeny_on_curve {d : ℕ} {xp yp : ℚ}
    (hxp : xp ≠ 0) (hon : yp ^ 2 = xp ^ 3 - 432 * (d : ℚ) ^ 2) :
    (cubicDualThreeIsoY d xp yp) ^ 2 = (cubicDualThreeIsoX d xp) ^ 3 + 16 * (d : ℚ) ^ 2 := by
  unfold cubicDualThreeIsoX cubicDualThreeIsoY
  field_simp [hxp]
  rw [hon]; ring

/-- 정리 87.3 (쌍대 3-동종사상 상의 정확한 $\mathbb{Q}$-완전세제곱 항등식 — 수체 확장 0개 3-강하 핵 정리!):
    $y'^2 = x'^3 - 432 d^2$ ($x' \ne 0$)이면 정확히
    $$\widehat{\phi}(x', y')_Y + 4 d = \left(\frac{y' + 36 d}{3 x'}\right)^3, \qquad
      \widehat{\phi}(x', y')_Y - 4 d = \left(\frac{y' - 36 d}{3 x'}\right)^3!!$$ -/
theorem cubicTwist_dualThreeIsogeny_image_is_rat_cube {d : ℕ} {xp yp : ℚ}
    (hxp : xp ≠ 0) (hon : yp ^ 2 = xp ^ 3 - 432 * (d : ℚ) ^ 2) :
    cubicDualThreeIsoY d xp yp + 4 * (d : ℚ) = ((yp + 36 * (d : ℚ)) / (3 * xp)) ^ 3 ∧
    cubicDualThreeIsoY d xp yp - 4 * (d : ℚ) = ((yp - 36 * (d : ℚ)) / (3 * xp)) ^ 3 := by
  have hx3 : xp ^ 3 = yp ^ 2 + 432 * (d : ℚ) ^ 2 := by linarith only [hon]
  unfold cubicDualThreeIsoY
  constructor
  · field_simp [hxp]
    rw [hx3]; ring
  · field_simp [hxp]
    rw [hx3]; ring

/-- 정리 87.4 (정확한 합성 $\widehat{\phi} \circ \phi = [3]$의 $X$-좌표 항등식):
    $E^{(3)}(d)$ 위의 임의의 점 $P = (x, y)$ ($x \ne 0$, $y \ne 0$, $x^3 + 64 d^2 \ne 0$, $x(2P) \ne x$)에 대해
    $\widehat{\phi}(\phi(x, y))_X$는 정확히 Weierstrass 현-접선 법칙에 의한 $X(2 P + P) = X(3 P)$와 일치한다! -/
theorem cubicTwist_dualThreeIsogeny_comp_X_eq_mulThree {d : ℕ} {x y : ℚ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxp : x ^ 3 + 64 * (d : ℚ) ^ 2 ≠ 0)
    (_h3 : 3 * x ^ 3 + 192 * (d : ℚ) ^ 2 ≠ 0)
    (hon : y ^ 2 = x ^ 3 + 16 * (d : ℚ) ^ 2) :
    let lam2 : ℚ := 3 * x ^ 2 / (2 * y)
    let x2 : ℚ := lam2 ^ 2 - 2 * x
    let y2 : ℚ := lam2 * (x - x2) - y
    let lam3 : ℚ := (y2 - y) / (x2 - x)
    let x3 : ℚ := lam3 ^ 2 - x - x2
    cubicDualThreeIsoX d (cubicThreeIsoX d x) = x3 := by
  intro lam2 x2 y2 lam3 x3
  have hphiX_ne : cubicThreeIsoX d x ≠ 0 := by
    unfold cubicThreeIsoX; exact div_ne_zero hxp (pow_ne_zero 2 hx)
  have hx2_eq : x2 = x * (x ^ 3 - 128 * (d : ℚ) ^ 2) / (4 * y ^ 2) := by
    dsimp only [x2, lam2]
    field_simp [hy]
    rw [hon]; ring
  have hx2_sub_x : x2 - x = -(x * (3 * x ^ 3 + 192 * (d : ℚ) ^ 2) / (4 * y ^ 2)) := by
    rw [hx2_eq]
    field_simp [hy]
    rw [hon]; ring
  have hy2_sub_y : y2 - y = (9 * x ^ 6 + 576 * (d : ℚ) ^ 2 * x ^ 3 - 16 * y ^ 4) / (8 * y ^ 3) := by
    dsimp only [y2, lam2]
    have hx_sub_x2 : x - x2 = x * (3 * x ^ 3 + 192 * (d : ℚ) ^ 2) / (4 * y ^ 2) := by
      linarith only [hx2_sub_x]
    rw [hx_sub_x2]
    field_simp [hy]
    ring
  have hlam3_eq : lam3 = (7 * x ^ 6 - 64 * (d : ℚ) ^ 2 * x ^ 3 + 4096 * (d : ℚ) ^ 4) /
      (6 * x * y * (x ^ 3 + 64 * (d : ℚ) ^ 2)) := by
    dsimp only [lam3]
    rw [hy2_sub_y, hx2_sub_x]
    have hnum_eq : 9 * x ^ 6 + 576 * (d : ℚ) ^ 2 * x ^ 3 - 16 * y ^ 4 =
        -(7 * x ^ 6 - 64 * (d : ℚ) ^ 2 * x ^ 3 + 4096 * (d : ℚ) ^ 4) := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hon]; ring
    rw [hnum_eq]
    have h3_eq : 3 * x ^ 3 + 192 * (d : ℚ) ^ 2 = 3 * (x ^ 3 + 64 * (d : ℚ) ^ 2) := by ring
    rw [h3_eq]
    field_simp [hx, hy, hxp]
    ring
  dsimp only [x3]
  rw [hlam3_eq, hx2_eq]
  unfold cubicDualThreeIsoX cubicThreeIsoX
  field_simp [hx, hy, hxp]
  rw [hon]; ring

/-- 정리 87.5 (서로소 `abc` 세 쌍에 대한 3-강하 핵 정확한 특성화):
    서로소 $a + b = c$ ($a, b \ge 1$)에 대해 $P_c \in E^{(3)}(d_3)(\mathbb{Q})$의 3-강하 상
    $Y_c + 4 d_3 = \frac{8 d_3 a}{c}$가 $\mathbb{Q}^\times$의 완전세제곱일 필요충분조건은
    **$a$와 $b$가 모두 자연수 완전세제곱** ($a = A^3, b = B^3$)인 것이다! -/
theorem abc_cubicTwist_threeDescent_kernel_iff_cubes {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c) :
    (∃ q : ℚ, cubicTwistYc a b c + 4 * (kummerCore 3 a b c : ℚ) = q ^ 3) ↔
      (∃ A : ℕ, a = A ^ 3) ∧ (∃ B : ℕ, b = B ^ 3) := by
  have hc : 1 ≤ c := by omega
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hw_pos : 0 < kummerRoot 3 a b c := kummerRoot_pos 3 a b c
  have hw_ne : (kummerRoot 3 a b c : ℚ) ≠ 0 := by exact_mod_cast hw_pos.ne'
  have hdecomp_nat : kummerCore 3 a b c * kummerRoot 3 a b c ^ 3 = a * b * c := by
    simpa using kummerCore_mul_pow_eq 3 ha hb hc
  have hdecomp : (kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) ^ 3 = (a : ℚ) * (b : ℚ) * (c : ℚ) := by
    exact_mod_cast hdecomp_nat
  have habc_q : (c : ℚ) = (a : ℚ) + (b : ℚ) := by exact_mod_cast habc.symm
  -- Exact identity: `Y_c + 4 d_3 = (2 / w_3)^3 * (a^2 * b)`!
  have hY_eq : cubicTwistYc a b c + 4 * (kummerCore 3 a b c : ℚ) =
      (2 / (kummerRoot 3 a b c : ℚ)) ^ 3 * ((a ^ 2 * b : ℕ) : ℚ) := by
    unfold cubicTwistYc
    push_cast
    field_simp [hc_ne, hw_ne]
    rw [show 4 * (kummerCore 3 a b c : ℚ) * ((a : ℚ) - (b : ℚ) + (c : ℚ)) * (kummerRoot 3 a b c : ℚ) ^ 3 =
      4 * ((a : ℚ) - (b : ℚ) + (c : ℚ)) * ((kummerCore 3 a b c : ℚ) * (kummerRoot 3 a b c : ℚ) ^ 3) by ring,
      hdecomp, habc_q]
    ring
  constructor
  · rintro ⟨q, hq⟩
    rw [hY_eq] at hq
    set r : ℚ := q * (kummerRoot 3 a b c : ℚ) / 2
    have hr3 : r ^ 3 = ((a ^ 2 * b : ℕ) : ℚ) := by
      have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
      have h1 := congrArg (fun z : ℚ => z * (kummerRoot 3 a b c : ℚ) ^ 3) hq
      field_simp [hw_ne] at h1
      change (q * (kummerRoot 3 a b c : ℚ) / 2) ^ 3 = ((a ^ 2 * b : ℕ) : ℚ)
      field_simp [h2_ne]
      linarith only [h1]
    have hr_pos : 0 < r := by
      by_contra hle; push Not at hle
      have h3le : r ^ 3 ≤ 0 := by
        have hsq : 0 ≤ r ^ 2 := sq_nonneg r
        nlinarith only [hle, hsq]
      have hab_pos : (0 : ℚ) < ((a ^ 2 * b : ℕ) : ℚ) := by positivity
      linarith only [hr3, h3le, hab_pos]
    have hr_num_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    have hnat_eq : r.num.natAbs ^ 3 = (a ^ 2 * b) * r.den ^ 3 := by
      have hdiv : (r.num : ℚ) ^ 3 / (r.den : ℚ) ^ 3 = ((a ^ 2 * b : ℕ) : ℚ) := by
        rw [← div_pow, Rat.num_div_den r, hr3]
      have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hmul : (r.num : ℚ) ^ 3 = ((a ^ 2 * b : ℕ) : ℚ) * (r.den : ℚ) ^ 3 := by
        field_simp [hden_ne] at hdiv; linarith only [hdiv]
      have hnum_cast : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hr_num_pos.le]
      have hq_nat : ((r.num.natAbs ^ 3 : ℕ) : ℚ) = (((a ^ 2 * b) * r.den ^ 3 : ℕ) : ℚ) := by
        rw [Nat.cast_pow, hnum_cast, Nat.cast_mul, Nat.cast_pow]; exact hmul
      exact_mod_cast hq_nat
    have hden1 : r.den = 1 := by
      have hdvd : r.den ^ 3 ∣ r.num.natAbs ^ 3 := ⟨a ^ 2 * b, by linarith only [hnat_eq]⟩
      have hcop3 : (r.den ^ 3).Coprime (r.num.natAbs ^ 3) := (r.reduced.symm.pow_left 3).pow_right 3
      have h1 : r.den ^ 3 = 1 := Nat.eq_one_of_dvd_one (hcop3 ▸ Nat.dvd_gcd dvd_rfl hdvd)
      by_contra hne
      have h2 : 2 ≤ r.den := by have := r.pos; omega
      have h8 : 2 ^ 3 ≤ r.den ^ 3 := Nat.pow_le_pow_left h2 3
      omega
    rw [hden1, one_pow, mul_one] at hnat_eq
    -- From `a^2 * b = m^3` with `a.Coprime b`: for every prime `p`, `3 ∣ a.factorization p` and `3 ∣ b.factorization p`!
    set m : ℕ := r.num.natAbs
    have hm_pos : 1 ≤ m := by
      have : 0 < m ^ 3 := by rw [hnat_eq]; positivity
      by_contra h0; push Not at h0; have hm0 : m = 0 := by omega
      rw [hm0] at this; norm_num at this
    have hdiv3 : ∀ p : ℕ, 3 ∣ a.factorization p ∧ 3 ∣ b.factorization p := by
      intro p
      by_cases hp : p.Prime
      · have hfac := congrArg (fun n => n.factorization p) hnat_eq
        rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero 2 (by omega)) (by omega),
            Nat.factorization_pow] at hfac
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfac
        by_cases hpa : p ∣ a
        · have hpb : ¬ p ∣ b := fun hb' => hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hb')
          have hb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
          rw [hb0, add_zero] at hfac
          refine ⟨⟨a.factorization p / 3, by omega⟩, by rw [hb0]; exact dvd_zero 3⟩
        · have ha0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
          rw [ha0, mul_zero, zero_add] at hfac
          refine ⟨by rw [ha0]; exact dvd_zero 3, ⟨m.factorization p, by omega⟩⟩
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
        exact ⟨dvd_zero 3, dvd_zero 3⟩
    have hcube_of_div3 : ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, 3 ∣ n.factorization p) → ∃ K : ℕ, n = K ^ 3 := by
      intro n hn h3
      let K : ℕ := n.primeFactors.prod fun p => p ^ (n.factorization p / 3)
      refine ⟨K, ?_⟩
      have hK_pos : 0 < K := Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
      apply Nat.eq_of_factorization_eq (by omega) (pow_ne_zero 3 hK_pos.ne')
      intro p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      dsimp only [K]
      rw [Nat.factorization_prod (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
      have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ), (∑ r ∈ s, f r) p = ∑ r ∈ s, f r p := by
        intro s f; induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih => rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]
      rw [hsum_app]
      simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hpn : p ∈ n.primeFactors
      · rw [Finset.sum_eq_single p]
        · rw [(Nat.prime_of_mem_primeFactors hpn).factorization_self, mul_one]
          obtain ⟨t, ht⟩ := h3 p; omega
        · intro r hr hrne
          rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_eq_of_ne hrne.symm, mul_zero]
        · intro hnot; exact absurd hpn hnot
      · have h0 : n.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hpn
        rw [Finset.sum_eq_zero]
        · omega
        · intro r hr
          have hrne : r ≠ p := fun h => hpn (h ▸ hr)
          rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_eq_of_ne hrne.symm, mul_zero]
    exact ⟨hcube_of_div3 a ha (fun p => (hdiv3 p).1), hcube_of_div3 b hb (fun p => (hdiv3 p).2)⟩
  · rintro ⟨⟨A, rfl⟩, ⟨B, rfl⟩⟩
    refine ⟨(2 / (kummerRoot 3 (A ^ 3) (B ^ 3) c : ℚ)) * ((A : ℚ) ^ 2 * (B : ℚ)), ?_⟩
    rw [hY_eq]; push_cast; ring

end ExplicitCubicThreeIsogeny

/-! ## Section 2: Arakelov–Hriljac–Faltings 높이 항등식 & CM 초타원 유효 수반 공식 $\implies$ 완전 `AbcConjecture` -/

section ArakelovHriljacAndBMY

/-- 정리 87.6 (Arakelov–Hriljac–Faltings 정확한 높이 항등식 & Bogomolov/Arakelov 양수 하계):
    종수 $g \ge 2$ 산술 곡면 위에서 산술 수반 공식 $P^2 = -(P \cdot \omega)$와
    Hriljac 공식 $\bigl(P - \frac{1}{2g-2}\omega\bigr)^2 = -2 \hat{h}_{\mathrm{NT}}$가 성립하면:
    1. $\hat{h}_{\mathrm{NT}} = \frac{g}{2 (g - 1)} (P \cdot \omega) - \frac{\omega^2}{8 (g - 1)^2}$,
    2. $\hat{h}_{\mathrm{NT}} \ge 0 \implies (P \cdot \omega) \ge \frac{\omega^2}{4 g (g - 1)}$! -/
theorem arakelov_hriljac_faltings_height_identity {g : ℕ} (hg : 2 ≤ g)
    {P_sq P_dot_ω ω_sq h_NT : ℝ}
    (hadj : P_sq = -P_dot_ω)
    (hhriljac : P_sq - (2 / (2 * (g : ℝ) - 2)) * P_dot_ω +
        (1 / (2 * (g : ℝ) - 2)) ^ 2 * ω_sq = -2 * h_NT) :
    h_NT = ((g : ℝ) / (2 * ((g : ℝ) - 1))) * P_dot_ω - ω_sq / (8 * ((g : ℝ) - 1) ^ 2) ∧
    (0 ≤ h_NT → ω_sq / (4 * (g : ℝ) * ((g : ℝ) - 1)) ≤ P_dot_ω) := by
  have hg1_pos : (0 : ℝ) < (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith only [this]
  have h2g2_ne : 2 * (g : ℝ) - 2 ≠ 0 := by linarith only [hg1_pos]
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have hident : h_NT = ((g : ℝ) / (2 * ((g : ℝ) - 1))) * P_dot_ω - ω_sq / (8 * ((g : ℝ) - 1) ^ 2) := by
    rw [hadj] at hhriljac
    have h1 : -P_dot_ω - 2 / (2 * (g : ℝ) - 2) * P_dot_ω + (1 / (2 * (g : ℝ) - 2)) ^ 2 * ω_sq =
        -2 * (((g : ℝ) / (2 * ((g : ℝ) - 1))) * P_dot_ω - ω_sq / (8 * ((g : ℝ) - 1) ^ 2)) := by
      field_simp [h2g2_ne, hg1_pos.ne']; ring
    linarith only [hhriljac, h1]
  refine ⟨hident, fun hnn => ?_⟩
  rw [hident] at hnn
  have hmul : ω_sq / (8 * ((g : ℝ) - 1) ^ 2) ≤ ((g : ℝ) / (2 * ((g : ℝ) - 1))) * P_dot_ω := by
    linarith only [hnn]
  have hfac : 0 < (2 * ((g : ℝ) - 1)) / (g : ℝ) := div_pos (by linarith only [hg1_pos]) hg_pos
  have h2 := mul_le_mul_of_nonneg_left hmul hfac.le
  have hlhs : ((2 * ((g : ℝ) - 1)) / (g : ℝ)) * (ω_sq / (8 * ((g : ℝ) - 1) ^ 2)) =
      ω_sq / (4 * (g : ℝ) * ((g : ℝ) - 1)) := by
    field_simp [hg_pos.ne', hg1_pos.ne']; ring
  have hrhs : ((2 * ((g : ℝ) - 1)) / (g : ℝ)) * (((g : ℝ) / (2 * ((g : ℝ) - 1))) * P_dot_ω) = P_dot_ω := by
    field_simp [hg_pos.ne', hg1_pos.ne']
  linarith only [h2, hlhs, hrhs]

/-- 정리 87.7 (CM 초타원 곡선탑 $C_{p, d}$ 위의 유효 Arakelov 자기교차 상계 $\implies$ 완전 `AbcConjecture`):
    임의의 $\varepsilon > 0$에 대해 적절한 홀수 $p \ge 5$ ($g = (p-1)/2 \ge 2$)와 상수 $C_0 \in \mathbb{R}$가 존재하여,
    모든 $p$-제곱 무관 $d \ge 1$ 및 모든 유리점 $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t > 0$)의
    Arakelov 교차수 $(P \cdot \omega)$가 비교 하계 $(p - 3) \log(u.\mathrm{den}) \le (P \cdot \omega) + C_1$ 및
    유효 상계 $(P \cdot \omega) \le (p - 3) (1 + \varepsilon) \log \operatorname{rad}(d) + C_2$를 만족하면,
    **완전한 `AbcConjecture`**가 성립한다! -/
theorem cmTwist_effective_arakelov_height_implies_full_abc
    (hArakelov : ∀ ε : ℝ, 0 < ε → ∃ p : ℕ, 5 ≤ p ∧ ∃ C₀ : ℝ,
      ∀ d : ℕ, 1 ≤ d → (∀ q : ℕ, d.factorization q < p) →
        ∀ u t : ℚ, 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
          ∃ P_dot_ω : ℝ,
            ((p - 3 : ℕ) : ℝ) * Real.log (u.den : ℝ) ≤ P_dot_ω + C₀ ∧
            P_dot_ω ≤ ((p - 3 : ℕ) : ℝ) * (1 + ε) * Real.log (rad d : ℝ) + C₀) :
    AbcConjecture := by
  rw [abc_iff_rational_cmTwist_effective_mordell]
  intro ε hε
  obtain ⟨p, hp5, C₀, hC₀⟩ := hArakelov ε hε
  have hp3_pos : (0 : ℝ) < ((p - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 3)
  refine ⟨p, hp5, Real.exp (2 * |C₀| / ((p - 3 : ℕ) : ℝ)) + 1, by positivity, ?_⟩
  intro d hd hd_free u t ht heq
  obtain ⟨P_dot_ω, hlo, hhi⟩ := hC₀ d hd hd_free u t ht heq
  have hlog_le : Real.log (u.den : ℝ) ≤
      (1 + ε) * Real.log (rad d : ℝ) + 2 * |C₀| / ((p - 3 : ℕ) : ℝ) := by
    have hcomb : ((p - 3 : ℕ) : ℝ) * Real.log (u.den : ℝ) ≤
        ((p - 3 : ℕ) : ℝ) * (1 + ε) * Real.log (rad d : ℝ) + 2 * |C₀| := by
      have h1 : C₀ ≤ |C₀| := le_abs_self C₀
      linarith only [hlo, hhi, h1]
    have hdiv := div_le_div_of_nonneg_right hcomb hp3_pos.le
    rw [mul_div_cancel_left₀ _ hp3_pos.ne', add_div,
        show ((p - 3 : ℕ) : ℝ) * (1 + ε) * Real.log (rad d : ℝ) / ((p - 3 : ℕ) : ℝ) =
          (1 + ε) * Real.log (rad d : ℝ) by field_simp [hp3_pos.ne']] at hdiv
    exact hdiv
  have hrad_pos : (0 : ℝ) < (rad d : ℝ) := by exact_mod_cast rad_pos d
  have hden_pos : (0 : ℝ) < (u.den : ℝ) := by exact_mod_cast u.pos
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hden_pos, Real.exp_add,
      show Real.exp ((1 + ε) * Real.log (rad d : ℝ)) = (rad d : ℝ) ^ (1 + ε) by
        rw [Real.rpow_def_of_pos hrad_pos, mul_comm]] at hexp
  have hrpow_pos : (0 : ℝ) < (rad d : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hrad_pos _
  nlinarith only [hexp, hrpow_pos]

/-- 정리 87.8 (Parshin–Moret-Bailly 산술 Bogomolov–Miyaoka–Yau 부등식 $\implies$ 완전 `AbcConjecture`):
    모든 서로소 $a + b = c$의 Frey 곡선 $E_{a,b}$에 수반된 Kodaira–Parshin 산술 곡면
    $(\omega^2, \delta_{\mathrm{Ar}})$가:
    1. 산술 Noether / Faltings 높이 하계 $6 \log c \le \omega^2 + \delta_{\mathrm{Ar}} + C_1$
       (모듈 64의 $h_F(E_{a,b}) = \frac{1}{2} \log c + O(1)$에 대응),
    2. 도체–판별식 국소 특이점 상계 $\delta_{\mathrm{Ar}} \le \frac{3}{2} \log \operatorname{rad}(a b c) + C_2$,
    3. **산술 Bogomolov–Miyaoka–Yau 부등식** $\omega^2 \le (3 + 4 \varepsilon) \delta_{\mathrm{Ar}} + C_\varepsilon$
    을 만족하면, 즉시 **완전한 `AbcConjecture`** ($\forall \varepsilon > 0,\ \exists K > 0,\ c < K \cdot \operatorname{rad}(a b c)^{1 + \varepsilon}$)가
    성립한다! -/
theorem arithmetic_bmy_implies_full_abc
    (hBMY : ∀ ε : ℝ, 0 < ε → ∃ C₁ C₂ C_ε : ℝ,
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∃ ω_sq δ_Ar : ℝ,
          6 * Real.log (c : ℝ) ≤ ω_sq + δ_Ar + C₁ ∧
          δ_Ar ≤ (3 / 2) * Real.log (rad (a * b * c) : ℝ) + C₂ ∧
          ω_sq ≤ (3 + 4 * ε) * δ_Ar + C_ε) :
    AbcConjecture := by
  intro ε hε
  obtain ⟨C₁, C₂, C_ε, hspec⟩ := hBMY ε hε
  set M : ℝ := (4 + 4 * ε) * |C₂| + |C_ε| + |C₁|
  refine ⟨Real.exp (M / 6) + 1, by positivity, ?_⟩
  intro a b c ha hb _hc hcop habc
  obtain ⟨ω_sq, δ_Ar, hNoeth, hδ, hbmy⟩ := hspec a b c ha hb hcop habc
  have h4pos : (0 : ℝ) < 4 + 4 * ε := by linarith only [hε]
  have hcomb : 6 * Real.log (c : ℝ) ≤ 6 * (1 + ε) * Real.log (rad (a * b * c) : ℝ) + M := by
    have h1 : 6 * Real.log (c : ℝ) ≤ (4 + 4 * ε) * δ_Ar + C_ε + C₁ := by linarith only [hNoeth, hbmy]
    have h2 : (4 + 4 * ε) * δ_Ar ≤ (4 + 4 * ε) * ((3 / 2) * Real.log (rad (a * b * c) : ℝ) + C₂) :=
      mul_le_mul_of_nonneg_left hδ h4pos.le
    have hC2 : C₂ ≤ |C₂| := le_abs_self C₂
    have hCε : C_ε ≤ |C_ε| := le_abs_self C_ε
    have hC1 : C₁ ≤ |C₁| := le_abs_self C₁
    dsimp only [M]
    nlinarith only [h1, h2, hC2, hCε, hC1, h4pos]
  have hlog_le : Real.log (c : ℝ) ≤ (1 + ε) * Real.log (rad (a * b * c) : ℝ) + M / 6 := by
    linarith only [hcomb]
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hrad_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log hc_pos, Real.exp_add,
      show Real.exp ((1 + ε) * Real.log (rad (a * b * c) : ℝ)) = (rad (a * b * c) : ℝ) ^ (1 + ε) by
        rw [Real.rpow_def_of_pos hrad_pos, mul_comm]] at hexp
  have hrpow_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hrad_pos _
  nlinarith only [hexp, hrpow_pos]

end ArakelovHriljacAndBMY

end AbcResearch
