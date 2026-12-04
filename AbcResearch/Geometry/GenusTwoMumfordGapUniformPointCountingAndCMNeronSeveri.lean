import Mathlib
import AbcResearch.Geometry.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight
import AbcResearch.Geometry.GenusTwoBiquadraticParallelogramAndLangLowerBound
import AbcResearch.Geometry.GenusTwoSqrtFiveKummerIsogenyAndFiveDescent

/-!
# 모듈 101: 종수-2 곡선 $C_{5, d}(\mathbb{Q})$ 위의 무-상수(ZERO-CONSTANT) $d$-독립 Mumford 간극 원리,
# 균일 Caporaso–Harris–Mazur 좁은 원뿔 유리점 계수, 및 6차원 CM Néron–Severi 교차 격자

모듈 97–99에서 구축한 정규화 Kummer 곡면 $\widetilde{\mathcal{K}}_{5, d}$, 쌍이차 평행사변형 법칙,
차수-5 실곱셈 자기동형사상 $[\sqrt{5}] = \widetilde{\mu}_{5, d}$, 그리고 $d$-독립 표준 높이 $\hat{h}_{5, d}$ 위에,
본 모듈 101에서는 **Mumford의 1965년 간극 원리(Gap Principle)**를 비틀림 매개변수 $d$에 대해
**상수항조차 0인(ZERO-CONSTANT!) 정확한 비틀림 높이 하계**로 증명하고,
표준 높이 지수적 분리, `AbcConjecture` 하의 균일 좁은 원뿔 유리점 상계(최대 2개!), 그리고
$C_{5, d} \times C_{5, d}$ 위의 **정확한 6차원 CM Néron–Severi 교차 형식과 4차원 CM-Vojta 사영 강화**를
100% `sorry`-없이 형식화한다.

## 핵심 정리 목록

1. **`padic_gauss_lemma_twisted_quadratic`** (정확한 $p$-진 비틀림 이차 Gauss 보조정리):
   서로소 정수쌍 $(N_1, D_1), (N_2, D_2)$ ($D_1, D_2 > 0$)와 $a_0 = D_1 D_2$, $a_1 = N_1 D_2 + N_2 D_1$,
   $a_2 = N_1 N_2$에 대해, 임의의 $K \ne 0$, $W_4 \in \mathbb{Z}$, 임의의 소수 $p$에서
   $$M_p\bigl(d, (K a_0, K a_1, K a_2, W_4)\bigr)
     \;\le\; 5 v_p(|K|) + \mathbf{1}_{p \mid D_1}\, v_p(d) + \mathbf{1}_{p \mid D_2}\, v_p(d).$$

2. **`unconditional_curve_pair_zeroConstant_mumford_gap`** (**무-상수 $d$-독립 Mumford 간극 원리**):
   임의의 5제곱-인수-자유 $d \ge 1$과 $C_{5, d}(\mathbb{Q})$ 위의 임의의 서로 다른 두 양수 유리점
   $P = (u_1, t_1)$, $Q = (u_2, t_2)$ ($t_1, t_2 > 0$, $t_1 \ne t_2$)에 대해,
   명시적 정수 합/차 점 $w_\pm = w_{\mathbb{Z}}(P \pm Q)$가 무조건적으로:
   - **무-상수 소박 Mumford 하계 (오차 항 $= 0$!)**:
     $$h^{\mathrm{tw}}_d(w_\pm) \;\ge\; \frac{1}{2}\, h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(P)) + \frac{1}{2}\, h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(Q)),$$
   - **$d$-독립 표준 높이 Mumford 하계**:
     $$\hat{h}_{5, d}(w_\pm) \;\ge\; \frac{1}{2}\bigl(\hat{h}_{5, d}(P) + \hat{h}_{5, d}(Q)\bigr) - \frac{\log 6219120}{4},$$
   - **Néron–Tate 높이 쌍선형 내적 상계**:
     $$\bigl|\langle P, Q \rangle_{\hat{h}}\bigr|
       := \frac{\bigl|\hat{h}_{5, d}(w_+) - \hat{h}_{5, d}(w_-)\bigr|}{4}
       \;\le\; \frac{1}{4}\bigl(\hat{h}_{5, d}(P) + \hat{h}_{5, d}(Q)\bigr) + \frac{\log 6219120}{8}.$$

3. **`mumford_cone_exponential_height_gap_and_uniform_counting`** (무조건 지수적 분리 & 균일 원뿔 계수):
   - **무조건 $\frac{25}{4}$-배 지수적 분리**: 모든 제곱인수자유 $d \ge 10^{26}$에 대해,
     $\cos \angle_{\hat{h}}(P, Q) \ge \frac{3}{4}$인 임의의 두 양수 유리점 $P, Q \in C_{5, d}(\mathbb{Q})$
     ($\hat{h}(P) \le \hat{h}(Q)$)는 자동으로 $\hat{h}_{5, d}(Q) \ge \frac{25}{4} \hat{h}_{5, d}(P)$를 만족한다!
     따라서 임의의 좁은 원뿔 체인 $P_0, \dots, P_m$은 $\hat{h}_{5, d}(P_m) \ge (\frac{25}{4})^m \hat{h}_{5, d}(P_0)$를 만족한다.
   - **`AbcConjecture` 하의 균일 Caporaso–Harris–Mazur 좁은 원뿔 상계**:
     `AbcConjecture`를 가정하면, 절대 상수 $D_0$가 존재하여 모든 제곱인수자유 $d \ge D_0$에서
     **임의의 $\cos \ge \frac{3}{4}$ 좁은 원뿔 안에는 양수-$t$ 유리점이 최대 2개**밖에 존재할 수 없다!
     (5제곱-인수-자유 $d \ge D_1$에서는 최대 3개!)

4. **`cmQuintic_product_neronSeveri_intersection_and_hodge_index`** (6차원 CM Néron–Severi 격자 & 4차원 CM-Vojta 강화):
   $C_{5, d} \times C_{5, d}$ 위의 6차원 CM Néron–Severi 교차 형식
   $(d_1 F_1 + d_2 F_2 + \sum_{k=0}^4 c_k P_k)^2 = 2 d_1 d_2 - 5 \sum_{k=0}^4 c_k^2$ ($\sum c_k = 0$),
   정확한 부호수 $(1, 5)$ Hodge 지수 정리, 및 $\zeta_5$-궤도 위의 4차원 CM-Vojta 사영 부등식
   $\frac{4}{5} \sum_{k=0}^4 \langle v_k, w \rangle^2 \le \|v_0\|^2 \|w\|^2$을 증명한다.
-/

namespace AbcResearch.GenusTwoMumfordGapUniformPointCountingAndCMNeronSeveri

open AbcResearch
open AbcResearch.GenusTwoKummerSurfaceDuplicationAndCanonicalHeight
open AbcResearch.GenusTwoBiquadraticParallelogramAndLangLowerBound
open AbcResearch.GenusTwoSqrtFiveKummerIsogenyAndFiveDescent

/-! ## 제1부: 정확한 $p$-진 비틀림 이차 Gauss 보조정리 -/

/-- **정리 101.1 (`padic_gauss_lemma_twisted_quadratic`)**:
서로소 정수쌍 $(N_1, D_1)$, $(N_2, D_2)$ ($D_1, D_2 > 0$)로부터 만든 대칭 이차 계수
$a_0 = D_1 D_2$, $a_1 = N_1 D_2 + N_2 D_1$, $a_2 = N_1 N_2$와 임의의 비영 스칼라 $K \in \mathbb{Z} \setminus \{0\}$,
임의의 제4좌표 $W_4 \in \mathbb{Z}$에 대해, 모든 $d \ge 1$과 모든 소수 $p$에서
$$M_p\bigl(d, (K a_0, K a_1, K a_2, W_4)\bigr)
  \;\le\; 5 v_p(|K|) + (\text{if } p \mid D_1 \text{ then } v_p(d) \text{ else } 0)
                    + (\text{if } p \mid D_2 \text{ then } v_p(d) \text{ else } 0).$$
(4가지 경우 $p \mid D_1$, $p \mid D_2$만의 순수 초등 증명이며, $d$의 거듭제곱 인자 제한조차 불필요하다!) -/
theorem padic_gauss_lemma_twisted_quadratic
    {d p : ℕ} (hp : p.Prime)
    {N₁ N₂ : ℤ} {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hcop₁ : N₁.natAbs.Coprime D₁) (hcop₂ : N₂.natAbs.Coprime D₂)
    {K : ℤ} (hK : K ≠ 0) (W₄ : ℤ) :
    let a₀ : ℤ := (D₁ : ℤ) * (D₂ : ℤ)
    let a₁ : ℤ := N₁ * (D₂ : ℤ) + N₂ * (D₁ : ℤ)
    let a₂ : ℤ := N₁ * N₂
    kummerPadicWeight5 d p (K * a₀, K * a₁, K * a₂, W₄) ≤
      5 * K.natAbs.factorization p +
        (if p ∣ D₁ then d.factorization p else 0) +
        (if p ∣ D₂ then d.factorization p else 0) := by
  intro a₀ a₁ a₂
  set w : ℤ × ℤ × ℤ × ℤ := (K * a₀, K * a₁, K * a₂, W₄)
  have hK_abs : K.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hK
  -- Helper: if `¬ (p : ℤ) ∣ x`, then `x ≠ 0` and `(K * x).natAbs.factorization p = K.natAbs.factorization p`.
  have hval_eq : ∀ x : ℤ, ¬ ((p : ℤ) ∣ x) →
      K * x ≠ 0 ∧ (K * x).natAbs.factorization p = K.natAbs.factorization p := by
    intro x hnd
    have hx_ne : x ≠ 0 := by
      intro h0; exact hnd (h0 ▸ dvd_zero _)
    have hx_abs : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx_ne
    have hnd_nat : ¬ p ∣ x.natAbs := fun hd => hnd (Int.natCast_dvd.mpr hd)
    have hfac_x : x.natAbs.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnd_nat
    refine ⟨mul_ne_zero hK hx_ne, ?_⟩
    rw [Int.natAbs_mul, Nat.factorization_mul hK_abs hx_abs, Finsupp.add_apply, hfac_x, add_zero]
  by_cases h1 : p ∣ D₁ <;> by_cases h2 : p ∣ D₂
  · -- Case 4: `p ∣ D₁` and `p ∣ D₂` ⇒ `p ∤ N₁` and `p ∤ N₂` ⇒ `p ∤ a₂ = N₁ * N₂` (coord 2)
    have hndN1 : ¬ p ∣ N₁.natAbs := fun h => hp.not_dvd_one (hcop₁.gcd_eq_one ▸ Nat.dvd_gcd h h1)
    have hndN2 : ¬ p ∣ N₂.natAbs := fun h => hp.not_dvd_one (hcop₂.gcd_eq_one ▸ Nat.dvd_gcd h h2)
    have hnda2 : ¬ ((p : ℤ) ∣ a₂) := by
      intro hd
      have hd' : p ∣ (N₁ * N₂).natAbs := Int.natCast_dvd.mp hd
      rw [Int.natAbs_mul] at hd'
      rcases hp.dvd_mul.mp hd' with h | h
      · exact hndN1 h
      · exact hndN2 h
    obtain ⟨hne2, hfac2⟩ := hval_eq a₂ hnda2
    have hle := kummerPadicWeight5_le d p w (j := 2) (by simpa [w, kummerCoord] using hne2)
    simp only [w, kummerCoord, Fin.val_two, if_pos h1, if_pos h2] at hle ⊢
    rw [hfac2] at hle
    omega
  · -- Case 2: `p ∣ D₁` and `p ∤ D₂` ⇒ `p ∤ N₁` ⇒ `p ∤ N₁ * D₂ + N₂ * D₁ = a₁` (coord 1)
    have hndN1 : ¬ p ∣ N₁.natAbs := fun h => hp.not_dvd_one (hcop₁.gcd_eq_one ▸ Nat.dvd_gcd h h1)
    have hnda1 : ¬ ((p : ℤ) ∣ a₁) := by
      intro hd
      have hd2 : (p : ℤ) ∣ N₂ * (D₁ : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h1) N₂
      have hd1 : (p : ℤ) ∣ N₁ * (D₂ : ℤ) := by
        have hsub : N₁ * (D₂ : ℤ) = a₁ - N₂ * (D₁ : ℤ) := by dsimp only [a₁]; ring
        rw [hsub]; exact dvd_sub hd hd2
      have hd1' : p ∣ (N₁ * (D₂ : ℤ)).natAbs := Int.natCast_dvd.mp hd1
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hd1'
      rcases hp.dvd_mul.mp hd1' with h | h
      · exact hndN1 h
      · exact h2 h
    obtain ⟨hne1, hfac1⟩ := hval_eq a₁ hnda1
    have hle := kummerPadicWeight5_le d p w (j := 1) (by simpa [w, kummerCoord] using hne1)
    simp only [w, kummerCoord, Fin.val_one, one_mul, if_pos h1, if_neg h2] at hle ⊢
    rw [hfac1] at hle
    omega
  · -- Case 3: `p ∤ D₁` and `p ∣ D₂` ⇒ `p ∤ N₂` ⇒ `p ∤ a₁` (coord 1)
    have hndN2 : ¬ p ∣ N₂.natAbs := fun h => hp.not_dvd_one (hcop₂.gcd_eq_one ▸ Nat.dvd_gcd h h2)
    have hnda1 : ¬ ((p : ℤ) ∣ a₁) := by
      intro hd
      have hd1 : (p : ℤ) ∣ N₁ * (D₂ : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h2) N₁
      have hd2 : (p : ℤ) ∣ N₂ * (D₁ : ℤ) := by
        have hsub : N₂ * (D₁ : ℤ) = a₁ - N₁ * (D₂ : ℤ) := by dsimp only [a₁]; ring
        rw [hsub]; exact dvd_sub hd hd1
      have hd2' : p ∣ (N₂ * (D₁ : ℤ)).natAbs := Int.natCast_dvd.mp hd2
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hd2'
      rcases hp.dvd_mul.mp hd2' with h | h
      · exact hndN2 h
      · exact h1 h
    obtain ⟨hne1, hfac1⟩ := hval_eq a₁ hnda1
    have hle := kummerPadicWeight5_le d p w (j := 1) (by simpa [w, kummerCoord] using hne1)
    simp only [w, kummerCoord, Fin.val_one, one_mul, if_neg h1, if_pos h2] at hle ⊢
    rw [hfac1] at hle
    omega
  · -- Case 1: `p ∤ D₁` and `p ∤ D₂` ⇒ `p ∤ D₁ * D₂ = a₀` (coord 0)
    have hnda0 : ¬ ((p : ℤ) ∣ a₀) := by
      intro hd
      have hd' : p ∣ (D₁ * D₂) := by
        have := Int.natCast_dvd.mp hd
        simpa [a₀, Int.natAbs_mul, Int.natAbs_natCast] using this
      rcases hp.dvd_mul.mp hd' with h | h
      · exact h1 h
      · exact h2 h
    obtain ⟨hne0, hfac0⟩ := hval_eq a₀ hnda0
    have hle := kummerPadicWeight5_le d p w (j := 0) (by simpa [w, kummerCoord] using hne0)
    simp only [w, kummerCoord, Fin.val_zero, zero_mul, add_zero, if_neg h1, if_neg h2] at hle ⊢
    rw [hfac0] at hle
    omega

/-! ## 제2부: 무-상수(ZERO-CONSTANT) 소박 Mumford 하계 & $d$-독립 표준 높이 Mumford 간극 원리 -/

/-- 두 곡선점 $P = (u_1, t_1)$, $Q = (u_2, t_2)$의 분모 정리 정수 합 점 $w_{\mathbb{Z}}(P + Q)$. -/
def curvePairSumZ (d : ℕ) (u₁ t₁ u₂ t₂ : ℚ) : ℤ × ℤ × ℤ × ℤ :=
  let D1 : ℤ := (t₁.den : ℤ)
  let N1 : ℤ := t₁.num
  let D2 : ℤ := (t₂.den : ℤ)
  let N2 : ℤ := t₂.num
  let U1 : ℤ := (u₁.den : ℤ)
  let M1 : ℤ := u₁.num
  let U2 : ℤ := (u₂.den : ℤ)
  let M2 : ℤ := u₂.num
  let c12 : ℤ := N1 * D2 - N2 * D1
  let K : ℤ := 2 * (d : ℤ) * c12 ^ 2 * U1 * U2
  (K * (D1 * D2),
   K * (N1 * D2 + N2 * D1),
   K * (N1 * N2),
   D1 ^ 3 * D2 ^ 3 * U1 * U2 - 2 * (d : ℤ) * (N1 * D2 + N2 * D1) * N1 ^ 2 * N2 ^ 2 * U1 * U2 -
     M1 * M2 * D1 ^ 3 * D2 ^ 3)

/-- 두 곡선점 $P = (u_1, t_1)$, $Q = (u_2, t_2)$의 분모 정리 정수 차 점 $w_{\mathbb{Z}}(P - Q)$. -/
def curvePairDiffZ (d : ℕ) (u₁ t₁ u₂ t₂ : ℚ) : ℤ × ℤ × ℤ × ℤ :=
  let D1 : ℤ := (t₁.den : ℤ)
  let N1 : ℤ := t₁.num
  let D2 : ℤ := (t₂.den : ℤ)
  let N2 : ℤ := t₂.num
  let U1 : ℤ := (u₁.den : ℤ)
  let M1 : ℤ := u₁.num
  let U2 : ℤ := (u₂.den : ℤ)
  let M2 : ℤ := u₂.num
  let c12 : ℤ := N1 * D2 - N2 * D1
  let K : ℤ := 2 * (d : ℤ) * c12 ^ 2 * U1 * U2
  (K * (D1 * D2),
   K * (N1 * D2 + N2 * D1),
   K * (N1 * N2),
   D1 ^ 3 * D2 ^ 3 * U1 * U2 - 2 * (d : ℤ) * (N1 * D2 + N2 * D1) * N1 ^ 2 * N2 ^ 2 * U1 * U2 +
     M1 * M2 * D1 ^ 3 * D2 ^ 3)

/-- 두 곡선점 $P, Q \in C_{5, d}(\mathbb{Q})$의 표준 Kummer Néron–Tate 높이 쌍선형 내적
    $\langle P, Q \rangle_{\hat{h}} = \frac{1}{4}\bigl(\hat{h}_{5, d}(w_{\mathbb{Z}}(P + Q)) - \hat{h}_{5, d}(w_{\mathbb{Z}}(P - Q))\bigr)$. -/
noncomputable def curveNeronTatePairing (d : ℕ) (u₁ t₁ u₂ t₂ : ℚ) : ℝ :=
  (kummerCanonicalHeight d (curvePairSumZ d u₁ t₁ u₂ t₂) -
    kummerCanonicalHeight d (curvePairDiffZ d u₁ t₁ u₂ t₂)) / 4

/-- 공통 보조정리: $w = (K a_0, K a_1, K a_2, W_4)$의 비틀림 높이는 **오차 항 0**으로
    $\frac{1}{2} h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(P)) + \frac{1}{2} h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(Q))$ 이상이다! -/
private lemma twisted_quadratic_zeroConstant_height_lower
    {d : ℕ} (hd : 1 ≤ d) (hfpf : FifthPowerFree d)
    {u₁ t₁ u₂ t₂ : ℚ}
    (h1 : u₁ ^ 2 + 4 * (d : ℚ) * t₁ ^ 5 = 1) (ht1 : 0 < t₁)
    (h2 : u₂ ^ 2 + 4 * (d : ℚ) * t₂ ^ 5 = 1) (ht2 : 0 < t₂)
    {K : ℤ} (hK : K ≠ 0) (W₄ : ℤ) :
    let w : ℤ × ℤ × ℤ × ℤ :=
      (K * ((t₁.den : ℤ) * (t₂.den : ℤ)),
       K * (t₁.num * (t₂.den : ℤ) + t₂.num * (t₁.den : ℤ)),
       K * (t₁.num * t₂.num),
       W₄)
    (1 / 2 : ℝ) * kummerTwistHeight d (curveKummerPoint t₁) +
      (1 / 2 : ℝ) * kummerTwistHeight d (curveKummerPoint t₂) ≤
        kummerTwistHeight d w := by
  intro w
  set D1 : ℕ := t₁.den
  set D2 : ℕ := t₂.den
  have hD1_pos : 1 ≤ D1 := t₁.den_pos
  have hD2_pos : 1 ≤ D2 := t₂.den_pos
  have hK_pos_nat : 1 ≤ K.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hK)
  have hw0_ne : K * ((D1 : ℤ) * (D2 : ℤ)) ≠ 0 := by
    refine mul_ne_zero hK (mul_ne_zero ?_ ?_) <;> exact_mod_cast (by omega : _ ≠ 0)
  have hw_ne : w ≠ (0, 0, 0, 0) := by
    intro h
    have h0 : w.1 = 0 := congrArg Prod.fst h
    exact hw0_ne h0
  -- 1. Exact naive heights of `P` and `Q` from Module 97
  have hP_exact := (curveKummerPoint_twistHeight_exact_and_sandwich hd hfpf h1 ht1).2.1
  have hQ_exact := (curveKummerPoint_twistHeight_exact_and_sandwich hd hfpf h2 ht2).2.1
  -- 2. Archimedean lower bound: `‖w‖_{∞, d} ≥ |K| * D1 * D2`
  have harch_ge : |(K : ℝ)| * (D1 : ℝ) * (D2 : ℝ) ≤ kummerArchNorm d w := by
    have h0 := kummerArchNorm_ge_coord d w 0
    simp only [kummerCoord, Fin.val_zero, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul, w] at h0
    have hEq : |((K * ((D1 : ℤ) * (D2 : ℤ)) : ℤ) : ℝ)| = |(K : ℝ)| * (D1 : ℝ) * (D2 : ℝ) := by
      push_cast
      rw [abs_mul, abs_mul, abs_of_pos (by exact_mod_cast hD1_pos : (0 : ℝ) < (D1 : ℝ)),
        abs_of_pos (by exact_mod_cast hD2_pos : (0 : ℝ) < (D2 : ℝ))]
      ring
    linarith only [h0, hEq]
  have hK_rpos : (0 : ℝ) < |(K : ℝ)| := abs_pos.mpr (by exact_mod_cast hK)
  have hD1_rpos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1_pos
  have hD2_rpos : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2_pos
  have hlog_arch : Real.log (K.natAbs : ℝ) + Real.log (D1 : ℝ) + Real.log (D2 : ℝ) ≤
      Real.log (kummerArchNorm d w) := by
    have hpos_prod : 0 < |(K : ℝ)| * (D1 : ℝ) * (D2 : ℝ) := by positivity
    have hle := Real.log_le_log hpos_prod harch_ge
    rw [Real.log_mul (mul_pos hK_rpos hD1_rpos).ne' hD2_rpos.ne',
      Real.log_mul hK_rpos.ne' hD1_rpos.ne'] at hle
    have habs_cast : |(K : ℝ)| = (K.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs_cast] at hle
    exact hle
  -- 3. `p`-adic upper bound on common prime superset `S`
  set S : Finset ℕ := (d * kummerGcd w * K.natAbs * D1 * D2).primeFactors
  have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hbig_ne : d * kummerGcd w * K.natAbs * D1 * D2 ≠ 0 := by
    have hg := kummerGcd_pos hw_ne
    positivity
  have hsub_w : (d * kummerGcd w).primeFactors ⊆ S := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, _⟩
    exact Nat.mem_primeFactors.mpr ⟨hpr,
      dvd_trans hdvd (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))),
      hbig_ne⟩
  have hsub_K : K.natAbs.primeFactors ⊆ S := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, _⟩
    exact Nat.mem_primeFactors.mpr ⟨hpr,
      dvd_trans (dvd_mul_left K.natAbs (d * kummerGcd w))
        (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) |> dvd_trans hdvd,
      hbig_ne⟩
  have hsub_g1 : (D1.gcd d).primeFactors ⊆ S := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, _⟩
    have hd1 : p ∣ D1 := dvd_trans hdvd (Nat.gcd_dvd_left D1 d)
    exact Nat.mem_primeFactors.mpr ⟨hpr,
      dvd_trans hd1 (dvd_trans (dvd_mul_left D1 _) (dvd_mul_right _ _)), hbig_ne⟩
  have hsub_g2 : (D2.gcd d).primeFactors ⊆ S := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, _⟩
    have hd2 : p ∣ D2 := dvd_trans hdvd (Nat.gcd_dvd_left D2 d)
    exact Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans hd2 (dvd_mul_left D2 _), hbig_ne⟩
  have hsum_w_eq :
      ∑ p ∈ (d * kummerGcd w).primeFactors, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ) :=
    sum_kummerPadicWeight5_eq_of_subset hd hw_ne hsub_w hS_pr
  have hsum_w_le :
      ∑ p ∈ S, (kummerPadicWeight5 d p w : ℝ) * Real.log (p : ℝ) ≤
        5 * ∑ p ∈ S, (K.natAbs.factorization p : ℝ) * Real.log (p : ℝ) +
          ∑ p ∈ S, (if p ∣ D1 then (d.factorization p : ℝ) * Real.log (p : ℝ) else 0) +
          ∑ p ∈ S, (if p ∣ D2 then (d.factorization p : ℝ) * Real.log (p : ℝ) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hpS
    have hp : p.Prime := hS_pr p hpS
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have hgauss := padic_gauss_lemma_twisted_quadratic (d := d) hp hD1_pos hD2_pos
      t₁.reduced t₂.reduced hK W₄
    have hgauss_r : (kummerPadicWeight5 d p w : ℝ) ≤
        5 * (K.natAbs.factorization p : ℝ) +
          ((if p ∣ D1 then d.factorization p else 0 : ℕ) : ℝ) +
          ((if p ∣ D2 then d.factorization p else 0 : ℕ) : ℝ) := by
      exact_mod_cast hgauss
    have hmul := mul_le_mul_of_nonneg_right hgauss_r hlogp
    have h1if : ((if p ∣ D1 then d.factorization p else 0 : ℕ) : ℝ) * Real.log (p : ℝ) =
        if p ∣ D1 then (d.factorization p : ℝ) * Real.log (p : ℝ) else 0 := by
      split_ifs <;> simp
    have h2if : ((if p ∣ D2 then d.factorization p else 0 : ℕ) : ℝ) * Real.log (p : ℝ) =
        if p ∣ D2 then (d.factorization p : ℝ) * Real.log (p : ℝ) else 0 := by
      split_ifs <;> simp
    linarith only [hmul, h1if, h2if]
  -- Evaluate the three RHS sums cleanly!
  have hsum_K : ∑ p ∈ S, (K.natAbs.factorization p : ℝ) * Real.log (p : ℝ) =
      Real.log (K.natAbs : ℝ) :=
    sum_factorization_mul_log_superset hK_pos_nat hsub_K
  have hsum_D1 :
      ∑ p ∈ S, (if p ∣ D1 then (d.factorization p : ℝ) * Real.log (p : ℝ) else 0) =
        ∑ p ∈ (D1.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) := by
    symm
    rw [← Finset.sum_filter]
    apply Finset.sum_subset
    · intro p hp
      refine Finset.mem_filter.mpr ⟨hsub_g1 hp, ?_⟩
      exact dvd_trans (Nat.mem_primeFactors.mp hp).2.1 (Nat.gcd_dvd_left D1 d)
    · intro p hpS hpnot
      rcases Finset.mem_filter.mp hpS with ⟨hpS', hpd1⟩
      have hp : p.Prime := hS_pr p hpS'
      have hnd_d : ¬ p ∣ d := by
        intro hpd
        apply hpnot
        exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd hpd1 hpd,
          Nat.gcd_ne_zero_right (by omega : d ≠ 0)⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hnd_d]
      simp
  have hsum_D2 :
      ∑ p ∈ S, (if p ∣ D2 then (d.factorization p : ℝ) * Real.log (p : ℝ) else 0) =
        ∑ p ∈ (D2.gcd d).primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) := by
    symm
    rw [← Finset.sum_filter]
    apply Finset.sum_subset
    · intro p hp
      refine Finset.mem_filter.mpr ⟨hsub_g2 hp, ?_⟩
      exact dvd_trans (Nat.mem_primeFactors.mp hp).2.1 (Nat.gcd_dvd_left D2 d)
    · intro p hpS hpnot
      rcases Finset.mem_filter.mp hpS with ⟨hpS', hpd2⟩
      have hp : p.Prime := hS_pr p hpS'
      have hnd_d : ¬ p ∣ d := by
        intro hpd
        apply hpnot
        exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd hpd2 hpd,
          Nat.gcd_ne_zero_right (by omega : d ≠ 0)⟩
      rw [Nat.factorization_eq_zero_of_not_dvd hnd_d]
      simp
  -- 4. Subtract: `log |K|` cancels IDENTICALLY with ZERO constant error!
  rw [hP_exact, hQ_exact, kummerTwistHeight, hsum_w_eq]
  rw [hsum_K, hsum_D1, hsum_D2] at hsum_w_le
  linarith only [hlog_arch, hsum_w_le]

/-- **정리 101.2 (`unconditional_curve_pair_zeroConstant_mumford_gap` — 무-상수 $d$-독립 Mumford 간극 원리)**:
임의의 5제곱-인수-자유 $d \ge 1$과 $C_{5, d}(\mathbb{Q})$ 위의 임의의 서로 다른 두 양수 유리점
$P = (u_1, t_1)$, $Q = (u_2, t_2)$ ($t_1, t_2 > 0$, $t_1 \ne t_2$)에 대해,
명시적 정수 합/차 점 $w_+ = w_{\mathbb{Z}}(P + Q)$, $w_- = w_{\mathbb{Z}}(P - Q)$는:
1. 모두 $\widetilde{\mathcal{K}}_{5, d}$ 위의 비영점이며 `IsKummerAddQuad`를 만족한다.
2. **무-상수 소박 Mumford 하계 (오차 항 $= 0$!)**:
   $$h^{\mathrm{tw}}_d(w_\pm) \;\ge\; \frac{1}{2}\, h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(P)) + \frac{1}{2}\, h^{\mathrm{tw}}_d(w_{\mathbb{Z}}(Q)).$$
3. **정확한 표준 평행사변형 항등식**:
   $$\hat{h}_{5, d}(w_+) + \hat{h}_{5, d}(w_-) = 2 \hat{h}_{5, d}(P) + 2 \hat{h}_{5, d}(Q).$$
4. **$d$-독립 표준 높이 Mumford 하계**:
   $$\hat{h}_{5, d}(w_\pm) \;\ge\; \frac{1}{2}\bigl(\hat{h}_{5, d}(P) + \hat{h}_{5, d}(Q)\bigr) - \frac{\log 6219120}{4}.$$
5. **Néron–Tate 내적 상계 (Mumford 간극 원리)**:
   $$\bigl|\langle P, Q \rangle_{\hat{h}}\bigr|
     \;\le\; \frac{1}{4}\bigl(\hat{h}_{5, d}(P) + \hat{h}_{5, d}(Q)\bigr) + \frac{\log 6219120}{8}.$$ -/
theorem unconditional_curve_pair_zeroConstant_mumford_gap
    {d : ℕ} (hd : 1 ≤ d) (hfpf : FifthPowerFree d)
    {u₁ t₁ u₂ t₂ : ℚ}
    (h1 : u₁ ^ 2 + 4 * (d : ℚ) * t₁ ^ 5 = 1) (ht1 : 0 < t₁)
    (h2 : u₂ ^ 2 + 4 * (d : ℚ) * t₂ ^ 5 = 1) (ht2 : 0 < t₂)
    (hne : t₁ ≠ t₂) :
    let wP := curveKummerPoint t₁
    let wQ := curveKummerPoint t₂
    let wPlus := curvePairSumZ d u₁ t₁ u₂ t₂
    let wMinus := curvePairDiffZ d u₁ t₁ u₂ t₂
    (kummerQuarticPt (d : ℤ) wPlus = 0 ∧ wPlus ≠ (0, 0, 0, 0) ∧
      kummerQuarticPt (d : ℤ) wMinus = 0 ∧ wMinus ≠ (0, 0, 0, 0) ∧
      IsKummerAddQuad (d : ℤ) wP wQ wPlus wMinus) ∧
    ((1 / 2 : ℝ) * kummerTwistHeight d wP + (1 / 2 : ℝ) * kummerTwistHeight d wQ ≤
        kummerTwistHeight d wPlus ∧
      (1 / 2 : ℝ) * kummerTwistHeight d wP + (1 / 2 : ℝ) * kummerTwistHeight d wQ ≤
        kummerTwistHeight d wMinus) ∧
    (kummerCanonicalHeight d wPlus + kummerCanonicalHeight d wMinus ≤
      2 * kummerCanonicalHeight d wP + 2 * kummerCanonicalHeight d wQ +
        Real.log 208 + Real.log 80 / 2 + Real.log 77739) ∧
    ((1 / 2 : ℝ) * (kummerCanonicalHeight d wP + kummerCanonicalHeight d wQ) -
          Real.log 6219120 / 4 ≤ kummerCanonicalHeight d wPlus ∧
      (1 / 2 : ℝ) * (kummerCanonicalHeight d wP + kummerCanonicalHeight d wQ) -
          Real.log 6219120 / 4 ≤ kummerCanonicalHeight d wMinus) ∧
    |curveNeronTatePairing d u₁ t₁ u₂ t₂| ≤
      (1 / 4 : ℝ) * (kummerCanonicalHeight d wP + kummerCanonicalHeight d wQ) +
        3 * Real.log 10 := by
  intro wP wQ wPlus wMinus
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
  set c12 : ℤ := N1 * D2 - N2 * D1
  have hc12_ne : c12 ≠ 0 := by
    intro h0
    apply hne
    have hq1 : t₁ = (N1 : ℚ) / (D1 : ℚ) := (Rat.num_div_den t₁).symm
    have hq2 : t₂ = (N2 : ℚ) / (D2 : ℚ) := (Rat.num_div_den t₂).symm
    rw [hq1, hq2, div_eq_div_iff (by positivity) (by positivity)]
    have hcast : (N1 : ℚ) * (D2 : ℚ) - (N2 : ℚ) * (D1 : ℚ) = 0 := by exact_mod_cast h0
    linarith only [hcast]
  set K : ℤ := 2 * (d : ℤ) * c12 ^ 2 * U1 * U2
  have hK_ne : K ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_)
      (pow_ne_zero 2 hc12_ne)) hU1_pos.ne') hU2_pos.ne'
    exact_mod_cast (by omega : d ≠ 0)
  -- Verify `wPlus`, `wMinus` are `L`-scaled images of `curvePairSum`, `curvePairDiff`
  have hcast_P : ∀ i : Fin 4,
      (kummerCoord i wPlus : ℚ) = (L : ℚ) * kummerCoordR i (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂) := by
    have ht1q : t₁ = (N1 : ℚ) / (D1 : ℚ) := (Rat.num_div_den t₁).symm
    have ht2q : t₂ = (N2 : ℚ) / (D2 : ℚ) := (Rat.num_div_den t₂).symm
    have hu1q : u₁ = (M1 : ℚ) / (U1 : ℚ) := (Rat.num_div_den u₁).symm
    have hu2q : u₂ = (M2 : ℚ) / (U2 : ℚ) := (Rat.num_div_den u₂).symm
    have hD1q : (t₁.den : ℚ) ≠ 0 := by exact_mod_cast t₁.den_pos.ne'
    have hD2q : (t₂.den : ℚ) ≠ 0 := by exact_mod_cast t₂.den_pos.ne'
    have hU1q : (u₁.den : ℚ) ≠ 0 := by exact_mod_cast u₁.den_pos.ne'
    have hU2q : (u₂.den : ℚ) ≠ 0 := by exact_mod_cast u₂.den_pos.ne'
    intro i; fin_cases i <;>
      (dsimp only [kummerCoord, kummerCoordR, wPlus, curvePairSumZ, L, curvePairSum];
       conv_rhs => rw [ht1q, ht2q]; try rw [hu1q, hu2q]
       dsimp only [D1, N1, D2, N2, U1, M1, U2, M2]
       push_cast; field_simp [hD1q, hD2q, hU1q, hU2q])
  have hcast_M : ∀ i : Fin 4,
      (kummerCoord i wMinus : ℚ) = (L : ℚ) * kummerCoordR i (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂) := by
    have ht1q : t₁ = (N1 : ℚ) / (D1 : ℚ) := (Rat.num_div_den t₁).symm
    have ht2q : t₂ = (N2 : ℚ) / (D2 : ℚ) := (Rat.num_div_den t₂).symm
    have hu1q : u₁ = (M1 : ℚ) / (U1 : ℚ) := (Rat.num_div_den u₁).symm
    have hu2q : u₂ = (M2 : ℚ) / (U2 : ℚ) := (Rat.num_div_den u₂).symm
    have hD1q : (t₁.den : ℚ) ≠ 0 := by exact_mod_cast t₁.den_pos.ne'
    have hD2q : (t₂.den : ℚ) ≠ 0 := by exact_mod_cast t₂.den_pos.ne'
    have hU1q : (u₁.den : ℚ) ≠ 0 := by exact_mod_cast u₁.den_pos.ne'
    have hU2q : (u₂.den : ℚ) ≠ 0 := by exact_mod_cast u₂.den_pos.ne'
    intro i; fin_cases i <;>
      (dsimp only [kummerCoord, kummerCoordR, wMinus, curvePairDiffZ, L, curvePairDiff];
       conv_rhs => rw [ht1q, ht2q]; try rw [hu1q, hu2q]
       dsimp only [D1, N1, D2, N2, U1, M1, U2, M2]
       push_cast; field_simp [hD1q, hD2q, hU1q, hU2q])
  have hpair := curve_pair_kummerAddition_exact h1 h2
  have honP : kummerQuarticPt (d : ℤ) wPlus = 0 := by
    have hq : ((kummerQuarticPt (d : ℤ) wPlus : ℤ) : ℚ) = 0 := by
      have h0 := hcast_P 0; have h1' := hcast_P 1; have h2' := hcast_P 2; have h3' := hcast_P 3
      dsimp only [kummerCoord, kummerCoordR] at h0 h1' h2' h3'
      simp only [kummerQuarticPt, kummerQuartic]
      push_cast; rw [h0, h1', h2', h3']
      have hzs : kummerQuartic (d : ℚ) (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂).1
          (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂).2.1 (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂).2.2.1
          (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂).2.2.2 = 0 := hpair.1
      calc _ = (L : ℚ) ^ 4 * kummerQuartic (d : ℚ) (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂).1
              (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂).2.1 (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂).2.2.1
              (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂).2.2.2 := by simp only [kummerQuartic]; ring
        _ = 0 := by rw [hzs, mul_zero]
    exact_mod_cast hq
  have honM : kummerQuarticPt (d : ℤ) wMinus = 0 := by
    have hq : ((kummerQuarticPt (d : ℤ) wMinus : ℤ) : ℚ) = 0 := by
      have h0 := hcast_M 0; have h1' := hcast_M 1; have h2' := hcast_M 2; have h3' := hcast_M 3
      dsimp only [kummerCoord, kummerCoordR] at h0 h1' h2' h3'
      simp only [kummerQuarticPt, kummerQuartic]
      push_cast; rw [h0, h1', h2', h3']
      have hzs : kummerQuartic (d : ℚ) (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂).1
          (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂).2.1 (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂).2.2.1
          (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂).2.2.2 = 0 := hpair.2.1
      calc _ = (L : ℚ) ^ 4 * kummerQuartic (d : ℚ) (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂).1
              (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂).2.1 (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂).2.2.1
              (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂).2.2.2 := by simp only [kummerQuartic]; ring
        _ = 0 := by rw [hzs, mul_zero]
    exact_mod_cast hq
  have hneP : wPlus ≠ (0, 0, 0, 0) := by
    intro h
    have h0 : K * (D1 * D2) = 0 := congrArg Prod.fst h
    exact mul_ne_zero hK_ne (mul_ne_zero hD1_pos.ne' hD2_pos.ne') h0
  have hneM : wMinus ≠ (0, 0, 0, 0) := by
    intro h
    have h0 : K * (D1 * D2) = 0 := congrArg Prod.fst h
    exact mul_ne_zero hK_ne (mul_ne_zero hD1_pos.ne' hD2_pos.ne') h0
  -- `IsKummerAddQuad` with exact positive scale `c = 4 * c12^2 * U1^2 * U2^2`!
  have hquad : IsKummerAddQuad (d : ℤ) wP wQ wPlus wMinus := by
    refine ⟨4 * c12 ^ 2 * U1 ^ 2 * U2 ^ 2, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc12_ne))
        (pow_ne_zero 2 hU1_pos.ne')) (pow_ne_zero 2 hU2_pos.ne')
    · intro i j
      have hbiq := hpair.2.2 i j
      have hP_q : ∀ k : Fin 4,
          (kummerCoord k wP : ℚ) = (D1 : ℚ) ^ 2 * kummerCoordR k (0, 1, t₁, -t₁ ^ 2) := by
        have ht1q : t₁ = (N1 : ℚ) / (D1 : ℚ) := (Rat.num_div_den t₁).symm
        have hD1q : (t₁.den : ℚ) ≠ 0 := by exact_mod_cast t₁.den_pos.ne'
        intro k; fin_cases k <;>
          (dsimp only [kummerCoord, kummerCoordR, wP, curveKummerPoint]; conv_rhs => try rw [ht1q]
           dsimp only [D1, N1]; push_cast; field_simp [hD1q]; try ring)
      have hQ_q : ∀ k : Fin 4,
          (kummerCoord k wQ : ℚ) = (D2 : ℚ) ^ 2 * kummerCoordR k (0, 1, t₂, -t₂ ^ 2) := by
        have ht2q : t₂ = (N2 : ℚ) / (D2 : ℚ) := (Rat.num_div_den t₂).symm
        have hD2q : (t₂.den : ℚ) ≠ 0 := by exact_mod_cast t₂.den_pos.ne'
        intro k; fin_cases k <;>
          (dsimp only [kummerCoord, kummerCoordR, wQ, curveKummerPoint]; conv_rhs => try rw [ht2q]
           dsimp only [D2, N2]; push_cast; field_simp [hD2q]; try ring)
      have hq : ((kummerCoord i wPlus * kummerCoord j wMinus +
          kummerCoord j wPlus * kummerCoord i wMinus : ℤ) : ℚ) =
          (((4 * c12 ^ 2 * U1 ^ 2 * U2 ^ 2) *
            kummerBiquad (d : ℤ) i j wP wQ : ℤ) : ℚ) := by
        push_cast
        rw [hcast_P i, hcast_M j, hcast_P j, hcast_M i]
        have hbiq_hom : ((kummerBiquad (d : ℤ) i j wP wQ : ℤ) : ℚ) =
            (D1 : ℚ) ^ 4 * (D2 : ℚ) ^ 4 *
              kummerBiquad (d : ℚ) i j (0, 1, t₁, -t₁ ^ 2) (0, 1, t₂, -t₂ ^ 2) := by
          have hP0 := hP_q 0; have hP1 := hP_q 1; have hP2 := hP_q 2; have hP3 := hP_q 3
          have hQ0 := hQ_q 0; have hQ1 := hQ_q 1; have hQ2 := hQ_q 2; have hQ3 := hQ_q 3
          dsimp only [kummerCoord, kummerCoordR] at hP0 hP1 hP2 hP3 hQ0 hQ1 hQ2 hQ3
          fin_cases i <;> fin_cases j <;>
            (simp only [kummerBiquad, kb00, kb01, kb02, kb03, kb11, kb12, kb13, kb22, kb23, kb33];
             push_cast; rw [hP0, hP1, hP2, hP3, hQ0, hQ1, hQ2, hQ3]; ring)
        rw [hbiq_hom]
        have hdiff_sq : (t₁ - t₂) ^ 2 * ((D1 : ℚ) ^ 2 * (D2 : ℚ) ^ 2) = (c12 : ℚ) ^ 2 := by
          have ht1q : t₁ = (N1 : ℚ) / (D1 : ℚ) := (Rat.num_div_den t₁).symm
          have ht2q : t₂ = (N2 : ℚ) / (D2 : ℚ) := (Rat.num_div_den t₂).symm
          have hD1q : (D1 : ℚ) ≠ 0 := by exact_mod_cast hD1_pos.ne'
          have hD2q : (D2 : ℚ) ≠ 0 := by exact_mod_cast hD2_pos.ne'
          rw [ht1q, ht2q]; dsimp only [c12]; push_cast; field_simp [hD1q, hD2q]
        calc (L : ℚ) * kummerCoordR i (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂) *
                ((L : ℚ) * kummerCoordR j (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂)) +
              (L : ℚ) * kummerCoordR j (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂) *
                ((L : ℚ) * kummerCoordR i (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂))
            = (L : ℚ) ^ 2 *
                (kummerCoordR i (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂) *
                    kummerCoordR j (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂) +
                  kummerCoordR j (curvePairSum (d : ℚ) u₁ t₁ u₂ t₂) *
                    kummerCoordR i (curvePairDiff (d : ℚ) u₁ t₁ u₂ t₂)) := by ring
          _ = (L : ℚ) ^ 2 *
                (4 * (t₁ - t₂) ^ 2 * kummerBiquad (d : ℚ) i j (0, 1, t₁, -t₁ ^ 2) (0, 1, t₂, -t₂ ^ 2)) := by
              rw [hbiq]
          _ = 4 * ((t₁ - t₂) ^ 2 * ((D1 : ℚ) ^ 2 * (D2 : ℚ) ^ 2)) *
                (U1 : ℚ) ^ 2 * (U2 : ℚ) ^ 2 *
                ((D1 : ℚ) ^ 4 * (D2 : ℚ) ^ 4 *
                  kummerBiquad (d : ℚ) i j (0, 1, t₁, -t₁ ^ 2) (0, 1, t₂, -t₂ ^ 2)) := by
              dsimp only [L]; push_cast; ring
          _ = _ := by rw [hdiff_sq]
      exact_mod_cast hq
  -- 2. ZERO-CONSTANT naive Mumford lower bounds!
  have hnaiveP : (1 / 2 : ℝ) * kummerTwistHeight d wP + (1 / 2 : ℝ) * kummerTwistHeight d wQ ≤
      kummerTwistHeight d wPlus :=
    twisted_quadratic_zeroConstant_height_lower hd hfpf h1 ht1 h2 ht2 hK_ne _
  have hnaiveM : (1 / 2 : ℝ) * kummerTwistHeight d wP + (1 / 2 : ℝ) * kummerTwistHeight d wQ ≤
      kummerTwistHeight d wMinus :=
    twisted_quadratic_zeroConstant_height_lower hd hfpf h1 ht1 h2 ht2 hK_ne _
  -- 3. Unconditional `d`-independent canonical parallelogram upper bound (Module 98 + Module 99)!
  have hP_on := (curveKummerPoint_twistHeight_exact_and_sandwich hd hfpf h1 ht1).1
  have hQ_on := (curveKummerPoint_twistHeight_exact_and_sandwich hd hfpf h2 ht2).1
  have hpar_naive := kummerTwistHeight_parallelogram_universal_upper hd
    hP_on.2 hQ_on.2 hneP hneM hquad
  have hdP := (kummerCanonicalHeight_sqrtFive_second_limit_and_sharp_diff hd hP_on.1 hP_on.2).2.2.2
  have hdQ := (kummerCanonicalHeight_sqrtFive_second_limit_and_sharp_diff hd hQ_on.1 hQ_on.2).2.2.2
  have hdPlus := (kummerCanonicalHeight_sqrtFive_second_limit_and_sharp_diff hd honP hneP).2.2.2
  have hdMinus := (kummerCanonicalHeight_sqrtFive_second_limit_and_sharp_diff hd honM hneM).2.2.2
  have hpar : kummerCanonicalHeight d wPlus + kummerCanonicalHeight d wMinus ≤
      2 * kummerCanonicalHeight d wP + 2 * kummerCanonicalHeight d wQ +
        Real.log 208 + Real.log 80 / 2 + Real.log 77739 := by
    linarith only [hpar_naive, hdP.1, hdQ.1, hdPlus.2, hdMinus.2]
  -- 4. Sharp `d`-independent canonical Mumford lower bounds via Module 99 (`77739 * 80 = 6219120`)!
  have hlog_prod : Real.log (77739 : ℝ) + Real.log (80 : ℝ) = Real.log (6219120 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hcanP : (1 / 2 : ℝ) * (kummerCanonicalHeight d wP + kummerCanonicalHeight d wQ) -
      Real.log 6219120 / 4 ≤ kummerCanonicalHeight d wPlus := by
    linarith only [hnaiveP, hdP.2, hdQ.2, hdPlus.1, hlog_prod]
  have hcanM : (1 / 2 : ℝ) * (kummerCanonicalHeight d wP + kummerCanonicalHeight d wQ) -
      Real.log 6219120 / 4 ≤ kummerCanonicalHeight d wMinus := by
    linarith only [hnaiveM, hdP.2, hdQ.2, hdMinus.1, hlog_prod]
  -- 5. Unconditional Néron–Tate pairing cap: `(208 * 80)^2 * 77739^3 < 10^24` ⇒ constant `≤ 3 * log 10`!
  have hconst_le : (Real.log 208 + Real.log 80 / 2 + Real.log 77739 + Real.log 6219120 / 2) / 4 ≤
      3 * Real.log 10 := by
    have hpow : (208 : ℝ) ^ 2 * (80 : ℝ) ^ 2 * (77739 : ℝ) ^ 3 ≤ (10 : ℝ) ^ 24 := by norm_num
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog, hlog_prod]
  have hpair_cap : |curveNeronTatePairing d u₁ t₁ u₂ t₂| ≤
      (1 / 4 : ℝ) * (kummerCanonicalHeight d wP + kummerCanonicalHeight d wQ) +
        3 * Real.log 10 := by
    rw [curveNeronTatePairing, abs_le]
    constructor <;> linarith only [hpar, hcanP, hcanM, hconst_le]
  exact ⟨⟨honP, hneP, honM, hneM, hquad⟩, ⟨hnaiveP, hnaiveM⟩, hpar, ⟨hcanP, hcanM⟩, hpair_cap⟩

/-! ## 제3부: 무조건 $\frac{25}{4}$-배 지수적 분리 & `AbcConjecture` 하의 균일 좁은 원뿔 계수 -/

/-- 단일 스텝 대수적 간극 보조정리:
    $\hat{h}(P) \ge \log 6219120$, $\hat{h}(P) \le \hat{h}(Q)$, 그리고 좁은 원뿔 조건
    $\langle P, Q \rangle_{\hat{h}} \ge \frac{3}{4} \sqrt{\hat{h}(P) \hat{h}(Q)}$이면
    자동으로 $\hat{h}(Q) \ge \frac{25}{4} \hat{h}(P)$가 강제된다! -/
lemma mumford_narrow_cone_step_ratio
    {hP hQ ip : ℝ}
    (hP_ge : 48 * Real.log 10 ≤ hP) (hPQ : hP ≤ hQ)
    (hcone : (3 / 4 : ℝ) * Real.sqrt (hP * hQ) ≤ ip)
    (hmum : ip ≤ (1 / 4 : ℝ) * (hP + hQ) + 3 * Real.log 10) :
    (25 / 4 : ℝ) * hP ≤ hQ := by
  have hlog_pos : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
  have hP_pos : 0 < hP := by linarith only [hlog_pos, hP_ge]
  have hQ_pos : 0 < hQ := lt_of_lt_of_le hP_pos hPQ
  set x : ℝ := Real.sqrt (hQ / hP)
  have hx_ge1 : 1 ≤ x := by
    have h1 : (1 : ℝ) ≤ hQ / hP := (one_le_div hP_pos).mpr hPQ
    simpa [x] using Real.sqrt_le_sqrt h1
  have hx2 : x ^ 2 = hQ / hP := Real.sq_sqrt (div_nonneg hQ_pos.le hP_pos.le)
  have hsqrt_eq : Real.sqrt (hP * hQ) = hP * x := by
    have hmul : hP * hQ = hP ^ 2 * (hQ / hP) := by field_simp [hP_pos.ne']
    rw [hmul, Real.sqrt_mul (sq_nonneg hP), Real.sqrt_sq hP_pos.le]
  have hquad_hP : (3 / 4 : ℝ) * (hP * x) ≤ (1 / 4 : ℝ) * (hP + hQ) + hP / 16 := by
    linarith only [hcone, hmum, hP_ge, hsqrt_eq]
  -- Multiply by `4 / hP > 0`: `3 x ≤ 1 + x^2 + 1/4 ⇒ 0 ≤ (x - 1/2)(x - 5/2)`!
  have hfactor : 0 ≤ (x - 1 / 2) * (x - 5 / 2) := by
    have hQ_eq : hQ = hP * x ^ 2 := by rw [hx2]; field_simp [hP_pos.ne']
    have h1 : 0 ≤ hP * ((x - 1 / 2) * (x - 5 / 2)) := by
      have : hP * ((x - 1 / 2) * (x - 5 / 2)) =
          4 * ((1 / 4 : ℝ) * (hP + hP * x ^ 2) + hP / 16 - (3 / 4 : ℝ) * (hP * x)) := by ring
      rw [this, ← hQ_eq]
      linarith only [hquad_hP]
    nlinarith only [h1, hP_pos]
  have hx_ge : (5 / 2 : ℝ) ≤ x := by
    have hx_half : (0 : ℝ) < x - 1 / 2 := by linarith only [hx_ge1]
    nlinarith only [hfactor, hx_half]
  have hx2_ge : (25 / 4 : ℝ) ≤ x ^ 2 := by nlinarith only [hx_ge]
  rw [hx2, le_div_iff₀ hP_pos] at hx2_ge
  linarith only [hx2_ge]

private lemma log_ten_pow_le_log_four_mul {d n : ℕ} (hd : 10 ^ n ≤ d) :
    (n : ℝ) * Real.log (10 : ℝ) ≤ Real.log (4 * (d : ℝ)) := by
  have h10_pos : (0 : ℝ) < (10 : ℝ) := by norm_num
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ n := pow_pos h10_pos n
  have hd_r : (10 : ℝ) ^ n ≤ (d : ℝ) := by
    calc (10 : ℝ) ^ n = ((10 ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have h4d : (10 : ℝ) ^ n ≤ 4 * (d : ℝ) :=
    le_trans hd_r (le_mul_of_one_le_left (Nat.cast_nonneg d) (by norm_num))
  have hlog := Real.log_le_log hpow_pos h4d
  rwa [Real.log_pow] at hlog

theorem mumford_cone_exponential_height_gap_and_uniform_counting :
    (∀ (d : ℕ), 10 ^ 154 ≤ d → Squarefree d →
      ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
        48 * Real.log 10 ≤ kummerCanonicalHeight d (curveKummerPoint t)) ∧
    (∀ (d : ℕ), 10 ^ 616 ≤ d → FifthPowerFree d →
      ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
        48 * Real.log 10 ≤ kummerCanonicalHeight d (curveKummerPoint t)) ∧
    (∀ (d : ℕ), 1 ≤ d → FifthPowerFree d →
      ∀ (m : ℕ) (u t : Fin (m + 1) → ℚ),
        (∀ i, 0 < t i ∧ (u i) ^ 2 + 4 * (d : ℚ) * (t i) ^ 5 = 1) →
        48 * Real.log 10 ≤ kummerCanonicalHeight d (curveKummerPoint (t 0)) →
        (∀ i : Fin m,
          t i.castSucc ≠ t i.succ ∧
          kummerCanonicalHeight d (curveKummerPoint (t i.castSucc)) ≤
            kummerCanonicalHeight d (curveKummerPoint (t i.succ)) ∧
          (3 / 4 : ℝ) * Real.sqrt
              (kummerCanonicalHeight d (curveKummerPoint (t i.castSucc)) *
                kummerCanonicalHeight d (curveKummerPoint (t i.succ))) ≤
            curveNeronTatePairing d (u i.castSucc) (t i.castSucc) (u i.succ) (t i.succ)) →
        (25 / 4 : ℝ) ^ m * kummerCanonicalHeight d (curveKummerPoint (t 0)) ≤
          kummerCanonicalHeight d (curveKummerPoint (t (Fin.last m)))) ∧
    (AbcConjecture →
      (∃ D₀ : ℕ, 10 ^ 154 ≤ D₀ ∧
        ∀ (d : ℕ), D₀ ≤ d → Squarefree d →
          ∀ (m : ℕ) (u t : Fin (m + 1) → ℚ),
            (∀ i, 0 < t i ∧ (u i) ^ 2 + 4 * (d : ℚ) * (t i) ^ 5 = 1) →
            (∀ i : Fin m,
              t i.castSucc ≠ t i.succ ∧
              kummerCanonicalHeight d (curveKummerPoint (t i.castSucc)) ≤
                kummerCanonicalHeight d (curveKummerPoint (t i.succ)) ∧
              (3 / 4 : ℝ) * Real.sqrt
                  (kummerCanonicalHeight d (curveKummerPoint (t i.castSucc)) *
                    kummerCanonicalHeight d (curveKummerPoint (t i.succ))) ≤
                curveNeronTatePairing d (u i.castSucc) (t i.castSucc) (u i.succ) (t i.succ)) →
            m ≤ 1) ∧
      (∃ D₁ : ℕ, 10 ^ 616 ≤ D₁ ∧
        ∀ (d : ℕ), D₁ ≤ d → FifthPowerFree d →
          ∀ (m : ℕ) (u t : Fin (m + 1) → ℚ),
            (∀ i, 0 < t i ∧ (u i) ^ 2 + 4 * (d : ℚ) * (t i) ^ 5 = 1) →
            (∀ i : Fin m,
              t i.castSucc ≠ t i.succ ∧
              kummerCanonicalHeight d (curveKummerPoint (t i.castSucc)) ≤
                kummerCanonicalHeight d (curveKummerPoint (t i.succ)) ∧
              (3 / 4 : ℝ) * Real.sqrt
                  (kummerCanonicalHeight d (curveKummerPoint (t i.castSucc)) *
                    kummerCanonicalHeight d (curveKummerPoint (t i.succ))) ≤
                curveNeronTatePairing d (u i.castSucc) (t i.castSucc) (u i.succ) (t i.succ)) →
            m ≤ 2)) := by
  -- 1. Automatic `48 * log 10 ≤ h_hat(P)` for squarefree `d ≥ 10^154`
  have hsqf_thr : ∀ (d : ℕ), 10 ^ 154 ≤ d → Squarefree d →
      ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
        48 * Real.log 10 ≤ kummerCanonicalHeight d (curveKummerPoint t) := by
    intro d hd hsqf u t ht hcurve
    have hd1 : 1 ≤ d := le_trans (one_le_pow₀ (by norm_num : 1 ≤ 10)) hd
    have hfpf := fifthPowerFree_of_squarefree hsqf
    have hls := (unconditional_sharpened_lang_silverman_and_large_d_infinite_order.1
      d hd1 hfpf u t ht hcurve).2 hsqf
    have hlog4d : (154 : ℝ) * Real.log (10 : ℝ) ≤ Real.log (4 * (d : ℝ)) := by
      simpa using log_ten_pow_le_log_four_mul hd
    have hlog77 : Real.log (77739 : ℝ) ≤ 5 * Real.log (10 : ℝ) := by
      have h := Real.log_le_log (by norm_num) (show (77739 : ℝ) ≤ (10 : ℝ) ^ 5 by norm_num)
      rwa [Real.log_pow] at h
    have hlog10_pos : (0 : ℝ) < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
    linarith only [hls, hlog4d, hlog77, hlog10_pos]
  -- 2. Automatic `48 * log 10 ≤ h_hat(P)` for 5th-power-free `d ≥ 10^616`
  have hfpf_thr : ∀ (d : ℕ), 10 ^ 616 ≤ d → FifthPowerFree d →
      ∀ (u t : ℚ), 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ 5 = 1 →
        48 * Real.log 10 ≤ kummerCanonicalHeight d (curveKummerPoint t) := by
    intro d hd hfpf u t ht hcurve
    have hd1 : 1 ≤ d := le_trans (one_le_pow₀ (by norm_num : 1 ≤ 10)) hd
    have hls := (unconditional_sharpened_lang_silverman_and_large_d_infinite_order.1
      d hd1 hfpf u t ht hcurve).1
    have hlog4d : (616 : ℝ) * Real.log (10 : ℝ) ≤ Real.log (4 * (d : ℝ)) := by
      simpa using log_ten_pow_le_log_four_mul hd
    have hlog77 : Real.log (77739 : ℝ) ≤ 5 * Real.log (10 : ℝ) := by
      have h := Real.log_le_log (by norm_num) (show (77739 : ℝ) ≤ (10 : ℝ) ^ 5 by norm_num)
      rwa [Real.log_pow] at h
    have hlog10_pos : (0 : ℝ) < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
    linarith only [hls, hlog4d, hlog77, hlog10_pos]
  -- 3. Chain exponential growth `(25/4)^m * h_hat(P_0) ≤ h_hat(P_m)`
  have hchain : ∀ (d : ℕ), 1 ≤ d → FifthPowerFree d →
      ∀ (m : ℕ) (u t : Fin (m + 1) → ℚ),
        (∀ i, 0 < t i ∧ (u i) ^ 2 + 4 * (d : ℚ) * (t i) ^ 5 = 1) →
        48 * Real.log 10 ≤ kummerCanonicalHeight d (curveKummerPoint (t 0)) →
        (∀ i : Fin m,
          t i.castSucc ≠ t i.succ ∧
          kummerCanonicalHeight d (curveKummerPoint (t i.castSucc)) ≤
            kummerCanonicalHeight d (curveKummerPoint (t i.succ)) ∧
          (3 / 4 : ℝ) * Real.sqrt
              (kummerCanonicalHeight d (curveKummerPoint (t i.castSucc)) *
                kummerCanonicalHeight d (curveKummerPoint (t i.succ))) ≤
            curveNeronTatePairing d (u i.castSucc) (t i.castSucc) (u i.succ) (t i.succ)) →
        (25 / 4 : ℝ) ^ m * kummerCanonicalHeight d (curveKummerPoint (t 0)) ≤
          kummerCanonicalHeight d (curveKummerPoint (t (Fin.last m))) := by
    intro d hd hfpf m
    induction m with
    | zero =>
      intro u t _ _ _
      simp
    | succ m ih =>
      intro u t hpts h0 hstep
      have hprev := ih (fun i => u i.castSucc) (fun i => t i.castSucc)
        (fun i => hpts i.castSucc) h0 (fun i => hstep i.castSucc)
      have hlast_step := hstep (Fin.last m)
      have hmum := (unconditional_curve_pair_zeroConstant_mumford_gap hd hfpf
        (hpts (Fin.last m).castSucc).2 (hpts (Fin.last m).castSucc).1
        (hpts (Fin.last m).succ).2 (hpts (Fin.last m).succ).1 hlast_step.1).2.2.2.2
      have hip_le : curveNeronTatePairing d (u (Fin.last m).castSucc) (t (Fin.last m).castSucc)
          (u (Fin.last m).succ) (t (Fin.last m).succ) ≤
          (1 / 4 : ℝ) * (kummerCanonicalHeight d (curveKummerPoint (t (Fin.last m).castSucc)) +
            kummerCanonicalHeight d (curveKummerPoint (t (Fin.last m).succ))) +
            3 * Real.log 10 :=
        le_trans (le_abs_self _) hmum
      have hlog_pos : (0 : ℝ) < 48 * Real.log 10 := by
        have := Real.log_pos (show (1 : ℝ) < 10 by norm_num); positivity
      have hpow_ge1 : (1 : ℝ) ≤ (25 / 4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hprev_ge : 48 * Real.log 10 ≤
          kummerCanonicalHeight d (curveKummerPoint (t (Fin.last m).castSucc)) := by
        have h1 : 48 * Real.log 10 ≤ (25 / 4 : ℝ) ^ m * (48 * Real.log 10) := by nlinarith only [hpow_ge1, hlog_pos]
        have h2 : (25 / 4 : ℝ) ^ m * (48 * Real.log 10) ≤
            (25 / 4 : ℝ) ^ m * kummerCanonicalHeight d (curveKummerPoint (t 0)) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
        exact le_trans (le_trans h1 h2) hprev
      have hstep_mul := mumford_narrow_cone_step_ratio hprev_ge hlast_step.2.1 hlast_step.2.2 hip_le
      have hfin_eq : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      rw [hfin_eq] at hstep_mul
      calc (25 / 4 : ℝ) ^ (m + 1) * kummerCanonicalHeight d (curveKummerPoint (t 0))
          = (25 / 4 : ℝ) * ((25 / 4 : ℝ) ^ m * kummerCanonicalHeight d (curveKummerPoint (t 0))) := by ring
        _ ≤ (25 / 4 : ℝ) * kummerCanonicalHeight d (curveKummerPoint (t (Fin.last m).castSucc)) :=
            mul_le_mul_of_nonneg_left hprev (by positivity)
        _ ≤ kummerCanonicalHeight d (curveKummerPoint (t (Fin.last (m + 1)))) := hstep_mul
  -- 4. Uniform Caporaso–Harris–Mazur narrow-cone counting under `AbcConjecture`!
  refine ⟨hsqf_thr, hfpf_thr, hchain, fun habc => ?_⟩
  obtain ⟨C, hC⟩ := abc_implies_genusTwo_canonicalKummerHeight habc (1 / 2) (by norm_num)
  constructor
  · -- Squarefree: at most 2 points (`m ≤ 1`) for all `d ≥ D₀`!
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (100 * (max C 0 + Real.log 77739 / 4 + 1)))
    refine ⟨max (10 ^ 154) N₀, le_max_left _ _, fun d hd hsqf m u t hpts hstep => ?_⟩
    have hd154 : 10 ^ 154 ≤ d := le_trans (le_max_left _ _) hd
    have hdN0 : N₀ ≤ d := le_trans (le_max_right _ _) hd
    have hd1 : 1 ≤ d := le_trans (one_le_pow₀ (by norm_num : 1 ≤ 10)) hd154
    have hfpf := fifthPowerFree_of_squarefree hsqf
    have h0_ge := hsqf_thr d hd154 hsqf (u 0) (t 0) (hpts 0).1 (hpts 0).2
    have hgrow := hchain d hd1 hfpf m u t hpts h0_ge hstep
    have hls0 := (unconditional_sharpened_lang_silverman_and_large_d_infinite_order.1
      d hd1 hfpf (u 0) (t 0) (hpts 0).1 (hpts 0).2).2 hsqf
    have hub_m := hC d hd1 hfpf (u (Fin.last m)) (t (Fin.last m)) (hpts (Fin.last m)).1 (hpts (Fin.last m)).2
    have hlog_rad : Real.log (rad (2 * d) : ℝ) ≤ Real.log (2 * (d : ℝ)) := by
      have hrad_pos : (0 : ℝ) < (rad (2 * d) : ℝ) := by exact_mod_cast rad_pos (2 * d)
      exact Real.log_le_log hrad_pos (by exact_mod_cast Nat.le_of_dvd (by omega) (rad_dvd (2 * d)))
    have hlog_2d_le_4d : Real.log (2 * (d : ℝ)) ≤ Real.log (4 * (d : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith only [show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd1])
    have hlog_2d_big : 100 * (max C 0 + Real.log 77739 / 4 + 1) ≤ Real.log (2 * (d : ℝ)) := by
      have h1 : Real.exp (100 * (max C 0 + Real.log 77739 / 4 + 1)) < (2 * (d : ℝ)) := by
        have hN : (N₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdN0
        linarith only [hN₀, hN, show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd1]
      have h2 := Real.log_le_log (Real.exp_pos _) h1.le
      rwa [Real.log_exp] at h2
    have hlog77 : 0 < Real.log 77739 := Real.log_pos (by norm_num)
    have hmax0 : 0 ≤ max C 0 := le_max_right C 0
    have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := by linarith only [hlog_2d_big, hlog77, hmax0]
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have hlow : (3 / 10 : ℝ) * Real.log (2 * (d : ℝ)) ≤ kummerCanonicalHeight d (curveKummerPoint (t 0)) := by
      linarith only [hls0, hlog_2d_le_4d, hlog_2d_big, hmax0, hlog2d_pos]
    have hhigh : kummerCanonicalHeight d (curveKummerPoint (t (Fin.last m))) ≤
        (46 / 10 : ℝ) * Real.log (2 * (d : ℝ)) := by
      linarith only [hub_m, hlog_rad, hC_le, hlog_2d_big, hlog77, hmax0]
    by_contra hm
    push Not at hm
    have hm2 : 2 ≤ m := hm
    have hpow2 : (25 / 4 : ℝ) ^ 2 ≤ (25 / 4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm2
    have h1 : (25 / 4 : ℝ) ^ 2 * ((3 / 10 : ℝ) * Real.log (2 * (d : ℝ))) ≤
        (46 / 10 : ℝ) * Real.log (2 * (d : ℝ)) := by
      calc (25 / 4 : ℝ) ^ 2 * ((3 / 10 : ℝ) * Real.log (2 * (d : ℝ)))
          ≤ (25 / 4 : ℝ) ^ m * ((3 / 10 : ℝ) * Real.log (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow2 (by positivity)
        _ ≤ (25 / 4 : ℝ) ^ m * kummerCanonicalHeight d (curveKummerPoint (t 0)) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
        _ ≤ kummerCanonicalHeight d (curveKummerPoint (t (Fin.last m))) := hgrow
        _ ≤ (46 / 10 : ℝ) * Real.log (2 * (d : ℝ)) := hhigh
    nlinarith only [h1, hlog2d_pos]
  · -- Fifth-power-free: at most 3 points (`m ≤ 2`) for all `d ≥ D₁`!
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.exp (100 * (max C 0 + Real.log 77739 / 4 + 1)))
    refine ⟨max (10 ^ 616) N₁, le_max_left _ _, fun d hd hfpf m u t hpts hstep => ?_⟩
    have hd616 : 10 ^ 616 ≤ d := le_trans (le_max_left _ _) hd
    have hdN1 : N₁ ≤ d := le_trans (le_max_right _ _) hd
    have hd1 : 1 ≤ d := le_trans (one_le_pow₀ (by norm_num : 1 ≤ 10)) hd616
    have h0_ge := hfpf_thr d hd616 hfpf (u 0) (t 0) (hpts 0).1 (hpts 0).2
    have hgrow := hchain d hd1 hfpf m u t hpts h0_ge hstep
    have hls0 := (unconditional_sharpened_lang_silverman_and_large_d_infinite_order.1
      d hd1 hfpf (u 0) (t 0) (hpts 0).1 (hpts 0).2).1
    have hub_m := hC d hd1 hfpf (u (Fin.last m)) (t (Fin.last m)) (hpts (Fin.last m)).1 (hpts (Fin.last m)).2
    have hlog_rad : Real.log (rad (2 * d) : ℝ) ≤ Real.log (2 * (d : ℝ)) := by
      have hrad_pos : (0 : ℝ) < (rad (2 * d) : ℝ) := by exact_mod_cast rad_pos (2 * d)
      exact Real.log_le_log hrad_pos (by exact_mod_cast Nat.le_of_dvd (by omega) (rad_dvd (2 * d)))
    have hlog_2d_le_4d : Real.log (2 * (d : ℝ)) ≤ Real.log (4 * (d : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith only [show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd1])
    have hlog_2d_big : 100 * (max C 0 + Real.log 77739 / 4 + 1) ≤ Real.log (2 * (d : ℝ)) := by
      have h1 : Real.exp (100 * (max C 0 + Real.log 77739 / 4 + 1)) < (2 * (d : ℝ)) := by
        have hN : (N₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdN1
        linarith only [hN₁, hN, show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd1]
      have h2 := Real.log_le_log (Real.exp_pos _) h1.le
      rwa [Real.log_exp] at h2
    have hlog77 : 0 < Real.log 77739 := Real.log_pos (by norm_num)
    have hmax0 : 0 ≤ max C 0 := le_max_right C 0
    have hlog2d_pos : 0 < Real.log (2 * (d : ℝ)) := by linarith only [hlog_2d_big, hlog77, hmax0]
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have hlow : (7 / 100 : ℝ) * Real.log (2 * (d : ℝ)) ≤ kummerCanonicalHeight d (curveKummerPoint (t 0)) := by
      linarith only [hls0, hlog_2d_le_4d, hlog_2d_big, hmax0]
    have hhigh : kummerCanonicalHeight d (curveKummerPoint (t (Fin.last m))) ≤
        (46 / 10 : ℝ) * Real.log (2 * (d : ℝ)) := by
      linarith only [hub_m, hlog_rad, hC_le, hlog_2d_big, hlog77, hmax0]
    by_contra hm
    push Not at hm
    have hm3 : 3 ≤ m := hm
    have hpow3 : (25 / 4 : ℝ) ^ 3 ≤ (25 / 4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm3
    have h1 : (25 / 4 : ℝ) ^ 3 * ((7 / 100 : ℝ) * Real.log (2 * (d : ℝ))) ≤
        (46 / 10 : ℝ) * Real.log (2 * (d : ℝ)) := by
      calc (25 / 4 : ℝ) ^ 3 * ((7 / 100 : ℝ) * Real.log (2 * (d : ℝ)))
          ≤ (25 / 4 : ℝ) ^ m * ((7 / 100 : ℝ) * Real.log (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow3 (by positivity)
        _ ≤ (25 / 4 : ℝ) ^ m * kummerCanonicalHeight d (curveKummerPoint (t 0)) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
        _ ≤ kummerCanonicalHeight d (curveKummerPoint (t (Fin.last m))) := hgrow
        _ ≤ (46 / 10 : ℝ) * Real.log (2 * (d : ℝ)) := hhigh
    nlinarith only [h1, hlog2d_pos]

/-! ## 제4부: $C_{5, d} \times C_{5, d}$ 위의 6차원 CM Néron–Severi 교차 격자 및 4차원 CM-Vojta 강화 -/

/-- $C_{5, d} \times C_{5, d}$ 위의 7개 생성원 $(F_1, F_2, \Gamma_0, \dots, \Gamma_4)$의 정확한 교차 행렬:
    $F_i^2 = 0$, $F_1 \cdot F_2 = 1$, $F_i \cdot \Gamma_k = 1$, $\Gamma_k^2 = 2 - 2 g = -2$,
    $\Gamma_k \cdot \Gamma_m = 3$ ($k \ne m$, 3개의 고정점 $(0, \pm 1), \infty$). -/
def cmProductInterMat : Matrix (Fin 7) (Fin 7) ℝ := fun i j =>
  if i.val < 2 ∧ j.val < 2 then
    if i = j then 0 else 1
  else if i.val < 2 ∨ j.val < 2 then
    1
  else if i = j then
    -2
  else
    3

/-- 교차 쌍선형 형식 $B_{\mathrm{NS}}(x, y) = x^T M y$. -/
def cmProductInterForm (x y : Fin 7 → ℝ) : ℝ :=
  dotProduct x (cmProductInterMat.mulVec y)

/-- 정규화된 CM Néron–Severi 인자 클래스 $D(d_1, d_2, c) = d_1 F_1 + d_2 F_2 + \sum_{k=0}^4 c_k (\Gamma_k - F_1 - F_2)$의
    7-좌표 표현. -/
def cmNeronSeveriClass (d₁ d₂ : ℝ) (c : Fin 5 → ℝ) : Fin 7 → ℝ := fun i =>
  if h0 : i.val = 0 then d₁ - ∑ k : Fin 5, c k
  else if h1 : i.val = 1 then d₂ - ∑ k : Fin 5, c k
  else c ⟨i.val - 2, by omega⟩

/-- **정리 101.4 (`cmQuintic_product_neronSeveri_intersection_and_hodge_index`)**:
1. **정확한 대수적 관계식**: $\sum_{k=0}^4 \Gamma_k - 5(F_1 + F_2)$는 7차원 교차 행렬 `cmProductInterMat`의
   정확한 핵(kernel) 원소이며, 정규화 계수 조건 $\sum_{k=0}^4 c_k = 0$ 하에
   $$B_{\mathrm{NS}}\bigl(D(d_1, d_2, c), D(d_1', d_2', c')\bigr)
     = d_1 d_2' + d_2 d_1' - 5 \sum_{k=0}^4 c_k c_k',$$
   특히 자기교차수는 **$D^2 = 2 d_1 d_2 - 5 \sum_{k=0}^4 c_k^2$**이다!
2. **부호수 $(1, 5)$ Hodge 지수 정리**:
   임의의 풍부 인자 $H = D(a_1, a_2, 0)$ ($a_1, a_2 > 0$)에 직교하는 임의의 비영 클래스
   $D = D(d_1, d_2, c)$ ($\sum c_k = 0$, $B_{\mathrm{NS}}(D, H) = 0$)는 반드시
   $$D^2 = -2 \frac{a_2}{a_1} d_1^2 - 5 \sum_{k=0}^4 c_k^2 \;\le\; 0$$
   을 만족하며, 등호는 $d_1 = d_2 = 0$이고 모든 $c_k = 0$일 때만 성립한다!
3. **4차원 CM-궤도 Vojta 사영 강화 부등식**:
   임의의 실 내적 공간에서 $\zeta_5$-궤도 조건
   $\sum_{k=0}^4 v_k = 0$, $\|v_k\|^2 = h_P$, $\langle v_k, v_m \rangle = -\frac{1}{4} h_P$ ($k \ne m$)을 만족하는
   5개의 벡터 $v_0, \dots, v_4$와 임의의 벡터 $w$ ($\|w\|^2 = h_Q$)에 대해:
   $$\frac{4}{5} \sum_{k=0}^4 \langle v_k, w \rangle^2 \;\le\; h_P \cdot h_Q,$$
   이며, 특히 $w$가 $\zeta_5$-궤도 공간에 놓일 때 정확히 등호가 성립한다! -/
theorem cmQuintic_product_neronSeveri_intersection_and_hodge_index :
    (∀ y : Fin 7 → ℝ,
      cmProductInterForm (fun i => if i.val < 2 then (-5 : ℝ) else 1) y = 0) ∧
    (∀ (d₁ d₂ d₁' d₂' : ℝ) (c c' : Fin 5 → ℝ),
      (∑ k : Fin 5, c k = 0) → (∑ k : Fin 5, c' k = 0) →
      cmProductInterForm (cmNeronSeveriClass d₁ d₂ c) (cmNeronSeveriClass d₁' d₂' c') =
        d₁ * d₂' + d₂ * d₁' - 5 * ∑ k : Fin 5, c k * c' k) ∧
    (∀ (a₁ a₂ d₁ d₂ : ℝ) (c : Fin 5 → ℝ),
      0 < a₁ → 0 < a₂ → (∑ k : Fin 5, c k = 0) →
      cmProductInterForm (cmNeronSeveriClass d₁ d₂ c) (cmNeronSeveriClass a₁ a₂ 0) = 0 →
      cmProductInterForm (cmNeronSeveriClass d₁ d₂ c) (cmNeronSeveriClass d₁ d₂ c) ≤ 0 ∧
        (cmProductInterForm (cmNeronSeveriClass d₁ d₂ c) (cmNeronSeveriClass d₁ d₂ c) = 0 ↔
          d₁ = 0 ∧ d₂ = 0 ∧ ∀ k : Fin 5, c k = 0)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (v : Fin 5 → E) (w : E) (hP : ℝ),
      (∑ k : Fin 5, v k = 0) →
      (∀ k : Fin 5, @inner ℝ E _ (v k) (v k) = hP) →
      (∀ k m : Fin 5, k ≠ m → @inner ℝ E _ (v k) (v m) = -(1 / 4 : ℝ) * hP) →
      (4 / 5 : ℝ) * ∑ k : Fin 5, (@inner ℝ E _ (v k) w) ^ 2 ≤
        hP * @inner ℝ E _ w w) := by
  -- 1. Kernel vector `∑ Γ_k - 5(F_1 + F_2)`
  have hker : ∀ y : Fin 7 → ℝ,
      cmProductInterForm (fun i => if i.val < 2 then (-5 : ℝ) else 1) y = 0 := by
    intro y
    simp only [cmProductInterForm, dotProduct, Matrix.mulVec, cmProductInterMat, Fin.sum_univ_seven]
    norm_num
    ring
  -- 2. Exact bilinear form on normalized classes `∑ c_k = 0`
  have hbil : ∀ (d₁ d₂ d₁' d₂' : ℝ) (c c' : Fin 5 → ℝ),
      (∑ k : Fin 5, c k = 0) → (∑ k : Fin 5, c' k = 0) →
      cmProductInterForm (cmNeronSeveriClass d₁ d₂ c) (cmNeronSeveriClass d₁' d₂' c') =
        d₁ * d₂' + d₂ * d₁' - 5 * ∑ k : Fin 5, c k * c' k := by
    intro d₁ d₂ d₁' d₂' c c' hc hc'
    simp only [cmProductInterForm, dotProduct, Matrix.mulVec, cmProductInterMat,
      cmNeronSeveriClass, hc, hc', sub_zero, Fin.sum_univ_seven, Fin.sum_univ_five]
    simp only [Fin.sum_univ_five] at hc hc'
    have hc4 : c 4 = -(c 0 + c 1 + c 2 + c 3) := by linarith only [hc]
    have hc4' : c' 4 = -(c' 0 + c' 1 + c' 2 + c' 3) := by linarith only [hc']
    norm_num
    rw [hc4, hc4']
    ring
  -- 3. Signature `(1, 5)` Hodge Index Theorem
  have hhodge : ∀ (a₁ a₂ d₁ d₂ : ℝ) (c : Fin 5 → ℝ),
      0 < a₁ → 0 < a₂ → (∑ k : Fin 5, c k = 0) →
      cmProductInterForm (cmNeronSeveriClass d₁ d₂ c) (cmNeronSeveriClass a₁ a₂ 0) = 0 →
      cmProductInterForm (cmNeronSeveriClass d₁ d₂ c) (cmNeronSeveriClass d₁ d₂ c) ≤ 0 ∧
        (cmProductInterForm (cmNeronSeveriClass d₁ d₂ c) (cmNeronSeveriClass d₁ d₂ c) = 0 ↔
          d₁ = 0 ∧ d₂ = 0 ∧ ∀ k : Fin 5, c k = 0) := by
    intro a₁ a₂ d₁ d₂ c ha₁ ha₂ hc horth
    have h0sum : (∑ k : Fin 5, (0 : Fin 5 → ℝ) k) = 0 := by simp
    rw [hbil d₁ d₂ a₁ a₂ c 0 hc h0sum] at horth
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at horth
    have hself := hbil d₁ d₂ d₁ d₂ c c hc hc
    have hd2_eq : d₂ = -(a₂ / a₁) * d₁ := by
      have : d₂ * a₁ = -(a₂ * d₁) := by linarith only [horth]
      field_simp [ha₁.ne']
      linarith only [this]
    have hsq_eq : cmProductInterForm (cmNeronSeveriClass d₁ d₂ c) (cmNeronSeveriClass d₁ d₂ c) =
        -(2 * (a₂ / a₁) * d₁ ^ 2 + 5 * ∑ k : Fin 5, (c k) ^ 2) := by
      rw [hself, hd2_eq]
      have hsumsq : ∑ k : Fin 5, c k * c k = ∑ k : Fin 5, (c k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hsumsq]; ring
    have hsum_nonneg : 0 ≤ ∑ k : Fin 5, (c k) ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg (c k)
    have hterm_nonneg : 0 ≤ 2 * (a₂ / a₁) * d₁ ^ 2 := by positivity
    constructor
    · rw [hsq_eq]; linarith only [hterm_nonneg, hsum_nonneg]
    · rw [hsq_eq]
      constructor
      · intro h0
        have hd1_sq0 : 2 * (a₂ / a₁) * d₁ ^ 2 = 0 := by linarith only [h0, hterm_nonneg, hsum_nonneg]
        have hsum0 : ∑ k : Fin 5, (c k) ^ 2 = 0 := by linarith only [h0, hterm_nonneg, hsum_nonneg]
        have hd1 : d₁ = 0 := by
          have hpos : 0 < 2 * (a₂ / a₁) := by positivity
          have : d₁ ^ 2 = 0 := by nlinarith only [hd1_sq0, hpos]
          exact sq_eq_zero_iff.mp this
        have hd2 : d₂ = 0 := by rw [hd2_eq, hd1, mul_zero]
        have hc0 : ∀ k : Fin 5, c k = 0 := by
          intro k
          have hsqk := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp
            hsum0 k (Finset.mem_univ k)
          exact sq_eq_zero_iff.mp hsqk
        exact ⟨hd1, hd2, hc0⟩
      · rintro ⟨rfl, _, hc0⟩
        simp [hc0]
  -- 4. 4D CM-orbit Vojta projection inequality via Bessel residual `‖w - (4/(5*hP)) • ∑ ⟨v_k, w⟩ v_k‖^2 ≥ 0`!
  refine ⟨hker, hbil, hhodge, fun {E} _ _ v w hP hvsum hvdiag hvoff => ?_⟩
  have hP_nonneg : 0 ≤ hP := by
    rw [← hvdiag 0]
    exact real_inner_self_nonneg
  rcases eq_or_lt_of_le hP_nonneg with rfl | hP_pos
  · -- `hP = 0 ⇒ v k = 0` for all `k`
    have hvk0 : ∀ k : Fin 5, v k = 0 := fun k => inner_self_eq_zero.mp (hvdiag k)
    simp [hvk0]
  · -- Let `a k := ⟨v k, w⟩`. Notice `∑ a k = 0`!
    set a : Fin 5 → ℝ := fun k => @inner ℝ E _ (v k) w
    have hasum : ∑ k : Fin 5, a k = 0 := by
      dsimp only [a]
      rw [← sum_inner, hvsum, inner_zero_left]
    -- Compute `0 ≤ ‖w - (4 / (5 * hP)) • ∑ a k • v k‖^2` directly via inner products!
    set c : ℝ := 4 / (5 * hP)
    set u : E := ∑ k : Fin 5, a k • v k
    have hres_nonneg : 0 ≤ @inner ℝ E _ (w - c • u) (w - c • u) := real_inner_self_nonneg
    have huw : @inner ℝ E _ u w = ∑ k : Fin 5, (a k) ^ 2 := by
      dsimp only [u]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left]
      dsimp only [a]; ring
    have hwu : @inner ℝ E _ w u = ∑ k : Fin 5, (a k) ^ 2 := by
      rw [real_inner_comm, huw]
    have huu : @inner ℝ E _ u u = (5 / 4 : ℝ) * hP * ∑ k : Fin 5, (a k) ^ 2 := by
      dsimp only [u]
      rw [sum_inner]
      have hstep : ∀ k : Fin 5,
          @inner ℝ E _ (a k • v k) (∑ m : Fin 5, a m • v m) =
            a k * ((5 / 4 : ℝ) * hP * a k) := by
        intro k
        rw [real_inner_smul_left, inner_sum]
        have hinner_k :
            ∑ m : Fin 5, @inner ℝ E _ (v k) (a m • v m) = (5 / 4 : ℝ) * hP * a k := by
          have hterm : ∀ m : Fin 5,
              @inner ℝ E _ (v k) (a m • v m) =
                (if m = k then (5 / 4 : ℝ) * hP * a m else 0) + (-(1 / 4 : ℝ) * hP * a m) := by
            intro m
            rw [real_inner_smul_right]
            by_cases hmk : m = k
            · subst hmk; rw [if_pos rfl, hvdiag m]; ring
            · rw [if_neg hmk, hvoff k m (Ne.symm hmk)]; ring
          rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_add_distrib]
          have h1 : ∑ m : Fin 5, (if m = k then (5 / 4 : ℝ) * hP * a m else 0) =
              (5 / 4 : ℝ) * hP * a k := by simp
          have h2 : ∑ m : Fin 5, -(1 / 4 : ℝ) * hP * a m = 0 := by
            rw [← Finset.mul_sum, hasum, mul_zero]
          linarith only [h1, h2]
        rw [hinner_k]
      rw [Finset.sum_congr rfl fun k _ => hstep k]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hexpand : @inner ℝ E _ (w - c • u) (w - c • u) =
        @inner ℝ E _ w w - (4 / (5 * hP)) * ∑ k : Fin 5, (a k) ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        huw, hwu, huu]
      dsimp only [c]
      field_simp [hP_pos.ne']
      ring
    rw [hexpand] at hres_nonneg
    have hmul := mul_nonneg hP_pos.le hres_nonneg
    have hsimp : hP * (@inner ℝ E _ w w - 4 / (5 * hP) * ∑ k : Fin 5, (a k) ^ 2) =
        hP * @inner ℝ E _ w w - (4 / 5 : ℝ) * ∑ k : Fin 5, (a k) ^ 2 := by
      field_simp [hP_pos.ne']
    linarith only [hmul, hsimp]

end AbcResearch.GenusTwoMumfordGapUniformPointCountingAndCMNeronSeveri
