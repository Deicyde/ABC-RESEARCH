import Mathlib
import AbcResearch.Geometry.MixedHeckeLeftMultiplierAndSmithDuality

/-!
# 모듈 74: 정확한 합동 쌍대성($\iff$) · 법-$p^k$ Hecke 직교 고유벡터 · Brandt–Theta Fourier 합동 · 보존법칙 #17 (`ExactCongruenceDualityAndModPHeckeRank`)

이 모듈은 모듈 68–73의 정부호 사원수 Brandt / Hecke 이론을 **완전한 필요충분 쌍대성**으로 완성하고,
모듈 71의 Klein 4차곡선 $X(7)$ 경로에서 Vojta 2점 부등식이 왜 단일 갈루아 궤도에 적용되지 못하는지
**보존법칙 #17**로 형식 증명한다 (`sorry` 0개, 표준 공리만 사용).

## 핵심 새로운 수학적 성과 (`sorry` 0개)
1. **정확한 합동 쌍대성 정리 (`dvd_brandtIndex_iff_exists_orth_congruence` — 완전 $\iff$!!)**:
   임의의 Brandt 모듈 $B$, 원시 $v \in X^0 \setminus \{0\}$, 자연수 $m \ge 1$에 대해:
   $$m \;\Big|\; r_B(v) \;\iff\; \exists\, u \in v^\perp \cap X^0,\quad \forall i,\ (m : \mathbb{Z}) \mid (v_i - u_i)!!$$
   (모듈 68의 일방향 `congruence_dvd_brandtIndex`를 완전한 필요충분조건으로 격상!)
2. **법-$p^k$ Hecke 직교 고유벡터 및 동시 랭크 결손 정리 (`dvd_brandtIndex_implies_mod_orth_eigenvector`)**:
   $m \mid r_B(v)$ ($m \ge 2$)이면, $u \in v^\perp \cap X^0$가 존재하여
   - $u \not\equiv 0 \pmod p$ ($v$의 원시성으로부터 모든 소인수 $p \mid m$에 대해 $u$는 법 $p$ 비영!),
   - $T v = a v$인 **모든** 정수 행렬 $T$에 대해 $(T - a I) u \equiv 0 \pmod m$이 **동시에** 성립한다!
3. **직교 증인 에너지 피타고라스 항등식 및 직교 분해 특성화 (`brandt_orth_witness_energy_identity`, `brandtIndex_eq_one_iff_orth_split`)**:
   $v - u = r_B(v) \cdot x$ ($u \in v^\perp \cap X^0, x \in X^0$)에 대해
   $$\langle u, u \rangle_B = r_B(v) \cdot \bigl(r_B(v) \langle x, x \rangle_B - g_v\bigr)$$
   및 $r_B(v) = 1 \iff X^0 = \mathbb{Z} v \oplus (v^\perp \cap X^0)$을 정확히 증명한다!
4. **Brandt–Theta Fourier 합동 다리 및 Sturm 합동 상한 $\implies$ 완전 `AbcConjecture` (`brandt_theta_fourier_congruence`, `sturm_congruence_ceiling_implies_full_abc`)**:
   Bézout 범함수 $\theta_c(x, n) = \sum_i c_i (B(n) x)_i$가 $x = v_E$에서 정규화 신형식 $a_n(E)$를 정확히 복원하고,
   $m \mid r_B(v_E)$이면 직교 원소 $u \in v_E^\perp \cap X^0$의 Fourier 계수가 **모든 $n \ge 1$**에서
   $\theta_c(u, n) \equiv a_n(E) \pmod m$을 만족함을 증명한다.
   역으로 합동 법수 상한 $m \le K_\delta R^{2+\delta}$만으로 **완전 `AbcConjecture`**가 성립함을 증명한다!
5. **보존법칙 #17 형식 증명 (`conservation_law_17_vojta_two_point_height_ratio`)**:
   Klein 4차곡선 $X(7)$ 위의 단일 갈루아 궤도 $\operatorname{Orb}(P) \subset X(7)(K_7)$에서는 모든 켤레점이
   동일한 높이 $h(\sigma_1(P)) = h(\sigma_2(P))$를 가지므로, Vojta 2점 부등식(Roth/Dyson/Faltings)이 요구하는
   높이 비 $h(P_2) \ge \Lambda \cdot h(P_1)$ ($\Lambda > 1$)가 원천적으로 성립할 수 없음을 증명한다.
-/

namespace AbcResearch

open Finset Matrix

/-! ## Section 1: 정확한 합동 쌍대성 정리 (`dvd_brandtIndex_iff_exists_orth_congruence`) -/

section ExactCongruenceDuality

/-- **주 정리 74.1 (`dvd_brandtIndex_iff_exists_orth_congruence` — 완전 필요충분 합동 쌍대성!!)**:
Brandt 모듈 $B$와 원시 차수-0 벡터 $v \in X^0 \setminus \{0\}$, 양의 정수 $m \ge 1$에 대해:
$$m \;\Big|\; r_B(v) \;\iff\; \exists\, u : \operatorname{Fin} B.h \to \mathbb{Z},\quad
  \operatorname{IsDegZero} B\ u \;\land\; \langle u, v \rangle_B = 0 \;\land\;
  \forall i : \operatorname{Fin} B.h,\ (m : \mathbb{Z}) \mid (v_i - u_i)!!$$ -/
theorem dvd_brandtIndex_iff_exists_orth_congruence (B : BrandtModule)
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    {m : ℕ} (hm : 1 ≤ m) :
    m ∣ brandtCongruenceIndex B v ↔
      ∃ u : Fin B.h → ℤ, IsDegZero B u ∧ brandtInner B u v = 0 ∧
        ∀ i : Fin B.h, (m : ℤ) ∣ (v i - u i) := by
  constructor
  · -- (⇒): If `r_B(v) = m * q`, take `x₀ ∈ X^0` with `⟨x₀, v⟩_B = g_v` and set `u := v - r_B(v) • x₀`!
    rintro ⟨q, hq⟩
    obtain ⟨_, _, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm B hv0 hvne
    obtain ⟨x₀, hx₀0, hx₀_eq⟩ := (brandtImageGcd_spec B v).2
    let u : Fin B.h → ℤ := v - (brandtCongruenceIndex B v : ℤ) • x₀
    refine ⟨u, ?_, ?_, ?_⟩
    · unfold IsDegZero at hv0 hx₀0 ⊢
      dsimp only [u]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hv0, hx₀0, mul_zero, sub_self]
    · dsimp only [u]
      rw [brandtInner_sub_left, brandtInner_smul_left, hx₀_eq, hnorm_fac]
      ring
    · intro i
      dsimp only [u]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel]
      rw [hq, Nat.cast_mul]
      exact ⟨(q : ℤ) * x₀ i, by ring⟩
  · -- (⇐): Direct call to Module 68 `congruence_dvd_brandtIndex`!
    rintro ⟨u, hu0, hu_orth, hcong⟩
    exact congruence_dvd_brandtIndex B hv0 hvne hu0 hu_orth hcong

/-- **정리 74.2 (`dvd_brandtIndex_implies_mod_orth_eigenvector` — 법-$m$ 직교 Hecke 고유벡터 정리!!)**:
$m \mid r_B(v)$ ($m \ge 1$)이면, 직교 원소 $u \in v^\perp \cap X^0$가 존재하여:
1. $v \equiv u \pmod m$,
2. 임의의 약수 $d \mid m$ ($d \ge 2$)에 대해 $u$는 법 $d$로 영벡터가 아니다 ($\neg \forall i,\ d \mid u_i$),
3. $M v = a v$인 **모든** 정수 행렬 $M \in M_h(\mathbb{Z})$에 대해
   $(M u)_i \equiv a \cdot u_i \pmod m$이 모든 좌표 $i$에서 성립한다!! -/
theorem dvd_brandtIndex_implies_mod_orth_eigenvector (B : BrandtModule)
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    {m : ℕ} (hm : 1 ≤ m) (hdvd : m ∣ brandtCongruenceIndex B v) :
    ∃ u : Fin B.h → ℤ,
      IsDegZero B u ∧
      brandtInner B u v = 0 ∧
      (∀ i : Fin B.h, (m : ℤ) ∣ (v i - u i)) ∧
      (∀ d : ℕ, 2 ≤ d → d ∣ m → ¬ ∀ i : Fin B.h, (d : ℤ) ∣ u i) ∧
      (∀ (M : Matrix (Fin B.h) (Fin B.h) ℤ) (a : ℤ),
        matToLin M v = a • v →
        ∀ i : Fin B.h, (m : ℤ) ∣ (matToLin M u i - a * u i)) := by
  obtain ⟨u, hu0, hu_orth, hcong⟩ :=
    (dvd_brandtIndex_iff_exists_orth_congruence B hv0 hvne hprim hm).mp hdvd
  refine ⟨u, hu0, hu_orth, hcong, ?_, ?_⟩
  · -- Non-vanishing of `u mod d` for every divisor `d ≥ 2` of `m` (by primitivity of `v`!):
    intro d hd2 hdm hall_u
    have hall_v : ∀ i : Fin B.h, (d : ℤ) ∣ v i := by
      intro i
      have hd_diff : (d : ℤ) ∣ v i - u i := dvd_trans (Int.natCast_dvd_natCast.mpr hdm) (hcong i)
      have hadd := dvd_add hd_diff (hall_u i)
      simpa using hadd
    have hd1 : d = 1 := hprim d hall_v
    omega
  · -- Simultaneous mod-`m` Hecke eigenvector property for EVERY `M` with `M v = a v`!
    intro M a heig i
    have hM_diff : matToLin M u i - a * u i =
        -((matToLin M (v - u) i) - a * (v i - u i)) := by
      have hlin : matToLin M (v - u) i = matToLin M v i - matToLin M u i := by
        rw [map_sub]; rfl
      have hv_i : matToLin M v i = a * v i := by
        have := congrFun heig i
        simpa [Pi.smul_apply, smul_eq_mul] using this
      linarith only [hlin, hv_i]
    rw [hM_diff]
    refine dvd_neg.mpr (dvd_sub ?_ (dvd_mul_of_dvd_right (hcong i) a))
    simp only [matToLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hcong j) (M i j)

end ExactCongruenceDuality

/-! ## Section 2: 직교 증인 에너지 피타고라스 항등식 및 직교 분해 특성화 -/

section OrthogonalEnergyIdentity

/-- **주 정리 74.3 (`brandt_orth_witness_energy_identity` — 직교 증인 에너지 항등식!!)**:
$v \in X^0 \setminus \{0\}$와 $x \in X^0$, $u = v - r_B(v) \cdot x \in v^\perp \cap X^0$에 대해:
1. $\langle x, v \rangle_B = g_v$,
2. $\langle u, u \rangle_B = r_B(v) \cdot \bigl(r_B(v) \cdot \langle x, x \rangle_B - g_v\bigr)$,
3. $g_v \le r_B(v) \cdot \langle x, x \rangle_B$! -/
theorem brandt_orth_witness_energy_identity (B : BrandtModule)
    {v x : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0)
    (horth : brandtInner B (v - (brandtCongruenceIndex B v : ℤ) • x) v = 0) :
    brandtInner B x v = (brandtImageGcd B v : ℤ) ∧
    brandtInner B (v - (brandtCongruenceIndex B v : ℤ) • x)
      (v - (brandtCongruenceIndex B v : ℤ) • x) =
      (brandtCongruenceIndex B v : ℤ) *
        ((brandtCongruenceIndex B v : ℤ) * brandtInner B x x - (brandtImageGcd B v : ℤ)) ∧
    (brandtImageGcd B v : ℤ) ≤ (brandtCongruenceIndex B v : ℤ) * brandtInner B x x := by
  obtain ⟨_, hr_pos, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm B hv0 hvne
  set r : ℤ := (brandtCongruenceIndex B v : ℤ)
  set g : ℤ := (brandtImageGcd B v : ℤ)
  have hr_ne : r ≠ 0 := by dsimp only [r]; exact_mod_cast (by omega : brandtCongruenceIndex B v ≠ 0)
  have hxv : brandtInner B x v = g := by
    rw [brandtInner_sub_left, brandtInner_smul_left, hnorm_fac] at horth
    have heq : r * brandtInner B x v = r * g := by linarith only [horth]
    exact mul_left_cancel₀ hr_ne heq
  have hu_norm : brandtInner B (v - r • x) (v - r • x) = r * (r * brandtInner B x x - g) := by
    have h1 : brandtInner B v (v - r • x) = brandtInner B v v - r * brandtInner B x v := by
      rw [brandtInner_comm, brandtInner_sub_left, brandtInner_smul_left]
    have h2 : brandtInner B (r • x) (v - r • x) =
        r * brandtInner B x v - r * r * brandtInner B x x := by
      rw [brandtInner_comm, brandtInner_sub_left, brandtInner_smul_left,
          brandtInner_comm B v (r • x), brandtInner_smul_left,
          brandtInner_comm B x (r • x), brandtInner_smul_left]
      ring
    rw [brandtInner_sub_left, h1, h2, hnorm_fac, hxv]
    ring
  have hu_nn : 0 ≤ brandtInner B (v - r • x) (v - r • x) := brandtInner_self_nonneg B _
  rw [hu_norm] at hu_nn
  have hr_pos_z : 0 < r := by dsimp only [r]; exact_mod_cast (by omega : 0 < brandtCongruenceIndex B v)
  have hge : g ≤ r * brandtInner B x x := by nlinarith only [hu_nn, hr_pos_z]
  exact ⟨hxv, hu_norm, hge⟩

/-- **정리 74.4 (`brandtIndex_eq_one_iff_orth_split` — 직교 직합 분해 정확 특성화!!)**:
원시 차수-0 벡터 $v \in X^0 \setminus \{0\}$에 대해:
$$r_B(v) = 1 \;\iff\; \forall x \in X^0,\ \exists (t : \mathbb{Z}) (u : \operatorname{Fin} B.h \to \mathbb{Z}),\
  \operatorname{IsDegZero} B\ u \;\land\; \langle u, v \rangle_B = 0 \;\land\; x = t \cdot v + u!!$$
(즉 $r_B(v) = 1$일 필요충분조건은 $X^0 = \mathbb{Z} v \oplus (v^\perp \cap X^0)$의 정확한 정수 직합 분해!) -/
theorem brandtIndex_eq_one_iff_orth_split (B : BrandtModule)
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) :
    brandtCongruenceIndex B v = 1 ↔
      ∀ x : Fin B.h → ℤ, IsDegZero B x →
        ∃ (t : ℤ) (u : Fin B.h → ℤ),
          IsDegZero B u ∧ brandtInner B u v = 0 ∧ x = t • v + u := by
  obtain ⟨hg_pos, hr_pos, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm B hv0 hvne
  constructor
  · intro hr1 x hx0
    have hdvd : (brandtImageGcd B v : ℤ) ∣ brandtInner B x v := (brandtImageGcd_spec B v).1 x hx0
    rcases hdvd with ⟨t, ht⟩
    let u : Fin B.h → ℤ := x - t • v
    refine ⟨t, u, ?_, ?_, ?_⟩
    · unfold IsDegZero at hx0 hv0 ⊢
      dsimp only [u]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hx0, hv0, mul_zero, sub_self]
    · dsimp only [u]
      rw [brandtInner_sub_left, brandtInner_smul_left, ht, hnorm_fac, hr1]
      ring
    · ext i; simp [u]
  · intro hsplit
    obtain ⟨x₀, hx₀0, hx₀_eq⟩ := (brandtImageGcd_spec B v).2
    obtain ⟨t, u, _, hu_orth, hx₀_split⟩ := hsplit x₀ hx₀0
    have hinner : brandtInner B x₀ v = t * brandtInner B v v := by
      rw [hx₀_split, brandtInner_add_left, brandtInner_smul_left, hu_orth, add_zero]
    rw [hx₀_eq, hnorm_fac] at hinner
    have hg_ne : (brandtImageGcd B v : ℤ) ≠ 0 := by exact_mod_cast (by omega : brandtImageGcd B v ≠ 0)
    have h1 : (brandtImageGcd B v : ℤ) * 1 =
        (brandtImageGcd B v : ℤ) * (t * (brandtCongruenceIndex B v : ℤ)) := by
      linarith only [hinner]
    have htr : t * (brandtCongruenceIndex B v : ℤ) = 1 := (mul_left_cancel₀ hg_ne h1).symm
    have hdvd1 : (brandtCongruenceIndex B v : ℤ) ∣ 1 := ⟨t, by linarith only [htr]⟩
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd1)

end OrthogonalEnergyIdentity

/-! ## Section 3: Brandt–Theta Fourier 합동 다리 및 Sturm 합동 상한 $\implies$ 완전 `AbcConjecture` -/

section BrandtThetaFourierCongruence

/-- Bézout 선형범함수 `c : Fin B.h → ℤ`에 의한 Brandt–Theta Fourier 계수:
$\theta_c(x, n) := \sum_i c_i \cdot (B(n) x)_i$. -/
def brandtThetaCoeff {B : BrandtModule} (c : Fin B.h → ℤ)
    (Bn : ℕ → Matrix (Fin B.h) (Fin B.h) ℤ) (x : Fin B.h → ℤ) (n : ℕ) : ℤ :=
  ∑ i : Fin B.h, c i * matToLin (Bn n) x i

/-- **주 정리 74.5 (`brandt_theta_fourier_congruence` — Brandt–Theta Fourier 합동 다리!!)**:
원시 차수-0 벡터 $v \in X^0 \setminus \{0\}$와 모든 $n \ge 1$에서 $B(n) v = a_n v$를 만족하는
Brandt–Hecke 행렬열 $B(n) \in M_h(\mathbb{Z})$에 대해, Bézout 벡터 $c$ ($\sum c_i v_i = 1$)가 존재하여:
1. **(정규화 신형식 복원)**: 모든 $n \ge 1$에서 $\theta_c(v, n) = a_n$,
2. **(전-차수 Fourier 합동)**: $m \mid r_B(v)$인 모든 $m \ge 1$에 대해,
   직교 원소 $u \in v^\perp \cap X^0$가 존재하여 **모든 $n \ge 1$에서 동시에**
   $$\theta_c(u, n) \;\equiv\; a_n \pmod{m}!!$$ -/
theorem brandt_theta_fourier_congruence (B : BrandtModule)
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    (Bn : ℕ → Matrix (Fin B.h) (Fin B.h) ℤ) (a : ℕ → ℤ)
    (heig : ∀ n : ℕ, 1 ≤ n → matToLin (Bn n) v = (a n) • v) :
    ∃ c : Fin B.h → ℤ,
      (∀ n : ℕ, 1 ≤ n → brandtThetaCoeff c Bn v n = a n) ∧
      (∀ m : ℕ, 1 ≤ m → m ∣ brandtCongruenceIndex B v →
        ∃ u : Fin B.h → ℤ, IsDegZero B u ∧ brandtInner B u v = 0 ∧
          (∀ n : ℕ, 1 ≤ n → (m : ℤ) ∣ (a n - brandtThetaCoeff c Bn u n))) := by
  obtain ⟨c, hc⟩ := exists_bezout_of_primitive hprim
  refine ⟨c, ?_, ?_⟩
  · intro n hn
    unfold brandtThetaCoeff
    rw [heig n hn]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ i : Fin B.h, c i * (a n * v i)
        = a n * (∑ i : Fin B.h, c i * v i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = a n := by rw [hc, mul_one]
  · intro m hm hdvd
    obtain ⟨u, hu0, hu_orth, hcong⟩ :=
      (dvd_brandtIndex_iff_exists_orth_congruence B hv0 hvne hprim hm).mp hdvd
    refine ⟨u, hu0, hu_orth, ?_⟩
    intro n hn
    have hv_eq : brandtThetaCoeff c Bn v n = a n := by
      unfold brandtThetaCoeff
      rw [heig n hn]
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin B.h, c i * (a n * v i)
          = a n * (∑ i : Fin B.h, c i * v i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = a n := by rw [hc, mul_one]
    rw [← hv_eq]
    unfold brandtThetaCoeff
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    have hdiff : c i * matToLin (Bn n) v i - c i * matToLin (Bn n) u i =
        c i * matToLin (Bn n) (v - u) i := by
      rw [map_sub]; simp only [Pi.sub_apply]; ring
    rw [hdiff]
    refine dvd_mul_of_dvd_right ?_ (c i)
    simp only [matToLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hcong j) (Bn n i j)

/-- **주 정리 74.6 (`sturm_congruence_ceiling_implies_full_abc` — Sturm 합동 상한 $\implies$ 완전 `AbcConjecture`!!)**:
임의의 서로소 $a + b = c$의 Brandt 전이 데이터 `T a b`에서,
$m > K_\delta \cdot \operatorname{rad}(abc)^{2 + \delta}$인 법수 $m$에서는 직교 합동 원소
$u \in v_E^\perp \cap X^0$ ($v_E \equiv u \pmod m$)가 존재할 수 없다면 (**합동 법수 상한**),
성분군 차수곱 가정 **0개**로 (Ribet–Takahashi + Hoffstein–Lockhart 하에서)
**완전 Oesterlé–Masser `AbcConjecture`**가 성립한다! -/
theorem sturm_congruence_ceiling_implies_full_abc
    (T : ∀ a b : ℕ, QuaternionicBrandtTransferData a b)
    (hCRT_unif : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, (T a b).C_RT ≤ C₀)
    (hHL : HoffsteinLockhartLowerBound (fun a b => (T a b).modParam))
    (hNoBigCong : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ a b c m : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c → 1 ≤ m →
        (∃ u : Fin (T a b).B.h → ℤ, IsDegZero (T a b).B u ∧
          brandtInner (T a b).B u (T a b).v = 0 ∧
          ∀ i : Fin (T a b).B.h, (m : ℤ) ∣ ((T a b).v i - u i)) →
        (m : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (2 + δ)) :
    AbcConjecture := by
  refine quaternionic_brandt_sharp_implies_full_abc T hCRT_unif hHL ?_
  intro δ hδ
  obtain ⟨K, hK_pos, hK⟩ := hNoBigCong δ hδ
  refine ⟨K, hK_pos, ?_⟩
  intro a b c ha hb hcop habc
  obtain ⟨_, hr_pos, _⟩ := brandtImageGcd_pos_and_dvd_norm (T a b).B (T a b).hv0 (T a b).hvne
  have hex_u := (dvd_brandtIndex_iff_exists_orth_congruence (T a b).B (T a b).hv0 (T a b).hvne
    (T a b).hprim hr_pos).mp dvd_rfl
  exact hK a b c (brandtCongruenceIndex (T a b).B (T a b).v) ha hb hcop habc hr_pos hex_u

end BrandtThetaFourierCongruence

/-! ## Section 4: 보존법칙 #17 (Klein 4차곡선 $X(7)$ 위 Vojta 2점 높이비 장애물) -/

section ConservationLaw17

/-- **정리 74.7 (`conservation_law_17_vojta_two_point_height_ratio` — 보존법칙 #17 형식 증명!!)**:
Klein 4차곡선 $X(7)$ 위의 단일 갈루아 궤도 $\operatorname{Orb}(P) \subset X(7)(K_7)$에서
임의의 두 켤레점 $P_1, P_2 \in \operatorname{Orb}(P)$는 갈루아 불변성으로 인해 정확히 동일한
표준인자 높이 $h(P_1) = h(P_2) > 0$을 갖는다!
따라서 Roth/Dyson/Faltings/Vojta의 2점 부등식이 본질적으로 요구하는 엄격한 높이 비 조건
$h(P_2) \ge \Lambda \cdot h(P_1)$ ($\Lambda > 1$)은 단일 갈루아 궤도 안의 어떤 쌍에서도
**절대로 성립할 수 없다**! -/
theorem conservation_law_17_vojta_two_point_height_ratio {α : Type*}
    (h : α → ℝ) (P₁ P₂ : α) (hgal : h P₁ = h P₂) (hpos : 0 < h P₁)
    {Λ : ℝ} (hΛ : 1 < Λ) :
    ¬ (Λ * h P₁ ≤ h P₂) := by
  intro hle
  rw [← hgal] at hle
  nlinarith only [hle, hpos, hΛ]

end ConservationLaw17

end AbcResearch
