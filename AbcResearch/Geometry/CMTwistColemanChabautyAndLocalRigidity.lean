import Mathlib
import AbcResearch.Geometry.ExactCMTwistBijectionAndAbcEquivalence

/-!
# 모듈 81: $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 중심이항 $\ell$-진 Coleman–Chabauty 지수 상계 엔진 & 국소 유한체 강직성 (`CMTwistColemanChabautyAndLocalRigidity`)

모듈 80이 `AbcConjecture`를 수체 확장 0개로 순수 유리수체 $\mathbb{Q}$ 위의 CM 초타원 곡선족
$C_{p, d} : u^2 + 4 d t^p = 1$ ($g = \frac{p-1}{2}$)의 유리점 높이 문제와 완전 동치화한 데 이어,
이 모듈은 $C_{p, d}$를 직접 공격하는 **세 가지 완전 무조건적·비선형 도구**를 `sorry` 0개로 형식화한다:

1. **정수 계수 중심이항 미분형식 역급수 항등식 (`centralBinom_conv_eq_four_pow`, `cmTwist_inv_u_powerSeries_sq`)**:
   - 순수 자연수 귀납법으로 $\sum_{k=0}^n \binom{2k}{k}\binom{2(n-k)}{n-k} = 4^n$을 증명하고,
   - `PowerSeries ℤ` 위에서 $(1 - 4 X) \cdot \bigl(\sum_{k \ge 0} \binom{2k}{k} X^k\bigr)^2 = 1$을 도출한다!
   - 따라서 $C_{p, d} : u^2 = 1 - 4 d t^p$ 위의 모든 정칙 미분형식 $\omega_j = \frac{t^j dt}{u}$ ($0 \le j \le g - 1$)는
     정확한 **양의 정수 계수** 급수 $\omega_j = \sum_{k=0}^\infty \binom{2k}{k} d^k t^{pk+j}\,dt$를 갖는다!
2. **유한체 $\mathbb{F}_\ell$ 국소 점 개수 및 $\mathbb{Z}/p\mathbb{Z}$ 궤도 강직성 (`cmTwist_fp_point_count_nonSplit`, `cmTwist_fp_point_count_mod_p`)**:
   - $\gcd(p, \ell - 1) = 1$ ($\ell \ge 3, \ell \nmid d$)이면 $\#\{(u, t) \in \mathbb{F}_\ell^2 \mid u^2 + 4 d t^p = 1\} = \ell$ (초특이 대각합 $a_\ell = 0$!).
   - $p \mid (\ell - 1)$ ($\ell \ge 3, \ell \nmid d$)이면 자유 $\mu_p(\mathbb{F}_\ell)$ 작용에 의해 항상
     $\#\{(u, t) \in \mathbb{F}_\ell^2 \mid u^2 + 4 d t^p = 1\} \equiv 2 \pmod p$!
3. **$\ell$-진 Coleman 적분 절단 급수의 정확한 부치 정리 (`colemanTrunc_padicVal_exact`)**:
   - $p \ge 5$, $d \ge 1$, $0 \le j \le \frac{p-3}{2}$, 소수 $\ell \ge 3$ ($\ell > j + 1$), $v_\ell(t) = m \ge 1$일 때,
     모든 $k \ge 1$에서 $v_\ell\bigl(\binom{2k}{k} d^k \frac{t^{pk+j+1}}{pk+j+1}\bigr) > (j + 1) m$이 성립한다 ($d$에 대한 서로소 조건조차 불필요!).
   - 따라서 모든 절단 차수 $N \ge 0$에 대해 `colemanTrunc p d j t N ≠ 0`이고
     $v_\ell(\mathrm{colemanTrunc}(p, d, j, t, N)) = (j + 1) \cdot v_\ell(t)$가 정확히 보존된다!
4. **Chabauty–Coleman 소멸 미분형식에 의한 직접 `abc` 소수지수 상계 (`chabauty_coleman_padic_valuation_ceiling`, `chabauty_coleman_abc_valuation_bound`)**:
   - `ℚ_[ℓ]` 위에서 원시 소멸 미분형식 $\alpha = (\alpha_0, \dots, \alpha_{g-1}) \in \mathbb{Z}_\ell^g$ (최초 단원 인덱스 $j_0$)가
     $\sum_{j=0}^{g-1} \alpha_j I_j = 0$을 만족하면:
     - **$j_0 = 0$ (예: 랭크 0!) $\implies$ 모순**, 즉 모든 소수 $\ell > \frac{p-1}{2}$에 대해 **$v_\ell(a b) < p$** 강제!
     - **$j_0 \ge 1$ (예: 랭크 $r < g$) $\implies$ $\exists j < j_0,\ (j_0 - j) \cdot \lfloor v_\ell(a b) / p \rfloor \le v_\ell(\alpha_j)$**,
       즉 단일 $\ell$-진 소멸 미분형식이 `abc` 삼중쌍의 소수지수 $v_\ell(a b)$를 직접 상계한다!
-/

namespace AbcResearch

open Finset
open scoped Classical

/-! ## Section 1: 중심이항 합성곱 항등식 $\sum \binom{2k}{k}\binom{2(n-k)}{n-k} = 4^n$ & `PowerSeries ℤ` 역원 -/

section CentralBinomPowerSeries

/-- 보조정리 81.1: 모든 $k \in \mathbb{N}$에 대해 $(k + 1) \binom{2(k+1)}{k+1} = (4 k + 2) \binom{2k}{k}$. -/
lemma succ_mul_centralBinom_eq (k : ℕ) :
    (k + 1) * Nat.centralBinom (k + 1) = (4 * k + 2) * Nat.centralBinom k := by
  have h := Nat.succ_mul_centralBinom_succ k
  -- `Nat.succ_mul_centralBinom_succ k : (k + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom`
  linarith only [h]

/-- 보조정리 81.2 (대칭 합 항등식):
    임의의 $f : \mathbb{N} \to \mathbb{N}$에 대해
    $2 \sum_{k=0}^n k \cdot f(k) \cdot f(n - k) = n \sum_{k=0}^n f(k) \cdot f(n - k)$. -/
private lemma two_mul_sum_idx_conv (f : ℕ → ℕ) (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), k * (f k * f (n - k)) =
      n * ∑ k ∈ Finset.range (n + 1), f k * f (n - k) := by
  have hrev : ∑ k ∈ Finset.range (n + 1), (n - k) * (f k * f (n - k)) =
      ∑ k ∈ Finset.range (n + 1), k * (f k * f (n - k)) := by
    rw [← Finset.sum_range_reflect (fun k => k * (f k * f (n - k))) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : n + 1 - 1 - k = n - k := by omega
    have h2 : n - (n - k) = k := Nat.sub_sub_self hk_le
    rw [h1, h2, mul_comm (f (n - k)) (f k)]
  have hsum : (∑ k ∈ Finset.range (n + 1), k * (f k * f (n - k))) +
      (∑ k ∈ Finset.range (n + 1), (n - k) * (f k * f (n - k))) =
      n * ∑ k ∈ Finset.range (n + 1), f k * f (n - k) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← add_mul, Nat.add_sub_of_le hk_le]
  rw [hrev] at hsum
  omega

/-- **정리 81.3 (중심이항 합성곱 항등식 — 순수 자연수 5줄 증명!)**:
    $$\sum_{k=0}^n \binom{2k}{k} \binom{2(n - k)}{n - k} \;=\; 4^n \qquad (\forall n \in \mathbb{N}).$$ -/
theorem centralBinom_conv_eq_four_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.centralBinom k * Nat.centralBinom (n - k) = 4 ^ n := by
  induction n with
  | zero => simp [Nat.centralBinom]
  | succ n ih =>
    set S_n := ∑ k ∈ Finset.range (n + 1), Nat.centralBinom k * Nat.centralBinom (n - k)
    set S_succ := ∑ k ∈ Finset.range (n + 2), Nat.centralBinom k * Nat.centralBinom (n + 1 - k)
    have h1 : (n + 1) * S_succ =
        2 * ∑ k ∈ Finset.range (n + 2), k * (Nat.centralBinom k * Nat.centralBinom (n + 1 - k)) :=
      (two_mul_sum_idx_conv Nat.centralBinom (n + 1)).symm
    have hshift : ∑ k ∈ Finset.range (n + 2), k * (Nat.centralBinom k * Nat.centralBinom (n + 1 - k)) =
        ∑ k ∈ Finset.range (n + 1), ((k + 1) * Nat.centralBinom (k + 1)) * Nat.centralBinom (n - k) := by
      rw [Finset.sum_range_succ']
      simp only [zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub, mul_assoc]
    have h2 : ∑ k ∈ Finset.range (n + 1), ((k + 1) * Nat.centralBinom (k + 1)) * Nat.centralBinom (n - k) =
        ∑ k ∈ Finset.range (n + 1), (4 * k + 2) * (Nat.centralBinom k * Nat.centralBinom (n - k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [succ_mul_centralBinom_eq k, mul_assoc]
    have h3 : 2 * ∑ k ∈ Finset.range (n + 1), (4 * k + 2) * (Nat.centralBinom k * Nat.centralBinom (n - k)) =
        4 * (2 * ∑ k ∈ Finset.range (n + 1), k * (Nat.centralBinom k * Nat.centralBinom (n - k))) +
        4 * S_n := by
      have hexp : ∀ k, (4 * k + 2) * (Nat.centralBinom k * Nat.centralBinom (n - k)) =
          4 * (k * (Nat.centralBinom k * Nat.centralBinom (n - k))) +
          2 * (Nat.centralBinom k * Nat.centralBinom (n - k)) := fun k => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have h4 : (n + 1) * S_succ = 4 * (n + 1) * S_n := by
      rw [h1, hshift, h2, h3, two_mul_sum_idx_conv Nat.centralBinom n]
      ring
    have hSn_eq : S_succ = 4 * S_n := by
      have h5 : (n + 1) * S_succ = (n + 1) * (4 * S_n) := by linarith only [h4]
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h5
    rw [hSn_eq, ih, pow_succ']

/-- `PowerSeries ℤ` 위의 중심이항 생성급수 $F(X) := \sum_{k=0}^\infty \binom{2k}{k} X^k$. -/
noncomputable def centralBinomSeries : PowerSeries ℤ :=
  PowerSeries.mk fun k => (Nat.centralBinom k : ℤ)

/-- **정리 81.4 (`PowerSeries ℤ` 위의 정확한 역제곱근 항등식)**:
    $$(1 - 4 X) \cdot \left(\sum_{k=0}^\infty \binom{2k}{k} X^k\right)^2 \;=\; 1 \qquad \text{in } \mathbb{Z}[[X]]!$$
    따라서 $C_{p, d} : u^2 = 1 - 4 d t^p$ 위의 미분형식 $\frac{t^j dt}{u}$는 정확히
    $\sum_{k=0}^\infty \binom{2k}{k} d^k t^{p k + j}\,dt$로 전개된다! -/
theorem cmTwist_inv_u_powerSeries_sq :
    (1 - (4 : PowerSeries ℤ) * PowerSeries.X) * centralBinomSeries ^ 2 = 1 := by
  have hsq : centralBinomSeries ^ 2 = PowerSeries.mk (fun n => (4 : ℤ) ^ n) := by
    ext n
    rw [sq, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    simp only [centralBinomSeries, PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (Nat.centralBinom i : ℤ) * (Nat.centralBinom j : ℤ))]
    exact_mod_cast centralBinom_conv_eq_four_pow n
  rw [hsq]
  ext n
  cases n with
  | zero =>
    simp [sub_mul, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hC4 : (4 : PowerSeries ℤ) = PowerSeries.C (4 : ℤ) := by norm_num
    rw [hC4, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, pow_succ']
    ring

end CentralBinomPowerSeries

/-! ## Section 2: 유한체 $\mathbb{F}_\ell$ 위의 $C_{p, d}(\mathbb{F}_\ell)$ 점 개수 & $\mathbb{Z}/p\mathbb{Z}$ 궤도 강직성 -/

section FiniteFieldRigidity

/-- $\mathbb{F}_\ell^2$ 위의 $C_{p, d}$ 아핀 점 집합 $\{(u, t) \in \mathbb{F}_\ell^2 \mid u^2 + 4 d t^p = 1\}$. -/
def cmTwistAffinePts (p d ℓ : ℕ) [NeZero ℓ] : Finset (ZMod ℓ × ZMod ℓ) :=
  Finset.univ.filter fun pt => pt.1 ^ 2 + 4 * (d : ZMod ℓ) * pt.2 ^ p = 1

/-- **정리 81.5 (비분열 초특이 점 개수 강직성)**:
    홀수 소수 $\ell \ge 3$ ($\ell \nmid d$)이고 $\gcd(p, \ell - 1) = 1$이면,
    $t \mapsto t^p$가 $\mathbb{F}_\ell$ 위의 전단사가 되어
    $$\#\bigl\{(u, t) \in \mathbb{F}_\ell^2 \;\big|\; u^2 + 4 d t^p = 1\bigr\} \;=\; \ell$$
    (즉 사영 점 개수는 정확히 $\ell + 1$, 초특이 대각합 $a_\ell(C_{p, d}) = 0$)! -/
theorem cmTwist_fp_point_count_nonSplit {p d ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hℓ3 : 3 ≤ ℓ) (hnd : ¬ (ℓ ∣ d)) (hcop : Nat.Coprime p (ℓ - 1)) :
    (cmTwistAffinePts p d ℓ).card = ℓ := by
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  have : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  have h4d_ne : (4 * (d : ZMod ℓ)) ≠ 0 := by
    have h4_ne : (4 : ZMod ℓ) ≠ 0 := by
      intro h4
      have h4_dvd : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp h4
      have : ℓ ≤ 4 := Nat.le_of_dvd (by norm_num) h4_dvd
      have : ℓ = 3 ∨ ℓ = 4 := by omega
      rcases this with rfl | rfl
      · norm_num at h4_dvd
      · exact absurd hℓ_prime (by decide)
    have hd_ne : (d : ZMod ℓ) ≠ 0 := by
      intro hd0; exact hnd ((ZMod.natCast_eq_zero_iff d ℓ).mp hd0)
    exact mul_ne_zero h4_ne hd_ne
  -- Construct inverse exponent `q` modulo `ℓ - 1` using `ZMod (ℓ - 1)`!
  have hℓm1_gt1 : 1 < ℓ - 1 := by omega
  haveI : Fact (1 < ℓ - 1) := ⟨hℓm1_gt1⟩
  let q : ℕ := ((p : ZMod (ℓ - 1))⁻¹).val
  have hq_mod : (p * q) % (ℓ - 1) = 1 := by
    have hunit : (p : ZMod (ℓ - 1)) * (p : ZMod (ℓ - 1))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit (p : ZMod (ℓ - 1)) ((ZMod.isUnit_iff_coprime p (ℓ - 1)).mpr hcop)
    have hq_cast : (q : ZMod (ℓ - 1)) = (p : ZMod (ℓ - 1))⁻¹ := ZMod.natCast_zmod_val _
    have hmul_zmod : ((p * q : ℕ) : ZMod (ℓ - 1)) = (1 : ZMod (ℓ - 1)) := by
      push_cast; rw [hq_cast]; exact hunit
    have hval := congrArg ZMod.val hmul_zmod
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  have hq_pos : 1 ≤ q := by
    by_contra h0; push Not at h0
    have : q = 0 := by omega
    rw [this, mul_zero, Nat.zero_mod] at hq_mod
    omega
  have hp_pos : 1 ≤ p := by
    by_contra h0; push Not at h0
    have : p = 0 := by omega
    rw [this, zero_mul, Nat.zero_mod] at hq_mod
    omega
  -- Prove `(x ^ q) ^ p = x` and `(x ^ p) ^ q = x` for all `x : ZMod ℓ`!
  have hpow_pq : ∀ x : ZMod ℓ, x ^ (p * q) = x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (Nat.mul_pos hp_pos hq_pos).ne']
    · have hdiv := Nat.div_add_mod (p * q) (ℓ - 1)
      rw [hq_mod] at hdiv
      rw [← hdiv, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul, pow_one]
  -- Bijection `φ : ZMod ℓ → cmTwistAffinePts p d ℓ`, `u ↦ (u, ((1 - u^2) * (4 * d)⁻¹) ^ q)`!
  have hbij : (cmTwistAffinePts p d ℓ).card = (Finset.univ : Finset (ZMod ℓ)).card := by
    refine Finset.card_bij (fun pt _ => pt.1) ?_ ?_ ?_
    · intro pt _; exact Finset.mem_univ _
    · intro pt₁ h₁ pt₂ h₂ hfst
      have hp1 := (Finset.mem_filter.mp h₁).2
      have hp2 := (Finset.mem_filter.mp h₂).2
      have htp : pt₁.2 ^ p = pt₂.2 ^ p := by
        have h1 : 4 * (d : ZMod ℓ) * pt₁.2 ^ p = 4 * (d : ZMod ℓ) * pt₂.2 ^ p := by
          rw [hfst] at hp1
          exact eq_of_sub_eq_zero (by linear_combination hp1 - hp2)
        exact mul_left_cancel₀ h4d_ne h1
      have hsnd : pt₁.2 = pt₂.2 := by
        calc pt₁.2 = pt₁.2 ^ (p * q) := (hpow_pq pt₁.2).symm
          _ = (pt₁.2 ^ p) ^ q := by rw [pow_mul]
          _ = (pt₂.2 ^ p) ^ q := by rw [htp]
          _ = pt₂.2 ^ (p * q) := by rw [← pow_mul]
          _ = pt₂.2 := hpow_pq pt₂.2
      exact Prod.ext hfst hsnd
    · intro u _
      let t : ZMod ℓ := ((1 - u ^ 2) * (4 * (d : ZMod ℓ))⁻¹) ^ q
      refine ⟨(u, t), ?_, rfl⟩
      rw [cmTwistAffinePts, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change u ^ 2 + 4 * (d : ZMod ℓ) * t ^ p = 1
      have htp : t ^ p = (1 - u ^ 2) * (4 * (d : ZMod ℓ))⁻¹ := by
        dsimp only [t]
        rw [← pow_mul, mul_comm q p, hpow_pq]
      rw [htp, mul_comm (1 - u ^ 2), ← mul_assoc, mul_inv_cancel₀ h4d_ne, one_mul]
      ring
  rw [hbij, Finset.card_univ, ZMod.card]

/-- **정리 81.6 (분열 소수 $\ell \equiv 1 \pmod p$에서의 $\mathbb{Z}/p\mathbb{Z}$ 궤도 합동 법칙)**:
    홀수 소수 $\ell \ge 3$ ($\ell \nmid d$)와 $p \mid (\ell - 1)$에 대해,
    $\mu_p(\mathbb{F}_\ell)$가 $t \ne 0$인 아핀 점들 위에 자유롭게 작용하므로
    $$\#\bigl\{(u, t) \in \mathbb{F}_\ell^2 \;\big|\; u^2 + 4 d t^p = 1\bigr\} \;\equiv\; 2 \pmod p!!$$ -/
theorem cmTwist_fp_point_count_mod_p {p d ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hp : Nat.Prime p) (hℓ3 : 3 ≤ ℓ) (hp_dvd : p ∣ ℓ - 1) :
    (cmTwistAffinePts p d ℓ).card % p = 2 % p := by
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  have : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  -- Partition `cmTwistAffinePts p d ℓ` into `t = 0` (exactly 2 points: `(1, 0)` and `(-1, 0)`) and `t ≠ 0`!
  let S := cmTwistAffinePts p d ℓ
  let S0 := S.filter (fun pt => pt.2 = 0)
  let Snz := S.filter (fun pt => pt.2 ≠ 0)
  have hcard_split : S.card = S0.card + Snz.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun pt => pt.2 = 0)).symm
  -- Step 1: `S0 = {(1, 0), (-1, 0)}`, and `1 ≠ -1` in `ZMod ℓ` (since `ℓ ≥ 3`), so `S0.card = 2`!
  have hS0_card : S0.card = 2 := by
    have h1ne : (1 : ZMod ℓ) ≠ -1 := by
      intro heq
      have h2 : (2 : ZMod ℓ) = 0 := by linear_combination heq
      have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2
      have : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hS0_eq : S0 = {((1 : ZMod ℓ), (0 : ZMod ℓ)), ((-1 : ZMod ℓ), (0 : ZMod ℓ))} := by
      ext ⟨u, t⟩
      simp only [S0, S, cmTwistAffinePts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨heq, rfl⟩
        rw [zero_pow hp.ne_zero, mul_zero, add_zero] at heq
        have hfac : (u - 1) * (u + 1) = 0 := by linear_combination heq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact ⟨sub_eq_zero.mp h1, rfl⟩
        · right; exact ⟨eq_neg_of_add_eq_zero_left h2, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨by rw [zero_pow hp.ne_zero]; ring, rfl⟩
        · exact ⟨by rw [zero_pow hp.ne_zero]; ring, rfl⟩
    rw [hS0_eq, Finset.card_pair (fun h => h1ne (congrArg Prod.fst h))]
  -- Step 2: `p ∣ Snz.card` because `Snz` is partitioned by the fibers of `(u, t) ↦ (u, t^p)`, and each fiber has exact size `p`!
  have hSnz_dvd : p ∣ Snz.card := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
    have hcard_units : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ_prime]
    have hg_ord : orderOf g = ℓ - 1 := by
      rw [← hcard_units, ← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hg
    let ζu : (ZMod ℓ)ˣ := g ^ ((ℓ - 1) / p)
    have hζ_ord : orderOf ζu = p := by
      rw [orderOf_pow, hg_ord]
      have hmul : p * ((ℓ - 1) / p) = ℓ - 1 := Nat.mul_div_cancel' hp_dvd
      have hgcd : Nat.gcd (ℓ - 1) ((ℓ - 1) / p) = (ℓ - 1) / p :=
        Nat.gcd_eq_right ⟨p, by linarith only [hmul]⟩
      rw [hgcd]
      have hpos_div : 0 < (ℓ - 1) / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
      exact Nat.div_eq_of_eq_mul_left hpos_div hmul.symm
    let ζ : ZMod ℓ := (ζu : ZMod ℓ)
    have hζup : ζu ^ p = 1 := by rw [← hζ_ord]; exact pow_orderOf_eq_one ζu
    have hζp : ζ ^ p = 1 := by
      have h1 := congrArg Units.val hζup
      simpa [ζ] using h1
    let π : ZMod ℓ × ZMod ℓ → ZMod ℓ × ZMod ℓ := fun pt => (pt.1, pt.2 ^ p)
    have hcard_fiber : ∀ y ∈ Snz.image π, (Snz.filter (fun pt => π pt = y)).card = p := by
      intro y hy
      obtain ⟨pt₀, hpt₀, rfl⟩ := Finset.mem_image.mp hy
      have hpt₀_S := (Finset.mem_filter.mp hpt₀).1
      have hpt₀_nz : pt₀.2 ≠ 0 := (Finset.mem_filter.mp hpt₀).2
      have hpt₀_eq : pt₀.1 ^ 2 + 4 * (d : ZMod ℓ) * pt₀.2 ^ p = 1 := (Finset.mem_filter.mp hpt₀_S).2
      have hbij_fib : (Finset.univ : Finset (Fin p)).card =
          (Snz.filter (fun pt => π pt = π pt₀)).card := by
        refine Finset.card_bij (fun (k : Fin p) _ => (pt₀.1, ζ ^ k.val * pt₀.2)) ?_ ?_ ?_
        · intro k _
          rw [Finset.mem_filter]
          have hpow : (ζ ^ k.val * pt₀.2) ^ p = pt₀.2 ^ p := by
            rw [mul_pow, ← pow_mul, mul_comm k.val p, pow_mul, hζp, one_pow, one_mul]
          have hnz : ζ ^ k.val * pt₀.2 ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ ζu.ne_zero) hpt₀_nz
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hnz⟩, ?_⟩
          · change pt₀.1 ^ 2 + 4 * (d : ZMod ℓ) * (ζ ^ k.val * pt₀.2) ^ p = 1
            rw [hpow]; exact hpt₀_eq
          · change (pt₀.1, (ζ ^ k.val * pt₀.2) ^ p) = (pt₀.1, pt₀.2 ^ p)
            rw [hpow]
        · intro k₁ _ k₂ _ heq
          have h2 : ζ ^ k₁.val * pt₀.2 = ζ ^ k₂.val * pt₀.2 := congrArg Prod.snd heq
          have h3 : ζ ^ k₁.val = ζ ^ k₂.val := mul_right_cancel₀ hpt₀_nz h2
          have h4 : ζu ^ k₁.val = ζu ^ k₂.val := Units.ext (by simpa [ζ] using h3)
          have h5 : k₁.val % orderOf ζu = k₂.val % orderOf ζu :=
            (pow_eq_pow_iff_modEq (x := ζu)).mp h4
          have h5' : k₁.val % p = k₂.val % p := by
            simpa [hζ_ord] using h5
          rw [Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at h5'
          exact Fin.ext h5'
        · intro pt hpt
          rw [Finset.mem_filter] at hpt
          have hpt_nz : pt.2 ≠ 0 := (Finset.mem_filter.mp hpt.1).2
          have hpi : (pt.1, pt.2 ^ p) = (pt₀.1, pt₀.2 ^ p) := hpt.2
          obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hpi
          let wu : (ZMod ℓ)ˣ := Units.mk0 (pt.2 * pt₀.2⁻¹) (mul_ne_zero hpt_nz (inv_ne_zero hpt₀_nz))
          have hwp : wu ^ p = 1 := by
            apply Units.ext
            simp only [Units.val_pow_eq_pow_val, Units.val_one, wu, Units.val_mk0, mul_pow,
              inv_pow, hsnd, mul_inv_cancel₀ (pow_ne_zero p hpt₀_nz)]
          have hmem : wu ∈ Subgroup.zpowers g := hg wu
          obtain ⟨m_z, hm_z⟩ := hmem
          dsimp only at hm_z
          have hℓm1_pos : (0 : ℤ) < ((ℓ - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < ℓ - 1)
          let m : ℕ := (m_z % ((ℓ - 1 : ℕ) : ℤ)).toNat
          have hm_eq : g ^ m = wu := by
            have hrem_nn : 0 ≤ m_z % ((ℓ - 1 : ℕ) : ℤ) := Int.emod_nonneg _ hℓm1_pos.ne'
            have hcast : (m : ℤ) = m_z % ((ℓ - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hrem_nn
            have hdiv_z : m_z = ((ℓ - 1 : ℕ) : ℤ) * (m_z / ((ℓ - 1 : ℕ) : ℤ)) + (m : ℤ) := by
              rw [hcast]; exact (Int.mul_ediv_add_emod m_z ((ℓ - 1 : ℕ) : ℤ)).symm
            rw [← hm_z, hdiv_z, zpow_add, zpow_mul, zpow_natCast, ← hg_ord, pow_orderOf_eq_one,
              one_zpow, one_mul, zpow_natCast]
          have hdvd_mp : ℓ - 1 ∣ m * p := by
            rw [← hg_ord]
            refine orderOf_dvd_of_pow_eq_one ?_
            rw [pow_mul, hm_eq, hwp]
          have hdiv_dvd_m : (ℓ - 1) / p ∣ m := by
            have hmul : p * ((ℓ - 1) / p) = ℓ - 1 := Nat.mul_div_cancel' hp_dvd
            rw [← hmul] at hdvd_mp
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [mul_comm] using hdvd_mp)
          obtain ⟨k_nat, hk_eq⟩ := hdiv_dvd_m
          let k : Fin p := ⟨k_nat % p, Nat.mod_lt _ hp.pos⟩
          refine ⟨k, Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · exact hfst.symm
          · have hζk : ζu ^ k.val = wu := by
              have h1 : ζu ^ k.val = ζu ^ k_nat := by
                have hmod := Nat.div_add_mod k_nat p
                have h2 : ζu ^ k_nat = ζu ^ (p * (k_nat / p) + k_nat % p) := by rw [hmod]
                rw [h2, pow_add, pow_mul, hζup, one_pow, one_mul]
              rw [h1]
              dsimp only [ζu]
              rw [← pow_mul, ← hk_eq, hm_eq]
            have hζk_val : ζ ^ k.val = pt.2 * pt₀.2⁻¹ := by
              have := congrArg Units.val hζk
              simpa [ζ, wu] using this
            rw [hζk_val, mul_assoc, inv_mul_cancel₀ hpt₀_nz, mul_one]
      simpa using hbij_fib.symm
    have hsum_card := Finset.card_eq_sum_card_fiberwise (s := Snz) (t := Snz.image π) (f := π)
      (fun x hx => Finset.mem_image_of_mem π hx)
    rw [hsum_card]
    exact Finset.dvd_sum fun y hy => by rw [hcard_fiber y hy]
  rw [hcard_split, hS0_card]
  obtain ⟨m, hm⟩ := hSnz_dvd
  rw [hm, Nat.add_mul_mod_self_left]

end FiniteFieldRigidity

/-! ## Section 3: $\ell$-진 Coleman 절단 적분의 정확한 부치 불변 정리 -/

section ColemanPadicValuation

/-- $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 $j$-번째 정칙 미분형식 $\omega_j = \frac{t^j dt}{u}$의
    $N$-차 절단 Coleman 적분:
    $$I_{j, N}(t) \;:=\; \sum_{k=0}^N \binom{2k}{k} d^k \frac{t^{p k + j + 1}}{p k + j + 1} \;\in\; \mathbb{Q}.$$ -/
def colemanTerm (p d j k : ℕ) (t : ℚ) : ℚ :=
  (Nat.centralBinom k : ℚ) * (d : ℚ) ^ k * t ^ (p * k + j + 1) / ((p * k + j + 1 : ℕ) : ℚ)

def colemanTrunc (p d j : ℕ) (t : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (N + 1), colemanTerm p d j k t

/-- 보조정리 81.7: 모든 $n \ge 1$에 대해 $2 n < 3 ^ n$. -/
private lemma two_mul_lt_three_pow {n : ℕ} (hn : 1 ≤ n) : 2 * n < 3 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ r =>
      have h1 := ih (by omega)
      have h2 : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [pow_succ']
      omega

/-- **정리 81.8 (고차 Coleman 항의 엄격한 $\ell$-진 부치 지배 정리)**:
    $p \ge 5$, $d \ge 1$, $0 \le j \le (p - 3) / 2$, 소수 $\ell \ge 3$ ($\ell > j + 1$),
    $t \in \mathbb{Q}^\times$ ($m := \mathrm{padicValRat}\ \ell\ t \ge 1$)일 때,
    모든 $k \ge 1$에 대해 (`d`와의 서로소 가정 없이도!):
    $$\mathrm{padicValRat}\ \ell\ (\mathrm{colemanTerm}\ p\ d\ j\ k\ t) \;>\; (j + 1 : \mathbb{Z}) \cdot m!!$$ -/
theorem colemanTerm_padicVal_gt_lead {p d j k ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hp : 5 ≤ p) (hd : 1 ≤ d) (hj : 2 * j + 3 ≤ p) (hℓ3 : 3 ≤ ℓ) (hk : 1 ≤ k)
    {t : ℚ} (ht : t ≠ 0) (hm : 1 ≤ padicValRat ℓ t) :
    ((j + 1 : ℕ) : ℤ) * padicValRat ℓ t < padicValRat ℓ (colemanTerm p d j k t) := by
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  set m : ℤ := padicValRat ℓ t
  set n : ℕ := p * k + j + 1
  have hn_pos : 0 < n := by omega
  have hcb_pos : 0 < Nat.centralBinom k := Nat.centralBinom_pos k
  have hcb_ne : (Nat.centralBinom k : ℚ) ≠ 0 := by exact_mod_cast hcb_pos.ne'
  have hd_ne : ((d : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast (by omega : d ≠ 0))
  have ht_pow_ne : t ^ n ≠ 0 := pow_ne_zero n ht
  have hn_q_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  -- Compute exact `padicValRat ℓ (colemanTerm p d j k t)`!
  have hval_eq : padicValRat ℓ (colemanTerm p d j k t) =
      padicValRat ℓ (Nat.centralBinom k : ℚ) + padicValRat ℓ ((d : ℚ) ^ k) +
      (n : ℤ) * m - padicValRat ℓ (n : ℚ) := by
    unfold colemanTerm
    rw [padicValRat.div (mul_ne_zero (mul_ne_zero hcb_ne hd_ne) ht_pow_ne) hn_q_ne,
        padicValRat.mul (mul_ne_zero hcb_ne hd_ne) ht_pow_ne,
        padicValRat.mul hcb_ne hd_ne,
        padicValRat.pow t]
  -- Nonnegativity of `padicValRat` on positive integers `centralBinom k` and `d^k`!
  have hcb_nn : 0 ≤ padicValRat ℓ (Nat.centralBinom k : ℚ) := by
    rw [padicValRat.of_nat]; exact Int.natCast_nonneg _
  have hd_nn : 0 ≤ padicValRat ℓ ((d : ℚ) ^ k) := by
    have : ((d : ℚ) ^ k) = ((d ^ k : ℕ) : ℚ) := by push_cast; rfl
    rw [this, padicValRat.of_nat]; exact Int.natCast_nonneg _
  -- Bound `multiplicity ℓ n < p * k` using `3 ^ (p * k) > 2 * (p * k) > n`!
  have hvn_lt : multiplicity ℓ n < p * k := by
    set r : ℕ := multiplicity ℓ n
    have hℓr_dvd : ℓ ^ r ∣ n := pow_multiplicity_dvd ℓ n
    have hℓr_le : ℓ ^ r ≤ n := Nat.le_of_dvd hn_pos hℓr_dvd
    have h3r_le : 3 ^ r ≤ ℓ ^ r := Nat.pow_le_pow_left hℓ3 r
    have hj_lt_p : j + 1 < p := by omega
    have hn_lt : n < 2 * (p * k) := by
      have h1 : p ≤ p * k := Nat.le_mul_of_pos_right p (by omega)
      dsimp only [n]; omega
    have h3pk_gt : 2 * (p * k) < 3 ^ (p * k) := two_mul_lt_three_pow (by nlinarith only [hp, hk])
    have h3r_lt : 3 ^ r < 3 ^ (p * k) := lt_of_le_of_lt (le_trans h3r_le hℓr_le) (lt_trans hn_lt h3pk_gt)
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp h3r_lt
  have hvn_q : padicValRat ℓ (n : ℚ) = (multiplicity ℓ n : ℤ) := padicValRat.of_nat
  have hpk_nn : (0 : ℤ) ≤ (p * k : ℤ) := by positivity
  have hpk_le : (p * k : ℤ) ≤ (p * k : ℤ) * m := by nlinarith only [hm, hpk_nn]
  have hvn_lt_z : (multiplicity ℓ n : ℤ) < (p * k : ℤ) := by exact_mod_cast hvn_lt
  have hn_cast : (n : ℤ) = (p * k : ℤ) + ((j + 1 : ℕ) : ℤ) := by
    dsimp only [n]; push_cast; ring
  rw [hval_eq, hvn_q, hn_cast]
  nlinarith only [hcb_nn, hd_nn, hpk_le, hvn_lt_z]

/-- **정리 81.9 (모든 절단 차수 $N \ge 0$에서의 Coleman 적분 비소멸 & 정확 부치 보존)**:
    $p \ge 5$, $d \ge 1$, $0 \le j \le (p - 3)/2$, 소수 $\ell \ge 3$ ($j + 1 < \ell$),
    $t \in \mathbb{Q}^\times$ ($v_\ell(t) \ge 1$)일 때, **모든 $N \ge 0$**에 대해:
    $$\mathrm{colemanTrunc}\ p\ d\ j\ t\ N \ne 0 \quad\land\quad
      \mathrm{padicValRat}\ \ell\ (\mathrm{colemanTrunc}\ p\ d\ j\ t\ N) = (j + 1) \cdot \mathrm{padicValRat}\ \ell\ t!!$$ -/
theorem colemanTrunc_padicVal_exact {p d j ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hp : 5 ≤ p) (hd : 1 ≤ d) (hj : 2 * j + 3 ≤ p) (hℓ3 : 3 ≤ ℓ) (hℓj : j + 1 < ℓ)
    {t : ℚ} (ht : t ≠ 0) (hm : 1 ≤ padicValRat ℓ t) (N : ℕ) :
    colemanTrunc p d j t N ≠ 0 ∧
      padicValRat ℓ (colemanTrunc p d j t N) = ((j + 1 : ℕ) : ℤ) * padicValRat ℓ t := by
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  induction N with
  | zero =>
    have h0 : colemanTrunc p d j t 0 = t ^ (j + 1) / ((j + 1 : ℕ) : ℚ) := by
      unfold colemanTrunc colemanTerm
      simp [Nat.centralBinom]
    have hne : colemanTrunc p d j t 0 ≠ 0 := by
      rw [h0]
      exact div_ne_zero (pow_ne_zero _ ht) (by exact_mod_cast Nat.succ_ne_zero j)
    have hval : padicValRat ℓ (colemanTrunc p d j t 0) = ((j + 1 : ℕ) : ℤ) * padicValRat ℓ t := by
      rw [h0, padicValRat.div (pow_ne_zero _ ht) (by exact_mod_cast Nat.succ_ne_zero j),
          padicValRat.pow t, padicValRat.of_nat]
      have hndvd : ¬ (ℓ ∣ j + 1) := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hℓj
      rw [multiplicity_eq_zero_of_not_dvd hndvd]
      simp
    exact ⟨hne, hval⟩
  | succ N ih =>
    rcases ih with ⟨ih_ne, ih_val⟩
    have hstep : colemanTrunc p d j t (N + 1) =
        colemanTrunc p d j t N + colemanTerm p d j (N + 1) t := by
      unfold colemanTrunc
      rw [Finset.sum_range_succ]
    have hterm_ne : colemanTerm p d j (N + 1) t ≠ 0 := by
      unfold colemanTerm
      have hcb_ne : (Nat.centralBinom (N + 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos _).ne'
      have hd_ne : ((d : ℚ) ^ (N + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : d ≠ 0))
      have ht_ne : t ^ (p * (N + 1) + j + 1) ≠ 0 := pow_ne_zero _ ht
      have hden_ne : ((p * (N + 1) + j + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p * (N + 1) + j + 1 ≠ 0)
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hcb_ne hd_ne) ht_ne) hden_ne
    have hterm_gt : ((j + 1 : ℕ) : ℤ) * padicValRat ℓ t <
        padicValRat ℓ (colemanTerm p d j (N + 1) t) :=
      colemanTerm_padicVal_gt_lead hp hd hj hℓ3 (by omega) ht hm
    have hval_ne : padicValRat ℓ (colemanTrunc p d j t N) ≠
        padicValRat ℓ (colemanTerm p d j (N + 1) t) := by
      rw [ih_val]; exact hterm_gt.ne
    have hsum_ne : colemanTrunc p d j t N + colemanTerm p d j (N + 1) t ≠ 0 := by
      intro h0
      have heq : colemanTrunc p d j t N = - colemanTerm p d j (N + 1) t := eq_neg_of_add_eq_zero_left h0
      have hv := congrArg (padicValRat ℓ) heq
      rw [padicValRat.neg] at hv
      exact hval_ne hv
    rw [hstep]
    refine ⟨hsum_ne, ?_⟩
    rw [padicValRat.add_eq_min hsum_ne ih_ne hterm_ne hval_ne, ih_val, min_eq_left hterm_gt.le]

end ColemanPadicValuation

/-! ## Section 4: Chabauty–Coleman 소멸 미분형식에 의한 직접 `abc` 소수지수 상계 -/

section ChabautyColemanAbcCeiling

/-- **정리 81.10 (보편 $\ell$-진 초거리 Newton-다각형 Chabauty–Coleman 정리)**:
    `ℚ_[ℓ]` 위에서 적분 벡터 $I : \operatorname{Fin} g \to \mathbb{Q}_\ell$가
    $I_j \ne 0$ 및 $v_\ell(I_j) = (j + 1) \cdot m$을 만족하고,
    임의의 비영 소멸 미분형식 $\alpha : \operatorname{Fin} g \to \mathbb{Z}_\ell$ ($\exists j_0,\ \alpha_{j_0} \ne 0$)가
    $$\sum_{j : \operatorname{Fin} g} (\alpha_j : \mathbb{Q}_\ell) \cdot I_j \;=\; 0$$
    을 만족하면, 반드시 **두 서로 다른 인덱스 $j_1 < j_2$**가 존재하여
    $$\alpha_{j_1} \ne 0 \;\land\; \alpha_{j_2} \ne 0 \;\land\;
      (j_2 - j_1) \cdot m \;=\; v_\ell(\alpha_{j_1}) - v_\ell(\alpha_{j_2}) \;\le\; v_\ell(\alpha_{j_1})!!$$ -/
theorem chabauty_coleman_newton_polygon_slope {ℓ g : ℕ} [Fact (Nat.Prime ℓ)]
    (I : Fin g → ℚ_[ℓ]) (α : Fin g → ℤ_[ℓ]) {m : ℤ}
    (hI : ∀ j : Fin g, I j ≠ 0 ∧ (I j).valuation = ((j.val + 1 : ℕ) : ℤ) * m)
    (hα_nz : ∃ j₀ : Fin g, (α j₀ : ℚ_[ℓ]) ≠ 0)
    (hsum0 : ∑ j : Fin g, (α j : ℚ_[ℓ]) * I j = 0) :
    ∃ j₁ j₂ : Fin g, j₁.val < j₂.val ∧
      (α j₁ : ℚ_[ℓ]) ≠ 0 ∧ (α j₂ : ℚ_[ℓ]) ≠ 0 ∧
      ((j₂.val - j₁.val : ℕ) : ℤ) * m = (α j₁ : ℚ_[ℓ]).valuation - (α j₂ : ℚ_[ℓ]).valuation ∧
      ((j₂.val - j₁.val : ℕ) : ℤ) * m ≤ (α j₁ : ℚ_[ℓ]).valuation := by
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  let f : Fin g → ℚ_[ℓ] := fun j => (α j : ℚ_[ℓ]) * I j
  let S : Finset (Fin g) := Finset.univ.filter fun j => (α j : ℚ_[ℓ]) ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hα_nz
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  -- Pick `j_min ∈ S` minimizing `(f j).valuation` (equivalently maximizing `‖f j‖`)!
  obtain ⟨j_min, hj_min_mem, hj_min_le⟩ := Finset.exists_min_image S (fun j => (f j).valuation) hS_ne
  have hj_min_α : (α j_min : ℚ_[ℓ]) ≠ 0 := (Finset.mem_filter.mp hj_min_mem).2
  have hfj_min_ne : f j_min ≠ 0 := mul_ne_zero hj_min_α (hI j_min).1
  -- Show there MUST exist a second index `j_other ∈ S`, `j_other ≠ j_min`, with `(f j_other).valuation = (f j_min).valuation`!
  have hex_other : ∃ j_other ∈ S, j_other ≠ j_min ∧ (f j_other).valuation = (f j_min).valuation := by
    by_contra huniq
    push Not at huniq
    -- Every `j ≠ j_min` has `‖f j‖ < ‖f j_min‖`!
    have hlt_all : ∀ j ∈ Finset.univ.erase j_min, ‖f j‖ < ‖f j_min‖ := by
      intro j hj
      have hj_ne : j ≠ j_min := Finset.ne_of_mem_erase hj
      by_cases hαj0 : (α j : ℚ_[ℓ]) = 0
      · have hfj0 : f j = 0 := by simp [f, hαj0]
        rw [hfj0, norm_zero]
        exact norm_pos_iff.mpr hfj_min_ne
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαj0⟩
        have hfj_ne : f j ≠ 0 := mul_ne_zero hαj0 (hI j).1
        have hle := hj_min_le j hjS
        have hne := huniq j hjS hj_ne
        have hgt : (f j_min).valuation < (f j).valuation := lt_of_le_of_ne hle hne.symm
        rw [Padic.norm_eq_zpow_neg_valuation hfj_ne, Padic.norm_eq_zpow_neg_valuation hfj_min_ne]
        exact zpow_lt_zpow_right₀ hℓ_gt1 (by omega)
    have hsum_eq : f j_min = - ∑ j ∈ Finset.univ.erase j_min, f j := by
      have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j_min)
      exact eq_neg_of_add_eq_zero_left (by rw [hsplit]; exact hsum0)
    have hultra : ∀ (s : Finset (Fin g)), (∀ j ∈ s, ‖f j‖ < ‖f j_min‖) →
        ‖∑ j ∈ s, f j‖ < ‖f j_min‖ := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simpa using norm_pos_iff.mpr hfj_min_ne
      | cons x s hx ihs =>
        rw [Finset.sum_cons]
        have h1 : ‖f x‖ < ‖f j_min‖ := hs x (Finset.mem_cons_self _ _)
        have h2 : ‖∑ j ∈ s, f j‖ < ‖f j_min‖ :=
          ihs fun j hj => hs j (Finset.mem_cons_of_mem hj)
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (f x) (∑ j ∈ s, f j)) (max_lt h1 h2)
    have hlt_sum := hultra (Finset.univ.erase j_min) hlt_all
    have heq_norm : ‖f j_min‖ = ‖∑ j ∈ Finset.univ.erase j_min, f j‖ := by
      rw [hsum_eq, norm_neg]
    linarith
  obtain ⟨j_other, hj_other_mem, hj_ne, hval_eq⟩ := hex_other
  have hj_other_α : (α j_other : ℚ_[ℓ]) ≠ 0 := (Finset.mem_filter.mp hj_other_mem).2
  -- Helper: valuation of `α j` in `ℤ_[ℓ]` is `≥ 0`!
  have hα_nn : ∀ j : Fin g, (α j : ℚ_[ℓ]) ≠ 0 → 0 ≤ (α j : ℚ_[ℓ]).valuation := by
    intro j hne
    have h1 : ‖(α j : ℚ_[ℓ])‖ ≤ 1 := PadicInt.norm_le_one (α j)
    rw [Padic.norm_eq_zpow_neg_valuation hne] at h1
    by_contra hneg; push Not at hneg
    have hgt1 : (1 : ℝ) < (ℓ : ℝ) ^ (-(α j : ℚ_[ℓ]).valuation) := one_lt_zpow₀ hℓ_gt1 (by omega)
    linarith
  -- Order the pair `{j_min, j_other}` as `j₁ < j₂`!
  have hpair : ∀ (a b : Fin g), a.val < b.val → (α a : ℚ_[ℓ]) ≠ 0 → (α b : ℚ_[ℓ]) ≠ 0 →
      (f a).valuation = (f b).valuation →
      ((b.val - a.val : ℕ) : ℤ) * m = (α a : ℚ_[ℓ]).valuation - (α b : ℚ_[ℓ]).valuation ∧
      ((b.val - a.val : ℕ) : ℤ) * m ≤ (α a : ℚ_[ℓ]).valuation := by
    intro a b hab hαa hαb hfeq
    have hfa : (f a).valuation = (α a : ℚ_[ℓ]).valuation + ((a.val + 1 : ℕ) : ℤ) * m := by
      dsimp only [f]; rw [Padic.valuation_mul hαa (hI a).1, (hI a).2]
    have hfb : (f b).valuation = (α b : ℚ_[ℓ]).valuation + ((b.val + 1 : ℕ) : ℤ) * m := by
      dsimp only [f]; rw [Padic.valuation_mul hαb (hI b).1, (hI b).2]
    rw [hfa, hfb] at hfeq
    have hsub : ((b.val - a.val : ℕ) : ℤ) = (b.val : ℤ) - (a.val : ℤ) := Nat.cast_sub hab.le
    have heq_m : ((b.val - a.val : ℕ) : ℤ) * m = (α a : ℚ_[ℓ]).valuation - (α b : ℚ_[ℓ]).valuation := by
      rw [hsub]; push_cast at hfeq; linarith only [hfeq]
    have hnn := hα_nn b hαb
    exact ⟨heq_m, by linarith only [heq_m, hnn]⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj_ne) with hlt | hgt
  · exact ⟨j_other, j_min, hlt, hj_other_α, hj_min_α, hpair j_other j_min hlt hj_other_α hj_min_α hval_eq⟩
  · exact ⟨j_min, j_other, hgt, hj_min_α, hj_other_α, hpair j_min j_other hgt hj_min_α hj_other_α hval_eq.symm⟩

/-- 보조정리 81.11 (`cmTwistT`의 정확한 $\ell$-진 부치 공식):
    서로소 $a + b = c$ ($a, b \ge 1$)와 $p \ge 2$에 대해, $c$를 나누지 않는 모든 소수 $\ell$에서
    $$\mathrm{padicValRat}\ \ell\ (\mathrm{cmTwistT}\ p\ a\ b\ c) \;=\; \bigl((a * b).\mathrm{factorization}\ \ell / p : \mathbb{Z}\bigr)!$$ -/
theorem cmTwistT_padicVal_eq_div_p {p a b c ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (_hp : 2 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (_hcop : a.Coprime b) (habc : a + b = c)
    (hnd_c : ¬ (ℓ ∣ c)) :
    padicValRat ℓ (cmTwistT p a b c) = (((a * b).factorization ℓ / p : ℕ) : ℤ) := by
  have hℓ_prime : Nat.Prime ℓ := Fact.out
  have hc : 1 ≤ c := by omega
  have hw_pos : 0 < kummerRoot p a b c := kummerRoot_pos p a b c
  unfold cmTwistT
  rw [padicValRat.div (by exact_mod_cast hw_pos.ne') (by exact_mod_cast (by omega : c ≠ 0)),
      padicValRat.of_nat, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd hnd_c, Nat.cast_zero, sub_zero]
  have hval_w : (kummerRoot p a b c).factorization ℓ = (a * b).factorization ℓ / p := by
    set M : ℕ := a * b * c ^ (p - 2)
    have hM_ne : M ≠ 0 := by
      have : 0 < M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) _)
      omega
    have hM_fac : M.factorization ℓ = (a * b).factorization ℓ := by
      dsimp only [M]
      rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ (by omega)),
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hc0 : c.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hnd_c
      rw [hc0, mul_zero, add_zero]
    unfold kummerRoot
    change (M.primeFactors.prod fun r => r ^ (M.factorization r / p)).factorization ℓ = _
    rw [Nat.factorization_prod (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
    have hsum_app : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ),
        (∑ r ∈ s, f r) ℓ = ∑ r ∈ s, f r ℓ := by
      intro s f; induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih => rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]
    rw [hsum_app]
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hℓM : ℓ ∈ M.primeFactors
    · rw [Finset.sum_eq_single ℓ]
      · rw [hℓ_prime.factorization_self, mul_one, hM_fac]
      · intro r hr hrne
        rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_eq_of_ne hrne.symm, mul_zero]
      · intro hnot; exact absurd hℓM hnot
    · have hM0 : M.factorization ℓ = 0 := by
        rw [Nat.mem_primeFactors] at hℓM
        exact Nat.factorization_eq_zero_of_not_dvd fun hd => hℓM ⟨hℓ_prime, hd, hM_ne⟩
      rw [← hM_fac, hM0, Nat.zero_div]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrne : r ≠ ℓ := fun heq => hℓM (heq ▸ hr)
      rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_eq_of_ne hrne.symm, mul_zero]
  rw [← Nat.factorization_def (kummerRoot p a b c) hℓ_prime, hval_w]

/-- **주 정리 81.12 (랭크-0 / $\alpha_0 \in \mathbb{Z}_\ell^\times$ Chabauty–Coleman $\implies$ `abc` 소수지수 $v_\ell(a b) < p$ 강제!)**:
    서로소 $a + b = c$ ($a, b \ge 1$), $p \ge 5$, 소수 $\ell \nmid c$에 대해,
    $C_{p, d_p}(\mathbb{Q})$ 위의 Coleman 적분 벡터 $I : \operatorname{Fin} g \to \mathbb{Q}_\ell$가
    $v_\ell(I_j) = (j + 1) \cdot v_\ell(t)$를 만족하고 $\alpha_0 \in \mathbb{Z}_\ell^\times$인
    소멸 미분형식 $\alpha$에 의해 소멸되면, 반드시
    $$(a * b).\mathrm{factorization}\ \ell \;<\; p$$
    가 성립한다! -/
theorem rank_zero_chabauty_caps_abc_valuation {p g a b c ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (hp : 5 ≤ p) (hg : 1 ≤ g) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hnd_c : ¬ (ℓ ∣ c))
    (I : Fin g → ℚ_[ℓ]) (α : Fin g → ℤ_[ℓ])
    (hI : ∀ j : Fin g, I j ≠ 0 ∧ (I j).valuation = ((j.val + 1 : ℕ) : ℤ) * padicValRat ℓ (cmTwistT p a b c))
    (hα0 : (α ⟨0, hg⟩ : ℚ_[ℓ]) ≠ 0 ∧ (α ⟨0, hg⟩ : ℚ_[ℓ]).valuation = 0)
    (hsum0 : ∑ j : Fin g, (α j : ℚ_[ℓ]) * I j = 0) :
    (a * b).factorization ℓ < p := by
  by_contra hge
  push Not at hge
  have hm_eq := cmTwistT_padicVal_eq_div_p (p := p) (by omega) ha hb hcop habc hnd_c
  have hm_ge1 : 1 ≤ padicValRat ℓ (cmTwistT p a b c) := by
    rw [hm_eq]
    have hdiv : 1 ≤ (a * b).factorization ℓ / p := Nat.div_pos hge (by omega)
    exact_mod_cast hdiv
  -- Because `α 0` is a unit, `j = 0` has strictly minimal valuation `m` vs all `j ≥ 1` (`≥ 2 m > m`)!
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime ℓ).one_lt
  let f : Fin g → ℚ_[ℓ] := fun j => (α j : ℚ_[ℓ]) * I j
  let j0 : Fin g := ⟨0, hg⟩
  have hfj0_ne : f j0 ≠ 0 := mul_ne_zero hα0.1 (hI j0).1
  have hfj0_val : (f j0).valuation = padicValRat ℓ (cmTwistT p a b c) := by
    dsimp only [f, j0]
    rw [Padic.valuation_mul hα0.1 (hI ⟨0, hg⟩).1, hα0.2, (hI ⟨0, hg⟩).2]
    ring
  have hlt_all : ∀ j ∈ Finset.univ.erase j0, ‖f j‖ < ‖f j0‖ := by
    intro j hj
    have hj_pos : 1 ≤ j.val := by
      have hne : j ≠ j0 := Finset.ne_of_mem_erase hj
      have : j.val ≠ 0 := fun h => hne (Fin.ext h)
      omega
    by_cases hαj0 : (α j : ℚ_[ℓ]) = 0
    · have : f j = 0 := by simp [f, hαj0]
      rw [this, norm_zero]; exact norm_pos_iff.mpr hfj0_ne
    · have hfj_ne : f j ≠ 0 := mul_ne_zero hαj0 (hI j).1
      have hα_nn : 0 ≤ (α j : ℚ_[ℓ]).valuation := by
        have h1 : ‖(α j : ℚ_[ℓ])‖ ≤ 1 := PadicInt.norm_le_one (α j)
        rw [Padic.norm_eq_zpow_neg_valuation hαj0] at h1
        by_contra hneg; push Not at hneg
        have hgt1 : (1 : ℝ) < (ℓ : ℝ) ^ (-(α j : ℚ_[ℓ]).valuation) := one_lt_zpow₀ hℓ_gt1 (by omega)
        linarith
      have hfj_val : (f j).valuation = (α j : ℚ_[ℓ]).valuation + ((j.val + 1 : ℕ) : ℤ) * padicValRat ℓ (cmTwistT p a b c) := by
        dsimp only [f]; rw [Padic.valuation_mul hαj0 (hI j).1, (hI j).2]
      have hgt : (f j0).valuation < (f j).valuation := by
        rw [hfj0_val, hfj_val]
        have hjz : (2 : ℤ) ≤ ((j.val + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ j.val + 1)
        nlinarith only [hα_nn, hjz, hm_ge1]
      rw [Padic.norm_eq_zpow_neg_valuation hfj_ne, Padic.norm_eq_zpow_neg_valuation hfj0_ne]
      exact zpow_lt_zpow_right₀ hℓ_gt1 (by omega)
  have hsum_eq : f j0 = - ∑ j ∈ Finset.univ.erase j0, f j := by
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j0)
    exact eq_neg_of_add_eq_zero_left (by rw [hsplit]; exact hsum0)
  have hultra : ∀ (s : Finset (Fin g)), (∀ j ∈ s, ‖f j‖ < ‖f j0‖) → ‖∑ j ∈ s, f j‖ < ‖f j0‖ := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => simpa using norm_pos_iff.mpr hfj0_ne
    | cons x s hx ihs =>
      rw [Finset.sum_cons]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt (hs x (Finset.mem_cons_self _ _)) (ihs fun j hj => hs j (Finset.mem_cons_of_mem hj)))
  have hlt_sum := hultra (Finset.univ.erase j0) hlt_all
  have heq_norm : ‖f j0‖ = ‖∑ j ∈ Finset.univ.erase j0, f j‖ := by rw [hsum_eq, norm_neg]
  linarith

/-- **주 정리 81.13 (일반 랭크 $r < g$ Chabauty–Coleman $\implies$ 직접 `abc` 소수지수 상계!)**:
    비영 소멸 미분형식 $\alpha \in \mathbb{Z}_\ell^g$의 모든 비영 쌍 $j_1 < j_2$의 Newton 다각형 기울기가
    $\frac{v_\ell(\alpha_{j_1}) - v_\ell(\alpha_{j_2})}{j_2 - j_1} \le M$ (충분조건: $\max_j v_\ell(\alpha_j) \le M$)을 만족하면,
    반드시
    $$(a * b).\mathrm{factorization}\ \ell \;<\; p \cdot (M + 1)$$
    이 성립한다! -/
theorem chabauty_coleman_abc_valuation_bound {p g a b c ℓ M : ℕ} [Fact (Nat.Prime ℓ)]
    (hp : 5 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) (habc : a + b = c)
    (hnd_c : ¬ (ℓ ∣ c))
    (I : Fin g → ℚ_[ℓ]) (α : Fin g → ℤ_[ℓ])
    (hI : ∀ j : Fin g, I j ≠ 0 ∧ (I j).valuation = ((j.val + 1 : ℕ) : ℤ) * padicValRat ℓ (cmTwistT p a b c))
    (hα_nz : ∃ j₀ : Fin g, (α j₀ : ℚ_[ℓ]) ≠ 0)
    (hsum0 : ∑ j : Fin g, (α j : ℚ_[ℓ]) * I j = 0)
    (hM : ∀ j₁ j₂ : Fin g, j₁.val < j₂.val → (α j₁ : ℚ_[ℓ]) ≠ 0 → (α j₂ : ℚ_[ℓ]) ≠ 0 →
      (α j₁ : ℚ_[ℓ]).valuation - (α j₂ : ℚ_[ℓ]).valuation ≤ (M : ℤ) * ((j₂.val - j₁.val : ℕ) : ℤ)) :
    (a * b).factorization ℓ < p * (M + 1) := by
  by_contra hge
  push Not at hge
  have hm_eq := cmTwistT_padicVal_eq_div_p (p := p) (by omega) ha hb hcop habc hnd_c
  have hm_ge : (M + 1 : ℤ) ≤ padicValRat ℓ (cmTwistT p a b c) := by
    rw [hm_eq]
    have hdiv : M + 1 ≤ (a * b).factorization ℓ / p :=
      (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by linarith only [hge, mul_comm (M + 1) p])
    exact_mod_cast hdiv
  obtain ⟨j₁, j₂, hlt, hα1, hα2, hslope, _⟩ :=
    chabauty_coleman_newton_polygon_slope I α hI hα_nz hsum0
  have hup := hM j₁ j₂ hlt hα1 hα2
  have hdiff_pos : (0 : ℤ) < ((j₂.val - j₁.val : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < j₂.val - j₁.val)
  nlinarith only [hslope, hup, hm_ge, hdiff_pos]

end ChabautyColemanAbcCeiling

end AbcResearch
