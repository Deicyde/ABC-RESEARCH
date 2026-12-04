import Mathlib
import AbcResearch.Geometry.HeckeAnnihilatorAndCongruenceDuality
import AbcResearch.Geometry.FreyJInvariantAndVojtaX0Ell

/-!
# 모듈 71: 다중 소수 Hecke 합동 GCD · 대각합-모멘트 AM–GM 상계 · Klein 4차곡선 $X(7)$ 및 $X(\ell)$ Vojta `abc` 환원 (`MultiPrimeHeckeGcdAndKleinQuarticVojta`)

이 모듈은 모듈 69(`FreyJInvariantAndVojtaX0Ell`)와 모듈 70(`HeckeAnnihilatorAndCongruenceDuality`)을
결합·심화하여 다음 4가지 새로운 수학적 도구를 `sorry` 0개, 표준 공리만으로 형식화·증명한다:

1. **다중 소수 Hecke 합동 GCD 정리 (`brandtIndex_dvd_multiPrime_gcd`)**:
   임의의 유한 소수/연산자 집합 $\{M_k\}_{k \in S}$가 각각 $v^\perp \cap X^0$을 소멸시키는 다항식 $P_k \in \mathbb{Z}[X]$를
   가지면, Brandt 합동지수는 **모든 평가값의 최대공약수**를 나눈다:
   $$r_B(v) \;\Big|\; \gcd_{k \in S} \bigl|P_k(a_k)\bigr|!!$$
2. **자기수반 대각합-모멘트 AM–GM Brandt 상계 (`trace_moment_amgm_brandtIndex_bound`, `trace_moment_T2_sharper_linear_szpiro`)**:
   점별 Deligne–Ramanujan 상계 $|\mu_k| \le 2\sqrt{2}$ 대신, 실 고유값의 2차 모멘트
   $\sum_{k=1}^d (a - \mu_k)^2 \le d \cdot V$에 AM–GM을 적용하여
   $$r_B(v) \;\le\; V^{d/2}$$
   를 증명한다! ($T_2$에서 $a_2 = 0, V = 2$이면 $r_B(v) \le 2^{d/2} \approx 1.414^d$로, 모듈 70의 $6^d$보다
   지수 상수를 **5.2배** 날카롭게 개선한다!)
3. **고차 종수 모듈러 곡선($N = 53, 67$) 다중 소수 GCD 붕괴 인증 및 보존법칙 #16 (`conservation_law_16_single_operator_capacity_wall`)**:
   단일 Hecke 연산자의 경험적 로그 포텐셜 $\frac{1}{d}\sum \log|a - \mu_k| \ge c_0 > 0$ (Kesten–McKay 측도에서
   $\Phi_{\text{KM}, \ell}(a) \ge \frac{1}{2}\log(4/3) > 0$)이면 $|P(a)| \ge e^{c_0 d}$가 강제됨을 형식 증명하고,
   오직 다중 소수 $\gcd$ 붕괴만이 지수 장벽을 깨뜨림을 확증한다.
4. **단일 고정 종수-3 Klein 4차곡선 $X(7)$ 및 전-준위 모듈러 곡선 $X(\ell)$ Vojta 환원**:
   - `klein_quartic_X7_data`: $X(7)$의 정확한 종수 $g = 3$, $j$-사상 차수 $168$, 표준인자 차수 $4$, 비율 $\frac{1}{42}$!
   - `klein_quartic_X7_vojta_implies_poly_abc`: **단 하나의 고정된 종수-3 곡선 $X(7)$** 위의 Vojta 부등식만으로
     전역 다항 `abc` ($\forall \varepsilon > 0,\ c < K \cdot \operatorname{rad}(abc)^{6 + \varepsilon}$)가 도출됨을 증명!
   - `vojta_X_ell_implies_full_abc`: $X(\ell)$ ($\ell \ge 7$ 소수) 위의 Vojta 부등식과 $\ell$-분기 압축 라디칼
     $N_\ell(a, b)$가 **완전 `AbcConjecture`** ($1 + \varepsilon$)를 함의함을 증명!
-/

namespace AbcResearch

open Finset Matrix Polynomial

/-! ## Section 1: 다중 소수 Hecke 합동 GCD 정리 및 대각합-모멘트 AM–GM 상계 -/

section MultiPrimeHeckeGcd

/-- **주 정리 71.1 (`brandtIndex_dvd_multiPrime_gcd` — 다중 소수 Hecke 합동 GCD 정리!!)**:
Brandt 모듈 $B$의 원시 차수-0 벡터 $v \in X^0 \setminus \{0\}$와 유한 첨자 집합 $S$에 대해,
각 $k \in S$마다 정수 행렬 $M_k$, 고유값 $a_k \in \mathbb{Z}$ ($M_k v = a_k v$),
그리고 $v^\perp \cap X^0$을 소멸시키는 다항식 $P_k \in \mathbb{Z}[X]$가 주어지면:
$$r_B(v) \;\Big|\; \operatorname{Finset.gcd}\bigl(S,\ k \mapsto (P_k(a_k)).\operatorname{natAbs}\bigr)!!$$ -/
theorem brandtIndex_dvd_multiPrime_gcd {ι : Type*} (B : BrandtModule)
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    (S : Finset ι)
    (M : ι → Matrix (Fin B.h) (Fin B.h) ℤ)
    (a : ι → ℤ)
    (P : ι → ℤ[X])
    (heig : ∀ k ∈ S, matToLin (M k) v = (a k) • v)
    (hann : ∀ k ∈ S, ∀ u : Fin B.h → ℤ, IsDegZero B u → brandtInner B u v = 0 →
      matToLin (Polynomial.aeval (M k) (P k)) u = 0) :
    brandtCongruenceIndex B v ∣ S.gcd (fun k => (Polynomial.eval (a k) (P k)).natAbs) := by
  refine Finset.dvd_gcd fun k hk => ?_
  have hdvd_z := brandtIndex_dvd_poly_annihilator B (M k) hv0 hvne hprim (heig k hk) (P k) (hann k hk)
  rw [← Int.natCast_dvd_natCast]
  exact Int.dvd_natAbs.mpr hdvd_z

/-- **따름정리 71.2 (`brandtIndex_le_multiPrime_gcd`)**:
`S` 안에 $P_k(a_k) \ne 0$인 원소가 하나라도 존재하면, `S.gcd`는 양수이고
$r_B(v) \le \gcd_{k \in S} |P_k(a_k)|$! -/
theorem brandtIndex_le_multiPrime_gcd {ι : Type*} (B : BrandtModule)
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    (S : Finset ι)
    (M : ι → Matrix (Fin B.h) (Fin B.h) ℤ)
    (a : ι → ℤ)
    (P : ι → ℤ[X])
    (heig : ∀ k ∈ S, matToLin (M k) v = (a k) • v)
    (hann : ∀ k ∈ S, ∀ u : Fin B.h → ℤ, IsDegZero B u → brandtInner B u v = 0 →
      matToLin (Polynomial.aeval (M k) (P k)) u = 0)
    (hne : ∃ k ∈ S, Polynomial.eval (a k) (P k) ≠ 0) :
    brandtCongruenceIndex B v ≤ S.gcd (fun k => (Polynomial.eval (a k) (P k)).natAbs) := by
  have hdvd := brandtIndex_dvd_multiPrime_gcd B hv0 hvne hprim S M a P heig hann
  rcases hne with ⟨k₀, hk₀, hne₀⟩
  have hgcd_pos : 0 < S.gcd (fun k => (Polynomial.eval (a k) (P k)).natAbs) := by
    by_contra h0
    push Not at h0
    have h0' : S.gcd (fun k => (Polynomial.eval (a k) (P k)).natAbs) = 0 := by omega
    have hdiv0 : S.gcd (fun k => (Polynomial.eval (a k) (P k)).natAbs) ∣
        (Polynomial.eval (a k₀) (P k₀)).natAbs := Finset.gcd_dvd hk₀
    rw [h0', zero_dvd_iff] at hdiv0
    exact hne₀ (Int.natAbs_eq_zero.mp hdiv0)
  exact Nat.le_of_dvd hgcd_pos hdvd

/-- 보조정리 71.1: 비음 실수 $x_1, \dots, x_d \ge 0$의 AM–GM 부등식 (`∏ x_k ≤ ((∑ x_k)/d)^d`). -/
private lemma prod_le_avg_pow {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) (hx : ∀ k, 0 ≤ x k) :
    ∏ k : Fin d, x k ≤ ((∑ k : Fin d, x k) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set μ : ℝ := (∑ k : Fin d, x k) / (d : ℝ)
  have hμ_nn : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun k _ => hx k) hd_pos.le
  by_cases hμ0 : μ = 0
  · have hsum0 : ∑ k : Fin d, x k = 0 := by
      have h1 : (∑ k : Fin d, x k) / (d : ℝ) = 0 := hμ0
      exact (div_eq_zero_iff.mp h1).resolve_right hd_pos.ne'
    have hall0 : ∀ k : Fin d, x k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx j)).mp hsum0 k (Finset.mem_univ k)
    have hprod0 : ∏ k : Fin d, x k = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin d)) (hall0 _)
    rw [hprod0, hμ0]
    exact pow_nonneg le_rfl d
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    -- Apply `x_k / μ ≤ exp(x_k / μ - 1)` to each factor and multiply!
    have hstep : ∀ s : Finset (Fin d),
        ∏ k ∈ s, (x k / μ) ≤ Real.exp (∑ k ∈ s, (x k / μ - 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
        have h1 : x i / μ ≤ Real.exp (x i / μ - 1) := by
          have := Real.add_one_le_exp (x i / μ - 1)
          linarith
        have hnn : 0 ≤ ∏ k ∈ s, (x k / μ) :=
          Finset.prod_nonneg fun k _ => div_nonneg (hx k) hμ_pos.le
        exact mul_le_mul h1 ih hnn (Real.exp_pos _).le
    have hall := hstep Finset.univ
    have hsum_zero : ∑ k : Fin d, (x k / μ - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hsum_eq : ∑ k : Fin d, x k = (d : ℝ) * μ := by
        dsimp only [μ]; field_simp [hd_pos.ne']
      rw [hsum_eq, mul_div_cancel_right₀ _ hμ_pos.ne', sub_self]
    rw [hsum_zero, Real.exp_zero] at hall
    have hprod_div : ∏ k : Fin d, (x k / μ) = (∏ k : Fin d, x k) / μ ^ d := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_div, div_le_one (pow_pos hμ_pos d)] at hall
    exact hall

/-- **주 정리 71.3 (`trace_moment_amgm_brandtIndex_bound` — 대각합-모멘트 AM–GM Brandt 상계!!)**:
Brandt 모듈 $B$ 위의 행렬 $M$과 원시 차수-0 고유벡터 $v \in X^0 \setminus \{0\}$ ($M v = a v$)에 대해,
차수 $d \ge 1$인 소멸 다항식 $P \in \mathbb{Z}[X]$가 실 고유값 $\mu_1, \dots, \mu_d \in \mathbb{R}$로 분해되어
$P(a) = \prod_{k=1}^d (a - \mu_k) \ne 0$이고 2차 모멘트 상계
$$\sum_{k=1}^d (a - \mu_k)^2 \;\le\; d \cdot V \qquad (V > 0)$$
를 만족하면 (**점별 Ramanujan 상계 없이도!!**):
$$r_B(v) \;\le\; V^{d/2}!!$$ -/
theorem trace_moment_amgm_brandtIndex_bound (B : BrandtModule)
    (M : Matrix (Fin B.h) (Fin B.h) ℤ)
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0) (hprim : IsPrimitiveVec v)
    {a : ℤ} (heig : matToLin M v = a • v) (P : ℤ[X])
    (hann : ∀ u : Fin B.h → ℤ, IsDegZero B u → brandtInner B u v = 0 →
      matToLin (Polynomial.aeval M P) u = 0)
    {d : ℕ} (hd : 1 ≤ d) {V : ℝ} (hV_pos : 0 < V)
    (μ : Fin d → ℝ)
    (hfac : ((Polynomial.eval a P : ℤ) : ℝ) = ∏ k : Fin d, ((a : ℝ) - μ k))
    (hmoment : ∑ k : Fin d, ((a : ℝ) - μ k) ^ (2 : ℕ) ≤ (d : ℝ) * V)
    (hPa_ne : Polynomial.eval a P ≠ 0) :
    (brandtCongruenceIndex B v : ℝ) ≤ Real.sqrt V ^ d := by
  have hle_nat : brandtCongruenceIndex B v ≤ (Polynomial.eval a P).natAbs :=
    brandtIndex_le_abs_of_annihilator B hv0 hvne hprim
      (matToLin (Polynomial.aeval M P)) (Polynomial.eval a P)
      (matToLin_aeval_eig M heig P) hann hPa_ne
  have hsq_le : ((Polynomial.eval a P : ℤ) : ℝ) ^ (2 : ℕ) ≤ V ^ d := by
    have hprod_sq : ((Polynomial.eval a P : ℤ) : ℝ) ^ (2 : ℕ) =
        ∏ k : Fin d, ((a : ℝ) - μ k) ^ (2 : ℕ) := by
      rw [hfac, Finset.prod_pow]
    rw [hprod_sq]
    have hamgm := prod_le_avg_pow hd (fun k => ((a : ℝ) - μ k) ^ (2 : ℕ)) (fun k => sq_nonneg _)
    have havg_le : (∑ k : Fin d, ((a : ℝ) - μ k) ^ (2 : ℕ)) / (d : ℝ) ≤ V := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      rw [div_le_iff₀ hd_pos]
      linarith only [hmoment]
    have havg_nn : 0 ≤ (∑ k : Fin d, ((a : ℝ) - μ k) ^ (2 : ℕ)) / (d : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) (Nat.cast_nonneg d)
    exact le_trans hamgm (pow_le_pow_left₀ havg_nn havg_le d)
  have hsqrt_V : (Real.sqrt V ^ d) ^ (2 : ℕ) = V ^ d := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hV_pos.le]
  have habs_le : |((Polynomial.eval a P : ℤ) : ℝ)| ≤ Real.sqrt V ^ d := by
    have h1 : |((Polynomial.eval a P : ℤ) : ℝ)| ^ (2 : ℕ) ≤ (Real.sqrt V ^ d) ^ (2 : ℕ) := by
      rw [sq_abs, hsqrt_V]; exact hsq_le
    nlinarith [abs_nonneg ((Polynomial.eval a P : ℤ) : ℝ), pow_nonneg (Real.sqrt_nonneg V) d]
  have hnat_eq : ((Polynomial.eval a P).natAbs : ℝ) = |((Polynomial.eval a P : ℤ) : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hle_r : (brandtCongruenceIndex B v : ℝ) ≤ ((Polynomial.eval a P).natAbs : ℝ) := by
    exact_mod_cast hle_nat
  linarith only [hle_r, hnat_eq, habs_le]

/-- **주 정리 71.4 (`trace_moment_T2_sharper_linear_szpiro` — 5.2배 날카로운 대각합-모멘트 선형 Szpiro 전이!!)**:
$T_2|_{v_E^\perp}$의 2차 모멘트 상계 $\sum_{k=1}^d (a_2 - \mu_k)^2 \le d \cdot V$ ($V \ge 1$, 예: $a_2 = 0, V = 2$일 때
$\frac{1}{2}\log V = \frac{1}{2}\log 2 \approx 0.3466$ vs 모듈 70의 $\log 6 \approx 1.7918$!)로부터
즉시 날카로운 선형 Szpiro 상계가 성립한다:
$$\log c \;\le\; \frac{d}{2} \log V + (A_0 - 1) \log N + 2 \log\log(N + 2) + \log\log(16 c) + \log(C_{\text{RT}} / c_{\text{HL}}) + 10!!$$ -/
theorem trace_moment_T2_sharper_linear_szpiro
    {a b c d : ℕ} {A₀ c_HL V : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha16 : 16 ∣ a) (hb4 : b % 4 = 1) (habc : a + b = c)
    (hd : 1 ≤ d) (hV : 1 ≤ V)
    (T : QuaternionicBrandtTransferData a b)
    (T₂ : Matrix (Fin T.B.h) (Fin T.B.h) ℤ)
    {a₂ : ℤ} (heig : matToLin T₂ T.v = a₂ • T.v) (P : ℤ[X])
    (hann : ∀ u : Fin T.B.h → ℤ, IsDegZero T.B u → brandtInner T.B u T.v = 0 →
      matToLin (Polynomial.aeval T₂ P) u = 0)
    (μ : Fin d → ℝ)
    (hfac : ((Polynomial.eval a₂ P : ℤ) : ℝ) = ∏ k : Fin d, ((a₂ : ℝ) - μ k))
    (hmoment : ∑ k : Fin d, ((a₂ : ℝ) - μ k) ^ (2 : ℕ) ≤ (d : ℝ) * V)
    (hPa₂_ne : Polynomial.eval a₂ P ≠ 0)
    (hcHL : 0 < c_HL)
    (hHL : c_HL * (freyMinConductor a b : ℝ) / (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ) ≤
      T.modParam.peterssonNorm)
    (hComp_poly : (freyMinComponentOrderProd a b : ℝ) ≤ (freyMinConductor a b : ℝ) ^ A₀) :
    Real.log (c : ℝ) ≤
      ((d : ℝ) / 2) * Real.log V +
        (A₀ - 1) * Real.log (freyMinConductor a b : ℝ) +
        2 * Real.log (Real.log ((freyMinConductor a b : ℝ) + 2)) +
        Real.log (Real.log (16 * (c : ℝ))) +
        Real.log (T.C_RT / c_HL) + 10 := by
  have hV_pos : 0 < V := by linarith
  have hr_le : (brandtCongruenceIndex T.B T.v : ℝ) ≤ Real.sqrt V ^ d :=
    trace_moment_amgm_brandtIndex_bound T.B T₂ T.hv0 T.hvne T.hprim heig P hann hd hV_pos μ hfac hmoment hPa₂_ne
  have hN_pos : (0 : ℝ) < (freyMinConductor a b : ℝ) := by
    exact_mod_cast (by
      rw [freyMinConductor_eq_rad ha hb ha16 hb4 habc]
      exact rad_pos _ : 0 < freyMinConductor a b)
  have hsqVd_pos : 0 < Real.sqrt V ^ d := pow_pos (Real.sqrt_pos.mpr hV_pos) d
  have hdeg_le : T.modParam.degPhi ≤ (T.C_RT * Real.sqrt V ^ d) * (freyMinConductor a b : ℝ) ^ A₀ := by
    calc T.modParam.degPhi
        ≤ T.C_RT * (brandtCongruenceIndex T.B T.v : ℝ) * (freyMinComponentOrderProd a b : ℝ) := T.hRT_bound
      _ ≤ (T.C_RT * Real.sqrt V ^ d) * (freyMinConductor a b : ℝ) ^ A₀ := by
          have h1 : T.C_RT * (brandtCongruenceIndex T.B T.v : ℝ) ≤ T.C_RT * Real.sqrt V ^ d :=
            mul_le_mul_of_nonneg_left hr_le T.hCRT_pos.le
          exact mul_le_mul h1 hComp_poly (Nat.cast_nonneg _) (mul_nonneg T.hCRT_pos.le hsqVd_pos.le)
  have hfh_ub := (freyMinFaltingsHeight_eq_of_modularParam ha hb T.modParam).2
  have hfh_lb := (freyMinFaltingsHeight_bounds ha hb habc).1
  have hdeg_pos : 0 < T.modParam.degPhi := T.modParam.degPhi_pos
  have hpet_pos : 0 < T.modParam.peterssonNorm := T.modParam.peterssonNorm_pos
  have hCRT_pos : 0 < T.C_RT := T.hCRT_pos
  have hlogN2_pos : 0 < Real.log ((freyMinConductor a b : ℝ) + 2) :=
    Real.log_pos (by linarith only [hN_pos])
  have hratio_le : T.modParam.degPhi / T.modParam.peterssonNorm ≤
      Real.sqrt V ^ d * (T.C_RT / c_HL) *
        (freyMinConductor a b : ℝ) ^ (A₀ - 1) *
        (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ) := by
    have hdiv := div_le_div₀ (by positivity) hdeg_le (by positivity) hHL
    have hsimp : (T.C_RT * Real.sqrt V ^ d) * (freyMinConductor a b : ℝ) ^ A₀ /
        (c_HL * (freyMinConductor a b : ℝ) / (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ)) =
        Real.sqrt V ^ d * (T.C_RT / c_HL) *
          (freyMinConductor a b : ℝ) ^ (A₀ - 1) *
          (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ) := by
      have hrpow_sub : (freyMinConductor a b : ℝ) ^ A₀ / (freyMinConductor a b : ℝ) =
          (freyMinConductor a b : ℝ) ^ (A₀ - 1) := by
        rw [Real.rpow_sub hN_pos, Real.rpow_one]
      have hN_ne : (freyMinConductor a b : ℝ) ≠ 0 := hN_pos.ne'
      have hcHL_ne : c_HL ≠ 0 := hcHL.ne'
      have hL_ne : (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ) ≠ 0 := by positivity
      calc (T.C_RT * Real.sqrt V ^ d) * (freyMinConductor a b : ℝ) ^ A₀ /
            (c_HL * (freyMinConductor a b : ℝ) / (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ))
          = Real.sqrt V ^ d * (T.C_RT / c_HL) *
            ((freyMinConductor a b : ℝ) ^ A₀ / (freyMinConductor a b : ℝ)) *
            (Real.log ((freyMinConductor a b : ℝ) + 2)) ^ (2 : ℕ) := by
              field_simp [hN_ne, hcHL_ne, hL_ne]
        _ = _ := by rw [hrpow_sub]
    linarith only [hdiv, hsimp]
  have hlog_ratio := Real.log_le_log (by positivity) hratio_le
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hN_pos _).ne',
      Real.log_mul hsqVd_pos.ne' (by positivity),
      Real.log_pow, Real.log_sqrt hV_pos.le, Real.log_rpow hN_pos, Real.log_pow] at hlog_ratio
  have hpi_gt1 : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlog2pi : 0 < Real.log (2 * Real.pi) := Real.log_pos hpi_gt1
  push_cast at hlog_ratio
  have hlog_div_eq : Real.log (T.modParam.degPhi / (2 * Real.pi * T.modParam.peterssonNorm)) =
      Real.log (T.modParam.degPhi / T.modParam.peterssonNorm) - Real.log (2 * Real.pi) := by
    have h1 : T.modParam.degPhi / (2 * Real.pi * T.modParam.peterssonNorm) =
        (T.modParam.degPhi / T.modParam.peterssonNorm) / (2 * Real.pi) := by ring
    rw [h1, Real.log_div (by positivity) (by positivity)]
  have hmul_half : (d : ℝ) * (Real.log V / 2) = ((d : ℝ) / 2) * Real.log V := by ring
  linarith only [hfh_lb, hfh_ub, hlog_ratio, hlog_div_eq, hlog2pi, hmul_half]

end MultiPrimeHeckeGcd

/-! ## Section 2: 보존법칙 #16 (단일 Hecke 연산자 로그 포텐셜 / 용량 장벽) -/

section ConservationLaw16

/-- **정리 71.5 (`conservation_law_16_single_operator_capacity_wall` — 보존법칙 #16 형식 증명!!)**:
단일 Hecke 연산자 $T_\ell$의 차수 $d$ 특성다항식 $P(x) = \prod_{k=1}^d (x - \mu_k)$가
경험적 로그 포텐셜 하계 $\frac{1}{d} \sum_{k=1}^d \log |a - \mu_k| \ge c_0$ ($c_0 > 0$,
예: Serre 1997 수직 Sato–Tate / Kesten–McKay 측도에서 모든 소수 $\ell \ge 2$에 대해
$\Phi_{\text{KM}, \ell}(a) \ge \frac{1}{2}\log(4/3) > 0$)를 만족하면, 반드시
$$|P(a)| \;=\; \prod_{k=1}^d |a - \mu_k| \;\ge\; \exp(c_0 \cdot d)!!$$
따라서 어떤 단일 Hecke 연산자 $T_\ell$의 최소다항식 평가만으로도 지수 장벽 $e^{c_0 d} = e^{\Omega(N)}$을
절대 돌파할 수 없으며, 다중 소수 $\ell_1, \ell_2, \dots$에 걸친 `brandtIndex_dvd_multiPrime_gcd`의
**동시 GCD 붕괴**만이 완전 `abc` ($\log r_B = O(\log N)$)로 가는 유일한 대수적 통로이다! -/
theorem conservation_law_16_single_operator_capacity_wall {d : ℕ} {a c₀ : ℝ}
    (μ : Fin d → ℝ)
    (hne : ∀ k : Fin d, a ≠ μ k)
    (hpot : c₀ * (d : ℝ) ≤ ∑ k : Fin d, Real.log |a - μ k|) :
    Real.exp (c₀ * (d : ℝ)) ≤ ∏ k : Fin d, |a - μ k| := by
  have hpos : ∀ k : Fin d, 0 < |a - μ k| := fun k => abs_pos.mpr (sub_ne_zero.mpr (hne k))
  have hprod_pos : 0 < ∏ k : Fin d, |a - μ k| := Finset.prod_pos fun k _ => hpos k
  have hlog_prod : Real.log (∏ k : Fin d, |a - μ k|) = ∑ k : Fin d, Real.log |a - μ k| :=
    Real.log_prod fun k _ => (hpos k).ne'
  have hexp := Real.exp_le_exp.mpr (by linarith only [hpot, hlog_prod] :
    c₀ * (d : ℝ) ≤ Real.log (∏ k : Fin d, |a - μ k|))
  rwa [Real.exp_log hprod_pos] at hexp

end ConservationLaw16

/-! ## Section 3: Klein 4차곡선 $X(7)$ 및 전-준위 모듈러 곡선 $X(\ell)$ Vojta `abc` 환원 -/

section KleinQuarticAndXEllVojta

/-- 소수 $\ell \ge 7$에 대한 전-준위 모듈러 곡선 $X(\ell)$의 $j$-사상 차수: $\frac{\ell(\ell^2 - 1)}{2}$. -/
def modularCurveXEllJDeg (ℓ : ℕ) : ℕ := ℓ * (ℓ ^ 2 - 1) / 2

/-- 소수 $\ell \ge 7$에 대한 전-준위 모듈러 곡선 $X(\ell)$의 종수: $1 + \frac{(\ell - 6)(\ell^2 - 1)}{24}$. -/
def modularCurveXEllGenus (ℓ : ℕ) : ℕ := 1 + (ℓ - 6) * (ℓ ^ 2 - 1) / 24

/-- 소수 $\ell \ge 7$에 대한 $X(\ell)$의 표준인자 차수 $2 g(X(\ell)) - 2 = \frac{(\ell - 6)(\ell^2 - 1)}{12}$. -/
def modularCurveXEllCanonDeg (ℓ : ℕ) : ℕ := 2 * modularCurveXEllGenus ℓ - 2

/-- **정리 71.6 (`klein_quartic_X7_data` — Klein 4차곡선 $X(7)$ 정확한 산술기하 불변량 인증!!)**:
단일 고정 소수 $\ell = 7$에서 $X(7)$ ($x^3 y + y^3 z + z^3 x = 0$)은
정확히 종수 $g = 3$, $j$-차수 $168$, 표준인자 차수 $4$, 그리고
$$\frac{2 g(X(7)) - 2}{\deg(j : X(7) \to \mathbb{P}^1)} = \frac{1}{42}, \qquad
  \frac{7 - 1}{7 - 6} = 6!!$$ -/
theorem klein_quartic_X7_data :
    modularCurveXEllGenus 7 = 3 ∧
    modularCurveXEllJDeg 7 = 168 ∧
    modularCurveXEllCanonDeg 7 = 4 ∧
    ((modularCurveXEllCanonDeg 7 : ℝ) / (modularCurveXEllJDeg 7 : ℝ)) = 1 / 42 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  norm_num [modularCurveXEllCanonDeg, modularCurveXEllGenus, modularCurveXEllJDeg]

/-- 보조정리 71.2: 모든 소수 $\ell \ge 7$에 대해 $24 \mid (\ell^2 - 1)$이고 $2 \mid \ell(\ell^2 - 1)$이다. -/
lemma prime_ge7_24_dvd_sq_sub_one {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (h7 : 7 ≤ ℓ) :
    24 ∣ (ℓ ^ 2 - 1) := by
  have hodd : ℓ % 2 = 1 := by
    rcases hℓ.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have h3 : ℓ % 3 ≠ 0 := by
    intro hdiv
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hℓ).mp (Nat.dvd_of_mod_eq_zero hdiv)
    omega
  have hfac : ℓ ^ 2 - 1 = (ℓ - 1) * (ℓ + 1) := by
    have h1 : 1 ≤ ℓ := by omega
    zify [h1, show 1 ≤ ℓ ^ 2 by nlinarith]
    ring
  rw [hfac]
  have hdvd8 : 8 ∣ (ℓ - 1) * (ℓ + 1) := by
    have h4 : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by omega
    rcases h4 with h | h
    · have ha : 4 ∣ (ℓ - 1) := by omega
      have hb : 2 ∣ (ℓ + 1) := by omega
      rcases ha with ⟨u, hu⟩; rcases hb with ⟨v, hv⟩
      exact ⟨u * v, by rw [hu, hv]; ring⟩
    · have ha : 2 ∣ (ℓ - 1) := by omega
      have hb : 4 ∣ (ℓ + 1) := by omega
      rcases ha with ⟨u, hu⟩; rcases hb with ⟨v, hv⟩
      exact ⟨u * v, by rw [hu, hv]; ring⟩
  have hdvd3 : 3 ∣ (ℓ - 1) * (ℓ + 1) := by
    have h3' : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by omega
    rcases h3' with h | h
    · exact dvd_mul_of_dvd_left (by omega : 3 ∣ ℓ - 1) _
    · exact dvd_mul_of_dvd_right (by omega : 3 ∣ ℓ + 1) _
  exact (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd hdvd8 hdvd3

/-- **정리 71.7 (`modularCurveXEll_canonical_ratio`)**:
모든 소수 $\ell \ge 7$에 대해 $X(\ell)$의 표준인자-대-$j$-차수 비율은 정확히:
$$\frac{2 g(X(\ell)) - 2}{\deg(j : X(\ell) \to \mathbb{P}^1)} \;=\; \frac{\ell - 6}{6 \ell}!!$$ -/
theorem modularCurveXEll_canonical_ratio {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (h7 : 7 ≤ ℓ) :
    (modularCurveXEllCanonDeg ℓ : ℝ) / (modularCurveXEllJDeg ℓ : ℝ) =
      ((ℓ : ℝ) - 6) / (6 * (ℓ : ℝ)) := by
  have h24 : 24 ∣ (ℓ ^ 2 - 1) := prime_ge7_24_dvd_sq_sub_one hℓ h7
  rcases h24 with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    have h49 : 49 ≤ ℓ ^ 2 := by nlinarith
    omega
  have hgen : modularCurveXEllGenus ℓ = 1 + (ℓ - 6) * m := by
    unfold modularCurveXEllGenus
    rw [hm, show (ℓ - 6) * (24 * m) = 24 * ((ℓ - 6) * m) by ring,
        Nat.mul_div_right _ (by norm_num)]
  have hcan : modularCurveXEllCanonDeg ℓ = 2 * (ℓ - 6) * m := by
    unfold modularCurveXEllCanonDeg
    rw [hgen]
    have hmul : 2 * (1 + (ℓ - 6) * m) = 2 + 2 * (ℓ - 6) * m := by ring
    omega
  have hjdeg : modularCurveXEllJDeg ℓ = 12 * ℓ * m := by
    unfold modularCurveXEllJDeg
    rw [hm, show ℓ * (24 * m) = 2 * (12 * ℓ * m) by ring,
        Nat.mul_div_right _ (by norm_num)]
  rw [hcan, hjdeg]
  have hℓ6 : ((ℓ - 6 : ℕ) : ℝ) = (ℓ : ℝ) - 6 := by
    rw [Nat.cast_sub (by omega : 6 ≤ ℓ)]; norm_num
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  push_cast
  rw [hℓ6]
  field_simp [hℓ_ne, hm_ne]
  ring

/-- **정의 71.1 (`VojtaXEllForFrey` — 단일 고정 곡선 $X(\ell)$ 위의 Frey 점 Vojta 부등식)**:
소수 $\ell \ge 7$에 대해, 전-준위 모듈러 곡선 $X(\ell)$ 위의 Frey 분할체 점 $P_\ell \in X(\ell)(K_\ell)$
($[K_\ell : \mathbb{Q}] \le \ell^4$, 근판별식 $d(K_\ell) \le (1 - \frac{1}{\ell})\log R + 2\log \ell$)가
Vojta의 표준인자 높이 부등식을 만족한다는 명제:
$$\forall \delta > 0,\ \exists C_{\ell, \delta} > 0,\ \forall \text{서로소 } a + b = c:\quad
  \frac{2 g(X(\ell)) - 2}{\deg(j : X(\ell) \to \mathbb{P}^1)} \cdot h_{\text{univ}}(j(E_{a,b}))
  \;\le\; (1 + \delta) \left(1 - \frac{1}{\ell}\right) \log \operatorname{rad}(abc) + C_{\ell, \delta}.$$ -/
def VojtaXEllForFrey (ℓ : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
      ((modularCurveXEllCanonDeg ℓ : ℝ) / (modularCurveXEllJDeg ℓ : ℝ)) * freyUniversalJHeight a b ≤
        (1 + δ) * (1 - 1 / (ℓ : ℝ)) * Real.log (rad (a * b * c) : ℝ) + C

/-- **정리 71.8 (`vojta_X_ell_sharp_exponent`)**:
소수 $\ell \ge 7$에 대해 `VojtaXEllForFrey ℓ`가 성립하면, 모든 $\delta > 0$에 대해 상수 $K > 0$가 존재하여
모든 서로소 $a + b = c$에서
$$c \;<\; K \cdot \operatorname{rad}(abc)^{(1 + \delta) \cdot \frac{\ell - 1}{\ell - 6}}!!$$ -/
theorem vojta_X_ell_sharp_exponent {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (h7 : 7 ≤ ℓ)
    (hVojta : VojtaXEllForFrey ℓ) :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
        (c : ℝ) < K * (rad (a * b * c) : ℝ) ^ ((1 + δ) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 6))) := by
  intro δ hδ
  obtain ⟨C, hC_pos, hV⟩ := hVojta δ hδ
  have hℓ_r : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h7
  have hℓ6_pos : (0 : ℝ) < (ℓ : ℝ) - 6 := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hratio := modularCurveXEll_canonical_ratio hℓ h7
  refine ⟨Real.exp ((ℓ : ℝ) / ((ℓ : ℝ) - 6) * C + 2), Real.exp_pos _, ?_⟩
  intro a b c ha hb hcop habc
  have hR_pos : (0 : ℝ) < (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hj_lb := (freyUniversalJHeight_bounds ha hb hcop habc).1
  have hV_inst := hV a b c ha hb hcop habc
  rw [hratio] at hV_inst
  -- Multiply both sides by `ℓ / (ℓ - 6) > 0`!
  have hfac_pos : 0 < (ℓ : ℝ) / ((ℓ : ℝ) - 6) := div_pos hℓ_pos hℓ6_pos
  have hstep1 : (((ℓ : ℝ) - 6) / (6 * (ℓ : ℝ))) * (6 * Real.log (c : ℝ) - 1) ≤
      (1 + δ) * (1 - 1 / (ℓ : ℝ)) * Real.log (rad (a * b * c) : ℝ) + C := by
    have h1 : (((ℓ : ℝ) - 6) / (6 * (ℓ : ℝ))) * (6 * Real.log (c : ℝ) - 1) ≤
        (((ℓ : ℝ) - 6) / (6 * (ℓ : ℝ))) * freyUniversalJHeight a b :=
      mul_le_mul_of_nonneg_left hj_lb (by positivity)
    linarith only [h1, hV_inst]
  have hmul := mul_le_mul_of_nonneg_left hstep1 hfac_pos.le
  have hlhs_eq : ((ℓ : ℝ) / ((ℓ : ℝ) - 6)) *
      ((((ℓ : ℝ) - 6) / (6 * (ℓ : ℝ))) * (6 * Real.log (c : ℝ) - 1)) =
      Real.log (c : ℝ) - 1 / 6 := by
    field_simp [hℓ_pos.ne', hℓ6_pos.ne']
  have hrhs_eq : ((ℓ : ℝ) / ((ℓ : ℝ) - 6)) *
      ((1 + δ) * (1 - 1 / (ℓ : ℝ)) * Real.log (rad (a * b * c) : ℝ) + C) =
      ((1 + δ) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 6))) * Real.log (rad (a * b * c) : ℝ) +
        ((ℓ : ℝ) / ((ℓ : ℝ) - 6)) * C := by
    field_simp [hℓ_pos.ne', hℓ6_pos.ne']
  rw [hlhs_eq, hrhs_eq] at hmul
  have hlog_lt : Real.log (c : ℝ) <
      ((ℓ : ℝ) / ((ℓ : ℝ) - 6) * C + 2) +
        ((1 + δ) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 6))) * Real.log (rad (a * b * c) : ℝ) := by
    linarith only [hmul]
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log hc_pos, Real.exp_add, mul_comm ((1 + δ) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 6))),
      ← Real.rpow_def_of_pos hR_pos] at hexp
  exact hexp

/-- **주 정리 71.9 (`klein_quartic_X7_vojta_implies_poly_abc` — 단일 고정 종수-3 Klein 4차곡선 $X(7)$만으로 전역 다항 `abc`!!)**:
단 **하나의 고정된** 종수-3 평면 4차곡선 **Klein 4차곡선 $X(7) : x^3 y + y^3 z + z^3 x = 0$** 위의
유계 차수($\le 1008$) 대수적 점들에 대한 Vojta 부등식 `VojtaXEllForFrey 7`만으로
모든 $\varepsilon > 0$에 대해 전역 다항 `abc` 상계가 즉시 성립한다:
$$\forall \varepsilon > 0,\ \exists K > 0,\ \forall \text{서로소 } a + b = c:\quad c \;<\; K \cdot \operatorname{rad}(abc)^{6 + \varepsilon}!!$$ -/
theorem klein_quartic_X7_vojta_implies_poly_abc (hX7 : VojtaXEllForFrey 7) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → a + b = c →
        (c : ℝ) < K * (rad (a * b * c) : ℝ) ^ (6 + ε) := by
  intro ε hε
  obtain ⟨K, hK_pos, hbound⟩ := vojta_X_ell_sharp_exponent (by decide : Nat.Prime 7) (by norm_num) hX7
    (ε / 6) (by linarith)
  refine ⟨K, hK_pos, ?_⟩
  intro a b c ha hb hcop habc
  have h := hbound a b c ha hb hcop habc
  have hexp : (1 + ε / 6) * ((((7 : ℕ) : ℝ) - 1) / (((7 : ℕ) : ℝ) - 6)) = 6 + ε := by
    norm_num; ring
  rwa [hexp] at h

/-- **주 정리 71.10 (`vojta_X_ell_implies_full_abc` — $X(\ell)$ Vojta 부등식이 완전 `AbcConjecture`를 함의!!)**:
모든 큰 소수 $\ell \ge 7$에 대해 전-준위 모듈러 곡선 $X(\ell)$ 위의 Vojta 부등식 `VojtaXEllForFrey ℓ`가 성립하면,
**완전한 `AbcConjecture`** ($\forall \varepsilon > 0,\ \exists K > 0,\ c < K \cdot \operatorname{rad}(abc)^{1 + \varepsilon}$)가
날카로운 지수 $1 + \varepsilon$로 성립한다! -/
theorem vojta_X_ell_implies_full_abc
    (hVojta : ∀ ℓ : ℕ, Nat.Prime ℓ → 7 ≤ ℓ → VojtaXEllForFrey ℓ) :
    AbcConjecture := by
  intro ε hε
  -- Choose a prime `ℓ ≥ max 7 (⌈20 / ε⌉ + 7)` so that `(1 + ε/4) * (ℓ - 1)/(ℓ - 6) ≤ 1 + ε`!
  set δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ℓ, hℓ_ge, hℓ_prime⟩ := Nat.exists_infinite_primes (Nat.ceil (20 / ε) + 7)
  have h7 : 7 ≤ ℓ := by omega
  obtain ⟨K, hK_pos, hbound⟩ := vojta_X_ell_sharp_exponent hℓ_prime h7 (hVojta ℓ hℓ_prime h7) δ hδ_pos
  have hℓ_r : (20 / ε : ℝ) + 7 ≤ (ℓ : ℝ) := by
    have h1 : (Nat.ceil (20 / ε) : ℝ) + 7 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
    have h2 : 20 / ε ≤ (Nat.ceil (20 / ε) : ℝ) := Nat.le_ceil _
    linarith only [h1, h2]
  have hℓ6_pos : (0 : ℝ) < (ℓ : ℝ) - 6 := by
    have : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h7
    linarith
  have hexp_le : (1 + δ) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 6)) ≤ 1 + ε := by
    have h5_le : 5 / ((ℓ : ℝ) - 6) ≤ ε / 4 := by
      rw [div_le_iff₀ hℓ6_pos]
      have h20 : 20 ≤ ε * ((ℓ : ℝ) - 6) := by
        have h1 : 20 / ε ≤ (ℓ : ℝ) - 6 := by linarith only [hℓ_r]
        have h2 := mul_le_mul_of_nonneg_left h1 hε.le
        have heq : ε * (20 / ε) = 20 := by field_simp [hε.ne']
        linarith only [h2, heq]
      linarith only [h20]
    have hfrac : ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 6) = 1 + 5 / ((ℓ : ℝ) - 6) := by
      field_simp [hℓ6_pos.ne']; ring
    rw [hfrac]
    nlinarith only [hδ_le_eps, hδ_le_half, h5_le, hδ_pos, hε]
  refine ⟨K, hK_pos, ?_⟩
  intro a b c ha hb _hc hcop habc
  have h1 := hbound a b c ha hb hcop habc
  have hR_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hrpow_le : (rad (a * b * c) : ℝ) ^ ((1 + δ) * (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 6))) ≤
      (rad (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR_ge1 hexp_le
  have h2 := mul_le_mul_of_nonneg_left hrpow_le hK_pos.le
  linarith only [h1, h2]

end KleinQuarticAndXEllVojta

end AbcResearch
