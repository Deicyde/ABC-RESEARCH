import Mathlib
import AbcResearch.Core.BesicovitchAndHermite

/-!
# 모듈 25B: 임의 차원 $n \ge 2$ 무조건부 아르키메데스 Baker 정리 (`ArchimedeanNLogBaker`)

이 모듈은 **임의의 $n \ge 2$개의 쌍마다 서로 다른 소수 $q_1, \dots, q_n$**에 대해,
복소해석학·대수군 다중도 추정(Wüstholz)·일반 Kummer 이론 없이
오직 모듈 25A (`BesicovitchAndHermite`)의 3대 초등 엔진
(비둘기집 Siegel 보조정리 + Besicovitch 제곱근 선형독립·정수 노름 + 순수 실해석학 Hermite-Rolle 보간)
만을 결합하여 **Baker의 $n$-로그 선형형식 하계 정리**를 `sorry` 없이 무조건부로 증명한다!

## 핵심 성과 (`sorry` 0개, 표준 공리만 사용)
1. **`baker_n_log_of_params`**: 불투명 파라미터 구조체 `BakerNLogParams`에 대한 완전 일반
   Besicovitch 반감 하강법(parity-splitting halving descent) 모순 엔진.
2. **`archimedean_n_log_baker` (정리 25B.1 — 임의 $n$ 무조건부 Baker 정리)**:
   모든 $n \ge 2$, 모든 서로 다른 소수 $q : \mathrm{Fin}\, n \to \mathbb{N}$,
   모든 비자명 정수 벡터 $b : \mathrm{Fin}\, n \to \mathbb{Z}$ ($\max_i |b_i| \le B$)에 대해:
   $$\exp\!\big(-\mathrm{bakerNLogExpr}\, n\, q\, B\big)
     \le \left|\sum_{i : \mathrm{Fin}\, n} (b_i : \mathbb{R}) \log q_i\right|,$$
   여기서 $\mathrm{bakerNLogExpr}\, n\, q\, B$는 각 소수의 높이 $\log q_i$의 곱
   $\Omega = \prod_{i=1}^n \log q_i$에 대해 **최적 선형 차수 $\Omega^1$**을 갖는다!
3. **`effective_n_prime_s_unit_gap` (따름정리 25B.2 — 임의 $n$ 소수 $S$-단원 간격 하계)**:
   임의의 $n \ge 2$개 소수로 이루어진 두 서로 다른 $S$-단원 $\prod q_i^{u_i} \neq \prod q_i^{v_i}$
   ($u_i, v_i \le B$)에 대해:
   $$\min\!\left(\prod q_i^{u_i},\, \prod q_i^{v_i}\right) \cdot \exp(-\mathrm{bakerNLogExpr}\, n\, q\, B)
     \le \left|\prod q_i^{u_i} - \prod q_i^{v_i}\right|.$$
-/

namespace AbcResearch

open Finset

/-! ## 1. 초등 해석·조합 보조정리 (Stirling 하계, 다중지수 개수, 다항식 소멸) -/

/-- `Real.exp` 테일러 항으로 얻는 3줄 Stirling 하계: `((2 * h)^S / S!) ≤ (6 * h / S)^S` (`S ≥ 1`). -/
private lemma pow_div_factorial_le_six {h S : ℕ} (hS : 1 ≤ S) :
    (2 * (h : ℝ)) ^ S / (S.factorial : ℝ) ≤ (6 * (h : ℝ) / (S : ℝ)) ^ S := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hfac_pos : (0 : ℝ) < (S.factorial : ℝ) := by positivity
  have hexp_ge : (S : ℝ) ^ S / (S.factorial : ℝ) ≤ Real.exp (S : ℝ) :=
    Real.pow_div_factorial_le_exp (S : ℝ) hS_pos.le S
  have he_lt3 : Real.exp (1 : ℝ) ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith only [this]
  have hexp_le3 : Real.exp (S : ℝ) ≤ (3 : ℝ) ^ S := by
    have h1 : Real.exp (S : ℝ) = (Real.exp (1 : ℝ)) ^ S := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he_lt3 S
  have hbound : (S : ℝ) ^ S / (S.factorial : ℝ) ≤ (3 : ℝ) ^ S := le_trans hexp_ge hexp_le3
  have hmul := mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ (2 * (h : ℝ) / (S : ℝ)) ^ S)
  have hlhs : (2 * (h : ℝ) / (S : ℝ)) ^ S * ((S : ℝ) ^ S / (S.factorial : ℝ)) =
      (2 * (h : ℝ)) ^ S / (S.factorial : ℝ) := by
    rw [div_pow]
    have hSp_ne : (S : ℝ) ^ S ≠ 0 := pow_ne_zero S hS_pos.ne'
    field_simp [hSp_ne, hfac_pos.ne']
  have hrhs : (2 * (h : ℝ) / (S : ℝ)) ^ S * (3 : ℝ) ^ S = (6 * (h : ℝ) / (S : ℝ)) ^ S := by
    rw [← mul_pow]; congr 1; ring
  linarith only [hmul, hlhs, hrhs]

/-- `|z| ≤ 1`이면 `|Real.exp z - 1| ≤ 2 * |z|`. -/
private lemma abs_exp_sub_one_le_two_mul {z : ℝ} (hz : |z| ≤ 1) :
    |Real.exp z - 1| ≤ 2 * |z| := by
  have h := Real.abs_exp_sub_one_le hz
  linarith only [h]

/-- 지수함수 합 `f(u) = ∑ x ∈ s, c x * exp (α x * u)`는 `ContDiff ℝ ⊤`이며
`iteratedDeriv k f u = ∑ x ∈ s, c x * (α x)^k * exp (α x * u)`! -/
private lemma contDiff_sum_exp {ι : Type*} (s : Finset ι) (c α : ι → ℝ) :
    ContDiff ℝ ⊤ (fun u : ℝ => ∑ x ∈ s, c x * Real.exp (α x * u)) := by
  refine ContDiff.sum fun x _ => ?_
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma iteratedDeriv_sum_exp {ι : Type*} (s : Finset ι) (c α : ι → ℝ) :
    ∀ (k : ℕ) (u : ℝ),
      iteratedDeriv k (fun t : ℝ => ∑ x ∈ s, c x * Real.exp (α x * t)) u =
        ∑ x ∈ s, c x * (α x) ^ k * Real.exp (α x * u) := by
  intro k
  induction k generalizing c with
  | zero =>
    intro u; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro u
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (fun t : ℝ => ∑ x ∈ s, c x * Real.exp (α x * t)) =
        fun t : ℝ => ∑ x ∈ s, (c x * α x) * Real.exp (α x * t) := by
      funext t
      have hterm : ∀ x ∈ s, HasDerivAt (fun y : ℝ => c x * Real.exp (α x * y))
          ((c x * α x) * Real.exp (α x * t)) t := fun x _ => by
        have h1 : HasDerivAt (fun y : ℝ => α x * y) (α x) t := by
          simpa using (hasDerivAt_id t).const_mul (α x)
        have h2 : HasDerivAt (fun y : ℝ => Real.exp (α x * y)) (Real.exp (α x * t) * α x) t :=
          h1.exp
        have h3 := h2.const_mul (c x)
        convert h3 using 1; ring
      exact (HasDerivAt.fun_sum hterm).deriv
    rw [hderiv_eq, ih (fun x => c x * α x) u]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pow_succ']; ring

/-- 다항식 소멸 보조정리 (다항 계수 전개 없이 `s`에 대한 6줄 귀납법!):
모든 `|m| ≤ M`에 대해 `∑ x ∈ s, w x * ∏ j, (v x j)^(m j) = 0`이면,
`|m| + k ≤ M`인 모든 `m, k`에 대해 `∑ x ∈ s, w x * (∏ j, (v x j)^(m j)) * (∑ j, v x j)^k = 0`! -/
private lemma sum_pow_vanish {d : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → Fin d → ℝ)
    (M : ℕ) (hvanish : ∀ m : Fin d → ℕ, (∑ j : Fin d, m j) ≤ M →
      ∑ x ∈ s, w x * ∏ j : Fin d, (v x j) ^ (m j) = 0) :
    ∀ (k : ℕ) (m : Fin d → ℕ), (∑ j : Fin d, m j) + k ≤ M →
      ∑ x ∈ s, w x * (∏ j : Fin d, (v x j) ^ (m j)) * (∑ j : Fin d, v x j) ^ k = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    simp only [pow_zero, mul_one]
    exact hvanish m (by omega)
  | succ k ih =>
    intro m hm
    have hstep : ∀ x : ι,
        w x * (∏ j : Fin d, (v x j) ^ (m j)) * (∑ j : Fin d, v x j) ^ (k + 1) =
        ∑ j : Fin d,
          w x * (∏ r : Fin d, (v x r) ^ (Function.update m j (m j + 1) r)) *
            (∑ r : Fin d, v x r) ^ k := by
      intro x
      rw [pow_succ', ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hprod_upd : ∏ r : Fin d, (v x r) ^ (Function.update m j (m j + 1) r) =
          v x j * ∏ r : Fin d, (v x r) ^ (m r) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        rw [Function.update_self, pow_succ', mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
      rw [hprod_upd]; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hsum_upd : ∑ r : Fin d, Function.update m j (m j + 1) r = (∑ r : Fin d, m r) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      have her : ∑ r ∈ Finset.univ.erase j, Function.update m j (m j + 1) r =
          ∑ r ∈ Finset.univ.erase j, m r :=
        Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
      rw [her]; omega
    exact ih (Function.update m j (m j + 1)) (by omega)

/-- 다중지수 집합 `MultiIdx d M := { m : Fin d → Fin (M + 1) // ∑ j, (m j).val ≤ M }` (유한 타입) 및 개수 상계 `(M + 1)^d`. -/
abbrev MultiIdx (d M : ℕ) := { m : Fin d → Fin (M + 1) // ∑ j : Fin d, (m j).val ≤ M }

private lemma card_multiIdx_le (d M : ℕ) :
    Fintype.card (MultiIdx d M) ≤ (M + 1) ^ d := by
  calc Fintype.card (MultiIdx d M)
      ≤ Fintype.card (Fin d → Fin (M + 1)) := Fintype.card_subtype_le _
    _ = (M + 1) ^ d := by simp

/-! ## 2. 보조정수 `PsiInt` · 반정수 켤레 계수 `PsiHalfCoeff` · 패리티 분할 정리 -/

/-- 차수 상한 `L : Fin (d + 1) → ℕ`에 대한 지수 격자 상자 `Box L`. -/
abbrev Box {d : ℕ} (L : Fin (d + 1) → ℕ) := ∀ i : Fin (d + 1), Fin (L i + 1)

/-- 정수 보조함수 값 `Ψ_P(ℓ; m) ∈ ℤ`. -/
def PsiInt {d : ℕ} (q : Fin (d + 1) → ℕ) (b : Fin (d + 1) → ℤ)
    {L : Fin (d + 1) → ℕ} (P : Box L → ℤ) (ℓ : ℕ) (m : Fin d → ℕ) : ℤ :=
  ∑ lam : Box L,
    P lam *
      (∏ j : Fin d, (b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
        b j.castSucc * ((lam (Fin.last d)).val : ℤ)) ^ (m j)) *
      (∏ i : Fin (d + 1), (q i : ℤ) ^ (lam i).val) ^ ℓ

/-- 홀수 `ℓ = 2 * t + 1`에서의 반정수 평가 `Ψ̃_P((2t+1)/2; m) ∈ ℤ[√q₀, …, √q_d]`의
기저 `∏ (√q_i)^{ε_i}` 앞의 정수 계수! -/
def PsiHalfCoeff {d : ℕ} (q : Fin (d + 1) → ℕ) (b : Fin (d + 1) → ℤ)
    {L : Fin (d + 1) → ℕ} (P : Box L → ℤ) (t : ℕ) (m : Fin d → ℕ) :
    (Fin (d + 1) → Bool) → ℤ := fun ε =>
  ∑ lam : Box L,
    if (∀ i : Fin (d + 1), decide ((lam i).val % 2 = 1) = ε i) then
      P lam *
        (∏ j : Fin d, (b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
          b j.castSucc * ((lam (Fin.last d)).val : ℤ)) ^ (m j)) *
        (∏ i : Fin (d + 1), (q i : ℤ) ^ ((lam i).val / 2 * (2 * t + 1) + if ε i then t else 0))
    else 0

/-- `PsiHalfCoeff`의 양의 제곱근(`σ = false`) 평가는 정확히
`∑ lam, P lam * ∏ (b_d lam_j - b_j lam_d)^{m_j} * exp(((2t+1)/2) * ∑ lam_i log q_i)`와 같다! -/
private lemma sqEvalConj_psiHalfCoeff_false {d : ℕ} (q : Fin (d + 1) → ℕ)
    (hq_pos : ∀ i, 0 < q i) (b : Fin (d + 1) → ℤ)
    {L : Fin (d + 1) → ℕ} (P : Box L → ℤ) (t : ℕ) (m : Fin d → ℕ) :
    sqEvalConj q (PsiHalfCoeff q b P t m) (fun _ => false) =
      ∑ lam : Box L,
        (P lam : ℝ) *
          (∏ j : Fin d, ((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
            (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ (m j)) *
          Real.exp ((((2 * t + 1 : ℕ) : ℝ) / 2) * ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (q i : ℝ)) := by
  unfold sqEvalConj PsiHalfCoeff
  simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam _ => ?_
  let ε₀ : Fin (d + 1) → Bool := fun i => decide ((lam i).val % 2 = 1)
  rw [Finset.sum_eq_single ε₀]
  · simp only [ε₀, implies_true, ↓reduceIte]
    push_cast
    rw [mul_assoc]
    congr 1
    rw [Finset.mul_sum, Real.exp_sum]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hqi_pos : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast hq_pos i
    have hdecomp : ((lam i).val : ℝ) * (((2 * t + 1 : ℕ) : ℝ) / 2) =
        (((lam i).val / 2 * (2 * t + 1) + if decide ((lam i).val % 2 = 1) then t else 0 : ℕ) : ℝ) +
          (if decide ((lam i).val % 2 = 1) then (1 / 2 : ℝ) else 0) := by
      have hdiv := Nat.div_add_mod (lam i).val 2
      have hmod_cases : (lam i).val % 2 = 0 ∨ (lam i).val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hmod_cases with h0 | h1
      · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hr : ((lam i).val : ℝ) = 2 * (((lam i).val / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (lam i).val = 2 * ((lam i).val / 2))
        rw [hr]; push_cast; ring
      · simp only [h1, decide_true, ↓reduceIte]
        have hr : ((lam i).val : ℝ) = 2 * (((lam i).val / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : (lam i).val = 2 * ((lam i).val / 2) + 1)
        rw [hr]; push_cast; ring
    have hexp_i : Real.exp ((((2 * t + 1 : ℕ) : ℝ) / 2) * (((lam i).val : ℝ) * Real.log (q i : ℝ))) =
        (q i : ℝ) ^ ((lam i).val / 2 * (2 * t + 1) + if decide ((lam i).val % 2 = 1) then t else 0) *
          (if decide ((lam i).val % 2 = 1) then Real.sqrt (q i : ℝ) else 1) := by
      have hmul_eq : (((2 * t + 1 : ℕ) : ℝ) / 2) * (((lam i).val : ℝ) * Real.log (q i : ℝ)) =
          (((lam i).val / 2 * (2 * t + 1) + if decide ((lam i).val % 2 = 1) then t else 0 : ℕ) : ℝ) *
            Real.log (q i : ℝ) +
          (if decide ((lam i).val % 2 = 1) then (1 / 2 : ℝ) * Real.log (q i : ℝ) else 0) := by
        have h1 : (((2 * t + 1 : ℕ) : ℝ) / 2) * (((lam i).val : ℝ) * Real.log (q i : ℝ)) =
            (((lam i).val : ℝ) * (((2 * t + 1 : ℕ) : ℝ) / 2)) * Real.log (q i : ℝ) := by ring
        rw [h1, hdecomp, add_mul]
        split_ifs <;> ring
      rw [hmul_eq, Real.exp_add, Real.exp_nat_mul, Real.exp_log hqi_pos]
      congr 1
      split_ifs
      · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hqi_pos]; ring_nf
      · simp
    push_cast at hexp_i
    exact hexp_i.symm
  · intro ε _ hne
    have hnot : ¬ (∀ i : Fin (d + 1), decide ((lam i).val % 2 = 1) = ε i) := fun h =>
      hne (funext fun i => (h i).symm)
    rw [if_neg hnot, Int.cast_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- 패리티 슬라이스 `P_ε : Box (fun i => L i / 2) → ℤ`:
`lam_i = 2 * μ_i + (if ε i then 1 else 0)`가 `≤ L i`이면 `P lam`, 아니면 `0`. -/
def paritySlice {d : ℕ} {L : Fin (d + 1) → ℕ} (P : Box L → ℤ) (ε : Fin (d + 1) → Bool) :
    Box (fun i => L i / 2) → ℤ := fun μ =>
  if h : ∀ i : Fin (d + 1), 2 * (μ i).val + (if ε i then 1 else 0) ≤ L i then
    P (fun i => ⟨2 * (μ i).val + (if ε i then 1 else 0), Nat.lt_succ_of_le (h i)⟩)
  else 0

/-- **정리 25B.0 (패리티 분할 이항 항등식 및 삼각 귀납 소멸)**:
모든 `|m| ≤ M₁`과 모든 `ε`에 대해 `PsiHalfCoeff q b P t m ε = 0`이면,
모든 `ε`와 모든 `|m| ≤ M₁`에 대해 패리티 슬라이스 `paritySlice P ε`의 정수 값
`PsiInt q b (paritySlice P ε) (2 * t + 1) m = 0`이다! -/
private lemma psiInt_paritySlice_eq_zero_of_halfCoeff_zero {d : ℕ}
    (q : Fin (d + 1) → ℕ) (hq_pos : ∀ i, 0 < q i) (b : Fin (d + 1) → ℤ)
    {L : Fin (d + 1) → ℕ} (P : Box L → ℤ) (t M₁ : ℕ)
    (hhalf : ∀ m : Fin d → ℕ, (∑ j : Fin d, m j) ≤ M₁ →
      ∀ ε : Fin (d + 1) → Bool, PsiHalfCoeff q b P t m ε = 0) :
    ∀ (ε : Fin (d + 1) → Bool) (m : Fin d → ℕ), (∑ j : Fin d, m j) ≤ M₁ →
      PsiInt q b (paritySlice P ε) (2 * t + 1) m = 0 := by
  intro ε
  -- 먼저 핵심 이항 전개 항등식:
  -- PsiHalfCoeff t m ε = (∏ q_i^(if ε_i then t else 0)) * ∑_{r ≤ m} coeff(m, r) * PsiInt (paritySlice P ε) (2t+1) r!
  have hbinom : ∀ m : Fin d → ℕ,
      PsiHalfCoeff q b P t m ε =
        (∏ i : Fin (d + 1), (q i : ℤ) ^ (if ε i then t else 0)) *
          ∑ r ∈ Fintype.piFinset (fun j : Fin d => Finset.range (m j + 1)),
            (∏ j : Fin d,
              (((m j).choose (r j) : ℤ) *
                (b (Fin.last d) * (if ε j.castSucc then (1 : ℤ) else 0) -
                  b j.castSucc * (if ε (Fin.last d) then (1 : ℤ) else 0)) ^ (m j - r j) *
                (2 : ℤ) ^ (r j))) *
            PsiInt q b (paritySlice P ε) (2 * t + 1) r := by
    intro m
    -- 우변의 ∑_r 와 ∑_μ 를 교환하여 lam = 2μ + ε 와 매칭!
    unfold PsiInt
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    -- 이제 좌변은 ∑ lam : Box L, ... 이고 우변은 ∑ μ : Box (L/2), ...!
    -- 먼저 우변 내부 ∑_r 를 이항정리로 다시 접어 ∏_j (2*(b_d μ_j - b_j μ_d) + (b_d ε_j - b_j ε_d))^{m_j} 로 만든다!
    have hrhs_pull : ∀ μ : Box (fun i => L i / 2),
        (∑ r ∈ Fintype.piFinset (fun j : Fin d => Finset.range (m j + 1)),
          (∏ i : Fin (d + 1), (q i : ℤ) ^ (if ε i then t else 0)) *
            ((∏ j : Fin d,
              (((m j).choose (r j) : ℤ) *
                (b (Fin.last d) * (if ε j.castSucc then (1 : ℤ) else 0) -
                  b j.castSucc * (if ε (Fin.last d) then (1 : ℤ) else 0)) ^ (m j - r j) *
                (2 : ℤ) ^ (r j))) *
            (paritySlice P ε μ *
              (∏ j : Fin d, (b (Fin.last d) * ((μ j.castSucc).val : ℤ) -
                b j.castSucc * ((μ (Fin.last d)).val : ℤ)) ^ (r j)) *
              (∏ i : Fin (d + 1), (q i : ℤ) ^ (μ i).val) ^ (2 * t + 1)))) =
        (∏ i : Fin (d + 1), (q i : ℤ) ^ (if ε i then t else 0)) *
          (∑ r ∈ Fintype.piFinset (fun j : Fin d => Finset.range (m j + 1)),
            (∏ j : Fin d,
              (((m j).choose (r j) : ℤ) *
                (b (Fin.last d) * (if ε j.castSucc then (1 : ℤ) else 0) -
                  b j.castSucc * (if ε (Fin.last d) then (1 : ℤ) else 0)) ^ (m j - r j) *
                (2 : ℤ) ^ (r j))) *
            (paritySlice P ε μ *
              (∏ j : Fin d, (b (Fin.last d) * ((μ j.castSucc).val : ℤ) -
                b j.castSucc * ((μ (Fin.last d)).val : ℤ)) ^ (r j)) *
              (∏ i : Fin (d + 1), (q i : ℤ) ^ (μ i).val) ^ (2 * t + 1))) := fun μ =>
      (Finset.mul_sum _ _ _).symm
    simp_rw [hrhs_pull]
    have hrhs_fold : ∀ μ : Box (fun i => L i / 2),
        (∏ i : Fin (d + 1), (q i : ℤ) ^ (if ε i then t else 0)) *
          (∑ r ∈ Fintype.piFinset (fun j : Fin d => Finset.range (m j + 1)),
            (∏ j : Fin d,
              (((m j).choose (r j) : ℤ) *
                (b (Fin.last d) * (if ε j.castSucc then (1 : ℤ) else 0) -
                  b j.castSucc * (if ε (Fin.last d) then (1 : ℤ) else 0)) ^ (m j - r j) *
                (2 : ℤ) ^ (r j))) *
            (paritySlice P ε μ *
              (∏ j : Fin d, (b (Fin.last d) * ((μ j.castSucc).val : ℤ) -
                b j.castSucc * ((μ (Fin.last d)).val : ℤ)) ^ (r j)) *
              (∏ i : Fin (d + 1), (q i : ℤ) ^ (μ i).val) ^ (2 * t + 1))) =
        paritySlice P ε μ *
          (∏ j : Fin d, (b (Fin.last d) * ((2 * (μ j.castSucc).val + (if ε j.castSucc then 1 else 0) : ℕ) : ℤ) -
            b j.castSucc * ((2 * (μ (Fin.last d)).val + (if ε (Fin.last d) then 1 else 0) : ℕ) : ℤ)) ^ (m j)) *
          (∏ i : Fin (d + 1), (q i : ℤ) ^ ((μ i).val * (2 * t + 1) + if ε i then t else 0)) := by
      intro μ
      let A : Fin d → ℤ := fun j =>
        2 * (b (Fin.last d) * ((μ j.castSucc).val : ℤ) - b j.castSucc * ((μ (Fin.last d)).val : ℤ))
      let B : Fin d → ℤ := fun j =>
        b (Fin.last d) * (if ε j.castSucc then (1 : ℤ) else 0) -
          b j.castSucc * (if ε (Fin.last d) then (1 : ℤ) else 0)
      have hAB_eq : ∀ j : Fin d,
          A j + B j = b (Fin.last d) * ((2 * (μ j.castSucc).val + (if ε j.castSucc then 1 else 0) : ℕ) : ℤ) -
            b j.castSucc * ((2 * (μ (Fin.last d)).val + (if ε (Fin.last d) then 1 else 0) : ℕ) : ℤ) := by
        intro j; dsimp only [A, B]
        cases ε j.castSucc <;> cases ε (Fin.last d) <;> push_cast <;> ring
      have hprod_AB : ∏ j : Fin d, (A j + B j) ^ (m j) =
          ∑ r ∈ Fintype.piFinset (fun j : Fin d => Finset.range (m j + 1)),
            ∏ j : Fin d, (((m j).choose (r j) : ℤ) * (B j) ^ (m j - r j) * (2 : ℤ) ^ (r j) *
              (b (Fin.last d) * ((μ j.castSucc).val : ℤ) - b j.castSucc * ((μ (Fin.last d)).val : ℤ)) ^ (r j)) := by
        have hbin1 : ∀ j : Fin d, (A j + B j) ^ (m j) =
            ∑ r ∈ Finset.range (m j + 1),
              (((m j).choose r : ℤ) * (B j) ^ (m j - r) * (2 : ℤ) ^ r *
                (b (Fin.last d) * ((μ j.castSucc).val : ℤ) - b j.castSucc * ((μ (Fin.last d)).val : ℤ)) ^ r) := by
          intro j
          rw [add_pow]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [A]; rw [mul_pow]; ring
        simp_rw [hbin1]
        exact Finset.prod_univ_sum (fun j : Fin d => Finset.range (m j + 1))
          (fun j r => (((m j).choose r : ℤ) * (B j) ^ (m j - r) * (2 : ℤ) ^ r *
            (b (Fin.last d) * ((μ j.castSucc).val : ℤ) - b j.castSucc * ((μ (Fin.last d)).val : ℤ)) ^ r))
      have hq_prod : (∏ i : Fin (d + 1), (q i : ℤ) ^ (if ε i then t else 0)) *
          (∏ i : Fin (d + 1), (q i : ℤ) ^ (μ i).val) ^ (2 * t + 1) =
          ∏ i : Fin (d + 1), (q i : ℤ) ^ ((μ i).val * (2 * t + 1) + if ε i then t else 0) := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, ← pow_add, add_comm]
      calc (∏ i : Fin (d + 1), (q i : ℤ) ^ (if ε i then t else 0)) *
            (∑ r ∈ Fintype.piFinset (fun j : Fin d => Finset.range (m j + 1)),
              (∏ j : Fin d,
                (((m j).choose (r j) : ℤ) * (B j) ^ (m j - r j) * (2 : ℤ) ^ (r j))) *
              (paritySlice P ε μ *
                (∏ j : Fin d, (b (Fin.last d) * ((μ j.castSucc).val : ℤ) -
                  b j.castSucc * ((μ (Fin.last d)).val : ℤ)) ^ (r j)) *
                (∏ i : Fin (d + 1), (q i : ℤ) ^ (μ i).val) ^ (2 * t + 1)))
          = paritySlice P ε μ *
              (∑ r ∈ Fintype.piFinset (fun j : Fin d => Finset.range (m j + 1)),
                ∏ j : Fin d, (((m j).choose (r j) : ℤ) * (B j) ^ (m j - r j) * (2 : ℤ) ^ (r j) *
                  (b (Fin.last d) * ((μ j.castSucc).val : ℤ) - b j.castSucc * ((μ (Fin.last d)).val : ℤ)) ^ (r j))) *
              ((∏ i : Fin (d + 1), (q i : ℤ) ^ (if ε i then t else 0)) *
                (∏ i : Fin (d + 1), (q i : ℤ) ^ (μ i).val) ^ (2 * t + 1)) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hp : (∏ j : Fin d, (((m j).choose (r j) : ℤ) * (B j) ^ (m j - r j) * (2 : ℤ) ^ (r j) *
                  (b (Fin.last d) * ((μ j.castSucc).val : ℤ) - b j.castSucc * ((μ (Fin.last d)).val : ℤ)) ^ (r j))) =
                  (∏ j : Fin d, (((m j).choose (r j) : ℤ) * (B j) ^ (m j - r j) * (2 : ℤ) ^ (r j))) *
                  (∏ j : Fin d, (b (Fin.last d) * ((μ j.castSucc).val : ℤ) - b j.castSucc * ((μ (Fin.last d)).val : ℤ)) ^ (r j)) :=
                Finset.prod_mul_distrib
              rw [hp]; ring
        _ = paritySlice P ε μ * (∏ j : Fin d, (A j + B j) ^ (m j)) *
              (∏ i : Fin (d + 1), (q i : ℤ) ^ ((μ i).val * (2 * t + 1) + if ε i then t else 0)) := by
              rw [← hprod_AB, hq_prod]
        _ = _ := by simp_rw [hAB_eq]
    simp_rw [hrhs_fold]
    -- 이제 좌변 ∑_{lam ∈ Box L, parity = ε} = 우변 ∑_{μ ∈ Box (L/2), 2μ + ε ≤ L}!
    unfold PsiHalfCoeff
    rw [← Finset.sum_filter]
    let validμ : Finset (Box (fun i => L i / 2)) :=
      Finset.univ.filter fun μ => ∀ i : Fin (d + 1), 2 * (μ i).val + (if ε i then 1 else 0) ≤ L i
    have hrhs_filt : ∑ μ : Box (fun i => L i / 2),
        paritySlice P ε μ *
          (∏ j : Fin d, (b (Fin.last d) * ((2 * (μ j.castSucc).val + (if ε j.castSucc then 1 else 0) : ℕ) : ℤ) -
            b j.castSucc * ((2 * (μ (Fin.last d)).val + (if ε (Fin.last d) then 1 else 0) : ℕ) : ℤ)) ^ (m j)) *
          (∏ i : Fin (d + 1), (q i : ℤ) ^ ((μ i).val * (2 * t + 1) + if ε i then t else 0)) =
        ∑ μ ∈ validμ,
          paritySlice P ε μ *
            (∏ j : Fin d, (b (Fin.last d) * ((2 * (μ j.castSucc).val + (if ε j.castSucc then 1 else 0) : ℕ) : ℤ) -
              b j.castSucc * ((2 * (μ (Fin.last d)).val + (if ε (Fin.last d) then 1 else 0) : ℕ) : ℤ)) ^ (m j)) *
            (∏ i : Fin (d + 1), (q i : ℤ) ^ ((μ i).val * (2 * t + 1) + if ε i then t else 0)) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun μ _ hnv => ?_).symm
      have hnot : ¬ ∀ i : Fin (d + 1), 2 * (μ i).val + (if ε i then 1 else 0) ≤ L i := fun h =>
        hnv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [paritySlice, hnot]
    rw [hrhs_filt]
    -- 전단사: lam ↦ μ = lam / 2, μ ↦ lam = 2μ + ε!
    refine Finset.sum_nbij (fun lam i => ⟨(lam i).val / 2, by
      have hlt : (lam i).val ≤ L i := Nat.lt_succ_iff.mp (lam i).isLt
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt)⟩) ?_ ?_ ?_ ?_
    · intro lam hlam
      have hpar := (Finset.mem_filter.mp hlam).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      have hlt := (lam i).isLt
      have hi := hpar i
      cases hεi : ε i
      · rw [hεi] at hi
        have hmod : (lam i).val % 2 = 0 := by
          have := Nat.mod_two_eq_zero_or_one (lam i).val
          rcases this with h0 | h1
          · exact h0
          · simp [h1] at hi
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      · rw [hεi] at hi
        have hmod : (lam i).val % 2 = 1 := of_decide_eq_true hi
        simp only [↓reduceIte]; omega
    · intro lam₁ hlam₁ lam₂ hlam₂ heq
      have hp1 := (Finset.mem_filter.mp hlam₁).2
      have hp2 := (Finset.mem_filter.mp hlam₂).2
      funext i
      have hdiv : (lam₁ i).val / 2 = (lam₂ i).val / 2 := congrArg (fun f => (f i).val) heq
      have hmod1 := hp1 i
      have hmod2 := hp2 i
      have hmod_eq : (lam₁ i).val % 2 = (lam₂ i).val % 2 := by
        cases hεi : ε i <;> rw [hεi] at hmod1 hmod2
        · have h1 := Nat.mod_two_eq_zero_or_one (lam₁ i).val
          have h2 := Nat.mod_two_eq_zero_or_one (lam₂ i).val
          rcases h1 with a | a <;> rcases h2 with b | b <;> simp_all
        · rw [of_decide_eq_true hmod1, of_decide_eq_true hmod2]
      exact Fin.ext (by omega)
    · intro μ hμ
      have hle := (Finset.mem_filter.mp hμ).2
      refine ⟨fun i => ⟨2 * (μ i).val + (if ε i then 1 else 0), Nat.lt_succ_of_le (hle i)⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        cases hεi : ε i <;> simp [hεi] <;> omega
      · funext i; apply Fin.ext; cases hεi : ε i <;> simp [hεi] <;> omega
    · intro lam hlam
      have hpar := (Finset.mem_filter.mp hlam).2
      have hre : ∀ i : Fin (d + 1), 2 * ((lam i).val / 2) + (if ε i then 1 else 0) = (lam i).val := by
        intro i
        have hi := hpar i
        cases hεi : ε i <;> rw [hεi] at hi
        · have := Nat.mod_two_eq_zero_or_one (lam i).val
          rcases this with h0 | h1
          · simp; omega
          · simp [h1] at hi
        · have h1 := of_decide_eq_true hi; simp; omega
      have hle : ∀ i : Fin (d + 1), 2 * ((lam i).val / 2) + (if ε i then 1 else 0) ≤ L i := fun i => by
        rw [hre i]; exact Nat.lt_succ_iff.mp (lam i).isLt
      simp only [paritySlice, dif_pos hle]
      have hlam_eq : (fun i : Fin (d + 1) =>
          (⟨2 * ((lam i).val / 2) + (if ε i then 1 else 0), Nat.lt_succ_of_le (hle i)⟩ : Fin (L i + 1))) = lam := by
        funext i; exact Fin.ext (hre i)
      rw [hlam_eq]
      simp_rw [hre]
  -- 이제 |m| = ∑ j, m j 에 대한 강한 귀납법으로 PsiInt (paritySlice P ε) (2t+1) m = 0!
  have hind : ∀ (K : ℕ) (m : Fin d → ℕ), (∑ j : Fin d, m j) = K → K ≤ M₁ →
      PsiInt q b (paritySlice P ε) (2 * t + 1) m = 0 := by
    intro K
    induction K using Nat.strong_induction_on with
    | ind K ihK =>
      intro m hsum hKM
      have h0 := hhalf m (by omega) ε
      rw [hbinom m] at h0
      have hq_ne : (∏ i : Fin (d + 1), (q i : ℤ) ^ (if ε i then t else 0)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by exact_mod_cast (hq_pos i).ne')
      have hsum0 : ∑ r ∈ Fintype.piFinset (fun j : Fin d => Finset.range (m j + 1)),
          (∏ j : Fin d,
            (((m j).choose (r j) : ℤ) *
              (b (Fin.last d) * (if ε j.castSucc then (1 : ℤ) else 0) -
                b j.castSucc * (if ε (Fin.last d) then (1 : ℤ) else 0)) ^ (m j - r j) *
              (2 : ℤ) ^ (r j))) *
          PsiInt q b (paritySlice P ε) (2 * t + 1) r = 0 :=
        (mul_eq_zero.mp h0).resolve_left hq_ne
      have hm_mem : m ∈ Fintype.piFinset (fun j : Fin d => Finset.range (m j + 1)) := by
        rw [Fintype.mem_piFinset]; intro j; rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single m] at hsum0
      · simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, one_mul, Nat.cast_one] at hsum0
        have h2_ne : (∏ j : Fin d, (2 : ℤ) ^ (m j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp hsum0).resolve_left h2_ne
      · intro r hr hne
        have hr_le : ∀ j : Fin d, r j ≤ m j := fun j =>
          Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr) j))
        have hr_lt : ∑ j : Fin d, r j < K := by
          have hex_lt : ∃ j : Fin d, r j < m j := by
            by_contra hall; push Not at hall
            exact hne (funext fun j => le_antisymm (hr_le j) (hall j))
          rcases hex_lt with ⟨j₀, hj₀⟩
          rw [← hsum]
          exact Finset.sum_lt_sum (fun j _ => hr_le j) ⟨j₀, Finset.mem_univ _, hj₀⟩
        rw [ihK _ hr_lt r rfl (by omega), mul_zero]
      · intro hnm; exact absurd hm_mem hnm
  intro m hm
  exact hind _ m rfl hm

/-! ## 3. 불투명 파라미터 구조체 `BakerNLogParams` 및 반감 하강 모순 엔진 -/

/-- 임의 차원 `d + 1 ≥ 2` Baker 증명의 불투명 파라미터 구조체 (`whnf` 타임아웃 원천 차단!). -/
structure BakerNLogParams {d : ℕ} (q : Fin (d + 1) → ℕ) (B : ℕ) where
  L₀ : ℝ
  L_vec : Fin (d + 1) → ℕ
  J : ℕ
  Δ : ℕ
  h : ℕ
  M₀ : ℕ
  U : ℝ
  hL₀_ge1 : 1 ≤ L₀
  hJ_pos : 1 ≤ J
  hΔ_pos : 1 ≤ Δ
  hh_pos : 1 ≤ h
  hM₀_eq : M₀ = J * Δ
  hL_sum_le : ∀ i : Fin (d + 1), ((L_vec i : ℝ) * Real.log (q i : ℝ)) ≤ L₀
  hL_le_2L₀ : ∀ i : Fin (d + 1), (L_vec i : ℝ) ≤ 2 * L₀
  h2J_gt : ∀ i : Fin (d + 1), L_vec i < 2 ^ J
  hsiegel : 2 * (h * (M₀ + 1) ^ d) ≤ ∏ i : Fin (d + 1), (L_vec i + 1)
  hmain_neg :
    let N_r : ℝ := ((∏ i : Fin (d + 1), (L_vec i + 1) : ℕ) : ℝ)
    let A_r : ℝ := (4 * (B : ℝ) * L₀ + 2) ^ M₀ * Real.exp (2 * (h : ℝ) * ((d + 1 : ℕ) : ℝ) * L₀)
    let H₀_r : ℝ := 4 * N_r * A_r
    let H_conj : ℝ := N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
      Real.exp ((h : ℝ) * ((d + 1 : ℕ) : ℝ) * L₀)
    let S : ℕ := h * Δ
    let M_S : ℝ := N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ * (2 * ((d + 1 : ℕ) : ℝ) * L₀) ^ S *
      Real.exp (2 * (h : ℝ) * (((d + 1 : ℕ) : ℝ) * L₀ + 1))
    ((6 * (h : ℝ) / (S : ℝ)) ^ S * M_S) * H_conj ^ (2 ^ (d + 1) - 1) < 1 / 3
  hU_large :
    let N_r : ℝ := ((∏ i : Fin (d + 1), (L_vec i + 1) : ℕ) : ℝ)
    let A_r : ℝ := (4 * (B : ℝ) * L₀ + 2) ^ M₀ * Real.exp (2 * (h : ℝ) * ((d + 1 : ℕ) : ℝ) * L₀)
    let H₀_r : ℝ := 4 * N_r * A_r
    let H_conj : ℝ := N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
      Real.exp ((h : ℝ) * ((d + 1 : ℕ) : ℝ) * L₀)
    let S : ℕ := h * Δ
    let E_err : ℝ := 8 * (h : ℝ) * L₀ * N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
      (2 * ((d + 1 : ℕ) : ℝ) * L₀) ^ Δ * Real.exp (2 * (h : ℝ) * ((d + 1 : ℕ) : ℝ) * L₀)
    Real.exp (-U) * (4 * (h : ℝ) * L₀) ≤ 1 ∧
    Real.exp (-U) * ((1 + (4 * (h : ℝ)) ^ (S + 2)) * E_err) * H_conj ^ (2 ^ (d + 1) - 1) < 1 / 3

set_option maxHeartbeats 400000 in
/-- **정리 25B.1 (불투명 파라미터 기반 임의 차원 $n = d + 1$ Baker 모순 엔진)**:
`BakerNLogParams q B`가 주어지면 `Real.exp (-P.U) ≤ |∑ i, b i * log (q i)|`! -/
theorem baker_n_log_of_params {d : ℕ} (hd : 1 ≤ d)
    {q : Fin (d + 1) → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    {b : Fin (d + 1) → ℤ} {B : ℕ} (hB : 1 ≤ B)
    (hb_last : 0 < b (Fin.last d)) (hb_le : ∀ i, |b i| ≤ (B : ℤ))
    (P : BakerNLogParams q B) :
    Real.exp (-P.U) ≤ |∑ i : Fin (d + 1), (b i : ℝ) * Real.log (q i : ℝ)| := by
  by_contra hlt
  push Not at hlt
  set Λ : ℝ := ∑ i : Fin (d + 1), (b i : ℝ) * Real.log (q i : ℝ)
  have hΛ_lt : |Λ| < Real.exp (-P.U) := hlt
  have hq_pos : ∀ i, 0 < q i := fun i => (hprime i).pos
  have hlogq_pos : ∀ i, 0 < Real.log (q i : ℝ) := fun i =>
    Real.log_pos (by exact_mod_cast (hprime i).one_lt)
  have hblast_ge1 : (1 : ℝ) ≤ (b (Fin.last d) : ℝ) := by exact_mod_cast hb_last
  have hblast_pos : (0 : ℝ) < (b (Fin.last d) : ℝ) := by linarith only [hblast_ge1]
  -- 편리한 실수 상수 약어 (P.hmain_neg / P.hU_large 와 정확히 일치!)
  set N_nat : ℕ := ∏ i : Fin (d + 1), (P.L_vec i + 1)
  set N_r : ℝ := (N_nat : ℝ)
  set A_r : ℝ := (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ * Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀)
  set H₀_r : ℝ := 4 * N_r * A_r
  set H_conj : ℝ := N_r * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
    Real.exp ((P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀)
  set S : ℕ := P.h * P.Δ
  set M_S : ℝ := N_r * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ * (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ S *
    Real.exp (2 * (P.h : ℝ) * (((d + 1 : ℕ) : ℝ) * P.L₀ + 1))
  set E_err : ℝ := 8 * (P.h : ℝ) * P.L₀ * N_r * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
    (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ P.Δ * Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀)
  have hL₀_pos : 0 < P.L₀ := by linarith [P.hL₀_ge1]
  have hN_pos : 0 < N_r := by
    have : 0 < N_nat := Finset.prod_pos fun i _ => Nat.succ_pos _
    dsimp only [N_r]; exact_mod_cast this
  have hN_ge1 : (1 : ℝ) ≤ N_r := by
    have : 1 ≤ N_nat := Finset.prod_pos fun i _ => Nat.succ_pos _
    dsimp only [N_r]; exact_mod_cast this
  have hA_ge1 : (1 : ℝ) ≤ A_r := by
    dsimp only [A_r]
    have hBL_nn : (0 : ℝ) ≤ (B : ℝ) * P.L₀ := by positivity
    have h1 : (1 : ℝ) ≤ (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ :=
      one_le_pow₀ (by linarith only [hBL_nn])
    have h2 : (1 : ℝ) ≤ Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) :=
      Real.one_le_exp (by positivity)
    nlinarith only [h1, h2]
  have hA_pos : 0 < A_r := by linarith only [hA_ge1]
  have hH₀_pos : 0 < H₀_r := by positivity
  have hHconj_pos : 0 < H_conj := by positivity
  have h4BL_ge1 : (1 : ℝ) ≤ 4 * (B : ℝ) * P.L₀ + 2 := by
    have hBL_nn : (0 : ℝ) ≤ (B : ℝ) * P.L₀ := by positivity
    linarith only [hBL_nn]
  have h2nL_ge1 : (1 : ℝ) ≤ 2 * ((d + 1 : ℕ) : ℝ) * P.L₀ := by
    have hd1 : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 1)
    nlinarith only [hd1, P.hL₀_ge1]
  -- 공통 보조: 임의의 L_cur ≤ P.L_vec 에 대해 각 선형인자 및 지수합 상계!
  have hlin_bound : ∀ {L_cur : Fin (d + 1) → ℕ}, (∀ i, L_cur i ≤ P.L_vec i) →
      ∀ (lam : Box L_cur) (j : Fin d),
        |(b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
          (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)| ≤ 4 * (B : ℝ) * P.L₀ + 2 := by
    intro L_cur hLle lam j
    have hb1 : |(b (Fin.last d) : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hb_le (Fin.last d)
    have hb2 : |(b j.castSucc : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hb_le j.castSucc
    have hlam1 : ((lam j.castSucc).val : ℝ) ≤ 2 * P.L₀ := by
      have h1 : (lam j.castSucc).val ≤ P.L_vec j.castSucc :=
        le_trans (Nat.lt_succ_iff.mp (lam j.castSucc).isLt) (hLle j.castSucc)
      exact le_trans (by exact_mod_cast h1) (P.hL_le_2L₀ j.castSucc)
    have hlam2 : ((lam (Fin.last d)).val : ℝ) ≤ 2 * P.L₀ := by
      have h1 : (lam (Fin.last d)).val ≤ P.L_vec (Fin.last d) :=
        le_trans (Nat.lt_succ_iff.mp (lam (Fin.last d)).isLt) (hLle (Fin.last d))
      exact le_trans (by exact_mod_cast h1) (P.hL_le_2L₀ (Fin.last d))
    calc |(b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
          (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)|
        ≤ |(b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ)| +
          |(b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)| := abs_sub _ _
      _ = |(b (Fin.last d) : ℝ)| * ((lam j.castSucc).val : ℝ) +
          |(b j.castSucc : ℝ)| * ((lam (Fin.last d)).val : ℝ) := by
            rw [abs_mul, abs_mul,
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (lam j.castSucc).val),
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (lam (Fin.last d)).val)]
      _ ≤ (B : ℝ) * (2 * P.L₀) + (B : ℝ) * (2 * P.L₀) :=
            add_le_add
              (mul_le_mul hb1 hlam1 (Nat.cast_nonneg _) (by positivity))
              (mul_le_mul hb2 hlam2 (Nat.cast_nonneg _) (by positivity))
      _ ≤ 4 * (B : ℝ) * P.L₀ + 2 := by linarith
  have hlogsum_bound : ∀ {L_cur : Fin (d + 1) → ℕ}, (∀ i, L_cur i ≤ P.L_vec i) →
      ∀ (lam : Box L_cur),
        0 ≤ ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (q i : ℝ) ∧
        ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (q i : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.L₀ := by
    intro L_cur hLle lam
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hlogq_pos i).le
    · calc ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (q i : ℝ)
          ≤ ∑ _i : Fin (d + 1), P.L₀ := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : ((lam i).val : ℝ) ≤ (P.L_vec i : ℝ) := by
              exact_mod_cast le_trans (Nat.lt_succ_iff.mp (lam i).isLt) (hLle i)
            exact le_trans (mul_le_mul_of_nonneg_right h1 (hlogq_pos i).le) (P.hL_sum_le i)
        _ = ((d + 1 : ℕ) : ℝ) * P.L₀ := by simp
  -- 1) Siegel 보조정리로 초기 비자명 다항식 P₀ : Box P.L_vec → ℤ 구성!
  set M_nat : ℕ := Nat.ceil A_r
  have hM_nat_pos : 1 ≤ M_nat := by
    have : (1 : ℝ) ≤ (M_nat : ℝ) := le_trans hA_ge1 (Nat.le_ceil A_r)
    exact_mod_cast this
  have hM_nat_le : (M_nat : ℝ) ≤ 2 * A_r := by
    have hlt' : (M_nat : ℝ) < A_r + 1 := Nat.ceil_lt_add_one hA_pos.le
    linarith only [hlt', hA_ge1]
  let eqIdx := Fin P.h × MultiIdx d P.M₀
  set E_nat : ℕ := Fintype.card eqIdx
  have hE_pos : 1 ≤ E_nat := by
    have hne : Nonempty eqIdx := ⟨⟨⟨0, P.hh_pos⟩, ⟨fun _ => ⟨0, Nat.succ_pos _⟩, by simp⟩⟩⟩
    exact Fintype.card_pos
  have hEN : 2 * E_nat ≤ N_nat := by
    have hE_le : E_nat ≤ P.h * (P.M₀ + 1) ^ d := by
      dsimp only [E_nat, eqIdx]
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_left P.h (card_multiIdx_le d P.M₀)
    exact le_trans (Nat.mul_le_mul_left 2 hE_le) P.hsiegel
  have hbox_card : Fintype.card (Box P.L_vec) = N_nat := by
    simp [Box, N_nat]
  let eRow : Fin E_nat ≃ eqIdx := (Fintype.equivFin eqIdx).symm
  let eCol : Fin N_nat ≃ Box P.L_vec := (Fintype.equivFinOfCardEq hbox_card).symm
  let entry : eqIdx → Box P.L_vec → ℤ := fun row lam =>
    (∏ j : Fin d, (b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
      b j.castSucc * ((lam (Fin.last d)).val : ℤ)) ^ (row.2.val j).val) *
    (∏ i : Fin (d + 1), (q i : ℤ) ^ (lam i).val) ^ (2 * row.1.val + 1)
  have hentry_bound : ∀ (row : eqIdx) (lam : Box P.L_vec), |entry row lam| ≤ (M_nat : ℤ) := by
    intro row lam
    have hreal : |(entry row lam : ℝ)| ≤ A_r := by
      dsimp only [entry, A_r]
      push_cast
      rw [abs_mul, Finset.abs_prod, abs_pow, Finset.abs_prod]
      have h1 : ∏ j : Fin d, |((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
          (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ (row.2.val j).val| ≤
          (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := by
        calc ∏ j : Fin d, |((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
              (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ (row.2.val j).val|
            ≤ ∏ j : Fin d, (4 * (B : ℝ) * P.L₀ + 2) ^ (row.2.val j).val := by
              refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
              rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hlin_bound (fun _ => le_rfl) lam j) _
          _ = (4 * (B : ℝ) * P.L₀ + 2) ^ (∑ j : Fin d, (row.2.val j).val) := by rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := pow_le_pow_right₀ h4BL_ge1 row.2.property
      have h2 : (∏ i : Fin (d + 1), |(q i : ℝ) ^ (lam i).val|) ^ (2 * row.1.val + 1) ≤
          Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) := by
        have hprod_exp : ∏ i : Fin (d + 1), |(q i : ℝ) ^ (lam i).val| =
            Real.exp (∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (q i : ℝ)) := by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [abs_of_nonneg (by positivity),
              Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hq_pos i)]
        rw [hprod_exp, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hl_le : ((2 * row.1.val + 1 : ℕ) : ℝ) ≤ 2 * (P.h : ℝ) := by
          have := row.1.isLt
          exact_mod_cast (show 2 * row.1.val + 1 ≤ 2 * P.h by omega)
        have hs_b := hlogsum_bound (fun _ => le_rfl) lam
        calc ((2 * row.1.val + 1 : ℕ) : ℝ) * ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (q i : ℝ)
            ≤ (2 * (P.h : ℝ)) * (((d + 1 : ℕ) : ℝ) * P.L₀) :=
              mul_le_mul hl_le hs_b.2 hs_b.1 (by positivity)
          _ = 2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀ := by ring
      push_cast at h2
      exact mul_le_mul h1 h2
        (pow_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) _) (by positivity)
    have hceil : |(entry row lam : ℝ)| ≤ (M_nat : ℝ) := le_trans hreal (Nat.le_ceil A_r)
    exact_mod_cast hceil
  rcases siegel_lemma_int (fun r c => entry (eRow r) (eCol c)) hE_pos hEN hM_nat_pos
    (fun r c => hentry_bound (eRow r) (eCol c)) with ⟨p_raw, hp_ne, hp_abs, hp_zero⟩
  let P₀ : Box P.L_vec → ℤ := fun lam => p_raw (eCol.symm lam)
  have hP₀_ne : ∃ lam : Box P.L_vec, P₀ lam ≠ 0 := by
    rcases hp_ne with ⟨c, hc⟩
    exact ⟨eCol c, by dsimp [P₀]; simpa using hc⟩
  have hP₀_abs : ∀ lam : Box P.L_vec, |(P₀ lam : ℝ)| ≤ H₀_r := by
    intro lam
    have h1 : |(P₀ lam : ℝ)| ≤ 2 * N_r * (M_nat : ℝ) := by
      have hz := hp_abs (eCol.symm lam)
      have hr : |(p_raw (eCol.symm lam) : ℝ)| ≤ (2 * N_nat * M_nat : ℝ) := by exact_mod_cast hz
      dsimp only [P₀, N_r]; push_cast at hr ⊢; exact hr
    calc |(P₀ lam : ℝ)| ≤ 2 * N_r * (M_nat : ℝ) := h1
      _ ≤ 2 * N_r * (2 * A_r) := mul_le_mul_of_nonneg_left hM_nat_le (by positivity)
      _ = H₀_r := by dsimp [H₀_r]; ring
  have hP₀_vanish : ∀ (t : Fin P.h) (m : Fin d → ℕ), (∑ j : Fin d, m j) ≤ P.M₀ →
      PsiInt q b P₀ (2 * t.val + 1) m = 0 := by
    intro t m hm
    let mIdx : MultiIdx d P.M₀ := ⟨fun j => ⟨m j, by
      have hle : m j ≤ ∑ r : Fin d, m r :=
        Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega⟩, hm⟩
    have h0 := hp_zero (eRow.symm (t, mIdx))
    simp only [Equiv.apply_symm_apply] at h0
    unfold PsiInt
    rw [← Equiv.sum_comp eCol]
    rw [← h0]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [P₀, entry, mIdx]
    rw [Equiv.symm_apply_apply]; ring
  -- 2) 핵심 1스텝 반감 하강 보조정리!
  have hstep_descent : ∀ (L_cur : Fin (d + 1) → ℕ) (P_cur : Box L_cur → ℤ) (M_cur : ℕ),
      (∀ i, L_cur i ≤ P.L_vec i) →
      M_cur ≤ P.M₀ →
      P.Δ ≤ M_cur →
      (∃ lam : Box L_cur, P_cur lam ≠ 0) →
      (∀ lam : Box L_cur, |(P_cur lam : ℝ)| ≤ H₀_r) →
      (∀ (t : Fin P.h) (m : Fin d → ℕ), (∑ j : Fin d, m j) ≤ M_cur →
        PsiInt q b P_cur (2 * t.val + 1) m = 0) →
      ∃ P_next : Box (fun i => L_cur i / 2) → ℤ,
        (∃ μ, P_next μ ≠ 0) ∧
        (∀ μ, |(P_next μ : ℝ)| ≤ H₀_r) ∧
        (∀ (t : Fin P.h) (m : Fin d → ℕ), (∑ j : Fin d, m j) ≤ M_cur - P.Δ →
          PsiInt q b P_next (2 * t.val + 1) m = 0) := by
    intro L_cur P_cur M_cur hLle hMle hΔle hPne hPabs hPvan
    have hcard_cur : (Fintype.card (Box L_cur) : ℝ) ≤ N_r := by
      have hnat : Fintype.card (Box L_cur) ≤ N_nat := by
        simp only [Box, Fintype.card_pi, Fintype.card_fin, N_nat]
        exact Finset.prod_le_prod' fun i _ => Nat.add_le_add_right (hLle i) 1
      dsimp only [N_r]; exact_mod_cast hnat
    -- 먼저 모든 t < P.h 와 |m| ≤ M_cur - Δ 에 대해 PsiHalfCoeff q b P_cur t m ε = 0 임을 보인다!
    have hhalf_zero : ∀ (t : Fin P.h) (m : Fin d → ℕ), (∑ j : Fin d, m j) ≤ M_cur - P.Δ →
        ∀ ε : Fin (d + 1) → Bool, PsiHalfCoeff q b P_cur t.val m ε = 0 := by
      intro t m hm
      -- 1D 부드러운 함수 f(u) 정의
      let c_lam : Box L_cur → ℝ := fun lam =>
        (P_cur lam : ℝ) *
          ∏ j : Fin d, ((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
            (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ (m j)
      let α_lam : Box L_cur → ℝ := fun lam =>
        ∑ j : Fin d, (((lam j.castSucc).val : ℝ) -
          ((lam (Fin.last d)).val : ℝ) * ((b j.castSucc : ℝ) / (b (Fin.last d) : ℝ))) *
          Real.log (q j.castSucc : ℝ)
      let β_lam : Box L_cur → ℝ := fun lam =>
        ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (q i : ℝ)
      -- 핵심 항등식: α_lam = β_lam - lam_last * Λ / b_last!
      have hα_eq : ∀ lam : Box L_cur,
          α_lam lam = β_lam lam - ((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ) := by
        intro lam
        dsimp only [α_lam, β_lam, Λ]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hsum_sub : ∑ j : Fin d, (((lam j.castSucc).val : ℝ) -
            ((lam (Fin.last d)).val : ℝ) * ((b j.castSucc : ℝ) / (b (Fin.last d) : ℝ))) *
            Real.log (q j.castSucc : ℝ) =
            (∑ j : Fin d, ((lam j.castSucc).val : ℝ) * Real.log (q j.castSucc : ℝ)) -
            (((lam (Fin.last d)).val : ℝ) / (b (Fin.last d) : ℝ)) *
              (∑ j : Fin d, (b j.castSucc : ℝ) * Real.log (q j.castSucc : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum_sub]
        field_simp [hblast_pos.ne']
        ring
      -- |lam_last * Λ / b_last| ≤ 1/(2*h) ≤ 1/2 (from P.hU_large.1)!
      have hδ_small : ∀ (lam : Box L_cur) (u : ℝ), u ∈ Set.Icc (0 : ℝ) (2 * (P.h : ℝ)) →
          |u * (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ))| ≤ 1 ∧
          |u * (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ))| ≤
            4 * (P.h : ℝ) * P.L₀ * |Λ| := by
        intro lam u hu
        have hlam_le : ((lam (Fin.last d)).val : ℝ) ≤ 2 * P.L₀ := by
          have h1 : (lam (Fin.last d)).val ≤ P.L_vec (Fin.last d) :=
            le_trans (Nat.lt_succ_iff.mp (lam (Fin.last d)).isLt) (hLle (Fin.last d))
          exact le_trans (by exact_mod_cast h1) (P.hL_le_2L₀ (Fin.last d))
        have habs_le : |u * (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ))| ≤
            4 * (P.h : ℝ) * P.L₀ * |Λ| := by
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hu.1,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (lam (Fin.last d)).val),
              abs_of_pos hblast_pos]
          have hdiv1 : ((lam (Fin.last d)).val : ℝ) * |Λ| / (b (Fin.last d) : ℝ) ≤
              ((lam (Fin.last d)).val : ℝ) * |Λ| :=
            div_le_self (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hblast_ge1
          have h1 : u * (((lam (Fin.last d)).val : ℝ) * |Λ| / (b (Fin.last d) : ℝ)) ≤
              (2 * (P.h : ℝ)) * ((2 * P.L₀) * |Λ|) := by
            calc u * (((lam (Fin.last d)).val : ℝ) * |Λ| / (b (Fin.last d) : ℝ))
                ≤ u * (((lam (Fin.last d)).val : ℝ) * |Λ|) := mul_le_mul_of_nonneg_left hdiv1 hu.1
              _ ≤ (2 * (P.h : ℝ)) * ((2 * P.L₀) * |Λ|) :=
                  mul_le_mul hu.2 (mul_le_mul_of_nonneg_right hlam_le (abs_nonneg _)) (by positivity) (by positivity)
          linarith only [h1]
        refine ⟨?_, habs_le⟩
        calc _ ≤ 4 * (P.h : ℝ) * P.L₀ * |Λ| := habs_le
          _ ≤ 4 * (P.h : ℝ) * P.L₀ * Real.exp (-P.U) :=
              mul_le_mul_of_nonneg_left hΛ_lt.le (by positivity)
          _ = Real.exp (-P.U) * (4 * (P.h : ℝ) * P.L₀) := by ring
          _ ≤ 1 := P.hU_large.1
      have hα_abs : ∀ lam : Box L_cur, |α_lam lam| ≤ 2 * ((d + 1 : ℕ) : ℝ) * P.L₀ := by
        intro lam
        have hβ := hlogsum_bound hLle lam
        have h1 : |(lam (Fin.last d)).val * Λ / (b (Fin.last d) : ℝ)| ≤ 1 := by
          have := (hδ_small lam 1 ⟨by norm_num, by
            have : (1 : ℝ) ≤ (P.h : ℝ) := by exact_mod_cast P.hh_pos
            linarith only [this]⟩).1
          simpa using this
        rw [hα_eq lam]
        have hd1 : (2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 1)
        calc |β_lam lam - ((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ)|
            ≤ |β_lam lam| + |((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ)| := abs_sub _ _
          _ ≤ ((d + 1 : ℕ) : ℝ) * P.L₀ + 1 := by
              rw [abs_of_nonneg hβ.1]; exact add_le_add hβ.2 h1
          _ ≤ 2 * ((d + 1 : ℕ) : ℝ) * P.L₀ := by nlinarith only [hd1, P.hL₀_ge1]
      have hc_abs : ∀ lam : Box L_cur, |c_lam lam| ≤ H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := by
        intro lam
        dsimp only [c_lam]
        rw [abs_mul, Finset.abs_prod]
        have hprod : ∏ j : Fin d, |((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
            (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ (m j)| ≤
            (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := by
          calc ∏ j : Fin d, _
              ≤ ∏ j : Fin d, (4 * (B : ℝ) * P.L₀ + 2) ^ (m j) := by
                refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
                rw [abs_pow]
                exact pow_le_pow_left₀ (abs_nonneg _) (hlin_bound hLle lam j) _
            _ = (4 * (B : ℝ) * P.L₀ + 2) ^ (∑ j : Fin d, m j) := by rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := pow_le_pow_right₀ h4BL_ge1 (by omega)
        exact mul_le_mul (hPabs lam) hprod (by positivity) (by positivity)
      let f : ℝ → ℝ := fun u => ∑ lam : Box L_cur, c_lam lam * Real.exp (α_lam lam * u)
      have hf_cd : ContDiff ℝ ⊤ f := contDiff_sum_exp Finset.univ c_lam α_lam
      -- (A) S계 도함수 상계: ∀ ξ ∈ [0, 2h], |iteratedDeriv S f ξ| ≤ M_S!
      have hfS_bound : ∀ ξ ∈ Set.Icc (0 : ℝ) (2 * (P.h : ℝ)), |iteratedDeriv S f ξ| ≤ M_S := by
        intro ξ hξ
        rw [iteratedDeriv_sum_exp]
        calc |∑ lam : Box L_cur, c_lam lam * (α_lam lam) ^ S * Real.exp (α_lam lam * ξ)|
            ≤ ∑ lam : Box L_cur, |c_lam lam * (α_lam lam) ^ S * Real.exp (α_lam lam * ξ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _lam : Box L_cur, (H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ S *
                Real.exp (2 * (P.h : ℝ) * (((d + 1 : ℕ) : ℝ) * P.L₀ + 1))) := by
              refine Finset.sum_le_sum fun lam _ => ?_
              rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
              have hexp_le : Real.exp (α_lam lam * ξ) ≤
                  Real.exp (2 * (P.h : ℝ) * (((d + 1 : ℕ) : ℝ) * P.L₀ + 1)) := by
                apply Real.exp_le_exp.mpr
                have hβ := hlogsum_bound hLle lam
                have h1 := (hδ_small lam ξ hξ).1
                have heq_α : α_lam lam * ξ = β_lam lam * ξ - ξ * (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ)) := by
                  rw [hα_eq lam]; ring
                rw [heq_α]
                have hterm1 : β_lam lam * ξ ≤ ((d + 1 : ℕ) : ℝ) * P.L₀ * (2 * (P.h : ℝ)) :=
                  mul_le_mul hβ.2 hξ.2 hξ.1 (by positivity)
                have hterm2 : -(ξ * (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ))) ≤ 1 := by
                  linarith [neg_abs_le (ξ * (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ)))]
                have hh_ge1 : (1 : ℝ) ≤ 2 * (P.h : ℝ) := by
                  have : (1 : ℝ) ≤ (P.h : ℝ) := by exact_mod_cast P.hh_pos
                  linarith only [this]
                linarith only [hterm1, hterm2, hh_ge1]
              have h1 := mul_le_mul (hc_abs lam)
                (pow_le_pow_left₀ (abs_nonneg _) (hα_abs lam) S) (by positivity) (by positivity)
              exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
          _ = (Fintype.card (Box L_cur) : ℝ) * (H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ S *
                Real.exp (2 * (P.h : ℝ) * (((d + 1 : ℕ) : ℝ) * P.L₀ + 1))) := by simp
          _ ≤ M_S := by
              have hmul := mul_le_mul_of_nonneg_right hcard_cur
                (by positivity : 0 ≤ H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                  (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ S *
                  Real.exp (2 * (P.h : ℝ) * (((d + 1 : ℕ) : ℝ) * P.L₀ + 1)))
              dsimp only [M_S]; linarith only [hmul]
      -- (B) 노드 x_i = 2i + 1 에서의 s < Δ 계 도함수 상계: |f^(s)(2i+1)| ≤ |Λ| * E_err!
      have hfd_bound : ∀ (i : Fin P.h) (s : ℕ), s < P.Δ →
          |iteratedDeriv s f ((2 * i.val + 1 : ℕ) : ℝ)| ≤ |Λ| * E_err := by
        intro i s hs
        rw [iteratedDeriv_sum_exp]
        -- 먼저 정확한 지수 β_lam 로 바꾼 합은 sum_pow_vanish 에 의해 정확히 0!
        have hexact_zero : ∑ lam : Box L_cur,
            c_lam lam * (α_lam lam) ^ s * Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) = 0 := by
          -- α_lam = b_last⁻¹ * ∑ j, (b_last lam_j - b_j lam_last) * log q_j
          -- 각 (b_last lam_j - b_j lam_last) * log q_j 를 v lam j 로 두어 sum_pow_vanish 적용!
          let w : Box L_cur → ℝ := fun lam =>
            (P_cur lam : ℝ) * Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ))
          let v : Box L_cur → Fin d → ℝ := fun lam j =>
            ((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
              (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) * Real.log (q j.castSucc : ℝ)
          have hvan_w : ∀ r : Fin d → ℕ, (∑ j : Fin d, r j) ≤ M_cur →
              ∑ lam : Box L_cur, w lam * ∏ j : Fin d, (v lam j) ^ (r j) = 0 := by
            intro r hr
            have hfactor : ∑ lam : Box L_cur, w lam * ∏ j : Fin d, (v lam j) ^ (r j) =
                (∏ j : Fin d, (Real.log (q j.castSucc : ℝ)) ^ (r j)) *
                  (PsiInt q b P_cur (2 * i.val + 1) r : ℝ) := by
              unfold PsiInt
              rw [Int.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun lam _ => ?_
              dsimp only [w, v]
              have hprod_v : ∏ j : Fin d,
                  (((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
                    (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) * Real.log (q j.castSucc : ℝ)) ^ (r j) =
                  (∏ j : Fin d, ((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
                    (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ (r j)) *
                  (∏ j : Fin d, (Real.log (q j.castSucc : ℝ)) ^ (r j)) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun j _ => mul_pow _ _ _
              have hexp_eq : Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) =
                  (∏ k : Fin (d + 1), (q k : ℝ) ^ (lam k).val) ^ (2 * i.val + 1) := by
                dsimp only [β_lam]
                rw [mul_comm, Real.exp_nat_mul, Real.exp_sum]
                congr 1
                refine Finset.prod_congr rfl fun k _ => ?_
                rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hq_pos k)]
              rw [hprod_v, hexp_eq]
              push_cast; ring
            rw [hfactor, hPvan i r hr, Int.cast_zero, mul_zero]
          have hsp := sum_pow_vanish Finset.univ w v M_cur hvan_w s m (by omega)
          -- 이제 원래 합 = (b_last⁻¹)^s * (∏ (log q_j)^{m_j})⁻¹ * hsp = 0!
          have hlogm_ne : (∏ j : Fin d, (Real.log (q j.castSucc : ℝ)) ^ (m j)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hlogq_pos j.castSucc).ne'
          have hα_v : ∀ lam : Box L_cur, α_lam lam = (b (Fin.last d) : ℝ)⁻¹ * ∑ j : Fin d, v lam j := by
            intro lam; dsimp only [α_lam, v]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            field_simp [hblast_pos.ne']
          have hrel : (b (Fin.last d) : ℝ) ^ s * (∏ j : Fin d, (Real.log (q j.castSucc : ℝ)) ^ (m j)) *
              (∑ lam : Box L_cur, c_lam lam * (α_lam lam) ^ s * Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ))) =
              ∑ lam : Box L_cur, w lam * (∏ j : Fin d, (v lam j) ^ (m j)) * (∑ j : Fin d, v lam j) ^ s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun lam _ => ?_
            dsimp only [c_lam, w]
            rw [hα_v lam, mul_pow]
            have hprod_v : ∏ j : Fin d, (v lam j) ^ (m j) =
                (∏ j : Fin d, ((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
                  (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ (m j)) *
                (∏ j : Fin d, (Real.log (q j.castSucc : ℝ)) ^ (m j)) := by
              dsimp only [v]; rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => mul_pow _ _ _
            rw [hprod_v]
            have hcan : (b (Fin.last d) : ℝ) ^ s * ((b (Fin.last d) : ℝ)⁻¹) ^ s = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hblast_pos.ne', one_pow]
            calc (b (Fin.last d) : ℝ) ^ s * (∏ j, Real.log (q j.castSucc : ℝ) ^ m j) *
                  ((P_cur lam : ℝ) *
                    (∏ j, ((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
                      (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ m j) *
                    (((b (Fin.last d) : ℝ)⁻¹) ^ s * (∑ j, v lam j) ^ s) *
                    Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)))
                = ((b (Fin.last d) : ℝ) ^ s * ((b (Fin.last d) : ℝ)⁻¹) ^ s) *
                  ((P_cur lam : ℝ) * Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) *
                    ((∏ j, ((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
                      (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ m j) *
                    (∏ j, Real.log (q j.castSucc : ℝ) ^ m j)) * (∑ j, v lam j) ^ s) := by ring
              _ = _ := by rw [hcan, one_mul]
          rw [hsp] at hrel
          have hfac_ne : (b (Fin.last d) : ℝ) ^ s * (∏ j : Fin d, (Real.log (q j.castSucc : ℝ)) ^ (m j)) ≠ 0 :=
            mul_ne_zero (pow_ne_zero s hblast_pos.ne') hlogm_ne
          exact (mul_eq_zero.mp hrel).resolve_left hfac_ne
        -- 이제 차분으로 |exp(α u) - exp(β u)| = exp(β u) * |exp(-u lam_last Λ / b_last) - 1| ≤ exp(β u) * 8 h L₀ |Λ|!
        have hdiff_eq : ∑ lam : Box L_cur, c_lam lam * (α_lam lam) ^ s * Real.exp (α_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) =
            ∑ lam : Box L_cur, c_lam lam * (α_lam lam) ^ s *
              (Real.exp (α_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) - Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ))) := by
          rw [← sub_zero (∑ lam : Box L_cur, _), ← hexact_zero, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun lam _ => by ring
        rw [hdiff_eq]
        have hu_in : ((2 * i.val + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) (2 * (P.h : ℝ)) := by
          have := i.isLt
          exact ⟨by positivity, by exact_mod_cast (show 2 * i.val + 1 ≤ 2 * P.h by omega)⟩
        calc |∑ lam : Box L_cur, c_lam lam * (α_lam lam) ^ s *
                (Real.exp (α_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) - Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)))|
            ≤ ∑ lam : Box L_cur, |c_lam lam * (α_lam lam) ^ s *
                (Real.exp (α_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) - Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _lam : Box L_cur, (|Λ| * (8 * (P.h : ℝ) * P.L₀ * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ P.Δ *
                Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀))) := by
              refine Finset.sum_le_sum fun lam _ => ?_
              rw [abs_mul, abs_mul, abs_pow]
              have hδ := hδ_small lam ((2 * i.val + 1 : ℕ) : ℝ) hu_in
              have hexp_diff : |Real.exp (α_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) -
                  Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ))| ≤
                  Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) * (8 * (P.h : ℝ) * P.L₀ * |Λ|) := by
                have hfac : Real.exp (α_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) -
                    Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) =
                    Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) *
                      (Real.exp (-(((2 * i.val + 1 : ℕ) : ℝ) *
                        (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ)))) - 1) := by
                  rw [mul_sub, mul_one, ← Real.exp_add, hα_eq lam]; congr 1; ring
                rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
                have hβ := hlogsum_bound hLle lam
                have hexp_β : Real.exp (β_lam lam * ((2 * i.val + 1 : ℕ) : ℝ)) ≤
                    Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) := by
                  apply Real.exp_le_exp.mpr
                  have h1 := mul_le_mul hβ.2 hu_in.2 hu_in.1 (by positivity)
                  linarith only [h1]
                have hsub1 : |Real.exp (-(((2 * i.val + 1 : ℕ) : ℝ) *
                    (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ)))) - 1| ≤
                    8 * (P.h : ℝ) * P.L₀ * |Λ| := by
                  have h1 := abs_exp_sub_one_le_two_mul (by rw [abs_neg]; exact hδ.1)
                  rw [abs_neg] at h1
                  linarith only [h1, hδ.2]
                exact mul_le_mul hexp_β hsub1 (abs_nonneg _) (Real.exp_pos _).le
              have hαs : |α_lam lam| ^ s ≤ (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ P.Δ :=
                le_trans (pow_le_pow_left₀ (abs_nonneg _) (hα_abs lam) s)
                  (pow_le_pow_right₀ h2nL_ge1 hs.le)
              have h1 := mul_le_mul (hc_abs lam) hαs (by positivity) (by positivity)
              have h2 := mul_le_mul h1 hexp_diff (abs_nonneg _) (by positivity)
              linarith only [h2]
          _ = (Fintype.card (Box L_cur) : ℝ) * (|Λ| * (8 * (P.h : ℝ) * P.L₀ * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ P.Δ *
                Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀))) := by simp
          _ ≤ |Λ| * E_err := by
              have hmul := mul_le_mul_of_nonneg_right hcard_cur
                (by positivity : 0 ≤ |Λ| * (8 * (P.h : ℝ) * P.L₀ * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                  (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ P.Δ *
                  Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀)))
              dsimp only [E_err]; linarith only [hmul]
      -- (C) Hermite 보간 적용 at x = (2 * t + 1) / 2 ∈ [0, 2h]!
      set x_half : ℝ := ((2 * t.val + 1 : ℕ) : ℝ) / 2
      have hx_in : x_half ∈ Set.Icc (0 : ℝ) (2 * (P.h : ℝ)) := by
        dsimp only [x_half]
        have ht := t.isLt
        have hle : ((2 * t.val + 1 : ℕ) : ℝ) ≤ 2 * (P.h : ℝ) := by
          exact_mod_cast (show 2 * t.val + 1 ≤ 2 * P.h by omega)
        exact ⟨by positivity, by linarith only [hle]⟩
      have hherm := hermite_interp_bound P.hh_pos P.hΔ_pos hf_cd (by positivity) (by positivity)
        hfS_bound hfd_bound hx_in
      -- (D) |f(x_half) - sqEvalConj q (PsiHalfCoeff t m) false| ≤ |Λ| * E_err!
      have hhalf_diff : |sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) (fun _ => false) - f x_half| ≤
          |Λ| * E_err := by
        rw [sqEvalConj_psiHalfCoeff_false q hq_pos b P_cur t.val m]
        dsimp only [f]
        rw [← Finset.sum_sub_distrib]
        calc |∑ lam : Box L_cur, (c_lam lam * Real.exp (x_half * β_lam lam) - c_lam lam * Real.exp (α_lam lam * x_half))|
            ≤ ∑ lam : Box L_cur, |c_lam lam * Real.exp (x_half * β_lam lam) - c_lam lam * Real.exp (α_lam lam * x_half)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _lam : Box L_cur, (|Λ| * (8 * (P.h : ℝ) * P.L₀ * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ P.Δ *
                Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀))) := by
              refine Finset.sum_le_sum fun lam _ => ?_
              have hfac : c_lam lam * Real.exp (x_half * β_lam lam) - c_lam lam * Real.exp (α_lam lam * x_half) =
                  -(c_lam lam * Real.exp (x_half * β_lam lam) *
                    (Real.exp (-(x_half * (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ)))) - 1)) := by
                have hexp_comb : Real.exp (x_half * β_lam lam) *
                    Real.exp (-(x_half * (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ)))) =
                    Real.exp (α_lam lam * x_half) := by
                  rw [← Real.exp_add, hα_eq lam]; congr 1; ring
                linear_combination c_lam lam * hexp_comb
              rw [hfac, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hδ := hδ_small lam x_half hx_in
              have hβ := hlogsum_bound hLle lam
              have hexp_β : Real.exp (x_half * β_lam lam) ≤
                  Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) := by
                apply Real.exp_le_exp.mpr
                have h1 := mul_le_mul hx_in.2 hβ.2 hβ.1 (by positivity)
                linarith only [h1]
              have hsub1 : |Real.exp (-(x_half * (((lam (Fin.last d)).val : ℝ) * Λ / (b (Fin.last d) : ℝ)))) - 1| ≤
                  8 * (P.h : ℝ) * P.L₀ * |Λ| := by
                have h1 := abs_exp_sub_one_le_two_mul (by rw [abs_neg]; exact hδ.1)
                rw [abs_neg] at h1
                linarith only [h1, hδ.2]
              have h1 := mul_le_mul (hc_abs lam) hexp_β (Real.exp_pos _).le (by positivity)
              have h2 := mul_le_mul h1 hsub1 (abs_nonneg _) (by positivity)
              have h2n_ge1 : (1 : ℝ) ≤ (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ P.Δ := one_le_pow₀ h2nL_ge1
              have h3 := mul_le_mul_of_nonneg_left h2n_ge1
                (by positivity : 0 ≤ H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                  Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) * (8 * (P.h : ℝ) * P.L₀ * |Λ|))
              linarith only [h2, h3]
          _ = (Fintype.card (Box L_cur) : ℝ) * (|Λ| * (8 * (P.h : ℝ) * P.L₀ * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ P.Δ *
                Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀))) := by simp
          _ ≤ |Λ| * E_err := by
              have hmul := mul_le_mul_of_nonneg_right hcard_cur
                (by positivity : 0 ≤ |Λ| * (8 * (P.h : ℝ) * P.L₀ * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                  (2 * ((d + 1 : ℕ) : ℝ) * P.L₀) ^ P.Δ *
                  Real.exp (2 * (P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀)))
              dsimp only [E_err]; linarith only [hmul]
      -- (E) 모든 σ 켤레에 대한 자명 상계: |sqEvalConj q (PsiHalfCoeff t m) σ| ≤ H_conj!
      have hconj_bound : ∀ σ : Fin (d + 1) → Bool,
          |sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) σ| ≤ H_conj := by
        intro σ
        -- sqEvalConj q c σ = ∑ lam, ± c_lam * exp(x_half * β_lam) 이므로 절댓값 ≤ ∑ lam, |c_lam| * exp(x_half * β_lam) ≤ H_conj!
        unfold sqEvalConj PsiHalfCoeff
        simp only [Int.cast_sum]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        calc |∑ lam : Box L_cur, ∑ ε : Fin (d + 1) → Bool,
                ((if ∀ i, decide ((lam i).val % 2 = 1) = ε i then
                    P_cur lam * (∏ j : Fin d, (b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
                      b j.castSucc * ((lam (Fin.last d)).val : ℤ)) ^ m j) *
                      ∏ i : Fin (d + 1), (q i : ℤ) ^ ((lam i).val / 2 * (2 * t.val + 1) + if ε i then t.val else 0)
                  else 0 : ℤ) : ℝ) *
                ∏ i : Fin (d + 1), if ε i then (if σ i then -Real.sqrt (q i : ℝ) else Real.sqrt (q i : ℝ)) else 1|
            ≤ ∑ lam : Box L_cur, |∑ ε : Fin (d + 1) → Bool,
                ((if ∀ i, decide ((lam i).val % 2 = 1) = ε i then
                    P_cur lam * (∏ j : Fin d, (b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
                      b j.castSucc * ((lam (Fin.last d)).val : ℤ)) ^ m j) *
                      ∏ i : Fin (d + 1), (q i : ℤ) ^ ((lam i).val / 2 * (2 * t.val + 1) + if ε i then t.val else 0)
                  else 0 : ℤ) : ℝ) *
                ∏ i : Fin (d + 1), if ε i then (if σ i then -Real.sqrt (q i : ℝ) else Real.sqrt (q i : ℝ)) else 1| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _lam : Box L_cur, (H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                Real.exp ((P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀)) := by
              refine Finset.sum_le_sum fun lam _ => ?_
              let ε₀ : Fin (d + 1) → Bool := fun i => decide ((lam i).val % 2 = 1)
              rw [Finset.sum_eq_single ε₀]
              · simp only [ε₀, implies_true, ↓reduceIte]
                push_cast
                rw [abs_mul, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
                have hq_abs : (∏ i : Fin (d + 1), |(q i : ℝ) ^ ((lam i).val / 2 * (2 * t.val + 1) +
                    if decide ((lam i).val % 2 = 1) then t.val else 0)|) *
                    (∏ i : Fin (d + 1), |if decide ((lam i).val % 2 = 1) then
                      (if σ i then -Real.sqrt (q i : ℝ) else Real.sqrt (q i : ℝ)) else 1|) =
                    Real.exp (x_half * β_lam lam) := by
                  rw [← Finset.prod_mul_distrib]
                  dsimp only [β_lam, x_half]
                  rw [Finset.mul_sum, Real.exp_sum]
                  refine Finset.prod_congr rfl fun i _ => ?_
                  have hqi_pos : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast hq_pos i
                  rw [abs_of_nonneg (by positivity)]
                  have hsq_abs : |if decide ((lam i).val % 2 = 1) then
                      (if σ i then -Real.sqrt (q i : ℝ) else Real.sqrt (q i : ℝ)) else 1| =
                      if decide ((lam i).val % 2 = 1) then Real.sqrt (q i : ℝ) else 1 := by
                    split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
                  rw [hsq_abs]
                  have hdecomp : ((lam i).val : ℝ) * (((2 * t.val + 1 : ℕ) : ℝ) / 2) =
                      (((lam i).val / 2 * (2 * t.val + 1) + if decide ((lam i).val % 2 = 1) then t.val else 0 : ℕ) : ℝ) +
                        (if decide ((lam i).val % 2 = 1) then (1 / 2 : ℝ) else 0) := by
                    rcases Nat.mod_two_eq_zero_or_one (lam i).val with h0 | h1
                    · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
                      have hr : ((lam i).val : ℝ) = 2 * (((lam i).val / 2 : ℕ) : ℝ) := by
                        exact_mod_cast (by omega : (lam i).val = 2 * ((lam i).val / 2))
                      rw [hr]; push_cast; ring
                    · simp only [h1, decide_true, ↓reduceIte]
                      have hr : ((lam i).val : ℝ) = 2 * (((lam i).val / 2 : ℕ) : ℝ) + 1 := by
                        exact_mod_cast (by omega : (lam i).val = 2 * ((lam i).val / 2) + 1)
                      rw [hr]; push_cast; ring
                  have hmul_eq : (((2 * t.val + 1 : ℕ) : ℝ) / 2) * (((lam i).val : ℝ) * Real.log (q i : ℝ)) =
                      (((lam i).val / 2 * (2 * t.val + 1) + if decide ((lam i).val % 2 = 1) then t.val else 0 : ℕ) : ℝ) *
                        Real.log (q i : ℝ) +
                      (if decide ((lam i).val % 2 = 1) then (1 / 2 : ℝ) * Real.log (q i : ℝ) else 0) := by
                    have h1 : (((2 * t.val + 1 : ℕ) : ℝ) / 2) * (((lam i).val : ℝ) * Real.log (q i : ℝ)) =
                        (((lam i).val : ℝ) * (((2 * t.val + 1 : ℕ) : ℝ) / 2)) * Real.log (q i : ℝ) := by ring
                    rw [h1, hdecomp, add_mul]
                    split_ifs <;> ring
                  rw [hmul_eq, Real.exp_add, Real.exp_nat_mul, Real.exp_log hqi_pos]
                  congr 1
                  split_ifs
                  · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hqi_pos]; ring_nf
                  · simp
                have hexp_le : Real.exp (x_half * β_lam lam) ≤
                    Real.exp ((P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) := by
                  apply Real.exp_le_exp.mpr
                  have hβ := hlogsum_bound hLle lam
                  have hx_le_h : x_half ≤ (P.h : ℝ) := by
                    dsimp only [x_half]
                    have ht := t.isLt
                    have hnat : ((2 * t.val + 1 : ℕ) : ℝ) ≤ 2 * (P.h : ℝ) := by
                      exact_mod_cast (show 2 * t.val + 1 ≤ 2 * P.h by omega)
                    linarith only [hnat]
                  have h1 := mul_le_mul hx_le_h hβ.2 hβ.1 (by positivity)
                  linarith only [h1]
                have hc_lam_le : |(P_cur lam : ℝ)| *
                    ∏ j : Fin d, |((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
                      (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ m j| ≤
                    H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := by
                  have := hc_abs lam
                  dsimp only [c_lam] at this
                  rwa [abs_mul, Finset.abs_prod] at this
                rw [mul_assoc, hq_abs]
                push_cast at hexp_le
                exact mul_le_mul hc_lam_le hexp_le (Real.exp_pos _).le (by positivity)
              · intro ε _ hne
                have hnot : ¬ (∀ i : Fin (d + 1), decide ((lam i).val % 2 = 1) = ε i) := fun h =>
                  hne (funext fun i => (h i).symm)
                rw [if_neg hnot, Int.cast_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = (Fintype.card (Box L_cur) : ℝ) * (H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                Real.exp ((P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀)) := by simp
          _ ≤ H_conj := by
              have hmul := mul_le_mul_of_nonneg_right hcard_cur
                (by positivity : 0 ≤ H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                  Real.exp ((P.h : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀))
              dsimp only [H_conj]; linarith only [hmul]
      -- (F) Besicovitch 정수 노름 모순: 만약 PsiHalfCoeff t m ≠ 0 이면 1 ≤ ∏_σ |conj| < 2/3 < 1!
      by_contra hnot0
      push Not at hnot0
      have hnorm_ge1 := besicovitch_norm_ge_one hinj hprime hnot0
      -- false 켤레는 Hermite + Stirling 으로 극소, 나머지 2^(d+1) - 1 개는 ≤ H_conj!
      have hfalse_le : |sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) (fun _ => false)| ≤
          ((6 * (P.h : ℝ) / (S : ℝ)) ^ S * M_S) +
          Real.exp (-P.U) * ((1 + (4 * (P.h : ℝ)) ^ (S + 2)) * E_err) := by
        have hS_pos : 1 ≤ S := Nat.mul_pos P.hh_pos P.hΔ_pos
        have hstirl := pow_div_factorial_le_six (h := P.h) (S := S) hS_pos
        have htri : |sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) (fun _ => false)| ≤
            |sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) (fun _ => false) - f x_half| + |f x_half| := by
          calc _ = |(sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) (fun _ => false) - f x_half) + f x_half| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have h1 : ((2 * (P.h : ℝ)) ^ S / (S.factorial : ℝ)) * M_S ≤ ((6 * (P.h : ℝ) / (S : ℝ)) ^ S) * M_S :=
          mul_le_mul_of_nonneg_right hstirl (by positivity)
        have h2 : |Λ| * E_err + (4 * (P.h : ℝ)) ^ (S + 2) * (|Λ| * E_err) ≤
            Real.exp (-P.U) * ((1 + (4 * (P.h : ℝ)) ^ (S + 2)) * E_err) := by
          have heq : |Λ| * E_err + (4 * (P.h : ℝ)) ^ (S + 2) * (|Λ| * E_err) =
              |Λ| * ((1 + (4 * (P.h : ℝ)) ^ (S + 2)) * E_err) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right hΛ_lt.le (by positivity)
        linarith only [htri, hhalf_diff, hherm, h1, h2]
      have hnorm_lt1 : ∏ σ : Fin (d + 1) → Bool, |sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) σ| < 1 := by
        let σ₀ : Fin (d + 1) → Bool := fun _ => false
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ σ₀)]
        have hrest : ∏ σ ∈ Finset.univ.erase σ₀, |sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) σ| ≤
            H_conj ^ (2 ^ (d + 1) - 1) := by
          calc ∏ σ ∈ Finset.univ.erase σ₀, |sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) σ|
              ≤ ∏ _σ ∈ Finset.univ.erase σ₀, H_conj :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun σ _ => hconj_bound σ
            _ = H_conj ^ (Finset.univ.erase σ₀).card := by rw [Finset.prod_const]
            _ = H_conj ^ (2 ^ (d + 1) - 1) := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have hprod_le : |sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) σ₀| *
            ∏ σ ∈ Finset.univ.erase σ₀, |sqEvalConj q (PsiHalfCoeff q b P_cur t.val m) σ| ≤
            (((6 * (P.h : ℝ) / (S : ℝ)) ^ S * M_S) +
              Real.exp (-P.U) * ((1 + (4 * (P.h : ℝ)) ^ (S + 2)) * E_err)) *
            H_conj ^ (2 ^ (d + 1) - 1) :=
          mul_le_mul hfalse_le hrest (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        have hmain := P.hmain_neg
        have herr := P.hU_large.2
        have hsum_lt : (((6 * (P.h : ℝ) / (S : ℝ)) ^ S * M_S) +
              Real.exp (-P.U) * ((1 + (4 * (P.h : ℝ)) ^ (S + 2)) * E_err)) *
            H_conj ^ (2 ^ (d + 1) - 1) < 1 := by
          have hexp : (((6 * (P.h : ℝ) / (S : ℝ)) ^ S * M_S) +
                Real.exp (-P.U) * ((1 + (4 * (P.h : ℝ)) ^ (S + 2)) * E_err)) *
              H_conj ^ (2 ^ (d + 1) - 1) =
              ((6 * (P.h : ℝ) / (S : ℝ)) ^ S * M_S) * H_conj ^ (2 ^ (d + 1) - 1) +
              Real.exp (-P.U) * ((1 + (4 * (P.h : ℝ)) ^ (S + 2)) * E_err) * H_conj ^ (2 ^ (d + 1) - 1) := by ring
          linarith only [hexp, hmain, herr]
        exact lt_of_le_of_lt hprod_le hsum_lt
      linarith only [hnorm_ge1, hnorm_lt1]
    -- 이제 비자명 원소 lam₀ 의 패리티 ε₀ 를 선택해 paritySlice P_cur ε₀ 추출!
    rcases hPne with ⟨lam₀, hlam₀_ne⟩
    let ε₀ : Fin (d + 1) → Bool := fun i => decide ((lam₀ i).val % 2 = 1)
    refine ⟨paritySlice P_cur ε₀, ?_, ?_, ?_⟩
    · refine ⟨fun i => ⟨(lam₀ i).val / 2, by
        have hlt : (lam₀ i).val ≤ L_cur i := Nat.lt_succ_iff.mp (lam₀ i).isLt
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt)⟩, ?_⟩
      have hre : ∀ i : Fin (d + 1), 2 * ((lam₀ i).val / 2) + (if ε₀ i then 1 else 0) = (lam₀ i).val := by
        intro i; dsimp only [ε₀]
        have hdm := Nat.div_add_mod (lam₀ i).val 2
        rcases Nat.mod_two_eq_zero_or_one (lam₀ i).val with h0 | h1
        · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
        · simp only [h1, decide_true, ↓reduceIte]; omega
      have hle : ∀ i : Fin (d + 1), 2 * ((lam₀ i).val / 2) + (if ε₀ i then 1 else 0) ≤ L_cur i := fun i => by
        rw [hre i]; exact Nat.lt_succ_iff.mp (lam₀ i).isLt
      simp only [paritySlice, dif_pos hle]
      have hlam_eq : (fun i : Fin (d + 1) =>
          (⟨2 * ((lam₀ i).val / 2) + (if ε₀ i then 1 else 0), Nat.lt_succ_of_le (hle i)⟩ : Fin (L_cur i + 1))) = lam₀ := by
        funext i; exact Fin.ext (hre i)
      rw [hlam_eq]; exact hlam₀_ne
    · intro μ
      dsimp only [paritySlice]
      split_ifs with h
      · exact hPabs _
      · rw [Int.cast_zero, abs_zero]; exact hH₀_pos.le
    · intro t m hm
      exact psiInt_paritySlice_eq_zero_of_halfCoeff_zero q hq_pos b P_cur t.val (M_cur - P.Δ)
        (fun m' hm' => hhalf_zero t m' hm') ε₀ m hm
  -- 3) J 회 귀납 하강 ⇒ 최종 L_J = 0, P_J ≠ 0, 그런데 PsiInt P_J 1 0 = P_J 0 = 0 으로 모순!
  have hind : ∀ k ≤ P.J, ∃ P_k : Box (fun i => P.L_vec i / 2 ^ k) → ℤ,
      (∃ lam, P_k lam ≠ 0) ∧
      (∀ lam, |(P_k lam : ℝ)| ≤ H₀_r) ∧
      (∀ (t : Fin P.h) (m : Fin d → ℕ), (∑ j : Fin d, m j) ≤ P.M₀ - k * P.Δ →
        PsiInt q b P_k (2 * t.val + 1) m = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hbox0 : (fun i : Fin (d + 1) => P.L_vec i / 2 ^ 0) = P.L_vec := by
        funext i; simp
      rw [hbox0]
      simp only [zero_mul, Nat.sub_zero]
      exact ⟨P₀, hP₀_ne, hP₀_abs, hP₀_vanish⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨P_k, hne_k, habs_k, hvan_k⟩
      have hLle_k : ∀ i : Fin (d + 1), P.L_vec i / 2 ^ k ≤ P.L_vec i := fun i => Nat.div_le_self _ _
      have hΔ_le_M : P.Δ ≤ P.M₀ - k * P.Δ := by
        rw [P.hM₀_eq]
        have h1 : k * P.Δ + P.Δ ≤ P.J * P.Δ := by
          have := Nat.mul_le_mul_right P.Δ hk
          linarith only [this]
        omega
      rcases hstep_descent (fun i => P.L_vec i / 2 ^ k) P_k (P.M₀ - k * P.Δ)
          hLle_k (Nat.sub_le _ _) hΔ_le_M hne_k habs_k hvan_k with ⟨P_next, hne_n, habs_n, hvan_n⟩
      have hdiv_eq : (fun i : Fin (d + 1) => P.L_vec i / 2 ^ (k + 1)) =
          (fun i : Fin (d + 1) => (P.L_vec i / 2 ^ k) / 2) := by
        funext i; rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [hdiv_eq]
      refine ⟨P_next, hne_n, habs_n, fun t m hm => hvan_n t m ?_⟩
      have hsub : P.M₀ - (k + 1) * P.Δ = P.M₀ - k * P.Δ - P.Δ := by
        have : (k + 1) * P.Δ = k * P.Δ + P.Δ := by ring
        omega
      omega
  rcases hind P.J le_rfl with ⟨P_J, ⟨lam_fin, hlam_ne⟩, _, hvan_J⟩
  have hL_zero : ∀ i : Fin (d + 1), P.L_vec i / 2 ^ P.J = 0 := fun i =>
    Nat.div_eq_of_lt (P.h2J_gt i)
  have huniq_box : ∀ μ : Box (fun i => P.L_vec i / 2 ^ P.J), μ = lam_fin := by
    intro μ; funext i; apply Fin.ext
    have h1 : (μ i).val < P.L_vec i / 2 ^ P.J + 1 := (μ i).isLt
    have h2 : (lam_fin i).val < P.L_vec i / 2 ^ P.J + 1 := (lam_fin i).isLt
    have h0 := hL_zero i
    omega
  have hzero_fin := hvan_J ⟨0, P.hh_pos⟩ (fun _ => 0) (by simp)
  unfold PsiInt at hzero_fin
  have huniv_sing : (Finset.univ : Finset (Box (fun i => P.L_vec i / 2 ^ P.J))) = {lam_fin} := by
    ext μ; exact ⟨fun _ => Finset.mem_singleton.mpr (huniq_box μ), fun _ => Finset.mem_univ _⟩
  rw [huniv_sing, Finset.sum_singleton] at hzero_fin
  have hlam_val0 : ∀ i : Fin (d + 1), (lam_fin i).val = 0 := fun i => by
    have h : (lam_fin i).val < P.L_vec i / 2 ^ P.J + 1 := (lam_fin i).isLt
    have h0 := hL_zero i
    omega
  simp only [pow_zero, Finset.prod_const_one, mul_one, hlam_val0, one_pow] at hzero_fin
  exact hlam_ne hzero_fin

/-! ## 4. 명시적 파라미터 구성기 (`mkBakerNLogParams`) 및 임의 차원 Baker 주정리 -/

/-- 임의 차원 `n ≥ 2` Baker 정리의 명시적 지수 상수 표현:
`bakerNLogExpr n q B = 2^(2*n^2 + 30*n) * n^(4*n + 8) * Ω * (log(B + 2) + log(Ω + 2) + 4)^(n + 5)`
(여기서 `Ω = ∏ i : Fin n, Real.log (q i)` — **최적 선형 차수 `Ω^1`**!). -/
noncomputable def bakerNLogExpr {n : ℕ} (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  (2 : ℝ) ^ (2 * n * n + 30 * n) * (n : ℝ) ^ (4 * n + 8) * Ω *
    (Real.log ((B : ℝ) + 2) + Real.log (Ω + 2) + 4) ^ (n + 5)

/-- 보조: `x ≥ 0`에 대해 `Real.log (x + 1) ≤ x`. -/
private lemma real_log_add_one_le {x : ℝ} (hx : 0 ≤ x) : Real.log (x + 1) ≤ x := by
  have := Real.log_le_sub_one_of_pos (by linarith only [hx] : 0 < x + 1)
  linarith only [this]

set_option maxHeartbeats 600000 in
/-- 불투명 파라미터 보조정리: `L₀, N_r, J, Δ, h, M₀, Ω, W, U`를 자유 변수로 두어 `whnf` 전개 없이
`hmain_neg`와 `hU_large`를 즉시 증명한다. -/
private lemma mkBakerNLogParams_ineqs
    (n B J Δ h M₀ : ℕ) (Ω W L₀ N_r U : ℝ)
    (hn_ge2 : 2 ≤ n) (hB : 1 ≤ B)
    (hΩ_pos : 0 < Ω) (hΩ_ge : ((1 / 2 : ℝ) ^ n) ≤ Ω)
    (hW_ge4 : (4 : ℝ) ≤ W)
    (hL₀_ge1 : 1 ≤ L₀)
    (hL₀_eq : L₀ = Ω * ((2 : ℝ) ^ (2 * n * n + 14 * n) * (n : ℝ) ^ (4 * n)) *
      W ^ (n + 2))
    (hU_eq : U = (2 : ℝ) ^ (2 * n * n + 30 * n) * (n : ℝ) ^ (4 * n + 8) *
      Ω * W ^ (n + 5))
    (hJ_ge2 : (2 : ℝ) ≤ (J : ℝ))
    (hJ_ge_log : 2 * Real.log (2 * L₀ + 2) ≤ (J : ℝ))
    (hJ_le : (J : ℝ) ≤ 38 * (n : ℝ) ^ 2 * W)
    (hlog4BL₀ : Real.log (4 * (B : ℝ) * L₀ + 4) ≤ 20 * (n : ℝ) ^ 2 * W)
    (hΔ_pos : 1 ≤ Δ)
    (hΔ_ge : 32 * (2 : ℝ) ^ n * (n : ℝ) * L₀ ≤ (Δ : ℝ))
    (hΔ_le : (Δ : ℝ) ≤ 34 * (2 : ℝ) ^ n * (n : ℝ) * L₀)
    (hh_pos : 1 ≤ h)
    (hh_ge : 16 * (2 : ℝ) ^ n * (J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) ≤ (h : ℝ))
    (hh_le : (h : ℝ) ≤ 18 * (2 : ℝ) ^ n * (J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4))
    (hM₀_eq : M₀ = J * Δ)
    (hN_pos : 0 < N_r)
    (hlogN_le : Real.log N_r ≤ (n : ℝ) * Real.log (2 * L₀ + 2)) :
    let A_r : ℝ := (4 * (B : ℝ) * L₀ + 2) ^ M₀ * Real.exp (2 * (h : ℝ) * (n : ℝ) * L₀)
    let H₀_r : ℝ := 4 * N_r * A_r
    let H_conj : ℝ := N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
      Real.exp ((h : ℝ) * (n : ℝ) * L₀)
    let S : ℕ := h * Δ
    let M_S : ℝ := N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ * (2 * (n : ℝ) * L₀) ^ S *
      Real.exp (2 * (h : ℝ) * ((n : ℝ) * L₀ + 1))
    let E_err : ℝ := 8 * (h : ℝ) * L₀ * N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
      (2 * (n : ℝ) * L₀) ^ Δ * Real.exp (2 * (h : ℝ) * (n : ℝ) * L₀)
    (((6 * (h : ℝ) / (S : ℝ)) ^ S * M_S) * H_conj ^ (2 ^ n - 1) < 1 / 3) ∧
    (Real.exp (-U) * (4 * (h : ℝ) * L₀) ≤ 1 ∧
      Real.exp (-U) * ((1 + (4 * (h : ℝ)) ^ (S + 2)) * E_err) * H_conj ^ (2 ^ n - 1) < 1 / 3) := by
  intro A_r H₀_r H_conj S M_S E_err
  have hn_r_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
  have hL₀_pos : 0 < L₀ := by linarith only [hL₀_ge1]
  have hW_pos : 0 < W := by linarith only [hW_ge4]
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
  have hS_pos : 1 ≤ S := Nat.mul_pos hh_pos hΔ_pos
  have hS_r_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have hS_eq : (S : ℝ) = (h : ℝ) * (Δ : ℝ) := by dsimp [S]; push_cast; ring
  have h2n_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn_ge2
  have h4BL2_pos : (0 : ℝ) < 4 * (B : ℝ) * L₀ + 2 := by
    have : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B; nlinarith only [this, hL₀_pos]
  have hH_pos : (0 : ℝ) < H_conj := by
    dsimp only [H_conj, H₀_r, A_r]
    exact mul_pos (mul_pos (mul_pos hN_pos (mul_pos (mul_pos (by norm_num) hN_pos)
      (mul_pos (pow_pos h4BL2_pos M₀) (Real.exp_pos _)))) (pow_pos h4BL2_pos M₀)) (Real.exp_pos _)
  have hlog4_ge1 : (1 : ℝ) ≤ Real.log (4 * (B : ℝ) * L₀ + 4) := by
    have hBL_nn : (0 : ℝ) ≤ (B : ℝ) * L₀ := mul_nonneg (Nat.cast_nonneg B) hL₀_pos.le
    have hl := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ 4 * (B : ℝ) * L₀ + 4 by linarith only [hBL_nn])
    have hl4 : (1 : ℝ) < Real.log (4 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_gt_d9]
    linarith only [hl, hl4]
  have hlog4_nn : 0 ≤ Real.log (4 * (B : ℝ) * L₀ + 4) := by linarith only [hlog4_ge1]
  -- 1) log(H_conj) 상계
  have hlog_Hconj : Real.log H_conj ≤ 2 * (n : ℝ) * Real.log (2 * L₀ + 2) + 2 +
      2 * (M₀ : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) + 3 * (h : ℝ) * (n : ℝ) * L₀ := by
    have hHconj_eq : H_conj = 4 * N_r ^ 2 * (4 * (B : ℝ) * L₀ + 2) ^ (2 * M₀) *
        Real.exp (3 * (h : ℝ) * (n : ℝ) * L₀) := by
      dsimp only [H_conj, H₀_r, A_r]
      rw [show (4 * (B : ℝ) * L₀ + 2) ^ (2 * M₀) = (4 * (B : ℝ) * L₀ + 2) ^ M₀ * (4 * (B : ℝ) * L₀ + 2) ^ M₀ by
        rw [two_mul, pow_add]]
      have hexp : Real.exp (2 * (h : ℝ) * (n : ℝ) * L₀) *
          Real.exp ((h : ℝ) * (n : ℝ) * L₀) = Real.exp (3 * (h : ℝ) * (n : ℝ) * L₀) := by
        rw [← Real.exp_add]; congr 1; ring
      calc N_r * (4 * N_r * ((4 * (B : ℝ) * L₀ + 2) ^ M₀ * Real.exp (2 * (h : ℝ) * (n : ℝ) * L₀))) *
            (4 * (B : ℝ) * L₀ + 2) ^ M₀ * Real.exp ((h : ℝ) * (n : ℝ) * L₀)
          = 4 * N_r ^ 2 * ((4 * (B : ℝ) * L₀ + 2) ^ M₀ * (4 * (B : ℝ) * L₀ + 2) ^ M₀) *
            (Real.exp (2 * (h : ℝ) * (n : ℝ) * L₀) * Real.exp ((h : ℝ) * (n : ℝ) * L₀)) := by ring
        _ = _ := by rw [hexp]
    have h4N2_pos : (0 : ℝ) < 4 * N_r ^ 2 := mul_pos (by norm_num) (pow_pos hN_pos 2)
    have hpowBL_pos : (0 : ℝ) < (4 * (B : ℝ) * L₀ + 2) ^ (2 * M₀) := pow_pos h4BL2_pos (2 * M₀)
    rw [hHconj_eq, Real.log_mul (mul_pos h4N2_pos hpowBL_pos).ne' (Real.exp_pos _).ne',
        Real.log_mul h4N2_pos.ne' hpowBL_pos.ne',
        Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (pow_pos hN_pos 2).ne',
        Real.log_pow, Real.log_pow, Real.log_exp]
    have hl4 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
    have hlB : Real.log (4 * (B : ℝ) * L₀ + 2) ≤ Real.log (4 * (B : ℝ) * L₀ + 4) :=
      Real.log_le_log h4BL2_pos (by linarith)
    have hM0_mul : (2 : ℝ) * (M₀ : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 2) ≤
        2 * (M₀ : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) :=
      mul_le_mul_of_nonneg_left hlB (by positivity)
    push_cast
    linarith only [hl4, hlogN_le, hM0_mul]
  -- 2) 2^n * log(H_conj) ≤ (1 / 2) * S
  have h2n_Hconj_le_halfS : (2 : ℝ) ^ n * Real.log H_conj ≤ (1 / 2 : ℝ) * (S : ℝ) := by
    have hlog2L_le_4BL : Real.log (2 * L₀ + 2) ≤ Real.log (4 * (B : ℝ) * L₀ + 4) := by
      apply Real.log_le_log (by linarith only [hL₀_pos])
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith only [hB1, hL₀_ge1]
    have ht1 : (2 : ℝ) ^ n * (3 * (h : ℝ) * (n : ℝ) * L₀) ≤ (3 / 32 : ℝ) * ((h : ℝ) * (Δ : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hΔ_ge (by positivity : 0 ≤ (h : ℝ))
      linarith only [h1]
    have ht2 : (2 : ℝ) ^ n * (2 * (M₀ : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4)) ≤ (1 / 8 : ℝ) * ((h : ℝ) * (Δ : ℝ)) := by
      have hM0_r : (M₀ : ℝ) = (J : ℝ) * (Δ : ℝ) := by rw [hM₀_eq]; push_cast; ring
      have h1 := mul_le_mul_of_nonneg_right hh_ge (by positivity : 0 ≤ (Δ : ℝ))
      rw [hM0_r]; linarith only [h1]
    have ht3 : (2 : ℝ) ^ n * (2 * (n : ℝ) * Real.log (2 * L₀ + 2) + 2) ≤ (1 / 8 : ℝ) * ((h : ℝ) * (Δ : ℝ)) := by
      have h1 : (2 : ℝ) * (n : ℝ) * Real.log (2 * L₀ + 2) ≤ 2 * ((n : ℝ) * L₀) * Real.log (4 * (B : ℝ) * L₀ + 4) := by
        have ha : (n : ℝ) * Real.log (2 * L₀ + 2) ≤ (n : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) :=
          mul_le_mul_of_nonneg_left hlog2L_le_4BL (by linarith only [hn_r_ge2])
        have hb : (n : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) ≤ ((n : ℝ) * L₀) * Real.log (4 * (B : ℝ) * L₀ + 4) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hn_r_ge2, hL₀_ge1]) hlog4_nn
        linarith only [ha, hb]
      have h2 : (2 : ℝ) * (n : ℝ) * Real.log (2 * L₀ + 2) + 2 ≤
          2 * ((n : ℝ) * L₀) * ((J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4)) + 2 := by
        have ha : Real.log (4 * (B : ℝ) * L₀ + 4) ≤ (J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) := by
          nlinarith only [hJ_ge2, hlog4_nn]
        have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * ((n : ℝ) * L₀))
        linarith only [h1, hb]
      have h3 : (2 : ℝ) ^ n * (2 * ((n : ℝ) * L₀) * ((J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4))) ≤
          (1 / 16 : ℝ) * ((h : ℝ) * (Δ : ℝ)) := by
        have hm := mul_le_mul hh_ge hΔ_ge (by positivity) (by positivity)
        have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hmul_pos : 0 ≤ (2 : ℝ) ^ n * (2 * ((n : ℝ) * L₀) * ((J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4))) := by
          positivity
        have hstep : (2 : ℝ) ^ n * (2 * ((n : ℝ) * L₀) * ((J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4))) ≤
            (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 * ((n : ℝ) * L₀) * ((J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4)))) := by
          nlinarith only [h2n_ge1, hmul_pos]
        have hhm_rew : (16 * (2 : ℝ) ^ n * (J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4)) *
            (32 * (2 : ℝ) ^ n * (n : ℝ) * L₀) =
            256 * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 * ((n : ℝ) * L₀) * ((J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4))))) := by
          ring
        have hhΔ_nn : (0 : ℝ) ≤ (h : ℝ) * (Δ : ℝ) := mul_nonneg (by linarith only [hh_ge1]) (by linarith only [hΔ_ge1])
        linarith only [hm, hstep, hhm_rew, hhΔ_nn]
      have h4 : (2 : ℝ) ^ n * 2 ≤ (1 / 16 : ℝ) * ((h : ℝ) * (Δ : ℝ)) := by
        have hnL : (1 : ℝ) ≤ (n : ℝ) * L₀ := by nlinarith only [hn_r_ge2, hL₀_ge1]
        have hΔ32 : 32 * (2 : ℝ) ^ n ≤ (Δ : ℝ) := by
          have := mul_le_mul_of_nonneg_left hnL (by positivity : 0 ≤ 32 * (2 : ℝ) ^ n)
          linarith only [hΔ_ge, this]
        have hhΔ : 32 * (2 : ℝ) ^ n ≤ (h : ℝ) * (Δ : ℝ) := by
          have := mul_le_mul_of_nonneg_right hh_ge1 (by positivity : 0 ≤ (Δ : ℝ))
          linarith only [hΔ32, this]
        linarith only [hhΔ]
      have hstep2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      have hdist : (2 : ℝ) ^ n * (2 * ((n : ℝ) * L₀) * ((J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4)) + 2) =
          (2 : ℝ) ^ n * (2 * ((n : ℝ) * L₀) * ((J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4))) + (2 : ℝ) ^ n * 2 := by ring
      linarith only [hstep2, hdist, h3, h4]
    have hmul := mul_le_mul_of_nonneg_left hlog_Hconj (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
    have hdist : (2 : ℝ) ^ n * (2 * (n : ℝ) * Real.log (2 * L₀ + 2) + 2 +
        2 * (M₀ : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) + 3 * (h : ℝ) * (n : ℝ) * L₀) =
        (2 : ℝ) ^ n * (2 * (n : ℝ) * Real.log (2 * L₀ + 2) + 2) +
        (2 : ℝ) ^ n * (2 * (M₀ : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4)) +
        (2 : ℝ) ^ n * (3 * (h : ℝ) * (n : ℝ) * L₀) := by ring
    have hhΔ_nn : (0 : ℝ) ≤ (h : ℝ) * (Δ : ℝ) := mul_nonneg (by linarith only [hh_ge1]) (by linarith only [hΔ_ge1])
    rw [hS_eq]; linarith only [hmul, hdist, ht1, ht2, ht3, hhΔ_nn]
  have hHconj_pow : H_conj * H_conj ^ (2 ^ n - 1) = H_conj ^ (2 ^ n) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow n 2 (by norm_num))]
  -- 3) hmain_neg
  have hmain_neg : ((6 * (h : ℝ) / (S : ℝ)) ^ S * M_S) * H_conj ^ (2 ^ n - 1) < 1 / 3 := by
    have hM_S_eq : M_S = H_conj * (2 * (n : ℝ) * L₀) ^ S *
        Real.exp ((h : ℝ) * (n : ℝ) * L₀ + 2 * (h : ℝ)) := by
      dsimp only [M_S, H_conj]
      have hexp : Real.exp ((h : ℝ) * (n : ℝ) * L₀) *
          Real.exp ((h : ℝ) * (n : ℝ) * L₀ + 2 * (h : ℝ)) =
          Real.exp (2 * (h : ℝ) * ((n : ℝ) * L₀ + 1)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ * (2 * (n : ℝ) * L₀) ^ S *
            Real.exp (2 * (h : ℝ) * ((n : ℝ) * L₀ + 1))
          = N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ * (2 * (n : ℝ) * L₀) ^ S *
            (Real.exp ((h : ℝ) * (n : ℝ) * L₀) *
             Real.exp ((h : ℝ) * (n : ℝ) * L₀ + 2 * (h : ℝ))) := by rw [hexp]
        _ = _ := by ring
    have hfac_ratio : (6 * (h : ℝ) / (S : ℝ)) * (2 * (n : ℝ) * L₀) ≤ Real.exp (-1) := by
      have h1 : (6 * (h : ℝ) / (S : ℝ)) * (2 * (n : ℝ) * L₀) =
          12 * (n : ℝ) * L₀ / (Δ : ℝ) := by
        rw [hS_eq];         have hh_ne : (h : ℝ) ≠ 0 := by linarith only [hh_ge1]
        have hΔ_ne : (Δ : ℝ) ≠ 0 := by linarith only [hΔ_ge1]
        field_simp [hh_ne, hΔ_ne]; ring
      rw [h1, div_le_iff₀ (by linarith only [hΔ_ge1])]
      have hΔ_big : 128 * (n : ℝ) * L₀ ≤ (Δ : ℝ) := by nlinarith only [hΔ_ge, h2n_ge4, hn_r_ge2, hL₀_ge1]
      have hexp1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9])
      nlinarith only [hΔ_big, hexp1, hn_r_ge2, hL₀_ge1]
    have hmain_exp : ((6 * (h : ℝ) / (S : ℝ)) ^ S * M_S) * H_conj ^ (2 ^ n - 1) ≤
        Real.exp (-(S : ℝ) + (2 : ℝ) ^ n * Real.log H_conj + ((h : ℝ) * (n : ℝ) * L₀ + 2 * (h : ℝ))) := by
      rw [hM_S_eq]
      have hrew : ((6 * (h : ℝ) / (S : ℝ)) ^ S *
            (H_conj * (2 * (n : ℝ) * L₀) ^ S *
              Real.exp ((h : ℝ) * (n : ℝ) * L₀ + 2 * (h : ℝ)))) *
            H_conj ^ (2 ^ n - 1) =
          ((6 * (h : ℝ) / (S : ℝ)) * (2 * (n : ℝ) * L₀)) ^ S *
            H_conj ^ (2 ^ n) * Real.exp ((h : ℝ) * (n : ℝ) * L₀ + 2 * (h : ℝ)) := by
        rw [← hHconj_pow, mul_pow (6 * (h : ℝ) / (S : ℝ)) (2 * (n : ℝ) * L₀) S]; ring
      rw [hrew]
      have hp1 : ((6 * (h : ℝ) / (S : ℝ)) * (2 * (n : ℝ) * L₀)) ^ S ≤ Real.exp (-(S : ℝ)) := by
        calc _ ≤ (Real.exp (-1)) ^ S := pow_le_pow_left₀ (by positivity) hfac_ratio S
          _ = Real.exp (-(S : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hp2 : H_conj ^ (2 ^ n) = Real.exp ((2 : ℝ) ^ n * Real.log H_conj) := by
        rw [show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by push_cast; rfl, Real.exp_nat_mul, Real.exp_log hH_pos]
      rw [hp2]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp1 (Real.exp_pos ((2 : ℝ) ^ n * Real.log H_conj)).le)
        (Real.exp_pos ((h : ℝ) * (n : ℝ) * L₀ + 2 * (h : ℝ))).le
      rw [← Real.exp_add, ← Real.exp_add] at hmul
      exact hmul
    have hΔ_big128 : 128 * (n : ℝ) * L₀ ≤ (Δ : ℝ) := by
      have hnL_nn : (0 : ℝ) ≤ (n : ℝ) * L₀ := mul_nonneg (by linarith only [hn_r_ge2]) hL₀_pos.le
      have h1 : 128 * ((n : ℝ) * L₀) ≤ 32 * (2 : ℝ) ^ n * ((n : ℝ) * L₀) := by nlinarith only [h2n_ge4, hnL_nn]
      linarith only [h1, hΔ_ge]
    have htail : (h : ℝ) * (n : ℝ) * L₀ + 2 * (h : ℝ) ≤ (1 / 4 : ℝ) * (S : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hΔ_big128 (by linarith only [hh_ge1])
      have hnL_ge2 : (2 : ℝ) ≤ (n : ℝ) * L₀ := by nlinarith only [hn_r_ge2, hL₀_ge1]
      have h2h : 2 * (h : ℝ) ≤ (h : ℝ) * ((n : ℝ) * L₀) := by nlinarith only [hh_ge1, hnL_ge2]
      rw [hS_eq]; linarith only [h1, h2h]
    have hS_ge10 : (10 : ℝ) ≤ (S : ℝ) := by
      have hnL_ge2 : (2 : ℝ) ≤ (n : ℝ) * L₀ := by nlinarith only [hn_r_ge2, hL₀_ge1]
      have hΔ_256 : (256 : ℝ) ≤ (Δ : ℝ) := by linarith only [hΔ_big128, hnL_ge2]
      rw [hS_eq]; nlinarith only [hh_ge1, hΔ_256]
    have harg : -(S : ℝ) + (2 : ℝ) ^ n * Real.log H_conj + ((h : ℝ) * (n : ℝ) * L₀ + 2 * (h : ℝ)) ≤ -2 := by
      linarith only [h2n_Hconj_le_halfS, htail, hS_ge10]
    have h1 : Real.exp (-2 : ℝ) < 1 / 3 := by
      rw [Real.exp_neg]
      have he2 : (3 : ℝ) < Real.exp (2 : ℝ) := by
        have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith only [h]
      simpa [one_div] using inv_strictAnti₀ (by norm_num) he2
    exact lt_of_le_of_lt (le_trans hmain_exp (Real.exp_le_exp.mpr harg)) h1
  -- 4) U ≥ 2 * S * log(4h + 4) + 10
  have hU_ge_S_log : (2 : ℝ) * (S : ℝ) * Real.log (4 * (h : ℝ) + 4) + 10 ≤ U := by
    have hh_ub : (h : ℝ) ≤ 18 * (2 : ℝ) ^ n * (38 * (n : ℝ) ^ 2 * W) * (20 * (n : ℝ) ^ 2 * W) := by
      have hm := mul_le_mul hJ_le hlog4BL₀ hlog4_nn (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 18 * (2 : ℝ) ^ n)
      linarith only [hh_le, hm2]
    have hS_ub : (S : ℝ) ≤ (2 : ℝ) ^ (2 * n * n + 16 * n + 20) * (n : ℝ) ^ (4 * n + 5) * Ω * W ^ (n + 4) := by
      have h1 := mul_le_mul hh_ub hΔ_le (by positivity) (by positivity)
      have hcoeff : (18 * 38 * 20 * 34 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
      have hpos : 0 ≤ (2 : ℝ) ^ (2 * n * n + 16 * n) * (n : ℝ) ^ (4 * n + 5) * Ω * W ^ (n + 4) := by positivity
      have heq1 : (18 * (2 : ℝ) ^ n * (38 * (n : ℝ) ^ 2 * W) * (20 * (n : ℝ) ^ 2 * W)) *
          (34 * (2 : ℝ) ^ n * (n : ℝ) * L₀) =
          (18 * 38 * 20 * 34 : ℝ) * ((2 : ℝ) ^ (2 * n * n + 16 * n) * (n : ℝ) ^ (4 * n + 5) * Ω * W ^ (n + 4)) := by
        rw [hL₀_eq]
        have hp2 : (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n * n + 14 * n) = (2 : ℝ) ^ (2 * n * n + 16 * n) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        have hpn : (n : ℝ) ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) * (n : ℝ) ^ (4 * n) = (n : ℝ) ^ (4 * n + 5) := by
          have : (n : ℝ) ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) ^ 5 := by ring
          rw [this, ← pow_add]; congr 1; ring
        have hpW : W * W * W ^ (n + 2) = W ^ (n + 4) := by
          have : W * W = W ^ 2 := by ring
          rw [this, ← pow_add]; congr 1; ring
        calc _ = (18 * 38 * 20 * 34 : ℝ) *
                 (((2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n * n + 14 * n)) *
                  ((n : ℝ) ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) * (n : ℝ) ^ (4 * n)) *
                  Ω * (W * W * W ^ (n + 2))) := by ring
          _ = _ := by rw [hp2, hpn, hpW]
      have heq2 : (2 : ℝ) ^ (2 * n * n + 16 * n + 20) * (n : ℝ) ^ (4 * n + 5) * Ω * W ^ (n + 4) =
          (2 : ℝ) ^ (20 : ℕ) * ((2 : ℝ) ^ (2 * n * n + 16 * n) * (n : ℝ) ^ (4 * n + 5) * Ω * W ^ (n + 4)) := by
        rw [pow_add]; ring
      rw [hS_eq]; nlinarith only [h1, hcoeff, hpos, heq1, heq2]
    have hlog4h : Real.log (4 * (h : ℝ) + 4) ≤ 10 * (n : ℝ) ^ 2 * W := by
      have hh4_ub : 4 * (h : ℝ) + 4 ≤ (2 : ℝ) ^ (n + 17) * (n : ℝ) ^ 4 * W ^ 2 := by
        have hcoeff : (4 * (18 * 38 * 20) + 4 : ℝ) ≤ (2 : ℝ) ^ (17 : ℕ) := by norm_num
        have hbase_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) ^ 4 * W ^ 2 := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hn_r_ge2])
          have h3 : (1 : ℝ) ≤ W ^ 2 := one_le_pow₀ (by linarith only [hW_ge4])
          have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) ^ 4 := by nlinarith only [h1, h2]
          nlinarith only [h12, h3]
        have heq1 : 4 * (18 * (2 : ℝ) ^ n * (38 * (n : ℝ) ^ 2 * W) * (20 * (n : ℝ) ^ 2 * W)) =
            (4 * (18 * 38 * 20) : ℝ) * ((2 : ℝ) ^ n * (n : ℝ) ^ 4 * W ^ 2) := by ring
        have heq2 : (2 : ℝ) ^ (n + 17) * (n : ℝ) ^ 4 * W ^ 2 =
            (2 : ℝ) ^ (17 : ℕ) * ((2 : ℝ) ^ n * (n : ℝ) ^ 4 * W ^ 2) := by rw [pow_add]; ring
        nlinarith only [hh_ub, hcoeff, hbase_ge1, heq1, heq2]
      have h2n17_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 17) := pow_pos (by norm_num) _
      have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos (by linarith only [hn_r_ge2]) 4
      have hW2_pos : (0 : ℝ) < W ^ 2 := pow_pos hW_pos 2
      have hl := Real.log_le_log (by linarith only [hh_ge1]) hh4_ub
      rw [Real.log_mul (mul_pos h2n17_pos hn4_pos).ne' hW2_pos.ne',
          Real.log_mul h2n17_pos.ne' hn4_pos.ne',
          Real.log_pow, Real.log_pow, Real.log_pow] at hl
      have hl2 : Real.log (2 : ℝ) ≤ 1 := by linarith only [Real.log_two_lt_d9]
      have hln : Real.log (n : ℝ) ≤ (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by linarith only [hn_r_ge2] : (0 : ℝ) < (n : ℝ)); linarith only [this]
      have hlW : Real.log W ≤ W := by
        have := Real.log_le_sub_one_of_pos hW_pos; linarith only [this]
      have ht1 : ((n + 17 : ℕ) : ℝ) * Real.log 2 ≤ (n : ℝ) + 17 := by
        have := mul_le_mul_of_nonneg_left hl2 (by positivity : (0 : ℝ) ≤ ((n + 17 : ℕ) : ℝ))
        push_cast at this ⊢; linarith only [this]
      push_cast at hl ht1
      have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r_ge2]
      have hn2W : (16 : ℝ) ≤ (n : ℝ) ^ 2 * W := by nlinarith only [hn2, hW_ge4]
      have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 * W := by
        have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r_ge2]
        nlinarith only [h1, hW_ge4]
      have hW_le : W ≤ (n : ℝ) ^ 2 * W := by nlinarith only [hn2, hW_pos]
      linarith only [hl, ht1, hln, hlW, hn2W, hn_le, hW_le]
    have hmul := mul_le_mul hS_ub hlog4h (Real.log_nonneg (by linarith only [hh_ge1])) (by positivity)
    have h2S : 2 * (S : ℝ) * Real.log (4 * (h : ℝ) + 4) ≤
        (2 : ℝ) ^ (2 * n * n + 16 * n + 25) * (n : ℝ) ^ (4 * n + 7) * Ω * W ^ (n + 5) := by
      have h20_le : (20 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have hpos : 0 ≤ (2 : ℝ) ^ (2 * n * n + 16 * n + 20) * (n : ℝ) ^ (4 * n + 7) * Ω * W ^ (n + 5) := by positivity
      have heq1 : 2 * ((2 : ℝ) ^ (2 * n * n + 16 * n + 20) * (n : ℝ) ^ (4 * n + 5) * Ω * W ^ (n + 4) *
          (10 * (n : ℝ) ^ 2 * W)) =
          20 * ((2 : ℝ) ^ (2 * n * n + 16 * n + 20) * (n : ℝ) ^ (4 * n + 7) * Ω * W ^ (n + 5)) := by
        have h1 : (n : ℝ) ^ (4 * n + 5) * (n : ℝ) ^ 2 = (n : ℝ) ^ (4 * n + 7) := by rw [← pow_add]
        have h2 : W ^ (n + 4) * W = W ^ (n + 5) := by rw [← pow_succ]
        calc _ = 20 * ((2 : ℝ) ^ (2 * n * n + 16 * n + 20) * ((n : ℝ) ^ (4 * n + 5) * (n : ℝ) ^ 2) * Ω * (W ^ (n + 4) * W)) := by ring
          _ = _ := by rw [h1, h2]
      have heq2 : (2 : ℝ) ^ (2 * n * n + 16 * n + 25) * (n : ℝ) ^ (4 * n + 7) * Ω * W ^ (n + 5) =
          (2 : ℝ) ^ (5 : ℕ) * ((2 : ℝ) ^ (2 * n * n + 16 * n + 20) * (n : ℝ) ^ (4 * n + 7) * Ω * W ^ (n + 5)) := by
        rw [show 2 * n * n + 16 * n + 25 = 5 + (2 * n * n + 16 * n + 20) by omega, pow_add]; ring
      nlinarith only [hmul, h20_le, hpos, heq1, heq2]
    have hU_big : (2 : ℝ) ^ (2 * n * n + 16 * n + 25) * (n : ℝ) ^ (4 * n + 7) * Ω * W ^ (n + 5) + 10 ≤ U := by
      have he1 : 2 * n * n + 16 * n + 25 + 3 ≤ 2 * n * n + 30 * n := by omega
      have hp2 : (2 : ℝ) ^ (2 * n * n + 16 * n + 25) * 8 ≤ (2 : ℝ) ^ (2 * n * n + 30 * n) := by
        calc (2 : ℝ) ^ (2 * n * n + 16 * n + 25) * 8
            = (2 : ℝ) ^ (2 * n * n + 16 * n + 25) * (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ = (2 : ℝ) ^ (2 * n * n + 16 * n + 25 + 3) := (pow_add 2 _ 3).symm
          _ ≤ (2 : ℝ) ^ (2 * n * n + 30 * n) := pow_le_pow_right₀ (by norm_num) he1
      have hpn : (n : ℝ) ^ (4 * n + 7) ≤ (n : ℝ) ^ (4 * n + 8) :=
        pow_le_pow_right₀ (by linarith only [hn_r_ge2]) (by omega)
      have h8X : 8 * ((2 : ℝ) ^ (2 * n * n + 16 * n + 25) * (n : ℝ) ^ (4 * n + 7) * Ω * W ^ (n + 5)) ≤ U := by
        have h1 := mul_le_mul hp2 hpn (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Ω * W ^ (n + 5))
        rw [hU_eq]
        nlinarith only [h2]
      have hX_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n * n + 16 * n + 25) * (n : ℝ) ^ (4 * n + 7) * Ω * W ^ (n + 5) := by
        have h1 : (1 : ℝ) ≤ Ω * (2 : ℝ) ^ n := by
          have := mul_le_mul_of_nonneg_right hΩ_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
          rw [← mul_pow] at this; norm_num at this; exact this
        have hpow_split : (2 : ℝ) ^ (2 * n * n + 16 * n + 25) = (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n * n + 15 * n + 25) := by
          rw [← pow_add]; congr 1; ring
        have hp_big : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n * n + 15 * n + 25) :=
          le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℕ)) (pow_le_pow_right₀ (by norm_num) (by omega))
        have hpn1 : (1 : ℝ) ≤ (n : ℝ) ^ (4 * n + 7) := one_le_pow₀ (by linarith only [hn_r_ge2])
        have hpW1 : (1 : ℝ) ≤ W ^ (n + 5) := one_le_pow₀ (by linarith only [hW_ge4])
        have ha : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n * n + 15 * n + 25) * (n : ℝ) ^ (4 * n + 7) := by nlinarith only [hp_big, hpn1]
        have hb : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n * n + 15 * n + 25) * (n : ℝ) ^ (4 * n + 7) * W ^ (n + 5) := by nlinarith only [ha, hpW1]
        have hc := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ) ^ (2 * n * n + 15 * n + 25) * (n : ℝ) ^ (4 * n + 7) * W ^ (n + 5))
        rw [hpow_split]; linarith only [hb, hc]
      linarith only [h8X, hX_ge2]
    linarith only [h2S, hU_big]
  -- 5) hU_large
  refine ⟨hmain_neg, ?_⟩
  have hlog4h_ge1 : (1 : ℝ) ≤ Real.log (4 * (h : ℝ) + 4) := by
    have hl := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ 4 * (h : ℝ) + 4 by linarith only [hh_ge1])
    have hl4 : (1 : ℝ) < Real.log (4 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_gt_d9]
    linarith only [hl, hl4]
  have h4hL_le_S : 4 * (h : ℝ) * L₀ ≤ (S : ℝ) := by
    have hnL_nn : (0 : ℝ) ≤ (n : ℝ) * L₀ := mul_nonneg (by linarith only [hn_r_ge2]) hL₀_pos.le
    have h1 : 4 * L₀ ≤ (Δ : ℝ) := by
      have ha : 4 * L₀ ≤ 128 * ((n : ℝ) * L₀) := by nlinarith only [hn_r_ge2, hL₀_ge1]
      have hb : 128 * ((n : ℝ) * L₀) ≤ 32 * (2 : ℝ) ^ n * ((n : ℝ) * L₀) := by nlinarith only [h2n_ge4, hnL_nn]
      linarith only [ha, hb, hΔ_ge]
    rw [hS_eq]; nlinarith only [h1, hh_ge1]
  constructor
  · rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos U), mul_one]
    have hS_le_U : (S : ℝ) ≤ U := by nlinarith only [hU_ge_S_log, hlog4h_ge1, hS_r_pos]
    have h2 := Real.add_one_le_exp U
    linarith only [h4hL_le_S, hS_le_U, h2]
  · have hE_eq : E_err = 8 * (h : ℝ) * L₀ * H_conj * (2 * (n : ℝ) * L₀) ^ Δ *
        Real.exp ((h : ℝ) * (n : ℝ) * L₀) := by
      dsimp only [E_err, H_conj]
      have hexp : Real.exp ((h : ℝ) * (n : ℝ) * L₀) *
          Real.exp ((h : ℝ) * (n : ℝ) * L₀) =
          Real.exp (2 * (h : ℝ) * (n : ℝ) * L₀) := by
        rw [← Real.exp_add]; congr 1; ring
      calc 8 * (h : ℝ) * L₀ * N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
            (2 * (n : ℝ) * L₀) ^ Δ * Real.exp (2 * (h : ℝ) * (n : ℝ) * L₀)
          = 8 * (h : ℝ) * L₀ * (N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀) *
            (2 * (n : ℝ) * L₀) ^ Δ *
            (Real.exp ((h : ℝ) * (n : ℝ) * L₀) *
             Real.exp ((h : ℝ) * (n : ℝ) * L₀)) := by rw [hexp]; ring
        _ = _ := by ring
    have hbig_le : ((1 + (4 * (h : ℝ)) ^ (S + 2)) * E_err) * H_conj ^ (2 ^ n - 1) ≤
        Real.exp (2 * (S : ℝ) * Real.log (4 * (h : ℝ) + 4) + 8) := by
      have hf1_pos : (0 : ℝ) < 1 + (4 * (h : ℝ)) ^ (S + 2) := by
        have : (0 : ℝ) ≤ (4 * (h : ℝ)) ^ (S + 2) := pow_nonneg (by linarith only [hh_ge1]) _
        linarith only [this]
      have hf2_pos : (0 : ℝ) < 8 * (h : ℝ) * L₀ := mul_pos (mul_pos (by norm_num) (by linarith only [hh_ge1])) hL₀_pos
      have hf3_pos : (0 : ℝ) < (2 * (n : ℝ) * L₀) ^ Δ :=
        pow_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hn_r_ge2])) hL₀_pos) Δ
      have hf4_pos : (0 : ℝ) < Real.exp ((h : ℝ) * (n : ℝ) * L₀) := Real.exp_pos _
      have hf5_pos : (0 : ℝ) < H_conj ^ (2 ^ n) := pow_pos hH_pos _
      have hrew : ((1 + (4 * (h : ℝ)) ^ (S + 2)) * E_err) * H_conj ^ (2 ^ n - 1) =
          (1 + (4 * (h : ℝ)) ^ (S + 2)) * (8 * (h : ℝ) * L₀) *
            (2 * (n : ℝ) * L₀) ^ Δ * Real.exp ((h : ℝ) * (n : ℝ) * L₀) * H_conj ^ (2 ^ n) := by
        rw [hE_eq]
        calc _ = (1 + (4 * (h : ℝ)) ^ (S + 2)) * (8 * (h : ℝ) * L₀) * (2 * (n : ℝ) * L₀) ^ Δ *
                 Real.exp ((h : ℝ) * (n : ℝ) * L₀) * (H_conj * H_conj ^ (2 ^ n - 1)) := by ring
          _ = _ := by rw [hHconj_pow]
      have hpos_lhs : 0 < ((1 + (4 * (h : ℝ)) ^ (S + 2)) * E_err) * H_conj ^ (2 ^ n - 1) := by
        rw [hrew]; exact mul_pos (mul_pos (mul_pos (mul_pos hf1_pos hf2_pos) hf3_pos) hf4_pos) hf5_pos
      rw [← Real.log_le_iff_le_exp hpos_lhs, hrew,
          Real.log_mul (mul_pos (mul_pos (mul_pos hf1_pos hf2_pos) hf3_pos) hf4_pos).ne' hf5_pos.ne',
          Real.log_mul (mul_pos (mul_pos hf1_pos hf2_pos) hf3_pos).ne' hf4_pos.ne',
          Real.log_mul (mul_pos hf1_pos hf2_pos).ne' hf3_pos.ne',
          Real.log_mul hf1_pos.ne' hf2_pos.ne',
          Real.log_pow, Real.log_exp, Real.log_pow]
      have ht1 : Real.log (1 + (4 * (h : ℝ)) ^ (S + 2)) ≤ 1 + ((S + 2 : ℕ) : ℝ) * Real.log (4 * (h : ℝ) + 4) := by
        have h1 : 1 + (4 * (h : ℝ)) ^ (S + 2) ≤ 2 * (4 * (h : ℝ) + 4) ^ (S + 2) := by
          have hge1 : (1 : ℝ) ≤ (4 * (h : ℝ) + 4) ^ (S + 2) := one_le_pow₀ (by linarith only [hh_ge1])
          have hmono : (4 * (h : ℝ)) ^ (S + 2) ≤ (4 * (h : ℝ) + 4) ^ (S + 2) :=
            pow_le_pow_left₀ (by linarith only [hh_ge1]) (by linarith) _
          linarith only [hge1, hmono]
        have hl := Real.log_le_log hf1_pos h1
        rw [Real.log_mul (by norm_num) (pow_pos (by linarith only [hh_ge1]) _).ne', Real.log_pow] at hl
        linarith only [hl, Real.log_two_lt_d9]
      have ht2 : Real.log (8 * (h : ℝ) * L₀) ≤ 2 + (1 / 8 : ℝ) * (S : ℝ) := by
        have h6 : Real.log (8 * (h : ℝ) * L₀) ≤ 3 + Real.log ((S : ℝ) / 8) := by
          have hl := Real.log_le_log hf2_pos (show 8 * (h : ℝ) * L₀ ≤ 16 * ((S : ℝ) / 8) by linarith only [h4hL_le_S])
          rw [Real.log_mul (by norm_num) (show (S : ℝ) / 8 ≠ 0 by linarith only [hS_r_pos])] at hl
          have hl16 : Real.log (16 : ℝ) ≤ 3 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
          linarith only [hl, hl16]
        have h7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (S : ℝ) / 8 by linarith only [hS_r_pos])
        linarith only [h6, h7]
      have ht3 : (Δ : ℝ) * Real.log (2 * (n : ℝ) * L₀) ≤ (1 / 8 : ℝ) * (S : ℝ) := by
        have hlog_2nL : Real.log (2 * (n : ℝ) * L₀) ≤ (h : ℝ) / 8 := by
          have h1 : Real.log (2 * (n : ℝ) * L₀) = Real.log (n : ℝ) + Real.log (2 * L₀) := by
            rw [show 2 * (n : ℝ) * L₀ = (n : ℝ) * (2 * L₀) by ring,
                Real.log_mul (by linarith only [hn_r_ge2]) (by linarith only [hL₀_pos])]
          have hln : Real.log (n : ℝ) ≤ (n : ℝ) := by
            have := Real.log_le_sub_one_of_pos (by linarith only [hn_r_ge2] : (0 : ℝ) < (n : ℝ)); linarith only [this]
          have hl2L : Real.log (2 * L₀) ≤ Real.log (2 * L₀ + 2) := Real.log_le_log (by linarith only [hL₀_pos]) (by linarith)
          have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
          have hh_big : 16 * (2 : ℝ) ^ n * (J : ℝ) ≤ (h : ℝ) := by
            have := mul_le_mul_of_nonneg_left hlog4_ge1 (by positivity : 0 ≤ 16 * (2 : ℝ) ^ n * (J : ℝ))
            linarith only [hh_ge, this]
          nlinarith only [h1, hln, hl2L, hJ_ge_log, hn_le_2n, hJ_ge2, hh_big, h2n_ge4]
        have := mul_le_mul_of_nonneg_left hlog_2nL (by linarith only [hΔ_ge1])
        rw [hS_eq]; linarith only [this]
      have hΔ_big128 : 128 * (n : ℝ) * L₀ ≤ (Δ : ℝ) := by
        have hnL_nn : (0 : ℝ) ≤ (n : ℝ) * L₀ := mul_nonneg (by linarith only [hn_r_ge2]) hL₀_pos.le
        have h1 : 128 * ((n : ℝ) * L₀) ≤ 32 * (2 : ℝ) ^ n * ((n : ℝ) * L₀) := by nlinarith only [h2n_ge4, hnL_nn]
        linarith only [h1, hΔ_ge]
      have ht4 : (h : ℝ) * (n : ℝ) * L₀ ≤ (1 / 16 : ℝ) * (S : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hΔ_big128 (by linarith only [hh_ge1])
        have hnn : (0 : ℝ) ≤ (h : ℝ) * (n : ℝ) * L₀ := by positivity
        rw [hS_eq]; linarith only [h1, hnn]
      have ht5 : ((2 ^ n : ℕ) : ℝ) * Real.log H_conj ≤ (1 / 2 : ℝ) * (S : ℝ) := by
        push_cast; exact h2n_Hconj_le_halfS
      have hS_ge20 : (20 : ℝ) ≤ (S : ℝ) := by
        have hnL_ge2 : (2 : ℝ) ≤ (n : ℝ) * L₀ := by nlinarith only [hn_r_ge2, hL₀_ge1]
        have hΔ_256 : (256 : ℝ) ≤ (Δ : ℝ) := by linarith only [hΔ_big128, hnL_ge2]
        rw [hS_eq]; nlinarith only [hh_ge1, hΔ_256]
      have h2log_le : 2 * Real.log (4 * (h : ℝ) + 4) ≤ (1 / 10 : ℝ) * (S : ℝ) * Real.log (4 * (h : ℝ) + 4) := by
        nlinarith only [hS_ge20, hlog4h_ge1]
      have hS_le_Slog : (13 / 16 : ℝ) * (S : ℝ) ≤ (9 / 10 : ℝ) * (S : ℝ) * Real.log (4 * (h : ℝ) + 4) := by
        nlinarith only [hlog4h_ge1, hS_r_pos]
      push_cast at ht1
      linarith only [ht1, ht2, ht3, ht4, ht5, h2log_le, hS_le_Slog]
    have hmul := mul_le_mul_of_nonneg_left hbig_le (Real.exp_pos (-U)).le
    rw [← Real.exp_add] at hmul
    have harg : -U + (2 * (S : ℝ) * Real.log (4 * (h : ℝ) + 4) + 8) ≤ -2 := by linarith only [hU_ge_S_log]
    have hexp_lt : Real.exp (-2 : ℝ) < 1 / 3 := by
      rw [Real.exp_neg]
      have he2 : (3 : ℝ) < Real.exp (2 : ℝ) := by
        have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith only [this]
      simpa [one_div] using inv_strictAnti₀ (by norm_num) he2
    rw [mul_assoc]
    exact lt_of_le_of_lt (le_trans hmul (Real.exp_le_exp.mpr harg)) hexp_lt

set_option maxHeartbeats 600000 in
/-- **보조정리 25B.2 (명시적 `BakerNLogParams` 생성기)**:
임의의 `d ≥ 1`, 소수 `q : Fin (d + 1) → ℕ`, `B ≥ 1`에 대해
`P.U = bakerNLogExpr q B`를 만족하는 유효한 `BakerNLogParams q B`가 존재한다! -/
private noncomputable def mkBakerNLogParams {d : ℕ} (hd : 1 ≤ d)
    {q : Fin (d + 1) → ℕ} (hprime : ∀ i, (q i).Prime) {B : ℕ} (hB : 1 ≤ B) :
    { P : BakerNLogParams q B // P.U = bakerNLogExpr q B } := by
  let n : ℕ := d + 1
  have hn_ge2 : 2 ≤ n := by dsimp [n]; omega
  have hn_r_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
  have hlogq_gt : ∀ i : Fin (d + 1), (1 / 2 : ℝ) < Real.log (q i : ℝ) := fun i => by
    have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hprime i).two_le
    have h := Real.log_le_log (by norm_num) h2
    linarith only [h, Real.log_two_gt_d9]
  have hlogq_pos : ∀ i : Fin (d + 1), 0 < Real.log (q i : ℝ) := fun i => by linarith only [hlogq_gt i]
  set Ω : ℝ := ∏ i : Fin (d + 1), Real.log (q i : ℝ)
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => hlogq_pos i
  have hΩ_ge : ((1 / 2 : ℝ) ^ n) ≤ Ω := by
    calc ((1 / 2 : ℝ) ^ n) = ∏ _i : Fin (d + 1), (1 / 2 : ℝ) := by simp [n]
      _ ≤ ∏ i : Fin (d + 1), Real.log (q i : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => (hlogq_gt i).le
  set W : ℝ := Real.log ((B : ℝ) + 2) + Real.log (Ω + 2) + 4
  have hlogB_nn : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith only [hB1])
  have hlogΩ_nn : 0 ≤ Real.log (Ω + 2) := Real.log_nonneg (by linarith only [hΩ_pos])
  have hW_ge4 : (4 : ℝ) ≤ W := by dsimp [W]; linarith only [hlogB_nn, hlogΩ_nn]
  have hW_pos : 0 < W := by linarith only [hW_ge4]
  set C_L : ℝ := (2 : ℝ) ^ (2 * n * n + 14 * n) * (n : ℝ) ^ (4 * n)
  set L₀ : ℝ := Ω * C_L * W ^ (n + 2)
  have hCL_ge : (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n * n + 13 * n) * (n : ℝ) ^ (4 * n) = C_L := by
    dsimp [C_L]; rw [← pow_add]; congr 2; ring
  have hL₀_ge_big : (2 : ℝ) ^ (2 * n * n + 13 * n) * (n : ℝ) ^ (4 * n) * W ^ (n + 2) ≤ L₀ := by
    have h1 : (1 : ℝ) ≤ Ω * (2 : ℝ) ^ n := by
      have := mul_le_mul_of_nonneg_right hΩ_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      rw [← mul_pow] at this; norm_num at this; exact this
    have h2 := mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ (2 : ℝ) ^ (2 * n * n + 13 * n) * (n : ℝ) ^ (4 * n) * W ^ (n + 2))
    dsimp only [L₀]; rw [← hCL_ge]; linarith only [h2]
  have hL₀_ge1 : (1 : ℝ) ≤ L₀ := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n * n + 13 * n) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (4 * n) := one_le_pow₀ (by linarith only [hn_r_ge2])
    have h3 : (1 : ℝ) ≤ W ^ (n + 2) := one_le_pow₀ (by linarith only [hW_ge4])
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n * n + 13 * n) * (n : ℝ) ^ (4 * n) := by nlinarith only [h1, h2]
    have h123 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n * n + 13 * n) * (n : ℝ) ^ (4 * n) * W ^ (n + 2) := by
      nlinarith only [h12, h3]
    linarith only [h123, hL₀_ge_big]
  have hL₀_pos : 0 < L₀ := by linarith only [hL₀_ge1]
  let L_vec : Fin (d + 1) → ℕ := fun i => Nat.floor (L₀ / Real.log (q i : ℝ))
  set J : ℕ := Nat.ceil (2 * Real.log (2 * L₀ + 2)) + 2
  set Δ : ℕ := Nat.ceil (32 * (2 : ℝ) ^ n * (n : ℝ) * L₀) + 1
  set M₀ : ℕ := J * Δ
  set h : ℕ := Nat.ceil (16 * (2 : ℝ) ^ n * (J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4)) + 1
  -- 기본 상계들: log(2*L₀ + 2) ≤ 18 * n^2 * W, J ≤ 38 * n^2 * W, log(4*B*L₀ + 4) ≤ 20 * n^2 * W!
  have hlog2L₀ : Real.log (2 * L₀ + 2) ≤ 18 * (n : ℝ) ^ 2 * W := by
    have h2L₀ : 2 * L₀ + 2 ≤ 4 * L₀ := by linarith only [hL₀_ge1]
    have hl1 := Real.log_le_log (by positivity) h2L₀
    have h4L₀ : Real.log (4 * L₀) = Real.log 4 + Real.log Ω +
        (2 * n * n + 14 * n : ℕ) * Real.log 2 + (4 * n : ℕ) * Real.log (n : ℝ) +
        ((n + 2 : ℕ) : ℝ) * Real.log W := by
      have h4L_pos : (0 : ℝ) < 4 * L₀ := mul_pos (by norm_num) hL₀_pos
      have hCL_pos : (0 : ℝ) < C_L := mul_pos (pow_pos (by norm_num) _) (pow_pos (by linarith only [hn_r_ge2]) _)
      have hWp_pos : (0 : ℝ) < W ^ (n + 2) := pow_pos hW_pos _
      dsimp only [L₀, C_L]
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (mul_pos (mul_pos hΩ_pos hCL_pos) hWp_pos).ne',
          Real.log_mul (mul_pos hΩ_pos hCL_pos).ne' hWp_pos.ne',
          Real.log_mul hΩ_pos.ne' hCL_pos.ne',
          Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' (pow_pos (by linarith only [hn_r_ge2]) _).ne',
          Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    have hl4 : Real.log (4 : ℝ) ≤ 2 := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
    have hlΩ : Real.log Ω ≤ Real.log (Ω + 2) := Real.log_le_log hΩ_pos (by linarith)
    have hln : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by linarith only [hn_r_ge2] : (0 : ℝ) < (n : ℝ))
      linarith only [this]
    have hlW : Real.log W ≤ W := by
      have := Real.log_le_sub_one_of_pos hW_pos
      linarith only [this]
    have hterm_2 : ((2 * n * n + 14 * n : ℕ) : ℝ) * Real.log 2 ≤ 9 * (n : ℝ) ^ 2 := by
      have h1 : ((2 * n * n + 14 * n : ℕ) : ℝ) ≤ 9 * (n : ℝ) ^ 2 := by
        push_cast; nlinarith only [hn_r_ge2]
      have h2 := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9])
        (by positivity : (0 : ℝ) ≤ ((2 * n * n + 14 * n : ℕ) : ℝ))
      linarith only [h1, h2]
    have hterm_n : ((4 * n : ℕ) : ℝ) * Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have h1 : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
      rw [h1]; nlinarith only [hln, hn_r_ge2]
    have hterm_W : ((n + 2 : ℕ) : ℝ) * Real.log W ≤ 2 * (n : ℝ) * W := by
      have h1 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
      rw [h1]; nlinarith only [hlW, hn_r_ge2, hW_pos]
    have hn2_ge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r_ge2]
    have hW_ge_Ω : Real.log (Ω + 2) ≤ W := by dsimp [W]; linarith only [hlogB_nn]
    have hnW_le : 2 * (n : ℝ) * W ≤ (n : ℝ) ^ 2 * W := by
      have h1 : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r_ge2]
      exact mul_le_mul_of_nonneg_right h1 hW_pos.le
    have hn2_W : (13 : ℝ) * (n : ℝ) ^ 2 ≤ (13 / 4 : ℝ) * ((n : ℝ) ^ 2 * W) := by
      have h1 : (n : ℝ) ^ 2 * 4 ≤ (n : ℝ) ^ 2 * W :=
        mul_le_mul_of_nonneg_left hW_ge4 (sq_nonneg (n : ℝ))
      linarith only [h1]
    have hW_le_n2W : W ≤ (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * W) := by
      have h1 := mul_le_mul_of_nonneg_right hn2_ge hW_pos.le
      linarith only [h1]
    have h2_le_n2W : (2 : ℝ) ≤ (1 / 8 : ℝ) * ((n : ℝ) ^ 2 * W) := by
      have h1 := mul_le_mul hn2_ge hW_ge4 (by norm_num) (by linarith only [hn2_ge])
      linarith only [h1]
    linarith only [hl1, h4L₀, hl4, hlΩ, hterm_2, hterm_n, hterm_W, hW_ge_Ω, hnW_le, hn2_W, hW_le_n2W, h2_le_n2W]
  have hJ_le : (J : ℝ) ≤ 38 * (n : ℝ) ^ 2 * W := by
    have h1 : (Nat.ceil (2 * Real.log (2 * L₀ + 2)) : ℝ) < 2 * Real.log (2 * L₀ + 2) + 1 :=
      Nat.ceil_lt_add_one (by
        have : 0 ≤ Real.log (2 * L₀ + 2) := Real.log_nonneg (by linarith only [hL₀_ge1])
        linarith only [this])
    have hJ_cast : (J : ℝ) = (Nat.ceil (2 * Real.log (2 * L₀ + 2)) : ℝ) + 2 := by dsimp [J]; push_cast; ring
    have hn2W : (16 : ℝ) ≤ (n : ℝ) ^ 2 * W := by nlinarith only [hn_r_ge2, hW_ge4]
    linarith only [h1, hJ_cast, hlog2L₀, hn2W]
  have hlog4BL₀ : Real.log (4 * (B : ℝ) * L₀ + 4) ≤ 20 * (n : ℝ) ^ 2 * W := by
    have hle : 4 * (B : ℝ) * L₀ + 4 ≤ ((B : ℝ) + 2) * (2 * (2 * L₀ + 2)) := by
      have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith only [hB_ge1, hL₀_ge1]
    have hl := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)] at hl
    have hl2 : Real.log (2 : ℝ) ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hlB : Real.log ((B : ℝ) + 2) ≤ W := by dsimp [W]; linarith only [hlogΩ_nn]
    have hn2_ge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r_ge2]
    nlinarith only [hl, hl2, hlB, hlog2L₀, hn2_ge, hW_ge4]
  have hΔ_ge : 32 * (2 : ℝ) ^ n * (n : ℝ) * L₀ ≤ (Δ : ℝ) := by
    have h1 := Nat.le_ceil (32 * (2 : ℝ) ^ n * (n : ℝ) * L₀)
    dsimp only [Δ]; push_cast; linarith only [h1]
  have hΔ_le : (Δ : ℝ) ≤ 34 * (2 : ℝ) ^ n * (n : ℝ) * L₀ := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 32 * (2 : ℝ) ^ n * (n : ℝ) * L₀)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) * L₀ := by
      have hp : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn_ge2
      have hpn : (8 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) := by nlinarith only [hp, hn_r_ge2]
      nlinarith only [hpn, hL₀_ge1]
    dsimp only [Δ]; push_cast; linarith only [h1, h2]
  have hh_ge : 16 * (2 : ℝ) ^ n * (J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) ≤ (h : ℝ) := by
    have h1 := Nat.le_ceil (16 * (2 : ℝ) ^ n * (J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4))
    dsimp only [h]; push_cast; linarith only [h1]
  have hh_le : (h : ℝ) ≤ 18 * (2 : ℝ) ^ n * (J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) := by
    have hlog4_ge1 : (1 : ℝ) ≤ Real.log (4 * (B : ℝ) * L₀ + 4) := by
      have hBL_nn : (0 : ℝ) ≤ (B : ℝ) * L₀ := by positivity
      have h1 : (4 : ℝ) ≤ 4 * (B : ℝ) * L₀ + 4 := by linarith only [hBL_nn]
      have hl := Real.log_le_log (by norm_num) h1
      have hl4 : (1 : ℝ) < Real.log (4 : ℝ) := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; push_cast; linarith only [Real.log_two_gt_d9]
      linarith only [hl, hl4]
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * (2 : ℝ) ^ n * (J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4))
    have hJ_ge2 : (2 : ℝ) ≤ (J : ℝ) := by dsimp [J]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (2 * Real.log (2 * L₀ + 2)))]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ n * (J : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) := by
      have hp : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn_ge2
      have hpJ : (8 : ℝ) ≤ (2 : ℝ) ^ n * (J : ℝ) := by nlinarith only [hp, hJ_ge2]
      nlinarith only [hpJ, hlog4_ge1]
    dsimp only [h]; push_cast; linarith only [h1, h2]
  -- 1) L_vec 기본 성질들
  have hL_sum_le : ∀ i : Fin (d + 1), (L_vec i : ℝ) * Real.log (q i : ℝ) ≤ L₀ := fun i => by
    have hfl := Nat.floor_le (div_nonneg hL₀_pos.le (hlogq_pos i).le)
    exact (le_div_iff₀ (hlogq_pos i)).mp hfl
  have hL_le_2L₀ : ∀ i : Fin (d + 1), (L_vec i : ℝ) ≤ 2 * L₀ := fun i => by
    have h1 := hL_sum_le i
    nlinarith only [h1, hlogq_gt i, Nat.cast_nonneg (α := ℝ) (L_vec i)]
  have h2J_gt : ∀ i : Fin (d + 1), L_vec i < 2 ^ J := by
    intro i
    suffices hreal : (L_vec i : ℝ) < (2 : ℝ) ^ J by exact_mod_cast hreal
    have hJ_ge : 2 * Real.log (2 * L₀ + 2) ≤ (J : ℝ) := by
      have := Nat.le_ceil (2 * Real.log (2 * L₀ + 2))
      dsimp only [J]; push_cast; linarith only [this]
    have hexp : 2 * L₀ + 2 ≤ (2 : ℝ) ^ J := by
      have h1 : Real.log (2 * L₀ + 2) ≤ (J : ℝ) * Real.log 2 := by
        have hnn : 0 ≤ Real.log (2 * L₀ + 2) := Real.log_nonneg (by linarith only [hL₀_ge1])
        have hlt2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
        nlinarith only [hJ_ge, hnn, hlt2]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at h2
      exact h2
    linarith only [hL_le_2L₀ i, hexp]
  -- 2) Siegel 부등식: 2 * (h * (M₀ + 1)^d) ≤ ∏ (L_vec i + 1)!
  have hsiegel : 2 * (h * (M₀ + 1) ^ d) ≤ ∏ i : Fin (d + 1), (L_vec i + 1) := by
    suffices hreal : ((2 * (h * (M₀ + 1) ^ d) : ℕ) : ℝ) ≤ ((∏ i : Fin (d + 1), (L_vec i + 1) : ℕ) : ℝ) by
      exact_mod_cast hreal
    have hprod_lb : L₀ ^ n / Ω ≤ ((∏ i : Fin (d + 1), (L_vec i + 1) : ℕ) : ℝ) := by
      rw [div_le_iff₀ hΩ_pos]
      push_cast
      dsimp only [Ω]
      rw [← Finset.prod_mul_distrib]
      calc L₀ ^ n = ∏ _i : Fin (d + 1), L₀ := by simp [n]
        _ ≤ ∏ i : Fin (d + 1), ((L_vec i : ℝ) + 1) * Real.log (q i : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => hL₀_pos.le) fun i _ => ?_
            have hlt := Nat.lt_floor_add_one (L₀ / Real.log (q i : ℝ))
            exact ((div_lt_iff₀ (hlogq_pos i)).mp hlt).le
    -- 상계: 2 * h * (M₀ + 1)^d ≤ L₀^n / Ω ⇔ 2 * h * (M₀ + 1)^d * Ω ≤ L₀^n = L₀ * L₀^d!
    have hM₀_le : (M₀ : ℝ) + 1 ≤ 35 * (2 : ℝ) ^ n * (n : ℝ) * (J : ℝ) * L₀ := by
      have h1 : (M₀ : ℝ) ≤ (J : ℝ) * (34 * (2 : ℝ) ^ n * (n : ℝ) * L₀) := by
        dsimp only [M₀]; push_cast
        exact mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg _)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) * (J : ℝ) * L₀ := by
        have hp : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by dsimp [J]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (2 * Real.log (2 * L₀ + 2)))]
        have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) := by nlinarith only [hp, hn_r_ge2]
        have h123 : (1 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) * (J : ℝ) := by nlinarith only [h12, hJ1]
        nlinarith only [h123, hL₀_ge1]
      linarith only [h1, h2]
    have hM₀_W : (M₀ : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 11) * (n : ℝ) ^ 3 * W * L₀ := by
      have h1 : 35 * (2 : ℝ) ^ n * (n : ℝ) * (J : ℝ) * L₀ ≤
          35 * (2 : ℝ) ^ n * (n : ℝ) * (38 * (n : ℝ) ^ 2 * W) * L₀ := by
        have := mul_le_mul_of_nonneg_left hJ_le (by positivity : 0 ≤ 35 * (2 : ℝ) ^ n * (n : ℝ))
        have := mul_le_mul_of_nonneg_right this hL₀_pos.le
        linarith only [this]
      have hcoeff : 35 * 38 ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num
      have h2 : 35 * (2 : ℝ) ^ n * (n : ℝ) * (38 * (n : ℝ) ^ 2 * W) * L₀ ≤
          (2 : ℝ) ^ (n + 11) * (n : ℝ) ^ 3 * W * L₀ := by
        have heq1 : 35 * (2 : ℝ) ^ n * (n : ℝ) * (38 * (n : ℝ) ^ 2 * W) * L₀ =
            (35 * 38) * ((2 : ℝ) ^ n * (n : ℝ) ^ 3 * W * L₀) := by ring
        have heq2 : (2 : ℝ) ^ (n + 11) * (n : ℝ) ^ 3 * W * L₀ =
            (2 : ℝ) ^ (11 : ℕ) * ((2 : ℝ) ^ n * (n : ℝ) ^ 3 * W * L₀) := by rw [pow_add]; ring
        have hpos : 0 ≤ (2 : ℝ) ^ n * (n : ℝ) ^ 3 * W * L₀ := by positivity
        nlinarith only [heq1, heq2, hcoeff, hpos]
      linarith only [hM₀_le, h1, h2]
    have hh_W : 2 * (h : ℝ) ≤ (2 : ℝ) ^ (n + 15) * (n : ℝ) ^ 4 * W ^ 2 := by
      have h1 : (h : ℝ) ≤ 18 * (2 : ℝ) ^ n * (38 * (n : ℝ) ^ 2 * W) * (20 * (n : ℝ) ^ 2 * W) := by
        have hlog4_nn : 0 ≤ Real.log (4 * (B : ℝ) * L₀ + 4) := Real.log_nonneg (by
          have hBL_nn : (0 : ℝ) ≤ (B : ℝ) * L₀ := by positivity
          linarith only [hBL_nn])
        have hm := mul_le_mul hJ_le hlog4BL₀ hlog4_nn (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 18 * (2 : ℝ) ^ n)
        linarith only [hh_le, hm2]
      have hcoeff : 2 * (18 * 38 * 20) ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
      have hpos : 0 ≤ (2 : ℝ) ^ n * (n : ℝ) ^ 4 * W ^ 2 := by positivity
      have heq1 : 2 * (18 * (2 : ℝ) ^ n * (38 * (n : ℝ) ^ 2 * W) * (20 * (n : ℝ) ^ 2 * W)) =
          (2 * (18 * 38 * 20)) * ((2 : ℝ) ^ n * (n : ℝ) ^ 4 * W ^ 2) := by ring
      have heq2 : (2 : ℝ) ^ (n + 15) * (n : ℝ) ^ 4 * W ^ 2 =
          (2 : ℝ) ^ (15 : ℕ) * ((2 : ℝ) ^ n * (n : ℝ) ^ 4 * W ^ 2) := by rw [pow_add]; ring
      nlinarith only [h1, hcoeff, hpos, heq1, heq2]
    have hrhs_le : ((2 * (h * (M₀ + 1) ^ d) : ℕ) : ℝ) ≤ L₀ ^ n / Ω := by
      rw [le_div_iff₀ hΩ_pos]
      push_cast
      have hpow_M : ((M₀ : ℝ) + 1) ^ d ≤ ((2 : ℝ) ^ (n + 11) * (n : ℝ) ^ 3 * W) ^ d * L₀ ^ d := by
        calc ((M₀ : ℝ) + 1) ^ d
            ≤ ((2 : ℝ) ^ (n + 11) * (n : ℝ) ^ 3 * W * L₀) ^ d :=
              pow_le_pow_left₀ (by positivity) hM₀_W d
          _ = ((2 : ℝ) ^ (n + 11) * (n : ℝ) ^ 3 * W) ^ d * L₀ ^ d := mul_pow _ _ d
      have hprod_le : 2 * (h : ℝ) * ((M₀ : ℝ) + 1) ^ d * Ω ≤
          ((2 : ℝ) ^ (n + 15) * (n : ℝ) ^ 4 * W ^ 2 * ((2 : ℝ) ^ (n + 11) * (n : ℝ) ^ 3 * W) ^ d) * Ω * L₀ ^ d := by
        have h1 := mul_le_mul hh_W hpow_M (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hΩ_pos.le
        linarith only [h2]
      have hcoeff_cmp : (2 : ℝ) ^ (n + 15) * (n : ℝ) ^ 4 * W ^ 2 * ((2 : ℝ) ^ (n + 11) * (n : ℝ) ^ 3 * W) ^ d ≤
          C_L * W ^ (n + 2) := by
        have hrew : (2 : ℝ) ^ (n + 15) * (n : ℝ) ^ 4 * W ^ 2 * ((2 : ℝ) ^ (n + 11) * (n : ℝ) ^ 3 * W) ^ d =
            (2 : ℝ) ^ (n + 15 + (n + 11) * d) * (n : ℝ) ^ (4 + 3 * d) * W ^ (2 + d) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          have h1 : (2 : ℝ) ^ (n + 15) * (2 : ℝ) ^ ((n + 11) * d) = (2 : ℝ) ^ (n + 15 + (n + 11) * d) :=
            (pow_add 2 _ _).symm
          have h2 : (n : ℝ) ^ 4 * (n : ℝ) ^ (3 * d) = (n : ℝ) ^ (4 + 3 * d) := (pow_add (n : ℝ) _ _).symm
          have h3 : W ^ 2 * W ^ d = W ^ (2 + d) := (pow_add W _ _).symm
          calc _ = ((2 : ℝ) ^ (n + 15) * (2 : ℝ) ^ ((n + 11) * d)) *
                   ((n : ℝ) ^ 4 * (n : ℝ) ^ (3 * d)) * (W ^ 2 * W ^ d) := by ring
            _ = _ := by rw [h1, h2, h3]
        rw [hrew]
        dsimp only [C_L]
        have he1 : n + 15 + (n + 11) * d ≤ 2 * n * n + 14 * n := by
          have : d + 1 = n := rfl; nlinarith only [this, hn_ge2]
        have he2 : 4 + 3 * d ≤ 4 * n := by dsimp [n]; omega
        have he3 : 2 + d ≤ n + 2 := by dsimp [n]; omega
        have hp1 : (2 : ℝ) ^ (n + 15 + (n + 11) * d) ≤ (2 : ℝ) ^ (2 * n * n + 14 * n) :=
          pow_le_pow_right₀ (by norm_num) he1
        have hp2 : (n : ℝ) ^ (4 + 3 * d) ≤ (n : ℝ) ^ (4 * n) :=
          pow_le_pow_right₀ (by linarith only [hn_r_ge2]) he2
        have hp3 : W ^ (2 + d) ≤ W ^ (n + 2) :=
          pow_le_pow_right₀ (by linarith only [hW_ge4]) he3
        have h12 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
        exact mul_le_mul h12 hp3 (by positivity) (by positivity)
      have hfin : ((2 : ℝ) ^ (n + 15) * (n : ℝ) ^ 4 * W ^ 2 * ((2 : ℝ) ^ (n + 11) * (n : ℝ) ^ 3 * W) ^ d) *
          Ω * L₀ ^ d ≤ L₀ ^ n := by
        have h1 := mul_le_mul_of_nonneg_right hcoeff_cmp (by positivity : 0 ≤ Ω * L₀ ^ d)
        have hLn : L₀ ^ n = (C_L * W ^ (n + 2)) * (Ω * L₀ ^ d) := by
          dsimp only [n, L₀]; rw [pow_succ']; ring
        linarith only [h1, hLn]
      linarith only [hprod_le, hfin]
    exact le_trans hrhs_le hprod_lb
  -- 3) 주항 부등식 (hmain_neg) & U 부등식 (hU_large) 검증!
  set N_r : ℝ := ((∏ i : Fin (d + 1), (L_vec i + 1) : ℕ) : ℝ)
  set A_r : ℝ := (4 * (B : ℝ) * L₀ + 2) ^ M₀ * Real.exp (2 * (h : ℝ) * ((d + 1 : ℕ) : ℝ) * L₀)
  set H₀_r : ℝ := 4 * N_r * A_r
  set H_conj : ℝ := N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
    Real.exp ((h : ℝ) * ((d + 1 : ℕ) : ℝ) * L₀)
  set S : ℕ := h * Δ
  set M_S : ℝ := N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ * (2 * ((d + 1 : ℕ) : ℝ) * L₀) ^ S *
    Real.exp (2 * (h : ℝ) * (((d + 1 : ℕ) : ℝ) * L₀ + 1))
  set E_err : ℝ := 8 * (h : ℝ) * L₀ * N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
    (2 * ((d + 1 : ℕ) : ℝ) * L₀) ^ Δ * Real.exp (2 * (h : ℝ) * ((d + 1 : ℕ) : ℝ) * L₀)
  have hN_pos : 0 < N_r := by
    have : 0 < ∏ i : Fin (d + 1), (L_vec i + 1) := Finset.prod_pos fun _ _ => Nat.succ_pos _
    dsimp only [N_r]; exact_mod_cast this
  have hN_le : N_r ≤ (2 * L₀ + 1) ^ n := by
    dsimp only [N_r]; push_cast
    calc ∏ i : Fin (d + 1), ((L_vec i : ℝ) + 1)
        ≤ ∏ _i : Fin (d + 1), (2 * L₀ + 1) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by linarith only [hL_le_2L₀ i]
      _ = (2 * L₀ + 1) ^ n := by simp [n]
  have hlogN_le : Real.log N_r ≤ (n : ℝ) * Real.log (2 * L₀ + 2) := by
    have hpow : (2 * L₀ + 1) ^ n ≤ (2 * L₀ + 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have h1 := Real.log_le_log hN_pos (le_trans hN_le hpow)
    rw [Real.log_pow] at h1; exact h1
  set U : ℝ := bakerNLogExpr q B
  have hJ_ge2 : (2 : ℝ) ≤ (J : ℝ) := by
    dsimp [J]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (2 * Real.log (2 * L₀ + 2)))]
  have hJ_ge_log : 2 * Real.log (2 * L₀ + 2) ≤ (J : ℝ) := by
    have := Nat.le_ceil (2 * Real.log (2 * L₀ + 2))
    dsimp only [J]; push_cast; linarith only [this]
  have hJ_pos : 1 ≤ J := Nat.le_trans (by norm_num : 1 ≤ 2) (Nat.le_add_left 2 _)
  have hΔ_pos : 1 ≤ Δ := Nat.succ_pos _
  have hh_pos : 1 ≤ h := Nat.succ_pos _
  have hL₀_eq : L₀ = Ω * ((2 : ℝ) ^ (2 * n * n + 14 * n) * (n : ℝ) ^ (4 * n)) * W ^ (n + 2) := rfl
  have hU_eq : U = (2 : ℝ) ^ (2 * n * n + 30 * n) * (n : ℝ) ^ (4 * n + 8) * Ω * W ^ (n + 5) := rfl
  have ⟨hmain_neg, hU_large⟩ := mkBakerNLogParams_ineqs n B J Δ h M₀ Ω W L₀ N_r U
    hn_ge2 hB hΩ_pos hΩ_ge hW_ge4 hL₀_ge1 hL₀_eq hU_eq hJ_ge2 hJ_ge_log hJ_le hlog4BL₀
    hΔ_pos hΔ_ge hΔ_le hh_pos hh_ge hh_le rfl hN_pos hlogN_le
  exact ⟨{
    L₀ := L₀
    L_vec := L_vec
    J := J
    Δ := Δ
    h := h
    M₀ := M₀
    U := U
    hL₀_ge1 := hL₀_ge1
    hJ_pos := hJ_pos
    hΔ_pos := hΔ_pos
    hh_pos := hh_pos
    hM₀_eq := rfl
    hL_sum_le := hL_sum_le
    hL_le_2L₀ := hL_le_2L₀
    h2J_gt := h2J_gt
    hsiegel := hsiegel
    hmain_neg := hmain_neg
    hU_large := hU_large
  }, rfl⟩

/-- **정리 25B.3 (임의 차원 $n \ge 2$ 무조건부 아르키메데스 Baker 정리)**:
임의의 $n \ge 2$, 임의의 쌍마다 서로 다른 소수 $q : \mathrm{Fin}\, n \to \mathbb{N}$,
임의의 비자명 정수 벡터 $b : \mathrm{Fin}\, n \to \mathbb{Z}$ ($\exists i,\, b_i \neq 0$,
$\forall i,\, |b_i| \le B$, $1 \le B$)에 대해:
$$\exp\!\big(-\mathrm{bakerNLogExpr}\, q\, B\big)
  \le \left|\sum_{i : \mathrm{Fin}\, n} (b_i : \mathbb{R}) \cdot \log (q_i : \mathbb{R})\right|!$$

여기서 `bakerNLogExpr q B`는 $\Omega = \prod_{i=1}^n \log q_i$에 대해 **최적 선형 차수 $\Omega^1$**을 갖는다! -/
theorem archimedean_n_log_baker {n : ℕ} (hn : 2 ≤ n)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    {b : Fin n → ℤ} {B : ℕ} (hB : 1 ≤ B)
    (hb_ne : ∃ i : Fin n, b i ≠ 0) (hb_le : ∀ i, |b i| ≤ (B : ℤ)) :
    Real.exp (-bakerNLogExpr q B) ≤
      |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)| := by
  -- n = d + 1 (d ≥ 1) 로 쓰고, 비영 좌표 i₀ 를 Fin.last d 로 스왑한 뒤 부호 정규화 (b_last > 0)!
  cases n with
  | zero => omega
  | succ d =>
    have hd : 1 ≤ d := by omega
    rcases hb_ne with ⟨i₀, hi₀⟩
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap i₀ (Fin.last d)
    let q' : Fin (d + 1) → ℕ := fun i => q (σ i)
    let sgn : ℤ := if 0 < b i₀ then 1 else -1
    let b' : Fin (d + 1) → ℤ := fun i => sgn * b (σ i)
    have hinj' : Function.Injective q' := hinj.comp σ.injective
    have hprime' : ∀ i, (q' i).Prime := fun i => hprime (σ i)
    have hb'_last : 0 < b' (Fin.last d) := by
      dsimp only [b', sgn, σ]
      rw [Equiv.swap_apply_right]
      split_ifs with hpos
      · linarith
      · omega
    have hb'_le : ∀ i, |b' i| ≤ (B : ℤ) := by
      intro i; dsimp only [b', sgn]
      rw [abs_mul]
      have hsgn : |(if 0 < b i₀ then (1 : ℤ) else -1)| = 1 := by split_ifs <;> norm_num
      rw [hsgn, one_mul]; exact hb_le (σ i)
    rcases mkBakerNLogParams hd hprime' hB with ⟨P, hPU⟩
    have hmain := baker_n_log_of_params hd hinj' hprime' hB hb'_last hb'_le P
    -- bakerNLogExpr q' B = bakerNLogExpr q B (순열 불변!)
    have hΩ_eq : (∏ i : Fin (d + 1), Real.log (q' i : ℝ)) = ∏ i : Fin (d + 1), Real.log (q i : ℝ) :=
      Equiv.prod_comp σ (fun i => Real.log (q i : ℝ))
    have hexpr_eq : bakerNLogExpr q' B = bakerNLogExpr q B := by
      unfold bakerNLogExpr; dsimp only; rw [hΩ_eq]
    -- |∑ b' i * log (q' i)| = |∑ b i * log (q i)|!
    have hsum_eq : |∑ i : Fin (d + 1), (b' i : ℝ) * Real.log (q' i : ℝ)| =
        |∑ i : Fin (d + 1), (b i : ℝ) * Real.log (q i : ℝ)| := by
      have h1 : ∑ i : Fin (d + 1), (b' i : ℝ) * Real.log (q' i : ℝ) =
          (sgn : ℝ) * ∑ i : Fin (d + 1), (b i : ℝ) * Real.log (q i : ℝ) := by
        rw [Finset.mul_sum]
        rw [← Equiv.sum_comp σ (fun i => (sgn : ℝ) * ((b i : ℝ) * Real.log (q i : ℝ)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [b', q']; push_cast; ring
      rw [h1, abs_mul]
      have hsgn_r : |(sgn : ℝ)| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      rw [hsgn_r, one_mul]
    rw [hPU, hexpr_eq, hsum_eq] at hmain
    exact hmain

/-- **따름정리 25B.4 (임의 $n \ge 2$ 소수 $S$-단원 간격 하계)**:
쌍마다 서로 다른 소수 `q : Fin n → ℕ` (`2 ≤ n`)과 두 지수 벡터 `u, v : Fin n → ℕ`
(`∀ i, u i ≤ B ∧ v i ≤ B`, `1 ≤ B`)에 대해
`X = ∏ i, q i ^ u i`, `Y = ∏ i, q i ^ v i`가 `Y < X`이면:
  `(Y : ℝ) * Real.exp (-bakerNLogExpr q B) ≤ (X : ℝ) - (Y : ℝ)`! -/
theorem effective_n_prime_s_unit_gap {n : ℕ} (hn : 2 ≤ n)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    {u v : Fin n → ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hlt : (∏ i : Fin n, q i ^ (v i)) < ∏ i : Fin n, q i ^ (u i)) :
    ((∏ i : Fin n, q i ^ (v i) : ℕ) : ℝ) * Real.exp (-bakerNLogExpr q B) ≤
      ((∏ i : Fin n, q i ^ (u i) : ℕ) : ℝ) - ((∏ i : Fin n, q i ^ (v i) : ℕ) : ℝ) := by
  set X : ℕ := ∏ i : Fin n, q i ^ (u i)
  set Y : ℕ := ∏ i : Fin n, q i ^ (v i)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by
    have : 0 < Y := Finset.prod_pos fun i _ => pow_pos (hprime i).pos _
    exact_mod_cast this
  have hX_gt_Y : (Y : ℝ) < (X : ℝ) := by exact_mod_cast hlt
  let b : Fin n → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  have hb_ne : ∃ i : Fin n, b i ≠ 0 := by
    by_contra hall; push Not at hall
    have huv : u = v := funext fun i => by have := hall i; dsimp [b] at this; omega
    subst huv; exact lt_irrefl _ hlt
  have hb_le : ∀ i, |b i| ≤ (B : ℤ) := fun i => by
    dsimp [b]; rw [abs_le]
    have hu' : (u i : ℤ) ≤ (B : ℤ) := by exact_mod_cast hu i
    have hv' : (v i : ℤ) ≤ (B : ℤ) := by exact_mod_cast hv i
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (u i), Nat.cast_nonneg (α := ℤ) (v i)]
  have hbaker := archimedean_n_log_baker hn hinj hprime hB hb_ne hb_le
  have hlog_eq : Real.log ((X : ℝ) / (Y : ℝ)) = ∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ) := by
    rw [Real.log_div (by linarith only [hY_pos, hX_gt_Y]) hY_pos.ne']
    have hlogX : Real.log (X : ℝ) = ∑ i : Fin n, (u i : ℝ) * Real.log (q i : ℝ) := by
      dsimp only [X]; push_cast
      rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (hprime i).ne_zero))]
      refine Finset.sum_congr rfl fun i _ => Real.log_pow _ _
    have hlogY : Real.log (Y : ℝ) = ∑ i : Fin n, (v i : ℝ) * Real.log (q i : ℝ) := by
      dsimp only [Y]; push_cast
      rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (hprime i).ne_zero))]
      refine Finset.sum_congr rfl fun i _ => Real.log_pow _ _
    rw [hlogX, hlogY, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp [b]; push_cast; ring
  have hlog_pos : 0 < Real.log ((X : ℝ) / (Y : ℝ)) :=
    Real.log_pos ((one_lt_div hY_pos).mpr hX_gt_Y)
  rw [← hlog_eq, abs_of_pos hlog_pos] at hbaker
  -- log(X / Y) ≤ (X / Y) - 1 = (X - Y) / Y ⇒ Y * exp(-U) ≤ Y * log(X / Y) ≤ X - Y!
  have hlog_le_sub : Real.log ((X : ℝ) / (Y : ℝ)) ≤ (X : ℝ) / (Y : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith only [hY_pos, hX_gt_Y]) hY_pos)
  have h1 := le_trans hbaker hlog_le_sub
  have h2 := mul_le_mul_of_nonneg_left h1 hY_pos.le
  have hrhs : (Y : ℝ) * ((X : ℝ) / (Y : ℝ) - 1) = (X : ℝ) - (Y : ℝ) := by
    field_simp [hY_pos.ne']
  linarith only [h2, hrhs]

end AbcResearch


