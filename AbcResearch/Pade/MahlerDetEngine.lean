import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.ZMod.Basic

/-!
# 모듈 19: 순수 정수 말러(Mahler) 기저 행렬식 가분성 엔진 (`MahlerDetEngine.lean`)

`p`-진 해석학이나 무한급수 없이, **100% 유한 정수(`ℤ`) 다중선형 대수만으로**
1변수 및 다변수(`n - 1`변수) 말러 보간 행렬식의 정확한 `p`-진 가분성 하계와
라이프니츠/아다마르 상계를 동시에 확립한다.

## 주요 정리 (모두 `sorry` 없이 증명)
1. `pow_mul_choose_eq_sum_choose` :
   `z^k * C(z, t) = ∑_{j=0}^{k} c(j) * C(z, t + j)` (모든 `z : ℕ`에 대해 균일 정수 전개!).
2. `mahler_expansion_pow_mul_one_add` :
   `z^k * (1 + p * d)^z ≡ ∑_{m < M + k} a(m) * C(z, m) (mod p^M)` 이며 `p^(m - k) ∣ a(m)`!
3. `mahler_matrix_det_dvd` :
   **일반 말러 기저 행렬식 가분성 마스터 정리** (1변수 및 다변수 공용!):
   각 행 `i`가 `p^(wt m - deg i) ∣ a_i m`인 기저 전개 + `p^M` 오차로 표현되면
   `∀ t ≤ N, E + ∑ deg ≤ M * t + minSum (N - t)` ⇒ `p^E ∣ A.det`!
4. `sum_distinct_nat_ge` & `mahler_1d_det_dvd` :
   1변수 특수화: `N ≤ M`이면 `p ^ (N * (N - 1) / 2 - ∑ deg) ∣ A.det`!
5. `exists_common_base_mod_pow` :
   홀수 소수 `p` 및 `p = 2` 모두에서 `α₁^b₁ ≡ α₂^b₂ (mod p^M)` (`p ∤ b₂`) ⇒
   단일 밑 `γ ≡ 1 (mod p)`가 존재하여 `γ^b₂ ≡ α₁` 및 `γ^b₁ ≡ α₂ (mod p^M)`!
6. `abs_det_le_factorial_mul_prod` :
   정수 행렬식 상계 `|A.det| ≤ N! * ∏ i, B i`.
-/

open Nat Finset Matrix

namespace AbcResearch

/-! ## 1. 유한 정수 말러 기저 전개 (`z^k * (1 + p*d)^z mod p^M`) -/

private lemma mul_choose_eq_linear (z m : ℕ) :
    (z : ℤ) * (z.choose m : ℤ) =
      ((m + 1 : ℕ) : ℤ) * (z.choose (m + 1) : ℤ) + (m : ℤ) * (z.choose m : ℤ) := by
  have hnat : z * z.choose m = (m + 1) * z.choose (m + 1) + m * z.choose m := by
    by_cases hmz : m ≤ z
    · have h := Nat.choose_succ_right_eq z m
      -- z.choose (m + 1) * (m + 1) = z.choose m * (z - m)
      have hsub : (z - m) + m = z := Nat.sub_add_cancel hmz
      calc
        z * z.choose m = ((z - m) + m) * z.choose m := by rw [hsub]
        _ = z.choose m * (z - m) + m * z.choose m := by ring
        _ = z.choose (m + 1) * (m + 1) + m * z.choose m := by rw [← h]
        _ = (m + 1) * z.choose (m + 1) + m * z.choose m := by ring
    · have h1 : z.choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : z.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]
  exact_mod_cast hnat

/-- **정리 19.1**: 임의의 `k, t : ℕ`에 대해 정수 계수 `c : ℕ → ℤ`가 존재하여
모든 `z : ℕ`에서 `z^k * C(z, t) = ∑_{j=0}^{k} c(j) * C(z, t + j)`. -/
theorem pow_mul_choose_eq_sum_choose (k t : ℕ) :
    ∃ c : ℕ → ℤ, ∀ z : ℕ,
      (z : ℤ) ^ k * (z.choose t : ℤ) =
        ∑ j ∈ Finset.range (k + 1), c j * (z.choose (t + j) : ℤ) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun z => by simp⟩
  | succ k ih =>
    rcases ih with ⟨c, hc⟩
    -- c'(j) = (if j ≤ k then (t + j) * c j else 0) + (if 1 ≤ j then (t + j) * c (j - 1) else 0)
    refine ⟨fun j =>
      (if j ≤ k then ((t + j : ℕ) : ℤ) * c j else 0) +
      (if 1 ≤ j then ((t + j : ℕ) : ℤ) * c (j - 1) else 0), fun z => ?_⟩
    rw [_root_.pow_succ', mul_assoc, hc z, Finset.mul_sum]
    have hstep : ∑ j ∈ Finset.range (k + 1), (z : ℤ) * (c j * (z.choose (t + j) : ℤ)) =
        ∑ j ∈ Finset.range (k + 1),
          (c j * ((t + j : ℕ) : ℤ) * (z.choose (t + j) : ℤ) +
           c j * ((t + j + 1 : ℕ) : ℤ) * (z.choose (t + j + 1) : ℤ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm := mul_choose_eq_linear z (t + j)
      calc
        (z : ℤ) * (c j * (z.choose (t + j) : ℤ)) = c j * ((z : ℤ) * (z.choose (t + j) : ℤ)) := by ring
        _ = c j * (((t + j + 1 : ℕ) : ℤ) * (z.choose (t + j + 1) : ℤ) +
              ((t + j : ℕ) : ℤ) * (z.choose (t + j) : ℤ)) := by rw [hm]
        _ = c j * ((t + j : ℕ) : ℤ) * (z.choose (t + j) : ℤ) +
            c j * ((t + j + 1 : ℕ) : ℤ) * (z.choose (t + j + 1) : ℤ) := by ring
    rw [hstep, Finset.sum_add_distrib]
    have hrhs_split :
        ∑ j ∈ Finset.range (k + 1 + 1),
          ((if j ≤ k then ((t + j : ℕ) : ℤ) * c j else 0) +
           (if 1 ≤ j then ((t + j : ℕ) : ℤ) * c (j - 1) else 0)) * (z.choose (t + j) : ℤ) =
        (∑ j ∈ Finset.range (k + 1 + 1),
          (if j ≤ k then ((t + j : ℕ) : ℤ) * c j else 0) * (z.choose (t + j) : ℤ)) +
        (∑ j ∈ Finset.range (k + 1 + 1),
          (if 1 ≤ j then ((t + j : ℕ) : ℤ) * c (j - 1) else 0) * (z.choose (t + j) : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrhs_split]
    congr 1
    · conv_rhs => rw [Finset.sum_range_succ]
      simp only [show ¬ (k + 1 ≤ k) by omega, ite_false, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hjk, ite_true]; ring
    · conv_rhs => rw [Finset.sum_range_succ']
      simp only [show ¬ (1 ≤ 0) by omega, ite_false, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [show 1 ≤ j + 1 by omega, ite_true, Nat.add_sub_cancel]
      have hadd : t + (j + 1) = t + j + 1 := by omega
      rw [hadd]; ring

/-- **정리 19.2 (유한 정수 말러 전개)**:
임의의 `p, k, M : ℕ`, `d : ℤ`에 대해 정수 계수 `a : ℕ → ℤ`가 존재하여:
1. 모든 `m : ℕ`에서 `(p : ℤ) ^ (m - k) ∣ a m`,
2. 모든 `z : ℕ`에서 `(p : ℤ) ^ M ∣ (z : ℤ)^k * (1 + p * d)^z - ∑_{m < M + k} a m * C(z, m)`. -/
theorem mahler_expansion_pow_mul_one_add (p : ℕ) (d : ℤ) (k M : ℕ) :
    ∃ a : ℕ → ℤ, (∀ m, (p : ℤ) ^ (m - k) ∣ a m) ∧
      ∀ z : ℕ, (p : ℤ) ^ M ∣
        (z : ℤ) ^ k * (1 + (p : ℤ) * d) ^ z -
          ∑ m ∈ Finset.range (M + k), a m * (z.choose m : ℤ) := by
  -- 각 t 에 대해 pow_mul_choose_eq_sum_choose k t 에서 계수 c t 선택
  choose c hc using fun t => pow_mul_choose_eq_sum_choose k t
  let a : ℕ → ℤ := fun m =>
    ∑ t ∈ Finset.range M, ∑ j ∈ Finset.range (k + 1),
      if t + j = m then ((p : ℤ) * d) ^ t * c t j else 0
  refine ⟨a, ?_, ?_⟩
  · -- 1) p^(m - k) ∣ a m
    intro m
    dsimp [a]
    refine Finset.dvd_sum fun t _ => Finset.dvd_sum fun j hj => ?_
    split_ifs with htj
    · have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmk_le : m - k ≤ t := by omega
      rw [mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hmk_le) _) _
    · exact dvd_zero _
  · -- 2) p^M ∣ z^k * (1 + p*d)^z - ∑_{m < M + k} a m * C(z, m)
    intro z
    -- 먼저 (1 + p*d)^z ≡ ∑_{t < M} (p*d)^t * C(z, t) (mod p^M)
    have hbin : (p : ℤ) ^ M ∣
        (1 + (p : ℤ) * d) ^ z - ∑ t ∈ Finset.range M, ((p : ℤ) * d) ^ t * (z.choose t : ℤ) := by
      rw [add_comm (1 : ℤ) ((p : ℤ) * d), add_pow]
      simp only [one_pow, mul_one]
      by_cases hMz : M ≤ z + 1
      · have hsplit : ∑ t ∈ Finset.range (z + 1), ((p : ℤ) * d) ^ t * (z.choose t : ℤ) =
            (∑ t ∈ Finset.range M, ((p : ℤ) * d) ^ t * (z.choose t : ℤ)) +
            (∑ t ∈ Finset.Ico M (z + 1), ((p : ℤ) * d) ^ t * (z.choose t : ℤ)) := by
          have hu : Finset.range (z + 1) = Finset.range M ∪ Finset.Ico M (z + 1) := by
            ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hd : Disjoint (Finset.range M) (Finset.Ico M (z + 1)) := by
            rw [Finset.disjoint_left]; intro t h1 h2
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hu, Finset.sum_union hd]
        rw [hsplit, add_sub_cancel_left]
        refine Finset.dvd_sum fun t ht => ?_
        have hMt : M ≤ t := (Finset.mem_Ico.mp ht).1
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hMt) _) _
      · have hsplit : ∑ t ∈ Finset.range M, ((p : ℤ) * d) ^ t * (z.choose t : ℤ) =
            ∑ t ∈ Finset.range (z + 1), ((p : ℤ) * d) ^ t * (z.choose t : ℤ) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun t ht hnot => ?_
          have hzt : z < t := by
            simp only [Finset.mem_range] at hnot; omega
          rw [Nat.choose_eq_zero_of_lt hzt]; simp
        rw [hsplit, sub_self]
        exact dvd_zero _
    -- 이제 z^k * ∑_{t < M} (p*d)^t * C(z, t) = ∑_{m < M + k} a m * C(z, m)
    have hsum_eq : (z : ℤ) ^ k * ∑ t ∈ Finset.range M, ((p : ℤ) * d) ^ t * (z.choose t : ℤ) =
        ∑ m ∈ Finset.range (M + k), a m * (z.choose m : ℤ) := by
      rw [Finset.mul_sum]
      have h1 : ∑ t ∈ Finset.range M, (z : ℤ) ^ k * (((p : ℤ) * d) ^ t * (z.choose t : ℤ)) =
          ∑ t ∈ Finset.range M, ∑ j ∈ Finset.range (k + 1),
            ((p : ℤ) * d) ^ t * c t j * (z.choose (t + j) : ℤ) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        calc
          (z : ℤ) ^ k * (((p : ℤ) * d) ^ t * (z.choose t : ℤ))
              = ((p : ℤ) * d) ^ t * ((z : ℤ) ^ k * (z.choose t : ℤ)) := by ring
          _ = ((p : ℤ) * d) ^ t * ∑ j ∈ Finset.range (k + 1), c t j * (z.choose (t + j) : ℤ) := by
                rw [hc t z]
          _ = ∑ j ∈ Finset.range (k + 1), ((p : ℤ) * d) ^ t * c t j * (z.choose (t + j) : ℤ) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      dsimp [a]
      simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have htm : t < M := Finset.mem_range.mp ht
      have hjk : j < k + 1 := Finset.mem_range.mp hj
      have hmem : t + j ∈ Finset.range (M + k) := Finset.mem_range.mpr (by omega)
      symm
      rw [Finset.sum_eq_single (t + j)]
      · simp
      · intro m _ hm
        simp [Ne.symm hm]
      · intro hnot
        exact absurd hmem hnot
    rw [← hsum_eq, ← mul_sub]
    exact dvd_mul_of_dvd_right hbin _

/-! ## 2. 일반 말러 기저 행렬식 가분성 마스터 정리 (1변수 · 다변수 공용!) -/

/-- 한 행을 유한합으로 교체한 행렬식의 선형 전개. -/
private lemma det_updateRow_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (i₀ : ι) (s : Finset α) (c : α → ℤ) (R : α → (ι → ℤ)) :
    (A.updateRow i₀ (∑ a ∈ s, c a • R a)).det =
      ∑ a ∈ s, c a * (A.updateRow i₀ (R a)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := Matrix.det_updateRow_smul A i₀ (0 : ℤ) (0 : ι → ℤ)
    simpa using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, ih]

/-- 행별 유한합으로 분해된 행렬의 행렬식 전개 (비의존 `Fintype.piFinset` 버전!). -/
private lemma det_eq_sum_row_choices {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (a₀ : α) (s : Finset ι) (T : ι → Finset α) (c : ι → α → ℤ) (R : ι → α → (ι → ℤ))
    (A : Matrix ι ι ℤ)
    (hA : ∀ i ∈ s, A i = fun j => ∑ a ∈ T i, c i a * R i a j) :
    A.det = ∑ f ∈ Fintype.piFinset (fun i => if i ∈ s then T i else {a₀}),
      (∏ i ∈ s, c i (f i)) *
        (Matrix.of fun i j => if i ∈ s then R i (f i) j else A i j).det := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have hpi : Fintype.piFinset (fun _ : ι => ({a₀} : Finset α)) = {fun _ => a₀} := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_singleton, funext_iff]
    simp only [Finset.notMem_empty, ite_false, hpi, Finset.sum_singleton, Finset.prod_empty,
      one_mul]
    congr 1
  | @insert i₀ s hi₀ ih =>
    have hrow : A i₀ = ∑ a ∈ T i₀, c i₀ a • R i₀ a := by
      ext j
      have h := congrFun (hA i₀ (Finset.mem_insert_self i₀ s)) j
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hdet_i₀ : A.det = ∑ a ∈ T i₀, c i₀ a * (A.updateRow i₀ (R i₀ a)).det := by
      have hupd : A = A.updateRow i₀ (∑ a ∈ T i₀, c i₀ a • R i₀ a) := by
        rw [← hrow, Matrix.updateRow_eq_self]
      conv_lhs => rw [hupd]
      exact det_updateRow_finset_sum A i₀ (T i₀) (c i₀) (R i₀)
    rw [hdet_i₀]
    have hstep : ∀ a ∈ T i₀,
        (A.updateRow i₀ (R i₀ a)).det =
          ∑ f ∈ Fintype.piFinset (fun i => if i ∈ s then T i else {a₀}),
            (∏ i ∈ s, c i (f i)) *
              (Matrix.of fun i j =>
                if i ∈ s then R i (f i) j else (A.updateRow i₀ (R i₀ a)) i j).det := by
      intro a _
      refine ih (A.updateRow i₀ (R i₀ a)) fun i hi => ?_
      have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
      rw [Matrix.updateRow_ne hne]
      exact hA i (Finset.mem_insert_of_mem hi)
    calc
      ∑ a ∈ T i₀, c i₀ a * (A.updateRow i₀ (R i₀ a)).det
          = ∑ a ∈ T i₀, c i₀ a *
              ∑ f ∈ Fintype.piFinset (fun i => if i ∈ s then T i else {a₀}),
                (∏ i ∈ s, c i (f i)) *
                  (Matrix.of fun i j =>
                    if i ∈ s then R i (f i) j else (A.updateRow i₀ (R i₀ a)) i j).det := by
              refine Finset.sum_congr rfl fun a ha => by rw [hstep a ha]
      _ = ∑ p ∈ (T i₀) ×ˢ Fintype.piFinset (fun i => if i ∈ s then T i else {a₀}),
            (c i₀ p.1 * ∏ i ∈ s, c i (p.2 i)) *
              (Matrix.of fun i j =>
                if i ∈ s then R i (p.2 i) j else (A.updateRow i₀ (R i₀ p.1)) i j).det := by
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => by ring
      _ = ∑ g ∈ Fintype.piFinset (fun i => if i ∈ insert i₀ s then T i else {a₀}),
            (∏ i ∈ insert i₀ s, c i (g i)) *
              (Matrix.of fun i j => if i ∈ insert i₀ s then R i (g i) j else A i j).det := by
              refine Finset.sum_bij
                (fun p _ => Function.update p.2 i₀ p.1) ?_ ?_ ?_ ?_
              · intro ⟨a, f⟩ hp
                rcases Finset.mem_product.mp hp with ⟨ha, hf⟩
                rw [Fintype.mem_piFinset] at hf ⊢
                intro i
                by_cases hi : i = i₀
                · subst hi; simp [Function.update_self, ha]
                · simp [hi, hf i]
              · intro ⟨a₁, f₁⟩ hp₁ ⟨a₂, f₂⟩ hp₂ hupd
                have haeq : a₁ = a₂ := by
                  have h := congrFun hupd i₀
                  simpa [Function.update_self] using h
                have hfeq : f₁ = f₂ := by
                  ext i
                  by_cases hi : i = i₀
                  · rw [hi]
                    have h1 := (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp₁).2) i₀
                    have h2 := (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp₂).2) i₀
                    simp only [hi₀, ite_false, Finset.mem_singleton] at h1 h2
                    exact h1.trans h2.symm
                  · have h := congrFun hupd i
                    simpa [Function.update_of_ne hi] using h
                exact Prod.ext haeq hfeq
              · intro g hg
                rw [Fintype.mem_piFinset] at hg
                refine ⟨(g i₀, Function.update g i₀ a₀), ?_, ?_⟩
                · rw [Finset.mem_product]
                  refine ⟨by simpa using hg i₀, ?_⟩
                  rw [Fintype.mem_piFinset]
                  intro i
                  by_cases hi : i = i₀
                  · subst hi; simp [hi₀, Function.update_self]
                  · have hgi := hg i
                    simp only [Finset.mem_insert, hi, false_or] at hgi
                    simpa [Function.update_of_ne hi] using hgi
                · ext i
                  by_cases hi : i = i₀
                  · subst hi; simp [Function.update_self]
                  · simp [Function.update_of_ne hi]
              · intro ⟨a, f⟩ _
                congr 1
                · rw [Finset.prod_insert hi₀, Function.update_self]
                  congr 1
                  refine Finset.prod_congr rfl fun i hi => ?_
                  have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
                  rw [Function.update_of_ne hne]
                · congr 1
                  ext i j
                  simp only [Matrix.of_apply]
                  by_cases his : i ∈ s
                  · have hne : i ≠ i₀ := fun h => hi₀ (h ▸ his)
                    simp [his, Finset.mem_insert_of_mem his, Function.update_of_ne hne]
                  · by_cases hi0 : i = i₀
                    · subst hi0
                      simp [hi₀, Matrix.updateRow_self, Function.update_self]
                    · have hnot : i ∉ insert i₀ s := by simp [his, hi0]
                      simp [his, hnot, Matrix.updateRow_ne hi0]

/-- **정리 19.3 (일반 말러 기저 행렬식 가분성 마스터 정리)**:
임의의 유한 인덱스 `ι` (`N = Fintype.card ι`), 기저 인덱스 `κ`, 무게 함수 `wt : κ → ℕ`,
기저 행벡터 `basis : κ → ι → ℤ`, 차수 함수 `deg : ι → ℕ`에 대해:
- `minSum : ℕ → ℕ`이 단사 부분집합 위의 무게 합 하계이고,
- 행렬 `A`의 각 행 `i`가 `p^(wt m - deg i) ∣ a_i m`인 기저 전개와 `p^M` 오차로 표현되며,
- `∀ t ≤ N, E + ∑ i, deg i ≤ M * t + minSum (N - t)`이면,
반드시 `(p : ℤ) ^ E ∣ A.det`! -/
theorem mahler_matrix_det_dvd
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty κ]
    (p M E : ℕ) (wt : κ → ℕ) (basis : κ → ι → ℤ) (deg : ι → ℕ) (minSum : ℕ → ℕ)
    (hminSum : ∀ (S : Finset ι) (g : ι → κ),
      Set.InjOn g S → minSum S.card ≤ ∑ i ∈ S, wt (g i))
    (A : Matrix ι ι ℤ)
    (hA : ∀ i : ι, ∃ (T : Finset κ) (a : κ → ℤ),
      (∀ m ∈ T, (p : ℤ) ^ (wt m - deg i) ∣ a m) ∧
      (∀ j : ι, (p : ℤ) ^ M ∣ A i j - ∑ m ∈ T, a m * basis m j))
    (hE : ∀ t ≤ Fintype.card ι, E + ∑ i : ι, deg i ≤ M * t + minSum (Fintype.card ι - t)) :
    (p : ℤ) ^ E ∣ A.det := by
  classical
  -- 각 행마다 (T i, a i, err i) 선택: A i j = ∑ m ∈ T i, a i m * basis m j + p^M * err i j
  choose T a ha_dvd hA_cong using hA
  have herr_ex : ∀ i j : ι, ∃ e : ℤ, A i j - ∑ m ∈ T i, a i m * basis m j = (p : ℤ) ^ M * e :=
    fun i j => hA_cong i j
  choose err herr using herr_ex
  -- Option κ 로 통일: some m ↦ (a i m, basis m), none ↦ (p^M, err i)
  let Topt : ι → Finset (Option κ) := fun i => insert none ((T i).image some)
  let copt : ι → Option κ → ℤ := fun i opt =>
    match opt with
    | some m => a i m
    | none => (p : ℤ) ^ M
  let Ropt : ι → Option κ → (ι → ℤ) := fun i opt =>
    match opt with
    | some m => basis m
    | none => err i
  have hA_eq : ∀ i ∈ (Finset.univ : Finset ι),
      A i = fun j => ∑ opt ∈ Topt i, copt i opt * Ropt i opt j := by
    intro i _
    ext j
    dsimp [Topt]
    rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_image (by intro x _ y _ h; exact Option.some.inj h)]
    dsimp [copt, Ropt]
    linarith [herr i j]
  rw [det_eq_sum_row_choices (none : Option κ) Finset.univ Topt copt Ropt A hA_eq]
  refine Finset.dvd_sum fun f hf => ?_
  simp only [Finset.mem_univ, ite_true] at hf ⊢
  set Mf : Matrix ι ι ℤ := Matrix.of fun i j => Ropt i (f i) j
  -- S := {i | (f i).isSome}
  set S : Finset ι := Finset.univ.filter fun i => (f i).isSome
  by_cases hinj : ∀ i₁ ∈ S, ∀ i₂ ∈ S, f i₁ = f i₂ → i₁ = i₂
  · -- 단사인 경우: 모든 항의 p-지수 합 ≥ E!
    have hprod_dvd : (p : ℤ) ^ E ∣ ∏ i : ι, copt i (f i) := by
      let exp : ι → ℕ := fun i =>
        match f i with
        | some m => wt m - deg i
        | none => M
      have hterm_dvd : ∀ i : ι, (p : ℤ) ^ (exp i) ∣ copt i (f i) := by
        intro i
        have hfi : f i ∈ Topt i := Fintype.mem_piFinset.mp hf i
        cases hopt : f i with
        | none => dsimp [exp, copt]; simp only [hopt]; exact dvd_refl _
        | some m =>
          dsimp [exp, copt]; simp only [hopt]
          have hmT : m ∈ T i := by
            rw [hopt] at hfi
            rcases Finset.mem_insert.mp hfi with h1 | h2
            · exact absurd h1 (by simp)
            · rcases Finset.mem_image.mp h2 with ⟨m', hm', hm'eq⟩
              exact Option.some.inj hm'eq ▸ hm'
          exact ha_dvd i m hmT
      have hpow_dvd : (p : ℤ) ^ (∑ i : ι, exp i) ∣ ∏ i : ι, copt i (f i) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hterm_dvd i
      have hE_le : E ≤ ∑ i : ι, exp i := by
        set Sc := Finset.univ \ S
        set t := Sc.card
        have ht_def : t = (Finset.univ \ S).card := rfl
        have ht_le : t ≤ Fintype.card ι := by
          calc
            t ≤ (Finset.univ : Finset ι).card := Finset.card_le_card Finset.sdiff_subset
            _ = Fintype.card ι := Finset.card_univ
        have hS_card : S.card = Fintype.card ι - t := by
          have hu := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
          rw [Finset.card_univ] at hu
          omega
        have hsum_split : ∑ i : ι, exp i = (∑ i ∈ Sc, exp i) + (∑ i ∈ S, exp i) := by
          have hu : (Finset.univ : Finset ι) = Sc ∪ S := (Finset.sdiff_union_of_subset (Finset.subset_univ S)).symm
          have hd : Disjoint Sc S := Finset.sdiff_disjoint
          conv_lhs => rw [hu]
          exact Finset.sum_union hd
        have hSc_sum : ∑ i ∈ Sc, exp i = M * t := by
          have hconst : ∀ i ∈ Sc, exp i = M := by
            intro i hi
            have hnotS : i ∉ S := (Finset.mem_sdiff.mp hi).2
            have hnone : f i = none := by
              cases hopt : f i with
              | none => rfl
              | some m =>
                exfalso; apply hnotS
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hopt]⟩
            dsimp [exp]; rw [hnone]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
        have hS_lb : minSum S.card ≤ (∑ i ∈ S, exp i) + ∑ i ∈ S, deg i := by
          rcases S.eq_empty_or_nonempty with hSempty | ⟨i₀, hi₀⟩
          · have h0 := hminSum ∅ (fun _ => Classical.arbitrary κ) (by simp)
            simpa [hSempty] using h0
          · have hex_m : ∀ i ∈ S, ∃ m : κ, f i = some m := fun i hi =>
              Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
            let m₀ : κ := Classical.choose (hex_m i₀ hi₀)
            let g : ι → κ := fun i => if hi : i ∈ S then Classical.choose (hex_m i hi) else m₀
            have hg_eq : ∀ i ∈ S, f i = some (g i) := fun i hi => by
              simp only [g, hi, dite_true]
              exact Classical.choose_spec (hex_m i hi)
            have hg_inj : Set.InjOn g S := by
              intro i₁ hi₁ i₂ hi₂ hgeq
              have h1 := hg_eq i₁ hi₁
              have h2 := hg_eq i₂ hi₂
              rw [hgeq] at h1
              exact hinj i₁ hi₁ i₂ hi₂ (h1.trans h2.symm)
            have hms := hminSum S g hg_inj
            have hadd : ∑ i ∈ S, wt (g i) ≤ (∑ i ∈ S, exp i) + ∑ i ∈ S, deg i := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i hi => ?_
              have hexpi : exp i = wt (g i) - deg i := by
                dsimp [exp]; rw [hg_eq i hi]
              omega
            exact le_trans hms hadd
        have hdeg_le : ∑ i ∈ S, deg i ≤ ∑ i : ι, deg i :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have hEt := hE t ht_le
        rw [← hS_card] at hEt
        omega
      exact (pow_dvd_pow (p : ℤ) hE_le).trans hpow_dvd
    exact dvd_mul_of_dvd_left hprod_dvd _
  · -- 단사가 아닌 경우: 서로 다른 두 행 i₁ ≠ i₂ 가 같은 some m 을 선택 ⇒ 두 행이 동일 ⇒ det = 0!
    push Not at hinj
    rcases hinj with ⟨i₁, hi₁, i₂, hi₂, heq_f, hne⟩
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi₁).2 with ⟨m, hm1⟩
    have hm2 : f i₂ = some m := heq_f.symm.trans hm1
    have hrow_eq : Mf i₁ = Mf i₂ := by
      ext j
      dsimp [Mf]
      simp only [hm1, hm2, Ropt]
    rw [Matrix.det_zero_of_row_eq hne hrow_eq, mul_zero]
    exact dvd_zero _

/-! ## 3. 1변수 말러 행렬식 가분성 (`sum_distinct_nat_ge` & `mahler_1d_det_dvd`) -/

/-- 서로 다른 자연수 `s`개의 합은 `s * (s - 1) / 2` 이상이다! -/
theorem sum_distinct_nat_ge {ι : Type*} (S : Finset ι) (g : ι → ℕ) (hinj : Set.InjOn g S) :
    S.card * (S.card - 1) / 2 ≤ ∑ i ∈ S, g i := by
  classical
  -- 2 * ∑ g ≥ s * (s - 1) 을 s 에 대한 귀납법으로 증명 (최댓값 하나씩 제거!)
  suffices h2 : S.card * (S.card - 1) ≤ 2 * ∑ i ∈ S, g i by omega
  induction hcard : S.card generalizing S with
  | zero => simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_max_image S g hne with ⟨i₀, hi₀, hmax⟩
    set S' := S.erase i₀
    have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem hi₀, hcard]; simp
    have hinj' : Set.InjOn g S' := hinj.mono (Finset.erase_subset i₀ S)
    have hih := ih S' hinj' hS'_card
    -- g i₀ ≥ k (S 의 원소가 k + 1 개이고 g 가 S 위에서 단사이므로 image 의 최댓값 ≥ k!)
    have hgi₀_ge : k ≤ g i₀ := by
      have himg_card : (S.image g).card = k + 1 := by
        rw [Finset.card_image_of_injOn hinj, hcard]
      have himg_sub : S.image g ⊆ Finset.range (g i₀ + 1) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax i hi))
      have hle := Finset.card_le_card himg_sub
      rw [himg_card, Finset.card_range] at hle
      omega
    have hsum_split : ∑ i ∈ S, g i = g i₀ + ∑ i ∈ S', g i :=
      (Finset.add_sum_erase S g hi₀).symm
    rw [hsum_split]
    have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, hmul]
    omega

/-- **정리 19.4 (1변수 말러 행렬식 가분성)**:
`N = Fintype.card ι ≤ M`이고, 각 행 `i`가 `z_j^{deg i} * (1 + p * d_i)^{z_j}`와 `mod p^M` 합동이면
`p ^ (N * (N - 1) / 2 - ∑ i, deg i) ∣ A.det`! -/
theorem mahler_1d_det_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p M : ℕ) (hMN : Fintype.card ι ≤ M) (z : ι → ℕ) (deg : ι → ℕ) (d : ι → ℤ)
    (A : Matrix ι ι ℤ)
    (hA : ∀ i j : ι, (p : ℤ) ^ M ∣ A i j - (z j : ℤ) ^ (deg i) * (1 + (p : ℤ) * d i) ^ (z j)) :
    (p : ℤ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2 - ∑ i : ι, deg i) ∣ A.det := by
  set N := Fintype.card ι with hN_eq
  by_cases hdeg : ∑ i : ι, deg i ≤ N * (N - 1) / 2
  · refine mahler_matrix_det_dvd p M (N * (N - 1) / 2 - ∑ i : ι, deg i) id
      (fun m j => ((z j).choose m : ℤ)) deg (fun s => s * (s - 1) / 2)
      (fun S g hinj => sum_distinct_nat_ge S g hinj) A ?_ ?_
    · intro i
      rcases mahler_expansion_pow_mul_one_add p (d i) (deg i) M with ⟨a, ha_dvd, ha_cong⟩
      refine ⟨Finset.range (M + deg i), a, fun m _ => ha_dvd m, fun j => ?_⟩
      have h1 := hA i j
      have h2 := ha_cong (z j)
      have hrew : A i j - ∑ m ∈ Finset.range (M + deg i), a m * ((z j).choose m : ℤ) =
          (A i j - (z j : ℤ) ^ (deg i) * (1 + (p : ℤ) * d i) ^ (z j)) +
          ((z j : ℤ) ^ (deg i) * (1 + (p : ℤ) * d i) ^ (z j) -
            ∑ m ∈ Finset.range (M + deg i), a m * ((z j).choose m : ℤ)) := by ring
      rw [hrew]
      exact dvd_add h1 h2
    · intro t ht
      rw [← hN_eq] at ht ⊢
      have htri : N * (N - 1) / 2 ≤ M * t + (N - t) * (N - t - 1) / 2 := by
        have heven1 : Even (N * (N - 1)) := Nat.even_mul_pred_self N
        have heven2 : Even ((N - t) * (N - t - 1)) := Nat.even_mul_pred_self (N - t)
        have h2 : N * (N - 1) ≤ 2 * (M * t) + (N - t) * (N - t - 1) := by
          have hNt : N * (N - 1) ≤ 2 * (N * t) + (N - t) * (N - t - 1) := by
            rcases Nat.eq_zero_or_pos N with hN0 | hN
            · simp [hN0]
            · rcases Nat.eq_zero_or_pos (N - t) with h0 | hpos
              · have htN : t = N := by omega
                subst htN
                have : N - 1 ≤ 2 * N := by omega
                nlinarith
              · zify [ht, hN, hpos]
                nlinarith
          have hMt : N * t ≤ M * t := Nat.mul_le_mul_right t hMN
          omega
        rcases heven1 with ⟨k1, hk1⟩
        rcases heven2 with ⟨k2, hk2⟩
        omega
      omega
  · have hzero : N * (N - 1) / 2 - ∑ i : ι, deg i = 0 := by omega
    rw [hzero, pow_zero]
    exact one_dvd _

/-! ## 4. 단일 밑 `γ` 리프트 (`exists_common_base_mod_pow`) 및 행렬식 상계 -/

/-- `p`가 소수이고 `x ≡ 1 (mod p)` (단 `p = 2`이면 `mod 4`)이면,
모든 `k : ℕ`에 대해 `p ^ (k + 1) ∣ x ^ (p ^ k) - 1`. -/
lemma pow_prime_pow_sub_one_dvd {p : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : (p : ℤ) ∣ x - 1) (hx2 : p = 2 → (4 : ℤ) ∣ x - 1) :
    ∀ k : ℕ, (p : ℤ) ^ (k + 1) ∣ x ^ (p ^ k) - 1 := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hstep : ∀ (m : ℕ) (y : ℤ), (p = 2 → 2 ≤ m) → 1 ≤ m →
        (p : ℤ) ^ m ∣ y - 1 → (p : ℤ) ^ (m + 1) ∣ y ^ p - 1 := by
      intro m y hm2 hm1 hmy
      rcases hmy with ⟨t, ht⟩
      have hy : y = 1 + (p : ℤ) ^ m * t := by linarith
      rw [hy, add_comm (1 : ℤ) ((p : ℤ) ^ m * t), add_pow]
      simp only [one_pow, mul_one]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
      refine Finset.dvd_sum fun j hj => ?_
      -- 항: ((p^m * t)^(j + 1)) * C(p, j + 1)
      rcases j with _ | j'
      · -- j + 1 = 1: p^m * t * p = p^(m+1) * t
        simp only [zero_add, pow_one, Nat.choose_one_right]
        refine ⟨t, ?_⟩; rw [pow_succ]; ring
      · -- j + 1 = j' + 2 ≥ 2: p^(m * (j' + 2)) 은 p^(m + 1) 의 배수!
        have hexp : m + 1 ≤ m * (j' + 2) := by
          rcases hp.eq_two_or_odd' with rfl | hodd
          · have := hm2 rfl; nlinarith
          · -- 만약 j' + 2 < p 이면 p ∣ C(p, j' + 2) 이고 m * (j' + 2) ≥ 2 * m ≥ m + 1!
            nlinarith
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hexp) _) _
    rcases hp.eq_two_or_odd' with rfl | hodd
    · -- p = 2 일 때는 k = 0 에서 이미 4 ∣ x - 1 이므로 k + 2 ≥ 2!
      have h2 : ∀ n : ℕ, (2 : ℤ) ^ (n + 2) ∣ x ^ (2 ^ n) - 1 := by
        intro n
        induction n with
        | zero => simpa using hx2 rfl
        | succ n ihn =>
          conv_rhs => rw [pow_succ, pow_mul]
          exact hstep (n + 2) (x ^ (2 ^ n)) (fun _ => by omega) (by omega) ihn
      exact (pow_dvd_pow (2 : ℤ) (by omega : k + 1 + 1 ≤ k + 1 + 2)).trans (h2 (k + 1))
    · conv_rhs => rw [pow_succ, pow_mul]
      exact hstep (k + 1) (x ^ (p ^ k)) (fun h => by rw [h] at hodd; exact absurd hodd (by decide)) (by omega) ih

private lemma int_sub_dvd_pow_sub_pow (a b : ℤ) (n : ℕ) : a - b ∣ a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrew : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_mul_right _ _)

/-- **정리 19.5 (단일 밑 `γ` 리프트)**:
소수 `p`, `M ≥ 1`, `α₁ ≡ α₂ ≡ 1 (mod p)` (`p = 2`이면 `mod 4`), `p ∤ b₂`,
그리고 `p^M ∣ α₁^b₁ - α₂^b₂`이면, 자연수 `γ`가 존재하여:
1. `p ∣ (γ : ℤ) - 1`,
2. `p^M ∣ γ^b₂ - α₁`,
3. `p^M ∣ γ^b₁ - α₂`! -/
theorem exists_common_base_mod_pow {p M b₁ b₂ : ℕ} (hp : p.Prime)
    {α₁ α₂ : ℕ}
    (hα₁ : (p : ℤ) ∣ (α₁ : ℤ) - 1) (hα₁2 : p = 2 → (4 : ℤ) ∣ (α₁ : ℤ) - 1)
    (hα₂ : (p : ℤ) ∣ (α₂ : ℤ) - 1) (hα₂2 : p = 2 → (4 : ℤ) ∣ (α₂ : ℤ) - 1)
    (hb₂ : ¬ p ∣ b₂)
    (hcong : (p : ℤ) ^ M ∣ (α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂) :
    ∃ γ : ℕ, (p : ℤ) ∣ (γ : ℤ) - 1 ∧
      (p : ℤ) ^ M ∣ (γ : ℤ) ^ b₂ - (α₁ : ℤ) ∧
      (p : ℤ) ^ M ∣ (γ : ℤ) ^ b₁ - (α₂ : ℤ) := by
  -- p^M 과 b₂ 가 서로소이므로 u * b₂ ≡ 1 (mod p^M) 인 자연수 u 선택!
  have hcop : b₂.Coprime (p ^ M) := (hp.coprime_iff_not_dvd.mpr hb₂).symm.pow_right M
  rcases hcop.isCoprime with ⟨u₀, v₀, huv⟩
  -- u := (u₀ % p^M).toNat + p^M > 0 이므로 u * b₂ = 1 + t * p^M (t : ℕ)!
  have hpM_pos : 0 < p ^ M := pow_pos hp.pos M
  set r₀ : ℤ := u₀ % ((p ^ M : ℕ) : ℤ)
  have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg u₀ (by positivity)
  set u : ℕ := r₀.toNat + p ^ M
  have hu_pos : 0 < u := by omega
  have hb₂_pos : 0 < b₂ := Nat.pos_of_ne_zero (fun h => hb₂ (h ▸ dvd_zero p))
  have hub_ge1 : 1 ≤ u * b₂ := Nat.mul_pos hu_pos hb₂_pos
  have hub_mod : ((p ^ M : ℕ) : ℤ) ∣ (u : ℤ) * (b₂ : ℤ) - 1 := by
    have hr₀_eq : (r₀.toNat : ℤ) = r₀ := Int.toNat_of_nonneg hr₀_nn
    have hdiv_r : ((p ^ M : ℕ) : ℤ) ∣ r₀ - u₀ := by
      refine ⟨-(u₀ / ((p ^ M : ℕ) : ℤ)), ?_⟩
      have h := Int.mul_ediv_add_emod u₀ ((p ^ M : ℕ) : ℤ)
      change u₀ % ((p ^ M : ℕ) : ℤ) - u₀ = ((p ^ M : ℕ) : ℤ) * -(u₀ / ((p ^ M : ℕ) : ℤ))
      linarith
    have hu_sub : (u : ℤ) - u₀ = (r₀ - u₀) + ((p ^ M : ℕ) : ℤ) := by
      dsimp [u]; rw [hr₀_eq]; ring
    have hdvd_u : ((p ^ M : ℕ) : ℤ) ∣ (u : ℤ) - u₀ := by
      rw [hu_sub]; exact dvd_add hdiv_r (dvd_refl _)
    have hrew : (u : ℤ) * (b₂ : ℤ) - 1 = ((u : ℤ) - u₀) * (b₂ : ℤ) - v₀ * ((p ^ M : ℕ) : ℤ) := by
      calc
        (u : ℤ) * (b₂ : ℤ) - 1 = (u : ℤ) * (b₂ : ℤ) - (u₀ * (b₂ : ℤ) + v₀ * ((p ^ M : ℕ) : ℤ)) := by
          rw [huv]
        _ = ((u : ℤ) - u₀) * (b₂ : ℤ) - v₀ * ((p ^ M : ℕ) : ℤ) := by ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_left hdvd_u _) (dvd_mul_left _ _)
  have hub_nat : p ^ M ∣ u * b₂ - 1 := by
    rw [← Int.ofNat_dvd, Int.ofNat_sub hub_ge1]
    simpa [Nat.cast_mul, Nat.cast_pow] using hub_mod
  rcases hub_nat with ⟨t, ht⟩
  have hub_eq : u * b₂ = 1 + p ^ M * t := by omega
  -- 공통 성질: x ≡ 1 (mod p / mod 4) ⇒ p^M ∣ x^(u * b₂) - x!
  have hpow_ub : ∀ x : ℤ, ((p : ℤ) ∣ x - 1) → (p = 2 → (4 : ℤ) ∣ x - 1) →
      (p : ℤ) ^ M ∣ x ^ (u * b₂) - x := by
    intro x hx hx2
    have hxM : (p : ℤ) ^ M ∣ x ^ (p ^ M) - 1 :=
      (pow_dvd_pow (p : ℤ) (by omega : M ≤ M + 1)).trans (pow_prime_pow_sub_one_dvd hp hx hx2 M)
    have hxt : (p : ℤ) ^ M ∣ (x ^ (p ^ M)) ^ t - 1 := by
      have hsub := int_sub_dvd_pow_sub_pow (x ^ (p ^ M)) 1 t
      rw [one_pow] at hsub
      exact hxM.trans hsub
    rw [hub_eq, pow_add, pow_one, pow_mul]
    have hrew : x * (x ^ p ^ M) ^ t - x = x * ((x ^ p ^ M) ^ t - 1) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_right hxt x
  -- 이제 γ := α₁ ^ u!
  refine ⟨α₁ ^ u, ?_, ?_, ?_⟩
  · -- 1) p ∣ γ - 1
    rw [Nat.cast_pow]
    have hsub := int_sub_dvd_pow_sub_pow (α₁ : ℤ) 1 u
    rw [one_pow] at hsub
    exact hα₁.trans hsub
  · -- 2) p^M ∣ γ^b₂ - α₁
    rw [Nat.cast_pow, ← pow_mul]
    exact hpow_ub (α₁ : ℤ) hα₁ hα₁2
  · -- 3) p^M ∣ γ^b₁ - α₂
    have hγb₁_1 : (p : ℤ) ∣ ((α₁ ^ u : ℕ) : ℤ) ^ b₁ - 1 := by
      rw [Nat.cast_pow, ← pow_mul]
      have hsub := int_sub_dvd_pow_sub_pow (α₁ : ℤ) 1 (u * b₁)
      rw [one_pow] at hsub
      exact hα₁.trans hsub
    have hγb₁_2 : p = 2 → (4 : ℤ) ∣ ((α₁ ^ u : ℕ) : ℤ) ^ b₁ - 1 := by
      intro hp2
      rw [Nat.cast_pow, ← pow_mul]
      have hsub := int_sub_dvd_pow_sub_pow (α₁ : ℤ) 1 (u * b₁)
      rw [one_pow] at hsub
      exact (hα₁2 hp2).trans hsub
    have h1 := hpow_ub (((α₁ ^ u : ℕ) : ℤ) ^ b₁) hγb₁_1 hγb₁_2
    have h2 := hpow_ub (α₂ : ℤ) hα₂ hα₂2
    -- ((α₁^u)^b₁)^(u * b₂) = ((α₁^(u * b₂))^b₁)^u ≡ (α₁^b₁)^u ≡ (α₂^b₂)^u = α₂^(u * b₂) (mod p^M)!
    have h3 : (p : ℤ) ^ M ∣ ((α₁ : ℤ) ^ (u * b₂)) ^ b₁ - (α₁ : ℤ) ^ b₁ :=
      (hpow_ub (α₁ : ℤ) hα₁ hα₁2).trans (int_sub_dvd_pow_sub_pow _ _ b₁)
    have h4 : (p : ℤ) ^ M ∣ ((α₁ : ℤ) ^ (u * b₂)) ^ b₁ - (α₂ : ℤ) ^ b₂ := by
      have hrew : ((α₁ : ℤ) ^ (u * b₂)) ^ b₁ - (α₂ : ℤ) ^ b₂ =
          (((α₁ : ℤ) ^ (u * b₂)) ^ b₁ - (α₁ : ℤ) ^ b₁) + ((α₁ : ℤ) ^ b₁ - (α₂ : ℤ) ^ b₂) := by ring
      rw [hrew]; exact dvd_add h3 hcong
    have h5 : (p : ℤ) ^ M ∣ (((α₁ : ℤ) ^ (u * b₂)) ^ b₁) ^ u - ((α₂ : ℤ) ^ b₂) ^ u :=
      h4.trans (int_sub_dvd_pow_sub_pow _ _ u)
    have h5' : (p : ℤ) ^ M ∣ (((α₁ ^ u : ℕ) : ℤ) ^ b₁) ^ (u * b₂) - (α₂ : ℤ) ^ (u * b₂) := by
      have hl : (((α₁ ^ u : ℕ) : ℤ) ^ b₁) ^ (u * b₂) = (((α₁ : ℤ) ^ (u * b₂)) ^ b₁) ^ u := by
        rw [Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      have hr : (α₂ : ℤ) ^ (u * b₂) = ((α₂ : ℤ) ^ b₂) ^ u := by
        rw [← pow_mul, mul_comm]
      rwa [hl, hr]
    have hfinal : ((α₁ ^ u : ℕ) : ℤ) ^ b₁ - (α₂ : ℤ) =
        -((((α₁ ^ u : ℕ) : ℤ) ^ b₁) ^ (u * b₂) - ((α₁ ^ u : ℕ) : ℤ) ^ b₁) +
        ((((α₁ ^ u : ℕ) : ℤ) ^ b₁) ^ (u * b₂) - (α₂ : ℤ) ^ (u * b₂)) +
        ((α₂ : ℤ) ^ (u * b₂) - (α₂ : ℤ)) := by ring
    rw [hfinal]
    exact dvd_add (dvd_add (dvd_neg.mpr h1) h5') h2

/-! ## 5. 정수 행렬식의 라이프니츠 상계 (`abs_det_le_factorial_mul_prod`) -/

/-- **정리 19.6 (정수 행렬식 상계)**:
각 행 `i`의 모든 원소가 `|A i j| ≤ B i`이면 `|A.det| ≤ (Fintype.card ι)! * ∏ i, B i`. -/
theorem abs_det_le_factorial_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (B : ι → ℤ) (hB : ∀ i j, |A i j| ≤ B i) :
    |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * ∏ i : ι, B i := by
  rw [Matrix.det_apply]
  have hB_nn : ∀ i, 0 ≤ B i := fun i => le_trans (abs_nonneg (A i i)) (hB i i)
  calc
    |∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, A (σ i) i|
        ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℤ) • ∏ i : ι, A (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i : ι, B i := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : |(Equiv.Perm.sign σ : ℤ) • ∏ i : ι, A (σ i) i| = |∏ i : ι, A (σ i) i| := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, Finset.abs_prod]
          have hperm : ∏ i : ι, B i = ∏ i : ι, B (σ i) :=
            (Equiv.prod_comp σ B).symm
          rw [hperm]
          exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hB (σ i) i)
    _ = ((Fintype.card (Equiv.Perm ι) : ℕ) : ℤ) * ∏ i : ι, B i := by simp
    _ = ((Fintype.card ι).factorial : ℤ) * ∏ i : ι, B i := by rw [Fintype.card_perm]

end AbcResearch
