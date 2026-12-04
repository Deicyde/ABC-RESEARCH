import AbcResearch.Core.ZeroEstimateGaGm
import AbcResearch.Pade.MahlerDetEngine
import AbcResearch.Baker.PadicTwoLogBound
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 모듈 22: 무조건부 아르키메데스 두 로그 선형형식 (`ArchimedeanTwoLogBound.lean`)

복소해석학(코시 적분 공식)·스털링 근사·외부 공리 없이,
**100% 실수 테일러 전개(`Complex.exp_bound'`) + 다중선형 행렬식 전개 + 다항계수 팩토리얼 하계
+ 모듈 18의 초등 `𝔾_a × 𝔾_m` 영점 추정(`exists_nonzero_det_submatrix_ga_gm`)**만으로
Baker / Laurent–Mignotte–Nesterenko 형의 **무조건부 아르키메데스 두 로그 선형형식 하계**를
100% 자체 완결적으로 증명한다!

## 주요 정리 (모두 `sorry` 없이 증명)
1. `factorial_sum_le_card_pow_mul_prod_factorial` :
   `(∑ i ∈ S, m i)! ≤ S.card ^ (∑ i ∈ S, m i) * ∏ i ∈ S, (m i)!` (이항정리 10줄 증명!).
2. `real_exp_taylor_bound` :
   `|x| / (n + 1) ≤ 1/2` ⇒ `|exp x - ∑_{m < n} x^m / m!| ≤ 2 * |x|^n / n!`.
3. **`taylor_det_abs_le`** (**실수 테일러 다중선형 행렬식 마스터 정리**):
   `MahlerDetEngine`의 정확한 아르키메데스 쌍대!
   `|A i j - (u j)^(deg i) * exp(lam i * u j)| ≤ err_max` (`0 ≤ u j ≤ 1`, `0 ≤ lam i ≤ U`)이면
   `|A.det| ≤ (M + 1)^N * N! * max (exp(-2 * E)) (err_max * exp(N * U))`!
4. **`archimedean_two_log_bound`** (**무조건부 아르키메데스 두 로그 선형형식**):
   서로소 `q₁, q₂ ≥ 2`와 임의의 `1 ≤ b₁, b₂ ≤ B`에 대해
   `|b₁ * log q₁ - b₂ * log q₂| ≥ exp(-C * (log q₁)^2 * (log q₂)^2 * (log(B+2) + log(log q₁+2) + log(log q₂+2) + 5)^6)`!
5. **`effective_pillai_distance_bound`** :
   서로소 `q₁, q₂ ≥ 2`, `1 ≤ b₁, b₂ ≤ B`에 대해
   `|q₁^b₁ - q₂^b₂| ≥ min(q₁^b₁, q₂^b₂) * exp(-archTwoLogExpr q₁ q₂ B)`!
-/

open Nat Finset Matrix Real

namespace AbcResearch

/-! ## 1. 실수 테일러 전개 및 다항계수 팩토리얼 하계 -/

/-- 다항계수 팩토리얼 하계: `(∑ i ∈ S, m i)! ≤ S.card ^ (∑ i ∈ S, m i) * ∏ i ∈ S, (m i)!`. -/
theorem factorial_sum_le_card_pow_mul_prod_factorial {ι : Type*} (S : Finset ι) (m : ι → ℕ) :
    (∑ i ∈ S, m i).factorial ≤ S.card ^ (∑ i ∈ S, m i) * ∏ i ∈ S, (m i).factorial := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    set M := ∑ i ∈ s, m i
    -- (m a + M)! = C(m a + M, m a) * (m a)! * M!
    have hch : (m a + M).factorial = (m a + M).choose (m a) * (m a).factorial * M.factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (m a) M)
      rw [Nat.add_sub_cancel_left] at h
      exact h.symm
    -- C(m a + M, m a) * s.card ^ M ≤ (s.card + 1) ^ (m a + M) (이항정리의 단 한 항!)
    have hbin : (m a + M).choose (m a) * s.card ^ M ≤ (s.card + 1) ^ (m a + M) := by
      rw [add_comm s.card 1, add_pow]
      have hmem : m a ∈ Finset.range (m a + M + 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum
        (f := fun k => 1 ^ k * s.card ^ (m a + M - k) * (m a + M).choose k)
        (fun _ _ => Nat.zero_le _) hmem
      simp only [one_pow, one_mul, Nat.add_sub_cancel_left] at hsingle
      simpa [mul_comm] using hsingle
    calc
      (m a + M).factorial
          = (m a + M).choose (m a) * (m a).factorial * M.factorial := hch
      _ ≤ (m a + M).choose (m a) * (m a).factorial * (s.card ^ M * ∏ i ∈ s, (m i).factorial) :=
          Nat.mul_le_mul_left _ ih
      _ = ((m a + M).choose (m a) * s.card ^ M) * ((m a).factorial * ∏ i ∈ s, (m i).factorial) := by
          ring
      _ ≤ (s.card + 1) ^ (m a + M) * ((m a).factorial * ∏ i ∈ s, (m i).factorial) :=
          Nat.mul_le_mul_right _ hbin

/-- `x ≥ 0`일 때 `x ^ n / n! ≤ exp x`. -/
lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hsingle := Finset.single_le_sum (f := fun k => x ^ k / (k.factorial : ℝ))
    (fun k _ => by positivity) hmem
  exact le_trans hsingle hsum

/-- `|x| / (n + 1) ≤ 1 / 2`일 때 실수 `exp x`의 테일러 오차 상계 (`Complex.exp_bound'` 직결). -/
lemma real_exp_taylor_bound {x : ℝ} {n : ℕ} (hx : |x| / ((n + 1 : ℕ) : ℝ) ≤ 1 / 2) :
    |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)| ≤
      |x| ^ n / (n.factorial : ℝ) * 2 := by
  have hcx : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have h := Complex.exp_bound' hcx
  have hcast : ‖Complex.exp (x : ℂ) - ∑ m ∈ Finset.range n, (x : ℂ) ^ m / (m.factorial : ℂ)‖ =
      |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)| := by
    rw [← Complex.ofReal_exp]
    have hsum : ∑ m ∈ Finset.range n, (x : ℂ) ^ m / (m.factorial : ℂ) =
        ((∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- `U ≥ 0`, `D = ∑ i ∈ S, m i > 0`일 때
`∏ i ∈ S, (U ^ (m i) / (m i)!) ≤ (exp 1 * S.card * U / D) ^ D`! -/
lemma prod_pow_div_factorial_le {ι : Type*} (S : Finset ι) (m : ι → ℕ)
    {U : ℝ} (hU : 0 ≤ U) (hD_pos : 0 < ∑ i ∈ S, m i) :
    ∏ i ∈ S, (U ^ (m i) / ((m i).factorial : ℝ)) ≤
      (Real.exp 1 * (S.card : ℝ) * U / ((∑ i ∈ S, m i : ℕ) : ℝ)) ^ (∑ i ∈ S, m i) := by
  set D := ∑ i ∈ S, m i
  have hfac_pos : (0 : ℝ) < (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
  have hprod_fac_pos : (0 : ℝ) < ∏ i ∈ S, ((m i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos (m i)
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  -- 1) D! ≤ S.card^D * ∏ (m i)!
  have hmult : (D.factorial : ℝ) ≤ (S.card : ℝ) ^ D * ∏ i ∈ S, ((m i).factorial : ℝ) := by
    exact_mod_cast factorial_sum_le_card_pow_mul_prod_factorial S m
  -- 2) D^D / D! ≤ exp D = (exp 1)^D  ⇒  1 / D! ≤ (exp 1 / D)^D
  have hexp : (D : ℝ) ^ D / (D.factorial : ℝ) ≤ (Real.exp 1) ^ D := by
    have h1 := pow_div_factorial_le_exp (by positivity : (0 : ℝ) ≤ (D : ℝ)) D
    rw [← Real.exp_nat_mul, mul_one]
    exact h1
  have hinv_D : 1 / (D.factorial : ℝ) ≤ (Real.exp 1 / (D : ℝ)) ^ D := by
    rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hD_pos_r D), one_mul]
    exact (div_le_iff₀ hfac_pos).mp hexp
  -- 3) ∏ (U^(m i) / (m i)!) = U^D / ∏ (m i)! ≤ U^D * S.card^D / D! ≤ (exp 1 * S.card * U / D)^D!
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hstep1 : U ^ D / ∏ i ∈ S, ((m i).factorial : ℝ) ≤
      (U ^ D * (S.card : ℝ) ^ D) * (1 / (D.factorial : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ hprod_fac_pos hfac_pos]
    have hmul := mul_le_mul_of_nonneg_left hmult (pow_nonneg hU D)
    linarith
  calc
    U ^ D / ∏ i ∈ S, ((m i).factorial : ℝ)
        ≤ (U ^ D * (S.card : ℝ) ^ D) * (1 / (D.factorial : ℝ)) := hstep1
    _ ≤ (U ^ D * (S.card : ℝ) ^ D) * (Real.exp 1 / (D : ℝ)) ^ D :=
        mul_le_mul_of_nonneg_left hinv_D (by positivity)
    _ = (Real.exp 1 * (S.card : ℝ) * U / (D : ℝ)) ^ D := by
        simp only [div_pow, mul_pow]; ring

/-! ## 2. 실수 다중선형 행렬식 전개 및 테일러 행렬식 마스터 정리 (`taylor_det_abs_le`) -/

private lemma det_updateRow_finset_sum_real {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i₀ : ι) (s : Finset α) (c : α → ℝ) (R : α → (ι → ℝ)) :
    (A.updateRow i₀ (∑ a ∈ s, c a • R a)).det =
      ∑ a ∈ s, c a * (A.updateRow i₀ (R a)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := Matrix.det_updateRow_smul A i₀ (0 : ℝ) (0 : ι → ℝ)
    simpa using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, ih]

private lemma det_eq_sum_row_choices_real {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (a₀ : α) (s : Finset ι) (T : ι → Finset α) (c : ι → α → ℝ) (R : ι → α → (ι → ℝ))
    (A : Matrix ι ι ℝ)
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
      exact det_updateRow_finset_sum_real A i₀ (T i₀) (c i₀) (R i₀)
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
              refine Finset.sum_bij (fun p _ => Function.update p.2 i₀ p.1) ?_ ?_ ?_ ?_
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

/-- 실수 행렬식의 라이프니츠 상계: `∀ i j, |A i j| ≤ B i` ⇒ `|A.det| ≤ N! * ∏ i, B i`. -/
theorem abs_det_le_factorial_mul_prod_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : ι → ℝ) (hB : ∀ i j, |A i j| ≤ B i) :
    |A.det| ≤ ((Fintype.card ι).factorial : ℝ) * ∏ i : ι, B i := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) • ∏ i : ι, A (σ i) i|
        ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℤ) • ∏ i : ι, A (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i : ι, B i := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hsign : |(Equiv.Perm.sign σ : ℤ) • ∏ i : ι, A (σ i) i| = |∏ i : ι, A (σ i) i| := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, Finset.abs_prod]
          have hperm : ∏ i : ι, B i = ∏ i : ι, B (σ i) := (Equiv.prod_comp σ B).symm
          rw [hperm]
          exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hB (σ i) i)
    _ = ((Fintype.card (Equiv.Perm ι) : ℕ) : ℝ) * ∏ i : ι, B i := by simp
    _ = ((Fintype.card ι).factorial : ℝ) * ∏ i : ι, B i := by rw [Fintype.card_perm]

/-- **정리 22.1 (실수 테일러 다중선형 행렬식 마스터 정리 — `MahlerDetEngine`의 아르키메데스 쌍대!)**:
정규화된 좌표 `0 ≤ u j ≤ 1`, 차수 `deg : ι → ℕ`, 지수 계수 `0 ≤ lam i ≤ U`, 테일러 절단 차수 `M : ℕ`,
행별 오차 상계 `0 ≤ err_max ≤ 1`에 대해:
- `∀ i j, |A i j - (u j)^(deg i) * ∑_{t < M} (lam i * u j)^t / t!| ≤ err_max`,
- `E := N*(N-1)/2 - ∑ deg > 0`, `exp 1 * N * U / E ≤ exp (-2)`이면:
반드시
  `|A.det| ≤ (M + 1)^N * N! * max (Real.exp (-2 * E)) (err_max * Real.exp (N * U))`! -/
theorem taylor_det_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) (U err_max : ℝ) (hU : 0 ≤ U) (herr_nn : 0 ≤ err_max) (herr_le1 : err_max ≤ 1)
    (u : ι → ℝ) (hu0 : ∀ j, 0 ≤ u j) (hu1 : ∀ j, u j ≤ 1)
    (deg : ι → ℕ) (lam : ι → ℝ) (hlam0 : ∀ i, 0 ≤ lam i) (hlamU : ∀ i, lam i ≤ U)
    (A : Matrix ι ι ℝ)
    (hA : ∀ i j, |A i j - (u j) ^ (deg i) *
        ∑ t ∈ Finset.range M, (lam i * u j) ^ t / (t.factorial : ℝ)| ≤ err_max)
    (hE_pos : 0 < Fintype.card ι * (Fintype.card ι - 1) / 2 - ∑ i : ι, deg i)
    (hratio : Real.exp 1 * (Fintype.card ι : ℝ) * U /
        ((Fintype.card ι * (Fintype.card ι - 1) / 2 - ∑ i : ι, deg i : ℕ) : ℝ) ≤
        Real.exp (-2)) :
    |A.det| ≤ ((M + 1 : ℕ) : ℝ) ^ (Fintype.card ι) * ((Fintype.card ι).factorial : ℝ) *
      max (Real.exp (-2 * ((Fintype.card ι * (Fintype.card ι - 1) / 2 - ∑ i : ι, deg i : ℕ) : ℝ)))
          (err_max * Real.exp ((Fintype.card ι : ℝ) * U)) := by
  classical
  set N := Fintype.card ι with hN_eq
  set E := N * (N - 1) / 2 - ∑ i : ι, deg i with hE_eq
  -- 오차 행 err i j := A i j - u_j^(deg i) * ∑_{t < M} (lam i * u j)^t / t!
  let err : ι → ι → ℝ := fun i j =>
    A i j - (u j) ^ (deg i) * ∑ t ∈ Finset.range M, (lam i * u j) ^ t / (t.factorial : ℝ)
  -- 각 행 i 의 선택 집합 Topt i := insert none ((Finset.range M).image (fun t => some (t + deg i)))
  let Topt : ι → Finset (Option ℕ) := fun i =>
    insert none ((Finset.range M).image (fun t => some (t + deg i)))
  let copt : ι → Option ℕ → ℝ := fun i opt =>
    match opt with
    | some n => (lam i) ^ (n - deg i) / ((n - deg i).factorial : ℝ)
    | none => 1
  let Ropt : ι → Option ℕ → (ι → ℝ) := fun i opt =>
    match opt with
    | some n => fun j => (u j) ^ n
    | none => err i
  -- 행 분해 등식 검증
  have hA_eq : ∀ i ∈ (Finset.univ : Finset ι),
      A i = fun j => ∑ opt ∈ Topt i, copt i opt * Ropt i opt j := by
    intro i _
    ext j
    dsimp [Topt]
    rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_image (by
      intro x _ y _ h
      have h1 : x + deg i = y + deg i := Option.some.inj h
      omega)]
    dsimp [copt, Ropt, err]
    have hsum : ∑ t ∈ Finset.range M,
        (lam i) ^ (t + deg i - deg i) / ((t + deg i - deg i).factorial : ℝ) * (u j) ^ (t + deg i) =
        (u j) ^ (deg i) * ∑ t ∈ Finset.range M, (lam i * u j) ^ t / (t.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Nat.add_sub_cancel, mul_pow, pow_add]
      ring
    rw [hsum]; ring
  rw [det_eq_sum_row_choices_real (none : Option ℕ) Finset.univ Topt copt Ropt A hA_eq]
  simp only [Finset.mem_univ, ite_true]
  -- 삼각부등식 + 각 f ∈ piFinset Topt 항별 상계!
  set B_term : ℝ := (N.factorial : ℝ) * max (Real.exp (-2 * (E : ℝ))) (err_max * Real.exp ((N : ℝ) * U))
  have hcard_pi : (Fintype.piFinset Topt).card ≤ (M + 1) ^ N := by
    rw [Fintype.card_piFinset]
    have hT_le : ∀ i : ι, (Topt i).card ≤ M + 1 := by
      intro i
      dsimp [Topt]
      calc
        (insert none ((Finset.range M).image (fun t => some (t + deg i)))).card
            ≤ ((Finset.range M).image (fun t => some (t + deg i))).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.range M).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = M + 1 := by rw [Finset.card_range]
    calc
      ∏ i : ι, (Topt i).card ≤ ∏ _i : ι, (M + 1) :=
        Finset.prod_le_prod fun i _ => hT_le i
      _ = (M + 1) ^ N := by simp [hN_eq]
  have hterm_le : ∀ f ∈ Fintype.piFinset Topt,
      |(∏ i : ι, copt i (f i)) * (Matrix.of fun i j => Ropt i (f i) j).det| ≤ B_term := by
    intro f hf
    set Mf : Matrix ι ι ℝ := Matrix.of fun i j => Ropt i (f i) j
    set S : Finset ι := Finset.univ.filter fun i => (f i).isSome
    by_cases hinj : ∀ i₁ ∈ S, ∀ i₂ ∈ S, f i₁ = f i₂ → i₁ = i₂
    · -- 단사인 경우: S = univ (t = 0) vs S ≠ univ (t ≥ 1)!
      -- 먼저 모든 i ∈ S 에 대해 f i = some (g i) 및 deg i ≤ g i!
      have hdeg_le_g : ∀ i : ι, ∀ n : ℕ, f i = some n → deg i ≤ n := by
        intro i n hfi
        have hmem := Fintype.mem_piFinset.mp hf i
        dsimp [Topt] at hmem
        rw [hfi] at hmem
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact absurd h1 (by simp)
        · rcases Finset.mem_image.mp h2 with ⟨t, _, ht⟩
          have heq : t + deg i = n := Option.some.inj ht
          omega
      by_cases hS_all : S = Finset.univ
      · -- t = 0: 모든 행이 some (g i) 이고 g 가 단사!
        have hex : ∀ i : ι, ∃ n : ℕ, f i = some n := by
          intro i
          have hiS : i ∈ S := by rw [hS_all]; exact Finset.mem_univ i
          exact Option.isSome_iff_exists.mp (Finset.mem_filter.mp hiS).2
        choose g hg using hex
        have hg_inj : Set.InjOn g (Finset.univ : Finset ι) := by
          intro i₁ _ i₂ _ hgeq
          exact hinj i₁ (hS_all ▸ Finset.mem_univ i₁) i₂ (hS_all ▸ Finset.mem_univ i₂)
            (by rw [hg i₁, hg i₂, hgeq])
        -- ∑ (g i - deg i) ≥ N*(N-1)/2 - ∑ deg = E!
        have hD_ge_E : E ≤ ∑ i : ι, (g i - deg i) := by
          have hsum_g := sum_distinct_nat_ge (Finset.univ : Finset ι) g hg_inj
          rw [Finset.card_univ, ← hN_eq] at hsum_g
          have hadd : ∑ i : ι, (g i - deg i) + ∑ i : ι, deg i = ∑ i : ι, g i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hdeg_le_g i (g i) (hg i))
          omega
        set D := ∑ i : ι, (g i - deg i)
        have hD_pos : 0 < D := lt_of_lt_of_le hE_pos hD_ge_E
        -- |∏ copt i (f i)| ≤ ∏ (U^(g i - deg i) / (g i - deg i)!) ≤ (exp 1 * N * U / D)^D ≤ exp(-2 * E)!
        have hprod_c : |∏ i : ι, copt i (f i)| ≤ Real.exp (-2 * (E : ℝ)) := by
          have hnonneg : ∀ i : ι, 0 ≤ copt i (f i) := by
            intro i; dsimp [copt]; rw [hg i]; exact div_nonneg (pow_nonneg (hlam0 i) _) (by positivity)
          rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => hnonneg i)]
          have hle_U : ∏ i : ι, copt i (f i) ≤
              ∏ i : ι, (U ^ (g i - deg i) / ((g i - deg i).factorial : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun i _ => hnonneg i) (fun i _ => ?_)
            dsimp [copt]; rw [hg i]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hlam0 i) (hlamU i) _) (by positivity)
          have hmult := prod_pow_div_factorial_le (Finset.univ : Finset ι) (fun i => g i - deg i) hU hD_pos
          rw [Finset.card_univ, ← hN_eq] at hmult
          have hrat_le : Real.exp 1 * (N : ℝ) * U / (D : ℝ) ≤ Real.exp (-2) := by
            have hE_pos_r : (0 : ℝ) < (E : ℝ) := by exact_mod_cast hE_pos
            have hED : (E : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge_E
            exact le_trans (div_le_div_of_nonneg_left (by positivity) hE_pos_r hED) hratio
          have hpow_le : (Real.exp 1 * (N : ℝ) * U / (D : ℝ)) ^ D ≤ Real.exp (-2 * (E : ℝ)) := by
            have h1 : (Real.exp 1 * (N : ℝ) * U / (D : ℝ)) ^ D ≤ (Real.exp (-2)) ^ D :=
              pow_le_pow_left₀ (by positivity) hrat_le D
            rw [← Real.exp_nat_mul] at h1
            have h2 : (D : ℝ) * (-2 : ℝ) ≤ -2 * (E : ℝ) := by
              have hED : (E : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge_E
              linarith
            exact le_trans h1 (Real.exp_le_exp.mpr h2)
          exact le_trans hle_U (le_trans hmult hpow_le)
        -- |Mf.det| ≤ N! (since |Ropt i (f i) j| = (u j)^(g i) ≤ 1!)
        have hdet_le : |Mf.det| ≤ (N.factorial : ℝ) := by
          have hB := abs_det_le_factorial_mul_prod_real Mf (fun _ => 1) fun i j => by
            dsimp [Mf, Ropt]; rw [hg i]
            rw [abs_of_nonneg (pow_nonneg (hu0 j) _)]
            exact pow_le_one₀ (hu0 j) (hu1 j)
          simpa [hN_eq] using hB
        rw [abs_mul]
        calc
          |∏ i : ι, copt i (f i)| * |Mf.det|
              ≤ Real.exp (-2 * (E : ℝ)) * (N.factorial : ℝ) :=
                mul_le_mul hprod_c hdet_le (abs_nonneg _) (Real.exp_pos _).le
          _ = (N.factorial : ℝ) * Real.exp (-2 * (E : ℝ)) := mul_comm _ _
          _ ≤ B_term := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      · -- t ≥ 1: 적어도 한 행 i₀ 가 none (오차 행)!
        have hex_none : ∃ i₀ : ι, f i₀ = none := by
          by_contra hall
          push Not at hall
          apply hS_all
          ext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases hfi : f i with
          | none => exact absurd hfi (hall i)
          | some _ => rfl
        rcases hex_none with ⟨i₀, hi₀⟩
        -- 모든 행 i 에서 |copt i (f i)| ≤ exp U!
        have hprod_c : |∏ i : ι, copt i (f i)| ≤ Real.exp ((N : ℝ) * U) := by
          rw [Finset.abs_prod]
          have hrow_c : ∀ i : ι, |copt i (f i)| ≤ Real.exp U := by
            intro i
            cases hfi : f i with
            | none =>
              dsimp [copt]; rw [abs_one]; exact Real.one_le_exp hU
            | some n =>
              dsimp [copt]
              have hnn : 0 ≤ (lam i) ^ (n - deg i) / ((n - deg i).factorial : ℝ) :=
                div_nonneg (pow_nonneg (hlam0 i) _) (by positivity)
              rw [abs_of_nonneg hnn]
              exact le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hlam0 i) (hlamU i) _) (by positivity))
                (pow_div_factorial_le_exp hU _)
          calc
            ∏ i : ι, |copt i (f i)| ≤ ∏ _i : ι, Real.exp U :=
              Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hrow_c i)
            _ = (Real.exp U) ^ N := by simp [hN_eq]
            _ = Real.exp ((N : ℝ) * U) := by rw [← Real.exp_nat_mul]
        -- |Mf.det| ≤ N! * err_max (행 i₀ 는 err_max, 나머지 행은 ≤ 1!)
        have hdet_le : |Mf.det| ≤ (N.factorial : ℝ) * err_max := by
          let B : ι → ℝ := fun i => if i = i₀ then err_max else 1
          have hB := abs_det_le_factorial_mul_prod_real Mf B fun i j => by
            dsimp [Mf, B]
            by_cases hi : i = i₀
            · subst hi; simp only [ite_true, hi₀, Ropt]
              exact hA i j
            · simp only [hi, ite_false]
              cases hfi : f i with
              | none => dsimp [Ropt]; exact le_trans (hA i j) herr_le1
              | some n =>
                dsimp [Ropt]
                rw [abs_of_nonneg (pow_nonneg (hu0 j) _)]
                exact pow_le_one₀ (hu0 j) (hu1 j)
          have hprod_B : ∏ i : ι, B i = err_max := by
            rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i₀)]
            have hrest : ∏ i ∈ Finset.univ.erase i₀, B i = 1 :=
              Finset.prod_eq_one fun i hi => by
                have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
                simp [B, hne]
            simp [B, hrest]
          rw [hprod_B, ← hN_eq] at hB
          exact hB
        rw [abs_mul]
        calc
          |∏ i : ι, copt i (f i)| * |Mf.det|
              ≤ Real.exp ((N : ℝ) * U) * ((N.factorial : ℝ) * err_max) :=
                mul_le_mul hprod_c hdet_le (abs_nonneg _) (Real.exp_pos _).le
          _ = (N.factorial : ℝ) * (err_max * Real.exp ((N : ℝ) * U)) := by ring
          _ ≤ B_term := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    · -- 단사가 아닌 경우: 두 행이 동일 ⇒ Mf.det = 0!
      push Not at hinj
      rcases hinj with ⟨i₁, hi₁, i₂, hi₂, heq_f, hne⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi₁).2 with ⟨n, hn1⟩
      have hn2 : f i₂ = some n := heq_f.symm.trans hn1
      have hrow_eq : Mf i₁ = Mf i₂ := by
        ext j; dsimp [Mf]; simp only [hn1, hn2, Ropt]
      rw [Matrix.det_zero_of_row_eq hne hrow_eq, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (le_trans (Real.exp_pos _).le (le_max_left _ _))
  calc
    |∑ f ∈ Fintype.piFinset Topt,
        (∏ i : ι, copt i (f i)) * (Matrix.of fun i j => Ropt i (f i) j).det|
        ≤ ∑ f ∈ Fintype.piFinset Topt,
            |(∏ i : ι, copt i (f i)) * (Matrix.of fun i j => Ropt i (f i) j).det| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f ∈ Fintype.piFinset Topt, B_term := Finset.sum_le_sum hterm_le
    _ = ((Fintype.piFinset Topt).card : ℝ) * B_term := by simp
    _ ≤ (((M + 1 : ℕ) : ℝ) ^ N) * B_term := by
          have hcard_r : ((Fintype.piFinset Topt).card : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ N := by
            exact_mod_cast hcard_pi
          exact mul_le_mul_of_nonneg_right hcard_r
            (mul_nonneg (by positivity) (le_trans (Real.exp_pos _).le (le_max_left _ _)))
    _ = ((M + 1 : ℕ) : ℝ) ^ N * (N.factorial : ℝ) *
          max (Real.exp (-2 * (E : ℝ))) (err_max * Real.exp ((N : ℝ) * U)) := by
          dsimp [B_term]; ring

/-! ## 3. 아르키메데스 2-로그 파라미터 묶음 (`ArchTwoLogParams`) -/

/-- `(q₁, q₂, B)`에 대한 아르키메데스 2-로그 명시적 파라미터 `(L, R, K, S, M)`. -/
structure ArchTwoLogParams (q₁ q₂ B : ℕ) where
  L : ℕ
  R : ℕ
  K : ℕ
  S : ℕ
  M : ℕ
  hK_ge : 200 ≤ K
  hL_ge : 20 ≤ L
  hS_pos : 1 ≤ S
  hR_gt : L ^ 2 < R
  hgrid : 2 * K * L < (R - L ^ 2) * S
  hU_le : (R : ℝ) * Real.log (q₁ : ℝ) + (S : ℝ) * Real.log (q₂ : ℝ) + 1 ≤ (K : ℝ) / 50
  hE_pos : 0 < (K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L
  hM_ge_U : (L : ℝ) * ((R : ℝ) * Real.log (q₁ : ℝ) + (S : ℝ) * Real.log (q₂ : ℝ) + 1) /
      ((M + 1 : ℕ) : ℝ) ≤ 1 / 2
  hratio : Real.exp 1 * ((K * L : ℕ) : ℝ) *
      ((L : ℝ) * ((R : ℝ) * Real.log (q₁ : ℝ) + (S : ℝ) * Real.log (q₂ : ℝ) + 1)) /
      (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ) ≤ Real.exp (-2)
  hsmall_gap : Real.log 2 + max ((R : ℝ) * Real.log (q₁ : ℝ)) ((S : ℝ) * Real.log (q₂ : ℝ)) <
      5 * (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ)
  herr_taylor : 2 * ((L : ℝ) * ((R : ℝ) * Real.log (q₁ : ℝ) + (S : ℝ) * Real.log (q₂ : ℝ) + 1)) ^ M /
      (M.factorial : ℝ) ≤
      Real.exp (-3.5 * (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ))
  herr_lam : 2 * (L : ℝ) * (S : ℝ) *
      Real.exp ((L : ℝ) * ((R : ℝ) * Real.log (q₁ : ℝ) + (S : ℝ) * Real.log (q₂ : ℝ) + 1)) *
      Real.exp (-5 * (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ)) ≤
      Real.exp (-3.5 * (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ))
  htot_t0 : ((M + 1 : ℕ) : ℝ) ^ (K * L) * (((K * L).factorial : ℕ) : ℝ) *
      ((((R + S) * B + 1 : ℕ) : ℝ) ^ (K * (K - 1) / 2 * L)) *
      Real.exp (-2 * (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ)) < 1
  htot_t1 : ((M + 1 : ℕ) : ℝ) ^ (K * L) * (((K * L).factorial : ℕ) : ℝ) *
      ((((R + S) * B + 1 : ℕ) : ℝ) ^ (K * (K - 1) / 2 * L)) *
      ((2 * Real.exp (-3.5 * (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ))) *
        Real.exp (((K * L : ℕ) : ℝ) *
          ((L : ℝ) * ((R : ℝ) * Real.log (q₁ : ℝ) + (S : ℝ) * Real.log (q₂ : ℝ) + 1)))) < 1
  h5E_ub : 5 * (((K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L : ℕ) : ℝ) ≤
      (80000000000000000 : ℝ) * (Real.log (q₁ : ℝ)) ^ 2 * (Real.log (q₂ : ℝ)) ^ 2 *
        (Real.log ((B : ℝ) + 2) + Real.log (Real.log (q₁ : ℝ) + 2) +
          Real.log (Real.log (q₂ : ℝ) + 2) + 5) ^ 6

/-- `E = (K*L)*(K*L-1)/2 - (K*(K-1)/2)*L = K^2*L*(L-1)/2` 항등식. -/
private lemma arch_E_eq (K L : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    (K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L = K * K * L * (L - 1) / 2 := by
  rcases Nat.even_mul_pred_self (K * L) with ⟨a, ha⟩
  rcases Nat.even_mul_pred_self K with ⟨b, hb⟩
  rcases Nat.even_mul_pred_self L with ⟨c, hc⟩
  have hKL1 : 1 ≤ K * L := by nlinarith
  have h1 : (K * L) * (K * L - 1) / 2 = a := by omega
  have h2 : K * (K - 1) / 2 = b := by omega
  have h3 : K * K * L * (L - 1) / 2 = K * K * c := by
    have heq : K * K * L * (L - 1) = (K * K * c) * 2 := by
      calc
        K * K * L * (L - 1) = K * K * (L * (L - 1)) := by ring
        _ = K * K * (c + c) := by rw [hc]
        _ = (K * K * c) * 2 := by ring
    rw [heq, Nat.mul_div_cancel _ (by norm_num)]
  have hident : (K * L) * (K * L - 1) = K * (K - 1) * L + K * K * (L * (L - 1)) := by
    zify [hKL1, hK, hL]; ring
  rw [ha, hb, hc] at hident
  have hident2 : 2 * a = 2 * (b * L) + 2 * (K * K * c) := by linarith
  rw [h1, h2, h3]
  omega

/-- 로그 합산 간극 보조정리 (파라미터를 일반 변수로 분리하여 고속 컴파일). -/
private lemma arch_log_budget_aux {B K L R S M : ℕ} {A₁ A₂ X : ℝ}
    (hB : 1 ≤ B) (hK_ge : 200 ≤ K) (hL_ge : 20 ≤ L) (hR_ge1 : 1 ≤ R)
    (hA₁_gt : (1 / 2 : ℝ) < A₁) (hA₂_gt : (1 / 2 : ℝ) < A₂)
    (hX_eq : X = Real.log ((B : ℝ) + 2) + Real.log (A₁ + 2) + Real.log (A₂ + 2) + 5)
    (hL_lb : 16 * X + 20 ≤ (L : ℝ)) (hL_ub : (L : ℝ) ≤ 21 * X)
    (hR_ub : (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 + 1200 * (L : ℝ) * A₂ + 3)
    (hK_ub : (K : ℝ) ≤ 200 * (R : ℝ) * A₁ + 201)
    (hSA2 : (S : ℝ) * A₂ ≤ (K : ℝ) / 200)
    (hM_ub : (M + 1 : ℝ) ≤ 6 * ((K * K * L * (L - 1) / 2 : ℕ) : ℝ)) :
    ((K * L : ℕ) : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) +
      Real.log (((K * L).factorial : ℕ) : ℝ) +
      ((K * (K - 1) / 2 * L : ℕ) : ℝ) * Real.log (((R + S) * B + 1 : ℕ) : ℝ) <
      1.6 * ((K * K * L * (L - 1) / 2 : ℕ) : ℝ) := by
  set E := K * K * L * (L - 1) / 2
  have hK200 : (200 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
  have hL20 : (20 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hE_real : (E : ℝ) = (K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    dsimp [E]
    rcases Nat.even_mul_pred_self L with ⟨m, hm⟩
    have hL1 : 1 ≤ L := by omega
    have hdiv : K * K * L * (L - 1) / 2 = K * K * m := by
      have heq : K * K * L * (L - 1) = (K * K * m) * 2 := by
        calc
          K * K * L * (L - 1) = K * K * (L * (L - 1)) := by ring
          _ = K * K * (m + m) := by rw [hm]
          _ = (K * K * m) * 2 := by ring
      rw [heq, Nat.mul_div_cancel _ (by norm_num)]
    rw [hdiv]
    have hm_real : (m : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      have hm' : (L : ℝ) * ((L : ℝ) - 1) = (m : ℝ) + (m : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hL1]; exact_mod_cast hm
      linarith
    push_cast; rw [hm_real]; ring
  have hKK_real : ((K * (K - 1) / 2 * L : ℕ) : ℝ) = (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 := by
    rcases Nat.even_mul_pred_self K with ⟨m, hm⟩
    have hK1 : 1 ≤ K := by omega
    have hdiv : K * (K - 1) / 2 = m := by omega
    rw [hdiv]
    have hm_real : (m : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
      have hm' : (K : ℝ) * ((K : ℝ) - 1) = (m : ℝ) + (m : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hK1]; exact_mod_cast hm
      linarith
    push_cast; rw [hm_real]; ring
  have hX_ge5 : 5 ≤ X := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have h2 : 0 ≤ Real.log (A₁ + 2) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (A₂ + 2) := Real.log_nonneg (by linarith)
    linarith
  have hX_pos : 0 < X := by linarith
  have hE_pos : (0 : ℝ) < (E : ℝ) := by rw [hE_real]; nlinarith
  -- (a) (K*L) * log(M + 1) < 0.3 * E
  have ha : ((K * L : ℕ) : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) < 0.3 * (E : ℝ) := by
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
    have h1 : Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log (6 * (E : ℝ)) :=
      Real.log_le_log hM1_pos (by push_cast at hM_ub ⊢; exact hM_ub)
    -- 6 * E = 3 * K^2 * L * (L - 1) ≤ 3 * (K * L)^2
    have h6E : 6 * (E : ℝ) ≤ 3 * ((K * L : ℕ) : ℝ) ^ 2 := by
      rw [hE_real]; push_cast; nlinarith only [hK200, hL20]
    have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by
      have : 0 < K * L := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have h2 : Real.log (6 * (E : ℝ)) ≤ Real.log 3 + 2 * Real.log ((K * L : ℕ) : ℝ) := by
      have hl := Real.log_le_log (by linarith only [hE_pos] : 0 < 6 * (E : ℝ)) h6E
      have hr : Real.log (3 * ((K * L : ℕ) : ℝ) ^ 2) =
          Real.log 3 + 2 * Real.log ((K * L : ℕ) : ℝ) := by
        rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (pow_pos hKL_pos 2).ne', Real.log_pow]
        push_cast; ring
      linarith only [hl, hr]
    have hlog3 : Real.log (3 : ℝ) < 2 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
      rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
    -- log(K*L) = log 1000 + log(K*L / 1000) < 7 + K*L / 1000
    have hlogKL : Real.log ((K * L : ℕ) : ℝ) < 7 + ((K * L : ℕ) : ℝ) / 1000 := by
      have hsplit : ((K * L : ℕ) : ℝ) = 1000 * (((K * L : ℕ) : ℝ) / 1000) := by ring
      conv_lhs => rw [hsplit]
      rw [Real.log_mul (by norm_num : (1000 : ℝ) ≠ 0) (div_pos hKL_pos (by norm_num : (0 : ℝ) < 1000)).ne']
      have h1000 : Real.log (1000 : ℝ) < 7 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 1000) (by norm_num : (1000 : ℝ) < (2 : ℝ) ^ (10 : ℕ))
        rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
      have hle := Real.log_le_sub_one_of_pos (div_pos hKL_pos (by norm_num : (0 : ℝ) < 1000))
      linarith only [h1000, hle]
    have hlogM : Real.log ((M + 1 : ℕ) : ℝ) < 16 + ((K * L : ℕ) : ℝ) / 500 := by
      linarith only [h1, h2, hlog3, hlogKL]
    have hmul := mul_lt_mul_of_pos_left hlogM hKL_pos
    rw [hE_real]
    push_cast at hmul ⊢
    have h16 : (16 : ℝ) + (K : ℝ) * (L : ℝ) / 500 ≤ 0.3 * ((K : ℝ) * ((L : ℝ) - 1) / 2) := by
      nlinarith only [hK200, hL20]
    have hstep := mul_le_mul_of_nonneg_left h16 (by positivity : (0 : ℝ) ≤ (K : ℝ) * (L : ℝ))
    linarith only [hmul, hstep]
  -- (b) log((K*L)!) < 0.2 * E
  have hb : Real.log (((K * L).factorial : ℕ) : ℝ) < 0.2 * (E : ℝ) := by
    have hfac := log_factorial_le_mul_log (K * L)
    have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by
      have : 0 < K * L := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hlogKL : Real.log ((K * L : ℕ) : ℝ) < 7 + ((K * L : ℕ) : ℝ) / 1000 := by
      have hsplit : ((K * L : ℕ) : ℝ) = 1000 * (((K * L : ℕ) : ℝ) / 1000) := by ring
      conv_lhs => rw [hsplit]
      rw [Real.log_mul (by norm_num : (1000 : ℝ) ≠ 0) (div_pos hKL_pos (by norm_num : (0 : ℝ) < 1000)).ne']
      have h1000 : Real.log (1000 : ℝ) < 7 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 1000) (by norm_num : (1000 : ℝ) < (2 : ℝ) ^ (10 : ℕ))
        rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
      have hle := Real.log_le_sub_one_of_pos (div_pos hKL_pos (by norm_num : (0 : ℝ) < 1000))
      linarith only [h1000, hle]
    have hmul := mul_lt_mul_of_pos_left hlogKL hKL_pos
    rw [hE_real]
    push_cast at hmul hfac ⊢
    have h7 : (7 : ℝ) + (K : ℝ) * (L : ℝ) / 1000 ≤ 0.2 * ((K : ℝ) * ((L : ℝ) - 1) / 2) := by
      nlinarith only [hK200, hL20]
    have hstep := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ (K : ℝ) * (L : ℝ))
    linarith only [hfac, hmul, hstep]
  -- (c) (K*(K-1)/2 * L) * log((R+S)*B + 1) < 1 * E  (⇐ log((R+S)*B + 1) < L - 1!)
  have hc : ((K * (K - 1) / 2 * L : ℕ) : ℝ) * Real.log (((R + S) * B + 1 : ℕ) : ℝ) < (E : ℝ) := by
    have hlogZ : Real.log (((R + S) * B + 1 : ℕ) : ℝ) < (L : ℝ) - 1 := by
      -- S ≤ K / (200 * A₂) ≤ K / 100 ≤ 2 * R * A₁ + 3
      have hS_le : (S : ℝ) ≤ 2 * (R : ℝ) * A₁ + 3 := by nlinarith
      have hR_ge1_r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
      have hB_ge1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hRSB_le : (((R + S) * B + 1 : ℕ) : ℝ) ≤ 4 * (R : ℝ) * (A₁ + 2) * ((B : ℝ) + 2) := by
        push_cast
        have hRS : (R : ℝ) + (S : ℝ) ≤ (R : ℝ) * (2 * A₁ + 4) := by nlinarith
        have hprod := mul_le_mul_of_nonneg_right hRS (by linarith : 0 ≤ (B : ℝ))
        have hRA : 0 ≤ (R : ℝ) * A₁ := by positivity
        nlinarith
      -- R ≤ 65 * L^2 * (A₂ + 2)
      have hR_le : (R : ℝ) ≤ 65 * (L : ℝ) ^ 2 * (A₂ + 2) := by
        have hL2 : 20 * (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL20]
        have hLA2 : 1200 * (L : ℝ) * A₂ ≤ 60 * (L : ℝ) ^ 2 * (A₂ + 2) := by
          have h1 := mul_le_mul_of_nonneg_right hL2 (by positivity : (0 : ℝ) ≤ 60 * A₂)
          have h2 : 0 ≤ 120 * (L : ℝ) ^ 2 := by positivity
          linarith only [h1, h2]
        have hL2_ge400 : (400 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL20]
        have h2L : 2 * (L : ℝ) ^ 2 + 3 ≤ 5 * (L : ℝ) ^ 2 * (A₂ + 2) := by
          have h1 : 5 * (L : ℝ) ^ 2 * (2 : ℝ) ≤ 5 * (L : ℝ) ^ 2 * (A₂ + 2) :=
            mul_le_mul_of_nonneg_left (by linarith only [hA₂_gt]) (by positivity)
          linarith only [h1, hL2_ge400]
        linarith only [hR_ub, hLA2, h2L]
      have hRSB_le2 : (((R + S) * B + 1 : ℕ) : ℝ) ≤
          260 * (L : ℝ) ^ 2 * (A₂ + 2) * (A₁ + 2) * ((B : ℝ) + 2) := by
        have hpos1 : 0 ≤ 4 * (A₁ + 2) * ((B : ℝ) + 2) := by positivity
        calc
          (((R + S) * B + 1 : ℕ) : ℝ) ≤ 4 * (R : ℝ) * (A₁ + 2) * ((B : ℝ) + 2) := hRSB_le
          _ = (R : ℝ) * (4 * (A₁ + 2) * ((B : ℝ) + 2)) := by ring
          _ ≤ (65 * (L : ℝ) ^ 2 * (A₂ + 2)) * (4 * (A₁ + 2) * ((B : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_right hR_le hpos1
          _ = 260 * (L : ℝ) ^ 2 * (A₂ + 2) * (A₁ + 2) * ((B : ℝ) + 2) := by ring
      have hlog1 : Real.log (((R + S) * B + 1 : ℕ) : ℝ) ≤
          Real.log (260 : ℝ) + 2 * Real.log (L : ℝ) +
            Real.log (A₂ + 2) + Real.log (A₁ + 2) + Real.log ((B : ℝ) + 2) := by
        have hZ_pos : (0 : ℝ) < (((R + S) * B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos ((R + S) * B)
        have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL20]
        have hA2_pos : 0 < A₂ + 2 := by linarith only [hA₂_gt]
        have hA1_pos : 0 < A₁ + 2 := by linarith only [hA₁_gt]
        have hB2_pos : 0 < (B : ℝ) + 2 := by linarith only [hB_ge1_r]
        have hl := Real.log_le_log hZ_pos hRSB_le2
        have h260_pos : (0 : ℝ) < 260 := by norm_num
        rw [Real.log_mul (mul_pos (mul_pos (mul_pos h260_pos (pow_pos hL_pos 2)) hA2_pos) hA1_pos).ne' hB2_pos.ne',
            Real.log_mul (mul_pos (mul_pos h260_pos (pow_pos hL_pos 2)) hA2_pos).ne' hA1_pos.ne',
            Real.log_mul (mul_pos h260_pos (pow_pos hL_pos 2)).ne' hA2_pos.ne',
            Real.log_mul h260_pos.ne' (pow_pos hL_pos 2).ne',
            Real.log_pow] at hl
        push_cast at hl ⊢; linarith only [hl]
      have hlog260 : Real.log (260 : ℝ) < 7 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 260) (by norm_num : (260 : ℝ) < (2 : ℝ) ^ (9 : ℕ))
        rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
      have hlogL : 2 * Real.log (L : ℝ) < 7 + X := by
        have hl1 : Real.log (L : ℝ) ≤ Real.log (21 * X) := Real.log_le_log (by linarith only [hL20]) hL_ub
        rw [Real.log_mul (by norm_num : (21 : ℝ) ≠ 0) hX_pos.ne'] at hl1
        have h2log21 : 2 * Real.log (21 : ℝ) < 7 := by
          have h := Real.log_lt_log (by norm_num : (0 : ℝ) < (21 : ℝ) ^ (2 : ℕ))
            (by norm_num : (21 : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ (9 : ℕ))
          rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
        have h2logX := two_mul_log_le X hX_pos
        linarith only [hl1, h2log21, h2logX]
      -- 총합: log Z < 7 + (7 + X) + (X - 5) = 2 * X + 9 < 16 * X + 19 ≤ L - 1!
      linarith only [hlog1, hlog260, hlogL, hX_eq, hL_lb, hX_ge5]
    rw [hKK_real, hE_real]
    have hlogZ_nn : 0 ≤ Real.log (((R + S) * B + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (R + S) * B + 1))
    have hK2L_pos : 0 < (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 := by positivity
    calc
      (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 * Real.log (((R + S) * B + 1 : ℕ) : ℝ)
          ≤ (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 * Real.log (((R + S) * B + 1 : ℕ) : ℝ) := by
            have h1 : (K : ℝ) * ((K : ℝ) - 1) * (L : ℝ) / 2 ≤ (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 := by
              have hKL_nn : (0 : ℝ) ≤ (K : ℝ) * (L : ℝ) / 2 := by positivity
              nlinarith only [hKL_nn]
            exact mul_le_mul_of_nonneg_right h1 hlogZ_nn
      _ < (K : ℝ) * (K : ℝ) * (L : ℝ) / 2 * ((L : ℝ) - 1) :=
            mul_lt_mul_of_pos_left hlogZ hK2L_pos
      _ = (K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 := by ring
  linarith

set_option maxHeartbeats 400000 in
/-- `mkArchTwoLogParams`의 핵심 부등식을 일반 변수 `(L, R, K, S, M, A₁, A₂, X)`로 분리하여 고속 검증. -/
private noncomputable def mkArchTwoLogParams_aux {q₁ q₂ B L R K S M : ℕ} {A₁ A₂ X : ℝ}
    (hB : 1 ≤ B) (hA₁_eq : A₁ = Real.log (q₁ : ℝ)) (hA₂_eq : A₂ = Real.log (q₂ : ℝ))
    (hA₁_gt : (1 / 2 : ℝ) < A₁) (hA₂_gt : (1 / 2 : ℝ) < A₂)
    (hX_eq : X = Real.log ((B : ℝ) + 2) + Real.log (A₁ + 2) + Real.log (A₂ + 2) + 5)
    (hL_ge : 20 ≤ L) (hK_ge : 200 ≤ K)
    (hL_lb : 16 * X + 20 ≤ (L : ℝ)) (hL_ub : (L : ℝ) ≤ 21 * X)
    (hR_ge_2L2 : 2 * L ^ 2 + 2 ≤ R)
    (hR_ge_A2 : 1200 * (L : ℝ) * A₂ + 2 ≤ (R : ℝ))
    (hR_ub : (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 + 1200 * (L : ℝ) * A₂ + 3)
    (hK_lb : 200 * (R : ℝ) * A₁ + 200 ≤ (K : ℝ))
    (hK_ub : (K : ℝ) ≤ 200 * (R : ℝ) * A₁ + 201)
    (hS_le_div : (S : ℝ) ≤ (K : ℝ) / (200 * A₂))
    (hS_gt_div : (K : ℝ) / (200 * A₂) - 1 < (S : ℝ))
    (hS_pos : 1 ≤ S)
    (hM_lb : 4 * ((K * K * L * (L - 1) / 2 : ℕ) : ℝ) +
        10 * ((L : ℝ) * ((R : ℝ) * A₁ + (S : ℝ) * A₂ + 1)) + 10 ≤ (M : ℝ))
    (hM_ub_raw : (M : ℝ) ≤ 4 * ((K * K * L * (L - 1) / 2 : ℕ) : ℝ) +
        10 * ((L : ℝ) * ((R : ℝ) * A₁ + (S : ℝ) * A₂ + 1)) + 11) :
    ArchTwoLogParams q₁ q₂ B := by
  have hA₁_pos : 0 < A₁ := by linarith
  have hA₂_pos : 0 < A₂ := by linarith
  have hR_gt : L ^ 2 < R := by nlinarith
  have hRA1 : (R : ℝ) * A₁ ≤ (K : ℝ) / 200 := by linarith
  have hSA2 : (S : ℝ) * A₂ ≤ (K : ℝ) / 200 := by
    have h2 : (S : ℝ) * (200 * A₂) ≤ (K : ℝ) := (le_div_iff₀ (by positivity)).mp hS_le_div
    linarith
  have hK200_r : (200 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
  have hL20_r : (20 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hU_le : (R : ℝ) * A₁ + (S : ℝ) * A₂ + 1 ≤ (K : ℝ) / 50 := by linarith
  have hKdiv_ge3 : (3 : ℝ) ≤ (K : ℝ) / (200 * A₂) := by
    rw [le_div_iff₀ (by positivity : 0 < 200 * A₂)]
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have h1 : 1200 * (L : ℝ) * A₂ ≤ (R : ℝ) := by linarith
    have h2 : 100 * (R : ℝ) ≤ 200 * (R : ℝ) * A₁ := by nlinarith
    have h3 : 24000 * A₂ ≤ 1200 * (L : ℝ) * A₂ := by
      have := mul_le_mul_of_nonneg_right hL20_r (by positivity : 0 ≤ 1200 * A₂)
      linarith
    linarith
  have hS_lb : (K : ℝ) / (300 * A₂) ≤ (S : ℝ) := by
    have hdiv : (1 : ℝ) ≤ (K : ℝ) / (600 * A₂) := by
      have : (K : ℝ) / (600 * A₂) = ((K : ℝ) / (200 * A₂)) / 3 := by ring
      rw [this]; linarith
    have hdiff : (K : ℝ) / (300 * A₂) = (K : ℝ) / (200 * A₂) - (K : ℝ) / (600 * A₂) := by
      field_simp; ring
    linarith
  have hgrid : 2 * K * L < (R - L ^ 2) * S := by
    have hRL2 : (R : ℝ) / 2 ≤ ((R - L ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hR_gt.le, Nat.cast_pow]
      have h2L2 : 2 * (L : ℝ) ^ 2 + 2 ≤ (R : ℝ) := by exact_mod_cast hR_ge_2L2
      linarith
    have hreal : 2 * (K : ℝ) * (L : ℝ) < ((R - L ^ 2 : ℕ) : ℝ) * (S : ℝ) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      calc
        2 * (K : ℝ) * (L : ℝ) = (K : ℝ) * (1200 * (L : ℝ) * A₂) / (600 * A₂) := by field_simp; ring
        _ < (K : ℝ) * (R : ℝ) / (600 * A₂) := by gcongr; linarith
        _ = ((R : ℝ) / 2) * ((K : ℝ) / (300 * A₂)) := by ring
        _ ≤ ((R - L ^ 2 : ℕ) : ℝ) * (S : ℝ) :=
            mul_le_mul hRL2 hS_lb (by positivity) (by exact_mod_cast Nat.zero_le _)
    exact_mod_cast hreal
  set E : ℕ := K * K * L * (L - 1) / 2
  set U : ℝ := (L : ℝ) * ((R : ℝ) * A₁ + (S : ℝ) * A₂ + 1)
  have hE_eq : (K * L) * (K * L - 1) / 2 - (K * (K - 1) / 2) * L = E :=
    arch_E_eq K L (by omega) (by omega)
  have hE_real : (E : ℝ) = (K : ℝ) * (K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    dsimp [E]
    rcases Nat.even_mul_pred_self L with ⟨m, hm⟩
    have hL1 : 1 ≤ L := by omega
    have hdiv : K * K * L * (L - 1) / 2 = K * K * m := by
      have heq : K * K * L * (L - 1) = (K * K * m) * 2 := by
        calc
          K * K * L * (L - 1) = K * K * (L * (L - 1)) := by ring
          _ = K * K * (m + m) := by rw [hm]
          _ = (K * K * m) * 2 := by ring
      rw [heq, Nat.mul_div_cancel _ (by norm_num)]
    rw [hdiv]
    have hm_real : (m : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      have hm' : (L : ℝ) * ((L : ℝ) - 1) = (m : ℝ) + (m : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hL1]; exact_mod_cast hm
      linarith
    push_cast; rw [hm_real]; ring
  have hK2 : (40000 : ℝ) ≤ (K : ℝ) * (K : ℝ) := by nlinarith
  have hLL1 : (380 : ℝ) ≤ (L : ℝ) * ((L : ℝ) - 1) := by nlinarith
  have hE_ge100 : (100 : ℝ) ≤ (E : ℝ) := by
    rw [hE_real]
    have h1 := mul_le_mul hK2 hLL1 (by norm_num) (by positivity)
    linarith
  have hE_pos : 0 < E := by
    have : (0 : ℝ) < (E : ℝ) := by linarith
    exact_mod_cast this
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  have hU_le_KL : U ≤ (K : ℝ) * (L : ℝ) / 50 := by
    dsimp [U]
    have := mul_le_mul_of_nonneg_left hU_le (by positivity : (0 : ℝ) ≤ (L : ℝ))
    linarith
  have hE_lb : (19 : ℝ) / 40 * ((K : ℝ) * (L : ℝ)) ^ 2 ≤ (E : ℝ) := by
    rw [hE_real]
    have hL19 : (19 : ℝ) / 20 * (L : ℝ) ≤ (L : ℝ) - 1 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hL19 (by positivity : (0 : ℝ) ≤ (K : ℝ) * (K : ℝ) * (L : ℝ) / 2)
    linarith
  have hKL_U : ((K * L : ℕ) : ℝ) * U ≤ ((K : ℝ) * (L : ℝ)) ^ 2 / 50 := by
    push_cast
    have := mul_le_mul_of_nonneg_left hU_le_KL (by positivity : (0 : ℝ) ≤ (K : ℝ) * (L : ℝ))
    linarith
  have hNU_le : ((K * L : ℕ) : ℝ) * U ≤ 0.05 * (E : ℝ) := by linarith
  have hKL_ge4000 : (4000 : ℝ) ≤ (K : ℝ) * (L : ℝ) := by nlinarith only [hK200_r, hL20_r]
  have hU_le_E : U ≤ 0.01 * (E : ℝ) := by
    have h2 : (K : ℝ) * (L : ℝ) ≤ 0.5 * (E : ℝ) := by
      have hKL2 : (K : ℝ) * (L : ℝ) ≤ ((K : ℝ) * (L : ℝ)) ^ 2 / 4000 := by
        have := mul_le_mul_of_nonneg_left hKL_ge4000 (by positivity : (0 : ℝ) ≤ (K : ℝ) * (L : ℝ))
        linarith only [this]
      linarith only [hKL2, hE_lb]
    linarith only [hU_le_KL, h2]
  have hM_ub : ((M + 1 : ℕ) : ℝ) ≤ 6 * (E : ℝ) := by
    push_cast; linarith
  have hM_ge_U : U / ((M + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast; linarith
  have hratio : Real.exp 1 * ((K * L : ℕ) : ℝ) * U / (E : ℝ) ≤ Real.exp (-2) := by
    have he1 : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
    have he2 : (1 : ℝ) / 8 < Real.exp (-2) := by
      rw [Real.exp_neg]
      have hsq : Real.exp 2 < 8 := by
        have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h]; nlinarith only [he1, Real.exp_pos 1]
      rw [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)]
      exact hsq
    have hnum : Real.exp 1 * ((K * L : ℕ) : ℝ) * U ≤ (1 / 8) * (E : ℝ) := by
      have hpos_KL : 0 ≤ ((K * L : ℕ) : ℝ) * U := by positivity
      have h1 : Real.exp 1 * (((K * L : ℕ) : ℝ) * U) ≤ 2.72 * (((K : ℝ) * (L : ℝ)) ^ 2 / 50) :=
        mul_le_mul he1.le hKL_U hpos_KL (by norm_num)
      linarith only [h1, hE_lb]
    rw [div_le_iff₀ (by linarith only [hE_ge100] : (0 : ℝ) < (E : ℝ))]
    nlinarith only [hnum, he2, hE_ge100]
  have hsmall_gap : Real.log 2 + max ((R : ℝ) * A₁) ((S : ℝ) * A₂) < 5 * (E : ℝ) := by
    have hmax : max ((R : ℝ) * A₁) ((S : ℝ) * A₂) ≤ (K : ℝ) / 200 := max_le hRA1 hSA2
    have hl2 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hKE : (K : ℝ) ≤ (E : ℝ) := by
      rw [hE_real]
      have h1 : (K : ℝ) * 1 ≤ (K : ℝ) * ((K : ℝ) * (L : ℝ) * ((L : ℝ) - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hK200_r, hLL1]) (by positivity)
      linarith only [h1]
    linarith only [hmax, hl2, hKE, hE_ge100]
  have herr_taylor : 2 * U ^ M / (M.factorial : ℝ) ≤ Real.exp (-3.5 * (E : ℝ)) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_lb, hE_ge100, hU_nn]
    have hinv_M : (M : ℝ) ^ M / (M.factorial : ℝ) ≤ (Real.exp 1) ^ M := by
      have h1 := pow_div_factorial_le_exp (by positivity : (0 : ℝ) ≤ (M : ℝ)) M
      rw [← Real.exp_natCast_mul, mul_one]; exact h1
    have hU_div : U ^ M / (M.factorial : ℝ) ≤ (Real.exp 1 * U / (M : ℝ)) ^ M := by
      have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
      have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ M := pow_pos hM_pos M
      rw [div_pow, mul_pow (Real.exp 1) U M, div_le_div_iff₀ hfac_pos hMpow_pos]
      have h1 := (div_le_iff₀ hfac_pos).mp hinv_M
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hU_nn M)
      linarith only [h2]
    have hrat_e1 : Real.exp 1 * U / (M : ℝ) ≤ Real.exp (-1) := by
      have he1 : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
      have he_inv : (1 : ℝ) / 3 < Real.exp (-1) := by
        rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith only [he1]
      rw [div_le_iff₀ hM_pos]
      nlinarith only [he1, he_inv, hU_nn, hM_lb, hE_ge100]
    have hpow_M : (Real.exp 1 * U / (M : ℝ)) ^ M ≤ Real.exp (-(M : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hrat_e1 M
      rw [← Real.exp_natCast_mul] at h1
      simpa using h1
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    calc
      2 * U ^ M / (M.factorial : ℝ) = 2 * (U ^ M / (M.factorial : ℝ)) := by ring
      _ ≤ Real.exp 1 * Real.exp (-(M : ℝ)) :=
          mul_le_mul h2_le_exp (le_trans hU_div hpow_M) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (1 - (M : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-3.5 * (E : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hM_lb, hE_ge100, hU_nn])
  have herr_lam : 2 * (L : ℝ) * (S : ℝ) * Real.exp U * Real.exp (-5 * (E : ℝ)) ≤
      Real.exp (-3.5 * (E : ℝ)) := by
    have h2LS_le : 2 * (L : ℝ) * (S : ℝ) ≤ Real.exp (1.4 * (E : ℝ)) := by
      have hS_le_K : (S : ℝ) ≤ (K : ℝ) / 100 := by
        have h1 : (S : ℝ) * (1 / 2 : ℝ) ≤ (S : ℝ) * A₂ :=
          mul_le_mul_of_nonneg_left hA₂_gt.le (Nat.cast_nonneg _)
        linarith only [h1, hSA2]
      have h1 : 2 * (L : ℝ) * (S : ℝ) ≤ (K : ℝ) * (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left hS_le_K (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))
        linarith only [this, hKL_ge4000]
      have h2 : (K : ℝ) * (L : ℝ) ≤ 1.4 * (E : ℝ) := by
        have hKL2 : (K : ℝ) * (L : ℝ) ≤ ((K : ℝ) * (L : ℝ)) ^ 2 / 4000 := by
          have := mul_le_mul_of_nonneg_left hKL_ge4000 (by positivity : (0 : ℝ) ≤ (K : ℝ) * (L : ℝ))
          linarith only [this]
        linarith only [hKL2, hE_lb]
      exact le_trans h1 (le_trans h2 (by linarith only [Real.add_one_le_exp (1.4 * (E : ℝ))]))
    calc
      2 * (L : ℝ) * (S : ℝ) * Real.exp U * Real.exp (-5 * (E : ℝ))
          ≤ Real.exp (1.4 * (E : ℝ)) * Real.exp U * Real.exp (-5 * (E : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_right h2LS_le (Real.exp_pos U).le
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (1.4 * (E : ℝ) + U + (-5 * (E : ℝ))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-3.5 * (E : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hU_le_E])
  have hbudget := arch_log_budget_aux hB hK_ge hL_ge (by omega : 1 ≤ R) hA₁_gt hA₂_gt
    hX_eq hL_lb hL_ub hR_ub hK_ub hSA2 (by push_cast at hM_ub ⊢; exact hM_ub)
  have hlog_pref : Real.log (((M + 1 : ℕ) : ℝ) ^ (K * L) * (((K * L).factorial : ℕ) : ℝ) *
      ((((R + S) * B + 1 : ℕ) : ℝ) ^ (K * (K - 1) / 2 * L))) < 1.6 * (E : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos _).ne'),
        Real.log_pow, Real.log_pow]
    push_cast at hbudget ⊢
    exact hbudget
  have hpref_le : ((M + 1 : ℕ) : ℝ) ^ (K * L) * (((K * L).factorial : ℕ) : ℝ) *
      ((((R + S) * B + 1 : ℕ) : ℝ) ^ (K * (K - 1) / 2 * L)) < Real.exp (1.6 * (E : ℝ)) := by
    have hpos : 0 < ((M + 1 : ℕ) : ℝ) ^ (K * L) * (((K * L).factorial : ℕ) : ℝ) *
        ((((R + S) * B + 1 : ℕ) : ℝ) ^ (K * (K - 1) / 2 * L)) := by
      have hfac : (0 : ℝ) < (((K * L).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
      positivity
    rw [← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr hlog_pref
  have htot_t0 : ((M + 1 : ℕ) : ℝ) ^ (K * L) * (((K * L).factorial : ℕ) : ℝ) *
      ((((R + S) * B + 1 : ℕ) : ℝ) ^ (K * (K - 1) / 2 * L)) * Real.exp (-2 * (E : ℝ)) < 1 := by
    calc
      _ < Real.exp (1.6 * (E : ℝ)) * Real.exp (-2 * (E : ℝ)) :=
          mul_lt_mul_of_pos_right hpref_le (Real.exp_pos _)
      _ = Real.exp (1.6 * (E : ℝ) + (-2 * (E : ℝ))) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have htot_t1 : ((M + 1 : ℕ) : ℝ) ^ (K * L) * (((K * L).factorial : ℕ) : ℝ) *
      ((((R + S) * B + 1 : ℕ) : ℝ) ^ (K * (K - 1) / 2 * L)) *
      ((2 * Real.exp (-3.5 * (E : ℝ))) * Real.exp (((K * L : ℕ) : ℝ) * U)) < 1 := by
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hright : (2 * Real.exp (-3.5 * (E : ℝ))) * Real.exp (((K * L : ℕ) : ℝ) * U) ≤
        Real.exp (1 + (-3.5 * (E : ℝ)) + 0.05 * (E : ℝ)) := by
      calc
        (2 * Real.exp (-3.5 * (E : ℝ))) * Real.exp (((K * L : ℕ) : ℝ) * U)
            ≤ (Real.exp 1 * Real.exp (-3.5 * (E : ℝ))) * Real.exp (0.05 * (E : ℝ)) := by
              have h1 : 2 * Real.exp (-3.5 * (E : ℝ)) ≤ Real.exp 1 * Real.exp (-3.5 * (E : ℝ)) :=
                mul_le_mul_of_nonneg_right h2_le (Real.exp_pos (-3.5 * (E : ℝ))).le
              exact mul_le_mul h1 (Real.exp_le_exp.mpr hNU_le) (Real.exp_pos _).le (by positivity)
        _ = Real.exp (1 + (-3.5 * (E : ℝ)) + 0.05 * (E : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]
    calc
      _ < Real.exp (1.6 * (E : ℝ)) * ((2 * Real.exp (-3.5 * (E : ℝ))) * Real.exp (((K * L : ℕ) : ℝ) * U)) :=
          mul_lt_mul_of_pos_right hpref_le (by positivity)
      _ ≤ Real.exp (1.6 * (E : ℝ)) * Real.exp (1 + (-3.5 * (E : ℝ)) + 0.05 * (E : ℝ)) :=
          mul_le_mul_of_nonneg_left hright (Real.exp_pos _).le
      _ = Real.exp (1.6 * (E : ℝ) + (1 + (-3.5 * (E : ℝ)) + 0.05 * (E : ℝ))) := (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have h5E_ub : 5 * (E : ℝ) ≤ (80000000000000000 : ℝ) * A₁ ^ 2 * A₂ ^ 2 * X ^ 6 := by
    have hR65 : (R : ℝ) ≤ 65 * (L : ℝ) ^ 2 * A₂ := by
      have h1 : 2 * (L : ℝ) ^ 2 ≤ 4 * (L : ℝ) ^ 2 * A₂ := by
        have := mul_le_mul_of_nonneg_left (by linarith only [hA₂_gt] : (2 : ℝ) ≤ 4 * A₂) (sq_nonneg (L : ℝ))
        linarith only [this]
      have h20 : 20 * (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL20_r]
      have h2 : 1200 * (L : ℝ) * A₂ ≤ 60 * (L : ℝ) ^ 2 * A₂ := by
        have := mul_le_mul_of_nonneg_right h20 (by positivity : (0 : ℝ) ≤ 60 * A₂)
        linarith only [this]
      have hL2_ge400 : (400 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL20_r]
      have h3 : (3 : ℝ) ≤ (L : ℝ) ^ 2 * A₂ := by nlinarith only [hL2_ge400, hA₂_gt]
      linarith only [hR_ub, h1, h2, h3]
    have hK13010 : (K : ℝ) ≤ 13010 * (L : ℝ) ^ 2 * A₁ * A₂ := by
      have h1 : 200 * (R : ℝ) * A₁ ≤ 13000 * (L : ℝ) ^ 2 * A₁ * A₂ := by
        have := mul_le_mul_of_nonneg_right hR65 (by positivity : 0 ≤ 200 * A₁)
        linarith only [this]
      have hL2 : (400 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL20_r]
      have hAA : (1 / 4 : ℝ) ≤ A₁ * A₂ := by nlinarith only [hA₁_gt, hA₂_gt]
      have h2 : (201 : ℝ) ≤ 10 * (L : ℝ) ^ 2 * A₁ * A₂ := by
        have := mul_le_mul hL2 hAA (by norm_num) (by positivity)
        linarith only [this]
      linarith only [hK_ub, h1, h2]
    have hE_le : 5 * (E : ℝ) ≤ 5 * (13010 : ℝ) ^ 2 * (L : ℝ) ^ 6 * A₁ ^ 2 * A₂ ^ 2 := by
      have hKsq : (K : ℝ) ^ 2 ≤ (13010 * (L : ℝ) ^ 2 * A₁ * A₂) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hK13010 2
      have hE_crude : (E : ℝ) ≤ (K : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
        rw [hE_real]
        have h1 : (L : ℝ) * ((L : ℝ) - 1) / 2 ≤ (L : ℝ) ^ 2 := by nlinarith only [hL20_r]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2)
        linarith only [h2]
      have h1 := mul_le_mul_of_nonneg_right hKsq (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 2)
      have h2 : (13010 * (L : ℝ) ^ 2 * A₁ * A₂) ^ 2 * (L : ℝ) ^ 2 =
          (13010 : ℝ) ^ 2 * (L : ℝ) ^ 6 * A₁ ^ 2 * A₂ ^ 2 := by ring
      linarith only [hE_crude, h1, h2]
    have hL6 : (L : ℝ) ^ 6 ≤ (21 : ℝ) ^ 6 * X ^ 6 := by
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (L : ℝ)) hL_ub 6
      calc
        (L : ℝ) ^ 6 ≤ (21 * X) ^ 6 := h
        _ = (21 : ℝ) ^ 6 * X ^ 6 := by ring
    have hconst : (5 : ℝ) * (13010 : ℝ) ^ 2 * (21 : ℝ) ^ 6 ≤ 80000000000000000 := by norm_num
    have hpos_rest : 0 ≤ A₁ ^ 2 * A₂ ^ 2 * X ^ 6 := by positivity
    calc
      5 * (E : ℝ) ≤ 5 * (13010 : ℝ) ^ 2 * (L : ℝ) ^ 6 * A₁ ^ 2 * A₂ ^ 2 := hE_le
      _ ≤ 5 * (13010 : ℝ) ^ 2 * ((21 : ℝ) ^ 6 * X ^ 6) * A₁ ^ 2 * A₂ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hL6 (by positivity : (0 : ℝ) ≤ 5 * (13010 : ℝ) ^ 2)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ A₁ ^ 2)
          exact mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ A₂ ^ 2)
      _ = (5 * (13010 : ℝ) ^ 2 * (21 : ℝ) ^ 6) * (A₁ ^ 2 * A₂ ^ 2 * X ^ 6) := by ring
      _ ≤ 80000000000000000 * (A₁ ^ 2 * A₂ ^ 2 * X ^ 6) :=
          mul_le_mul_of_nonneg_right hconst hpos_rest
      _ = 80000000000000000 * A₁ ^ 2 * A₂ ^ 2 * X ^ 6 := by ring
  exact
    { L := L, R := R, K := K, S := S, M := M,
      hK_ge := hK_ge, hL_ge := hL_ge, hS_pos := hS_pos,
      hR_gt := hR_gt, hgrid := hgrid,
      hU_le := by rw [← hA₁_eq, ← hA₂_eq]; exact hU_le,
      hE_pos := by rw [hE_eq]; exact hE_pos,
      hM_ge_U := by rw [← hA₁_eq, ← hA₂_eq]; exact hM_ge_U,
      hratio := by rw [hE_eq, ← hA₁_eq, ← hA₂_eq]; exact hratio,
      hsmall_gap := by rw [hE_eq, ← hA₁_eq, ← hA₂_eq]; exact hsmall_gap,
      herr_taylor := by rw [hE_eq, ← hA₁_eq, ← hA₂_eq]; exact herr_taylor,
      herr_lam := by rw [hE_eq, ← hA₁_eq, ← hA₂_eq]; exact herr_lam,
      htot_t0 := by rw [hE_eq]; exact htot_t0,
      htot_t1 := by rw [hE_eq, ← hA₁_eq, ← hA₂_eq]; exact htot_t1,
      h5E_ub := by rw [hE_eq, ← hA₁_eq, ← hA₂_eq, ← hX_eq]; exact h5E_ub }

/-- 임의의 `q₁, q₂ ≥ 2`, `B ≥ 1`에 대한 `ArchTwoLogParams q₁ q₂ B`의 명시적 구성! -/
noncomputable def mkArchTwoLogParams {q₁ q₂ B : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hB : 1 ≤ B) :
    ArchTwoLogParams q₁ q₂ B := by
  let A₁ : ℝ := Real.log (q₁ : ℝ)
  let A₂ : ℝ := Real.log (q₂ : ℝ)
  have hA₁_gt : (1 / 2 : ℝ) < A₁ :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) (by exact_mod_cast hq₁))
  have hA₂_gt : (1 / 2 : ℝ) < A₂ :=
    lt_of_lt_of_le log_two_gt_half (Real.log_le_log (by norm_num) (by exact_mod_cast hq₂))
  let X : ℝ := Real.log ((B : ℝ) + 2) + Real.log (A₁ + 2) + Real.log (A₂ + 2) + 5
  have hX_ge5 : 5 ≤ X := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have h2 : 0 ≤ Real.log (A₁ + 2) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (A₂ + 2) := Real.log_nonneg (by linarith)
    dsimp [X]; linarith
  let L : ℕ := Nat.ceil (16 * X) + 20
  let R : ℕ := max (2 * L ^ 2) (Nat.ceil (1200 * (L : ℝ) * A₂)) + 2
  let K : ℕ := Nat.ceil (200 * (R : ℝ) * A₁) + 200
  let S : ℕ := Nat.floor ((K : ℝ) / (200 * A₂))
  let E : ℕ := K * K * L * (L - 1) / 2
  let U : ℝ := (L : ℝ) * ((R : ℝ) * A₁ + (S : ℝ) * A₂ + 1)
  let M : ℕ := 4 * E + Nat.ceil (10 * U) + 10
  have hL_ge : 20 ≤ L := Nat.le_add_left 20 _
  have hK_ge : 200 ≤ K := Nat.le_add_left 200 _
  have hL_lb : 16 * X + 20 ≤ (L : ℝ) := by
    have h := Nat.le_ceil (16 * X); change 16 * X + 20 ≤ ((Nat.ceil (16 * X) + 20 : ℕ) : ℝ)
    push_cast; linarith
  have hL_ub : (L : ℝ) ≤ 21 * X := by
    have h := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 16 * X)).le
    change ((Nat.ceil (16 * X) + 20 : ℕ) : ℝ) ≤ 21 * X
    push_cast; linarith
  have hR_ge_2L2 : 2 * L ^ 2 + 2 ≤ R := Nat.add_le_add_right (le_max_left _ _) 2
  have hR_ge_A2 : 1200 * (L : ℝ) * A₂ + 2 ≤ (R : ℝ) := by
    have h1 : Nat.ceil (1200 * (L : ℝ) * A₂) + 2 ≤ R := Nat.add_le_add_right (le_max_right _ _) 2
    have h2 := Nat.le_ceil (1200 * (L : ℝ) * A₂)
    have h1' : (Nat.ceil (1200 * (L : ℝ) * A₂) : ℝ) + 2 ≤ (R : ℝ) := by exact_mod_cast h1
    linarith
  have hR_ub : (R : ℝ) ≤ 2 * (L : ℝ) ^ 2 + 1200 * (L : ℝ) * A₂ + 3 := by
    have hA2_pos : 0 < A₂ := by linarith
    have hceil : (Nat.ceil (1200 * (L : ℝ) * A₂) : ℝ) ≤ 1200 * (L : ℝ) * A₂ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : max (2 * (L : ℝ) ^ 2) (Nat.ceil (1200 * (L : ℝ) * A₂) : ℝ) ≤
        2 * (L : ℝ) ^ 2 + (Nat.ceil (1200 * (L : ℝ) * A₂) : ℝ) :=
      max_le (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (1200 * (L : ℝ) * A₂))])
        (by linarith [sq_nonneg (L : ℝ)])
    have hR_cast : (R : ℝ) = max (2 * (L : ℝ) ^ 2) (Nat.ceil (1200 * (L : ℝ) * A₂) : ℝ) + 2 := by
      change ((max (2 * L ^ 2) (Nat.ceil (1200 * (L : ℝ) * A₂)) + 2 : ℕ) : ℝ) = _
      push_cast; rfl
    linarith
  have hK_lb : 200 * (R : ℝ) * A₁ + 200 ≤ (K : ℝ) := by
    have h := Nat.le_ceil (200 * (R : ℝ) * A₁)
    change 200 * (R : ℝ) * A₁ + 200 ≤ ((Nat.ceil (200 * (R : ℝ) * A₁) + 200 : ℕ) : ℝ)
    push_cast; linarith
  have hK_ub : (K : ℝ) ≤ 200 * (R : ℝ) * A₁ + 201 := by
    have hA1_pos : 0 < A₁ := by linarith
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 200 * (R : ℝ) * A₁)).le
    change ((Nat.ceil (200 * (R : ℝ) * A₁) + 200 : ℕ) : ℝ) ≤ 200 * (R : ℝ) * A₁ + 201
    push_cast; linarith
  have hA1_pos : 0 < A₁ := by linarith
  have hA2_pos : 0 < A₂ := by linarith
  have hS_le_div : (S : ℝ) ≤ (K : ℝ) / (200 * A₂) := Nat.floor_le (by positivity)
  have hS_gt_div : (K : ℝ) / (200 * A₂) - 1 < (S : ℝ) := Nat.sub_one_lt_floor _
  have hS_pos : 1 ≤ S := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity : 0 < 200 * A₂)]
    push_cast
    have hL20 : (20 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    have h1 : 24000 * A₂ ≤ 1200 * (L : ℝ) * A₂ := by
      have := mul_le_mul_of_nonneg_right hL20 (by positivity : 0 ≤ 1200 * A₂)
      linarith only [this]
    have h2 : (R : ℝ) * (100 : ℝ) ≤ (R : ℝ) * (200 * A₁) :=
      mul_le_mul_of_nonneg_left (by linarith only [hA₁_gt]) (Nat.cast_nonneg _)
    linarith only [h1, h2, hR_ge_A2, hK_lb, hA2_pos]
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  have hM_lb : 4 * (E : ℝ) + 10 * U + 10 ≤ (M : ℝ) := by
    have h := Nat.le_ceil (10 * U)
    change 4 * (E : ℝ) + 10 * U + 10 ≤ ((4 * E + Nat.ceil (10 * U) + 10 : ℕ) : ℝ)
    push_cast; linarith
  have hM_ub_raw : (M : ℝ) ≤ 4 * (E : ℝ) + 10 * U + 11 := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * U)).le
    change ((4 * E + Nat.ceil (10 * U) + 10 : ℕ) : ℝ) ≤ 4 * (E : ℝ) + 10 * U + 11
    push_cast; linarith
  exact mkArchTwoLogParams_aux hB rfl rfl hA₁_gt hA₂_gt rfl hL_ge hK_ge
    hL_lb hL_ub hR_ge_2L2 hR_ge_A2 hR_ub hK_lb hK_ub hS_le_div hS_gt_div hS_pos hM_lb hM_ub_raw

/-! ## 4. 무조건부 아르키메데스 두 로그 선형형식 (`archimedean_two_log_bound`) -/

/-- 아르키메데스 2-로그 선형형식의 명시적 지수 상수식. -/
noncomputable def archTwoLogExpr (q₁ q₂ B : ℕ) : ℝ :=
  (80000000000000000 : ℝ) * (Real.log (q₁ : ℝ)) ^ 2 * (Real.log (q₂ : ℝ)) ^ 2 *
    (Real.log ((B : ℝ) + 2) + Real.log (Real.log (q₁ : ℝ) + 2) +
      Real.log (Real.log (q₂ : ℝ) + 2) + 5) ^ 6

/-- 일반 파라미터 묶음 `P : ArchTwoLogParams q₁ q₂ B`에 대한 서로소 지수 핵심 정리. -/
theorem archimedean_two_log_coprime_of_params {q₁ q₂ b₁ b₂ B : ℕ}
    (P : ArchTwoLogParams q₁ q₂ B)
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hcop_q : q₁.Coprime q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hcop_b : b₁.Coprime b₂)
    (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B) :
    Real.exp (-5 * (((P.K * P.L) * (P.K * P.L - 1) / 2 -
        (P.K * (P.K - 1) / 2) * P.L : ℕ) : ℝ)) ≤
      |(b₁ : ℝ) * Real.log (q₁ : ℝ) - (b₂ : ℝ) * Real.log (q₂ : ℝ)| := by
  set E : ℕ := (P.K * P.L) * (P.K * P.L - 1) / 2 - (P.K * (P.K - 1) / 2) * P.L
  set Λ : ℝ := (b₁ : ℝ) * Real.log (q₁ : ℝ) - (b₂ : ℝ) * Real.log (q₂ : ℝ)
  -- 작은 지수 (b₁ < P.R ∧ b₂ < P.S) ⇒ |q₁^b₁ - q₂^b₂| ≥ 1 로부터 직접 하계!
  by_cases hsmall : b₁ < P.R ∧ b₂ < P.S
  · have hq_ne : q₁ ^ b₁ ≠ q₂ ^ b₂ := by
      intro heq
      have hcop_pow : (q₁ ^ b₁).Coprime (q₂ ^ b₂) := hcop_q.pow b₁ b₂
      rw [heq] at hcop_pow
      have h1 : q₂ ^ b₂ = 1 := by simpa [Nat.Coprime] using hcop_pow
      have h2 : 2 ≤ q₂ ^ b₂ := le_trans hq₂ (Nat.le_self_pow hb₂_pos.ne' q₂)
      omega
    -- log(x/y) ≥ 1 / (2 * min x y) (x > y ≥ 1)
    have hlog_step : ∀ x y : ℕ, 1 ≤ y → y < x →
        1 / (2 * (y : ℝ)) ≤ Real.log (x : ℝ) - Real.log (y : ℝ) := by
      intro x y hy hyx
      have hx_ge : (y : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast (by omega : y + 1 ≤ x)
      have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
      rw [← Real.log_div (by linarith) hy_pos.ne']
      have hdiv : 1 + 1 / (y : ℝ) ≤ (x : ℝ) / (y : ℝ) := by
        rw [le_div_iff₀ hy_pos]; field_simp; linarith
      have hlog1 : Real.log (1 + 1 / (y : ℝ)) ≤ Real.log ((x : ℝ) / (y : ℝ)) :=
        Real.log_le_log (by positivity) hdiv
      -- log(1 + t) ≥ t / (1 + t) ≥ t / 2 (for 0 < t ≤ 1)!
      have ht : 1 / (2 * (y : ℝ)) ≤ Real.log (1 + 1 / (y : ℝ)) := by
        have hinv := Real.log_le_sub_one_of_pos (by positivity : 0 < (y : ℝ) / ((y : ℝ) + 1))
        have hrew : Real.log ((y : ℝ) / ((y : ℝ) + 1)) = -Real.log (1 + 1 / (y : ℝ)) := by
          have heq : (y : ℝ) / ((y : ℝ) + 1) = (1 + 1 / (y : ℝ))⁻¹ := by
            field_simp
          rw [heq, Real.log_inv]
        rw [hrew] at hinv
        have hsub : 1 - (y : ℝ) / ((y : ℝ) + 1) = 1 / ((y : ℝ) + 1) := by field_simp; ring
        have h2y : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by
          have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
          linarith
        have hdiv2 : 1 / (2 * (y : ℝ)) ≤ 1 / ((y : ℝ) + 1) :=
          one_div_le_one_div_of_le (by linarith) h2y
        linarith
      exact le_trans ht hlog1
    have hΛ_eq : Λ = Real.log ((q₁ ^ b₁ : ℕ) : ℝ) - Real.log ((q₂ ^ b₂ : ℕ) : ℝ) := by
      dsimp [Λ]; rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    have hlb : Real.exp (-Real.log 2 - max ((P.R : ℝ) * Real.log (q₁ : ℝ))
        ((P.S : ℝ) * Real.log (q₂ : ℝ))) ≤ |Λ| := by
      rw [hΛ_eq]
      rcases lt_or_gt_of_ne hq_ne with hlt | hgt
      · have h1 := hlog_step (q₂ ^ b₂) (q₁ ^ b₁) (pow_pos (by omega : 0 < q₁) b₁) hlt
        have habs : Real.log ((q₂ ^ b₂ : ℕ) : ℝ) - Real.log ((q₁ ^ b₁ : ℕ) : ℝ) ≤
            |Real.log ((q₁ ^ b₁ : ℕ) : ℝ) - Real.log ((q₂ ^ b₂ : ℕ) : ℝ)| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have hpow_le : Real.log ((q₁ ^ b₁ : ℕ) : ℝ) ≤ (P.R : ℝ) * Real.log (q₁ : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
          have hlog_nn : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₁))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall.1.le) hlog_nn
        have hexp_le : Real.exp (-Real.log 2 - max ((P.R : ℝ) * Real.log (q₁ : ℝ))
            ((P.S : ℝ) * Real.log (q₂ : ℝ))) ≤ 1 / (2 * ((q₁ ^ b₁ : ℕ) : ℝ)) := by
          have hpos_q : (0 : ℝ) < ((q₁ ^ b₁ : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < q₁) b₁
          have hrew : 1 / (2 * ((q₁ ^ b₁ : ℕ) : ℝ)) =
              Real.exp (-Real.log 2 - Real.log ((q₁ ^ b₁ : ℕ) : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg,
                Real.exp_log (by norm_num), Real.exp_log hpos_q]
            field_simp
          rw [hrew]
          exact Real.exp_le_exp.mpr (by linarith [le_max_left ((P.R : ℝ) * Real.log (q₁ : ℝ)) ((P.S : ℝ) * Real.log (q₂ : ℝ))])
        exact le_trans hexp_le (le_trans h1 habs)
      · have h1 := hlog_step (q₁ ^ b₁) (q₂ ^ b₂) (pow_pos (by omega : 0 < q₂) b₂) hgt
        have habs : Real.log ((q₁ ^ b₁ : ℕ) : ℝ) - Real.log ((q₂ ^ b₂ : ℕ) : ℝ) ≤
            |Real.log ((q₁ ^ b₁ : ℕ) : ℝ) - Real.log ((q₂ ^ b₂ : ℕ) : ℝ)| := le_abs_self _
        have hpow_le : Real.log ((q₂ ^ b₂ : ℕ) : ℝ) ≤ (P.S : ℝ) * Real.log (q₂ : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
          have hlog_nn : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₂))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall.2.le) hlog_nn
        have hexp_le : Real.exp (-Real.log 2 - max ((P.R : ℝ) * Real.log (q₁ : ℝ))
            ((P.S : ℝ) * Real.log (q₂ : ℝ))) ≤ 1 / (2 * ((q₂ ^ b₂ : ℕ) : ℝ)) := by
          have hpos_q : (0 : ℝ) < ((q₂ ^ b₂ : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < q₂) b₂
          have hrew : 1 / (2 * ((q₂ ^ b₂ : ℕ) : ℝ)) =
              Real.exp (-Real.log 2 - Real.log ((q₂ ^ b₂ : ℕ) : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg,
                Real.exp_log (by norm_num), Real.exp_log hpos_q]
            field_simp
          rw [hrew]
          exact Real.exp_le_exp.mpr (by linarith [le_max_right ((P.R : ℝ) * Real.log (q₁ : ℝ)) ((P.S : ℝ) * Real.log (q₂ : ℝ))])
        exact le_trans hexp_le (le_trans h1 habs)
    exact le_trans (Real.exp_le_exp.mpr (by linarith [P.hsmall_gap])) hlb
  · -- 큰 지수 (P.R ≤ b₁ ∨ P.S ≤ b₂) ⇒ ZeroEstimateGaGm + 실수 테일러 행렬식 엔진으로 모순!
    by_contra hlt
    push Not at hlt
    have hRS : P.R ≤ b₁ ∨ P.S ≤ b₂ := by omega
    have hq₁_gt1 : (1 : ℚ) < (q₁ : ℚ) := by exact_mod_cast (by omega : 1 < q₁)
    have hq₂_pos_q : (0 : ℚ) < (q₂ : ℚ) := by exact_mod_cast (by omega : 0 < q₂)
    -- 1) 영점 추정으로 비영 행렬식 부분행렬 추출!
    rcases exists_nonzero_det_submatrix_ga_gm hq₁_gt1 hq₂_pos_q hb₁_pos hb₂_pos hcop_b
      (by have := P.hK_ge; omega) (by have := P.hL_ge; omega) hRS P.hR_gt P.hgrid with ⟨pts, hdet_q⟩
    let A_int : Matrix (Fin P.K × Fin P.L) (Fin P.K × Fin P.L) ℤ :=
      Matrix.of fun kl j =>
        ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℤ) ^ kl.1.val) *
          ((q₁ : ℤ) ^ (kl.2.val * (pts j).1.val)) * ((q₂ : ℤ) ^ (kl.2.val * (pts j).2.val))
    have hdet_ne : A_int.det ≠ 0 := by
      intro h0
      apply hdet_q
      have hcast : ((A_int.det : ℤ) : ℚ) = (Matrix.of fun (kl : Fin P.K × Fin P.L) (j : Fin P.K × Fin P.L) =>
        ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℚ) ^ kl.1.val) *
          ((q₁ : ℚ) ^ (kl.2.val * (pts j).1.val)) * ((q₂ : ℚ) ^ (kl.2.val * (pts j).2.val))).det := by
        change (Int.castRingHom ℚ) A_int.det = _
        rw [RingHom.map_det]
        congr 1; ext kl j; simp [A_int]
      rw [← hcast, h0, Int.cast_zero]
    -- |A_int.det| ≥ 1 (정수 행렬식 비영성!)
    have hdet_ge1 : (1 : ℝ) ≤ |(A_int.det : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |A_int.det| := Int.one_le_abs hdet_ne
      exact_mod_cast h1
    -- 2) Z = (R + S) * B + 1 및 Zeff = R * b₂ + S * b₁ ≤ Z 로 행을 정규화!
    set Z : ℕ := (P.R + P.S) * B + 1
    set θ : ℝ := Real.log (q₁ : ℝ) / (b₂ : ℝ)
    set U : ℝ := (P.L : ℝ) * ((P.R : ℝ) * Real.log (q₁ : ℝ) + (P.S : ℝ) * Real.log (q₂ : ℝ) + 1)
    set err_max : ℝ := 2 * Real.exp (-3.5 * (E : ℝ))
    set Zeff : ℕ := P.R * b₂ + P.S * b₁
    have hZeff_pos_nat : 0 < Zeff := by
      have h1 : 0 < P.R * b₂ := Nat.mul_pos (by have := P.hL_ge; have := P.hR_gt; nlinarith) hb₂_pos
      dsimp [Zeff]; omega
    have hZeff_pos : (0 : ℝ) < (Zeff : ℝ) := by exact_mod_cast hZeff_pos_nat
    have hZeff_le_Z : Zeff ≤ Z := by dsimp [Zeff, Z]; nlinarith
    let A_eff : Matrix (Fin P.K × Fin P.L) (Fin P.K × Fin P.L) ℝ :=
      Matrix.of fun kl j =>
        (((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℝ) / (Zeff : ℝ)) ^ kl.1.val) *
          ((q₁ : ℝ) ^ (kl.2.val * (pts j).1.val)) * ((q₂ : ℝ) ^ (kl.2.val * (pts j).2.val))
    have hdet_eff : (A_int.det : ℝ) = ((Zeff : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L)) * A_eff.det := by
      let w : Fin P.K × Fin P.L → ℝ := fun kl => (Zeff : ℝ) ^ kl.1.val
      have hmat : (Int.castRingHom ℝ).mapMatrix A_int = Matrix.diagonal w * A_eff := by
        ext kl j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
          Matrix.diagonal_mul, A_int, A_eff, w, Matrix.of_apply]
        push_cast
        rw [div_pow]
        have hcancel : (Zeff : ℝ) ^ kl.1.val *
            ((((pts j).1.val : ℝ) * (b₂ : ℝ) + ((pts j).2.val : ℝ) * (b₁ : ℝ)) ^ kl.1.val / (Zeff : ℝ) ^ kl.1.val) =
            (((pts j).1.val : ℝ) * (b₂ : ℝ) + ((pts j).2.val : ℝ) * (b₁ : ℝ)) ^ kl.1.val :=
          mul_div_cancel₀ _ (pow_ne_zero _ hZeff_pos.ne')
        calc
          (((pts j).1.val : ℝ) * (b₂ : ℝ) + ((pts j).2.val : ℝ) * (b₁ : ℝ)) ^ kl.1.val *
              (q₁ : ℝ) ^ (kl.2.val * (pts j).1.val) * (q₂ : ℝ) ^ (kl.2.val * (pts j).2.val)
              = ((Zeff : ℝ) ^ kl.1.val * ((((pts j).1.val : ℝ) * (b₂ : ℝ) + ((pts j).2.val : ℝ) * (b₁ : ℝ)) ^ kl.1.val /
                  (Zeff : ℝ) ^ kl.1.val)) *
                (q₁ : ℝ) ^ (kl.2.val * (pts j).1.val) * (q₂ : ℝ) ^ (kl.2.val * (pts j).2.val) := by
                  rw [hcancel]
          _ = (Zeff : ℝ) ^ kl.1.val *
                (((((pts j).1.val : ℝ) * (b₂ : ℝ) + ((pts j).2.val : ℝ) * (b₁ : ℝ)) ^ kl.1.val / (Zeff : ℝ) ^ kl.1.val) *
                  (q₁ : ℝ) ^ (kl.2.val * (pts j).1.val) * (q₂ : ℝ) ^ (kl.2.val * (pts j).2.val)) := by ring
      have hprod_w : ∏ kl : Fin P.K × Fin P.L, w kl = (Zeff : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L) := by
        dsimp [w]
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun x => x) P.K, Finset.sum_range_id P.K, mul_comm]
      change (Int.castRingHom ℝ) A_int.det = _
      rw [RingHom.map_det, hmat, Matrix.det_mul, Matrix.det_diagonal, hprod_w]
    let u_eff : Fin P.K × Fin P.L → ℝ := fun j =>
      (((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℝ) / (Zeff : ℝ)
    let lam_eff : Fin P.K × Fin P.L → ℝ := fun kl => (kl.2.val : ℝ) * θ * (Zeff : ℝ)
    have hq₁_l_nn : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₁))
    have hq₂_l_nn : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₂))
    have hU_nn : 0 ≤ U := by dsimp [U]; positivity
    have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
    -- θ * Zeff = R * log q₁ + S * log q₂ + S * Λ / b₂ ≤ R * log q₁ + S * log q₂ + 1!
    have hθZeff_le : θ * (Zeff : ℝ) ≤ (P.R : ℝ) * Real.log (q₁ : ℝ) + (P.S : ℝ) * Real.log (q₂ : ℝ) + 1 := by
      have hb₂_pos_r : (0 : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb₂_pos
      have hb₂_ge1 : (1 : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb₂_pos
      have heq : θ * (Zeff : ℝ) = (P.R : ℝ) * Real.log (q₁ : ℝ) + (P.S : ℝ) * Real.log (q₂ : ℝ) +
          (P.S : ℝ) * Λ / (b₂ : ℝ) := by
        dsimp [θ, Zeff, Λ]; push_cast; field_simp; ring
      rw [heq]
      have hSΛ : (P.S : ℝ) * |Λ| ≤ 1 := by
        have h1 : (P.S : ℝ) * |Λ| ≤ 2 * (P.L : ℝ) * (P.S : ℝ) * Real.exp U * Real.exp (-5 * (E : ℝ)) := by
          have hL1 : (1 : ℝ) ≤ 2 * (P.L : ℝ) := by have := P.hL_ge; exact_mod_cast (by omega : 1 ≤ 2 * P.L)
          have heU1 : (1 : ℝ) ≤ Real.exp U := Real.one_le_exp hU_nn
          have hS_nn : (0 : ℝ) ≤ (P.S : ℝ) := by positivity
          calc
            (P.S : ℝ) * |Λ| ≤ (P.S : ℝ) * Real.exp (-5 * (E : ℝ)) :=
              mul_le_mul_of_nonneg_left hlt.le hS_nn
            _ ≤ (2 * (P.L : ℝ) * (P.S : ℝ) * Real.exp U) * Real.exp (-5 * (E : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              have h1 : (1 : ℝ) ≤ 2 * (P.L : ℝ) * Real.exp U := by nlinarith only [hL1, heU1]
              have h2 := mul_le_mul_of_nonneg_left h1 hS_nn
              linarith only [h2]
        exact le_trans h1 (le_trans P.herr_lam (Real.exp_le_one_iff.mpr (by
          have : (0 : ℝ) ≤ (E : ℝ) := by positivity
          linarith)))
      have hdiv : (P.S : ℝ) * Λ / (b₂ : ℝ) ≤ (P.S : ℝ) * |Λ| := by
        have h1 : (P.S : ℝ) * Λ ≤ (P.S : ℝ) * |Λ| :=
          mul_le_mul_of_nonneg_left (le_abs_self Λ) (by positivity)
        have h2 : (P.S : ℝ) * Λ / (b₂ : ℝ) ≤ (P.S : ℝ) * |Λ| / (b₂ : ℝ) :=
          div_le_div_of_nonneg_right h1 hb₂_pos_r.le
        exact le_trans h2 (div_le_self (by positivity) hb₂_ge1)
      linarith
    have hlam_le_U : ∀ kl : Fin P.K × Fin P.L, lam_eff kl ≤ U := by
      intro kl
      dsimp [lam_eff, U]
      rw [mul_assoc]
      have hl_le : (kl.2.val : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast kl.2.isLt.le
      exact mul_le_mul hl_le hθZeff_le (by positivity) (by positivity)
    -- 행렬 원소 테일러 근사 오차 검증: |A_eff kl j - (u_eff j)^k * ∑_{t < M} (lam_eff kl * u_eff j)^t / t!| ≤ err_max!
    have hA_err : ∀ kl j : Fin P.K × Fin P.L,
        |A_eff kl j - (u_eff j) ^ kl.1.val *
          ∑ t ∈ Finset.range P.M, (lam_eff kl * u_eff j) ^ t / (t.factorial : ℝ)| ≤ err_max := by
      intro kl j
      have hu0_j : 0 ≤ u_eff j := by dsimp [u_eff]; positivity
      have hu1_j : u_eff j ≤ 1 := by
        dsimp [u_eff]
        rw [div_le_one hZeff_pos]
        exact_mod_cast (show (pts j).1.val * b₂ + (pts j).2.val * b₁ ≤ Zeff by
          dsimp [Zeff]
          have h1 := (pts j).1.isLt.le
          have h2 := (pts j).2.isLt.le
          exact Nat.add_le_add (Nat.mul_le_mul_right b₂ h1) (Nat.mul_le_mul_right b₁ h2))
      have harg_nn : 0 ≤ lam_eff kl * u_eff j := mul_nonneg (by dsimp [lam_eff]; positivity) hu0_j
      have harg_le_U : lam_eff kl * u_eff j ≤ U := by
        calc
          lam_eff kl * u_eff j ≤ lam_eff kl * 1 := mul_le_mul_of_nonneg_left hu1_j (by dsimp [lam_eff]; positivity)
          _ = lam_eff kl := mul_one _
          _ ≤ U := hlam_le_U kl
      -- (1) 테일러 오차: |exp(lam * u) - ∑_{t < M} (lam * u)^t / t!| ≤ exp(-3.5 * E)
      have htaylor : |Real.exp (lam_eff kl * u_eff j) -
          ∑ t ∈ Finset.range P.M, (lam_eff kl * u_eff j) ^ t / (t.factorial : ℝ)| ≤
          Real.exp (-3.5 * (E : ℝ)) := by
        have hcond : |lam_eff kl * u_eff j| / ((P.M + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [abs_of_nonneg harg_nn]
          exact le_trans (div_le_div_of_nonneg_right harg_le_U (by positivity)) P.hM_ge_U
        have hb := real_exp_taylor_bound hcond
        rw [abs_of_nonneg harg_nn] at hb
        have hpow_le : (lam_eff kl * u_eff j) ^ P.M / (P.M.factorial : ℝ) * 2 ≤
            2 * U ^ P.M / (P.M.factorial : ℝ) := by
          have h1 := pow_le_pow_left₀ harg_nn harg_le_U P.M
          have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (P.M.factorial : ℝ))
          calc
            (lam_eff kl * u_eff j) ^ P.M / (P.M.factorial : ℝ) * 2
                = 2 * ((lam_eff kl * u_eff j) ^ P.M / (P.M.factorial : ℝ)) := by ring
            _ ≤ 2 * (U ^ P.M / (P.M.factorial : ℝ)) := by linarith only [h2]
            _ = 2 * U ^ P.M / (P.M.factorial : ℝ) := by ring
        exact le_trans hb (le_trans hpow_le P.herr_taylor)
      -- (2) Λ 오차: |(q₁^r * q₂^s)^l - exp(lam * u)| ≤ exp(-3.5 * E)
      have hlam_err : |((q₁ : ℝ) ^ (kl.2.val * (pts j).1.val)) * ((q₂ : ℝ) ^ (kl.2.val * (pts j).2.val)) -
          Real.exp (lam_eff kl * u_eff j)| ≤ Real.exp (-3.5 * (E : ℝ)) := by
        have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 0 < q₁)
        have hq2_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < q₂)
        have hq_exp : ((q₁ : ℝ) ^ (kl.2.val * (pts j).1.val)) * ((q₂ : ℝ) ^ (kl.2.val * (pts j).2.val)) =
            Real.exp (lam_eff kl * u_eff j) *
              Real.exp (-((kl.2.val : ℝ) * ((pts j).2.val : ℝ) * Λ / (b₂ : ℝ))) := by
          rw [← Real.exp_add]
          have hq1 : (q₁ : ℝ) ^ (kl.2.val * (pts j).1.val) =
              Real.exp (((kl.2.val * (pts j).1.val : ℕ) : ℝ) * Real.log (q₁ : ℝ)) := by
            rw [← Real.log_pow, Real.exp_log (pow_pos hq1_pos _)]
          have hq2 : (q₂ : ℝ) ^ (kl.2.val * (pts j).2.val) =
              Real.exp (((kl.2.val * (pts j).2.val : ℕ) : ℝ) * Real.log (q₂ : ℝ)) := by
            rw [← Real.log_pow, Real.exp_log (pow_pos hq2_pos _)]
          rw [hq1, hq2, ← Real.exp_add]
          congr 1
          dsimp [lam_eff, u_eff, θ, Λ]
          have hb₂_ne : (b₂ : ℝ) ≠ 0 := by exact_mod_cast hb₂_pos.ne'
          push_cast
          field_simp [hZeff_pos.ne', hb₂_ne]
          ring
        rw [hq_exp]
        have hfactor : Real.exp (lam_eff kl * u_eff j) *
            Real.exp (-((kl.2.val : ℝ) * ((pts j).2.val : ℝ) * Λ / (b₂ : ℝ))) -
            Real.exp (lam_eff kl * u_eff j) =
            Real.exp (lam_eff kl * u_eff j) *
              (Real.exp (-((kl.2.val : ℝ) * ((pts j).2.val : ℝ) * Λ / (b₂ : ℝ))) - 1) := by ring
        rw [hfactor, abs_mul, abs_of_pos (Real.exp_pos _)]
        set δ_arg : ℝ := -((kl.2.val : ℝ) * ((pts j).2.val : ℝ) * Λ / (b₂ : ℝ))
        have hδ_le : |δ_arg| ≤ (P.L : ℝ) * (P.S : ℝ) * |Λ| := by
          dsimp [δ_arg]
          rw [abs_neg, abs_div, abs_mul, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_pos (by exact_mod_cast hb₂_pos : (0 : ℝ) < (b₂ : ℝ))]
          have hl_le : (kl.2.val : ℝ) ≤ (P.L : ℝ) := by exact_mod_cast kl.2.isLt.le
          have hs_le : ((pts j).2.val : ℝ) ≤ (P.S : ℝ) := by exact_mod_cast (pts j).2.isLt.le
          have hb2_ge1 : (1 : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb₂_pos
          have hnum : (kl.2.val : ℝ) * ((pts j).2.val : ℝ) * |Λ| ≤ (P.L : ℝ) * (P.S : ℝ) * |Λ| := by
            have h1 := mul_le_mul hl_le hs_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          exact le_trans (div_le_self (by positivity) hb2_ge1) hnum
        have hδ_le1 : |δ_arg| ≤ 1 := by
          have h1 : (P.L : ℝ) * (P.S : ℝ) * |Λ| ≤
              2 * (P.L : ℝ) * (P.S : ℝ) * Real.exp U * Real.exp (-5 * (E : ℝ)) := by
            have heU : (1 : ℝ) ≤ Real.exp U := Real.one_le_exp hU_nn
            have hLS_nn : 0 ≤ (P.L : ℝ) * (P.S : ℝ) := by positivity
            calc
              (P.L : ℝ) * (P.S : ℝ) * |Λ| ≤ (P.L : ℝ) * (P.S : ℝ) * Real.exp (-5 * (E : ℝ)) :=
                mul_le_mul_of_nonneg_left hlt.le hLS_nn
              _ ≤ (2 * (P.L : ℝ) * (P.S : ℝ) * Real.exp U) * Real.exp (-5 * (E : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                nlinarith
          exact le_trans hδ_le (le_trans h1 (le_trans P.herr_lam (Real.exp_le_one_iff.mpr (by
            have hEnn : (0 : ℝ) ≤ (E : ℝ) := by positivity
            linarith))))
        have hexp_sub := Real.abs_exp_sub_one_le hδ_le1
        calc
          Real.exp (lam_eff kl * u_eff j) * |Real.exp δ_arg - 1|
              ≤ Real.exp U * (2 * |δ_arg|) :=
                mul_le_mul (Real.exp_le_exp.mpr harg_le_U) hexp_sub (abs_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp U * (2 * ((P.L : ℝ) * (P.S : ℝ) * |Λ|)) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ ≤ Real.exp U * (2 * ((P.L : ℝ) * (P.S : ℝ) * Real.exp (-5 * (E : ℝ)))) := by
                have hpos : 0 ≤ Real.exp U * (2 * ((P.L : ℝ) * (P.S : ℝ))) := by positivity
                nlinarith
          _ = 2 * (P.L : ℝ) * (P.S : ℝ) * Real.exp U * Real.exp (-5 * (E : ℝ)) := by ring
          _ ≤ Real.exp (-3.5 * (E : ℝ)) := P.herr_lam
      -- (3) 삼각부등식 결합 (|u_eff j|^k ≤ 1!)
      have hrew : A_eff kl j - (u_eff j) ^ kl.1.val *
          ∑ t ∈ Finset.range P.M, (lam_eff kl * u_eff j) ^ t / (t.factorial : ℝ) =
          (u_eff j) ^ kl.1.val *
            ((((q₁ : ℝ) ^ (kl.2.val * (pts j).1.val)) * ((q₂ : ℝ) ^ (kl.2.val * (pts j).2.val)) -
              Real.exp (lam_eff kl * u_eff j)) +
             (Real.exp (lam_eff kl * u_eff j) -
              ∑ t ∈ Finset.range P.M, (lam_eff kl * u_eff j) ^ t / (t.factorial : ℝ))) := by
        dsimp [A_eff, u_eff]; ring
      rw [hrew, abs_mul, abs_of_nonneg (pow_nonneg hu0_j _)]
      have hu_pow_le1 : (u_eff j) ^ kl.1.val ≤ 1 := pow_le_one₀ hu0_j hu1_j
      calc
        (u_eff j) ^ kl.1.val * |_ + _| ≤ 1 * (|_ + _|) :=
            mul_le_mul_of_nonneg_right hu_pow_le1 (abs_nonneg _)
        _ ≤ Real.exp (-3.5 * (E : ℝ)) + Real.exp (-3.5 * (E : ℝ)) := by
            rw [one_mul]; exact le_trans (abs_add_le _ _) (add_le_add hlam_err htaylor)
        _ = err_max := by dsimp [err_max]; ring
    have herr_le1 : err_max ≤ 1 := by
      have hE_ge1 : (1 : ℝ) ≤ (E : ℝ) := by exact_mod_cast P.hE_pos
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      dsimp [err_max]
      calc
        2 * Real.exp (-3.5 * (E : ℝ)) ≤ Real.exp 1 * Real.exp (-3.5 * (E : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
        _ = Real.exp (1 - 3.5 * (E : ℝ)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have hsum_deg : ∑ kl : Fin P.K × Fin P.L, kl.1.val = (P.K * (P.K - 1) / 2) * P.L := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun x => x) P.K, Finset.sum_range_id P.K, mul_comm]
    have hcard_eq : Fintype.card (Fin P.K × Fin P.L) = P.K * P.L := by simp
    have hdet_ub := taylor_det_abs_le P.M U err_max hU_nn (by dsimp [err_max]; positivity) herr_le1
      u_eff (fun j => by dsimp [u_eff]; positivity)
      (fun j => by
        dsimp [u_eff]; rw [div_le_one hZeff_pos]
        exact_mod_cast (show (pts j).1.val * b₂ + (pts j).2.val * b₁ ≤ Zeff by
          dsimp [Zeff]
          exact Nat.add_le_add (Nat.mul_le_mul_right b₂ (pts j).1.isLt.le)
            (Nat.mul_le_mul_right b₁ (pts j).2.isLt.le)))
      (fun kl => kl.1.val) lam_eff (fun kl => by dsimp [lam_eff]; positivity) hlam_le_U
      A_eff hA_err
      (by rw [hcard_eq, hsum_deg]; exact P.hE_pos)
      (by rw [hcard_eq, hsum_deg]; exact P.hratio)
    rw [hcard_eq, hsum_deg] at hdet_ub
    -- 4) |A_int.det| = Zeff^(sum deg) * |A_eff.det| ≤ Z^(sum deg) * |A_eff.det| < 1 ⇒ 1 ≤ |A_int.det| < 1 모순!
    have hZ_pow : (Zeff : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L) ≤ (Z : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hZeff_le_Z) _
    have hlt_one : |(A_int.det : ℝ)| < 1 := by
      rw [hdet_eff, abs_mul, abs_of_pos (pow_pos hZeff_pos _)]
      have h1 : (Zeff : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L) * |A_eff.det| ≤
          (Z : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L) *
            (((P.M + 1 : ℕ) : ℝ) ^ (P.K * P.L) * (((P.K * P.L).factorial : ℕ) : ℝ) *
              max (Real.exp (-2 * (E : ℝ))) (err_max * Real.exp (((P.K * P.L : ℕ) : ℝ) * U))) :=
        mul_le_mul hZ_pow hdet_ub (abs_nonneg _) (by positivity)
      have h2 : (Z : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L) *
            (((P.M + 1 : ℕ) : ℝ) ^ (P.K * P.L) * (((P.K * P.L).factorial : ℕ) : ℝ) *
              max (Real.exp (-2 * (E : ℝ))) (err_max * Real.exp (((P.K * P.L : ℕ) : ℝ) * U))) < 1 := by
        rcases max_choice (Real.exp (-2 * (E : ℝ))) (err_max * Real.exp (((P.K * P.L : ℕ) : ℝ) * U)) with hm | hm
        · rw [hm]
          have ht0 := P.htot_t0
          have hrew : (Z : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L) *
              (((P.M + 1 : ℕ) : ℝ) ^ (P.K * P.L) * (((P.K * P.L).factorial : ℕ) : ℝ) * Real.exp (-2 * (E : ℝ))) =
              ((P.M + 1 : ℕ) : ℝ) ^ (P.K * P.L) * (((P.K * P.L).factorial : ℕ) : ℝ) *
                (Z : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L) * Real.exp (-2 * (E : ℝ)) := by ring
          rw [hrew]; exact ht0
        · rw [hm]
          have ht1 := P.htot_t1
          have hrew : (Z : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L) *
              (((P.M + 1 : ℕ) : ℝ) ^ (P.K * P.L) * (((P.K * P.L).factorial : ℕ) : ℝ) *
                (err_max * Real.exp (((P.K * P.L : ℕ) : ℝ) * U))) =
              ((P.M + 1 : ℕ) : ℝ) ^ (P.K * P.L) * (((P.K * P.L).factorial : ℕ) : ℝ) *
                (Z : ℝ) ^ (P.K * (P.K - 1) / 2 * P.L) *
                (err_max * Real.exp (((P.K * P.L : ℕ) : ℝ) * U)) := by ring
          rw [hrew]; exact ht1
      exact lt_of_le_of_lt h1 h2
    linarith

/-- 서로소 지수 핵심 정리: `b₁.Coprime b₂`이면
`Real.exp (-5 * E) ≤ |(b₁ : ℝ) * Real.log q₁ - (b₂ : ℝ) * Real.log q₂|`! -/
theorem archimedean_two_log_coprime {q₁ q₂ b₁ b₂ B : ℕ}
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hcop_q : q₁.Coprime q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hcop_b : b₁.Coprime b₂)
    (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B) :
    Real.exp (-5 * (((mkArchTwoLogParams hq₁ hq₂ (by omega : 1 ≤ B)).K *
        (mkArchTwoLogParams hq₁ hq₂ (by omega : 1 ≤ B)).L *
        ((mkArchTwoLogParams hq₁ hq₂ (by omega : 1 ≤ B)).K *
         (mkArchTwoLogParams hq₁ hq₂ (by omega : 1 ≤ B)).L - 1) / 2 -
        ((mkArchTwoLogParams hq₁ hq₂ (by omega : 1 ≤ B)).K *
         ((mkArchTwoLogParams hq₁ hq₂ (by omega : 1 ≤ B)).K - 1) / 2) *
         (mkArchTwoLogParams hq₁ hq₂ (by omega : 1 ≤ B)).L : ℕ) : ℝ)) ≤
      |(b₁ : ℝ) * Real.log (q₁ : ℝ) - (b₂ : ℝ) * Real.log (q₂ : ℝ)| :=
  archimedean_two_log_coprime_of_params (mkArchTwoLogParams hq₁ hq₂ (by omega))
    hq₁ hq₂ hcop_q hb₁_pos hb₂_pos hcop_b hb₁_le hb₂_le

/-- **정리 22.2 (무조건부 아르키메데스 두 로그 선형형식 — 임의 지수 `1 ≤ b₁, b₂ ≤ B`)**:
서로소 `q₁, q₂ ≥ 2`와 임의의 `1 ≤ b₁, b₂ ≤ B`에 대해:
  `Real.exp (-archTwoLogExpr q₁ q₂ B) ≤ |(b₁ : ℝ) * Real.log q₁ - (b₂ : ℝ) * Real.log q₂|`! -/
theorem archimedean_two_log_bound {q₁ q₂ b₁ b₂ B : ℕ}
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hcop_q : q₁.Coprime q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B) :
    Real.exp (-archTwoLogExpr q₁ q₂ B) ≤
      |(b₁ : ℝ) * Real.log (q₁ : ℝ) - (b₂ : ℝ) * Real.log (q₂ : ℝ)| := by
  set g := b₁.gcd b₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b₂ hb₁_pos
  set b₁' := b₁ / g
  set b₂' := b₂ / g
  have hb₁_eq : b₁ = b₁' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left b₁ b₂)).symm
  have hb₂_eq : b₂ = b₂' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right b₁ b₂)).symm
  have hb₁'_pos : 0 < b₁' := Nat.div_pos (Nat.le_of_dvd hb₁_pos (Nat.gcd_dvd_left b₁ b₂)) hg_pos
  have hb₂'_pos : 0 < b₂' := Nat.div_pos (Nat.le_of_dvd hb₂_pos (Nat.gcd_dvd_right b₁ b₂)) hg_pos
  have hb₁'_le : b₁' ≤ B := le_trans (Nat.div_le_self b₁ g) hb₁_le
  have hb₂'_le : b₂' ≤ B := le_trans (Nat.div_le_self b₂ g) hb₂_le
  have hcop_b : b₁'.Coprime b₂' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hcore := archimedean_two_log_coprime hq₁ hq₂ hcop_q hb₁'_pos hb₂'_pos hcop_b hb₁'_le hb₂'_le
  set P := mkArchTwoLogParams hq₁ hq₂ (by omega : 1 ≤ B)
  have hexp_le : Real.exp (-archTwoLogExpr q₁ q₂ B) ≤
      Real.exp (-5 * (((P.K * P.L) * (P.K * P.L - 1) / 2 - (P.K * (P.K - 1) / 2) * P.L : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hub := P.h5E_ub
    unfold archTwoLogExpr; linarith
  have hfactor : |(b₁ : ℝ) * Real.log (q₁ : ℝ) - (b₂ : ℝ) * Real.log (q₂ : ℝ)| =
      (g : ℝ) * |(b₁' : ℝ) * Real.log (q₁ : ℝ) - (b₂' : ℝ) * Real.log (q₂ : ℝ)| := by
    conv_lhs => rw [hb₁_eq, hb₂_eq]
    push_cast
    have hrew : (b₁' : ℝ) * (g : ℝ) * Real.log (q₁ : ℝ) - (b₂' : ℝ) * (g : ℝ) * Real.log (q₂ : ℝ) =
        (g : ℝ) * ((b₁' : ℝ) * Real.log (q₁ : ℝ) - (b₂' : ℝ) * Real.log (q₂ : ℝ)) := by ring
    rw [hrew, abs_mul, abs_of_pos (by exact_mod_cast hg_pos)]
  rw [hfactor]
  have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  calc
    Real.exp (-archTwoLogExpr q₁ q₂ B)
        ≤ |(b₁' : ℝ) * Real.log (q₁ : ℝ) - (b₂' : ℝ) * Real.log (q₂ : ℝ)| := le_trans hexp_le hcore
    _ = 1 * |(b₁' : ℝ) * Real.log (q₁ : ℝ) - (b₂' : ℝ) * Real.log (q₂ : ℝ)| := (one_mul _).symm
    _ ≤ (g : ℝ) * |(b₁' : ℝ) * Real.log (q₁ : ℝ) - (b₂' : ℝ) * Real.log (q₂ : ℝ)| :=
        mul_le_mul_of_nonneg_right hg_ge1 (abs_nonneg _)

/-- **정리 22.3 (무조건부 효과적 Pillai / 두 거듭제곱 거리 하계)**:
서로소 `q₁, q₂ ≥ 2`와 임의의 `1 ≤ b₁, b₂ ≤ B`에 대해 `q₁^b₁ > q₂^b₂`이면
  `Real.log ((q₁ ^ b₁ : ℝ) / ((q₁ ^ b₁ : ℝ) - (q₂ ^ b₂ : ℝ))) ≤ archTwoLogExpr q₁ q₂ B + 1`!
즉 두 순수 거듭제곱의 차는 지수적으로 가까워질 수 없다:
  `(q₁ ^ b₁ : ℝ) - (q₂ ^ b₂ : ℝ) ≥ (q₂ ^ b₂ : ℝ) * Real.exp (-archTwoLogExpr q₁ q₂ B)`! -/
theorem effective_pillai_distance_bound {q₁ q₂ b₁ b₂ B : ℕ}
    (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hcop_q : q₁.Coprime q₂)
    (hb₁_pos : 0 < b₁) (hb₂_pos : 0 < b₂) (hb₁_le : b₁ ≤ B) (hb₂_le : b₂ ≤ B)
    (hlt : q₂ ^ b₂ < q₁ ^ b₁) :
    ((q₂ ^ b₂ : ℕ) : ℝ) * Real.exp (-archTwoLogExpr q₁ q₂ B) ≤
      ((q₁ ^ b₁ - q₂ ^ b₂ : ℕ) : ℝ) := by
  have hlog := archimedean_two_log_bound hq₁ hq₂ hcop_q hb₁_pos hb₂_pos hb₁_le hb₂_le
  have hpos1 : (0 : ℝ) < ((q₁ ^ b₁ : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < q₁) b₁
  have hpos2 : (0 : ℝ) < ((q₂ ^ b₂ : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < q₂) b₂
  have hlt_r : ((q₂ ^ b₂ : ℕ) : ℝ) < ((q₁ ^ b₁ : ℕ) : ℝ) := by exact_mod_cast hlt
  have hΛ_pos : 0 < (b₁ : ℝ) * Real.log (q₁ : ℝ) - (b₂ : ℝ) * Real.log (q₂ : ℝ) := by
    have hl := Real.log_lt_log hpos2 hlt_r
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hl
    linarith
  rw [abs_of_pos hΛ_pos] at hlog
  -- log(q₁^b₁ / q₂^b₂) = b₁ log q₁ - b₂ log q₂ ≤ (q₁^b₁ - q₂^b₂) / q₂^b₂!
  have hlog_ub : (b₁ : ℝ) * Real.log (q₁ : ℝ) - (b₂ : ℝ) * Real.log (q₂ : ℝ) ≤
      ((q₁ ^ b₁ - q₂ ^ b₂ : ℕ) : ℝ) / ((q₂ ^ b₂ : ℕ) : ℝ) := by
    have h1 : (b₁ : ℝ) * Real.log (q₁ : ℝ) - (b₂ : ℝ) * Real.log (q₂ : ℝ) =
        Real.log (((q₁ ^ b₁ : ℕ) : ℝ) / ((q₂ ^ b₂ : ℕ) : ℝ)) := by
      rw [Real.log_div hpos1.ne' hpos2.ne', Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    rw [h1]
    have hle := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    have hsub : ((q₁ ^ b₁ : ℕ) : ℝ) / ((q₂ ^ b₂ : ℕ) : ℝ) - 1 =
        ((q₁ ^ b₁ - q₂ ^ b₂ : ℕ) : ℝ) / ((q₂ ^ b₂ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt.le]; field_simp
    linarith
  exact (le_div_iff₀ hpos2).mp (le_trans hlog hlog_ub) |> fun h => by linarith

end AbcResearch
