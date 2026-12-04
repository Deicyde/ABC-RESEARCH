import Mathlib
import AbcResearch.Slab.ShearedBezout2DEngine
import AbcResearch.Core.PrimePowerConcentration

/-!
# 모듈 59: 일반 차원 $r$ 전단 행렬식 엔진, 이진 반감 비둘기집 및 부다항식 `abc` 환원 (`MultiDimShearedEngine`)

이 모듈은 모듈 57–58(`ShearedBezout2DEngine`, `BeatOneFourthStrict`, $r = 2$)의 2차원 구조를
**임의의 고정 차원 $r \ge 1$**로 완전히 일반화한다 (`sorry` / `admit` / 커스텀 `axiom` 0개):

1. **Section 1 (`det_rect_sheared_r_padic_val_ge` — 무조건, 임의의 $r \ge 1$)**:
   임의의 차원 $r$과 $D_0 \ge m + D_1$에 대해 $r$차원 직사각 전단 행렬 `rectShearedRMatrix`의
   무손실 $p$-진 부치 하계 $v_p(\det M) \ge |\Delta_{D_1}^r| \cdot m$을 증명한다.
2. **Section 2 (`dyadic_halving_r_tuple`, `exists_multi_prime_r_tuple` — 무조건, 임의의 $r \ge 1$)**:
   이진 반감(Dyadic Halving) 보조정리를 통해 크기 $(2\cdot\text{ratio})^{2r} + 1$ 이상의 임의의 집합에서
   같은 방향의 기하급수적 $r$-튜플을 추출하고, 공통 분모 $d_0 \in [Q/2, Q]$와 비공명 $r$-튜플
   $(\beta_1, \dots, \beta_r)$을 구성한다.
3. **Section 3 (`c_sharp`, `E_sharp`, `inv_one_sub_c_sharp_rpow_ge`, `filtered_sheared_r_dim_contradiction_core`,
   `conditional_global_abc_of_sharp_r_dim`, `conditional_subpolynomial_abc_of_wall1`)**:
   임의의 $r \ge 1$에 대한 날카로운 상수 $c_r = \frac{r}{(r+1)^{1+1/r}}$, 전역 지수
   $E_r = \frac{1 - c_r}{3} \to 0$과 4줄 대수 부등식 $\frac{\gamma}{1 - c_r} \le \frac{1}{1 - c_r \gamma^{1/r}}$을
   증명하고, Wall 1 (`SharpBohrSimplexMinor r`)로부터
   $$\forall \varepsilon > 0,\quad \exists C > 0,\quad \forall a + b = c \text{ (coprime)},\quad
     \log c \le C \cdot \operatorname{rad}(a b c)^{\varepsilon}$$
   로의 완전한 형식 환원을 확립한다.
-/

namespace AbcResearch

open Nat Finset Matrix
open scoped Classical

section MultiDimShearedEngine

/-! ## Section 1: 일반 차원 $r$ 단체 격자 및 무손실 $p$-진 행렬식 부치 하계 -/

/-- $r$차원 단체 격자 `simplexR r D := {k : Fin r → ℕ | ∑ t, k t < D}`. -/
def simplexR (r D : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => Finset.range D).filter (fun k => ∑ t : Fin r, k t < D)

lemma mem_simplexR {r D : ℕ} {k : Fin r → ℕ} :
    k ∈ simplexR r D ↔ ∑ t : Fin r, k t < D := by
  simp only [simplexR, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun t => ?_, h⟩
    exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)) h

lemma card_simplexR_le_pow (r D : ℕ) : (simplexR r D).card ≤ D ^ r := by
  calc (simplexR r D).card
      ≤ (Fintype.piFinset fun _ : Fin r => Finset.range D).card := Finset.card_filter_le _ _
    _ = ∏ _t : Fin r, (Finset.range D).card := Fintype.card_piFinset _
    _ = D ^ r := by simp

lemma card_simplexR_pos {r D : ℕ} (hD : 1 ≤ D) : 1 ≤ (simplexR r D).card := by
  have hmem : (fun _ : Fin r => 0) ∈ simplexR r D := by
    rw [mem_simplexR]; simp; omega
  exact Finset.one_le_card.mpr ⟨_, hmem⟩

lemma card_simplexR_ge_div_pow {r D : ℕ} (hr : 1 ≤ r) :
    (D / r) ^ r ≤ (simplexR r D).card := by
  by_cases h0 : D / r = 0
  · rw [h0, zero_pow (by omega)]; exact Nat.zero_le _
  have hsub : (Fintype.piFinset fun _ : Fin r => Finset.range (D / r)) ⊆ simplexR r D := by
    intro k hk
    rw [Fintype.mem_piFinset] at hk
    rw [mem_simplexR]
    have hlt : ∀ t : Fin r, k t < D / r := fun t => Finset.mem_range.mp (hk t)
    have hsum : ∑ t : Fin r, k t < ∑ _t : Fin r, (D / r) := by
      refine Finset.sum_lt_sum (fun t _ => (hlt t).le) ⟨⟨0, hr⟩, Finset.mem_univ _, hlt ⟨0, hr⟩⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact lt_of_lt_of_le hsum (Nat.mul_div_le D r)
  calc (D / r) ^ r
      = ∏ _t : Fin r, (Finset.range (D / r)).card := by simp
    _ = (Fintype.piFinset fun _ : Fin r => Finset.range (D / r)).card := (Fintype.card_piFinset _).symm
    _ ≤ (simplexR r D).card := Finset.card_le_card hsub

/-- $r$차원 직사각 전단 행렬의 행 인덱스 타입. -/
abbrev RowR (r D₀ D₁ : ℕ) :=
  {k : Fin r → ℕ // k ∈ simplexR r D₀} ⊕ {k : Fin r → ℕ // k ∈ simplexR r D₁}

/-- $r$차원 직사각 전단 행렬:
- 위 블록 `inl k` (`∑ k_t < D₀`): `∏ t, C(j_t, k_t)`
- 아래 블록 `inr k` (`∑ k_t < D₁`): `(∏ t, C(j_t, k_t)) * α^(i j) * ∏ t, (β t)^(j_t)`. -/
noncomputable def rectShearedRMatrix (r D₀ D₁ : ℕ) (α : ℚ) (β : Fin r → ℚ)
    (i : (Fin r → ℕ) → ℤ) (T : RowR r D₀ D₁ → (Fin r → ℕ)) :
    Matrix (RowR r D₀ D₁) (RowR r D₀ D₁) ℚ :=
  fun row col =>
    match row with
    | Sum.inl k => ∏ t : Fin r, ((T col t).choose (k.1 t) : ℚ)
    | Sum.inr k => (∏ t : Fin r, ((T col t).choose (k.1 t) : ℚ)) *
        α ^ (i (T col)) * (∏ t : Fin r, (β t) ^ (T col t))

/-- 보조: `QValGe p`의 유한곱 보존. -/
lemma QValGe_finset_prod {ι : Type*} {p : ℕ} (hp : Nat.Prime p) (s : Finset ι)
    (v : ι → ℕ) (f : ι → ℚ) (hf : ∀ x ∈ s, QValGe p (v x) (f x)) :
    QValGe p (∑ x ∈ s, v x) (∏ x ∈ s, f x) := by
  induction s using Finset.induction_on with
  | empty => simpa using QValGe_nat p hp 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact QValGe_mul hp (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- 보조: 다변수 이항 전개 꼬리 `∏ t, (1 + u t)^(j t) - ∑_{d ∈ simplexR r m} (∏ t, C(j t, d t) * (u t)^(d t))`는
`QValGe p m`을 만족한다 (`∀ t, QValGe p 1 (u t)`일 때). -/
private lemma QValGe_r_var_binom_tail {r p m : ℕ} (hp : Nat.Prime p)
    {u : Fin r → ℚ} (hu : ∀ t, QValGe p 1 (u t)) (j : Fin r → ℕ) :
    QValGe p m ((∏ t : Fin r, (1 + u t) ^ (j t)) -
      ∑ d ∈ simplexR r m, (∏ t : Fin r, ((j t).choose (d t) : ℚ)) * (∏ t : Fin r, (u t) ^ (d t))) := by
  have h1 : ∀ t : Fin r, (1 + u t) ^ (j t) =
      ∑ d ∈ Finset.range (max (j t + 1) m), ((j t).choose d : ℚ) * (u t) ^ d := fun t => by
    have hexp : (1 + u t) ^ (j t) = ∑ d ∈ Finset.range (j t + 1), ((j t).choose d : ℚ) * (u t) ^ d := by
      rw [add_comm 1 (u t), add_pow]
      refine Finset.sum_congr rfl fun d _ => by rw [one_pow, mul_one, mul_comm]
    rw [hexp]
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun d _ hd => ?_
    rw [Finset.mem_range, not_lt] at hd
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  set B : Finset (Fin r → ℕ) := Fintype.piFinset fun t : Fin r => Finset.range (max (j t + 1) m)
  have hprod : ∏ t : Fin r, (1 + u t) ^ (j t) =
      ∑ d ∈ B, (∏ t : Fin r, ((j t).choose (d t) : ℚ)) * (∏ t : Fin r, (u t) ^ (d t)) := by
    have hstep : ∏ t : Fin r, (1 + u t) ^ (j t) =
        ∏ t : Fin r, ∑ d ∈ Finset.range (max (j t + 1) m), ((j t).choose d : ℚ) * (u t) ^ d :=
      Finset.prod_congr rfl fun t _ => h1 t
    rw [hstep, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.prod_mul_distrib]
  have hsub : simplexR r m ⊆ B := by
    intro d hd
    rw [mem_simplexR] at hd
    rw [Fintype.mem_piFinset]
    intro t
    rw [Finset.mem_range]
    have hdt : d t < m := lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)) hd
    exact lt_of_lt_of_le hdt (le_max_right _ _)
  have hdiff : (∏ t : Fin r, (1 + u t) ^ (j t)) -
      ∑ d ∈ simplexR r m, (∏ t : Fin r, ((j t).choose (d t) : ℚ)) * (∏ t : Fin r, (u t) ^ (d t)) =
      ∑ d ∈ B \ simplexR r m, (∏ t : Fin r, ((j t).choose (d t) : ℚ)) * (∏ t : Fin r, (u t) ^ (d t)) := by
    rw [hprod, ← Finset.sum_sdiff hsub]
    ring
  rw [hdiff]
  refine QValGe_sum hp (B \ simplexR r m) _ fun d hd => ?_
  have hge : m ≤ ∑ t : Fin r, d t := by
    by_contra hlt; push Not at hlt
    exact (Finset.mem_sdiff.mp hd).2 (mem_simplexR.mpr hlt)
  have hu_prod : QValGe p (∑ t : Fin r, d t) (∏ t : Fin r, (u t) ^ (d t)) := by
    refine QValGe_finset_prod hp Finset.univ d (fun t => (u t) ^ (d t)) fun t _ => ?_
    simpa [one_mul] using QValGe_pow hp (hu t) (d t)
  have hc_prod : QValGe p 0 (∏ t : Fin r, ((j t).choose (d t) : ℚ)) := by
    have h0 := QValGe_finset_prod hp Finset.univ (fun _ => 0) (fun t => ((j t).choose (d t) : ℚ))
      (fun t _ => QValGe_nat p hp ((j t).choose (d t)))
    simpa using h0
  simpa [zero_add] using QValGe_mul hp hc_prod (QValGe_mono hge hu_prod)

/-- **핵심 정리 59.1 (`det_rect_sheared_r_padic_val_ge` — 일반 차원 $r$ 무손실 $p$-진 행렬식 부치 하계)**:
임의의 $r \in \mathbb{N}$과 $D_0 \ge m + D_1$에 대해, $r$차원 직사각 전단 행렬의 행렬식은
무손실로 `QValGe p ((simplexR r D₁).card * m)`을 만족한다! -/
theorem det_rect_sheared_r_padic_val_ge {r p D₀ D₁ m : ℕ} (hp : Nat.Prime p)
    (hD₀ : m + D₁ ≤ D₀)
    {α : ℚ} {β : Fin r → ℚ} (hαne0 : α ≠ 0) (hα0 : QValGe p 0 α) (hαinv0 : QValGe p 0 α⁻¹)
    (hαm : QValGe p m (α - 1))
    (hβ : ∀ t : Fin r, QValGe p 1 (β t - 1))
    (i : (Fin r → ℕ) → ℤ) (T : RowR r D₀ D₁ → (Fin r → ℕ)) :
    QValGe p ((simplexR r D₁).card * m) (rectShearedRMatrix r D₀ D₁ α β i T).det := by
  let u : Fin r → ℚ := fun t => β t - 1
  have hβ_eq : ∀ t : Fin r, β t = 1 + u t := fun t => by dsimp only [u]; ring
  have h1_0 : QValGe p 0 (1 : ℚ) := by simpa using QValGe_nat p hp 1
  have hβ_0 : ∀ t : Fin r, QValGe p 0 (β t) := fun t => by
    rw [hβ_eq t]; exact QValGe_add hp h1_0 (QValGe_mono (Nat.zero_le 1) (hβ t))
  let coeff (k v : Fin r → ℕ) : ℚ :=
    ∑ d ∈ simplexR r m,
      if ∀ t : Fin r, k t ≤ v t ∧ v t ≤ k t + d t then
        (∏ t : Fin r, (((k t).choose (d t - (v t - k t)) * (v t).choose (k t) : ℕ) : ℚ)) *
        (∏ t : Fin r, (u t) ^ (d t))
      else 0
  let Cblk : Matrix {k // k ∈ simplexR r D₁} {k // k ∈ simplexR r D₀} ℚ :=
    Matrix.of (fun k v => -coeff k.1 v.1)
  let U : Matrix (RowR r D₀ D₁) (RowR r D₀ D₁) ℚ :=
    Matrix.fromBlocks (1 : Matrix {k // k ∈ simplexR r D₀} _ ℚ) 0 Cblk
      (1 : Matrix {k // k ∈ simplexR r D₁} _ ℚ)
  have hU_det : U.det = 1 := by
    dsimp only [U]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]
  let M := rectShearedRMatrix r D₀ D₁ α β i T
  let N := U * M
  have hdet_eq : M.det = N.det := by
    dsimp only [N]; rw [Matrix.det_mul, hU_det, one_mul]
  have hN_top : ∀ (row : {k // k ∈ simplexR r D₀}) (col : RowR r D₀ D₁),
      QValGe p 0 (N (Sum.inl row) col) := by
    intro row col
    have hval : N (Sum.inl row) col = M (Sum.inl row) col := by
      change (U * M) (Sum.inl row) col = _
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [U, Matrix.fromBlocks, Matrix.one_apply]
    rw [hval]
    dsimp only [M, rectShearedRMatrix]
    have h0 := QValGe_finset_prod hp Finset.univ (fun _ => 0)
      (fun t => ((T col t).choose (row.1 t) : ℚ))
      (fun t _ => QValGe_nat p hp ((T col t).choose (row.1 t)))
    simpa using h0
  have hN_bot : ∀ (k : {k // k ∈ simplexR r D₁}) (col : RowR r D₀ D₁),
      QValGe p m (N (Sum.inr k) col) := by
    intro k col
    set j : Fin r → ℕ := T col
    have hsum_top : ∑ v : {v // v ∈ simplexR r D₀},
          coeff k.1 v.1 * (∏ t : Fin r, ((j t).choose (v.1 t) : ℚ)) =
        (∏ t : Fin r, ((j t).choose (k.1 t) : ℚ)) *
          ∑ d ∈ simplexR r m, (∏ t : Fin r, ((j t).choose (d t) : ℚ)) * (∏ t : Fin r, (u t) ^ (d t)) := by
      have hswap :
          ∑ v : {v // v ∈ simplexR r D₀}, coeff k.1 v.1 * (∏ t : Fin r, ((j t).choose (v.1 t) : ℚ)) =
          ∑ d ∈ simplexR r m, (∏ t : Fin r, (u t) ^ (d t)) *
            ∑ v : {v // v ∈ simplexR r D₀},
              if ∀ t : Fin r, k.1 t ≤ v.1 t ∧ v.1 t ≤ k.1 t + d t then
                ∏ t : Fin r, (((k.1 t).choose (d t - (v.1 t - k.1 t)) * (v.1 t).choose (k.1 t) : ℕ) : ℚ) *
                  ((j t).choose (v.1 t) : ℚ)
              else 0 := by
        simp only [coeff, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hcond
        · rw [Finset.prod_mul_distrib]; ring
        · ring
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hk_lt : ∑ t : Fin r, k.1 t < D₁ := mem_simplexR.mp k.2
      have hd_lt : ∑ t : Fin r, d t < m := mem_simplexR.mp hd
      have hinner :
          (∑ v : {v // v ∈ simplexR r D₀},
            if ∀ t : Fin r, k.1 t ≤ v.1 t ∧ v.1 t ≤ k.1 t + d t then
              ∏ t : Fin r, (((k.1 t).choose (d t - (v.1 t - k.1 t)) * (v.1 t).choose (k.1 t) : ℕ) : ℚ) *
                ((j t).choose (v.1 t) : ℚ)
            else 0) =
          ∏ t : Fin r, ∑ s ∈ Finset.range (d t + 1),
            (((k.1 t).choose (d t - s) * (k.1 t + s).choose (k.1 t) : ℕ) : ℚ) *
              ((j t).choose (k.1 t + s) : ℚ) := by
        rw [Finset.prod_univ_sum]
        have h1 :
            (∑ v : {v // v ∈ simplexR r D₀},
              if ∀ t : Fin r, k.1 t ≤ v.1 t ∧ v.1 t ≤ k.1 t + d t then
                ∏ t : Fin r, (((k.1 t).choose (d t - (v.1 t - k.1 t)) * (v.1 t).choose (k.1 t) : ℕ) : ℚ) *
                  ((j t).choose (v.1 t) : ℚ)
              else 0) =
            ∑ v ∈ (simplexR r D₀).filter (fun v => ∀ t : Fin r, k.1 t ≤ v t ∧ v t ≤ k.1 t + d t),
              ∏ t : Fin r, (((k.1 t).choose (d t - (v t - k.1 t)) * (v t).choose (k.1 t) : ℕ) : ℚ) *
                ((j t).choose (v t) : ℚ) := by
          rw [Finset.sum_filter, ← Finset.sum_coe_sort (simplexR r D₀)]
        rw [h1]
        refine Finset.sum_bij (fun v _ t => v t - k.1 t) ?_ ?_ ?_ ?_
        · intro v hv
          have h := (Finset.mem_filter.mp hv).2
          rw [Fintype.mem_piFinset]
          intro t; rw [Finset.mem_range]; have := h t; omega
        · intro v₁ hv₁ v₂ hv₂ hEq
          have h1' := (Finset.mem_filter.mp hv₁).2
          have h2' := (Finset.mem_filter.mp hv₂).2
          funext t
          have ht := congrFun hEq t
          have := h1' t; have := h2' t; omega
        · intro s hs
          rw [Fintype.mem_piFinset] at hs
          refine ⟨fun t => k.1 t + s t, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨mem_simplexR.mpr ?_, fun t => ?_⟩
            · rw [Finset.sum_add_distrib]
              have hs_le : ∑ t : Fin r, s t ≤ ∑ t : Fin r, d t :=
                Finset.sum_le_sum fun t _ => by have := Finset.mem_range.mp (hs t); omega
              omega
            · dsimp only; have := Finset.mem_range.mp (hs t); omega
          · funext t; dsimp only; omega
        · intro v hv
          have h := (Finset.mem_filter.mp hv).2
          refine Finset.prod_congr rfl fun t _ => ?_
          have hadd : k.1 t + (v t - k.1 t) = v t := by have := h t; omega
          rw [hadd]
      rw [hinner]
      have hlin : ∀ t : Fin r,
          (∑ s ∈ Finset.range (d t + 1),
            (((k.1 t).choose (d t - s) * (k.1 t + s).choose (k.1 t) : ℕ) : ℚ) *
              ((j t).choose (k.1 t + s) : ℚ)) =
          ((j t).choose (k.1 t) : ℚ) * ((j t).choose (d t) : ℚ) := fun t => by
        have hnat := choose_mul_choose_eq_sum (j t) (k.1 t) (d t)
        have hq : (((j t).choose (k.1 t) * (j t).choose (d t) : ℕ) : ℚ) =
            ((∑ s ∈ Finset.range (d t + 1),
              (k.1 t).choose (d t - s) * (k.1 t + s).choose (k.1 t) * (j t).choose (k.1 t + s) : ℕ) : ℚ) := by
          exact_mod_cast hnat
        push_cast at hq
        rw [hq]
        refine Finset.sum_congr rfl fun s _ => by push_cast; ring
      calc (∏ t : Fin r, (u t) ^ (d t)) *
              (∏ t : Fin r, ∑ s ∈ Finset.range (d t + 1),
                (((k.1 t).choose (d t - s) * (k.1 t + s).choose (k.1 t) : ℕ) : ℚ) *
                  ((j t).choose (k.1 t + s) : ℚ))
          = (∏ t : Fin r, (u t) ^ (d t)) *
              (∏ t : Fin r, ((j t).choose (k.1 t) : ℚ) * ((j t).choose (d t) : ℚ)) := by
            congr 1; exact Finset.prod_congr rfl fun t _ => hlin t
        _ = (∏ t : Fin r, ((j t).choose (k.1 t) : ℚ)) *
              ((∏ t : Fin r, ((j t).choose (d t) : ℚ)) * (∏ t : Fin r, (u t) ^ (d t))) := by
            rw [Finset.prod_mul_distrib]; ring
    have hN_val : N (Sum.inr k) col =
        (∏ t : Fin r, ((j t).choose (k.1 t) : ℚ)) *
          ((α ^ (i j) - 1) * (∏ t : Fin r, (β t) ^ (j t)) +
           ((∏ t : Fin r, (1 + u t) ^ (j t)) -
            ∑ d ∈ simplexR r m, (∏ t : Fin r, ((j t).choose (d t) : ℚ)) * (∏ t : Fin r, (u t) ^ (d t)))) := by
      have h1 : N (Sum.inr k) col = M (Sum.inr k) col -
          ∑ v : {v // v ∈ simplexR r D₀}, coeff k.1 v.1 * (∏ t : Fin r, ((j t).choose (v.1 t) : ℚ)) := by
        change (U * M) (Sum.inr k) col = _
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp [U, Cblk, M, rectShearedRMatrix, Matrix.fromBlocks, Matrix.one_apply, sub_eq_add_neg, add_comm, j]
      rw [h1, hsum_top]
      dsimp only [M, rectShearedRMatrix, j]
      have hprod_eq : ∏ t : Fin r, (β t) ^ (T col t) = ∏ t : Fin r, (1 + u t) ^ (T col t) :=
        Finset.prod_congr rfl fun t _ => by rw [hβ_eq t]
      rw [← hprod_eq]; ring
    rw [hN_val]
    have hc_prod : QValGe p 0 (∏ t : Fin r, ((j t).choose (k.1 t) : ℚ)) := by
      have h0 := QValGe_finset_prod hp Finset.univ (fun _ => 0) (fun t => ((j t).choose (k.1 t) : ℚ))
        (fun t _ => QValGe_nat p hp ((j t).choose (k.1 t)))
      simpa using h0
    have hαi : QValGe p m (α ^ (i j) - 1) := QValGe_zpow_sub_one hp hαne0 hα0 hαinv0 hαm (i j)
    have hβj : QValGe p 0 (∏ t : Fin r, (β t) ^ (j t)) := by
      have h0 := QValGe_finset_prod hp Finset.univ (fun _ => 0) (fun t => (β t) ^ (j t))
        (fun t _ => by simpa using QValGe_pow hp (hβ_0 t) (j t))
      simpa using h0
    have hterm1 : QValGe p m ((α ^ (i j) - 1) * (∏ t : Fin r, (β t) ^ (j t))) := by
      simpa using QValGe_mul hp hαi hβj
    have hterm2 : QValGe p m ((∏ t : Fin r, (1 + u t) ^ (j t)) -
        ∑ d ∈ simplexR r m, (∏ t : Fin r, ((j t).choose (d t) : ℚ)) * (∏ t : Fin r, (u t) ^ (d t))) :=
      QValGe_r_var_binom_tail hp hβ j
    simpa [zero_add] using QValGe_mul hp hc_prod (QValGe_add hp hterm1 hterm2)
  rw [hdet_eq, Matrix.det_apply]
  refine QValGe_sum hp Finset.univ _ fun σ _ => ?_
  have hprod_reindex : (∏ i : RowR r D₀ D₁, N (σ i) i) = ∏ row : RowR r D₀ D₁, N row (σ.symm row) :=
    Equiv.prod_comp σ.symm (fun i => N (σ i) i) |>.symm.trans (Finset.prod_congr rfl fun row _ => by simp)
  rw [hprod_reindex]
  have hprod_val : QValGe p ((simplexR r D₁).card * m) (∏ row : RowR r D₀ D₁, N row (σ.symm row)) := by
    rw [Fintype.prod_sum_type]
    have htop_prod : QValGe p 0 (∏ row : {k // k ∈ simplexR r D₀}, N (Sum.inl row) (σ.symm (Sum.inl row))) := by
      have h0 := QValGe_finset_prod hp Finset.univ (fun _ => 0)
        (fun row => N (Sum.inl row) (σ.symm (Sum.inl row)))
        (fun row _ => hN_top row (σ.symm (Sum.inl row)))
      simpa using h0
    have hbot_prod : QValGe p ((simplexR r D₁).card * m)
        (∏ row : {k // k ∈ simplexR r D₁}, N (Sum.inr row) (σ.symm (Sum.inr row))) := by
      have h1 := QValGe_finset_prod hp Finset.univ (fun _ => m)
        (fun row => N (Sum.inr row) (σ.symm (Sum.inr row)))
        (fun row _ => hN_bot row (σ.symm (Sum.inr row)))
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] using h1
    simpa [zero_add] using QValGe_mul hp htop_prod hbot_prod
  have hsign : QValGe p 0 ((Equiv.Perm.sign σ : ℤ) : ℚ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · simpa using QValGe_nat p hp 1
    · simpa using QValGe_neg (QValGe_nat p hp 1)
  have hterm := QValGe_mul hp hsign hprod_val
  rw [zero_add] at hterm
  simpa only [Units.smul_def, zsmul_eq_mul] using hterm

/-! ## Section 2: 이진 반감 보조정리(`dyadic_halving_r_tuple`) 및 일반 차원 $r$ 비공명 다중-소수 비둘기집 -/

/-- 보조: 이진 반감 1단계 — `|S| > (2 * ratio) * M`이면 `|S'| > M`, `S' ⊆ S`, 그리고
한쪽 끝점 `p ∈ S`와 부호 `side ∈ {1, -1}`가 존재하여 모든 `x, y ∈ S'`에 대해
`side = 1 → x < p ∧ ratio * |y - x| ≤ p - x`이고 `side = -1 → p < x ∧ ratio * |y - x| ≤ x - p`! -/
private lemma dyadic_halving_step {ratio M : ℕ} (hratio : 2 ≤ ratio) (hM : 1 ≤ M)
    {S : Finset ℕ} (hS : 2 * ratio * M < S.card) :
    ∃ (S' : Finset ℕ) (p : ℕ) (side : ℤ),
      S' ⊆ S ∧ M < S'.card ∧ p ∈ S ∧ (side = 1 ∨ side = -1) ∧
      (∀ x ∈ S', side = 1 → x < p) ∧
      (∀ x ∈ S', side = -1 → p < x) ∧
      (∀ x ∈ S', ∀ y ∈ S',
        ratio * (if y ≤ x then x - y else y - x) ≤ (if side = 1 then p - x else x - p)) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  set lo : ℕ := S.min' hS_ne
  set hi : ℕ := S.max' hS_ne
  have hlo_mem : lo ∈ S := Finset.min'_mem S hS_ne
  have hhi_mem : hi ∈ S := Finset.max'_mem S hS_ne
  have hlo_le : ∀ x ∈ S, lo ≤ x := fun x hx => Finset.min'_le S x hx
  have hle_hi : ∀ x ∈ S, x ≤ hi := fun x hx => Finset.le_max' S x hx
  have hlo_lt_hi : lo < hi := by
    by_contra hge
    have heq : lo = hi := le_antisymm (hlo_le hi hhi_mem) (by omega)
    have hsub : S ⊆ {lo} := fun x hx => Finset.mem_singleton.mpr (by have := hlo_le x hx; have := hle_hi x hx; omega)
    have hcard1 : S.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
    have hgt1 : 1 < S.card := by nlinarith only [hS, hratio, hM]
    omega
  set Δ : ℕ := hi - lo
  have hΔ_pos : 1 ≤ Δ := by omega
  let buck : ℕ → Fin (2 * ratio) := fun x =>
    if hx : x ∈ S then
      ⟨(2 * ratio * (x - lo)) / (Δ + 1), by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have h1 : x - lo < Δ + 1 := by have := hlo_le x hx; have := hle_hi x hx; omega
        have h2 := Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < 2 * ratio)
        nlinarith only [h2]⟩
    else ⟨0, by omega⟩
  have hcard_gt : (Finset.univ : Finset (Fin (2 * ratio))).card * M < S.card := by
    simpa [Fintype.card_fin] using hS
  obtain ⟨jstar, _, hj_big⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := buck) (fun _ _ => Finset.mem_univ _) hcard_gt
  set S' : Finset ℕ := S.filter (fun x => buck x = jstar)
  have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
  have hS'_card : M < S'.card := hj_big
  have hdiv_eq : ∀ x ∈ S', (2 * ratio * (x - lo)) / (Δ + 1) = jstar.1 := fun x hx => by
    have hxS : x ∈ S := hS'_sub hx
    have hbeq : buck x = jstar := (Finset.mem_filter.mp hx).2
    dsimp only [buck] at hbeq
    rw [dif_pos hxS] at hbeq
    exact congrArg Fin.val hbeq
  have hdiam : ∀ x ∈ S', ∀ y ∈ S', 2 * ratio * (if y ≤ x then x - y else y - x) ≤ Δ := fun x hx y hy => by
    have hdx := hdiv_eq x hx
    have hdy := hdiv_eq y hy
    have hx_lo : jstar.1 * (Δ + 1) ≤ 2 * ratio * (x - lo) := by
      have := Nat.div_mul_le_self (2 * ratio * (x - lo)) (Δ + 1); rw [hdx] at this; exact this
    have hx_hi : 2 * ratio * (x - lo) < (jstar.1 + 1) * (Δ + 1) := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < Δ + 1)).mp (by rw [hdx]; omega : (2 * ratio * (x - lo)) / (Δ + 1) < jstar.1 + 1)
      exact this
    have hy_lo : jstar.1 * (Δ + 1) ≤ 2 * ratio * (y - lo) := by
      have := Nat.div_mul_le_self (2 * ratio * (y - lo)) (Δ + 1); rw [hdy] at this; exact this
    have hy_hi : 2 * ratio * (y - lo) < (jstar.1 + 1) * (Δ + 1) := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < Δ + 1)).mp (by rw [hdy]; omega : (2 * ratio * (y - lo)) / (Δ + 1) < jstar.1 + 1)
      exact this
    have hxl := hlo_le x (hS'_sub hx)
    have hyl := hlo_le y (hS'_sub hy)
    split_ifs with hyx
    · have hsub : 2 * ratio * (x - y) = 2 * ratio * (x - lo) - 2 * ratio * (y - lo) := by
        have hyle : 2 * ratio * (y - lo) ≤ 2 * ratio * (x - lo) :=
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hyx lo)
        zify [hxl, hyl, hyx, hyle]; ring
      have h1 : 2 * ratio * (x - lo) - 2 * ratio * (y - lo) < Δ + 1 := by
        have hmul : (jstar.val + 1) * (Δ + 1) = jstar.val * (Δ + 1) + (Δ + 1) := by ring
        omega
      omega
    · have hxy : x ≤ y := by omega
      have hsub : 2 * ratio * (y - x) = 2 * ratio * (y - lo) - 2 * ratio * (x - lo) := by
        have hxle : 2 * ratio * (x - lo) ≤ 2 * ratio * (y - lo) :=
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hxy lo)
        zify [hxl, hyl, hxy, hxle]; ring
      have h1 : 2 * ratio * (y - lo) - 2 * ratio * (x - lo) < Δ + 1 := by
        have hmul : (jstar.val + 1) * (Δ + 1) = jstar.val * (Δ + 1) + (Δ + 1) := by ring
        omega
      omega
  by_cases hjlt : jstar.val < ratio
  · -- Pick `p = hi`, `side = 1`!
    refine ⟨S', hi, 1, hS'_sub, hS'_card, hhi_mem, Or.inl rfl, ?_, fun _ _ h => by omega, ?_⟩
    · intro x hx _
      have hdx := hdiv_eq x hx
      have hx_hi : 2 * ratio * (x - lo) < ratio * (Δ + 1) := by
        have h1 : (2 * ratio * (x - lo)) / (Δ + 1) < ratio := by rw [hdx]; exact hjlt
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < Δ + 1)).mp h1
      have h2x : 2 * (x - lo) ≤ Δ := by
        by_contra hgt; push Not at hgt
        have : ratio * (Δ + 1) ≤ 2 * ratio * (x - lo) := by nlinarith only [hgt, hratio]
        omega
      have := hlo_le x (hS'_sub hx); omega
    · intro x hx y hy
      simp only [↓reduceIte]
      have hdx := hdiv_eq x hx
      have hx_hi : 2 * ratio * (x - lo) < ratio * (Δ + 1) := by
        have h1 : (2 * ratio * (x - lo)) / (Δ + 1) < ratio := by rw [hdx]; exact hjlt
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < Δ + 1)).mp h1
      have h2x : 2 * (x - lo) ≤ Δ := by
        by_contra hgt; push Not at hgt
        have : ratio * (Δ + 1) ≤ 2 * ratio * (x - lo) := by nlinarith only [hgt, hratio]
        omega
      have hpx : Δ ≤ 2 * (hi - x) := by have := hlo_le x (hS'_sub hx); have := hle_hi x (hS'_sub hx); omega
      have hd := hdiam x hx y hy
      have hle2 : 2 * (ratio * (if y ≤ x then x - y else y - x)) ≤ 2 * (hi - x) := by
        calc 2 * (ratio * (if y ≤ x then x - y else y - x))
            = 2 * ratio * (if y ≤ x then x - y else y - x) := by ring
          _ ≤ Δ := hd
          _ ≤ 2 * (hi - x) := hpx
      omega
  · -- Pick `p = lo`, `side = -1`!
    refine ⟨S', lo, -1, hS'_sub, hS'_card, hlo_mem, Or.inr rfl, fun _ _ h => by omega, ?_, ?_⟩
    · intro x hx _
      have hdx := hdiv_eq x hx
      have hx_lo : ratio * (Δ + 1) ≤ 2 * ratio * (x - lo) := by
        have h1 : ratio ≤ (2 * ratio * (x - lo)) / (Δ + 1) := by rw [hdx]; omega
        exact (Nat.le_div_iff_mul_le (by omega : 0 < Δ + 1)).mp h1
      have h2x : Δ + 1 ≤ 2 * (x - lo) := by
        by_contra hlt; push Not at hlt
        have : 2 * ratio * (x - lo) < ratio * (Δ + 1) := by nlinarith only [hlt, hratio]
        omega
      have := hlo_le x (hS'_sub hx); omega
    · intro x hx y hy
      have hne1 : (-1 : ℤ) ≠ 1 := by norm_num
      simp only [hne1, ↓reduceIte]
      have hdx := hdiv_eq x hx
      have hx_lo : ratio * (Δ + 1) ≤ 2 * ratio * (x - lo) := by
        have h1 : ratio ≤ (2 * ratio * (x - lo)) / (Δ + 1) := by rw [hdx]; omega
        exact (Nat.le_div_iff_mul_le (by omega : 0 < Δ + 1)).mp h1
      have h2x : Δ ≤ 2 * (x - lo) := by
        by_contra hlt; push Not at hlt
        have : 2 * ratio * (x - lo) < ratio * (Δ + 1) := by nlinarith only [hlt, hratio]
        omega
      have hd := hdiam x hx y hy
      have hle2 : 2 * (ratio * (if y ≤ x then x - y else y - x)) ≤ 2 * (x - lo) := by
        calc 2 * (ratio * (if y ≤ x then x - y else y - x))
            = 2 * ratio * (if y ≤ x then x - y else y - x) := by ring
          _ ≤ Δ := hd
          _ ≤ 2 * (x - lo) := h2x
      omega

/-- 보조: 이진 반감 `K`단계 반복. -/
private lemma dyadic_halving_iter {ratio : ℕ} (hratio : 2 ≤ ratio) :
    ∀ (K : ℕ) (S : Finset ℕ), (2 * ratio) ^ K < S.card →
      ∃ (a : ℕ) (pts : Fin K → ℕ) (sides : Fin K → ℤ),
        a ∈ S ∧
        (∀ i : Fin K, pts i ∈ S) ∧
        (∀ i : Fin K, sides i = 1 ∨ sides i = -1) ∧
        (∀ i : Fin K, sides i = 1 → a < pts i) ∧
        (∀ i : Fin K, sides i = -1 → pts i < a) ∧
        (∀ i j : Fin K, i < j →
          ratio * (if sides j = 1 then pts j - a else a - pts j) ≤
            (if sides i = 1 then pts i - a else a - pts i)) := by
  intro K
  induction K with
  | zero =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by simp at hS; omega)
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, Fin.elim0, Fin.elim0, ha, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ K ih =>
    intro S hS
    have hpow_pos : 1 ≤ (2 * ratio) ^ K := Nat.one_le_pow K (2 * ratio) (by omega)
    have hstep_gt : 2 * ratio * (2 * ratio) ^ K < S.card := by
      simpa [pow_succ, Nat.mul_comm] using hS
    obtain ⟨S', p0, s0, hS'_sub, hS'_card, hp0_mem, hs0, hlt1, hltm1, hgap⟩ :=
      dyadic_halving_step hratio hpow_pos hstep_gt
    obtain ⟨a, pts', sides', ha_S', hpts'_S', hsides', hlt1', hltm1', hratio'⟩ := ih S' hS'_card
    refine ⟨a, Fin.cons p0 pts', Fin.cons s0 sides', hS'_sub ha_S', ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ ?_ i
      · exact hp0_mem
      · intro j; exact hS'_sub (hpts'_S' j)
    · intro i; refine Fin.cases hs0 hsides' i
    · intro i; refine Fin.cases (fun h => hlt1 a ha_S' h) (fun j h => hlt1' j h) i
    · intro i; refine Fin.cases (fun h => hltm1 a ha_S' h) (fun j h => hltm1' j h) i
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro h0; exact absurd h0 (lt_irrefl _)
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          have h1 := hgap a ha_S' (pts' j') (hpts'_S' j')
          rcases hsides' j' with hj1 | hjm1
          · have halt : a < pts' j' := hlt1' j' hj1
            have hnotle : ¬ pts' j' ≤ a := by omega
            simp only [hj1, ↓reduceIte]
            simpa only [hnotle, ↓reduceIte] using h1
          · have halt : pts' j' < a := hltm1' j' hjm1
            have hle : pts' j' ≤ a := by omega
            have hne1 : (-1 : ℤ) ≠ 1 := by norm_num
            simp only [hjm1, hne1, ↓reduceIte]
            simpa only [hle, ↓reduceIte] using h1
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro h0; exact absurd h0 (Fin.not_lt_zero _)
        · intro hij'
          simp only [Fin.cons_succ]
          exact hratio' i' j' (Fin.succ_lt_succ_iff.mp hij')

/-- **핵심 정리 59.2 (`dyadic_halving_r_tuple` — 이진 반감 기하 $r$-튜플 추출 정리)**:
`r ≥ 1`, `ratio ≥ 2`이고 `|S| > (2 * ratio)^(2 * r)`이면,
기준점 `a ∈ S`, 부호 `s_flip ∈ {1, -1}`, 그리고 같은 방향의 $r$개 점 `b : Fin r → ℕ`이 존재하여
`ratio * |b t - a| ≤ |b (t + 1) - a|`를 모든 `t`에 대해 만족한다! -/
theorem dyadic_halving_r_tuple {r ratio : ℕ} (hr : 1 ≤ r) (hratio : 2 ≤ ratio)
    {S : Finset ℕ} (hS : (2 * ratio) ^ (2 * r) < S.card) :
    ∃ (a : ℕ) (s_flip : ℤ) (b : Fin r → ℕ),
      a ∈ S ∧
      (s_flip = 1 ∨ s_flip = -1) ∧
      (∀ t : Fin r, b t ∈ S) ∧
      (∀ t : Fin r, s_flip = 1 → a < b t) ∧
      (∀ t : Fin r, s_flip = -1 → b t < a) ∧
      (∀ t : Fin r, (ht : t.1 + 1 < r) →
        ratio * (if s_flip = 1 then b t - a else a - b t) ≤
          (if s_flip = 1 then b ⟨t.1 + 1, ht⟩ - a else a - b ⟨t.1 + 1, ht⟩)) := by
  obtain ⟨a, pts, sides, ha_S, hpts_S, hsides, hlt1, hltm1, hratio_dec⟩ :=
    dyadic_halving_iter hratio (2 * r) S hS
  set Ipos : Finset (Fin (2 * r)) := Finset.univ.filter (fun i => sides i = 1)
  set Ineg : Finset (Fin (2 * r)) := Finset.univ.filter (fun i => sides i = -1)
  have hsum_card : Ipos.card + Ineg.card = 2 * r := by
    have hdisj : Disjoint Ipos Ineg := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : Ipos ∪ Ineg = Finset.univ := by
      ext i; simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hsides i
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hmaj : ∃ (s_flip : ℤ) (I : Finset (Fin (2 * r))),
      (s_flip = 1 ∨ s_flip = -1) ∧ r ≤ I.card ∧ (∀ i ∈ I, sides i = s_flip) := by
    by_cases h : r ≤ Ipos.card
    · exact ⟨1, Ipos, Or.inl rfl, h, fun i hi => (Finset.mem_filter.mp hi).2⟩
    · exact ⟨-1, Ineg, Or.inr rfl, by omega, fun i hi => (Finset.mem_filter.mp hi).2⟩
  obtain ⟨s_flip, I, hs_flip, hI_card, hI_side⟩ := hmaj
  let emb : Fin I.card ↪o Fin (2 * r) := I.orderEmbOfFin rfl
  -- Reverse order so distance from `a` GROWS by `ratio` at each step!
  let idx : Fin r → Fin (2 * r) := fun t => emb ⟨r - 1 - t.1, by omega⟩
  have hidx_mem : ∀ t : Fin r, idx t ∈ I := fun t => Finset.orderEmbOfFin_mem I rfl _
  refine ⟨a, s_flip, fun t => pts (idx t), ha_S, hs_flip,
    fun t => hpts_S (idx t),
    fun t h1 => hlt1 (idx t) (by rw [hI_side _ (hidx_mem t), h1]),
    fun t hm1 => hltm1 (idx t) (by rw [hI_side _ (hidx_mem t), hm1]), ?_⟩
  intro t ht
  have hlt_idx : idx ⟨t.1 + 1, ht⟩ < idx t := by
    dsimp only [idx]
    exact emb.strictMono (by show r - 1 - (t.1 + 1) < r - 1 - t.1; omega)
  have h1 := hratio_dec (idx ⟨t.1 + 1, ht⟩) (idx t) hlt_idx
  rw [hI_side _ (hidx_mem t), hI_side _ (hidx_mem ⟨t.1 + 1, ht⟩)] at h1
  exact h1

/-- **핵심 정리 59.3 (`exists_multi_prime_r_tuple` — 일반 차원 $r$ 비공명 다중-소수 $r$-튜플 비둘기집)**:
임의의 $r \ge 1$, `ratio ≥ 2`에 대해, 공통 분모 $d_0 \in [Q/2, Q]$와 부호 반전 $s_{\text{flip}} \in \{1, -1\}$,
그리고 $r$개의 벡터 $v : \text{Fin } r \to \text{Fin } s \to \mathbb{Z}$와 분자 $d : \text{Fin } r \to \mathbb{N}$를
구성하여 모든 $t : \text{Fin } r$에 대해:
1. $C_0 \le v_0(0)$, $\text{ratio} \cdot v_t(0) \le v_{t+1}(0)$, $v_t(0) < U_{\text{cnt}} \cdot C_0$,
2. $|v_t(k) - (v_t(0)/e(0)) e(k)| \le 1/B$,
3. $\beta_t := (\prod_k q_k^{(s_{\text{flip}} \sigma_k) v_t(k)}) d_t / d_0$가
   $\beta_t \ne 0, 1$, `QValGe p 0`, `QValGe p 1 (β_t - 1)`을 동시에 만족한다! -/
theorem exists_multi_prime_r_tuple
    {r p s U_cnt C₀ ratio B Q : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    (hp : p.Prime)
    (hq_prime : ∀ k, (q k).Prime)
    (hq_inj : Function.Injective q)
    (hq_ne_p : ∀ k, q k ≠ p)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (he_pos : ∀ k, 1 ≤ e k)
    (hC0_pos : 1 ≤ C₀) (hratio_ge2 : 2 ≤ ratio) (hB_pos : 1 ≤ B)
    (hQ_ge2 : 2 ≤ Q) (hQ_lt_p : Q < p)
    (hpigeon : (2 * ratio) ^ (2 * r) * ((p - 1) * B ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2)) :
    ∃ (s_flip : ℤ) (v : Fin r → Fin s → ℤ) (d₀ : ℕ) (d : Fin r → ℕ),
      (s_flip = 1 ∨ s_flip = -1) ∧
      Q / 2 ≤ d₀ ∧ d₀ ≤ Q ∧
      (∀ t : Fin r, Q / 2 ≤ d t ∧ d t ≤ Q) ∧
      (C₀ : ℤ) ≤ v ⟨0, hr⟩ ⟨0, hs⟩ ∧
      (∀ t : Fin r, (ht : t.1 + 1 < r) → (ratio : ℤ) * v t ⟨0, hs⟩ ≤ v ⟨t.1 + 1, ht⟩ ⟨0, hs⟩) ∧
      (∀ t : Fin r, v t ⟨0, hs⟩ < ((U_cnt * C₀ : ℕ) : ℤ)) ∧
      (∀ (t : Fin r) (k : Fin s),
        |(v t k : ℝ) - ((v t ⟨0, hs⟩ : ℝ) / (e ⟨0, hs⟩ : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ)) ∧
      (∀ t : Fin r,
        let β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ ((s_flip * σ k) * v t k)) * (d t : ℚ) / (d₀ : ℚ)
        β ≠ 0 ∧ β ≠ 1 ∧ QValGe p 0 β ∧ QValGe p 0 β⁻¹ ∧ QValGe p 1 (β - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  set k0 : Fin s := ⟨0, hs⟩
  set e0 : ℕ := e k0
  have he0_pos : 0 < e0 := he_pos k0
  let u_fn : ℕ → Fin s → ℕ := fun u0 k => (u0 * e k) / e0
  have hu_fn_0 : ∀ u0 : ℕ, u_fn u0 k0 = u0 := fun u0 => Nat.mul_div_cancel u0 he0_pos
  set D_set : Finset ℕ := (Finset.Icc (Q / 2) Q).filter (fun d => ¬ q k0 ∣ d)
  set Dom : Finset (ℕ × ℕ) := Finset.range U_cnt ×ˢ D_set
  have hD_card : (Q - Q / 2 + 1) / 2 ≤ D_set.card :=
    card_filter_not_dvd_Icc_ge (hq_prime k0).two_le (Nat.div_le_self Q 2)
  have hq_unit : ∀ k : Fin s, IsUnit (q k : ZMod p) := fun k => by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_primes (hq_prime k) hp).mpr (hq_ne_p k)
  have hd_unit : ∀ d ∈ D_set, IsUnit (d : ZMod p) := fun d hd => by
    have hdIcc := (Finset.mem_filter.mp hd).1
    have hd_lo : 1 ≤ d := by have := (Finset.mem_Icc.mp hdIcc).1; omega
    have hd_lt : d < p := lt_of_le_of_lt (Finset.mem_Icc.mp hdIcc).2 hQ_lt_p
    rw [ZMod.isUnit_iff_coprime]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_lo hd_lt)).symm
  let resMap : ℕ × ℕ → ZMod p := fun x =>
    (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (x.1 * C₀) k : ℤ))) * (x.2 : ZMod p)
  have hres_ne0 : ∀ x ∈ Dom, resMap x ≠ 0 := fun x hx => by
    rcases Finset.mem_product.mp hx with ⟨_, hd⟩
    refine mul_ne_zero ?_ (hd_unit x.2 hd).ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact zpow_ne_zero _ (hq_unit k).ne_zero
  let resUnit : (x : ℕ × ℕ) → x ∈ Dom → (ZMod p)ˣ := fun x hx =>
    Units.mk0 (resMap x) (hres_ne0 x hx)
  let buckMap : ℕ → (Fin (s - 1) → Fin B) := fun t j =>
    ⟨(B * (((t * C₀) * e ⟨j.1 + 1, by omega⟩) % e0)) / e0, by
      have hmod : ((t * C₀) * e ⟨j.1 + 1, by omega⟩) % e0 < e0 := Nat.mod_lt _ he0_pos
      exact (Nat.div_lt_iff_lt_mul he0_pos).mpr (by
        calc B * (((t * C₀) * e ⟨j.1 + 1, by omega⟩) % e0)
            < B * e0 := Nat.mul_lt_mul_of_pos_left hmod hB_pos
          _ = e0 * B := by ring
          _ = B * e0 := by ring)⟩
  let f : ℕ × ℕ → (ZMod p)ˣ × (Fin (s - 1) → Fin B) := fun x =>
    if hx : x ∈ Dom then (resUnit x hx, buckMap x.1)
    else (1, fun _ => ⟨0, hB_pos⟩)
  set Cod : Finset ((ZMod p)ˣ × (Fin (s - 1) → Fin B)) := Finset.univ
  have hcod_card : Cod.card = (p - 1) * B ^ (s - 1) := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient,
        Nat.totient_prime hp, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hdom_gt : Cod.card * (2 * ratio) ^ (2 * r) < Dom.card := by
    rw [hcod_card, Finset.card_product, Finset.card_range, Nat.mul_comm]
    exact lt_of_lt_of_le hpigeon (Nat.mul_le_mul_left U_cnt hD_card)
  obtain ⟨y_fib, _, hy_big⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := f) (fun _ _ => Finset.mem_univ _) hdom_gt
  set F : Finset (ℕ × ℕ) := Dom.filter (fun x => f x = y_fib)
  have hF_card : (2 * ratio) ^ (2 * r) < F.card := hy_big
  have hF_sub : F ⊆ Dom := Finset.filter_subset _ _
  have hF_eq : ∀ x₁ ∈ F, ∀ x₂ ∈ F, resMap x₁ = resMap x₂ ∧ buckMap x₁.1 = buckMap x₂.1 := fun x₁ hx₁ x₂ hx₂ => by
    have h1 : f x₁ = f x₂ := (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
    have hd1 : x₁ ∈ Dom := hF_sub hx₁
    have hd2 : x₂ ∈ Dom := hF_sub hx₂
    dsimp only [f] at h1
    simp only [hd1, hd2, ↓reduceDIte] at h1
    rcases Prod.mk.inj h1 with ⟨hr', hb'⟩
    exact ⟨congrArg Units.val hr', hb'⟩
  have hfst_inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ hfst
    have hres := (hF_eq x₁ hx₁ x₂ hx₂).1
    rcases Finset.mem_product.mp (hF_sub hx₁) with ⟨_, hd1_mem⟩
    rcases Finset.mem_product.mp (hF_sub hx₂) with ⟨_, hd2_mem⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd1_mem).1 with ⟨_, hd1_hi⟩
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hd2_mem).1 with ⟨_, hd2_hi⟩
    dsimp only [resMap] at hres
    rw [hfst] at hres
    have hprod_unit : IsUnit (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (x₂.1 * C₀) k : ℤ))) :=
      isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_unit k).ne_zero)
    have hd_mod : (x₁.2 : ZMod p) = (x₂.2 : ZMod p) := hprod_unit.mul_left_cancel hres
    have hd_eq : x₁.2 = x₂.2 := by
      have h1 : x₁.2 % p = x₂.2 % p := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hd_mod
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hd1_hi hQ_lt_p),
          Nat.mod_eq_of_lt (lt_of_le_of_lt hd2_hi hQ_lt_p)] at h1
      exact h1
    exact Prod.ext hfst hd_eq
  set S_t : Finset ℕ := F.image Prod.fst
  have hSt_card : (2 * ratio) ^ (2 * r) < S_t.card := by
    rw [Finset.card_image_of_injOn hfst_inj]; exact hF_card
  obtain ⟨ta, s_flip, tb, hta_St, hs_flip, htb_St, hlt1, hltm1, hstep_ratio⟩ :=
    dyadic_halving_r_tuple hr hratio_ge2 hSt_card
  have hex_d : ∀ t ∈ S_t, ∃ d : ℕ, (t, d) ∈ F := fun t ht => by
    rcases Finset.mem_image.mp ht with ⟨⟨t', d⟩, hxF, ht'⟩
    dsimp only at ht'; subst ht'; exact ⟨d, hxF⟩
  obtain ⟨d₀, hda_F⟩ := hex_d ta hta_St
  choose d_fn hd_fn_F using fun t : Fin r => hex_d (tb t) (htb_St t)
  let v_fn : Fin r → Fin s → ℤ := fun t k =>
    s_flip * ((u_fn (tb t * C₀) k : ℤ) - (u_fn (ta * C₀) k : ℤ))
  have hda_dom : (ta, d₀) ∈ Dom := hF_sub hda_F
  have hd0_D : d₀ ∈ D_set := (Finset.mem_product.mp hda_dom).2
  have hd0_Icc : Q / 2 ≤ d₀ ∧ d₀ ≤ Q := Finset.mem_Icc.mp (Finset.mem_filter.mp hd0_D).1
  have hta_lt_U : ta < U_cnt := Finset.mem_range.mp (Finset.mem_product.mp hda_dom).1
  have htb_lt_U : ∀ t : Fin r, tb t < U_cnt := fun t =>
    Finset.mem_range.mp (Finset.mem_product.mp (hF_sub (hd_fn_F t))).1
  have hd_D : ∀ t : Fin r, d_fn t ∈ D_set := fun t =>
    (Finset.mem_product.mp (hF_sub (hd_fn_F t))).2
  have hd_Icc : ∀ t : Fin r, Q / 2 ≤ d_fn t ∧ d_fn t ≤ Q := fun t =>
    Finset.mem_Icc.mp (Finset.mem_filter.mp (hd_D t)).1
  have hv_k0_eq : ∀ t : Fin r,
      v_fn t k0 = ((if s_flip = 1 then tb t - ta else ta - tb t : ℕ) : ℤ) * (C₀ : ℤ) := fun t => by
    dsimp only [v_fn]
    rw [hu_fn_0, hu_fn_0]
    rcases hs_flip with hsf | hsf
    · have hlt := hlt1 t hsf
      simp only [hsf, ↓reduceIte, one_mul]
      push_cast; zify [hlt.le]; ring
    · have hlt := hltm1 t hsf
      have hne1 : (-1 : ℤ) ≠ 1 := by norm_num
      simp only [hsf, hne1, ↓reduceIte]
      push_cast; zify [hlt.le]; ring
  have hdist_pos : ∀ t : Fin r, 1 ≤ (if s_flip = 1 then tb t - ta else ta - tb t) := fun t => by
    rcases hs_flip with hsf | hsf
    · have := hlt1 t hsf; simp only [hsf, ↓reduceIte]; omega
    · have := hltm1 t hsf
      have hne1 : (-1 : ℤ) ≠ 1 := by norm_num
      simp only [hsf, hne1, ↓reduceIte]; omega
  have hC0_z : (1 : ℤ) ≤ (C₀ : ℤ) := by exact_mod_cast hC0_pos
  refine ⟨s_flip, v_fn, d₀, d_fn, hs_flip, hd0_Icc.1, hd0_Icc.2, hd_Icc, ?_, ?_, ?_, ?_, ?_⟩
  · -- `C₀ ≤ v 0 k0`
    rw [hv_k0_eq ⟨0, hr⟩]
    have h1 : (1 : ℤ) ≤ ((if s_flip = 1 then tb ⟨0, hr⟩ - ta else ta - tb ⟨0, hr⟩ : ℕ) : ℤ) := by
      exact_mod_cast hdist_pos ⟨0, hr⟩
    nlinarith only [h1, hC0_z]
  · -- `ratio * v t k0 ≤ v (t + 1) k0`
    intro t ht
    rw [hv_k0_eq t, hv_k0_eq ⟨t.val + 1, ht⟩]
    have h1 : ((ratio * (if s_flip = 1 then tb t - ta else ta - tb t) : ℕ) : ℤ) ≤
        ((if s_flip = 1 then tb ⟨t.val + 1, ht⟩ - ta else ta - tb ⟨t.val + 1, ht⟩ : ℕ) : ℤ) := by
      exact_mod_cast hstep_ratio t ht
    rw [Nat.cast_mul] at h1
    calc (ratio : ℤ) * (((if s_flip = 1 then tb t - ta else ta - tb t : ℕ) : ℤ) * (C₀ : ℤ))
        = ((ratio : ℤ) * ((if s_flip = 1 then tb t - ta else ta - tb t : ℕ) : ℤ)) * (C₀ : ℤ) := by ring
      _ ≤ ((if s_flip = 1 then tb ⟨t.val + 1, ht⟩ - ta else ta - tb ⟨t.val + 1, ht⟩ : ℕ) : ℤ) * (C₀ : ℤ) :=
          mul_le_mul_of_nonneg_right h1 (by omega)
  · -- `v t k0 < U_cnt * C₀`
    intro t
    rw [hv_k0_eq t]
    have hlt_u : (if s_flip = 1 then tb t - ta else ta - tb t) < U_cnt := by
      have := htb_lt_U t
      rcases hs_flip with hsf | hsf
      · simp only [hsf, ↓reduceIte]; omega
      · have hne1 : (-1 : ℤ) ≠ 1 := by norm_num
        simp only [hsf, hne1, ↓reduceIte]; omega
    have hlt_z : ((if s_flip = 1 then tb t - ta else ta - tb t : ℕ) : ℤ) < (U_cnt : ℤ) := by
      exact_mod_cast hlt_u
    rw [Nat.cast_mul]
    exact mul_lt_mul_of_pos_right hlt_z (by omega)
  · -- Bucket error `≤ 1 / B` for every `t, k`
    intro t k
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = k0 := Fin.ext hk0
      rw [hk_eq]
      have he0_r : (e0 : ℝ) ≠ 0 := by exact_mod_cast he0_pos.ne'
      have hsub0 : (v_fn t k0 : ℝ) - (v_fn t k0 : ℝ) / (e0 : ℝ) * (e0 : ℝ) = 0 := by
        field_simp [he0_r]; ring
      rw [hsub0, abs_zero]
      exact div_nonneg zero_le_one (Nat.cast_nonneg B)
    · have hbuck_eq : buckMap (tb t) = buckMap ta := (hF_eq (tb t, d_fn t) (hd_fn_F t) (ta, d₀) hda_F).2
      set j : Fin (s - 1) := ⟨k.1 - 1, by omega⟩
      have hjk : (⟨j.1 + 1, by omega⟩ : Fin s) = k := Fin.ext (by dsimp only [j]; omega)
      have hbj : (B * (((tb t * C₀) * e k) % e0)) / e0 = (B * (((ta * C₀) * e k) % e0)) / e0 := by
        have h1 := congrArg Fin.val (congrFun hbuck_eq j)
        dsimp only [buckMap] at h1
        rwa [hjk] at h1
      set m1 := ((tb t * C₀) * e k) % e0
      set m0 := ((ta * C₀) * e k) % e0
      have hm_diff : |(m1 : ℝ) - (m0 : ℝ)| ≤ (e0 : ℝ) / (B : ℝ) := by
        set r_b := (B * m1) / e0
        have hr1_lo : r_b * e0 ≤ B * m1 := by
          dsimp only [r_b]; rw [Nat.mul_comm]; exact Nat.mul_div_le (B * m1) e0
        have hr1_hi : B * m1 < (r_b + 1) * e0 := by
          dsimp only [r_b]
          have := (Nat.div_lt_iff_lt_mul he0_pos).mp (Nat.lt_succ_self ((B * m1) / e0))
          nlinarith only [this]
        have hr0_lo : r_b * e0 ≤ B * m0 := by
          have : r_b = (B * m0) / e0 := hbj
          rw [this, Nat.mul_comm]; exact Nat.mul_div_le (B * m0) e0
        have hr0_hi : B * m0 < (r_b + 1) * e0 := by
          have : r_b = (B * m0) / e0 := hbj
          rw [this]
          have := (Nat.div_lt_iff_lt_mul he0_pos).mp (Nat.lt_succ_self ((B * m0) / e0))
          nlinarith only [this]
        have hB_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
        rw [abs_le]
        have h1 : ((r_b * e0 : ℕ) : ℝ) ≤ ((B * m1 : ℕ) : ℝ) := by exact_mod_cast hr1_lo
        have h2 : ((B * m1 : ℕ) : ℝ) < (((r_b + 1) * e0 : ℕ) : ℝ) := by exact_mod_cast hr1_hi
        have h3 : ((r_b * e0 : ℕ) : ℝ) ≤ ((B * m0 : ℕ) : ℝ) := by exact_mod_cast hr0_lo
        have h4 : ((B * m0 : ℕ) : ℝ) < (((r_b + 1) * e0 : ℕ) : ℝ) := by exact_mod_cast hr0_hi
        push_cast at h1 h2 h3 h4
        constructor
        · have hsub : (m0 : ℝ) - (m1 : ℝ) ≤ (e0 : ℝ) / (B : ℝ) := by
            rw [le_div_iff₀ hB_r]; nlinarith only [h1, h4, hB_r]
          linarith only [hsub]
        · rw [le_div_iff₀ hB_r]; nlinarith only [h2, h3, hB_r]
      have hdiv1 : ((u_fn (tb t * C₀) k : ℝ)) = ((tb t * C₀ : ℕ) : ℝ) * (e k : ℝ) / (e0 : ℝ) - (m1 : ℝ) / (e0 : ℝ) := by
        have hnat := Nat.div_add_mod ((tb t * C₀) * e k) e0
        have hr' : ((e0 * u_fn (tb t * C₀) k + m1 : ℕ) : ℝ) = (((tb t * C₀) * e k : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hr'
        have he0_r : (e0 : ℝ) ≠ 0 := by exact_mod_cast he0_pos.ne'
        have hr'' : (u_fn (tb t * C₀) k : ℝ) * (e0 : ℝ) =
            ((tb t * C₀ : ℕ) : ℝ) * (e k : ℝ) - (m1 : ℝ) := by
          push_cast at hr' ⊢; linarith only [hr']
        rw [← sub_div, eq_div_iff he0_r]
        exact hr''
      have hdiv0 : ((u_fn (ta * C₀) k : ℝ)) = ((ta * C₀ : ℕ) : ℝ) * (e k : ℝ) / (e0 : ℝ) - (m0 : ℝ) / (e0 : ℝ) := by
        have hnat := Nat.div_add_mod ((ta * C₀) * e k) e0
        have hr' : ((e0 * u_fn (ta * C₀) k + m0 : ℕ) : ℝ) = (((ta * C₀) * e k : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hr'
        have he0_r : (e0 : ℝ) ≠ 0 := by exact_mod_cast he0_pos.ne'
        have hr'' : (u_fn (ta * C₀) k : ℝ) * (e0 : ℝ) =
            ((ta * C₀ : ℕ) : ℝ) * (e k : ℝ) - (m0 : ℝ) := by
          push_cast at hr' ⊢; linarith only [hr']
        rw [← sub_div, eq_div_iff he0_r]
        exact hr''
      have hvk0 : (v_fn t k0 : ℝ) = (s_flip : ℝ) * (((tb t * C₀ : ℕ) : ℝ) - ((ta * C₀ : ℕ) : ℝ)) := by
        dsimp only [v_fn]; rw [hu_fn_0, hu_fn_0]; push_cast; ring
      have hdiff_eq : (v_fn t k : ℝ) - (v_fn t k0 : ℝ) / (e0 : ℝ) * (e k : ℝ) =
          -(s_flip : ℝ) * ((m1 : ℝ) - (m0 : ℝ)) / (e0 : ℝ) := by
        have hvk : (v_fn t k : ℝ) = (s_flip : ℝ) * ((u_fn (tb t * C₀) k : ℝ) - (u_fn (ta * C₀) k : ℝ)) := by
          dsimp only [v_fn]; push_cast; ring
        rw [hvk, hvk0, hdiv1, hdiv0]
        have he0_r : (e0 : ℝ) ≠ 0 := by exact_mod_cast he0_pos.ne'
        field_simp [he0_r]; ring
      rw [hdiff_eq, abs_div, abs_mul, abs_neg]
      have hsf_abs : |(s_flip : ℝ)| = 1 := by rcases hs_flip with h | h <;> rw [h] <;> norm_num
      have he0_rpos : (0 : ℝ) < (e0 : ℝ) := by exact_mod_cast he0_pos
      rw [hsf_abs, one_mul, abs_of_pos he0_rpos, div_le_iff₀ he0_rpos]
      calc |(m1 : ℝ) - (m0 : ℝ)| ≤ (e0 : ℝ) / (B : ℝ) := hm_diff
        _ = 1 / (B : ℝ) * (e0 : ℝ) := by ring
  · -- Properties of `β t` for every `t : Fin r`
    intro t
    dsimp only
    set β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ ((s_flip * σ k) * v_fn t k)) * (d_fn t : ℚ) / (d₀ : ℚ)
    have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_prime k).ne_zero
    have hd0_pos : 0 < d₀ := by have := hd0_Icc.1; omega
    have hdt_pos : 0 < d_fn t := by have := (hd_Icc t).1; omega
    have hd0_ne0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0_pos.ne'
    have hdt_ne0 : (d_fn t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdt_pos.ne'
    have hβ_ne0 : β ≠ 0 := by
      dsimp only [β]
      exact div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_ne0 k)) hdt_ne0) hd0_ne0
    let e_eff : Fin s → ℤ := fun k => (s_flip * σ k) * v_fn t k
    let numN : ℕ := (∏ k : Fin s, (q k) ^ (e_eff k).toNat) * d_fn t
    let denN : ℕ := (∏ k : Fin s, (q k) ^ (-e_eff k).toNat) * d₀
    have hdenN_pos : 0 < denN :=
      Nat.mul_pos (Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _) hd0_pos
    have hβ_eq_frac : β = (numN : ℚ) / (denN : ℚ) := by
      dsimp only [β, numN, denN]
      have hprod_rat : (∏ k : Fin s, (q k : ℚ) ^ (e_eff k)) =
          ((∏ k : Fin s, (q k) ^ (e_eff k).toNat : ℕ) : ℚ) /
          ((∏ k : Fin s, (q k) ^ (-e_eff k).toNat : ℕ) : ℚ) := by
        push_cast
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        by_cases hnn : 0 ≤ e_eff k
        · have h1 : (-e_eff k).toNat = 0 := Int.toNat_of_nonpos (by omega)
          rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hnn]
        · have h1 : (e_eff k).toNat = 0 := Int.toNat_of_nonpos (by omega)
          rw [h1, pow_zero, one_div, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← _root_.zpow_neg, neg_neg]
      change (∏ k : Fin s, (q k : ℚ) ^ (e_eff k)) * (d_fn t : ℚ) / (d₀ : ℚ) = _
      rw [hprod_rat]; push_cast; ring
    have hβ_ne1 : β ≠ 1 := by
      intro hβ1
      have hden_ne : (denN : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenN_pos.ne'
      have hnum_eq_den : numN = denN := by
        have hq_eq : (numN : ℚ) = (denN : ℚ) := by
          rw [hβ_eq_frac] at hβ1; exact (div_eq_one_iff_eq hden_ne).mp hβ1
        exact_mod_cast hq_eq
      have hv0_pos : 0 < v_fn t k0 := by
        rw [hv_k0_eq t]
        have h1 : (1 : ℤ) ≤ ((if s_flip = 1 then tb t - ta else ta - tb t : ℕ) : ℤ) := by
          exact_mod_cast hdist_pos t
        nlinarith only [h1, hC0_z]
      have hsf_ne : s_flip * σ k0 ≠ 0 := by
        rcases hs_flip with h1 | h1 <;> rcases hσ k0 with h2 | h2 <;> rw [h1, h2] <;> norm_num
      have heff_ne0 : e_eff k0 ≠ 0 := mul_ne_zero hsf_ne (by omega)
      have hq0_pr : (q k0).Prime := hq_prime k0
      have hnot_dvd_d0 : ¬ q k0 ∣ d₀ := (Finset.mem_filter.mp hd0_D).2
      have hnot_dvd_dt : ¬ q k0 ∣ d_fn t := (Finset.mem_filter.mp (hd_D t)).2
      have hprime_dvd_prod : ∀ {P : ℕ}, P.Prime → ∀ (T : Finset (Fin s)) (g : Fin s → ℕ),
          P ∣ ∏ k ∈ T, g k → ∃ k ∈ T, P ∣ g k := fun hP T g => by
        induction T using Finset.induction_on with
        | empty => intro h; simp at h; exact absurd h hP.ne_one
        | insert a s' ha ih =>
          intro h; rw [Finset.prod_insert ha] at h
          rcases hP.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s', h1⟩
          · obtain ⟨k, hk, hpk⟩ := ih h2; exact ⟨k, Finset.mem_insert_of_mem hk, hpk⟩
      have hnot_dvd_prod_of_zero : ∀ (ex : Fin s → ℕ), ex k0 = 0 →
          ¬ q k0 ∣ ∏ k : Fin s, (q k) ^ (ex k) := fun ex hex0 hdvd => by
        obtain ⟨k, _, hpk⟩ := hprime_dvd_prod hq0_pr Finset.univ _ hdvd
        have hpk' := hq0_pr.dvd_of_dvd_pow hpk
        have hk_eq : k = k0 := hq_inj ((Nat.prime_dvd_prime_iff_eq hq0_pr (hq_prime k)).mp hpk').symm
        subst hk_eq
        rw [hex0, pow_zero] at hpk
        exact hq0_pr.not_dvd_one hpk
      by_cases hpos : 0 < e_eff k0
      · have hdvd_num : q k0 ∣ numN := by
          refine dvd_mul_of_dvd_left ?_ _
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun k => (q k) ^ (e_eff k).toNat) (Finset.mem_univ k0))
          exact dvd_pow_self (q k0) (by omega)
        rw [hnum_eq_den] at hdvd_num
        rcases hq0_pr.dvd_mul.mp hdvd_num with hprod_d | hd0_d
        · exact hnot_dvd_prod_of_zero (fun k => (-e_eff k).toNat) (Int.toNat_of_nonpos (by omega)) hprod_d
        · exact hnot_dvd_d0 hd0_d
      · have hneg : 0 < -e_eff k0 := by omega
        have hdvd_den : q k0 ∣ denN := by
          refine dvd_mul_of_dvd_left ?_ _
          refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun k => (q k) ^ (-e_eff k).toNat) (Finset.mem_univ k0))
          exact dvd_pow_self (q k0) (by omega)
        rw [← hnum_eq_den] at hdvd_den
        rcases hq0_pr.dvd_mul.mp hdvd_den with hprod_d | hdt_d
        · exact hnot_dvd_prod_of_zero (fun k => (e_eff k).toNat) (Int.toNat_of_nonpos (by omega)) hprod_d
        · exact hnot_dvd_dt hdt_d
    have hq_qval : ∀ k : Fin s, ∀ z : ℤ, QValGe p 0 ((q k : ℚ) ^ z) := fun k z => by
      have hq0 := QValGe_nat p hp (q k)
      have hqinv : QValGe p 0 ((q k : ℚ)⁻¹) := by
        refine ⟨(1 : ℤ), (q k : ℕ), ?_, (hq_prime k).pos, ?_⟩
        · intro hdvd; exact hq_ne_p k ((Nat.prime_dvd_prime_iff_eq hp (hq_prime k)).mp hdvd).symm
        · simp only [pow_zero, one_mul, Int.cast_one, one_div]
      exact QValGe_zpow_zero hp hq0 hqinv z
    have hd_qinv : ∀ d' ∈ D_set, QValGe p 0 ((d' : ℚ)⁻¹) := fun d' hd' => by
      have hdIcc := (Finset.mem_filter.mp hd').1
      have hd_lo : 1 ≤ d' := by have := (Finset.mem_Icc.mp hdIcc).1; omega
      have hd_lt : d' < p := lt_of_le_of_lt (Finset.mem_Icc.mp hdIcc).2 hQ_lt_p
      refine ⟨1, d', Nat.not_dvd_of_pos_of_lt hd_lo hd_lt, by omega, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩
    have hβ_q0 : QValGe p 0 β := by
      dsimp only [β]
      rw [div_eq_mul_inv]
      have hprod0 : QValGe p 0 (∏ k : Fin s, (q k : ℚ) ^ ((s_flip * σ k) * v_fn t k)) := by
        simpa using QValGe_finset_prod hp Finset.univ (fun _ => 0)
          (fun k => (q k : ℚ) ^ ((s_flip * σ k) * v_fn t k)) (fun k _ => hq_qval k _)
      simpa using QValGe_mul hp (QValGe_mul hp hprod0 (QValGe_nat p hp (d_fn t))) (hd_qinv d₀ hd0_D)
    have hβinv_q0 : QValGe p 0 β⁻¹ := by
      dsimp only [β]
      rw [inv_div, div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib]
      have hprod0 : QValGe p 0 (∏ k : Fin s, ((q k : ℚ) ^ ((s_flip * σ k) * v_fn t k))⁻¹) := by
        have h1 : ∀ k : Fin s, ((q k : ℚ) ^ ((s_flip * σ k) * v_fn t k))⁻¹ =
            (q k : ℚ) ^ (-((s_flip * σ k) * v_fn t k)) := fun k => (_root_.zpow_neg _ _).symm
        simpa using QValGe_finset_prod hp Finset.univ (fun _ => 0)
          (fun k => ((q k : ℚ) ^ ((s_flip * σ k) * v_fn t k))⁻¹)
          (fun k _ => by rw [h1 k]; exact hq_qval k _)
      simpa using QValGe_mul hp (QValGe_nat p hp d₀) (QValGe_mul hp hprod0 (hd_qinv (d_fn t) (hd_D t)))
    have hβ_q1 : QValGe p 1 (β - 1) := by
      -- Prove `β - 1 = p * a / denN` with `¬ p ∣ denN` using `resMap (tb t, d_fn t) = resMap (ta, d₀)`!
      have hres_eq : resMap (tb t, d_fn t) = resMap (ta, d₀) :=
        (hF_eq (tb t, d_fn t) (hd_fn_F t) (ta, d₀) hda_F).1
      have hdenN_not_dvd : ¬ p ∣ denN := by
        intro hdvd
        rcases hp.dvd_mul.mp hdvd with hprod_d | hd0_d
        · have hprime_dvd_prod : ∀ (T : Finset (Fin s)),
              p ∣ ∏ k ∈ T, (q k) ^ (-e_eff k).toNat → ∃ k ∈ T, p ∣ (q k) ^ (-e_eff k).toNat := fun T => by
            induction T using Finset.induction_on with
            | empty => intro h; simp at h; exact absurd h hp.ne_one
            | insert a s' ha ih =>
              intro h; rw [Finset.prod_insert ha] at h
              rcases hp.dvd_mul.mp h with h1 | h2
              · exact ⟨a, Finset.mem_insert_self a s', h1⟩
              · obtain ⟨k, hk, hpk⟩ := ih h2; exact ⟨k, Finset.mem_insert_of_mem hk, hpk⟩
          obtain ⟨k, _, hpk⟩ := hprime_dvd_prod Finset.univ hprod_d
          exact hq_ne_p k ((Nat.prime_dvd_prime_iff_eq hp (hq_prime k)).mp (hp.dvd_of_dvd_pow hpk)).symm
        · exact Nat.not_dvd_of_pos_of_lt hd0_pos (lt_of_le_of_lt hd0_Icc.2 hQ_lt_p) hd0_d
      have hmod_eq : (numN : ZMod p) = (denN : ZMod p) := by
        have hprod_zmod :
            (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (e_eff k)) * (d_fn t : ZMod p) = (d₀ : ZMod p) := by
          dsimp only [e_eff, v_fn]
          have hsf2 : ∀ k : Fin s, (s_flip * σ k) * (s_flip * ((u_fn (tb t * C₀) k : ℤ) - (u_fn (ta * C₀) k : ℤ))) =
              σ k * (u_fn (tb t * C₀) k : ℤ) - σ k * (u_fn (ta * C₀) k : ℤ) := fun k => by
            rcases hs_flip with h | h <;> rw [h] <;> ring
          have hstep : ∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^
                ((s_flip * σ k) * (s_flip * ((u_fn (tb t * C₀) k : ℤ) - (u_fn (ta * C₀) k : ℤ)))) =
              (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (tb t * C₀) k : ℤ))) *
              (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (ta * C₀) k : ℤ)))⁻¹ := by
            rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => ?_
            have hne_u : ((hq_unit k).unit : ZMod p) ≠ 0 := by rw [(hq_unit k).unit_spec]; exact (hq_unit k).ne_zero
            rw [hsf2 k, zpow_sub₀ hne_u, div_eq_mul_inv]
          rw [hstep]
          have hres' : (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (tb t * C₀) k : ℤ))) *
                (d_fn t : ZMod p) =
              (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (ta * C₀) k : ℤ))) * (d₀ : ZMod p) := hres_eq
          have hpu : (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (ta * C₀) k : ℤ))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (by rw [(hq_unit k).unit_spec]; exact (hq_unit k).ne_zero)
          calc (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (tb t * C₀) k : ℤ))) *
                  (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (ta * C₀) k : ℤ)))⁻¹ * (d_fn t : ZMod p)
              = ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (tb t * C₀) k : ℤ))) * (d_fn t : ZMod p)) *
                  (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (ta * C₀) k : ℤ)))⁻¹ := by ring
            _ = ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (ta * C₀) k : ℤ))) * (d₀ : ZMod p)) *
                  (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (ta * C₀) k : ℤ)))⁻¹ := by rw [hres']
            _ = (d₀ : ZMod p) * ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (ta * C₀) k : ℤ))) *
                  (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (ta * C₀) k : ℤ)))⁻¹) := by ring
            _ = (d₀ : ZMod p) := by rw [mul_inv_cancel₀ hpu, mul_one]
        have hnum_den :
            (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (e_eff k)) *
            (∏ k : Fin s, (q k : ZMod p) ^ (-e_eff k).toNat) =
            ∏ k : Fin s, (q k : ZMod p) ^ (e_eff k).toNat := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => ?_
          have hqk_eq : ((hq_unit k).unit : ZMod p) = (q k : ZMod p) := (hq_unit k).unit_spec
          rw [hqk_eq]
          by_cases hnn : 0 ≤ e_eff k
          · have h1 : (-e_eff k).toNat = 0 := Int.toNat_of_nonpos (by omega)
            rw [h1, pow_zero, mul_one, ← zpow_natCast, Int.toNat_of_nonneg hnn]
          · have h1 : (e_eff k).toNat = 0 := Int.toNat_of_nonpos (by omega)
            rw [h1, pow_zero, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
                ← zpow_add₀ (hq_unit k).ne_zero, add_neg_cancel, zpow_zero]
        dsimp only [numN, denN]
        push_cast
        calc (∏ k : Fin s, (q k : ZMod p) ^ (e_eff k).toNat) * (d_fn t : ZMod p)
            = ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (e_eff k)) *
                (∏ k : Fin s, (q k : ZMod p) ^ (-e_eff k).toNat)) * (d_fn t : ZMod p) := by rw [← hnum_den]
          _ = ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (e_eff k)) * (d_fn t : ZMod p)) *
                (∏ k : Fin s, (q k : ZMod p) ^ (-e_eff k).toNat) := by ring
          _ = (d₀ : ZMod p) * (∏ k : Fin s, (q k : ZMod p) ^ (-e_eff k).toNat) := by rw [hprod_zmod]
          _ = (∏ k : Fin s, (q k : ZMod p) ^ (-e_eff k).toNat) * (d₀ : ZMod p) := by ring
      have hp_dvd : (p : ℤ) ∣ ((numN : ℤ) - (denN : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hmod_eq, sub_self]
      rcases hp_dvd with ⟨q_int, hq_int⟩
      refine ⟨q_int, denN, hdenN_not_dvd, hdenN_pos, ?_⟩
      rw [hβ_eq_frac, pow_one]
      have hden_ne : (denN : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenN_pos.ne'
      have hq_rat : (numN : ℚ) - (denN : ℚ) = (p : ℚ) * (q_int : ℚ) := by exact_mod_cast hq_int
      field_simp [hden_ne]
      linarith only [hq_rat]
    exact ⟨hβ_ne0, hβ_ne1, hβ_q0, hβinv_q0, hβ_q1⟩

/-! ## Section 3: 날카로운 $r$차원 상수 $c_r, E_r$, 일반 차원 소행렬식 추출 및 Wall 1 $\to$ $R^\varepsilon$ 환원 -/

/-- 임의 차원 $r \ge 1$의 날카로운 상수 $c_r := \frac{r}{(r + 1)^{1 + 1/r}}$. -/
noncomputable def c_sharp (r : ℕ) : ℝ :=
  (r : ℝ) / ((r : ℝ) + 1) ^ (1 + 1 / (r : ℝ))

/-- 영점 추정 상수 $\kappa \ge 1$에 대한 유효 상수 $c_{\mathrm{eff}}(r, \kappa) := c_r / \kappa$. -/
noncomputable def c_eff (r : ℕ) (κ : ℝ) : ℝ :=
  c_sharp r / κ

/-- 영점 추정 상수 $\kappa \ge 1$에 대한 전역 `abc` 지수 $E_{\mathrm{eff}}(r, \kappa) := \frac{1 - c_r / \kappa}{3}$. -/
noncomputable def E_eff (r : ℕ) (κ : ℝ) : ℝ :=
  (1 - c_eff r κ) / 3

lemma c_sharp_pos {r : ℕ} (hr : 1 ≤ r) : 0 < c_sharp r := by
  dsimp only [c_sharp]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  exact div_pos hr_pos (Real.rpow_pos_of_pos (by linarith only [hr_pos]) _)

lemma c_sharp_lt_div {r : ℕ} (hr : 1 ≤ r) : c_sharp r < (r : ℝ) / ((r : ℝ) + 1) := by
  dsimp only [c_sharp]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1_gt1 : (1 : ℝ) < (r : ℝ) + 1 := by linarith only [hr_pos]
  have hpow_gt : (r : ℝ) + 1 < ((r : ℝ) + 1) ^ (1 + 1 / (r : ℝ)) := by
    have hdiv_pos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
    have h1 : ((r : ℝ) + 1) ^ (1 : ℝ) < ((r : ℝ) + 1) ^ (1 + 1 / (r : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hr1_gt1 (by linarith only [hdiv_pos])
    simpa only [Real.rpow_one] using h1
  exact div_lt_div_of_pos_left hr_pos (by linarith only [hr_pos]) hpow_gt

lemma c_eff_pos {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 1 ≤ κ) : 0 < c_eff r κ :=
  div_pos (c_sharp_pos hr) (by linarith only [hκ])

lemma c_eff_lt_div {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 1 ≤ κ) :
    c_eff r κ < (r : ℝ) / ((r : ℝ) + 1) :=
  lt_of_le_of_lt (div_le_self (c_sharp_pos hr).le hκ) (c_sharp_lt_div hr)

lemma c_eff_lt_one {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 1 ≤ κ) : c_eff r κ < 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h1 : (r : ℝ) / ((r : ℝ) + 1) < 1 := (div_lt_one (by linarith only [hr_pos])).mpr (by linarith only [hr_pos])
  exact lt_trans (c_eff_lt_div hr hκ) h1

lemma E_eff_pos {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 1 ≤ κ) : 0 < E_eff r κ := by
  dsimp only [E_eff]; linarith only [c_eff_lt_one hr hκ]

lemma E_eff_lt_third {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 1 ≤ κ) : E_eff r κ < 1 / 3 := by
  dsimp only [E_eff]; linarith only [c_eff_pos hr hκ]

/-- **4줄 대수 기적 (`inv_one_sub_c_eff_rpow_ge`)**:
모든 $r \ge 1$, $\kappa \ge 1$, $\gamma \in [0, 1]$에 대해
$$\frac{\gamma}{1 - c_{\mathrm{eff}}(r, \kappa)} \le \frac{1}{1 - c_{\mathrm{eff}}(r, \kappa)\cdot \gamma^{1/r}}$$
이 성립한다! (극값 $\gamma^* = 1$은 모든 차원 $r$에서 항상 유일한 최대점이다.) -/
lemma inv_one_sub_c_eff_rpow_ge {r : ℕ} (hr : 1 ≤ r) {κ γ : ℝ} (hκ : 1 ≤ κ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ / (1 - c_eff r κ) ≤ 1 / (1 - c_eff r κ * γ ^ (1 / (r : ℝ))) := by
  set c := c_eff r κ
  have hc_pos : 0 < c := c_eff_pos hr hκ
  have hc_lt_div : c < (r : ℝ) / ((r : ℝ) + 1) := c_eff_lt_div hr hκ
  have hc_lt1 : c < 1 := c_eff_lt_one hr hκ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  set t : ℝ := γ ^ (1 / (r : ℝ))
  have ht0 : 0 ≤ t := Real.rpow_nonneg hγ0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one hγ0 hγ1 (by positivity)
  have htr : t ^ r = γ := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ0, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have hden1 : 0 < 1 - c := by linarith only [hc_lt1]
  have hden2 : 0 < 1 - c * t := by nlinarith only [hc_pos, hc_lt1, ht0, ht1]
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  -- Goal: `γ * (1 - c * t) ≤ 1 - c`, i.e., `c * (1 - t^(r+1)) ≤ 1 - t^r`!
  have hgeom_r : (1 - t) * (∑ k ∈ Finset.range r, t ^ k) = 1 - t ^ r := by
    have h := geom_sum_mul t r
    linarith only [h]
  have hgeom_r1 : (1 - t) * (∑ k ∈ Finset.range (r + 1), t ^ k) = 1 - t ^ (r + 1) := by
    have h := geom_sum_mul t (r + 1)
    linarith only [h]
  have hsum_cmp : (r : ℝ) * (∑ k ∈ Finset.range (r + 1), t ^ k) ≤
      ((r : ℝ) + 1) * (∑ k ∈ Finset.range r, t ^ k) := by
    rw [Finset.sum_range_succ]
    have htr_le : (r : ℝ) * t ^ r ≤ ∑ k ∈ Finset.range r, t ^ k := by
      have h1 : ∑ _k ∈ Finset.range r, t ^ r ≤ ∑ k ∈ Finset.range r, t ^ k :=
        Finset.sum_le_sum fun k hk => pow_le_pow_of_le_one ht0 ht1 (Finset.mem_range.mp hk).le
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h1
    linarith only [htr_le]
  have hc_sum : c * (∑ k ∈ Finset.range (r + 1), t ^ k) ≤ ∑ k ∈ Finset.range r, t ^ k := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (r + 1), t ^ k := Finset.sum_nonneg fun _ _ => pow_nonneg ht0 _
    have h1 : c * (∑ k ∈ Finset.range (r + 1), t ^ k) ≤
        ((r : ℝ) / ((r : ℝ) + 1)) * (∑ k ∈ Finset.range (r + 1), t ^ k) :=
      mul_le_mul_of_nonneg_right hc_lt_div.le hsum_nn
    have h2 : ((r : ℝ) / ((r : ℝ) + 1)) * (∑ k ∈ Finset.range (r + 1), t ^ k) ≤ ∑ k ∈ Finset.range r, t ^ k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hr_pos])]; linarith only [hsum_cmp]
    exact le_trans h1 h2
  have hmul : (1 - t) * (c * (∑ k ∈ Finset.range (r + 1), t ^ k)) ≤ (1 - t) * (∑ k ∈ Finset.range r, t ^ k) :=
    mul_le_mul_of_nonneg_left hc_sum (by linarith only [ht1])
  have hkey : c * (1 - t ^ (r + 1)) ≤ 1 - t ^ r := by
    have hl : (1 - t) * (c * (∑ k ∈ Finset.range (r + 1), t ^ k)) = c * (1 - t ^ (r + 1)) := by
      rw [← hgeom_r1]; ring
    rw [hl, hgeom_r] at hmul; exact hmul
  rw [pow_succ, htr] at hkey
  nlinarith only [hkey, htr]

/-- 임의의 $\varepsilon > 0$에 대해 충분히 큰 차원 $r \ge 1$에서 $E_{\mathrm{eff}}(r, 1) = \frac{1 - c_r}{3} < \varepsilon$이다! -/
lemma exists_r_E_sharp_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 1 ≤ r ∧ E_eff r 1 < ε := by
  set M : ℕ := max 100 (⌈(4 / ε) ^ 2⌉₊ + 1)
  refine ⟨M, by omega, ?_⟩
  have hM100 : (100 : ℝ) ≤ (M : ℝ) := by
    have : 100 ≤ M := le_max_left _ _
    exact_mod_cast this
  have hM_eps : (4 / ε) ^ 2 < (M : ℝ) := by
    have h1 : (4 / ε) ^ 2 ≤ (⌈(4 / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2nat : ⌈(4 / ε) ^ 2⌉₊ + 1 ≤ M := le_max_right _ _
    have h2 : (⌈(4 / ε) ^ 2⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2nat
    linarith only [h1, h2]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM100]
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqrt_ge10 : 10 ≤ Real.sqrt (M : ℝ) := by
    have := Real.sqrt_le_sqrt hM100
    rwa [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] at this
  have hsqrt_gt : 4 / ε < Real.sqrt (M : ℝ) := by
    have h := Real.sqrt_lt_sqrt (by positivity) hM_eps
    rwa [Real.sqrt_sq (by positivity)] at h
  -- Upper bound `(M + 1)^(1/M) ≤ 1 + 4 / √M` via `log(M + 1) ≤ 2 √M` and `exp x ≤ 1 + 2 x` (`x ≤ 1/2`):
  have hlog_le : Real.log ((M : ℝ) + 1) ≤ 2 * Real.sqrt (M : ℝ) := by
    have h1 : Real.log (Real.sqrt ((M : ℝ) + 1)) ≤ Real.sqrt ((M : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith only [hM_pos]))
    have h2 : Real.log ((M : ℝ) + 1) = 2 * Real.log (Real.sqrt ((M : ℝ) + 1)) := by
      rw [Real.log_sqrt (by linarith only [hM_pos])]; ring
    have h3 : Real.sqrt ((M : ℝ) + 1) - 1 ≤ Real.sqrt (M : ℝ) := by
      have hsq : (M : ℝ) + 1 ≤ (Real.sqrt (M : ℝ) + 1) ^ 2 := by
        nlinarith only [Real.sq_sqrt hM_pos.le, hsqrt_pos]
      have hsr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by linarith only [hsqrt_pos])] at hsr
      linarith only [hsr]
    linarith only [h1, h2, h3]
  set x : ℝ := Real.log ((M : ℝ) + 1) / (M : ℝ)
  have hx_nn : 0 ≤ x := div_nonneg (Real.log_nonneg (by linarith only [hM_pos])) hM_pos.le
  have hx_le : x ≤ 2 / Real.sqrt (M : ℝ) := by
    dsimp only [x]
    rw [div_le_div_iff₀ hM_pos hsqrt_pos]
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
    nlinarith only [hlog_le, hsq, hsqrt_pos]
  have hx_le_half : x ≤ 1 / 2 := by
    have : 2 / Real.sqrt (M : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]; linarith only [hsqrt_ge10]
    exact le_trans hx_le this
  have hexp_le : Real.exp x ≤ 1 + 2 * x := by
    -- Elementary `e^x ≤ 1 / (1 - x) ≤ 1 + 2 x` for `0 ≤ x ≤ 1/2`!
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
    have h1mx_pos : 0 < 1 - x := by linarith only [hx_le_half]
    have h2 : Real.exp x ≤ 1 / (1 - x) := by
      rw [le_div_iff₀ h1mx_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith only [hmul]
    have h3 : 1 / (1 - x) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ h1mx_pos]; nlinarith only [hx_nn, hx_le_half]
    exact le_trans h2 h3
  have hrpow_le : ((M : ℝ) + 1) ^ (1 / (M : ℝ)) ≤ 1 + 4 / Real.sqrt (M : ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith only [hM_pos]), mul_one_div]
    exact le_trans hexp_le (by linarith only [hx_le, show 2 * (2 / Real.sqrt (M : ℝ)) = 4 / Real.sqrt (M : ℝ) by ring])
  -- Hence `c_sharp M = M / ((M + 1) * (M + 1)^(1/M)) ≥ 1 - 6 / √M`!
  have hpow_split : ((M : ℝ) + 1) ^ (1 + 1 / (M : ℝ)) = ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / (M : ℝ)) := by
    rw [Real.rpow_add (by linarith only [hM_pos]), Real.rpow_one]
  have hden_le : ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / (M : ℝ)) ≤ (M : ℝ) + 6 * Real.sqrt (M : ℝ) := by
    have h1 : ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / (M : ℝ)) ≤ ((M : ℝ) + 1) * (1 + 4 / Real.sqrt (M : ℝ)) :=
      mul_le_mul_of_nonneg_left hrpow_le (by linarith only [hM_pos])
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
    have hdiv : (M : ℝ) / Real.sqrt (M : ℝ) = Real.sqrt (M : ℝ) := by
      rw [div_eq_iff hsqrt_pos.ne']; exact hsq.symm
    have h4 : ((M : ℝ) + 1) * (1 + 4 / Real.sqrt (M : ℝ)) =
        (M : ℝ) + 4 * Real.sqrt (M : ℝ) + 1 + 4 / Real.sqrt (M : ℝ) := by
      have : ((M : ℝ) + 1) * (4 / Real.sqrt (M : ℝ)) = 4 * ((M : ℝ) / Real.sqrt (M : ℝ)) + 4 / Real.sqrt (M : ℝ) := by ring
      rw [mul_add, mul_one, this, hdiv]; ring
    have h5 : 1 + 4 / Real.sqrt (M : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
      have : 4 / Real.sqrt (M : ℝ) ≤ 1 := (div_le_one hsqrt_pos).mpr (by linarith only [hsqrt_ge10])
      linarith only [this, hsqrt_ge10]
    linarith only [h1, h4, h5]
  have hc_ge : 1 - 6 / Real.sqrt (M : ℝ) ≤ c_sharp M := by
    dsimp only [c_sharp]
    rw [hpow_split]
    have hden_pos : 0 < ((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / (M : ℝ)) := by positivity
    have h1 : (M : ℝ) / ((M : ℝ) + 6 * Real.sqrt (M : ℝ)) ≤ (M : ℝ) / (((M : ℝ) + 1) * ((M : ℝ) + 1) ^ (1 / (M : ℝ))) :=
      div_le_div_of_nonneg_left hM_pos.le hden_pos hden_le
    have h2 : 1 - 6 / Real.sqrt (M : ℝ) ≤ (M : ℝ) / ((M : ℝ) + 6 * Real.sqrt (M : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_pos.le
      have hdiv : (6 / Real.sqrt (M : ℝ)) * (M : ℝ) = 6 * Real.sqrt (M : ℝ) := by
        rw [div_mul_eq_mul_div, div_eq_iff hsqrt_pos.ne']; nlinarith only [hsq]
      have hdiv2 : (6 / Real.sqrt (M : ℝ)) * (6 * Real.sqrt (M : ℝ)) = 36 := by
        field_simp [hsqrt_pos.ne']; ring
      have hexp : (1 - 6 / Real.sqrt (M : ℝ)) * ((M : ℝ) + 6 * Real.sqrt (M : ℝ)) =
          (M : ℝ) + 6 * Real.sqrt (M : ℝ) - (6 / Real.sqrt (M : ℝ)) * (M : ℝ) -
          (6 / Real.sqrt (M : ℝ)) * (6 * Real.sqrt (M : ℝ)) := by ring
      rw [hexp, hdiv, hdiv2]; linarith
    exact le_trans h2 h1
  dsimp only [E_eff, c_eff]
  rw [div_one]
  have h2s : 2 / Real.sqrt (M : ℝ) < ε := by
    rw [div_lt_iff₀ hsqrt_pos]
    have h1 := (div_lt_iff₀ hε).mp hsqrt_gt
    linarith only [h1, hε]
  linarith only [hc_ge, h2s, show (6 / Real.sqrt (M : ℝ)) / 3 = 2 / Real.sqrt (M : ℝ) by ring]

/-- $r$변수 다항식 이동 사상 `shiftR_e0`: $X_0 \mapsto X_0 + 1$, $X_t \mapsto X_t$ ($t \ne 0$). -/
private noncomputable def shiftR_e0 {r : ℕ} (hr : 1 ≤ r) :
    MvPolynomial (Fin r) ℚ →ₐ[ℚ] MvPolynomial (Fin r) ℚ :=
  MvPolynomial.aeval (fun t : Fin r =>
    if t = ⟨0, hr⟩ then MvPolynomial.X t + 1 else MvPolynomial.X t)

private lemma eval_shiftR_e0 {r : ℕ} (hr : 1 ≤ r) (j : Fin r → ℕ) (F : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.eval (fun t => (j t : ℚ)) (shiftR_e0 hr F) =
    MvPolynomial.eval (fun t => ((if t = ⟨0, hr⟩ then j t + 1 else j t : ℕ) : ℚ)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [shiftR_e0]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    dsimp only [shiftR_e0]
    by_cases hi : i = ⟨0, hr⟩ <;> simp [hi]

private lemma totalDegree_shiftR_e0_le {r : ℕ} (hr : 1 ≤ r) (F : MvPolynomial (Fin r) ℚ) :
    (shiftR_e0 hr F).totalDegree ≤ F.totalDegree := by
  have htd_sum' : ∀ {ι : Type} (T : Finset ι) (f : ι → MvPolynomial (Fin r) ℚ) (B : ℕ),
      (∀ x ∈ T, (f x).totalDegree ≤ B) → (∑ x ∈ T, f x).totalDegree ≤ B := by
    intro ι T f B hB
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_add _ _)
        (max_le (hB a (Finset.mem_insert_self a s)) (ih fun x hx => hB x (Finset.mem_insert_of_mem hx)))
  have htd_prod' : ∀ {ι : Type} (T : Finset ι) (f : ι → MvPolynomial (Fin r) ℚ),
      (∏ x ∈ T, f x).totalDegree ≤ ∑ x ∈ T, (f x).totalDegree := by
    intro ι T f
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine htd_sum' F.support _ F.totalDegree fun s hs => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have hC0 : (shiftR_e0 hr (MvPolynomial.C (F.coeff s))).totalDegree = 0 := by
    simp [shiftR_e0]
  rw [hC0, zero_add]
  simp only [Finsupp.prod, map_pow]
  refine le_trans (htd_prod' s.support _) ?_
  have hterm : ∀ t ∈ s.support, ((shiftR_e0 hr (MvPolynomial.X t)) ^ (s t)).totalDegree ≤ s t := fun t _ => by
    have h1 : (shiftR_e0 hr (MvPolynomial.X t)).totalDegree ≤ 1 := by
      dsimp only [shiftR_e0]; rw [MvPolynomial.aeval_X]
      split_ifs
      · exact le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_one]; omega))
      · rw [MvPolynomial.totalDegree_X]
    have hpow : ∀ (G : MvPolynomial (Fin r) ℚ) (n : ℕ), (G ^ n).totalDegree ≤ n * G.totalDegree := by
      intro G n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Nat.succ_mul]
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_right ih _)
    exact le_trans (hpow _ _) (by nlinarith only [h1])
  calc ∑ t ∈ s.support, ((shiftR_e0 hr (MvPolynomial.X t)) ^ (s t)).totalDegree
      ≤ ∑ t ∈ s.support, s t := Finset.sum_le_sum hterm
    _ = s.sum (fun _ n => n) := rfl
    _ ≤ F.totalDegree := MvPolynomial.le_totalDegree hs

/-- 보조: 일반 차원 $r \ge 1$에서 `P ≠ 0`, `Q ≠ 0`, `β₀ ≠ 1`이면
`C β₀ * P * shiftR_e0 Q - shiftR_e0 P * Q ≠ 0`이다! -/
private lemma sheared_r_elim_ne_zero {r : ℕ} (hr : 1 ≤ r)
    {P Q : MvPolynomial (Fin r) ℚ} {β₀ : ℚ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hβ₀ : β₀ ≠ 1) :
    MvPolynomial.C β₀ * P * shiftR_e0 hr Q - shiftR_e0 hr P * Q ≠ 0 := by
  let t0 : Fin r := ⟨0, hr⟩
  let toUni : MvPolynomial (Fin r) ℚ →+* Polynomial (MvPolynomial (Fin r) ℚ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun t => if t = t0 then Polynomial.X else Polynomial.C (MvPolynomial.X t))
  let fromUni : Polynomial (MvPolynomial (Fin r) ℚ) →+* MvPolynomial (Fin r) ℚ :=
    Polynomial.eval₂RingHom (RingHom.id _) (MvPolynomial.X t0)
  have hfrom_to : ∀ F : MvPolynomial (Fin r) ℚ, fromUni (toUni F) = F := by
    intro F; induction F using MvPolynomial.induction_on with
    | C c => simp [fromUni, toUni]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      by_cases hi : i = t0 <;> simp [fromUni, toUni, hi]
  have hto_shift : ∀ F : MvPolynomial (Fin r) ℚ,
      toUni (shiftR_e0 hr F) = (toUni F).comp (Polynomial.X + 1) := by
    intro F; induction F using MvPolynomial.induction_on with
    | C c => simp [toUni, shiftR_e0]
    | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.add_comp, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, Polynomial.mul_comp, hp]
      by_cases hi : i = t0
      · subst hi; simp [toUni, shiftR_e0, t0]
      · simp [toUni, shiftR_e0, t0, hi]
  have hP' : toUni P ≠ 0 := fun h0 => hP (by rw [← hfrom_to P, h0, map_zero])
  have hQ' : toUni Q ≠ 0 := fun h0 => hQ (by rw [← hfrom_to Q, h0, map_zero])
  have hX1_eq : (Polynomial.X + (1 : Polynomial (MvPolynomial (Fin r) ℚ))) = Polynomial.X + Polynomial.C 1 := by simp
  have hdeg_sh : ∀ A : Polynomial (MvPolynomial (Fin r) ℚ),
      (A.comp (Polynomial.X + 1)).natDegree = A.natDegree := fun A => by
    rw [hX1_eq, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hlc_sh : ∀ A : Polynomial (MvPolynomial (Fin r) ℚ),
      (A.comp (Polynomial.X + 1)).leadingCoeff = A.leadingCoeff := fun A => by
    rw [hX1_eq, Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega),
        Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have hP1' : (toUni P).comp (Polynomial.X + 1) ≠ 0 := fun h0 => by
    have := hlc_sh (toUni P); rw [h0, Polynomial.leadingCoeff_zero] at this
    exact Polynomial.leadingCoeff_ne_zero.mpr hP' this.symm
  have hQ1' : (toUni Q).comp (Polynomial.X + 1) ≠ 0 := fun h0 => by
    have := hlc_sh (toUni Q); rw [h0, Polynomial.leadingCoeff_zero] at this
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ' this.symm
  intro hR0
  have h0 := congrArg toUni hR0
  rw [map_zero, map_sub, map_mul, map_mul, map_mul, hto_shift, hto_shift] at h0
  have hC : toUni (MvPolynomial.C β₀) = Polynomial.C (MvPolynomial.C β₀) := by simp [toUni]
  rw [hC] at h0
  set d := (toUni P).natDegree + (toUni Q).natDegree
  have hcd := congrArg (fun p => p.coeff d) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_sub] at hcd
  have hc1 : (Polynomial.C (MvPolynomial.C β₀) * toUni P * (toUni Q).comp (Polynomial.X + 1)).coeff d =
      MvPolynomial.C β₀ * (toUni P).leadingCoeff * (toUni Q).leadingCoeff := by
    rw [mul_assoc, Polynomial.coeff_C_mul]
    have hdeg1 : (toUni P * (toUni Q).comp (Polynomial.X + 1)).natDegree = d := by
      rw [Polynomial.natDegree_mul hP' hQ1', hdeg_sh]
    rw [← hdeg1, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hlc_sh, mul_assoc]
  have hc2 : ((toUni P).comp (Polynomial.X + 1) * toUni Q).coeff d =
      (toUni P).leadingCoeff * (toUni Q).leadingCoeff := by
    have hdeg2 : ((toUni P).comp (Polynomial.X + 1) * toUni Q).natDegree = d := by
      rw [Polynomial.natDegree_mul hP1' hQ', hdeg_sh]
    rw [← hdeg2, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hlc_sh]
  rw [hc1, hc2] at hcd
  have hfac : MvPolynomial.C (β₀ - 1) * ((toUni P).leadingCoeff * (toUni Q).leadingCoeff) = 0 := by
    rw [map_sub, map_one]; linear_combination hcd
  have hlc_ne : (toUni P).leadingCoeff * (toUni Q).leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP') (Polynomial.leadingCoeff_ne_zero.mpr hQ')
  have hC0 : MvPolynomial.C (β₀ - 1) = (0 : MvPolynomial (Fin r) ℚ) :=
    (mul_eq_zero.mp hfac).resolve_right hlc_ne
  have hsub0 : β₀ - 1 = 0 := MvPolynomial.C_eq_zero.mp hC0
  exact hβ₀ (sub_eq_zero.mp hsub0)

/-- **핵심 정리 59.4 (`exists_nonzero_minor_r_dim` — 임의 차원 $r$ 비특이 소행렬식 추출)**:
`S' ⊆ S`, `∀ j ∈ S', j + e₀ ∈ S`, `i(j + e₀) = i(j)`이고, 총차수 `< D₀ + D₁`인
비영 $r$변수 다항식이 `S'` 위에서 항등적으로 0이 될 수 없다면,
`rectShearedRMatrix r D₀ D₁ α β i T`의 행렬식이 0이 아닌 단사 `T : RowR r D₀ D₁ → S`가 존재한다! -/
theorem exists_nonzero_minor_r_dim {r D₀ D₁ : ℕ} (hr : 1 ≤ r)
    {α : ℚ} {β : Fin r → ℚ} {i : (Fin r → ℕ) → ℤ} {S S' : Finset (Fin r → ℕ)}
    (hα0 : α ≠ 0) (hβ0 : ∀ t : Fin r, β t ≠ 0) (hβ0_ne1 : β ⟨0, hr⟩ ≠ 1)
    (hS'_sub : ∀ j ∈ S', j ∈ S)
    (hS'_succ : ∀ j ∈ S', (fun t => if t = ⟨0, hr⟩ then j t + 1 else j t) ∈ S)
    (hS'_const : ∀ j ∈ S', i (fun t => if t = ⟨0, hr⟩ then j t + 1 else j t) = i j)
    (hpoly_zero : ∀ R : MvPolynomial (Fin r) ℚ, R ≠ 0 → R.totalDegree < D₀ + D₁ →
      (∀ j ∈ S', MvPolynomial.eval (fun t => (j t : ℚ)) R = 0) → False) :
    ∃ T : RowR r D₀ D₁ → (Fin r → ℕ),
      Function.Injective T ∧
      (∀ c, T c ∈ S) ∧
      (rectShearedRMatrix r D₀ D₁ α β i T).det ≠ 0 := by
  let colVec : (Fin r → ℕ) → (RowR r D₀ D₁ → ℚ) := fun j row =>
    match row with
    | Sum.inl k => ∏ t : Fin r, ((j t).choose (k.val t) : ℚ)
    | Sum.inr k => (∏ t : Fin r, ((j t).choose (k.val t) : ℚ)) *
        α ^ (i j) * (∏ t : Fin r, (β t) ^ (j t))
  have hspan : Submodule.span ℚ (colVec '' (S : Set (Fin r → ℕ))) = ⊤ := by
    by_contra hne
    set W := Submodule.span ℚ (colVec '' (S : Set (Fin r → ℕ)))
    obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      have hsup : W ⊔ W' = ⊤ := hcomp.sup_eq_top
      rw [hbot, sup_bot_eq] at hsup
      exact hne hsup
    obtain ⟨w, hwW', hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : RowR r D₀ D₁, w r₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    let proj : (RowR r D₀ D₁ → ℚ) →ₗ[ℚ] ℚ :=
      (LinearMap.proj r₀).comp (Submodule.subtype W' |>.comp (Submodule.projectionOnto W' W hcomp.symm))
    have hproj_w : proj w ≠ 0 := by
      have h1 : Submodule.projectionOnto W' W hcomp.symm w = ⟨w, hwW'⟩ :=
        Submodule.projectionOnto_apply_left hcomp.symm ⟨w, hwW'⟩
      dsimp only [proj, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype]
      rw [h1]; exact hr₀
    have hproj_W : ∀ v ∈ W, proj v = 0 := fun v hv => by
      have h1 : Submodule.projectionOnto W' W hcomp.symm v = 0 :=
        Submodule.projectionOnto_apply_right hcomp.symm ⟨v, hv⟩
      dsimp only [proj, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype]
      rw [h1]; rfl
    let c : RowR r D₀ D₁ → ℚ := fun row => proj (Pi.single row 1)
    have hc_ne : ∃ row : RowR r D₀ D₁, c row ≠ 0 := by
      by_contra hall; push Not at hall
      have hw_sum : w = ∑ row : RowR r D₀ D₁, w row • Pi.single row (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : proj w = 0 := by
        rw [hw_sum, map_sum]
        refine Finset.sum_eq_zero fun row _ => ?_
        rw [map_smul]; change w row • c row = 0; rw [hall row, smul_zero]
      exact hproj_w h0
    have hc_vanish : ∀ j ∈ S, ∑ row : RowR r D₀ D₁, c row * colVec j row = 0 := fun j hj => by
      have hmem : colVec j ∈ W := Submodule.subset_span ⟨j, hj, rfl⟩
      have hvec : colVec j = ∑ row : RowR r D₀ D₁, colVec j row • Pi.single row (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : proj (colVec j) = 0 := hproj_W _ hmem
      rw [hvec, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun row _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    -- $r$-variable binomial basis polynomials `binomR k := ∏ t, C(X_t, k t)`:
    let binom1 (v : Fin r) (k : ℕ) : MvPolynomial (Fin r) ℚ :=
      MvPolynomial.C ((k.factorial : ℚ)⁻¹) * ∏ s ∈ Finset.range k, (MvPolynomial.X v - MvPolynomial.C (s : ℚ))
    have hbinom1_eval : ∀ (v : Fin r) (k : ℕ) (j : Fin r → ℕ),
        MvPolynomial.eval (fun t => (j t : ℚ)) (binom1 v k) = ((j v).choose k : ℚ) := fun v k j => by
      dsimp only [binom1]
      rw [map_mul, MvPolynomial.eval_C, map_prod]
      have hprod' : ∀ n m : ℕ, ∏ s ∈ Finset.range m, ((n : ℚ) - (s : ℚ)) =
          ((Nat.descFactorial n m : ℕ) : ℚ) := by
        intro n m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
          by_cases hmn : m ≤ n
          · push_cast [Nat.cast_sub hmn]; ring
          · have h0 : n.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            have h1 : n - m = 0 := by omega
            simp [h0, h1]
      have hsimp : ∏ s ∈ Finset.range k,
            MvPolynomial.eval (fun t => (j t : ℚ)) (MvPolynomial.X v - MvPolynomial.C (s : ℚ)) =
          ∏ s ∈ Finset.range k, ((j v : ℚ) - (s : ℚ)) :=
        Finset.prod_congr rfl fun s _ => by simp
      rw [hsimp, hprod' (j v) k, Nat.choose_eq_descFactorial_div_factorial]
      have hdvd : k.factorial ∣ (j v).descFactorial k := Nat.factorial_dvd_descFactorial _ _
      have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Nat.cast_div hdvd hfac_ne, inv_mul_eq_div]
    have htd_prod : ∀ {ι : Type} (T : Finset ι) (f : ι → MvPolynomial (Fin r) ℚ),
        (∏ x ∈ T, f x).totalDegree ≤ ∑ x ∈ T, (f x).totalDegree := by
      intro ι T f
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)
    have hbinom1_deg : ∀ v k, (binom1 v k).totalDegree ≤ k := fun v k => by
      dsimp only [binom1]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (htd_prod (Finset.range k)
        (fun s : ℕ => (MvPolynomial.X v : MvPolynomial (Fin r) ℚ) - MvPolynomial.C (s : ℚ))) ?_
      have hle1 : ∀ s ∈ Finset.range k,
          ((MvPolynomial.X v : MvPolynomial (Fin r) ℚ) - MvPolynomial.C (s : ℚ)).totalDegree ≤ 1 := fun s _ =>
        le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_C]; omega))
      exact le_trans (Finset.sum_le_sum hle1) (by simp)
    let binomR (k : Fin r → ℕ) : MvPolynomial (Fin r) ℚ := ∏ t : Fin r, binom1 t (k t)
    have hbinomR_eval : ∀ k j : Fin r → ℕ,
        MvPolynomial.eval (fun t => (j t : ℚ)) (binomR k) = ∏ t : Fin r, ((j t).choose (k t) : ℚ) := fun k j => by
      dsimp only [binomR]; rw [map_prod]
      exact Finset.prod_congr rfl fun t _ => hbinom1_eval t (k t) j
    have hbinomR_deg : ∀ k : Fin r → ℕ, (binomR k).totalDegree ≤ ∑ t : Fin r, k t := fun k => by
      dsimp only [binomR]
      exact le_trans (htd_prod Finset.univ (fun t => binom1 t (k t))) (Finset.sum_le_sum fun t _ => hbinom1_deg t (k t))
    have hbinomR_li : ∀ (D : ℕ) (a : {k : Fin r → ℕ // k ∈ simplexR r D} → ℚ),
        (∑ k : {k // k ∈ simplexR r D}, MvPolynomial.C (a k) * binomR k.val) = 0 →
        ∀ k, a k = 0 := by
      intro D a hsum
      have hstrong : ∀ s : ℕ, ∀ k : {k // k ∈ simplexR r D}, (∑ t : Fin r, k.val t) = s → a k = 0 := by
        intro s
        induction s using Nat.strong_induction_on with
        | ind s ih =>
          intro k hks
          have hev := congrArg (MvPolynomial.eval (fun t => (k.val t : ℚ))) hsum
          rw [map_zero, map_sum] at hev
          rw [Finset.sum_eq_single k] at hev
          · rw [map_mul, MvPolynomial.eval_C, hbinomR_eval] at hev
            have h1 : (∏ t : Fin r, ((k.val t).choose (k.val t) : ℚ)) = 1 :=
              Finset.prod_eq_one fun t _ => by simp
            rw [h1, mul_one] at hev; exact hev
          · intro j _ hjk
            rw [map_mul, MvPolynomial.eval_C, hbinomR_eval]
            by_cases hlt : ∑ t : Fin r, j.val t < s
            · rw [ih (∑ t : Fin r, j.val t) hlt j rfl, zero_mul]
            · have hex : ∃ t : Fin r, k.val t < j.val t := by
                by_contra hnot; push Not at hnot
                have hle_sum : ∑ t : Fin r, j.val t ≤ ∑ t : Fin r, k.val t :=
                  Finset.sum_le_sum fun t _ => hnot t
                have heq_sum : ∑ t : Fin r, j.val t = ∑ t : Fin r, k.val t := by omega
                have heq_all : ∀ t : Fin r, j.val t = k.val t := fun t => by
                  by_contra hne_t
                  have hlt_t : j.val t < k.val t := lt_of_le_of_ne (hnot t) hne_t
                  have hlt_s := Finset.sum_lt_sum (fun u _ => hnot u) ⟨t, Finset.mem_univ t, hlt_t⟩
                  omega
                exact hjk (Subtype.ext (funext heq_all))
              obtain ⟨t, ht⟩ := hex
              have hprod0 : (∏ u : Fin r, ((k.val u).choose (j.val u) : ℚ)) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ t) (by simp [Nat.choose_eq_zero_of_lt ht])
              rw [hprod0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ k) h
      intro k; exact hstrong (∑ t : Fin r, k.val t) k rfl
    let P : MvPolynomial (Fin r) ℚ :=
      ∑ k : {k // k ∈ simplexR r D₀}, MvPolynomial.C (c (Sum.inl k)) * binomR k.val
    let Q : MvPolynomial (Fin r) ℚ :=
      ∑ k : {k // k ∈ simplexR r D₁}, MvPolynomial.C (c (Sum.inr k)) * binomR k.val
    have hPQ_ne : P ≠ 0 ∨ Q ≠ 0 := by
      by_contra hnot; push Not at hnot
      rcases hc_ne with ⟨row, hrow⟩
      cases row with
      | inl k => exact hrow (hbinomR_li D₀ (fun k => c (Sum.inl k)) hnot.1 k)
      | inr k => exact hrow (hbinomR_li D₁ (fun k => c (Sum.inr k)) hnot.2 k)
    have htd_sum : ∀ {ι : Type} (T : Finset ι) (f : ι → MvPolynomial (Fin r) ℚ) (B : ℕ),
        (∀ x ∈ T, (f x).totalDegree ≤ B) → (∑ x ∈ T, f x).totalDegree ≤ B := by
      intro ι T f B hB
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (hB a (Finset.mem_insert_self a s)) (ih fun x hx => hB x (Finset.mem_insert_of_mem hx)))
    have hP_deg : P.totalDegree < D₀ ∨ P = 0 := by
      by_cases hD0 : D₀ = 0
      · right; subst hD0
        refine Finset.sum_eq_zero fun k _ => ?_
        exfalso; have := mem_simplexR.mp k.property; omega
      · left
        have hle : P.totalDegree ≤ D₀ - 1 := htd_sum Finset.univ _ (D₀ - 1) fun k _ => by
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          have hk := mem_simplexR.mp k.property
          have hd := hbinomR_deg k.val
          omega
        omega
    have hQ_deg : Q.totalDegree < D₁ ∨ Q = 0 := by
      by_cases hD1 : D₁ = 0
      · right; subst hD1
        refine Finset.sum_eq_zero fun k _ => ?_
        exfalso; have := mem_simplexR.mp k.property; omega
      · left
        have hle : Q.totalDegree ≤ D₁ - 1 := htd_sum Finset.univ _ (D₁ - 1) fun k _ => by
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          have hk := mem_simplexR.mp k.property
          have hd := hbinomR_deg k.val
          omega
        omega
    have hPQ_eval : ∀ j ∈ S,
        MvPolynomial.eval (fun t => (j t : ℚ)) P +
        MvPolynomial.eval (fun t => (j t : ℚ)) Q * (α ^ (i j) * ∏ t : Fin r, (β t) ^ (j t)) = 0 := fun j hj => by
      have h0 := hc_vanish j hj
      rw [Fintype.sum_sum_type] at h0
      have hP_ev : MvPolynomial.eval (fun t => (j t : ℚ)) P =
          ∑ k : {k // k ∈ simplexR r D₀}, c (Sum.inl k) * colVec j (Sum.inl k) := by
        dsimp only [P]; rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, MvPolynomial.eval_C, hbinomR_eval]
      have hQ_ev : MvPolynomial.eval (fun t => (j t : ℚ)) Q * (α ^ (i j) * ∏ t : Fin r, (β t) ^ (j t)) =
          ∑ k : {k // k ∈ simplexR r D₁}, c (Sum.inr k) * colVec j (Sum.inr k) := by
        dsimp only [Q]; rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, MvPolynomial.eval_C, hbinomR_eval]; dsimp only [colVec]; ring
      rw [hP_ev, hQ_ev]; exact h0
    by_cases hQ0 : Q = 0
    · have hP0 : P ≠ 0 := hPQ_ne.resolve_right (not_not.mpr hQ0)
      have hPd : P.totalDegree < D₀ + D₁ := by rcases hP_deg with h | h; omega; exact absurd h hP0
      refine hpoly_zero P hP0 hPd fun j hj => ?_
      have h := hPQ_eval j (hS'_sub j hj)
      rw [hQ0, map_zero, zero_mul, add_zero] at h; exact h
    · by_cases hP0 : P = 0
      · have hQd : Q.totalDegree < D₀ + D₁ := by rcases hQ_deg with h | h; omega; exact absurd h hQ0
        refine hpoly_zero Q hQ0 hQd fun j hj => ?_
        have h := hPQ_eval j (hS'_sub j hj)
        rw [hP0, map_zero, zero_add] at h
        have hnz : α ^ (i j) * ∏ t : Fin r, (β t) ^ (j t) ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ hα0) (Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (hβ0 t))
        exact (mul_eq_zero.mp h).resolve_right hnz
      · let R := MvPolynomial.C (β ⟨0, hr⟩) * P * shiftR_e0 hr Q - shiftR_e0 hr P * Q
        have hR0 : R ≠ 0 := sheared_r_elim_ne_zero hr hP0 hQ0 hβ0_ne1
        have hRdeg : R.totalDegree < D₀ + D₁ := by
          have hPd : P.totalDegree < D₀ := hP_deg.resolve_right hP0
          have hQd : Q.totalDegree < D₁ := hQ_deg.resolve_right hQ0
          have h1 : (MvPolynomial.C (β ⟨0, hr⟩) * P * shiftR_e0 hr Q).totalDegree ≤ P.totalDegree + Q.totalDegree := by
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            refine Nat.add_le_add ?_ (totalDegree_shiftR_e0_le hr Q)
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
          have h2 : (shiftR_e0 hr P * Q).totalDegree ≤ P.totalDegree + Q.totalDegree :=
            le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_right (totalDegree_shiftR_e0_le hr P) _)
          have h3 : R.totalDegree ≤ P.totalDegree + Q.totalDegree :=
            le_trans (MvPolynomial.totalDegree_sub _ _) (max_le h1 h2)
          omega
        refine hpoly_zero R hR0 hRdeg fun j hj => ?_
        set j' : Fin r → ℕ := fun t => if t = ⟨0, hr⟩ then j t + 1 else j t
        have h1 := hPQ_eval j (hS'_sub j hj)
        have h2 := hPQ_eval j' (hS'_succ j hj)
        rw [hS'_const j hj] at h2
        have hprod_j' : (∏ t : Fin r, (β t) ^ (j' t)) = β ⟨0, hr⟩ * (∏ t : Fin r, (β t) ^ (j t)) := by
          have h1' : ∀ t : Fin r, (β t) ^ (j' t) = (if t = ⟨0, hr⟩ then β ⟨0, hr⟩ else 1) * (β t) ^ (j t) := fun t => by
            dsimp only [j']
            by_cases ht : t = ⟨0, hr⟩
            · subst ht; simp [_root_.pow_succ']
            · simp [ht]
          calc ∏ t : Fin r, (β t) ^ (j' t)
              = ∏ t : Fin r, ((if t = ⟨0, hr⟩ then β ⟨0, hr⟩ else 1) * (β t) ^ (j t)) :=
                Finset.prod_congr rfl fun t _ => h1' t
            _ = (∏ t : Fin r, (if t = ⟨0, hr⟩ then β ⟨0, hr⟩ else 1)) * (∏ t : Fin r, (β t) ^ (j t)) :=
                Finset.prod_mul_distrib
            _ = β ⟨0, hr⟩ * (∏ t : Fin r, (β t) ^ (j t)) := by simp
        rw [hprod_j'] at h2
        have hR_ev : MvPolynomial.eval (fun t => (j t : ℚ)) R =
            β ⟨0, hr⟩ * MvPolynomial.eval (fun t => (j t : ℚ)) P * MvPolynomial.eval (fun t => (j' t : ℚ)) Q -
            MvPolynomial.eval (fun t => (j' t : ℚ)) P * MvPolynomial.eval (fun t => (j t : ℚ)) Q := by
          dsimp only [R]
          rw [map_sub, map_mul, map_mul, map_mul, MvPolynomial.eval_C, eval_shiftR_e0, eval_shiftR_e0]
        rw [hR_ev]
        set E := α ^ (i j) * ∏ t : Fin r, (β t) ^ (j t)
        have hE_ne : E ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ hα0) (Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (hβ0 t))
        have hfac : (β ⟨0, hr⟩ * MvPolynomial.eval (fun t => (j t : ℚ)) P * MvPolynomial.eval (fun t => (j' t : ℚ)) Q -
            MvPolynomial.eval (fun t => (j' t : ℚ)) P * MvPolynomial.eval (fun t => (j t : ℚ)) Q) * E = 0 := by
          have h2' : MvPolynomial.eval (fun t => (j' t : ℚ)) P +
              MvPolynomial.eval (fun t => (j' t : ℚ)) Q * (β ⟨0, hr⟩ * E) = 0 := by
            dsimp only [E]; linear_combination h2
          linear_combination
            β ⟨0, hr⟩ * MvPolynomial.eval (fun t => (j' t : ℚ)) Q * E * h1 -
            MvPolynomial.eval (fun t => (j t : ℚ)) Q * E * h2'
        exact (mul_eq_zero.mp hfac).resolve_right hE_ne
  -- Step 2: Basis extraction (`exists_linearIndependent`) yields injective `T : RowR r D₀ D₁ → S` with `det ≠ 0`!
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℚ (colVec '' (S : Set (Fin r → ℕ)))
  rw [hspan] at hI_span
  have hI_fin : I.Finite := (Set.Finite.image colVec S.finite_toSet).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hI_card : Fintype.card I = Fintype.card (RowR r D₀ D₁) := by
    have hbasis : Module.Basis I ℚ (RowR r D₀ D₁ → ℚ) := Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_span])
    have h1 := Module.finrank_eq_card_basis hbasis
    rw [Module.finrank_pi] at h1
    simpa using h1.symm
  let e : RowR r D₀ D₁ ≃ I := Fintype.equivOfCardEq hI_card.symm
  have hchoose : ∀ c : RowR r D₀ D₁, ∃ j ∈ S, colVec j = (e c : RowR r D₀ D₁ → ℚ) := fun c =>
    hI_sub (e c).2
  choose T hT_mem hT_eq using hchoose
  have hT_inj : Function.Injective T := fun c₁ c₂ h => by
    have heq : (e c₁ : RowR r D₀ D₁ → ℚ) = (e c₂ : RowR r D₀ D₁ → ℚ) := by
      rw [← hT_eq c₁, ← hT_eq c₂, h]
    exact e.injective (Subtype.ext heq)
  have hM_det_ne : (rectShearedRMatrix r D₀ D₁ α β i T).det ≠ 0 := by
    have hcols_li : LinearIndependent ℚ (fun c : RowR r D₀ D₁ => (rectShearedRMatrix r D₀ D₁ α β i T)ᵀ c) := by
      have hfun : (fun c : RowR r D₀ D₁ => (rectShearedRMatrix r D₀ D₁ α β i T)ᵀ c) =
          (fun c : RowR r D₀ D₁ => (e c : RowR r D₀ D₁ → ℚ)) := by
        funext c row
        rw [← hT_eq c]
        cases row <;> rfl
      rw [hfun]
      exact hI_li.comp e e.injective
    have hisUnit : IsUnit (rectShearedRMatrix r D₀ D₁ α β i T)ᵀ :=
      Matrix.linearIndependent_row_iff_isUnit.mp hcols_li
    have hdetT : (rectShearedRMatrix r D₀ D₁ α β i T)ᵀ.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hisUnit).ne_zero
    rwa [Matrix.det_transpose] at hdetT
  exact ⟨T, hT_inj, hT_mem, hM_det_ne⟩

/-- **Wall 1의 순수 다항식 형식화 (`BohrSimplexPolyZeroFree r κ`)**:
고정 차원 $r \ge 1$과 상수 $\kappa \ge 1$에 대해, 임의의 여유 $\eta > 0$와 밀도 하한 $\delta_{\min} \in (0, 1)$마다
충분히 잘 분리된 작은 양의 주파수 벡터 $\xi = (\xi_0, \dots, \xi_{r-1})$가 원주 위를 최소 $M_{\min}$회 이상 감고
$L \ge (1 + \eta) \kappa \delta^{-1/r} D$를 만족하면, 총차수 $< D$인 어떤 비영 $r$변수 다항식도
Bohr 여과 단체 $\{j \in \Delta_L^r : \{\xi \cdot j\} \le \delta\}$ 위에서 항등적으로 $0$이 될 수 없다. -/
def BohrSimplexPolyZeroFree (r : ℕ) (κ : ℝ) : Prop :=
  ∀ (hr : 1 ≤ r) (η δ_min : ℝ), 0 < η → 0 < δ_min → δ_min < 1 →
    ∃ (ratio_min : ℕ) (ξ_cap M_min : ℝ),
      2 ≤ ratio_min ∧ 0 < ξ_cap ∧ 0 < M_min ∧
      ∀ (D L : ℕ) (δ : ℝ) (ξ : Fin r → ℝ),
        1 ≤ D →
        δ_min ≤ δ → δ < 1 →
        (1 + η) * κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (D : ℝ) ≤ (L : ℝ) →
        (∀ t : Fin r, 0 < ξ t) →
        (∀ t : Fin r, (ht : t.val + 1 < r) → (ratio_min : ℝ) * ξ t ≤ ξ ⟨t.val + 1, ht⟩) →
        (∀ t : Fin r, ξ t ≤ ξ_cap) →
        M_min ≤ ξ ⟨0, hr⟩ * (L : ℝ) →
        ∀ P : MvPolynomial (Fin r) ℚ, P ≠ 0 → P.totalDegree < D →
          ∃ j ∈ simplexR r L,
            (∑ t : Fin r, ξ t * (j t : ℝ)) - ((⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℤ) : ℝ) ≤ δ ∧
            MvPolynomial.eval (fun t => (j t : ℚ)) P ≠ 0

private lemma choose_le_two_pow_r (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have h1 : n.choose k ≤ 2 ^ n := by
    calc n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j := by
          by_cases hk : k ≤ n
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast h1

private lemma log_factorial_le_mul_log_r (N : ℕ) :
    Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  by_cases hN : N = 0
  · subst hN; simp
  have hle : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
  have h1 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N) (by exact_mod_cast hle : (N.factorial : ℝ) ≤ (N : ℝ) ^ N)
  rwa [Real.log_pow] at h1

/-- **핵심 정리 59.5 (`filtered_sheared_r_dim_contradiction_core` — 일반 차원 $r$ 전단 모순 엔진)**:
임의의 $r \ge 1$에 대해, 비공명 $r$-튜플 비둘기집 + 내부 Bohr 단체 위 다항식 비소멸(`hpoly_zf`) +
행렬식 높이 부등식(`hcontra`)이 동시에 성립하면 `False`가 도출된다! -/
private lemma filtered_sheared_r_dim_contradiction_core
    {r p s m D₁ L U_cnt C₀ ratio B Q a₀ b₀ : ℕ} {s_α : ℤ} {δ : ℝ}
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hp : p.Prime)
    (hq_prime : ∀ k, (q k).Prime) (hq_inj : Function.Injective q) (hq_ne_p : ∀ k, q k ≠ p)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (he_pos : ∀ k, 1 ≤ e k)
    (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hp_a0 : ¬ p ∣ a₀) (hp_b0 : ¬ p ∣ b₀)
    (hs_α : s_α = 1 ∨ s_α = -1)
    (hm : 1 ≤ m) (hD1 : 1 ≤ D₁) (hL_ge2 : 2 ≤ L)
    (hC0_pos : 1 ≤ C₀) (hratio_ge2 : 2 ≤ ratio) (hB_pos : 1 ≤ B)
    (hQ_ge2 : 2 ≤ Q) (hQ_lt_p : Q < p)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hpigeon : (2 * ratio) ^ (2 * r) * ((p - 1) * B ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2))
    (hξ_lt_δ : ((U_cnt * C₀ : ℕ) : ℝ) / (e ⟨0, hs⟩ : ℝ) < δ)
    (hpoly_zf : ∀ (ξ : Fin r → ℝ),
      (C₀ : ℝ) / (e ⟨0, hs⟩ : ℝ) ≤ ξ ⟨0, hr⟩ →
      (∀ t : Fin r, (ht : t.val + 1 < r) → (ratio : ℝ) * ξ t ≤ ξ ⟨t.val + 1, ht⟩) →
      (∀ t : Fin r, ξ t ≤ ((U_cnt * C₀ : ℕ) : ℝ) / (e ⟨0, hs⟩ : ℝ)) →
      ∀ P : MvPolynomial (Fin r) ℚ, P ≠ 0 → P.totalDegree < (m + D₁) + D₁ →
        ∃ j ∈ simplexR r (L - 1),
          (∑ t : Fin r, ξ t * (j t : ℝ)) - ((⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℤ) : ℝ) ≤ δ - ξ ⟨0, hr⟩ ∧
          MvPolynomial.eval (fun t => (j t : ℚ)) P ≠ 0)
    (hα_cong : QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) - 1))
    (hcontra :
      let D₀ : ℕ := m + D₁
      let K₀ : ℕ := (simplexR r D₀).card
      let K₁ : ℕ := (simplexR r D₁).card
      let N : ℕ := K₀ + K₁
      let ξ_max : ℝ := ((U_cnt * C₀ : ℕ) : ℝ) / (e ⟨0, hs⟩ : ℝ)
      let W_pos : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = 1), (e k : ℝ) * Real.log (q k : ℝ)
      let W_neg : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = -1), (e k : ℝ) * Real.log (q k : ℝ)
      let W_all : ℝ := ∑ k : Fin s, Real.log (q k : ℝ)
      let α_r : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)))
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 +
      (K₁ : ℝ) * ((ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        δ * max W_pos W_neg + δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ)) <
      (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ)) :
    False := by
  set k0 : Fin s := ⟨0, hs⟩
  set t0 : Fin r := ⟨0, hr⟩
  set D₀ : ℕ := m + D₁
  set K₀ : ℕ := (simplexR r D₀).card
  set K₁ : ℕ := (simplexR r D₁).card
  set N : ℕ := K₀ + K₁
  have hK1_pos : 1 ≤ K₁ := card_simplexR_pos hD1
  have hK0_pos : 1 ≤ K₀ := card_simplexR_pos (by omega)
  -- Step 1: Non-resonant multi-prime `r`-tuple via `exists_multi_prime_r_tuple`!
  obtain ⟨s_flip, v, d₀, d, hs_flip, hd0_lo, hd0_hi, hd_Icc,
      hv0_ge, hv_step, hv_lt, hbuck, hβ_props⟩ :=
    exists_multi_prime_r_tuple hr hs hp hq_prime hq_inj hq_ne_p hσ he_pos
      hC0_pos hratio_ge2 hB_pos hQ_ge2 hQ_lt_p hpigeon
  let σ_eff : Fin s → ℤ := fun k => s_flip * σ k
  have hσ_eff : ∀ k : Fin s, σ_eff k = 1 ∨ σ_eff k = -1 := fun k => by
    dsimp only [σ_eff]; rcases hs_flip with rfl | rfl <;> rcases hσ k with h | h <;> simp [h]
  set a₀_eff : ℕ := if s_flip = 1 then a₀ else b₀
  set b₀_eff : ℕ := if s_flip = 1 then b₀ else a₀
  have ha0e : 1 ≤ a₀_eff := by dsimp only [a₀_eff]; split_ifs <;> assumption
  have hb0e : 1 ≤ b₀_eff := by dsimp only [b₀_eff]; split_ifs <;> assumption
  have hp_a0e : ¬ p ∣ a₀_eff := by dsimp only [a₀_eff]; split_ifs <;> assumption
  have hp_b0e : ¬ p ∣ b₀_eff := by dsimp only [b₀_eff]; split_ifs <;> assumption
  have ha0b0_eq : (a₀_eff : ℝ) * (b₀_eff : ℝ) = (a₀ : ℝ) * (b₀ : ℝ) := by
    dsimp only [a₀_eff, b₀_eff]; split_ifs <;> ring
  set α_orig : ℚ := (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ)))
  set α : ℚ := (s_α : ℚ) * (a₀_eff : ℚ) / (b₀_eff : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * (e k : ℤ)))
  let β : Fin r → ℚ := fun t => (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v t k)) * (d t : ℚ) / (d₀ : ℚ)
  have hd0_pos : 0 < d₀ := by omega
  have hd_pos : ∀ t : Fin r, 0 < d t := fun t => by have := (hd_Icc t).1; omega
  have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_prime k).ne_zero
  have ha0e_ne0 : (a₀_eff : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0e_ne0 : (b₀_eff : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsα_ne0 : (s_α : ℚ) ≠ 0 := by rcases hs_α with rfl | rfl <;> norm_num
  have hα_ne0 : α ≠ 0 := by
    dsimp only [α]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero hsα_ne0 ha0e_ne0) hb0e_ne0) ?_
    exact Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_ne0 k)
  have hp_ndvd_q : ∀ k : Fin s, ¬ p ∣ q k := fun k hd =>
    hq_ne_p k ((Nat.prime_dvd_prime_iff_eq hp (hq_prime k)).mp hd).symm
  have hQ0_prod : ∀ e_vec : Fin s → ℤ, QValGe p 0 (∏ k : Fin s, (q k : ℚ) ^ (e_vec k)) := fun e_vec => by
    have hq_z : ∀ k : Fin s, QValGe p 0 ((q k : ℚ) ^ (e_vec k)) := fun k => by
      have hqinv : QValGe p 0 ((q k : ℚ)⁻¹) :=
        ⟨1, q k, hp_ndvd_q k, (hq_prime k).pos, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩
      exact QValGe_zpow_zero hp (QValGe_nat p hp (q k)) hqinv (e_vec k)
    simpa using QValGe_finset_prod hp Finset.univ (fun _ => 0) _ (fun k _ => hq_z k)
  have hα_0 : QValGe p 0 α := by
    dsimp only [α]; rw [div_eq_mul_inv]
    have h1 : QValGe p 0 ((s_α : ℚ) * (a₀_eff : ℚ)) := by
      simpa using QValGe_mul hp (QValGe_int p hp s_α) (QValGe_nat p hp a₀_eff)
    have h2 : QValGe p 0 (b₀_eff : ℚ)⁻¹ :=
      ⟨1, b₀_eff, hp_b0e, by omega, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩
    simpa using QValGe_mul hp (QValGe_mul hp h1 h2) (hQ0_prod _)
  have hα_inv0 : QValGe p 0 α⁻¹ := by
    dsimp only [α]
    rw [mul_inv, div_eq_mul_inv, mul_inv, inv_inv, ← Finset.prod_inv_distrib]
    have hprod_inv : QValGe p 0 (∏ k : Fin s, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ)))⁻¹) := by
      have heq : (∏ k : Fin s, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ)))⁻¹) =
          ∏ k : Fin s, (q k : ℚ) ^ (-(σ_eff k * (e k : ℤ))) :=
        Finset.prod_congr rfl fun k _ => (_root_.zpow_neg _ _).symm
      rw [heq]; exact hQ0_prod _
    have hs_inv : QValGe p 0 (s_α : ℚ)⁻¹ := by
      rcases hs_α with rfl | rfl
      · simpa using QValGe_nat p hp 1
      · simpa using QValGe_int p hp (-1)
    have ha_inv : QValGe p 0 (a₀_eff : ℚ)⁻¹ :=
      ⟨1, a₀_eff, hp_a0e, by omega, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩
    have hprod_mul : QValGe p 0 ((s_α : ℚ)⁻¹ * (a₀_eff : ℚ)⁻¹ * (b₀_eff : ℚ) *
        (∏ k : Fin s, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ)))⁻¹)) := by
      simpa using QValGe_mul hp (QValGe_mul hp (QValGe_mul hp hs_inv ha_inv) (QValGe_nat p hp b₀_eff)) hprod_inv
    have hcomm : ((s_α : ℚ) * (a₀_eff : ℚ))⁻¹ * (b₀_eff : ℚ) * (∏ k : Fin s, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ)))⁻¹) =
        (s_α : ℚ)⁻¹ * (a₀_eff : ℚ)⁻¹ * (b₀_eff : ℚ) * (∏ k : Fin s, ((q k : ℚ) ^ (σ_eff k * (e k : ℤ)))⁻¹) := by
      rw [mul_inv]
    simpa only [hcomm] using hprod_mul
  have hα_m : QValGe p m (α - 1) := by
    rcases hs_flip with hsf | hsf
    · have hα_eq : α = α_orig := by dsimp only [α, α_orig, a₀_eff, b₀_eff, σ_eff]; simp [hsf]
      rw [hα_eq]; exact hα_cong
    · have hα_eq : α = α_orig⁻¹ := by
        dsimp only [α, α_orig, a₀_eff, b₀_eff, σ_eff]
        have hne1 : (-1 : ℤ) ≠ 1 := by norm_num
        simp only [hsf, hne1, ↓reduceIte, neg_one_mul]
        have hs_inv : (s_α : ℚ) = (s_α : ℚ)⁻¹ := by rcases hs_α with rfl | rfl <;> norm_num
        have hprod_neg : ∏ k : Fin s, (q k : ℚ) ^ (-(σ k) * (e k : ℤ)) =
            (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun k _ => by rw [← _root_.zpow_neg, neg_mul]
        rw [hprod_neg, mul_inv, inv_div, div_eq_mul_inv (b₀ : ℚ), mul_inv, div_eq_mul_inv, ← hs_inv]; ring
      rw [hα_eq]
      have hαorig_ne0 : α_orig ≠ 0 := by
        intro h0; rw [h0, _root_.inv_zero] at hα_eq; exact hα_ne0 hα_eq
      have hsub : α_orig⁻¹ - 1 = -α_orig⁻¹ * (α_orig - 1) := by field_simp [hαorig_ne0]; ring
      rw [hsub]
      have hαorig_inv0 : QValGe p 0 α_orig⁻¹ := by rw [← hα_eq]; exact hα_0
      simpa using QValGe_mul hp (QValGe_neg hαorig_inv0) hα_cong
  -- Step 2: Frequencies `ξ t := v t k0 / e k0` and filtered sets `S`, `S'`:
  have he0_rpos : (0 : ℝ) < (e k0 : ℝ) := by exact_mod_cast he_pos k0
  set ξ_min : ℝ := (C₀ : ℝ) / (e k0 : ℝ)
  set ξ_max : ℝ := ((U_cnt * C₀ : ℕ) : ℝ) / (e k0 : ℝ)
  let ξ : Fin r → ℝ := fun t => (v t k0 : ℝ) / (e k0 : ℝ)
  have hξ_step : ∀ t : Fin r, (ht : t.val + 1 < r) → (ratio : ℝ) * ξ t ≤ ξ ⟨t.val + 1, ht⟩ := fun t ht => by
    dsimp only [ξ]
    have h1 : (ratio : ℝ) * (v t k0 : ℝ) ≤ (v ⟨t.val + 1, ht⟩ k0 : ℝ) := by exact_mod_cast hv_step t ht
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 he0_rpos.le
  have hξ0_ge : ξ_min ≤ ξ t0 := by
    dsimp only [ξ_min, ξ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hv0_ge) he0_rpos.le
  have hξ_pos : ∀ t : Fin r, 0 < ξ t := by
    have hmono : ∀ n : ℕ, (hn : n < r) → ξ_min ≤ ξ ⟨n, hn⟩ := by
      intro n; induction n with
      | zero => intro _; exact hξ0_ge
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hst := hξ_step ⟨n, by omega⟩ hn
        have hξmin_pos : 0 < ξ_min := div_pos (by exact_mod_cast hC0_pos) he0_rpos
        have hrat1 : (1 : ℝ) ≤ (ratio : ℝ) := by exact_mod_cast (by omega : 1 ≤ ratio)
        nlinarith only [hprev, hst, hξmin_pos, hrat1]
    intro t
    have hξmin_pos : 0 < ξ_min := div_pos (by exact_mod_cast hC0_pos) he0_rpos
    exact lt_of_lt_of_le hξmin_pos (hmono t.val t.isLt)
  have hξ_le_max : ∀ t : Fin r, ξ t ≤ ξ_max := fun t => by
    dsimp only [ξ, ξ_max]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hv_lt t).le) he0_rpos.le
  let i : (Fin r → ℕ) → ℤ := fun j => -⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋
  set S : Finset (Fin r → ℕ) :=
    (simplexR r L).filter (fun j =>
      (∑ t : Fin r, ξ t * (j t : ℝ)) - ((⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℤ) : ℝ) ≤ δ)
  set S' : Finset (Fin r → ℕ) :=
    (simplexR r (L - 1)).filter (fun j =>
      (∑ t : Fin r, ξ t * (j t : ℝ)) - ((⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℤ) : ℝ) ≤ δ - ξ t0)
  have hS'_sub : ∀ j ∈ S', j ∈ S := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hsim, hfr⟩
    refine Finset.mem_filter.mpr ⟨mem_simplexR.mpr (by have := mem_simplexR.mp hsim; omega), ?_⟩
    linarith only [hfr, hξ_pos t0]
  have hS'_succ_and_const : ∀ j ∈ S',
      (fun t => if t = t0 then j t + 1 else j t) ∈ S ∧
      i (fun t => if t = t0 then j t + 1 else j t) = i j := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hsim, hfr⟩
    set j' : Fin r → ℕ := fun t => if t = t0 then j t + 1 else j t
    have hsum_j' : ∑ t : Fin r, j' t = (∑ t : Fin r, j t) + 1 := by
      have h1 : ∀ t : Fin r, j' t = j t + if t = t0 then 1 else 0 := fun t => by
        dsimp only [j']; split_ifs <;> omega
      calc ∑ t : Fin r, j' t = ∑ t : Fin r, (j t + if t = t0 then 1 else 0) :=
            Finset.sum_congr rfl fun t _ => h1 t
        _ = (∑ t : Fin r, j t) + ∑ t : Fin r, (if t = t0 then 1 else 0) := Finset.sum_add_distrib
        _ = (∑ t : Fin r, j t) + 1 := by simp
    have hdot_j' : (∑ t : Fin r, ξ t * (j' t : ℝ)) = (∑ t : Fin r, ξ t * (j t : ℝ)) + ξ t0 := by
      have h1 : ∀ t : Fin r, ξ t * (j' t : ℝ) = ξ t * (j t : ℝ) + if t = t0 then ξ t0 else 0 := fun t => by
        dsimp only [j']; split_ifs with ht
        · subst ht; push_cast; ring
        · ring
      calc ∑ t : Fin r, ξ t * (j' t : ℝ)
          = ∑ t : Fin r, (ξ t * (j t : ℝ) + if t = t0 then ξ t0 else 0) :=
            Finset.sum_congr rfl fun t _ => h1 t
        _ = (∑ t : Fin r, ξ t * (j t : ℝ)) + ∑ t : Fin r, (if t = t0 then ξ t0 else 0) := Finset.sum_add_distrib
        _ = (∑ t : Fin r, ξ t * (j t : ℝ)) + ξ t0 := by simp
    set f0 : ℤ := ⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋
    have hf0_le : (f0 : ℝ) ≤ ∑ t : Fin r, ξ t * (j t : ℝ) := Int.floor_le _
    have hfl_j' : ⌊∑ t : Fin r, ξ t * (j' t : ℝ)⌋ = f0 := by
      rw [Int.floor_eq_iff, hdot_j']
      constructor
      · linarith only [hf0_le, hξ_pos t0]
      · linarith only [hfr, hδ_lt1]
    refine ⟨Finset.mem_filter.mpr ⟨mem_simplexR.mpr (by have := mem_simplexR.mp hsim; omega), ?_⟩, ?_⟩
    · rw [hfl_j', hdot_j']; linarith only [hfr]
    · dsimp only [i]; rw [hfl_j']
  -- Step 3: Nonzero minor via `exists_nonzero_minor_r_dim` + `hpoly_zf`!
  obtain ⟨T, _hT_inj, hT_mem, hM_det_ne⟩ :=
    exists_nonzero_minor_r_dim (D₀ := D₀) (D₁ := D₁) hr hα_ne0
      (fun t => (hβ_props t).1) (hβ_props t0).2.1
      hS'_sub (fun j hj => (hS'_succ_and_const j hj).1) (fun j hj => (hS'_succ_and_const j hj).2)
      (fun R hR0 hRdeg hvan => by
        obtain ⟨j, hj_sim, hj_fr, hj_ne⟩ := hpoly_zf ξ hξ0_ge hξ_step hξ_le_max R hR0 hRdeg
        exact hj_ne (hvan j (Finset.mem_filter.mpr ⟨hj_sim, hj_fr⟩)))
  set M := rectShearedRMatrix r D₀ D₁ α β i T
  -- Step 4: Lossless `p`-adic determinant valuation via `det_rect_sheared_r_padic_val_ge`!
  have hM_qval : QValGe p (K₁ * m) M.det :=
    det_rect_sheared_r_padic_val_ge hp (by omega : m + D₁ ≤ D₀) hα_ne0 hα_0 hα_inv0 hα_m
      (fun t => (hβ_props t).2.2.2.2) i T
  -- Step 5: Uniform denominator `D_bot` clearing all bottom-row entries `α^(i j) * ∏ (β t)^(j t)`!
  set posS : Finset (Fin s) := Finset.univ.filter (fun k : Fin s => σ_eff k = 1)
  set negS : Finset (Fin s) := Finset.univ.filter (fun k : Fin s => σ_eff k = -1)
  have hdisj_pn : Disjoint posS negS := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion_pn : posS ∪ negS = Finset.univ := by
    ext k; simp only [posS, negS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hσ_eff k
  set E_a0 : ℕ := ⌈ξ_max * (L : ℝ)⌉₊
  set E_pos : ℕ := ⌈(L : ℝ) / (B : ℝ)⌉₊
  let E_neg : Fin s → ℕ := fun k => ⌈δ * (e k : ℝ) + (L : ℝ) / (B : ℝ)⌉₊
  set D_bot : ℕ := a₀_eff ^ E_a0 * (∏ k ∈ posS, (q k) ^ E_pos) * (∏ k ∈ negS, (q k) ^ (E_neg k)) * d₀ ^ L
  have hD_pos : 0 < D_bot :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _)
      (Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _))
      (Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _)) (pow_pos hd0_pos _)
  have hD_entry_int : ∀ j ∈ S, ∃ z : ℤ,
      (z : ℚ) = (D_bot : ℚ) * α ^ (i j) * (∏ t : Fin r, (β t) ^ (j t)) := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hsim, hfrac⟩
    have hsum_le_L : ∑ t : Fin r, j t ≤ L := by have := mem_simplexR.mp hsim; omega
    have hdot_nn : 0 ≤ ∑ t : Fin r, ξ t * (j t : ℝ) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hξ_pos t).le (Nat.cast_nonneg _)
    set n_i : ℕ := ⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋.toNat
    have hi_eq : i j = -(n_i : ℤ) := by
      dsimp only [i, n_i]
      have hnn : 0 ≤ ⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ := Int.floor_nonneg.mpr hdot_nn
      rw [Int.toNat_of_nonneg hnn]
    have hni_le : n_i ≤ E_a0 := by
      have h1 : (n_i : ℝ) ≤ ∑ t : Fin r, ξ t * (j t : ℝ) := by
        have hnn : 0 ≤ ⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ := Int.floor_nonneg.mpr hdot_nn
        have hcast : (n_i : ℝ) = ((⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℤ) : ℝ) := by
          dsimp only [n_i]; exact_mod_cast Int.toNat_of_nonneg hnn
        rw [hcast]; exact Int.floor_le _
      have h2 : ∑ t : Fin r, ξ t * (j t : ℝ) ≤ ξ_max * (L : ℝ) := by
        calc ∑ t : Fin r, ξ t * (j t : ℝ)
            ≤ ∑ t : Fin r, ξ_max * (j t : ℝ) :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hξ_le_max t) (Nat.cast_nonneg _)
          _ = ξ_max * (∑ t : Fin r, (j t : ℝ)) := (Finset.mul_sum _ _ _).symm
          _ ≤ ξ_max * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le_L) (by positivity)
      exact_mod_cast le_trans (le_trans h1 h2) (Nat.le_ceil _)
    have hx_nn : 0 ≤ (∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ) := by
      dsimp only [i]; push_cast; linarith only [Int.floor_le (∑ t : Fin r, ξ t * (j t : ℝ))]
    have hx_le_δ : (∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ) ≤ δ := by
      dsimp only [i]; push_cast; linarith only [hfrac]
    have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
    have herr_abs : ∀ k : Fin s,
        |∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)| ≤ (L : ℝ) / (B : ℝ) := fun k => by
      calc |∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)|
          ≤ ∑ t : Fin r, |((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin r, (1 / (B : ℝ)) * (j t : ℝ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (j t) : (0 : ℝ) ≤ _)]
            exact mul_le_mul_of_nonneg_right (hbuck t k) (Nat.cast_nonneg _)
        _ = (1 / (B : ℝ)) * (∑ t : Fin r, (j t : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (B : ℝ)) * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le_L) (by positivity)
        _ = (L : ℝ) / (B : ℝ) := by ring
    have hexp_pos : ∀ k ∈ posS,
        0 ≤ (E_pos : ℤ) + (e k : ℤ) * i j + ∑ t : Fin r, v t k * (j t : ℤ) := fun k _ => by
      have hLB_le : (L : ℝ) / (B : ℝ) ≤ (E_pos : ℝ) := Nat.le_ceil _
      have herr_lo : -((L : ℝ) / (B : ℝ)) ≤ ∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ) :=
        (abs_le.mp (herr_abs k)).1
      have hterm1 : 0 ≤ (e k : ℝ) * ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) hx_nn
      have hdecomp : (e k : ℝ) * (i j : ℝ) + ∑ t : Fin r, (v t k : ℝ) * (j t : ℝ) =
          (e k : ℝ) * ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) +
          ∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ) := by
        have hsum_eq : (∑ t : Fin r, (e k : ℝ) * (ξ t * (j t : ℝ))) +
            ∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ) =
            ∑ t : Fin r, (v t k : ℝ) * (j t : ℝ) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
        rw [mul_add, Finset.mul_sum]; linarith only [hsum_eq]
      have hreal : (0 : ℝ) ≤ (E_pos : ℝ) + (e k : ℝ) * (i j : ℝ) + ∑ t : Fin r, (v t k : ℝ) * (j t : ℝ) := by
        linarith only [hdecomp, hterm1, herr_lo, hLB_le]
      exact_mod_cast hreal
    have hexp_neg : ∀ k ∈ negS,
        0 ≤ (E_neg k : ℤ) - (e k : ℤ) * i j - ∑ t : Fin r, v t k * (j t : ℤ) := fun k _ => by
      have hEneg_ge : δ * (e k : ℝ) + (L : ℝ) / (B : ℝ) ≤ (E_neg k : ℝ) := Nat.le_ceil _
      have herr_hi : ∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ) ≤ (L : ℝ) / (B : ℝ) :=
        (abs_le.mp (herr_abs k)).2
      have hterm1 : (e k : ℝ) * ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) ≤ δ * (e k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hx_le_δ (Nat.cast_nonneg (e k)); linarith only [this]
      have hdecomp : -(e k : ℝ) * (i j : ℝ) - ∑ t : Fin r, (v t k : ℝ) * (j t : ℝ) =
          -((e k : ℝ) * ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) +
            ∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)) := by
        have hsum_eq : (∑ t : Fin r, (e k : ℝ) * (ξ t * (j t : ℝ))) +
            ∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ) =
            ∑ t : Fin r, (v t k : ℝ) * (j t : ℝ) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
        rw [mul_add, Finset.mul_sum]; linarith only [hsum_eq]
      have hreal : (0 : ℝ) ≤ (E_neg k : ℝ) - (e k : ℝ) * (i j : ℝ) - ∑ t : Fin r, (v t k : ℝ) * (j t : ℝ) := by
        linarith only [hdecomp, hterm1, herr_hi, hEneg_ge]
      exact_mod_cast hreal
    let z : ℤ :=
      s_α ^ n_i * (a₀_eff : ℤ) ^ (E_a0 - n_i) * (b₀_eff : ℤ) ^ n_i *
      (∏ k ∈ posS, (q k : ℤ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + ∑ t : Fin r, v t k * (j t : ℤ)).toNat) *
      (∏ k ∈ negS, (q k : ℤ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - ∑ t : Fin r, v t k * (j t : ℤ)).toNat) *
      (∏ t : Fin r, (d t : ℤ) ^ (j t)) * (d₀ : ℤ) ^ (L - ∑ t : Fin r, j t)
    refine ⟨z, ?_⟩
    dsimp only [z, D_bot, α, β]
    have hsα_zpow : (s_α : ℚ) ^ i j = ((s_α : ℚ) ^ n_i) := by
      rw [hi_eq, _root_.zpow_neg, zpow_natCast]
      rcases hs_α with rfl | rfl
      · simp
      · rw [← inv_pow]; norm_num
    have ha0_eq : (a₀_eff : ℚ) ^ E_a0 * (a₀_eff : ℚ) ^ i j = (a₀_eff : ℚ) ^ (E_a0 - n_i) := by
      rw [hi_eq, ← zpow_natCast (a₀_eff : ℚ) E_a0, ← zpow_add₀ ha0e_ne0, ← zpow_natCast]
      congr 1; omega
    have hb0_eq : ((b₀_eff : ℚ) ^ i j)⁻¹ = (b₀_eff : ℚ) ^ n_i := by
      rw [hi_eq, _root_.zpow_neg, inv_inv, zpow_natCast]
    have hd0_eq : (d₀ : ℚ) ^ L * (∏ t : Fin r, ((d t : ℚ) / (d₀ : ℚ)) ^ (j t)) =
        (∏ t : Fin r, (d t : ℚ) ^ (j t)) * (d₀ : ℚ) ^ (L - ∑ t : Fin r, j t) := by
      have hd0_ne0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0_pos.ne'
      have hdiv_prod : (∏ t : Fin r, ((d t : ℚ) / (d₀ : ℚ)) ^ (j t)) =
          (∏ t : Fin r, (d t : ℚ) ^ (j t)) / (d₀ : ℚ) ^ (∑ t : Fin r, j t) := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun t _ => div_pow _ _ _
      rw [hdiv_prod, show (d₀ : ℚ) ^ L = (d₀ : ℚ) ^ (∑ t : Fin r, j t) * (d₀ : ℚ) ^ (L - ∑ t : Fin r, j t) by
        rw [← pow_add, Nat.add_sub_of_le hsum_le_L]]
      field_simp [hd0_ne0]
    have hprod_eq :
        (∏ k ∈ posS, (q k : ℚ) ^ E_pos) * (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
        ((∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i j *
         (∏ t : Fin r, (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v t k)) ^ (j t))) =
        (∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + ∑ t : Fin r, v t k * (j t : ℤ)).toNat) *
        (∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - ∑ t : Fin r, v t k * (j t : ℤ)).toNat) := by
      have hp1 : (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i j =
          ∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * (e k : ℤ) * i j) := by
        rw [hi_eq, _root_.zpow_neg, zpow_natCast, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k _ => by
          rw [← zpow_natCast ((q k : ℚ) ^ _), ← _root_.zpow_neg, ← _root_.zpow_mul, mul_neg]
      have hp2 : (∏ t : Fin r, (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v t k)) ^ (j t)) =
          ∏ k : Fin s, (q k : ℚ) ^ (∑ t : Fin r, σ_eff k * v t k * (j t : ℤ)) := by
        calc ∏ t : Fin r, (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v t k)) ^ (j t)
            = ∏ t : Fin r, ∏ k : Fin s, ((q k : ℚ) ^ (σ_eff k * v t k)) ^ (j t) :=
              Finset.prod_congr rfl fun t _ => (Finset.prod_pow _ _ _).symm
          _ = ∏ k : Fin s, ∏ t : Fin r, ((q k : ℚ) ^ (σ_eff k * v t k)) ^ (j t) := Finset.prod_comm
          _ = ∏ k : Fin s, ∏ t : Fin r, (q k : ℚ) ^ (σ_eff k * v t k * (j t : ℤ)) :=
              Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun t _ => by
                rw [← zpow_natCast ((q k : ℚ) ^ _), ← _root_.zpow_mul]
          _ = ∏ k : Fin s, (q k : ℚ) ^ (∑ t : Fin r, σ_eff k * v t k * (j t : ℤ)) := by
              refine Finset.prod_congr rfl fun k _ => ?_
              have hzp : ∀ (T : Finset (Fin r)) (f : Fin r → ℤ),
                  (∏ t ∈ T, (q k : ℚ) ^ (f t)) = (q k : ℚ) ^ (∑ t ∈ T, f t) := fun T f => by
                induction T using Finset.induction_on with
                | empty => simp
                | insert a s' ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (hq_ne0 k)]
              exact hzp Finset.univ _
      rw [hp1, hp2, ← Finset.prod_mul_distrib]
      have hsplit_univ : ∀ f_q : Fin s → ℚ, (∏ k : Fin s, f_q k) =
          (∏ k ∈ posS, f_q k) * (∏ k ∈ negS, f_q k) := fun f_q => by
        rw [← Finset.prod_union hdisj_pn, hunion_pn]
      rw [hsplit_univ]
      have hpos_m : (∏ k ∈ posS, (q k : ℚ) ^ E_pos) *
          (∏ k ∈ posS, (q k : ℚ) ^ (σ_eff k * (e k : ℤ) * i j) *
            (q k : ℚ) ^ (∑ t : Fin r, σ_eff k * v t k * (j t : ℤ))) =
          ∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + ∑ t : Fin r, v t k * (j t : ℤ)).toNat := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hσk : σ_eff k = 1 := (Finset.mem_filter.mp hk).2
        simp only [hσk, one_mul]
        rw [← zpow_natCast (q k : ℚ) E_pos, ← zpow_add₀ (hq_ne0 k), ← zpow_add₀ (hq_ne0 k), ← zpow_natCast]
        congr 1; have hnn := hexp_pos k hk; omega
      have hneg_m : (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
          (∏ k ∈ negS, (q k : ℚ) ^ (σ_eff k * (e k : ℤ) * i j) *
            (q k : ℚ) ^ (∑ t : Fin r, σ_eff k * v t k * (j t : ℤ))) =
          ∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - ∑ t : Fin r, v t k * (j t : ℤ)).toNat := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hσk : σ_eff k = -1 := (Finset.mem_filter.mp hk).2
        have hsum_neg : (∑ t : Fin r, σ_eff k * v t k * (j t : ℤ)) = -(∑ t : Fin r, v t k * (j t : ℤ)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => by rw [hσk]; ring
        rw [hsum_neg, hσk, neg_one_mul, neg_mul, ← zpow_natCast (q k : ℚ) (E_neg k),
            ← zpow_add₀ (hq_ne0 k), ← zpow_add₀ (hq_ne0 k), ← zpow_natCast]
        congr 1; have hnn := hexp_neg k hk; omega
      calc _ = ((∏ k ∈ posS, (q k : ℚ) ^ E_pos) *
                (∏ k ∈ posS, (q k : ℚ) ^ (σ_eff k * (e k : ℤ) * i j) *
                  (q k : ℚ) ^ (∑ t : Fin r, σ_eff k * v t k * (j t : ℤ)))) *
               ((∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
                (∏ k ∈ negS, (q k : ℚ) ^ (σ_eff k * (e k : ℤ) * i j) *
                  (q k : ℚ) ^ (∑ t : Fin r, σ_eff k * v t k * (j t : ℤ)))) := by ring
        _ = _ := by rw [hpos_m, hneg_m]
    have hβ_prod_split : (∏ t : Fin r, ((∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v t k)) * (d t : ℚ) / (d₀ : ℚ)) ^ (j t)) =
        (∏ t : Fin r, (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v t k)) ^ (j t)) *
        (∏ t : Fin r, ((d t : ℚ) / (d₀ : ℚ)) ^ (j t)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => by rw [mul_div_assoc, mul_pow]
    push_cast
    rw [mul_zpow, div_zpow, mul_zpow, hβ_prod_split]
    calc _ = (s_α : ℚ) ^ n_i * (a₀_eff : ℚ) ^ (E_a0 - n_i) * (b₀_eff : ℚ) ^ n_i *
              ((∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + ∑ t : Fin r, v t k * (j t : ℤ)).toNat) *
               (∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - ∑ t : Fin r, v t k * (j t : ℤ)).toNat)) *
              ((∏ t : Fin r, (d t : ℚ) ^ (j t)) * (d₀ : ℚ) ^ (L - ∑ t : Fin r, j t)) := by ring
      _ = ((s_α : ℚ) ^ i j) * ((a₀_eff : ℚ) ^ E_a0 * (a₀_eff : ℚ) ^ i j) * ((b₀_eff : ℚ) ^ i j)⁻¹ *
              ((∏ k ∈ posS, (q k : ℚ) ^ E_pos) * (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
                ((∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * (e k : ℤ))) ^ i j *
                 (∏ t : Fin r, (∏ k : Fin s, (q k : ℚ) ^ (σ_eff k * v t k)) ^ (j t)))) *
              ((d₀ : ℚ) ^ L * (∏ t : Fin r, ((d t : ℚ) / (d₀ : ℚ)) ^ (j t))) := by
          rw [hsα_zpow, ha0_eq, hb0_eq, hprod_eq, hd0_eq]
      _ = _ := by rw [div_eq_mul_inv ((s_α : ℚ) ^ i j * (a₀_eff : ℚ) ^ i j)]; ring
  -- Build integer matrix `M_int` obtained by scaling the `K₁` bottom rows by `D_bot`!
  let entryInt : RowR r D₀ D₁ → ℤ := fun c => Classical.choose (hD_entry_int (T c) (hT_mem c))
  have hentryInt_eq : ∀ c : RowR r D₀ D₁,
      (entryInt c : ℚ) = (D_bot : ℚ) * α ^ (i (T c)) * (∏ t : Fin r, (β t) ^ (T c t)) := fun c =>
    Classical.choose_spec (hD_entry_int (T c) (hT_mem c))
  let M_int : Matrix (RowR r D₀ D₁) (RowR r D₀ D₁) ℤ := fun row col =>
    match row with
    | Sum.inl k => ∏ t : Fin r, ((T col t).choose (k.val t) : ℤ)
    | Sum.inr k => (∏ t : Fin r, ((T col t).choose (k.val t) : ℤ)) * entryInt col
  have hMint_det : (M_int.det : ℚ) = (D_bot : ℚ) ^ K₁ * M.det := by
    let scale : RowR r D₀ D₁ → ℚ := fun row => match row with | Sum.inl _ => 1 | Sum.inr _ => (D_bot : ℚ)
    have hM_eq : (Int.castRingHom ℚ).mapMatrix M_int = Matrix.of (fun row col => scale row * M row col) := by
      ext row col
      change ((M_int row col : ℤ) : ℚ) = scale row * M row col
      cases row with
      | inl k => simp [M_int, scale, M, rectShearedRMatrix]
      | inr k =>
        simp only [M_int, scale, M, rectShearedRMatrix, Int.cast_mul, Int.cast_prod, Int.cast_natCast, hentryInt_eq]
        ring
    have hdet_scale : (M_int.det : ℚ) = (∏ row : RowR r D₀ D₁, scale row) * M.det := by
      change (Int.castRingHom ℚ) M_int.det = _
      rw [RingHom.map_det (Int.castRingHom ℚ) M_int, hM_eq, ← Matrix.det_transpose]
      have hT : (Matrix.of (fun row col => scale row * M row col))ᵀ = Matrix.of (fun col row => scale row * Mᵀ col row) := rfl
      rw [hT, Matrix.det_mul_row, Matrix.det_transpose]
    have hprod_scale : ∏ row : RowR r D₀ D₁, scale row = (D_bot : ℚ) ^ K₁ := by
      rw [Fintype.prod_sum_type]
      simp [scale, K₁]
    rw [hdet_scale, hprod_scale]
  -- Step 6: `p^(K₁ * m) ∣ M_int.det` and `M_int.det ≠ 0` → `K₁ * m * log p ≤ log |M_int.det|`!
  have hMint_ne0 : M_int.det ≠ 0 := by
    intro h0
    have hD_ne0 : (D_bot : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hq0 : (D_bot : ℚ) ^ K₁ * M.det = 0 := by rw [← hMint_det, h0]; simp
    exact hM_det_ne ((mul_eq_zero.mp hq0).resolve_left (pow_ne_zero _ hD_ne0))
  have hp_dvd_det : (p : ℤ) ^ (K₁ * m) ∣ M_int.det := by
    have hq_det : QValGe p (K₁ * m) (M_int.det : ℚ) := by
      rw [hMint_det]
      have hD_q0 : QValGe p 0 ((D_bot : ℚ) ^ K₁) := by simpa using QValGe_pow hp (QValGe_nat p hp D_bot) K₁
      simpa using QValGe_mul hp hD_q0 hM_qval
    exact int_dvd_of_QValGe hp hq_det
  have hlow_log : (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) ≤ Real.log |(M_int.det : ℝ)| := by
    have hnat_dvd : p ^ (K₁ * m) ∣ M_int.det.natAbs := by
      have h1 : ((p ^ (K₁ * m) : ℕ) : ℤ) ∣ M_int.det := by simpa using hp_dvd_det
      exact Int.natCast_dvd.mp h1
    have hle : p ^ (K₁ * m) ≤ M_int.det.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hMint_ne0) hnat_dvd
    have hle_r : ((p : ℝ) ^ (K₁ * m)) ≤ |(M_int.det : ℝ)| := by
      have hna : ((M_int.det.natAbs : ℕ) : ℝ) = |(M_int.det : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← hna]; exact_mod_cast hle
    have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hle_r
    rw [Real.log_pow, Nat.cast_mul] at h1; exact h1
  -- Step 7: Archimedean upper bound on `log |M_int.det|`!
  set W_B_eff : ℝ := ∑ k ∈ negS, (e k : ℝ) * Real.log (q k : ℝ)
  set W_pos_orig : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = 1), (e k : ℝ) * Real.log (q k : ℝ)
  set W_neg_orig : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = -1), (e k : ℝ) * Real.log (q k : ℝ)
  have hWB_eff_le : W_B_eff ≤ max W_pos_orig W_neg_orig := by
    rcases hs_flip with hsf | hsf
    · have heq : negS = Finset.univ.filter (fun k : Fin s => σ k = -1) := by ext k; simp [negS, σ_eff, hsf]
      dsimp only [W_B_eff]; rw [heq]; exact le_max_right _ _
    · have heq : negS = Finset.univ.filter (fun k : Fin s => σ k = 1) := by ext k; simp [negS, σ_eff, hsf]
      dsimp only [W_B_eff]; rw [heq]; exact le_max_left _ _
  set W_all : ℝ := ∑ k : Fin s, Real.log (q k : ℝ)
  set α_r_orig : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)))
  set α_r : ℝ := (a₀_eff : ℝ) / (b₀_eff : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * (e k : ℤ)))
  have hα_r_pos : 0 < α_r :=
    mul_pos (div_pos (by exact_mod_cast ha0e) (by exact_mod_cast hb0e))
      (Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _)
  have habs_log_α : |Real.log α_r| = |Real.log α_r_orig| := by
    rcases hs_flip with hsf | hsf
    · have heq : α_r = α_r_orig := by dsimp only [α_r, α_r_orig, a₀_eff, b₀_eff, σ_eff]; simp [hsf]
      rw [heq]
    · have heq : α_r = α_r_orig⁻¹ := by
        dsimp only [α_r, α_r_orig, a₀_eff, b₀_eff, σ_eff]
        have hne : (-1 : ℤ) ≠ 1 := by norm_num
        simp only [hsf, hne, ↓reduceIte, neg_one_mul]
        rw [mul_inv, inv_div, ← Finset.prod_inv_distrib]
        have hneg : ∏ k : Fin s, ((q k : ℝ) ^ (σ k * (e k : ℤ)))⁻¹ =
            ∏ k : Fin s, (q k : ℝ) ^ (-(σ k) * (e k : ℤ)) :=
          Finset.prod_congr rfl fun k _ => by rw [← _root_.zpow_neg, neg_mul]
        rw [hneg]
      rw [heq, Real.log_inv, abs_neg]
  set B_bot : ℝ := (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * max W_pos_orig W_neg_orig + δ * |Real.log α_r_orig| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ)
  have hentry_bd : ∀ c : RowR r D₀ D₁, |(entryInt c : ℝ)| ≤ Real.exp B_bot := fun c => by
    set j : Fin r → ℕ := T c
    have hj_mem : j ∈ S := hT_mem c
    rcases Finset.mem_filter.mp hj_mem with ⟨hsim, hfrac⟩
    have hsum_le_L : ∑ t : Fin r, j t ≤ L := by have := mem_simplexR.mp hsim; omega
    have hprod_q_e_pos : 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * (e k : ℤ)) :=
      Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
    have hprod_q_v_pos : ∀ t : Fin r, 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v t k) := fun t =>
      Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
    let β_r : Fin r → ℝ := fun t => (∏ k : Fin s, (q k : ℝ) ^ (σ_eff k * v t k)) * (d t : ℝ) / (d₀ : ℝ)
    have hβ_rpos : ∀ t : Fin r, 0 < β_r t := fun t =>
      div_pos (mul_pos (hprod_q_v_pos t) (by exact_mod_cast hd_pos t)) (by exact_mod_cast hd0_pos)
    have heq_r : |(entryInt c : ℝ)| =
        (D_bot : ℝ) * α_r ^ (i j) * (∏ t : Fin r, (β_r t) ^ (j t)) := by
      have hq_cast : ((entryInt c : ℚ) : ℝ) = ((D_bot : ℚ) * α ^ (i j) * (∏ t : Fin r, (β t) ^ (j t)) : ℚ) :=
        congrArg (Rat.cast : ℚ → ℝ) (hentryInt_eq c)
      have hα_abs : |(α : ℝ)| = α_r := by
        dsimp only [α, α_r]; push_cast
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by exact_mod_cast ha0e : (0 : ℝ) < (a₀_eff : ℝ)),
            abs_of_pos (by exact_mod_cast hb0e : (0 : ℝ) < (b₀_eff : ℝ)),
            abs_of_pos hprod_q_e_pos]
        have hsα_abs : |(s_α : ℝ)| = 1 := by rcases hs_α with rfl | rfl <;> norm_num
        rw [hsα_abs, one_mul]
      have hβ_abs : ∀ t : Fin r, |(β t : ℝ)| = β_r t := fun t => by
        dsimp only [β, β_r]; push_cast; exact abs_of_pos (hβ_rpos t)
      have hlhs : ((entryInt c : ℚ) : ℝ) = (entryInt c : ℝ) := by simp
      rw [hlhs] at hq_cast
      rw [hq_cast]; push_cast
      rw [abs_mul, abs_mul, abs_of_pos (by exact_mod_cast hD_pos : (0 : ℝ) < (D_bot : ℝ)),
          abs_zpow, hα_abs, Finset.abs_prod]
      congr 1; refine Finset.prod_congr rfl fun t _ => by rw [abs_pow, hβ_abs t]
    have hentry_pos : 0 < |(entryInt c : ℝ)| := by
      rw [heq_r]
      exact mul_pos (mul_pos (by exact_mod_cast hD_pos) (zpow_pos hα_r_pos _))
        (Finset.prod_pos fun t _ => pow_pos (hβ_rpos t) _)
    rw [← Real.log_le_iff_le_exp hentry_pos]
    have hlog_eq : Real.log |(entryInt c : ℝ)| =
        ((E_a0 : ℝ) + (i j : ℝ)) * Real.log (a₀_eff : ℝ) + (-(i j : ℝ)) * Real.log (b₀_eff : ℝ) +
        (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
        (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) +
        ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) *
          (∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
        (∑ k : Fin s, (σ_eff k : ℝ) *
          (∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)) * Real.log (q k : ℝ)) +
        ((∑ t : Fin r, (j t : ℝ) * Real.log (d t : ℝ)) +
          ((L : ℝ) - ∑ t : Fin r, (j t : ℝ)) * Real.log (d₀ : ℝ)) := by
      rw [heq_r]
      have hD_rpos : (0 : ℝ) < (D_bot : ℝ) := by exact_mod_cast hD_pos
      have hprodβ_pos : 0 < ∏ t : Fin r, (β_r t) ^ (j t) := Finset.prod_pos fun t _ => pow_pos (hβ_rpos t) _
      rw [Real.log_mul (mul_pos hD_rpos (zpow_pos hα_r_pos _)).ne' hprodβ_pos.ne',
          Real.log_mul hD_rpos.ne' (zpow_pos hα_r_pos _).ne',
          Real.log_zpow, Real.log_prod (fun t _ => (pow_pos (hβ_rpos t) _).ne')]
      have hlogD : Real.log (D_bot : ℝ) =
          (E_a0 : ℝ) * Real.log (a₀_eff : ℝ) +
          (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
          (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) +
          (L : ℝ) * Real.log (d₀ : ℝ) := by
        dsimp only [D_bot]; push_cast
        have h1 : (0 : ℝ) < (a₀_eff : ℝ) ^ E_a0 := pow_pos (by exact_mod_cast ha0e) _
        have h2 : (0 : ℝ) < ∏ k ∈ posS, (q k : ℝ) ^ E_pos := Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast (hq_prime k).pos) _
        have h3 : (0 : ℝ) < ∏ k ∈ negS, (q k : ℝ) ^ E_neg k := Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast (hq_prime k).pos) _
        have h4 : (0 : ℝ) < (d₀ : ℝ) ^ L := pow_pos (by exact_mod_cast hd0_pos) _
        rw [Real.log_mul (mul_pos (mul_pos h1 h2) h3).ne' h4.ne',
            Real.log_mul (mul_pos h1 h2).ne' h3.ne',
            Real.log_mul h1.ne' h2.ne', Real.log_pow, Real.log_pow,
            Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast (hq_prime k).pos) _).ne'),
            Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        simp only [Real.log_pow]
      have hlogα : Real.log α_r =
          Real.log (a₀_eff : ℝ) - Real.log (b₀_eff : ℝ) +
          ∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) := by
        dsimp only [α_r]
        rw [Real.log_mul (div_pos (by exact_mod_cast ha0e) (by exact_mod_cast hb0e)).ne' hprod_q_e_pos.ne',
            Real.log_div (by exact_mod_cast (by omega : a₀_eff ≠ 0)) (by exact_mod_cast (by omega : b₀_eff ≠ 0)),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
      have hlogβ : ∀ t : Fin r, Real.log ((β_r t) ^ (j t)) =
          (j t : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ)) +
          (j t : ℝ) * Real.log (d t : ℝ) - (j t : ℝ) * Real.log (d₀ : ℝ) := fun t => by
        rw [Real.log_pow]
        dsimp only [β_r]
        rw [Real.log_div (mul_pos (hprod_q_v_pos t) (by exact_mod_cast hd_pos t)).ne' (by exact_mod_cast hd0_pos.ne'),
            Real.log_mul (hprod_q_v_pos t).ne' (by exact_mod_cast (hd_pos t).ne'),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        have hsum_eq : ∑ k : Fin s, Real.log ((q k : ℝ) ^ (σ_eff k * v t k)) =
            ∑ k : Fin s, (σ_eff k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ) :=
          Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
        rw [hsum_eq]; ring
      have hsum_logβ : ∑ t : Fin r, Real.log ((β_r t) ^ (j t)) =
          (∑ t : Fin r, (j t : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ))) +
          (∑ t : Fin r, (j t : ℝ) * Real.log (d t : ℝ)) - (∑ t : Fin r, (j t : ℝ)) * Real.log (d₀ : ℝ) := by
        calc ∑ t : Fin r, Real.log ((β_r t) ^ (j t))
            = ∑ t : Fin r, ((j t : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ)) +
                (j t : ℝ) * Real.log (d t : ℝ) - (j t : ℝ) * Real.log (d₀ : ℝ)) :=
              Finset.sum_congr rfl fun t _ => hlogβ t
          _ = (∑ t : Fin r, (j t : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ))) +
              (∑ t : Fin r, (j t : ℝ) * Real.log (d t : ℝ)) - ∑ t : Fin r, (j t : ℝ) * Real.log (d₀ : ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          _ = _ := by rw [Finset.sum_mul]
      rw [hlogD, hlogα, hsum_logβ]
      have hsum_split :
          (i j : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
          (∑ t : Fin r, (j t : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ))) =
          ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) *
            (∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
          (∑ k : Fin s, (σ_eff k : ℝ) *
            (∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)) * Real.log (q k : ℝ)) := by
        have hswap : (∑ t : Fin r, (j t : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ))) =
            ∑ k : Fin s, (σ_eff k : ℝ) * (∑ t : Fin r, (v t k : ℝ) * (j t : ℝ)) * Real.log (q k : ℝ) := by
          calc ∑ t : Fin r, (j t : ℝ) * (∑ k : Fin s, (σ_eff k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ))
              = ∑ t : Fin r, ∑ k : Fin s, (j t : ℝ) * ((σ_eff k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ)) :=
                Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
            _ = ∑ k : Fin s, ∑ t : Fin r, (j t : ℝ) * ((σ_eff k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ)) :=
                Finset.sum_comm
            _ = ∑ k : Fin s, (σ_eff k : ℝ) * (∑ t : Fin r, (v t k : ℝ) * (j t : ℝ)) * Real.log (q k : ℝ) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun t _ => by ring
        rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hinner : (∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)) =
            (∑ t : Fin r, (v t k : ℝ) * (j t : ℝ)) - (e k : ℝ) * (∑ t : Fin r, ξ t * (j t : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [hinner]; ring
      linarith only [hsum_split]
    rw [hlog_eq]
    -- Bound each of the 5 groups!
    have hlog_a0e_nn : 0 ≤ Real.log (a₀_eff : ℝ) := Real.log_nonneg (by exact_mod_cast ha0e)
    have hlog_b0e_nn : 0 ≤ Real.log (b₀_eff : ℝ) := Real.log_nonneg (by exact_mod_cast hb0e)
    have hlog_q_nn : ∀ k : Fin s, 0 ≤ Real.log (q k : ℝ) := fun k =>
      Real.log_nonneg (by exact_mod_cast (hq_prime k).one_lt.le)
    have hdot_nn : 0 ≤ ∑ t : Fin r, ξ t * (j t : ℝ) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hξ_pos t).le (Nat.cast_nonneg _)
    have hfl_nn : (0 : ℝ) ≤ (⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr hdot_nn
    have hfl_le_Ea0 : (⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℝ) ≤ (E_a0 : ℝ) := by
      have h1 : (⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℝ) ≤ ∑ t : Fin r, ξ t * (j t : ℝ) := Int.floor_le _
      have h2 : ∑ t : Fin r, ξ t * (j t : ℝ) ≤ ξ_max * (L : ℝ) := by
        calc ∑ t : Fin r, ξ t * (j t : ℝ)
            ≤ ∑ t : Fin r, ξ_max * (j t : ℝ) :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hξ_le_max t) (Nat.cast_nonneg _)
          _ = ξ_max * (∑ t : Fin r, (j t : ℝ)) := (Finset.mul_sum _ _ _).symm
          _ ≤ ξ_max * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le_L) (by positivity)
      exact le_trans (le_trans h1 h2) (Nat.le_ceil _)
    have hEa0_le : (E_a0 : ℝ) ≤ ξ_max * (L : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hlog_a0b0 : Real.log (a₀_eff : ℝ) + Real.log (b₀_eff : ℝ) = Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
      rw [← Real.log_mul (by exact_mod_cast (by omega : a₀_eff ≠ 0)) (by exact_mod_cast (by omega : b₀_eff ≠ 0)),
          ha0b0_eq]
    have hgrp1 : ((E_a0 : ℝ) + (i j : ℝ)) * Real.log (a₀_eff : ℝ) + (-(i j : ℝ)) * Real.log (b₀_eff : ℝ) ≤
        (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
      have hi_neg : -(i j : ℝ) = (⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℝ) := by dsimp only [i]; push_cast; ring
      rw [hi_neg]
      have h1 : ((E_a0 : ℝ) + (i j : ℝ)) * Real.log (a₀_eff : ℝ) ≤ (E_a0 : ℝ) * Real.log (a₀_eff : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hi_neg, hfl_nn]) hlog_a0e_nn
      have h2 : (⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℝ) * Real.log (b₀_eff : ℝ) ≤
          (E_a0 : ℝ) * Real.log (b₀_eff : ℝ) := mul_le_mul_of_nonneg_right hfl_le_Ea0 hlog_b0e_nn
      have h3 : (E_a0 : ℝ) * (Real.log (a₀_eff : ℝ) + Real.log (b₀_eff : ℝ)) ≤
          (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
        rw [hlog_a0b0]; exact mul_le_mul_of_nonneg_right hEa0_le (by linarith only [hlog_a0e_nn, hlog_b0e_nn, hlog_a0b0])
      linarith only [h1, h2, h3]
    have hgrp2 : (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
        (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) ≤
        δ * max W_pos_orig W_neg_orig + ((L : ℝ) / (B : ℝ) + 1) * W_all := by
      have hEpos_le : (E_pos : ℝ) ≤ (L : ℝ) / (B : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hEneg_le : ∀ k : Fin s, (E_neg k : ℝ) ≤ δ * (e k : ℝ) + (L : ℝ) / (B : ℝ) + 1 := fun k => by
        have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ δ * (e k : ℝ) + (L : ℝ) / (B : ℝ) by positivity)).le
        linarith only [this]
      have hpos_bd : ∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ) ≤
          ((L : ℝ) / (B : ℝ) + 1) * ∑ k ∈ posS, Real.log (q k : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right hEpos_le (hlog_q_nn k)
      have hneg_bd : ∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ) ≤
          δ * W_B_eff + ((L : ℝ) / (B : ℝ) + 1) * ∑ k ∈ negS, Real.log (q k : ℝ) := by
        calc ∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)
            ≤ ∑ k ∈ negS, (δ * (e k : ℝ) + ((L : ℝ) / (B : ℝ) + 1)) * Real.log (q k : ℝ) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by linarith only [hEneg_le k]) (hlog_q_nn k)
          _ = (∑ k ∈ negS, δ * ((e k : ℝ) * Real.log (q k : ℝ))) +
              (∑ k ∈ negS, ((L : ℝ) / (B : ℝ) + 1) * Real.log (q k : ℝ)) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = δ * W_B_eff + ((L : ℝ) / (B : ℝ) + 1) * ∑ k ∈ negS, Real.log (q k : ℝ) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hWall_split : (∑ k ∈ posS, Real.log (q k : ℝ)) + (∑ k ∈ negS, Real.log (q k : ℝ)) = W_all := by
        rw [← Finset.sum_union hdisj_pn, hunion_pn]
      have hdist_W : ((L : ℝ) / (B : ℝ) + 1) * (∑ k ∈ posS, Real.log (q k : ℝ)) +
          ((L : ℝ) / (B : ℝ) + 1) * (∑ k ∈ negS, Real.log (q k : ℝ)) = ((L : ℝ) / (B : ℝ) + 1) * W_all := by
        rw [← mul_add, hWall_split]
      have hδW : δ * W_B_eff ≤ δ * max W_pos_orig W_neg_orig :=
        mul_le_mul_of_nonneg_left hWB_eff_le hδ_pos.le
      linarith only [hpos_bd, hneg_bd, hdist_W, hδW]
    have hgrp3 : ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) *
        (∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) ≤
        δ * |Real.log α_r_orig| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
      have hx_nn : 0 ≤ (∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ) := by
        dsimp only [i]; push_cast; linarith only [Int.floor_le (∑ t : Fin r, ξ t * (j t : ℝ))]
      have hx_le : (∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ) ≤ δ := by
        dsimp only [i]; push_cast; linarith only [hfrac]
      have hsum_eq : ∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) =
          Real.log α_r - (Real.log (a₀_eff : ℝ) - Real.log (b₀_eff : ℝ)) := by
        have hlogα : Real.log α_r =
            Real.log (a₀_eff : ℝ) - Real.log (b₀_eff : ℝ) +
            ∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) := by
          dsimp only [α_r]
          rw [Real.log_mul (div_pos (by exact_mod_cast ha0e) (by exact_mod_cast hb0e)).ne' hprod_q_e_pos.ne',
              Real.log_div (by exact_mod_cast (by omega : a₀_eff ≠ 0)) (by exact_mod_cast (by omega : b₀_eff ≠ 0)),
              Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
          congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
        linarith only [hlogα]
      have hsum_le : ∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) ≤
          |Real.log α_r_orig| + Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
        rw [hsum_eq, ← habs_log_α]
        have h1 : Real.log α_r ≤ |Real.log α_r| := le_abs_self _
        linarith only [h1, hlog_a0e_nn, hlog_b0e_nn, hlog_a0b0]
      have hpos_rhs : 0 ≤ |Real.log α_r_orig| + Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
        have := abs_nonneg (Real.log α_r_orig)
        linarith only [this, hlog_a0e_nn, hlog_b0e_nn, hlog_a0b0]
      calc ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) *
            (∑ k : Fin s, (σ_eff k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ))
          ≤ ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) *
            (|Real.log α_r_orig| + Real.log ((a₀ : ℝ) * (b₀ : ℝ))) := mul_le_mul_of_nonneg_left hsum_le hx_nn
        _ ≤ δ * (|Real.log α_r_orig| + Real.log ((a₀ : ℝ) * (b₀ : ℝ))) := mul_le_mul_of_nonneg_right hx_le hpos_rhs
        _ = δ * |Real.log α_r_orig| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
    have hgrp4 : (∑ k : Fin s, (σ_eff k : ℝ) *
        (∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)) * Real.log (q k : ℝ)) ≤
        ((L : ℝ) / (B : ℝ)) * W_all := by
      have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      calc _ ≤ ∑ k : Fin s, ((L : ℝ) / (B : ℝ)) * Real.log (q k : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have herr : |∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)| ≤ (L : ℝ) / (B : ℝ) := by
              calc |∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)|
                  ≤ ∑ t : Fin r, |((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ t : Fin r, (1 / (B : ℝ)) * (j t : ℝ) := by
                    refine Finset.sum_le_sum fun t _ => ?_
                    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (j t) : (0 : ℝ) ≤ _)]
                    exact mul_le_mul_of_nonneg_right (hbuck t k) (Nat.cast_nonneg _)
                _ = (1 / (B : ℝ)) * (∑ t : Fin r, (j t : ℝ)) := (Finset.mul_sum _ _ _).symm
                _ ≤ (1 / (B : ℝ)) * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le_L) (by positivity)
                _ = (L : ℝ) / (B : ℝ) := by ring
            have hσabs : |(σ_eff k : ℝ)| = 1 := by rcases hσ_eff k with h | h <;> rw [h] <;> norm_num
            have hle1 : (σ_eff k : ℝ) * (∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)) ≤ (L : ℝ) / (B : ℝ) := by
              calc _ ≤ |(σ_eff k : ℝ) * (∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ))| := le_abs_self _
                _ = |∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)| := by rw [abs_mul, hσabs, one_mul]
                _ ≤ (L : ℝ) / (B : ℝ) := herr
            exact mul_le_mul_of_nonneg_right hle1 (hlog_q_nn k)
        _ = ((L : ℝ) / (B : ℝ)) * W_all := (Finset.mul_sum _ _ _).symm
    have hgrp5 : (∑ t : Fin r, (j t : ℝ) * Real.log (d t : ℝ)) +
        ((L : ℝ) - ∑ t : Fin r, (j t : ℝ)) * Real.log (d₀ : ℝ) ≤ (L : ℝ) * Real.log (Q : ℝ) := by
      have hlogd : ∀ t : Fin r, Real.log (d t : ℝ) ≤ Real.log (Q : ℝ) := fun t =>
        Real.log_le_log (by exact_mod_cast hd_pos t) (by exact_mod_cast (hd_Icc t).2)
      have hlogd0 : Real.log (d₀ : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log (by exact_mod_cast hd0_pos) (by exact_mod_cast hd0_hi)
      have hsum_le : (∑ t : Fin r, (j t : ℝ)) ≤ (L : ℝ) := by exact_mod_cast hsum_le_L
      have h1 : ∑ t : Fin r, (j t : ℝ) * Real.log (d t : ℝ) ≤ (∑ t : Fin r, (j t : ℝ)) * Real.log (Q : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hlogd t) (Nat.cast_nonneg _)
      have h2 : ((L : ℝ) - ∑ t : Fin r, (j t : ℝ)) * Real.log (d₀ : ℝ) ≤
          ((L : ℝ) - ∑ t : Fin r, (j t : ℝ)) * Real.log (Q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogd0 (by linarith only [hsum_le])
      linarith only [h1, h2]
    dsimp only [B_bot]
    have h2L : (L : ℝ) / (B : ℝ) + ((L : ℝ) / (B : ℝ) + 1) = 2 * (L : ℝ) / (B : ℝ) + 1 := by ring
    linarith only [hgrp1, hgrp2, hgrp3, hgrp4, hgrp5,
      show ((L : ℝ) / (B : ℝ) + 1) * W_all + ((L : ℝ) / (B : ℝ)) * W_all = (2 * (L : ℝ) / (B : ℝ) + 1) * W_all by ring]
  -- Bound `|M_int.det| ≤ N! * (2^L)^N * (exp B_bot)^K₁` via Leibniz expansion!
  have hcard_row : Fintype.card (RowR r D₀ D₁) = N := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hdet_le : |(M_int.det : ℝ)| ≤ (N.factorial : ℝ) * ((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁ := by
    have hdet_r : (M_int.det : ℝ) =
        ∑ σ : Equiv.Perm (RowR r D₀ D₁),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ row : RowR r D₀ D₁, (M_int (σ row) row : ℝ)) := by
      rw [Matrix.det_apply]; push_cast
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet_r]
    have hterm_le : ∀ σ : Equiv.Perm (RowR r D₀ D₁),
        |((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ row : RowR r D₀ D₁, (M_int (σ row) row : ℝ))| ≤
          ((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁ := fun σ => by
      rw [abs_mul]
      have hsign1 : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
      rw [hsign1, one_mul, Finset.abs_prod]
      have hreindex : (∏ row : RowR r D₀ D₁, |(M_int (σ row) row : ℝ)|) =
          ∏ row : RowR r D₀ D₁, |(M_int row (σ.symm row) : ℝ)| :=
        (Equiv.prod_comp σ.symm (fun i => |(M_int (σ i) i : ℝ)|)).symm.trans
          (Finset.prod_congr rfl fun row _ => by simp)
      rw [hreindex, Fintype.prod_sum_type]
      have hbinom_bd : ∀ (col : RowR r D₀ D₁) (k : Fin r → ℕ),
          |∏ t : Fin r, ((T col t).choose (k t) : ℝ)| ≤ (2 : ℝ) ^ L := fun col k => by
        have hj_sum : ∑ t : Fin r, T col t ≤ L := by
          have := mem_simplexR.mp (Finset.mem_filter.mp (hT_mem col)).1; omega
        rw [abs_of_nonneg (Finset.prod_nonneg fun t _ => Nat.cast_nonneg _)]
        calc ∏ t : Fin r, ((T col t).choose (k t) : ℝ)
            ≤ ∏ t : Fin r, (2 : ℝ) ^ (T col t) :=
              Finset.prod_le_prod₀ (fun t _ => Nat.cast_nonneg _) (fun t _ => choose_le_two_pow_r _ _)
          _ = (2 : ℝ) ^ (∑ t : Fin r, T col t) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hj_sum
      have htop : (∏ k : {k // k ∈ simplexR r D₀}, |(M_int (Sum.inl k) (σ.symm (Sum.inl k)) : ℝ)|) ≤ ((2 : ℝ) ^ L) ^ K₀ := by
        calc _ ≤ ∏ _k : {k // k ∈ simplexR r D₀}, (2 : ℝ) ^ L := by
              refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
              dsimp only [M_int]; push_cast; exact hbinom_bd _ _
          _ = ((2 : ℝ) ^ L) ^ K₀ := by simp [K₀]
      have hbot : (∏ k : {k // k ∈ simplexR r D₁}, |(M_int (Sum.inr k) (σ.symm (Sum.inr k)) : ℝ)|) ≤
          ((2 : ℝ) ^ L) ^ K₁ * (Real.exp B_bot) ^ K₁ := by
        calc _ ≤ ∏ _k : {k // k ∈ simplexR r D₁}, ((2 : ℝ) ^ L * Real.exp B_bot) := by
              refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
              dsimp only [M_int]; push_cast; rw [abs_mul]
              exact mul_le_mul (hbinom_bd _ _) (hentry_bd _) (abs_nonneg _) (by positivity)
          _ = ((2 : ℝ) ^ L * Real.exp B_bot) ^ K₁ := by simp [K₁]
          _ = ((2 : ℝ) ^ L) ^ K₁ * (Real.exp B_bot) ^ K₁ := mul_pow _ _ _
      calc _ ≤ ((2 : ℝ) ^ L) ^ K₀ * (((2 : ℝ) ^ L) ^ K₁ * (Real.exp B_bot) ^ K₁) :=
            mul_le_mul htop hbot (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = ((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁ := by dsimp only [N]; rw [pow_add]; ring
    calc |∑ σ : Equiv.Perm (RowR r D₀ D₁),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ row : RowR r D₀ D₁, (M_int (σ row) row : ℝ))|
        ≤ ∑ σ : Equiv.Perm (RowR r D₀ D₁),
            |((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ row : RowR r D₀ D₁, (M_int (σ row) row : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (RowR r D₀ D₁), (((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁) :=
          Finset.sum_le_sum fun σ _ => hterm_le σ
      _ = (Fintype.card (Equiv.Perm (RowR r D₀ D₁)) : ℝ) * (((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (N.factorial : ℝ) * ((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁ := by
          rw [Fintype.card_perm, hcard_row]; ring
  have hup_log : Real.log |(M_int.det : ℝ)| ≤
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 + (K₁ : ℝ) * B_bot := by
    have hdet_pos : 0 < |(M_int.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hMint_ne0)
    have h1 := Real.log_le_log hdet_pos hdet_le
    have hf_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have h2p_pos : (0 : ℝ) < ((2 : ℝ) ^ L) ^ N := by positivity
    have he_pos' : (0 : ℝ) < (Real.exp B_bot) ^ K₁ := by positivity
    rw [Real.log_mul (mul_pos hf_pos h2p_pos).ne' he_pos'.ne',
        Real.log_mul hf_pos.ne' h2p_pos.ne',
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp] at h1
    have hfac := log_factorial_le_mul_log_r N
    linarith only [h1, hfac]
  linarith only [hlow_log, hup_log, hcontra]

private lemma card_large_primes_le_r {S : Finset ℕ} {R : ℕ} {α : ℝ}
    (hR : (2 : ℝ) ≤ (R : ℝ)) (hα : 0 < α)
    (hprod : ∏ q ∈ S, q ≤ R) (hbig : ∀ q ∈ S, (R : ℝ) ^ α < (q : ℝ)) :
    (S.card : ℝ) * α ≤ 1 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR])
  have h1 : ((R : ℝ) ^ α) ^ S.card ≤ (R : ℝ) := by
    calc ((R : ℝ) ^ α) ^ S.card
        = ∏ _q ∈ S, (R : ℝ) ^ α := by simp
      _ ≤ ∏ q ∈ S, (q : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q hq => (hbig q hq).le
      _ = ((∏ q ∈ S, q : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (R : ℝ) := by exact_mod_cast hprod
  have h2 := Real.log_le_log (pow_pos (Real.rpow_pos_of_pos hR_pos α) S.card) h1
  rw [Real.log_pow, Real.log_rpow hR_pos] at h2
  nlinarith only [h2, hlogR_pos]

private lemma exists_thresh_log_rpow_le_r (A β : ℝ) (hA : 0 < A) (hβ : 0 < β) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ R : ℝ, T ≤ R → A * Real.log R ≤ R ^ β := by
  set C : ℝ := max 2 (2 * A / β)
  set T : ℝ := max 2 (C ^ (2 / β))
  refine ⟨T, le_max_left _ _, fun R hR => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_left _ _) hR
  have hR_pos : 0 < R := by linarith only [hR2]
  have hlog_le : Real.log R ≤ (2 / β) * R ^ (β / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR_pos (β / 2))
    rw [Real.log_rpow hR_pos] at h1
    have h2 : (β / 2) * Real.log R ≤ R ^ (β / 2) := by linarith only [h1]
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / β by positivity)
    have hlhs : (2 / β) * ((β / 2) * Real.log R) = Real.log R := by field_simp [hβ.ne']
    linarith only [h3, hlhs]
  have hC_le : C ≤ R ^ (β / 2) := by
    have h1 : C ^ (2 / β) ≤ R := le_trans (le_max_right _ _) hR
    have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) h1 (show (0 : ℝ) ≤ β / 2 by positivity)
    rw [← Real.rpow_mul hC_pos.le, show (2 / β) * (β / 2) = 1 by field_simp [hβ.ne'], Real.rpow_one] at h2
    exact h2
  have hA_le : A * (2 / β) ≤ R ^ (β / 2) :=
    le_trans (le_trans (show A * (2 / β) ≤ 2 * A / β by ring_nf; rfl) (le_max_right 2 _)) hC_le
  have hsplit : R ^ (β / 2) * R ^ (β / 2) = R ^ β := by
    rw [← Real.rpow_add hR_pos]; congr 1; ring
  calc A * Real.log R ≤ A * ((2 / β) * R ^ (β / 2)) := mul_le_mul_of_nonneg_left hlog_le hA.le
    _ = (A * (2 / β)) * R ^ (β / 2) := by ring
    _ ≤ R ^ (β / 2) * R ^ (β / 2) := mul_le_mul_of_nonneg_right hA_le (by positivity)
    _ = R ^ β := hsplit

set_option maxHeartbeats 1200000 in
/-- 일반 차원 $r \ge 1$, 상수 $\kappa \ge 1$에 대한 단일 소수 소거 보조정리 (`kill_at_prime_r_dim`):
`BohrSimplexPolyZeroFree r κ`의 균일 문턱 `(ratio_min, ξ_cap, M_min)` 아래에서,
충분히 큰 `R`과 좋은 소수 `p ∈ z.primeFactors`가 존재하면 `H > R^(E_eff r κ + ε)`는 모순이다! -/
private lemma kill_at_prime_r_dim
    {r x y z R p ratio_min B_const : ℕ} {κ ε H K_hb K_s ξ_cap M_min : ℝ}
    (hr : 1 ≤ r) (hκ : 1 ≤ κ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (hR_eq : R = rad (x * y * z))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hH_pos : 0 < H) (hK_hb : 1 ≤ K_hb) (hK_s : 1 ≤ K_s)
    (hx_le_H : Real.log (x : ℝ) ≤ H) (hy_le_H : Real.log (y : ℝ) ≤ H) (hz_le_H : Real.log (z : ℝ) ≤ H)
    (hgap_x : H - Real.log (x : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16))
    (hgap_y : H - Real.log (y : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16))
    (hsmooth : ∑ q ∈ (x * y * z).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
        ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) ≤ K_s * (R : ℝ) ^ (ε / 4))
    (hp_mem : p ∈ z.primeFactors)
    (hp_big : (R : ℝ) ^ (ε / 8) < (p : ℝ))
    (hγ_ge : ε ^ 2 / 1000 ≤ ((z.factorization p : ℝ) * Real.log (p : ℝ)) / H)
    (hp_good :
      let c := c_eff r κ
      let E := E_eff r κ
      let δ_c := min (E * ε / 10) (1 / 10)
      (1 - c * (((z.factorization p : ℝ) * Real.log (p : ℝ)) / H) ^ (1 / (r : ℝ)) / (1 + δ_c)) *
        (Real.log (p : ℝ) / Real.log (R : ℝ)) < E + ε / 2)
    (hH_big : (R : ℝ) ^ (E_eff r κ + ε) < H)
    -- Uniform Wall-1 zero-freeness oracle at `η = δ_c / 20`, `δ_min = (ε^2 / 1000) / (r + 1) / 2`:
    (hratio_ge2 : 2 ≤ ratio_min) (hξcap_pos : 0 < ξ_cap) (hMmin_pos : 0 < M_min)
    (horacle :
      let E := E_eff r κ
      let δ_c := min (E * ε / 10) (1 / 10)
      let η := δ_c / 20
      let δ_min := (ε ^ 2 / 1000) / ((r : ℝ) + 1) / 2
      ∀ (D L : ℕ) (δ : ℝ) (ξ : Fin r → ℝ),
        1 ≤ D → δ_min ≤ δ → δ < 1 →
        (1 + η) * κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (D : ℝ) ≤ (L : ℝ) →
        (∀ t : Fin r, 0 < ξ t) →
        (∀ t : Fin r, (ht : t.val + 1 < r) → (ratio_min : ℝ) * ξ t ≤ ξ ⟨t.val + 1, ht⟩) →
        (∀ t : Fin r, ξ t ≤ ξ_cap) →
        M_min ≤ ξ ⟨0, hr⟩ * (L : ℝ) →
        ∀ P : MvPolynomial (Fin r) ℚ, P ≠ 0 → P.totalDegree < D →
          ∃ j ∈ simplexR r L,
            (∑ t : Fin r, ξ t * (j t : ℝ)) - ((⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℤ) : ℝ) ≤ δ ∧
            MvPolynomial.eval (fun t => (j t : ℚ)) P ≠ 0)
    -- Fixed constant `B_const` and large-`R` thresholds (all independent of `p`):
    (hB_pos : 1 ≤ B_const)
    (hB_big :
      let E := E_eff r κ
      let δ_c := min (E * ε / 10) (1 / 10)
      let δ_min := (ε ^ 2 / 1000) / ((r : ℝ) + 1) / 2
      let M_bud := δ_c * ε ^ 2 / 40000
      32 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / (ε * M_bud) ≤ (B_const : ℝ))
    (hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    (hR_log_big :
      let E := E_eff r κ
      let δ_c := min (E * ε / 10) (1 / 10)
      let η := δ_c / 20
      let δ_min := (ε ^ 2 / 1000) / ((r : ℝ) + 1) / 2
      let M_bud := δ_c * ε ^ 2 / 40000
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      max (1000 / ε) (C_NK * 4 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * (8 / ε) / M_bud) ≤ Real.log (R : ℝ))
    (hR_thresh1 :
      let E := E_eff r κ
      let δ_c := min (E * ε / 10) (1 / 10)
      let η := δ_c / 20
      let δ_min := (ε ^ 2 / 1000) / ((r : ℝ) + 1) / 2
      let M_bud := δ_c * ε ^ 2 / 40000
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      let ξ_target := min ξ_cap (min (δ_min / 2) (η * δ_min / (4 * (r : ℝ))))
      let C_pig : ℝ := ((2 * ratio_min : ℕ) : ℝ) ^ (2 * r) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)
      -- Single clean list of polynomial/power thresholds in `R`:
      (2 * K_hb + K_s) * (10 / M_bud) ≤ (R : ℝ) ^ (ε / 12) ∧
      (16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε + 3) * K_s / M_bud ≤ (R : ℝ) ^ (ε / 12) ∧
      (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ (E + ε) ∧
      (10 ^ 6 * (r : ℝ) / (η * ε ^ 2)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (E + ε) ∧
      (4 : ℝ) ≤ (R : ℝ) ^ (ε / 8 * (c_eff r κ * (ε ^ 2 / 1000) ^ (1 / (r : ℝ)) / (1 + δ_c))) ∧
      (10 ^ 6 * (C_pig + 1) / (ε ^ 2 * min ξ_target 1)) * (M_min + 2) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) ∧
      (1 / ξ_target) ≤ (R : ℝ) ^ (ε / 3) ∧
      H ≤ (R : ℝ)) :
    False := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_ge2]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_ge2])
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hc_pos : 0 < c_eff r κ := c_eff_pos hr hκ
  have hc_lt1 : c_eff r κ < 1 := c_eff_lt_one hr hκ
  have hE_pos : 0 < E_eff r κ := E_eff_pos hr hκ
  set c := c_eff r κ
  set E := E_eff r κ
  set δ_c := min (E * ε / 10) (1 / 10)
  have hδc_pos : 0 < δ_c := lt_min (by positivity) (by norm_num)
  have hδc_le : δ_c ≤ 1 / 10 := min_le_right _ _
  set η := δ_c / 20
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 200 := by dsimp only [η]; linarith only [hδc_le]
  set δ_min := (ε ^ 2 / 1000) / ((r : ℝ) + 1) / 2
  have hδmin_pos : 0 < δ_min := by positivity
  have hδmin_lt1 : δ_min < 1 := by
    have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
    have h2 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith only [hr_rpos]
    dsimp only [δ_min]
    have h3 : (ε ^ 2 / 1000) / ((r : ℝ) + 1) ≤ ε ^ 2 / 1000 := div_le_self (by positivity) h2
    linarith only [h1, h3]
  set M_bud := δ_c * ε ^ 2 / 40000
  have hMbud_pos : 0 < M_bud := by positivity
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  have hCNK_ge1 : 1 ≤ C_NK := by dsimp only [C_NK]; linarith [pow_nonneg (show (0 : ℝ) ≤ 16 * (r : ℝ) / η by positivity) r]
  set ξ_target := min ξ_cap (min (δ_min / 2) (η * δ_min / (4 * (r : ℝ))))
  have hξt_pos : 0 < ξ_target := lt_min hξcap_pos (lt_min (by positivity) (by positivity))
  set C_pig : ℝ := ((2 * ratio_min : ℕ) : ℝ) ^ (2 * r) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)
  rcases hR_thresh1 with ⟨hRt1, hRt2, hRt3, hRt4, hRt5, hRt6, hRt7, hR_H_le⟩
  have hlogp_ge : (ε / 8) * Real.log (R : ℝ) ≤ Real.log (p : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hp_big
    rw [Real.log_rpow hR_pos] at h1; exact h1.le
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log (R : ℝ) := by
    have hp_dvd_R : p ∣ R := by
      rw [hR_eq]
      exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr
        ⟨hp, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp_mem) (x * y), by positivity⟩)
    exact Real.log_le_log hp_rpos (by exact_mod_cast Nat.le_of_dvd (by rw [hR_eq]; exact rad_pos _) hp_dvd_R)
  have hlogp_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hlogp_ge
  set m : ℕ := z.factorization p
  have hm_pos : 1 ≤ m := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  set γ : ℝ := ((m : ℝ) * Real.log (p : ℝ)) / H
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]; rw [div_le_one hH_pos]
    have hpm_le_z : p ^ m ≤ z := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p)
    have h1 := Real.log_le_log (pow_pos hp_rpos m) (by exact_mod_cast hpm_le_z : (p : ℝ) ^ m ≤ (z : ℝ))
    rw [Real.log_pow] at h1; exact le_trans h1 hz_le_H
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  have hm_ge_raw : (ε ^ 2 / 1000) * H / Real.log (R : ℝ) ≤ (m : ℝ) := by
    have h1 : (ε ^ 2 / 1000) * H ≤ (m : ℝ) * Real.log (p : ℝ) := (le_div_iff₀ hH_pos).mp hγ_ge
    rw [div_le_iff₀ hlogR_pos]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg m))
  have hm_le_raw : (m : ℝ) ≤ (8 / ε) * (H / Real.log (R : ℝ)) := by
    have h1 : (m : ℝ) * ((ε / 8) * Real.log (R : ℝ)) ≤ H := by
      have h2 : (m : ℝ) * Real.log (p : ℝ) ≤ H := by
        have := (div_le_one hH_pos).mp hγ_le1; exact this
      exact le_trans (mul_le_mul_of_nonneg_left hlogp_ge (Nat.cast_nonneg m)) h2
    have h3 : (m : ℝ) ≤ H / ((ε / 8) * Real.log (R : ℝ)) := (le_div_iff₀ (by positivity)).mpr h1
    have h4 : H / ((ε / 8) * Real.log (R : ℝ)) = (8 / ε) * (H / Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hlogR_pos.ne']
    linarith only [h3, h4]
  have hm_big : 1000 * (r : ℝ) / η ≤ (m : ℝ) := by
    have h1 : (1000 * (r : ℝ) / η) * Real.log (R : ℝ) =
        (ε ^ 2 / 1000) * ((10 ^ 6 * (r : ℝ) / (η * ε ^ 2)) * Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hη_pos.ne']; ring
    have h2 : (1000 * (r : ℝ) / η) * Real.log (R : ℝ) ≤ (ε ^ 2 / 1000) * H := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left (le_trans hRt4 hH_big.le) (by positivity)
    have h3 : 1000 * (r : ℝ) / η ≤ (ε ^ 2 / 1000) * H / Real.log (R : ℝ) := (le_div_iff₀ hlogR_pos).mpr h2
    exact le_trans h3 hm_ge_raw
  -- Split `x` and `y` into smooth part (`≤ R^(ε/8)`) and large primes (`> R^(ε/8)`):
  set Px : Finset ℕ := x.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  set Py : Finset ℕ := y.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  have hdisj_xy : Disjoint x.primeFactors y.primeFactors := by
    rw [Finset.disjoint_left]; intro q hqx hqy
    exact (Nat.prime_of_mem_primeFactors hqx).not_dvd_one
      (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqx) (Nat.dvd_of_mem_primeFactors hqy))
  have hdisj_Pxy : Disjoint Px Py := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  set Pxy : Finset ℕ := Px ∪ Py
  set a₀ : ℕ := ∏ q ∈ x.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)), q ^ x.factorization q
  set b₀ : ℕ := ∏ q ∈ y.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)), q ^ y.factorization q
  have ha0_pos : 1 ≤ a₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hb0_pos : 1 ≤ b₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hx_fact : a₀ * (∏ q ∈ Px, q ^ x.factorization q) = x := by
    dsimp only [a₀, Px]
    have hnot : x.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ)) =
        x.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)) := by
      ext q; simp only [Finset.mem_filter, not_le]
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (by omega : 0 < x))
  have hy_fact : b₀ * (∏ q ∈ Py, q ^ y.factorization q) = y := by
    dsimp only [b₀, Py]
    have hnot : y.primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ)) =
        y.primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)) := by
      ext q; simp only [Finset.mem_filter, not_le]
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt (by omega : 0 < y))
  have hp_ndvd_x : ¬ p ∣ x := fun hd => hp.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_y : ¬ p ∣ y := fun hd => hp.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp_mem))
  have hp_ndvd_a0 : ¬ p ∣ a₀ := fun hd => hp_ndvd_x (dvd_trans hd ⟨_, hx_fact.symm⟩)
  have hp_ndvd_b0 : ¬ p ∣ b₀ := fun hd => hp_ndvd_y (dvd_trans hd ⟨_, hy_fact.symm⟩)
  have hlog_a0b0_le : Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ K_s * (R : ℝ) ^ (ε / 4) := by
    set Sx := x.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    set Sy := y.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    set Sabc := (x * y * z).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8))
    have hloga0 : Real.log (a₀ : ℝ) = ∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [a₀]; push_cast
      rw [Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    have hlogb0 : Real.log (b₀ : ℝ) = ∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
      dsimp only [b₀]; push_cast
      rw [Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)), hloga0, hlogb0]
    have hSx_sub : Sx ⊆ Sabc := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqx, hqle⟩
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) hqx, hqle⟩
    have hSy_sub : Sy ⊆ Sabc := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqy, hqle⟩
      exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) hqy, hqle⟩
    have hdisj_Sxy : Disjoint Sx Sy := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_le : (∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ)) ≤
        ∑ q ∈ Sabc, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) := by
      have h1 : ∑ q ∈ Sx, (x.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Sx, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr ⟨y * z, by ring⟩ q)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
      have h2 : ∑ q ∈ Sy, (y.factorization q : ℝ) * Real.log (q : ℝ) ≤
          ∑ q ∈ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr ⟨x * z, by ring⟩ q)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
      calc _ ≤ (∑ q ∈ Sx, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ)) +
              (∑ q ∈ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ)) := by linarith only [h1, h2]
        _ = ∑ q ∈ Sx ∪ Sy, ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) := (Finset.sum_union hdisj_Sxy).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSx_sub hSy_sub) fun q hq _ =>
            mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).one_lt.le))
    exact le_trans hsum_le hsmooth
  have hPxy_prod_le : ∏ q ∈ Pxy, q ≤ R := by
    rw [hR_eq]
    have hsub : Pxy ⊆ (x * y * z).primeFactors := Finset.union_subset
      (fun q hq => Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
      (fun q hq => Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
    exact Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  have hPxy_card_le : (Pxy.card : ℝ) ≤ 8 / ε := by
    have h1 := card_large_primes_le_r hR_ge2 (by positivity : (0 : ℝ) < ε / 8) hPxy_prod_le
      (fun q hq => by rcases Finset.mem_union.mp hq with h | h <;> exact (Finset.mem_filter.mp h).2)
    rw [le_div_iff₀ hε_pos]; linarith only [h1]
  have hPxy_sum_big : H ≤ ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
    have hlogx : Real.log (x : ℝ) = Real.log (a₀ : ℝ) + ∑ q ∈ Px, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
      conv_lhs => rw [← hx_fact]
      push_cast
      rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0))
            (Finset.prod_pos fun q hq => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne',
          Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      congr 1; refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    have hlogy : Real.log (y : ℝ) = Real.log (b₀ : ℝ) + ∑ q ∈ Py, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
      conv_lhs => rw [← hy_fact]
      push_cast
      rw [Real.log_mul (by exact_mod_cast (by omega : b₀ ≠ 0))
            (Finset.prod_pos fun q hq => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne',
          Real.log_prod (fun q hq => (pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos) _).ne')]
      congr 1; refine Finset.sum_congr rfl fun q _ => Real.log_pow _ _
    have hlog_xy : Real.log (x : ℝ) + Real.log (y : ℝ) =
        Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
      rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)),
          hlogx, hlogy, Finset.sum_union hdisj_Pxy]
      have hPx_eq : ∑ q ∈ Px, (x.factorization q : ℝ) * Real.log (q : ℝ) =
          ∑ q ∈ Px, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqy : y.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hd)
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]
      have hPy_eq : ∑ q ∈ Py, (y.factorization q : ℝ) * Real.log (q : ℝ) =
          ∑ q ∈ Py, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqx : x.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]
      rw [hPx_eq, hPy_eq]; ring
    have herr_le : 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4) ≤ H := by
      have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have h2 : 2 * K_hb + K_s ≤ (2 * K_hb + K_s) * (10 / M_bud) := by
        have hmb : M_bud ≤ 1 := by
          dsimp only [M_bud]
          have : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
          nlinarith only [hδc_le, hδc_pos, this]
        have h10 : 1 ≤ 10 / M_bud := (one_le_div hMbud_pos).mpr (by linarith only [hmb])
        nlinarith only [h10, hK_hb, hK_s]
      have h3 : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ (E + ε) := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hE_pos, hε_pos])
      calc 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4)
          ≤ (2 * K_hb + K_s) * (R : ℝ) ^ (ε / 4) := by nlinarith only [h1, hK_hb]
        _ ≤ (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right (le_trans h2 hRt1) (by positivity)
        _ ≤ (R : ℝ) ^ (E + ε) := h3
        _ ≤ H := hH_big.le
    linarith only [hlog_xy, hgap_x, hgap_y, hlog_a0b0_le, herr_le]
  have hPxy_ne : Pxy.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hPxy_sum_big; linarith only [hPxy_sum_big, hH_pos]
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    Finset.exists_max_image Pxy (fun q => ((x * y).factorization q : ℝ) * Real.log (q : ℝ)) hPxy_ne
  have hq₀_big : (ε / 8) * H ≤ ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by
    have hsum_le : ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (Pxy.card : ℝ) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
      calc _ ≤ ∑ _q ∈ Pxy, (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) :=
            Finset.sum_le_sum fun q hq => hq₀_max q hq
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := le_trans hPxy_sum_big (le_trans hsum_le (mul_le_mul_of_nonneg_right hPxy_card_le
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        have hq0p : q₀.Prime := by
          rcases Finset.mem_union.mp hq₀_mem with h | h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
        exact_mod_cast hq0p.one_lt.le)))))
    have h1 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ ε / 8 by positivity)
    have h2 : (ε / 8) * ((8 / ε) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ))) =
        ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by field_simp [hε_pos.ne']
    linarith only [h1, h2]
  -- Enumerate `Pxy` with `q 0 = q₀`:
  set s : ℕ := Pxy.card
  have hs_pos : 1 ≤ s := Finset.card_pos.mpr hPxy_ne
  have hs_le_ceil : s - 1 ≤ ⌈8 / ε⌉₊ := by
    have h1 : (s : ℝ) ≤ (⌈8 / ε⌉₊ : ℝ) := le_trans hPxy_card_le (Nat.le_ceil _)
    have h2 : s ≤ ⌈8 / ε⌉₊ := by exact_mod_cast h1
    omega
  set Pxy_rest : Finset ℕ := Pxy.erase q₀
  have hrest_card : Pxy_rest.card = s - 1 := Finset.card_erase_of_mem hq₀_mem
  let emb_rest : Fin (s - 1) ≃ {q // q ∈ Pxy_rest} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
  let q_fn : Fin s → ℕ := fun k => if hk : k.val = 0 then q₀ else (emb_rest ⟨k.val - 1, by omega⟩).val
  have hq0_eq : q_fn ⟨0, hs_pos⟩ = q₀ := by simp [q_fn]
  have hq_mem : ∀ k : Fin s, q_fn k ∈ Pxy := fun k => by
    dsimp only [q_fn]; split_ifs with hk
    · exact hq₀_mem
    · exact Finset.mem_of_mem_erase (emb_rest ⟨k.val - 1, by omega⟩).property
  have hq_inj : Function.Injective q_fn := fun k₁ k₂ h => by
    dsimp only [q_fn] at h
    split_ifs at h with h1 h2
    · exact Fin.ext (by omega)
    · exfalso; exact (Finset.mem_erase.mp (emb_rest ⟨k₂.val - 1, by omega⟩).property).1 h.symm
    · exfalso; exact (Finset.mem_erase.mp (emb_rest ⟨k₁.val - 1, by omega⟩).property).1 h
    · have heq := emb_rest.injective (Subtype.ext h)
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
  have hq_surj : Finset.univ.image q_fn = Pxy := by
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩; exact hq_mem k
    · rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
  have hq_prime : ∀ k : Fin s, (q_fn k).Prime := fun k => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hq_ne_p : ∀ k : Fin s, q_fn k ≠ p := fun k heq => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact hp_ndvd_x (heq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    · exact hp_ndvd_y (heq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  let σ_fn : Fin s → ℤ := fun k => if q_fn k ∈ Px then 1 else -1
  have hσ_fn : ∀ k : Fin s, σ_fn k = 1 ∨ σ_fn k = -1 := fun k => by dsimp only [σ_fn]; split_ifs <;> simp
  let e_fn : Fin s → ℕ := fun k => (x * y).factorization (q_fn k)
  have he_pos : ∀ k : Fin s, 1 ≤ e_fn k := fun k => by
    dsimp only [e_fn]
    refine Nat.Prime.factorization_pos_of_dvd (hq_prime k) (by positivity) ?_
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) y
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) x
  have hlog_q0_le : Real.log (q₀ : ℝ) ≤ Real.log (R : ℝ) := by
    have hq0_dvd : q₀ ∣ R := by
      have h1 : q₀ ∣ ∏ q ∈ Pxy, q := Finset.dvd_prod_of_mem id hq₀_mem
      have hsub : Pxy ⊆ (x * y * z).primeFactors := Finset.union_subset
        (fun q hq => Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
        (fun q hq => Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
      exact dvd_trans h1 (by rw [hR_eq]; exact Finset.prod_dvd_prod_of_subset _ _ id hsub)
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    exact Real.log_le_log (by exact_mod_cast hq0p.pos) (by exact_mod_cast Nat.le_of_dvd (by rw [hR_eq]; exact rad_pos _) hq0_dvd)
  have he0_big : (ε / 8) * H / Real.log (R : ℝ) ≤ (e_fn ⟨0, hs_pos⟩ : ℝ) := by
    have he0_eq : e_fn ⟨0, hs_pos⟩ = (x * y).factorization q₀ := by dsimp only [e_fn]; rw [hq0_eq]
    rw [he0_eq, div_le_iff₀ hlogR_pos]
    exact le_trans hq₀_big (mul_le_mul_of_nonneg_left hlog_q0_le (Nat.cast_nonneg _))
  -- Choose `δ`, `D₁`, `L`, `Q`, `U_cnt`, `C₀`!
  set δ : ℝ := γ / ((r : ℝ) + 1)
  have hδ_ge_2min : 2 * δ_min ≤ δ := by
    dsimp only [δ, δ_min]
    have h1 : 2 * ((ε ^ 2 / 1000) / ((r : ℝ) + 1) / 2) = (ε ^ 2 / 1000) / ((r : ℝ) + 1) := by ring
    rw [h1]; exact div_le_div_of_nonneg_right hγ_ge (by linarith only [hr_rpos])
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    dsimp only [δ]; rw [div_lt_one (by linarith only [hr_rpos])]; linarith only [hγ_le1, hr_rpos]
  set D₁ : ℕ := max 1 ⌈η * (m : ℝ) / 4⌉₊
  have hD1_pos : 1 ≤ D₁ := le_max_left _ _
  set D₀ : ℕ := m + D₁
  set D_tot : ℕ := D₀ + D₁
  have hD1_ge_r : 2 * (r : ℝ) ≤ (D₁ : ℝ) := by
    have h1 : η * (m : ℝ) / 4 ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈η * (m : ℝ) / 4⌉₊)
    have h2 : 250 * (r : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (1000 * (r : ℝ) / η) = 1000 * (r : ℝ) := by field_simp [hη_pos.ne']
      linarith only [hm1, hsimp]
    linarith only [h1, h2, hr_rpos]
  have hD1_le : (D₁ : ℝ) ≤ η * (m : ℝ) / 2 := by
    have hceil_ge1 : 1 ≤ ⌈η * (m : ℝ) / 4⌉₊ := by
      have h2 : (1 : ℝ) ≤ η * (m : ℝ) / 4 := by
        have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
        have hsimp : η * (1000 * (r : ℝ) / η) = 1000 * (r : ℝ) := by field_simp [hη_pos.ne']
        linarith only [hm1, hsimp, hr_ge1]
      exact_mod_cast le_trans h2 (Nat.le_ceil _)
    have hD1_eq : D₁ = ⌈η * (m : ℝ) / 4⌉₊ := max_eq_right hceil_ge1
    rw [hD1_eq]
    have h1 : (⌈η * (m : ℝ) / 4⌉₊ : ℝ) ≤ η * (m : ℝ) / 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (1000 * (r : ℝ) / η) = 1000 * (r : ℝ) := by field_simp [hη_pos.ne']
      linarith only [hm1, hsimp, hr_ge1]
    linarith only [h1, h2]
  have hDtot_le : (D_tot : ℝ) ≤ (1 + η) * (m : ℝ) := by
    dsimp only [D_tot, D₀]; push_cast; linarith only [hD1_le]
  set ξ_max_goal : ℝ := min ξ_target ((R : ℝ) ^ (-(ε / 3)))
  have hξmg_pos : 0 < ξ_max_goal := lt_min hξt_pos (Real.rpow_pos_of_pos hR_pos _)
  have hξmg_le_t : ξ_max_goal ≤ ξ_target := min_le_left _ _
  have hξmg_le_R : ξ_max_goal ≤ (R : ℝ) ^ (-(ε / 3)) := min_le_right _ _
  have hξmg_ge_R : min ξ_target 1 * (R : ℝ) ^ (-(ε / 3)) ≤ ξ_max_goal := by
    have hRneg_le1 : (R : ℝ) ^ (-(ε / 3)) ≤ 1 := by
      rw [Real.rpow_neg hR_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity))
    refine le_min ?_ ?_
    · calc min ξ_target 1 * (R : ℝ) ^ (-(ε / 3)) ≤ min ξ_target 1 * 1 :=
            mul_le_mul_of_nonneg_left hRneg_le1 (le_min hξt_pos.le (by norm_num))
        _ ≤ ξ_target := by linarith only [min_le_left ξ_target 1]
    · calc min ξ_target 1 * (R : ℝ) ^ (-(ε / 3)) ≤ 1 * (R : ℝ) ^ (-(ε / 3)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (R : ℝ) ^ (-(ε / 3)) := one_mul _
  have hδ_sub_ge : δ_min ≤ δ - ξ_max_goal := by
    have h1 : ξ_max_goal ≤ δ_min / 2 := le_trans hξmg_le_t (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith only [hδ_ge_2min, h1, hδmin_pos]
  -- Bernoulli bound: `(δ - ξ_max_goal)^(-1/r) ≤ (1 + η/2) * δ^(-1/r)`!
  have hδ_rpow_le : (δ - ξ_max_goal) ^ (-(1 : ℝ) / (r : ℝ)) ≤ (1 + η / 2) * δ ^ (-(1 : ℝ) / (r : ℝ)) := by
    have hsub_pos : 0 < δ - ξ_max_goal := lt_of_lt_of_le hδmin_pos hδ_sub_ge
    have hξ_small : ξ_max_goal ≤ η * δ / (8 * (r : ℝ)) := by
      have h1 : ξ_max_goal ≤ η * δ_min / (4 * (r : ℝ)) :=
        le_trans hξmg_le_t (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2 : η * δ_min / (4 * (r : ℝ)) ≤ η * δ / (8 * (r : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : η * δ_min * (8 * (r : ℝ)) = (η * (4 * (r : ℝ))) * (2 * δ_min) := by ring
        have hmul2 : η * δ * (4 * (r : ℝ)) = (η * (4 * (r : ℝ))) * δ := by ring
        rw [hmul, hmul2]; exact mul_le_mul_of_nonneg_left hδ_ge_2min (by positivity)
      exact le_trans h1 h2
    have hbern : 1 + (r : ℝ) * (η / 2) ≤ (1 + η / 2) ^ r := by
      simpa using one_add_mul_le_pow (by linarith only [hη_pos] : (-2 : ℝ) ≤ η / 2) r
    have hprod_ge1 : (1 : ℝ) ≤ (1 + η / 2) ^ r * (1 - η / (8 * (r : ℝ))) := by
      have h1m_pos : 0 < 1 - η / (8 * (r : ℝ)) := by
        have : η / (8 * (r : ℝ)) ≤ η := div_le_self hη_pos.le (by linarith only [hr_ge1])
        linarith only [this, hη_le]
      have hstep : (1 + (r : ℝ) * (η / 2)) * (1 - η / (8 * (r : ℝ))) ≥ 1 := by
        have hsimp : (1 + (r : ℝ) * (η / 2)) * (1 - η / (8 * (r : ℝ))) =
            1 + η * ((r : ℝ) / 2 - 1 / (8 * (r : ℝ)) - η / 16) := by
          field_simp [hr_rpos.ne']; ring
        have h1r : 1 / (8 * (r : ℝ)) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hr_ge1]
        have hpos : 0 ≤ (r : ℝ) / 2 - 1 / (8 * (r : ℝ)) - η / 16 := by linarith only [hr_ge1, h1r, hη_le]
        rw [hsimp]; nlinarith only [hpos, hη_pos]
      exact le_trans hstep (mul_le_mul_of_nonneg_right hbern h1m_pos.le)
    have hδ_le_mul : δ ≤ (1 + η / 2) ^ r * (δ - ξ_max_goal) := by
      have h1 : δ * (1 - η / (8 * (r : ℝ))) ≤ δ - ξ_max_goal := by
        have hmul : δ * (η / (8 * (r : ℝ))) = η * δ / (8 * (r : ℝ)) := by ring
        linarith only [hξ_small, hmul]
      calc δ = δ * 1 := (mul_one δ).symm
        _ ≤ δ * ((1 + η / 2) ^ r * (1 - η / (8 * (r : ℝ)))) := mul_le_mul_of_nonneg_left hprod_ge1 hδ_pos.le
        _ = (1 + η / 2) ^ r * (δ * (1 - η / (8 * (r : ℝ)))) := by ring
        _ ≤ (1 + η / 2) ^ r * (δ - ξ_max_goal) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hinv_le : (δ - ξ_max_goal)⁻¹ ≤ (1 + η / 2) ^ r * δ⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hsub_pos]
      calc (1 : ℝ) = δ * δ⁻¹ := (mul_inv_cancel₀ hδ_pos.ne').symm
        _ ≤ ((1 + η / 2) ^ r * (δ - ξ_max_goal)) * δ⁻¹ := mul_le_mul_of_nonneg_right hδ_le_mul (by positivity)
        _ = (1 + η / 2) ^ r * δ⁻¹ * (δ - ξ_max_goal) := by ring
    have hrpow := Real.rpow_le_rpow (by positivity) hinv_le (show (0 : ℝ) ≤ 1 / (r : ℝ) by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (1 + η / 2) r,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hr_rpos.ne', Real.rpow_one,
        Real.inv_rpow hsub_pos.le, Real.inv_rpow hδ_pos.le,
        ← Real.rpow_neg hsub_pos.le, ← Real.rpow_neg hδ_pos.le] at hrpow
    simpa only [neg_div] using hrpow
  -- Define `L`:
  set L_real : ℝ := (1 + η) * κ * (δ - ξ_max_goal) ^ (-(1 : ℝ) / (r : ℝ)) * (D_tot : ℝ)
  set L : ℕ := max 2 (⌈L_real⌉₊ + 2)
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hLm1_ge : L_real ≤ ((L - 1 : ℕ) : ℝ) := by
    have h1 : ⌈L_real⌉₊ + 1 ≤ L - 1 := by have : ⌈L_real⌉₊ + 2 ≤ L := le_max_right _ _; omega
    have h2 : L_real ≤ (⌈L_real⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈L_real⌉₊ : ℝ) + 1 ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith only [h2, h3]
  have hL_ge_m : (m : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
    have hsub_lt1 : δ - ξ_max_goal < 1 := by linarith only [hδ_lt1, hξmg_pos]
    have hrp_ge1 : (1 : ℝ) ≤ (δ - ξ_max_goal) ^ (-(1 : ℝ) / (r : ℝ)) := by
      have hsub_pos : 0 < δ - ξ_max_goal := lt_of_lt_of_le hδmin_pos hδ_sub_ge
      rw [neg_div, Real.rpow_neg hsub_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hsub_pos _)]
      exact Real.rpow_le_one hsub_pos.le hsub_lt1.le (by positivity)
    have hD_ge_m : (m : ℝ) ≤ (D_tot : ℝ) := by dsimp only [D_tot, D₀]; exact_mod_cast (by omega : m ≤ m + D₁ + D₁)
    have h1 : (1 : ℝ) ≤ (1 + η) * κ * (δ - ξ_max_goal) ^ (-(1 : ℝ) / (r : ℝ)) := by
      have h1a : (1 : ℝ) ≤ (1 + η) * κ := by nlinarith only [hη_pos, hκ]
      nlinarith only [h1a, hrp_ge1]
    calc (m : ℝ) = 1 * (m : ℝ) := (one_mul _).symm
      _ ≤ ((1 + η) * κ * (δ - ξ_max_goal) ^ (-(1 : ℝ) / (r : ℝ))) * (D_tot : ℝ) :=
          mul_le_mul h1 hD_ge_m (Nat.cast_nonneg m) (by positivity)
      _ = L_real := rfl
      _ ≤ ((L - 1 : ℕ) : ℝ) := hLm1_ge
  have hL_le_sharp : (L : ℝ) ≤ (1 + 4 * η) * κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ) := by
    have hδ_rp_ge1 : (1 : ℝ) ≤ δ ^ (-(1 : ℝ) / (r : ℝ)) := by
      rw [neg_div, Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _)]
      exact Real.rpow_le_one hδ_pos.le hδ_lt1.le (by positivity)
    have hL_eq : L = ⌈L_real⌉₊ + 2 := max_eq_right (by omega)
    have hL_lt : (L : ℝ) ≤ L_real + 3 := by
      rw [hL_eq]; push_cast
      have hLr_nn : (0 : ℝ) ≤ L_real := by
        dsimp only [L_real]
        have hsub_pos : 0 < δ - ξ_max_goal := lt_of_lt_of_le hδmin_pos hδ_sub_ge
        positivity
      have h1 := (Nat.ceil_lt_add_one hLr_nn).le
      linarith only [h1]
    have hLr_le : L_real ≤ (1 + 3 * η) * κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ) := by
      have hprod3 : (1 + η) * (1 + η / 2) * (1 + η) ≤ 1 + 3 * η := by
        have h12 : (1 + η) * (1 + η / 2) ≤ 1 + 3 * η / 2 + η ^ 2 / 2 := by nlinarith only [hη_pos, hη_le]
        have hη2 : η ^ 2 ≤ η / 200 := by nlinarith only [hη_pos, hη_le]
        nlinarith only [h12, hη2, hη_pos, hη_le]
      calc L_real = (1 + η) * κ * (δ - ξ_max_goal) ^ (-(1 : ℝ) / (r : ℝ)) * (D_tot : ℝ) := rfl
        _ ≤ (1 + η) * κ * ((1 + η / 2) * δ ^ (-(1 : ℝ) / (r : ℝ))) * ((1 + η) * (m : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hδ_rpow_le (by positivity)) hDtot_le (Nat.cast_nonneg _) (by positivity)
        _ = ((1 + η) * (1 + η / 2) * (1 + η)) * (κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ)) := by ring
        _ ≤ (1 + 3 * η) * (κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hprod3 (by positivity)
        _ = (1 + 3 * η) * κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ) := by ring
    have h3_le : (3 : ℝ) ≤ η * κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ) := by
      have hηm : 1000 * (r : ℝ) ≤ η * (m : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
        rwa [mul_div_cancel₀ _ hη_pos.ne'] at h1
      have hκδ : (1 : ℝ) ≤ κ * δ ^ (-(1 : ℝ) / (r : ℝ)) := by nlinarith only [hκ, hδ_rp_ge1]
      have hprod_ge : 1000 * (r : ℝ) ≤ (κ * δ ^ (-(1 : ℝ) / (r : ℝ))) * (η * (m : ℝ)) := by
        nlinarith only [hηm, hκδ, hr_ge1]
      linarith only [hprod_ge, hr_ge1, show (κ * δ ^ (-(1 : ℝ) / (r : ℝ))) * (η * (m : ℝ)) =
        η * κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ) by ring]
    linarith only [hL_lt, hLr_le, h3_le]
  have hL_le_2min : (L : ℝ) ≤ 2 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ) := by
    have hδ_mono : δ ^ (-(1 : ℝ) / (r : ℝ)) ≤ δ_min ^ (-(1 : ℝ) / (r : ℝ)) := by
      rw [neg_div, Real.rpow_neg hδ_pos.le, Real.rpow_neg hδmin_pos.le,
          inv_le_inv₀ (Real.rpow_pos_of_pos hδ_pos _) (Real.rpow_pos_of_pos hδmin_pos _)]
      exact Real.rpow_le_rpow hδmin_pos.le (by linarith only [hδ_ge_2min, hδmin_pos]) (by positivity)
    have h14 : 1 + 4 * η ≤ 2 := by linarith only [hη_le]
    calc (L : ℝ) ≤ (1 + 4 * η) * κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ) := hL_le_sharp
      _ ≤ 2 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ) := by
          have h1 : (1 + 4 * η) * κ ≤ 2 * κ := mul_le_mul_of_nonneg_right h14 (by linarith only [hκ])
          exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hδ_mono (by positivity) (by positivity)) (Nat.cast_nonneg m)
  -- Choose `Q := ⌊p ^ θ⌋₊` with `θ = c * γ^(1/r) / (1 + δ_c)`:
  set θ : ℝ := c * γ ^ (1 / (r : ℝ)) / (1 + δ_c)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := by
    have hγr : γ ^ (1 / (r : ℝ)) ≤ 1 := Real.rpow_le_one hγ_pos.le hγ_le1 (by positivity)
    dsimp only [θ]; rw [div_lt_one (by linarith only [hδc_pos])]; nlinarith only [hc_pos, hc_lt1, hγr, hδc_pos]
  set Q_real : ℝ := (p : ℝ) ^ θ
  have hQ_real_ge4 : 4 ≤ Q_real := by
    have hθ_ge : c * (ε ^ 2 / 1000) ^ (1 / (r : ℝ)) / (1 + δ_c) ≤ θ := by
      dsimp only [θ]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc_pos.le) (by linarith only [hδc_pos])
      exact Real.rpow_le_rpow (by positivity) hγ_ge (by positivity)
    calc (4 : ℝ) ≤ (R : ℝ) ^ ((ε / 8) * (c * (ε ^ 2 / 1000) ^ (1 / (r : ℝ)) / (1 + δ_c))) := hRt5
      _ = ((R : ℝ) ^ (ε / 8)) ^ (c * (ε ^ 2 / 1000) ^ (1 / (r : ℝ)) / (1 + δ_c)) := by
          rw [← Real.rpow_mul hR_pos.le]
      _ ≤ (p : ℝ) ^ (c * (ε ^ 2 / 1000) ^ (1 / (r : ℝ)) / (1 + δ_c)) :=
          Real.rpow_le_rpow (by positivity) hp_big.le (by positivity)
      _ ≤ (p : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hθ_ge
  set Q : ℕ := ⌊Q_real⌋₊
  have hQ_ge4 : 4 ≤ Q := Nat.le_floor hQ_real_ge4
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_le_real : (Q : ℝ) ≤ Q_real := Nat.floor_le (by positivity)
  have hQ_ge_half : Q_real / 2 ≤ (Q : ℝ) := by
    have h1 : Q_real - 1 < (Q : ℝ) := Nat.sub_one_lt_floor Q_real
    linarith only [h1, hQ_real_ge4]
  have hQ_lt_p : Q < p := by
    have h1 : Q_real < (p : ℝ) := by
      calc (p : ℝ) ^ θ < (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp.one_lt) hθ_lt1
        _ = (p : ℝ) := Real.rpow_one _
    exact_mod_cast lt_of_le_of_lt hQ_le_real h1
  have hlogQ_le : Real.log (Q : ℝ) ≤ θ * Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_le_real
    rwa [Real.log_rpow hp_rpos] at h1
  -- Bound `p / Q_real < R^(E + ε/2)` from `hp_good`!
  have hp_div_Q_le : (p : ℝ) / Q_real < (R : ℝ) ^ (E + ε / 2) := by
    have h1 : (1 - θ) * Real.log (p : ℝ) < (E + ε / 2) * Real.log (R : ℝ) := by
      have h3 : (1 - θ) * (Real.log (p : ℝ) / Real.log (R : ℝ)) < E + ε / 2 := hp_good
      have h4 := mul_lt_mul_of_pos_right h3 hlogR_pos
      have hl : (1 - θ) * (Real.log (p : ℝ) / Real.log (R : ℝ)) * Real.log (R : ℝ) = (1 - θ) * Real.log (p : ℝ) := by
        field_simp [hlogR_pos.ne']
      linarith only [h4, hl]
    have hlog_lhs : Real.log ((p : ℝ) / Q_real) = (1 - θ) * Real.log (p : ℝ) := by
      rw [Real.log_div hp_rpos.ne' (Real.rpow_pos_of_pos hp_rpos _).ne', Real.log_rpow hp_rpos]; ring
    rw [← Real.log_rpow hR_pos] at h1
    rw [← hlog_lhs] at h1
    exact (Real.log_lt_log_iff (div_pos hp_rpos (Real.rpow_pos_of_pos hp_rpos _)) (Real.rpow_pos_of_pos hR_pos _)).mp h1
  -- Choose `U_cnt` and `C₀`:
  set U_real : ℝ := 16 * C_pig * ((p : ℝ) / Q_real)
  set U_cnt : ℕ := ⌈U_real⌉₊ + 1
  have hU_gt : U_real < (U_cnt : ℝ) := by
    dsimp only [U_cnt]; push_cast; linarith only [Nat.le_ceil U_real]
  have hU_le : (U_cnt : ℝ) ≤ 18 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2) := by
    have h1 : (U_cnt : ℝ) ≤ U_real + 2 := by
      dsimp only [U_cnt]; push_cast
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ U_real by positivity)).le; linarith only [this]
    have h2 : 1 ≤ (R : ℝ) ^ (E + ε / 2) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    have h3 : U_real ≤ 16 * C_pig * (R : ℝ) ^ (E + ε / 2) :=
      mul_le_mul_of_nonneg_left hp_div_Q_le.le (by positivity)
    have hCpig_nn : 0 ≤ C_pig := by positivity
    nlinarith only [h1, h2, h3, hCpig_nn]
  have hpigeon : (2 * ratio_min) ^ (2 * r) * ((p - 1) * B_const ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2) := by
    have hQdiv_ge : Q_real / 16 < (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have hnat : Q ≤ 4 * ((Q - Q / 2 + 1) / 2) + 4 := by omega
      have hr1 : (Q : ℝ) ≤ 4 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) + 4 := by exact_mod_cast hnat
      have hQ4 : (4 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge4
      -- Even cleaner: `Q / 6 ≤ (Q - Q/2 + 1) / 2` for `Q ≥ 4`!
      have hnat2 : Q ≤ 6 * ((Q - Q / 2 + 1) / 2) := by omega
      have hr2 : (Q : ℝ) ≤ 6 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat2
      linarith only [hr2, hQ_ge_half, hQ_real_ge4]
    have hB_pow_le : (B_const : ℝ) ^ (s - 1) ≤ (B_const : ℝ) ^ (⌈8 / ε⌉₊) :=
      pow_le_pow_right₀ (by exact_mod_cast hB_pos) hs_le_ceil
    have hlhs_le : (((2 * ratio_min) ^ (2 * r) * ((p - 1) * B_const ^ (s - 1)) : ℕ) : ℝ) ≤ C_pig * (p : ℝ) := by
      have hp1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      have hcast : (((2 * ratio_min) ^ (2 * r) * ((p - 1) * B_const ^ (s - 1)) : ℕ) : ℝ) =
          (((2 * ratio_min : ℕ) : ℝ) ^ (2 * r)) * (((p - 1 : ℕ) : ℝ) * (B_const : ℝ) ^ (s - 1)) := by
        simp only [Nat.cast_mul, Nat.cast_pow]
      rw [hcast]
      calc (((2 * ratio_min : ℕ) : ℝ) ^ (2 * r)) * (((p - 1 : ℕ) : ℝ) * (B_const : ℝ) ^ (s - 1))
          ≤ (((2 * ratio_min : ℕ) : ℝ) ^ (2 * r)) * ((p : ℝ) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hp1 hB_pow_le (by positivity) hp_rpos.le) (by positivity)
        _ = C_pig * (p : ℝ) := by dsimp only [C_pig]; ring
    have hrhs_gt : C_pig * (p : ℝ) < ((U_cnt * ((Q - Q / 2 + 1) / 2) : ℕ) : ℝ) := by
      push_cast
      have hmul := mul_lt_mul'' hU_gt hQdiv_ge (by positivity) (by positivity)
      have heq : U_real * (Q_real / 16) = C_pig * (p : ℝ) := by
        dsimp only [U_real]; field_simp [(Real.rpow_pos_of_pos hp_rpos _).ne']
      linarith only [hmul, heq]
    exact_mod_cast lt_of_le_of_lt hlhs_le hrhs_gt
  set C0_real : ℝ := ξ_max_goal * (e_fn ⟨0, hs_pos⟩ : ℝ) / (2 * (U_cnt : ℝ))
  have hC0_ge2 : 2 ≤ C0_real := by
    have h1 : (ξ_max_goal * ((ε / 8) * H / Real.log (R : ℝ))) / (2 * (18 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2))) ≤ C0_real := by
      dsimp only [C0_real]
      refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he0_big hξmg_pos.le) (by positivity)
        (mul_le_mul_of_nonneg_left hU_le (by norm_num))
    have h2 : 2 ≤ (min ξ_target 1 * (R : ℝ) ^ (-(ε / 3)) * ((ε / 8) * (R : ℝ) ^ (E + ε) / Real.log (R : ℝ))) /
        (36 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2)) := by
      rw [le_div_iff₀ (by positivity)]
      have hpow_comb : (R : ℝ) ^ (-(ε / 3)) * (R : ℝ) ^ (E + ε) = (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (E + ε / 2) := by
        rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
      have hmul_eq : min ξ_target 1 * (R : ℝ) ^ (-(ε / 3)) * ((ε / 8) * (R : ℝ) ^ (E + ε) / Real.log (R : ℝ)) =
          (min ξ_target 1 * (ε / 8) / Real.log (R : ℝ)) * ((R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (E + ε / 2)) := by
        rw [← hpow_comb]; ring
      rw [hmul_eq]
      have hstep : 2 * (36 * (C_pig + 1)) ≤ min ξ_target 1 * (ε / 8) / Real.log (R : ℝ) * (R : ℝ) ^ (ε / 6) := by
        have hpos_m : 0 < min ξ_target 1 := lt_min hξt_pos (by norm_num)
        rw [div_mul_eq_mul_div, le_div_iff₀ hlogR_pos]
        have hcoeff : 72 * (C_pig + 1) * Real.log (R : ℝ) ≤
            min ξ_target 1 * (ε / 8) * ((10 ^ 6 * (C_pig + 1) / (ε ^ 2 * min ξ_target 1)) * (M_min + 2) * Real.log (R : ℝ)) := by
          have hsimp : min ξ_target 1 * (ε / 8) * ((10 ^ 6 * (C_pig + 1) / (ε ^ 2 * min ξ_target 1)) * (M_min + 2) * Real.log (R : ℝ)) =
              ((10 ^ 6 / 8) * (M_min + 2) / ε) * ((C_pig + 1) * Real.log (R : ℝ)) := by
            field_simp [hpos_m.ne', hε_pos.ne']
          rw [hsimp]
          have hbig : (72 : ℝ) ≤ (10 ^ 6 / 8) * (M_min + 2) / ε := by
            rw [le_div_iff₀ hε_pos]; nlinarith only [hMmin_pos, hε_pos, hε_le]
          have hnn : 0 ≤ (C_pig + 1) * Real.log (R : ℝ) := by positivity
          nlinarith only [hbig, hnn]
        exact le_trans (by linarith only [hcoeff]) (mul_le_mul_of_nonneg_left hRt6 (by positivity))
      calc 2 * (36 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2))
          = (2 * (36 * (C_pig + 1))) * (R : ℝ) ^ (E + ε / 2) := by ring
        _ ≤ (min ξ_target 1 * (ε / 8) / Real.log (R : ℝ) * (R : ℝ) ^ (ε / 6)) * (R : ℝ) ^ (E + ε / 2) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (min ξ_target 1 * (ε / 8) / Real.log (R : ℝ)) * ((R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (E + ε / 2)) := by ring
    have h3 : (min ξ_target 1 * (R : ℝ) ^ (-(ε / 3)) * ((ε / 8) * (R : ℝ) ^ (E + ε) / Real.log (R : ℝ))) /
        (36 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2)) ≤
        (ξ_max_goal * ((ε / 8) * H / Real.log (R : ℝ))) / (2 * (18 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2))) := by
      have hden : 2 * (18 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2)) = 36 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2) := by ring
      rw [hden]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul hξmg_ge_R (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_big.le (by positivity)) hlogR_pos.le)
        (by positivity) hξmg_pos.le
    exact le_trans (le_trans h2 h3) h1
  set C₀ : ℕ := ⌊C0_real⌋₊
  have hC0_pos : 1 ≤ C₀ := Nat.le_floor (by norm_num; linarith only [hC0_ge2])
  have hC0_le : (C₀ : ℝ) ≤ C0_real := Nat.floor_le (by positivity)
  have hC0_ge_half : C0_real / 2 ≤ (C₀ : ℝ) := by
    have h1 := Nat.sub_one_lt_floor C0_real; linarith only [h1, hC0_ge2]
  have hξ_max_le_goal : ((U_cnt * C₀ : ℕ) : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ) ≤ ξ_max_goal := by
    push_cast
    rw [div_le_iff₀ (by exact_mod_cast he_pos ⟨0, hs_pos⟩)]
    have h1 := mul_le_mul_of_nonneg_left hC0_le (Nat.cast_nonneg U_cnt)
    have h2 : (U_cnt : ℝ) * C0_real = (ξ_max_goal * (e_fn ⟨0, hs_pos⟩ : ℝ)) / 2 := by
      dsimp only [C0_real]; field_simp [(by exact_mod_cast (by omega : 0 < U_cnt) : (0 : ℝ) < (U_cnt : ℝ)).ne']
    linarith only [h1, h2, mul_nonneg hξmg_pos.le (Nat.cast_nonneg (e_fn ⟨0, hs_pos⟩))]
  have hξ_lt_δ : ((U_cnt * C₀ : ℕ) : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ) < δ :=
    lt_of_le_of_lt hξ_max_le_goal (by linarith only [hδ_sub_ge, hδmin_pos])
  -- Check `M_min ≤ (C₀ / e₀) * (L - 1)` so `horacle` applies directly!
  have hM_min_le : M_min ≤ ((C₀ : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ)) * ((L - 1 : ℕ) : ℝ) := by
    have h1 : ξ_max_goal / (4 * (U_cnt : ℝ)) ≤ (C₀ : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ) := by
      have he0_rpos : (0 : ℝ) < (e_fn ⟨0, hs_pos⟩ : ℝ) := by exact_mod_cast he_pos ⟨0, hs_pos⟩
      have hU_rpos : (0 : ℝ) < (U_cnt : ℝ) := by exact_mod_cast (by omega : 0 < U_cnt)
      have hdiv := div_le_div_of_nonneg_right hC0_ge_half he0_rpos.le
      have heq : C0_real / 2 / (e_fn ⟨0, hs_pos⟩ : ℝ) = ξ_max_goal / (4 * (U_cnt : ℝ)) := by
        dsimp only [C0_real]; field_simp [he0_rpos.ne', hU_rpos.ne']; ring
      linarith only [hdiv, heq]
    have h2 : M_min ≤ (min ξ_target 1 * (R : ℝ) ^ (-(ε / 3)) / (4 * (18 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2)))) *
        ((ε ^ 2 / 1000) * (R : ℝ) ^ (E + ε) / Real.log (R : ℝ)) := by
      have hpow_comb : (R : ℝ) ^ (-(ε / 3)) * (R : ℝ) ^ (E + ε) = (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (E + ε / 2) := by
        rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
      have hrhs_eq : (min ξ_target 1 * (R : ℝ) ^ (-(ε / 3)) / (4 * (18 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2)))) *
          ((ε ^ 2 / 1000) * (R : ℝ) ^ (E + ε) / Real.log (R : ℝ)) =
          (min ξ_target 1 * ε ^ 2 / (72000 * (C_pig + 1) * Real.log (R : ℝ))) * (R : ℝ) ^ (ε / 6) := by
        have hpos1 : (0 : ℝ) < (R : ℝ) ^ (E + ε / 2) := Real.rpow_pos_of_pos hR_pos _
        have hCpig1 : (0 : ℝ) < C_pig + 1 := by positivity
        calc _ = (min ξ_target 1 * (ε ^ 2 / 1000) * ((R : ℝ) ^ (-(ε / 3)) * (R : ℝ) ^ (E + ε))) /
                (72 * (C_pig + 1) * Real.log (R : ℝ) * (R : ℝ) ^ (E + ε / 2)) := by
                field_simp [hpos1.ne', hlogR_pos.ne', hCpig1.ne']; ring
          _ = (min ξ_target 1 * (ε ^ 2 / 1000) * ((R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (E + ε / 2))) /
                (72 * (C_pig + 1) * Real.log (R : ℝ) * (R : ℝ) ^ (E + ε / 2)) := by rw [hpow_comb]
          _ = _ := by field_simp [hpos1.ne', hlogR_pos.ne', hCpig1.ne']; ring
      rw [hrhs_eq]
      have hpos_m : 0 < min ξ_target 1 := lt_min hξt_pos (by norm_num)
      have hmul_le : M_min ≤ (min ξ_target 1 * ε ^ 2 / (72000 * (C_pig + 1) * Real.log (R : ℝ))) *
          ((10 ^ 6 * (C_pig + 1) / (ε ^ 2 * min ξ_target 1)) * (M_min + 2) * Real.log (R : ℝ)) := by
        have hsimp : (min ξ_target 1 * ε ^ 2 / (72000 * (C_pig + 1) * Real.log (R : ℝ))) *
            ((10 ^ 6 * (C_pig + 1) / (ε ^ 2 * min ξ_target 1)) * (M_min + 2) * Real.log (R : ℝ)) =
            (10 ^ 6 / 72000) * (M_min + 2) := by
          field_simp [hpos_m.ne', hε_pos.ne', hlogR_pos.ne', (show (0 : ℝ) < C_pig + 1 by positivity).ne']
        rw [hsimp]; linarith only [hMmin_pos]
      exact le_trans hmul_le (mul_le_mul_of_nonneg_left hRt6 (by positivity))
    have h3 : (min ξ_target 1 * (R : ℝ) ^ (-(ε / 3)) / (4 * (18 * (C_pig + 1) * (R : ℝ) ^ (E + ε / 2)))) *
        ((ε ^ 2 / 1000) * (R : ℝ) ^ (E + ε) / Real.log (R : ℝ)) ≤
        (ξ_max_goal / (4 * (U_cnt : ℝ))) * ((L - 1 : ℕ) : ℝ) := by
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · exact div_le_div₀ (by positivity) hξmg_ge_R (by positivity) (mul_le_mul_of_nonneg_left hU_le (by norm_num))
      · exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_big.le (by positivity)) hlogR_pos.le)
          (le_trans hm_ge_raw hL_ge_m)
    exact le_trans (le_trans h2 h3) (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
  -- Apply `filtered_sheared_r_dim_contradiction_core`!
  set s_α : ℤ := if x + y = z then -1 else 1
  have hs_α : s_α = 1 ∨ s_α = -1 := by dsimp only [s_α]; split_ifs <;> simp
  have hα_val_eq : (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
      (s_α : ℚ) * (x : ℚ) / (y : ℚ) := by
    have hx_q : (x : ℚ) = (a₀ : ℚ) * (∏ q ∈ Px, (q : ℚ) ^ x.factorization q) := by exact_mod_cast hx_fact.symm
    have hy_q : (y : ℚ) = (b₀ : ℚ) * (∏ q ∈ Py, (q : ℚ) ^ y.factorization q) := by exact_mod_cast hy_fact.symm
    have hprod_q : (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
        (∏ q ∈ Px, (q : ℚ) ^ x.factorization q) / (∏ q ∈ Py, (q : ℚ) ^ y.factorization q) := by
      let f_q : ℕ → ℚ := fun q => (q : ℚ) ^ ((if q ∈ Px then (1 : ℤ) else -1) * ((x * y).factorization q : ℤ))
      have h1 : (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) = ∏ q ∈ Pxy, f_q q := by
        rw [← hq_surj, Finset.prod_image (fun a _ b _ h => hq_inj h)]
      rw [h1, show Pxy = Px ∪ Py from rfl, Finset.prod_union hdisj_Pxy]
      have hPx_f : (∏ q ∈ Px, f_q q) = ∏ q ∈ Px, (q : ℚ) ^ x.factorization q := by
        refine Finset.prod_congr rfl fun q hq => ?_
        dsimp only [f_q]; rw [if_pos hq, one_mul, zpow_natCast]
        have hqy : y.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hd)
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]
      have hPy_f : (∏ q ∈ Py, f_q q) = (∏ q ∈ Py, (q : ℚ) ^ y.factorization q)⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun q hq => ?_
        dsimp only [f_q]
        have hnpx : q ∉ Px := Finset.disjoint_right.mp hdisj_Pxy hq
        rw [if_neg hnpx, neg_one_mul, _root_.zpow_neg, zpow_natCast]
        have hqx : x.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]
      rw [hPx_f, hPy_f, div_eq_mul_inv]
    rw [hprod_q, hx_q, hy_q]; ring
  have hα_cong : QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) - 1) := by
    rw [hα_val_eq]
    have hpm_dvd_z : p ^ m ∣ z := Nat.ordProj_dvd z p
    rcases hpm_dvd_z with ⟨z_q, hz_q⟩
    have hy_ne0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hsum : x + y = z
    · have hs_eq : s_α = -1 := if_pos hsum
      refine ⟨-(z_q : ℤ), y, hp_ndvd_y, by omega, ?_⟩
      rw [hs_eq]; push_cast
      have hrel_q : (x : ℚ) + (y : ℚ) = (p : ℚ) ^ m * (z_q : ℚ) := by exact_mod_cast hsum.trans hz_q
      field_simp [hy_ne0]; linarith only [hrel_q]
    · have hs_eq : s_α = 1 := if_neg hsum
      have hdiff : y + z = x := hrel.resolve_left hsum
      refine ⟨(z_q : ℤ), y, hp_ndvd_y, by omega, ?_⟩
      rw [hs_eq]; push_cast
      have hrel_q : (y : ℚ) + (p : ℚ) ^ m * (z_q : ℚ) = (x : ℚ) := by exact_mod_cast (hz_q ▸ hdiff)
      field_simp [hy_ne0]; linarith only [hrel_q]
  refine filtered_sheared_r_dim_contradiction_core hr hs_pos hp hq_prime hq_inj hq_ne_p hσ_fn he_pos
    ha0_pos hb0_pos hp_ndvd_a0 hp_ndvd_b0 hs_α hm_pos hD1_pos hL_ge2 hC0_pos hratio_ge2 hB_pos
    hQ_ge2 hQ_lt_p hδ_pos hδ_lt1 hpigeon hξ_lt_δ ?_ hα_cong ?_
  · -- Verify `hpoly_zf` using `horacle`!
    intro ξ hξ0_ge hξ_step hξ_le_max P hP0 hPdeg
    have hξ0_le_goal : ξ ⟨0, hr⟩ ≤ ξ_max_goal := le_trans (hξ_le_max ⟨0, hr⟩) hξ_max_le_goal
    have hδ_eff_ge : δ_min ≤ δ - ξ ⟨0, hr⟩ := by linarith only [hδ_sub_ge, hξ0_le_goal]
    have hδ_eff_lt1 : δ - ξ ⟨0, hr⟩ < 1 := by
      have hξ0_pos : 0 < ξ ⟨0, hr⟩ := lt_of_lt_of_le (div_pos (by exact_mod_cast hC0_pos) (by exact_mod_cast he_pos ⟨0, hs_pos⟩)) hξ0_ge
      linarith only [hδ_lt1, hξ0_pos]
    have hL_eff_ge : (1 + η) * κ * (δ - ξ ⟨0, hr⟩) ^ (-(1 : ℝ) / (r : ℝ)) * (D_tot : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
      have hmono : (δ - ξ ⟨0, hr⟩) ^ (-(1 : ℝ) / (r : ℝ)) ≤ (δ - ξ_max_goal) ^ (-(1 : ℝ) / (r : ℝ)) := by
        have hpos1 : 0 < δ - ξ_max_goal := lt_of_lt_of_le hδmin_pos hδ_sub_ge
        have hpos2 : 0 < δ - ξ ⟨0, hr⟩ := lt_of_lt_of_le hδmin_pos hδ_eff_ge
        rw [neg_div, Real.rpow_neg hpos2.le, Real.rpow_neg hpos1.le,
            inv_le_inv₀ (Real.rpow_pos_of_pos hpos2 _) (Real.rpow_pos_of_pos hpos1 _)]
        exact Real.rpow_le_rpow hpos1.le (by linarith only [hξ0_le_goal]) (by positivity)
      exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by positivity)) (Nat.cast_nonneg _)) hLm1_ge
    have hξ_pos_all : ∀ t : Fin r, 0 < ξ t := by
      have hmono : ∀ n : ℕ, (hn : n < r) → (C₀ : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ) ≤ ξ ⟨n, hn⟩ := by
        intro n; induction n with
        | zero => intro _; exact hξ0_ge
        | succ n ih =>
          intro hn
          have h1 := ih (by omega)
          have h2 := hξ_step ⟨n, by omega⟩ hn
          have h3 : (1 : ℝ) ≤ (ratio_min : ℝ) := by exact_mod_cast (by omega : 1 ≤ ratio_min)
          have h4 : (0 : ℝ) < (C₀ : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ) :=
            div_pos (by exact_mod_cast hC0_pos) (by exact_mod_cast he_pos ⟨0, hs_pos⟩)
          nlinarith only [h1, h2, h3, h4]
      intro t
      have h4 : (0 : ℝ) < (C₀ : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ) :=
        div_pos (by exact_mod_cast hC0_pos) (by exact_mod_cast he_pos ⟨0, hs_pos⟩)
      exact lt_of_lt_of_le h4 (hmono t.val t.isLt)
    have hξ_cap_all : ∀ t : Fin r, ξ t ≤ ξ_cap := fun t =>
      le_trans (le_trans (hξ_le_max t) hξ_max_le_goal) (le_trans hξmg_le_t (min_le_left _ _))
    have hM_eff : M_min ≤ ξ ⟨0, hr⟩ * ((L - 1 : ℕ) : ℝ) :=
      le_trans hM_min_le (mul_le_mul_of_nonneg_right hξ0_ge (Nat.cast_nonneg _))
    exact horacle D_tot (L - 1) (δ - ξ ⟨0, hr⟩) ξ (by dsimp only [D_tot, D₀]; omega)
      hδ_eff_ge hδ_eff_lt1 hL_eff_ge hξ_pos_all hξ_step hξ_cap_all hM_eff P hP0 hPdeg
  · -- Verify `hcontra`!
    dsimp only
    set K₀ := (simplexR r D₀).card
    set K₁ := (simplexR r D₁).card
    set N := K₀ + K₁
    have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast card_simplexR_pos hD1_pos
    -- Bound `N / K₁ ≤ C_NK`:
    have hNK1_le : (N : ℝ) / (K₁ : ℝ) ≤ C_NK := by
      have hK0_le : (K₀ : ℝ) ≤ (2 * (m : ℝ)) ^ r := by
        have h1 : K₀ ≤ D₀ ^ r := card_simplexR_le_pow r D₀
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hD0_le : (D₀ : ℝ) ≤ 2 * (m : ℝ) := by dsimp only [D₀]; push_cast; nlinarith only [hD1_le, hη_le, hm_nn]
        exact le_trans (by exact_mod_cast h1) (pow_le_pow_left₀ (Nat.cast_nonneg _) hD0_le r)
      have hK1_ge : ((η / (8 * (r : ℝ))) * (m : ℝ)) ^ r ≤ (K₁ : ℝ) := by
        have h1 : (D₁ / r) ^ r ≤ K₁ := card_simplexR_ge_div_pow hr
        have hdiv_ge : (η / (8 * (r : ℝ))) * (m : ℝ) ≤ ((D₁ / r : ℕ) : ℝ) := by
          have hnat : D₁ ≤ r * (D₁ / r) + r := by
            have := Nat.div_add_mod D₁ r; have := Nat.mod_lt D₁ (by omega : 0 < r); omega
          have hr1 : (D₁ : ℝ) ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hnat
          have h2 : (D₁ : ℝ) / 2 ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) := by linarith only [hr1, hD1_ge_r]
          have h3 : η * (m : ℝ) / 4 ≤ (D₁ : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈η * (m : ℝ) / 4⌉₊)
          have h4 : η * (m : ℝ) / 8 ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) := by linarith only [h2, h3]
          rw [show (η / (8 * (r : ℝ))) * (m : ℝ) = (η * (m : ℝ) / 8) / (r : ℝ) by ring, div_le_iff₀ hr_rpos]
          linarith only [h4]
        exact le_trans (pow_le_pow_left₀ (by positivity) hdiv_ge r) (by exact_mod_cast h1)
      have hK0_div : (K₀ : ℝ) / (K₁ : ℝ) ≤ (16 * (r : ℝ) / η) ^ r := by
        rw [div_le_iff₀ hK1_pos]
        have hpow_mul : (16 * (r : ℝ) / η) ^ r * ((η / (8 * (r : ℝ))) * (m : ℝ)) ^ r = (2 * (m : ℝ)) ^ r := by
          rw [← mul_pow]; congr 1; field_simp [hη_pos.ne', hr_rpos.ne']; ring
        calc (K₀ : ℝ) ≤ (2 * (m : ℝ)) ^ r := hK0_le
          _ = (16 * (r : ℝ) / η) ^ r * ((η / (8 * (r : ℝ))) * (m : ℝ)) ^ r := hpow_mul.symm
          _ ≤ (16 * (r : ℝ) / η) ^ r * (K₁ : ℝ) := mul_le_mul_of_nonneg_left hK1_ge (by positivity)
      have hN_div : (N : ℝ) / (K₁ : ℝ) = 1 + (K₀ : ℝ) / (K₁ : ℝ) := by
        dsimp only [N]; push_cast; rw [add_div, div_self hK1_pos.ne']; ring
      rw [hN_div]; dsimp only [C_NK]; linarith only [hK0_div]
    -- Reduce `hcontra` by dividing both sides by `K₁ > 0`:
    rw [show (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) = (K₁ : ℝ) * (γ * H) by
      dsimp only [γ]; field_simp [hH_pos.ne']]
    suffices hdiv_goal :
        ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) + ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 +
        ((((U_cnt * C₀ : ℕ) : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
                (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
        δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
        δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
        (L : ℝ) * Real.log (Q : ℝ) < γ * H by
      have hmul := mul_lt_mul_of_pos_left hdiv_goal hK1_pos
      have hlhs_eq : (K₁ : ℝ) * (((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) + ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 +
          ((((U_cnt * C₀ : ℕ) : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
          δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
                  (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
          δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
          δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
          (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
          (L : ℝ) * Real.log (Q : ℝ)) =
          (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 +
          (K₁ : ℝ) * (((((U_cnt * C₀ : ℕ) : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
            δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
                    (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
            δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
            δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
            (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
            (L : ℝ) * Real.log (Q : ℝ)) := by field_simp [hK1_pos.ne']; ring
      linarith only [hmul, hlhs_eq]
    -- Main term 1: `δ * max W_pos W_neg ≤ δ * H`:
    have hmaxW_le : max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
        (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ H := by
      refine max_le ?_ ?_
      · have hle_x : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ Real.log (x : ℝ) := by
          have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), q_fn k ∈ Px ∧ e_fn k = x.factorization (q_fn k) := fun k hk => by
            have hσ1 : σ_fn k = 1 := (Finset.mem_filter.mp hk).2
            have hpx : q_fn k ∈ Px := by dsimp only [σ_fn] at hσ1; split_ifs at hσ1 with h; exact h
            have hqy : y.factorization (q_fn k) = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hd =>
                (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpx).1) hd)
            exact ⟨hpx, by dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]⟩
          have hsum_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤
              ∑ q ∈ x.primeFactors, (x.factorization q : ℝ) * Real.log (q : ℝ) := by
            have himg : (∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = 1)).image q_fn, (x.factorization q : ℝ) * Real.log (q : ℝ)) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (x.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
              Finset.sum_image (fun a _ b _ h => hq_inj h)
            calc _ = ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (x.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
                  Finset.sum_congr rfl fun k hk => by rw [(h1 k hk).2]
              _ = ∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = 1)).image q_fn, (x.factorization q : ℝ) * Real.log (q : ℝ) :=
                  himg.symm
              _ ≤ ∑ q ∈ x.primeFactors, (x.factorization q : ℝ) * Real.log (q : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun q hq => by rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp (h1 k hk).1).1)
                    (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)))
          rwa [← log_eq_sum_factorization_mul_log (by omega : 0 < x)] at hsum_eq
        exact le_trans hle_x hx_le_H
      · have hle_y : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ Real.log (y : ℝ) := by
          have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), q_fn k ∈ Py ∧ e_fn k = y.factorization (q_fn k) := fun k hk => by
            have hσm : σ_fn k = -1 := (Finset.mem_filter.mp hk).2
            have hnpx : q_fn k ∉ Px := by dsimp only [σ_fn] at hσm; split_ifs at hσm with h; exact h
            have hpy : q_fn k ∈ Py := (Finset.mem_union.mp (hq_mem k)).resolve_left hnpx
            have hqx : x.factorization (q_fn k) = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hd =>
                (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpy).1))
            exact ⟨hpy, by dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]⟩
          have hsum_eq : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤
              ∑ q ∈ y.primeFactors, (y.factorization q : ℝ) * Real.log (q : ℝ) := by
            have himg : (∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = -1)).image q_fn, (y.factorization q : ℝ) * Real.log (q : ℝ)) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (y.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
              Finset.sum_image (fun a _ b _ h => hq_inj h)
            calc _ = ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (y.factorization (q_fn k) : ℝ) * Real.log (q_fn k : ℝ) :=
                  Finset.sum_congr rfl fun k hk => by rw [(h1 k hk).2]
              _ = ∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = -1)).image q_fn, (y.factorization q : ℝ) * Real.log (q : ℝ) :=
                  himg.symm
              _ ≤ ∑ q ∈ y.primeFactors, (y.factorization q : ℝ) * Real.log (q : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun q hq => by rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp (h1 k hk).1).1)
                    (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)))
          rwa [← log_eq_sum_factorization_mul_log (by omega : 0 < y)] at hsum_eq
        exact le_trans hle_y hy_le_H
    -- Main term 2: `L * log Q ≤ ((1 + 4 η) / (1 + δ_c)) * (γ - δ) * H`:
    have hLlogQ_le : (L : ℝ) * Real.log (Q : ℝ) ≤ ((1 + 4 * η) / (1 + δ_c)) * (γ - δ) * H := by
      have hκc : κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * c * γ ^ (1 / (r : ℝ)) = (r : ℝ) / ((r : ℝ) + 1) := by
        have hδ_inv : δ ^ (-(1 : ℝ) / (r : ℝ)) = ((r : ℝ) + 1) ^ (1 / (r : ℝ)) * γ ^ (-(1 : ℝ) / (r : ℝ)) := by
          dsimp only [δ]
          rw [div_eq_mul_inv, Real.mul_rpow hγ_pos.le (by positivity),
              Real.inv_rpow (by linarith only [hr_rpos] : (0 : ℝ) ≤ (r : ℝ) + 1),
              ← Real.rpow_neg (by linarith only [hr_rpos] : (0 : ℝ) ≤ (r : ℝ) + 1),
              neg_div, neg_neg, mul_comm]
        have hγ_cancel : γ ^ (-(1 : ℝ) / (r : ℝ)) * γ ^ (1 / (r : ℝ)) = 1 := by
          rw [← Real.rpow_add hγ_pos, show -(1 : ℝ) / (r : ℝ) + 1 / (r : ℝ) = 0 by ring, Real.rpow_zero]
        have hr1_split : ((r : ℝ) + 1) ^ (1 + 1 / (r : ℝ)) = ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ (1 / (r : ℝ)) := by
          rw [Real.rpow_add (by linarith only [hr_rpos]), Real.rpow_one]
        dsimp only [c, c_eff, c_sharp]
        rw [hδ_inv, hr1_split]
        have h1 : κ * (((r : ℝ) + 1) ^ (1 / (r : ℝ)) * γ ^ (-(1 : ℝ) / (r : ℝ))) *
            ((r : ℝ) / (((r : ℝ) + 1) * ((r : ℝ) + 1) ^ (1 / (r : ℝ))) / κ) * γ ^ (1 / (r : ℝ)) =
            ((r : ℝ) / ((r : ℝ) + 1)) * (γ ^ (-(1 : ℝ) / (r : ℝ)) * γ ^ (1 / (r : ℝ))) := by
          field_simp [(by linarith only [hκ] : κ ≠ 0), (by linarith only [hr_rpos] : (r : ℝ) + 1 ≠ 0),
            (Real.rpow_pos_of_pos (by linarith only [hr_rpos]) (1 / (r : ℝ))).ne']
        rw [h1, hγ_cancel, mul_one]
      have hγ_sub_δ : γ - δ = ((r : ℝ) / ((r : ℝ) + 1)) * γ := by
        dsimp only [δ]; field_simp [(by linarith only [hr_rpos] : (r : ℝ) + 1 ≠ 0)]; ring
      have hmp_eq : (m : ℝ) * Real.log (p : ℝ) = γ * H := by dsimp only [γ]; field_simp [hH_pos.ne']
      calc (L : ℝ) * Real.log (Q : ℝ)
          ≤ ((1 + 4 * η) * κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * (m : ℝ)) * (θ * Real.log (p : ℝ)) :=
            mul_le_mul hL_le_sharp hlogQ_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))) (by positivity)
        _ = ((1 + 4 * η) / (1 + δ_c)) * (κ * δ ^ (-(1 : ℝ) / (r : ℝ)) * c * γ ^ (1 / (r : ℝ))) * ((m : ℝ) * Real.log (p : ℝ)) := by
            dsimp only [θ]; ring
        _ = ((1 + 4 * η) / (1 + δ_c)) * ((r : ℝ) / ((r : ℝ) + 1)) * (γ * H) := by rw [hκc, hmp_eq]
        _ = ((1 + 4 * η) / (1 + δ_c)) * (γ - δ) * H := by rw [hγ_sub_δ]; ring
    -- Strict positive margin `≥ 10 * M_bud * H`:
    have hmargin : 10 * M_bud * H ≤ (γ - δ) * H - (L : ℝ) * Real.log (Q : ℝ) := by
      have hfrac_le : (1 + 4 * η) / (1 + δ_c) ≤ 1 - δ_c / 2 := by
        rw [div_le_iff₀ (by linarith only [hδc_pos])]; dsimp only [η]; nlinarith only [hδc_pos, hδc_le]
      have hγsub_ge : γ / 2 ≤ γ - δ := by
        have h1 : δ ≤ γ / 2 := by
          dsimp only [δ]; rw [div_le_div_iff₀ (by linarith only [hr_rpos]) (by norm_num)]; nlinarith only [hγ_pos, hr_ge1]
        linarith only [h1]
      have h1 : (δ_c / 2) * (γ - δ) * H ≤ (γ - δ) * H - (L : ℝ) * Real.log (Q : ℝ) := by
        have hsub : (1 - (1 + 4 * η) / (1 + δ_c)) * (γ - δ) * H ≥ (δ_c / 2) * (γ - δ) * H := by
          have h2 : δ_c / 2 ≤ 1 - (1 + 4 * η) / (1 + δ_c) := by linarith only [hfrac_le]
          have hγsub_nn : 0 ≤ (γ - δ) * H := mul_nonneg (by linarith only [hγsub_ge, hγ_pos]) hH_pos.le
          nlinarith only [h2, hγsub_nn]
        linarith only [hLlogQ_le, hsub]
      have h2 : 10 * M_bud ≤ (δ_c / 2) * (γ - δ) := by
        dsimp only [M_bud]; nlinarith only [hγsub_ge, hγ_ge, hδc_pos]
      exact le_trans (mul_le_mul_of_nonneg_right h2 hH_pos.le) h1
    -- Error budget 1: `(N / K₁) * log N ≤ M_bud * H`:
    have herr1 : ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) ≤ M_bud * H := by
      have hlogN_le : Real.log (N : ℝ) ≤ (2 * (r : ℝ) + 2) * Real.log (R : ℝ) := by
        have hN_le2 : (N : ℝ) ≤ (R : ℝ) ^ (2 * r + 2) := by
          have hD1m_r : (D₁ : ℝ) ≤ (m : ℝ) := by
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith only [hD1_le, hη_le, hm_nn]
          have hD1m : D₁ ≤ m := by exact_mod_cast hD1m_r
          have hK0_le : K₀ ≤ (2 * m) ^ r := le_trans (card_simplexR_le_pow r D₀) (Nat.pow_le_pow_left (by dsimp only [D₀]; omega) r)
          have hK1_le : K₁ ≤ (2 * m) ^ r := le_trans (card_simplexR_le_pow r D₁) (Nat.pow_le_pow_left (by omega) r)
          have hm_le_R : (m : ℝ) ≤ (R : ℝ) := by
            have h1 : (m : ℝ) * Real.log (p : ℝ) ≤ H := (div_le_one hH_pos).mp hγ_le1
            have hlp1 : 1 ≤ Real.log (p : ℝ) := by
              have hlogR10 : 1000 / ε ≤ Real.log (R : ℝ) := le_trans (le_max_left _ _) hR_log_big
              have h1' := mul_le_mul_of_nonneg_left hlogR10 (show (0 : ℝ) ≤ ε / 8 by positivity)
              have h2' : (ε / 8) * (1000 / ε) = 125 := by field_simp [hε_pos.ne']; norm_num
              linarith only [hlogp_ge, h1', h2']
            nlinarith only [h1, hlp1, hR_H_le]
          have hN_r : (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := by exact_mod_cast (by dsimp only [N]; omega : N ≤ 2 * (2 * m) ^ r)
          calc (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := hN_r
            _ ≤ (R : ℝ) * ((R : ℝ) ^ 2) ^ r :=
                mul_le_mul hR_ge2 (pow_le_pow_left₀ (by positivity) (by nlinarith only [hm_le_R, hR_ge2]) r) (by positivity) hR_pos.le
            _ = (R : ℝ) ^ (2 * r + 1) := by rw [← pow_mul]; ring
            _ ≤ (R : ℝ) ^ (2 * r + 2) := pow_le_pow_right₀ (by linarith only [hR_ge2]) (by omega)
        have hN_pos : (0 : ℝ) < (N : ℝ) := by
          have : 1 ≤ N := by dsimp only [N]; have := card_simplexR_pos (r := r) hD1_pos; omega
          exact_mod_cast this
        have h1 := Real.log_le_log hN_pos hN_le2
        rw [Real.log_pow] at h1; push_cast at h1; exact h1
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
        have : 1 ≤ N := by dsimp only [N]; have := card_simplexR_pos (r := r) hD1_pos; omega
        exact_mod_cast this
      calc ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ)
          ≤ C_NK * ((2 * (r : ℝ) + 2) * Real.log (R : ℝ)) :=
            mul_le_mul hNK1_le hlogN_le (Real.log_nonneg hN_ge1) (by linarith only [hCNK_ge1])
        _ ≤ (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) := by
            have : C_NK * (2 * (r : ℝ) + 2) ≤ 2 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1]
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this hlogR_pos.le
        _ ≤ M_bud * (R : ℝ) ^ (E + ε) := (div_le_iff₀ hMbud_pos).mp hRt3 |>.trans (by ring_nf; rfl)
        _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le
    -- Error budget 2: `(N / K₁) * L * log 2 ≤ M_bud * H`:
    have herr2 : ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 ≤ M_bud * H := by
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlogR_ge : C_NK * 4 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * (8 / ε) / M_bud ≤ Real.log (R : ℝ) :=
        le_trans (le_max_right _ _) hR_log_big
      calc ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2
          ≤ C_NK * (2 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * ((8 / ε) * (H / Real.log (R : ℝ)))) * 1 := by
            refine mul_le_mul ?_ hlog2_le1 (Real.log_nonneg (by norm_num)) (by positivity)
            exact mul_le_mul hNK1_le (le_trans hL_le_2min (mul_le_mul_of_nonneg_left hm_le_raw (by positivity)))
              (Nat.cast_nonneg L) (by linarith only [hCNK_ge1])
        _ = (C_NK * 2 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * (8 / ε) / Real.log (R : ℝ)) * H := by ring
        _ ≤ M_bud * H := by
            refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
            rw [div_le_iff₀ hlogR_pos]
            have h1 := (div_le_iff₀ hMbud_pos).mp hlogR_ge
            have hnn : 0 ≤ C_NK * 2 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * (8 / ε) := by positivity
            linarith only [h1, hnn, show C_NK * 4 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * (8 / ε) =
              2 * (C_NK * 2 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * (8 / ε)) by ring]
    -- Error budget 3: `(ξ_max * L + 1 + δ) * log(a₀ b₀) ≤ M_bud * H`:
    have herr3 : ((((U_cnt * C₀ : ℕ) : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ M_bud * H := by
      have hlog_a0b0_nn : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast (by nlinarith only [ha0_pos, hb0_pos] : 1 ≤ a₀ * b₀))
      have hξL_le : (((U_cnt * C₀ : ℕ) : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ)) * (L : ℝ) ≤
          (16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε) * (R : ℝ) ^ (-(ε / 3)) * H := by
        have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) := by
          have h1 : 1000 / ε ≤ Real.log (R : ℝ) := le_trans (le_max_left _ _) hR_log_big
          have h2 : (1 : ℝ) ≤ 1000 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
          linarith only [h1, h2]
        have hL_H : (L : ℝ) ≤ (16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε) * H := by
          calc (L : ℝ) ≤ 2 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * ((8 / ε) * (H / Real.log (R : ℝ))) :=
                le_trans hL_le_2min (mul_le_mul_of_nonneg_left hm_le_raw (by positivity))
            _ = (16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε) * (H / Real.log (R : ℝ)) := by ring
            _ ≤ (16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε) * H :=
                mul_le_mul_of_nonneg_left (div_le_self hH_pos.le hlogR_ge1) (by positivity)
        calc (((U_cnt * C₀ : ℕ) : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ)) * (L : ℝ)
            ≤ (R : ℝ) ^ (-(ε / 3)) * ((16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε) * H) :=
              mul_le_mul (le_trans hξ_max_le_goal hξmg_le_R) hL_H (Nat.cast_nonneg L) (by positivity)
          _ = (16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε) * (R : ℝ) ^ (-(ε / 3)) * H := by ring
      have h1_le_H : (1 + δ) ≤ 3 * (R : ℝ) ^ (-(ε / 3)) * H := by
        have hpow : (R : ℝ) ^ (-(ε / 3)) * (R : ℝ) ^ (E + ε) = (R : ℝ) ^ (E + 2 * ε / 3) := by
          rw [← Real.rpow_add hR_pos]; congr 1; ring
        have hge1 : 1 ≤ (R : ℝ) ^ (E + 2 * ε / 3) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
        have hle : 1 ≤ (R : ℝ) ^ (-(ε / 3)) * H := by
          calc (1 : ℝ) ≤ (R : ℝ) ^ (E + 2 * ε / 3) := hge1
            _ = (R : ℝ) ^ (-(ε / 3)) * (R : ℝ) ^ (E + ε) := hpow.symm
            _ ≤ (R : ℝ) ^ (-(ε / 3)) * H := mul_le_mul_of_nonneg_left hH_big.le (by positivity)
        linarith only [hle, hδ_lt1]
      have hpow_comb : (R : ℝ) ^ (-(ε / 3)) * (R : ℝ) ^ (ε / 4) = ((R : ℝ) ^ (ε / 12))⁻¹ := by
        rw [← Real.rpow_add hR_pos, ← Real.rpow_neg hR_pos.le]; congr 1; ring
      calc ((((U_cnt * C₀ : ℕ) : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
            δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
          = ((((U_cnt * C₀ : ℕ) : ℝ) / (e_fn ⟨0, hs_pos⟩ : ℝ)) * (L : ℝ) + (1 + δ)) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
        _ ≤ ((16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε + 3) * (R : ℝ) ^ (-(ε / 3)) * H) * (K_s * (R : ℝ) ^ (ε / 4)) := by
            refine mul_le_mul (by linarith only [hξL_le, h1_le_H]) hlog_a0b0_le hlog_a0b0_nn (by positivity)
        _ = ((16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε + 3) * K_s * ((R : ℝ) ^ (-(ε / 3)) * (R : ℝ) ^ (ε / 4))) * H := by ring
        _ = ((16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε + 3) * K_s / (R : ℝ) ^ (ε / 12)) * H := by
            rw [hpow_comb, div_eq_mul_inv ((16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε + 3) * K_s)]
        _ ≤ M_bud * H := by
            refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
            rw [div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
            have h1 := (div_le_iff₀ hMbud_pos).mp hRt2
            linarith only [h1]
    -- Error budget 4: `δ * |log α_r| ≤ M_bud * H`:
    have herr4 : δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| ≤ M_bud * H := by
      have hα_r_eq : (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))) = (x : ℝ) / (y : ℝ) := by
        have hq_cast := congrArg (Rat.cast : ℚ → ℝ) hα_val_eq
        push_cast at hq_cast
        have hs_ne : (s_α : ℝ) ≠ 0 := by rcases hs_α with h | h <;> rw [h] <;> norm_num
        have h1 : (s_α : ℝ) * ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)))) =
            (s_α : ℝ) * ((x : ℝ) / (y : ℝ)) := by linear_combination hq_cast
        exact mul_left_cancel₀ hs_ne h1
      rw [hα_r_eq, Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))]
      have habs_le : |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ K_hb * (R : ℝ) ^ (ε / 16) := by
        rw [abs_le]; constructor <;> linarith only [hx_le_H, hy_le_H, hgap_x, hgap_y]
      have hpow_le : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (E + ε) := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hE_pos, hε_pos])
      calc δ * |Real.log (x : ℝ) - Real.log (y : ℝ)|
          ≤ 1 * (K_hb * (R : ℝ) ^ (ε / 16)) := mul_le_mul hδ_lt1.le habs_le (abs_nonneg _) (by norm_num)
        _ = K_hb * (R : ℝ) ^ (ε / 16) := one_mul _
        _ ≤ (M_bud * (R : ℝ) ^ (ε / 12)) * (R : ℝ) ^ (ε / 16) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : M_bud * ((2 * K_hb + K_s) * (10 / M_bud)) ≤ M_bud * (R : ℝ) ^ (ε / 12) :=
              mul_le_mul_of_nonneg_left hRt1 hMbud_pos.le
            have hsimp : M_bud * ((2 * K_hb + K_s) * (10 / M_bud)) = 10 * (2 * K_hb + K_s) := by
              field_simp [hMbud_pos.ne']
            linarith only [h1, hsimp, hK_hb, hK_s]
        _ = M_bud * ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16)) := by ring
        _ ≤ M_bud * (R : ℝ) ^ (E + ε) := mul_le_mul_of_nonneg_left hpow_le hMbud_pos.le
        _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le
    -- Error budget 5: `(2 * L / B_const + 1) * W_all ≤ 2 * M_bud * H`:
    have herr5 : (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ 2 * M_bud * H := by
      have hWall_le : ∑ k : Fin s, Real.log (q_fn k : ℝ) ≤ Real.log (R : ℝ) := by
        have hpos_q : ∀ k ∈ (Finset.univ : Finset (Fin s)), (q_fn k : ℝ) ≠ 0 := fun k _ =>
          (Nat.cast_pos.mpr (hq_prime k).pos).ne'
        rw [← Real.log_prod hpos_q]
        have hprod_eq : ∏ k : Fin s, (q_fn k : ℝ) = ((∏ q ∈ Pxy, q : ℕ) : ℝ) := by
          rw [← hq_surj, Nat.cast_prod, Finset.prod_image (fun a _ b _ h => hq_inj h)]
        rw [hprod_eq]
        exact Real.log_le_log (by exact_mod_cast Finset.prod_pos fun q hq =>
          (by rcases Finset.mem_union.mp hq with h | h <;> exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos))
          (by exact_mod_cast hPxy_prod_le)
      have hWall_nn : 0 ≤ ∑ k : Fin s, Real.log (q_fn k : ℝ) :=
        Finset.sum_nonneg fun k _ => Real.log_nonneg (by exact_mod_cast (hq_prime k).one_lt.le)
      have hterm1 : (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ M_bud * H := by
        calc (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ))
            ≤ (2 * (2 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * ((8 / ε) * (H / Real.log (R : ℝ)))) / (B_const : ℝ)) * Real.log (R : ℝ) := by
              refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (le_trans hL_le_2min (mul_le_mul_of_nonneg_left hm_le_raw (by positivity))) (by norm_num)) (by positivity))
                hWall_le hWall_nn (by positivity)
          _ = (32 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / (ε * (B_const : ℝ))) * H := by
              field_simp [hlogR_pos.ne', hε_pos.ne', (show (0 : ℝ) < (B_const : ℝ) by exact_mod_cast hB_pos).ne']; ring
          _ ≤ M_bud * H := by
              refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
              have hB_rpos : (0 : ℝ) < (B_const : ℝ) := by exact_mod_cast hB_pos
              rw [div_le_iff₀ (mul_pos hε_pos hB_rpos)]
              have h1 := (div_le_iff₀ (mul_pos hε_pos hMbud_pos)).mp hB_big
              linarith only [h1]
      have hterm2 : Real.log (R : ℝ) ≤ M_bud * H := by
        have h1 : (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * (R : ℝ) ^ (E + ε) := by
          have h1' : (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (E + ε) * M_bud :=
            (div_le_iff₀ hMbud_pos).mp hRt3
          linarith only [h1']
        have h2 : Real.log (R : ℝ) ≤ (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) := by
          have : 1 ≤ 2 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1, hr_rpos]
          nlinarith only [this, hlogR_pos]
        exact le_trans (le_trans h2 h1) (mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le)
      linarith only [hterm1, hterm2, hWall_le]
    have hδW_le : δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
        (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ δ * H :=
      mul_le_mul_of_nonneg_left hmaxW_le hδ_pos.le
    nlinarith only [hδW_le, hmargin, herr1, herr2, herr3, herr4, herr5, hMbud_pos, hH_pos]

/-- **핵심 정리 59.6 (`conditional_global_abc_of_bohr_simplex_zero_free` — Wall 1 → 전역 `abc` 환원 정리)**:
임의의 고정 차원 $r \ge 1$과 영점 추정 상수 $\kappa \ge 1$에 대해,
순수 다항식 성질 `BohrSimplexPolyZeroFree r κ`가 성립하면
$$\forall \varepsilon > 0,\quad \exists C > 0,\quad \forall a, b, c \in \mathbb{N}\ (\gcd(a,b)=1,\ a+b=c),\quad
  \log c \le C \cdot \operatorname{rad}(a b c)^{\frac{1 - c_r / \kappa}{3} + \varepsilon}$$
이 무조건 도출된다! -/
theorem conditional_global_abc_of_bohr_simplex_zero_free
    {r : ℕ} (hr : 1 ≤ r) {κ : ℝ} (hκ : 1 ≤ κ)
    (hbohr : BohrSimplexPolyZeroFree r κ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ C * ((rad (a * b * c) : ℝ) ^ (E_eff r κ + ε)) := by
  intro ε₀ hε₀
  set ε : ℝ := min ε₀ (1 / 10)
  have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
  have hε_le : ε ≤ 1 / 10 := min_le_right _ _
  have hε_le_0 : ε ≤ ε₀ := min_le_left _ _
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  set c := c_eff r κ
  set E := E_eff r κ
  have hc_pos : 0 < c := c_eff_pos hr hκ
  have hc_lt1 : c < 1 := c_eff_lt_one hr hκ
  have hE_pos : 0 < E := E_eff_pos hr hκ
  have hE_lt3 : E < 1 / 3 := E_eff_lt_third hr hκ
  set δ_c := min (E * ε / 10) (1 / 10)
  have hδc_pos : 0 < δ_c := lt_min (by positivity) (by norm_num)
  have hδc_le : δ_c ≤ 1 / 10 := min_le_right _ _
  have hδc_leE : δ_c ≤ E * ε / 10 := min_le_left _ _
  set η := δ_c / 20
  have hη_pos : 0 < η := by positivity
  set δ_min := (ε ^ 2 / 1000) / ((r : ℝ) + 1) / 2
  have hδmin_pos : 0 < δ_min := by positivity
  have hδmin_lt1 : δ_min < 1 := by
    have h1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le])
    have h2 : (ε ^ 2 / 1000) / ((r : ℝ) + 1) ≤ ε ^ 2 / 1000 := div_le_self (by positivity) (by linarith only [hr_rpos])
    dsimp only [δ_min]; linarith only [h1, h2]
  -- Extract uniform Wall-1 thresholds `(ratio_min, ξ_cap, M_min)`:
  obtain ⟨ratio_min, ξ_cap, M_min, hratio_ge2, hξcap_pos, hMmin_pos, horacle⟩ :=
    hbohr hr η δ_min hη_pos hδmin_pos hδmin_lt1
  set M_bud := δ_c * ε ^ 2 / 40000
  have hMbud_pos : 0 < M_bud := by positivity
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set ξ_target := min ξ_cap (min (δ_min / 2) (η * δ_min / (4 * (r : ℝ))))
  have hξt_pos : 0 < ξ_target := lt_min hξcap_pos (lt_min (by positivity) (by positivity))
  set B_const : ℕ := max 1 (⌈32 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / (ε * M_bud)⌉₊ + 1)
  have hB_pos : 1 ≤ B_const := le_max_left _ _
  have hB_big : 32 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / (ε * M_bud) ≤ (B_const : ℝ) := by
    have h1 : 32 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / (ε * M_bud) ≤ (⌈32 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / (ε * M_bud)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : ⌈32 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / (ε * M_bud)⌉₊ ≤ B_const :=
      le_trans (Nat.le_succ _) (le_max_right _ _)
    exact le_trans h1 (by exact_mod_cast h2)
  set C_pig : ℝ := ((2 * ratio_min : ℕ) : ℝ) ^ (2 * r) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)
  -- Collect global auxiliary bounds:
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_global_abc_exp_one_third (1 / 6) (by norm_num)
  obtain ⟨K_hb, hKhb1, hKhb_raw⟩ := unconditional_hyperbalanced_prime_power_reduction (ε := ε / 4) (by positivity)
  have hKhb : ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
      Real.log (c : ℝ) ≤ K_hb * (rad (a * b * c) : ℝ) ^ (ε / 4) ∨
      (Real.log (c : ℝ) - Real.log (a : ℝ) ≤ K_hb * (rad (a * b * c) : ℝ) ^ ((ε / 4) / 4) ∧
       Real.log (c : ℝ) - Real.log (b : ℝ) ≤ K_hb * (rad (a * b * c) : ℝ) ^ ((ε / 4) / 4)) := fun a b c ha hb hcop habc => by
    rcases hKhb_raw a b c ha hb hcop habc with h1 | ⟨h2, h3, _, _, _⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h2, h3⟩
  obtain ⟨K_s, hKs1, hKs⟩ := unconditional_smooth_part_abc_bound (ε := ε / 8) (by positivity)
  -- Assemble all finite large-`R` thresholds:
  set A_log : ℝ := max (1000 / ε) (C_NK * 4 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) * (8 / ε) / M_bud)
  set A1 : ℝ := max ((2 * K_hb + K_s) * (10 / M_bud))
      (max ((16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε + 3) * K_s / M_bud) ((2 * K_hb + K_s) * (100 / ε)))
  set β5 : ℝ := (ε / 8) * (c * (ε ^ 2 / 1000) ^ (1 / (r : ℝ)) / (1 + δ_c))
  have hβ5_pos : 0 < β5 := by positivity
  obtain ⟨T3, _, hT3⟩ := exists_thresh_log_rpow_le_r ((2 * C_NK * ((r : ℝ) + 2) + 2) / M_bud) (E + ε) (by positivity) (by positivity)
  obtain ⟨T4, _, hT4⟩ := exists_thresh_log_rpow_le_r (10 ^ 6 * (r : ℝ) / (η * ε ^ 2)) (E + ε) (by positivity) (by positivity)
  obtain ⟨T6, _, hT6⟩ := exists_thresh_log_rpow_le_r ((10 ^ 6 * (C_pig + 1) / (ε ^ 2 * min ξ_target 1)) * (M_min + 2)) (ε / 6)
    (by have : 0 < min ξ_target 1 := lt_min hξt_pos (by norm_num); positivity) (by positivity)
  set R0_real : ℝ :=
    max (max (max (K0 ^ 2 + 1) (Real.exp A_log)) (max (A1 ^ (12 / ε)) ((4 : ℝ) ^ (1 / β5))))
        (max (max ((1 / ξ_target) ^ (3 / ε)) T3) (max T4 T6))
  set R0 : ℕ := max 2 (⌈R0_real⌉₊ + 1)
  set C_small : ℝ := K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2)
  set C_tot : ℝ := max C_small (max K_hb 1)
  have hC_ge1 : 1 ≤ C_tot := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C_tot, by linarith only [hC_ge1], ?_⟩
  intro a b c_nat ha hb hcop habc
  set R : ℕ := rad (a * b * c_nat)
  have hc1 : 1 ≤ c_nat := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c_nat ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_r])
  suffices hmain : Real.log (c_nat : ℝ) ≤ C_tot * (R : ℝ) ^ (E + ε) by
    have hmono : (R : ℝ) ^ (E + ε) ≤ (R : ℝ) ^ (E + ε₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_le_0])
    exact le_trans hmain (mul_le_mul_of_nonneg_left hmono (by linarith only [hC_ge1]))
  by_cases hR_small : R ≤ R0
  · have h1 := hK0 a b c_nat ha hb hcop habc
    have h13_eq : (1 : ℝ) / 3 + 1 / 6 = 1 / 2 := by norm_num
    rw [h13_eq] at h1
    have hRle2 : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R0 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow hR_pos.le (by exact_mod_cast hR_small) (by norm_num)
    have hRpow1 : (1 : ℝ) ≤ (R : ℝ) ^ (E + ε) :=
      Real.one_le_rpow (by linarith only [hR_r]) (by linarith only [hE_pos, hε_pos])
    calc Real.log (c_nat : ℝ) ≤ K0 * (R : ℝ) ^ ((1 : ℝ) / 2) := h1
      _ ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hRle2 hK0_pos.le
      _ = C_small * 1 := by dsimp only [C_small]; ring
      _ ≤ C_tot * (R : ℝ) ^ (E + ε) := mul_le_mul (le_max_left _ _) hRpow1 (by norm_num) (by linarith only [hC_ge1])
  push Not at hR_small
  have hR_gt_real : R0_real < (R : ℝ) := by
    have h1 : (R0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_small
    have h2 : R0_real ≤ (⌈R0_real⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈R0_real⌉₊ : ℝ) + 1 ≤ (R0 : ℝ) := by exact_mod_cast le_max_right 2 (⌈R0_real⌉₊ + 1)
    linarith only [h1, h2, h3]
  have hR_log_big : A_log ≤ Real.log (R : ℝ) := by
    have h1 : Real.exp A_log ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hR_gt_real.le
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hR_A1 : A1 ≤ (R : ℝ) ^ (ε / 12) := by
    have h1 : A1 ^ (12 / ε) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hR_gt_real.le
    have hA1_pos : 0 < A1 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hA1_pos.le _) h1 (show (0 : ℝ) ≤ ε / 12 by positivity)
    rw [← Real.rpow_mul hA1_pos.le, show (12 / ε) * (ε / 12) = 1 by field_simp [hε_pos.ne'], Real.rpow_one] at h2
    exact h2
  have hR_Rt1 : (2 * K_hb + K_s) * (10 / M_bud) ≤ (R : ℝ) ^ (ε / 12) := le_trans (le_max_left _ _) hR_A1
  have hR_Rt2 : (16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε + 3) * K_s / M_bud ≤ (R : ℝ) ^ (ε / 12) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_A1
  have hR_Rt1_hb : (2 * K_hb + K_s) * (100 / ε) ≤ (R : ℝ) ^ (ε / 12) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR_A1
  have hR_Rt5 : (4 : ℝ) ≤ (R : ℝ) ^ β5 := by
    have h1 : (4 : ℝ) ^ (1 / β5) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hR_gt_real.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 hβ5_pos.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hβ5_pos.ne', Real.rpow_one] at h2; exact h2
  have hR_Rt7 : 1 / ξ_target ≤ (R : ℝ) ^ (ε / 3) := by
    have h1 : (1 / ξ_target) ^ (3 / ε) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hR_gt_real.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ ε / 3 by positivity)
    rw [← Real.rpow_mul (by positivity), show (3 / ε) * (ε / 3) = 1 by field_simp [hε_pos.ne'], Real.rpow_one] at h2
    exact h2
  have hR_Rt3 : (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ (E + ε) := by
    have h1 := hT3 (R : ℝ) (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hR_gt_real.le)
    rwa [div_mul_eq_mul_div] at h1
  have hR_Rt4 : (10 ^ 6 * (r : ℝ) / (η * ε ^ 2)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (E + ε) :=
    hT4 (R : ℝ) (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR_gt_real.le)
  have hR_Rt6 : (10 ^ 6 * (C_pig + 1) / (ε ^ 2 * min ξ_target 1)) * (M_min + 2) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) :=
    hT6 (R : ℝ) (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hR_gt_real.le)
  have hlogc_le_R : Real.log (c_nat : ℝ) ≤ (R : ℝ) := by
    have h1 := hK0 a b c_nat ha hb hcop habc
    have h13_eq : (1 : ℝ) / 3 + 1 / 6 = 1 / 2 := by norm_num
    rw [h13_eq] at h1
    have hK0_sq : K0 ^ 2 ≤ (R : ℝ) := by
      have hle : K0 ^ 2 + 1 ≤ R0_real := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
      linarith only [hle, hR_gt_real]
    have hK0_le : K0 ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := by
      have hroot := Real.rpow_le_rpow (by positivity) hK0_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast K0 2, ← Real.rpow_mul hK0_pos.le] at hroot
      simpa only [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using hroot
    calc Real.log (c_nat : ℝ) ≤ K0 * (R : ℝ) ^ ((1 : ℝ) / 2) := h1
      _ ≤ (R : ℝ) ^ ((1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hK0_le (by positivity)
      _ = (R : ℝ) := by rw [← Real.rpow_add hR_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
  rcases hKhb a b c_nat ha hb hcop habc with hhb_bd | ⟨hgap_a, hgap_b⟩
  · have hC : K_hb ≤ C_tot := le_trans (le_max_left _ _) (le_max_right _ _)
    have hr' : (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ (E + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hE_pos, hε_pos])
    exact le_trans hhb_bd (mul_le_mul hC hr' (by positivity) (by linarith only [hC_ge1]))
  by_contra hnot; push Not at hnot
  set H : ℝ := Real.log (c_nat : ℝ)
  have hH_big : (R : ℝ) ^ (E + ε) < H :=
    lt_of_le_of_lt (by have h1 := mul_le_mul_of_nonneg_right hC_ge1 (Real.rpow_nonneg hR_pos.le (E + ε)); linarith only [h1]) hnot
  have hH_pos : 0 < H := lt_trans (Real.rpow_pos_of_pos hR_pos _) hH_big
  have hgap_a' : H - Real.log (a : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16) := by
    simpa only [show (ε / 4) / 4 = ε / 16 by ring] using hgap_a
  have hgap_b' : H - Real.log (b : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16) := by
    simpa only [show (ε / 4) / 4 = ε / 16 by ring] using hgap_b
  have hgap_c' : H - Real.log (c_nat : ℝ) ≤ K_hb * (R : ℝ) ^ (ε / 16) := by rw [sub_self]; positivity
  have hsmooth : ∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
      ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤ K_s * (R : ℝ) ^ (ε / 4) := by
    have h1 := hKs a b c_nat ((R : ℝ) ^ (ε / 8)) ha hb hcop habc (by positivity)
    change ∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
        ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤
        K_s * (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 8) at h1
    have hadd : (R : ℝ) ^ (ε / 8) * (R : ℝ) ^ (ε / 8) = (R : ℝ) ^ (ε / 4) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    rw [mul_assoc K_s, hadd] at h1; exact h1
  set P_big : Finset ℕ := (a * b * c_nat).primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  let γ_fn : ℕ → ℝ := fun q => (((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H
  set P_dom : Finset ℕ := P_big.filter (fun q => ε ^ 2 / 1000 ≤ γ_fn q)
  have hcop_ac : a.Coprime c_nat := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c_nat := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hPbig_card_le : (P_big.card : ℝ) ≤ 8 / ε := by
    have hprod : ∏ q ∈ P_big, q ≤ R :=
      Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
    have h1 := card_large_primes_le_r hR_r (by positivity : (0 : ℝ) < ε / 8) hprod
      (fun q hq => (Finset.mem_filter.mp hq).2)
    rw [le_div_iff₀ hε_pos]; linarith only [h1]
  have hsum_Pbig_ge : 3 - ε / 100 ≤ ∑ q ∈ P_big, γ_fn q := by
    have hlog_abc : Real.log ((a * b * c_nat : ℕ) : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c_nat : ℝ) := by
      push_cast
      rw [Real.log_mul (mul_pos (by exact_mod_cast ha) (by exact_mod_cast hb)).ne' (by exact_mod_cast hc1 : (0 : ℝ) < (c_nat : ℝ)).ne',
          Real.log_mul (by exact_mod_cast ha : (0 : ℝ) < (a : ℝ)).ne' (by exact_mod_cast hb : (0 : ℝ) < (b : ℝ)).ne']
    have hsum_all : Real.log ((a * b * c_nat : ℕ) : ℝ) =
        (∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
          ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) := by
      rw [log_eq_sum_factorization_mul_log (Nat.mul_pos (Nat.mul_pos ha hb) hc1)]
      have hnot : P_big = (a * b * c_nat).primeFactors.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)) := by
        ext q; simp only [P_big, Finset.mem_filter, not_le]
      rw [hnot, Finset.sum_filter_add_sum_filter_not]
    have hsum_Pbig_H : (3 - ε / 100) * H ≤ ∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) := by
      have herr : 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4) ≤ (ε / 100) * H := by
        have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
        have h2 : 2 * K_hb + K_s ≤ (ε / 100) * (R : ℝ) ^ (ε / 12) := by
          have h3 := mul_le_mul_of_nonneg_left hR_Rt1_hb (show (0 : ℝ) ≤ ε / 100 by positivity)
          have hl : (ε / 100) * ((2 * K_hb + K_s) * (100 / ε)) = 2 * K_hb + K_s := by field_simp [hε_pos.ne']
          linarith only [h3, hl]
        have hadd : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ (E + ε) := by
          rw [← Real.rpow_add hR_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hE_pos, hε_pos])
        calc 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4)
            ≤ (2 * K_hb + K_s) * (R : ℝ) ^ (ε / 4) := by nlinarith only [h1, hKhb1]
          _ ≤ ((ε / 100) * (R : ℝ) ^ (ε / 12)) * (R : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (ε / 100) * ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4)) := by ring
          _ ≤ (ε / 100) * (R : ℝ) ^ (E + ε) := mul_le_mul_of_nonneg_left hadd (by positivity)
          _ ≤ (ε / 100) * H := mul_le_mul_of_nonneg_left hH_big.le (by positivity)
      linarith only [hlog_abc, hsum_all, hgap_a', hgap_b', hsmooth, herr]
    have hdiv : ∑ q ∈ P_big, γ_fn q = (∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H := by
      dsimp only [γ_fn]; rw [Finset.sum_div]
    rw [hdiv, le_div_iff₀ hH_pos]; exact hsum_Pbig_H
  have hsum_Pdom_ge : 3 - ε / 50 ≤ ∑ q ∈ P_dom, γ_fn q := by
    have hsplit : ∑ q ∈ P_big, γ_fn q =
        (∑ q ∈ P_dom, γ_fn q) + (∑ q ∈ P_big.filter (fun q => ¬ ε ^ 2 / 1000 ≤ γ_fn q), γ_fn q) :=
      (Finset.sum_filter_add_sum_filter_not P_big (fun q => ε ^ 2 / 1000 ≤ γ_fn q) γ_fn).symm
    have htail : ∑ q ∈ P_big.filter (fun q => ¬ ε ^ 2 / 1000 ≤ γ_fn q), γ_fn q ≤ ε / 100 := by
      calc _ ≤ ∑ _q ∈ P_big.filter (fun q => ¬ ε ^ 2 / 1000 ≤ γ_fn q), (ε ^ 2 / 1000) :=
            Finset.sum_le_sum fun q hq => le_of_lt (not_le.mp (Finset.mem_filter.mp hq).2)
        _ = ((P_big.filter (fun q => ¬ ε ^ 2 / 1000 ≤ γ_fn q)).card : ℝ) * (ε ^ 2 / 1000) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P_big.card : ℝ) * (ε ^ 2 / 1000) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ ≤ (8 / ε) * (ε ^ 2 / 1000) := mul_le_mul_of_nonneg_right hPbig_card_le (by positivity)
        _ = 8 * ε / 1000 := by field_simp [hε_pos.ne']
        _ ≤ ε / 100 := by linarith only [hε_pos]
    linarith only [hsum_Pbig_ge, hsplit, htail]
  -- Algebraic Pigeonhole using the universal 4-line miracle `inv_one_sub_c_eff_rpow_ge`!
  have hexists_good : ∃ p ∈ P_dom,
      (1 - c * (γ_fn p) ^ (1 / (r : ℝ)) / (1 + δ_c)) * (Real.log (p : ℝ) / Real.log (R : ℝ)) < E + ε / 2 := by
    by_contra hnone; push Not at hnone
    have hsum_x_le : ∑ q ∈ P_dom, (Real.log (q : ℝ) / Real.log (R : ℝ)) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hlogR_pos]
      have hpos_q : ∀ q ∈ P_dom, (q : ℝ) ≠ 0 := fun q hq =>
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos).ne'
      rw [← Real.log_prod hpos_q]
      have hprod_le : ∏ q ∈ P_dom, q ≤ R :=
        Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      exact Real.log_le_log (Finset.prod_pos fun q hq =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le)
    have hterm_ge : ∀ q ∈ P_dom,
        ((E + ε / 2) / (1 + ε / 30)) * (γ_fn q / (1 - c)) ≤ Real.log (q : ℝ) / Real.log (R : ℝ) := fun q hq => by
      have hq_pf : q ∈ (a * b * c_nat).primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
      have hγ_le1 : γ_fn q ≤ 1 := by
        dsimp only [γ_fn]; rw [div_le_one hH_pos]
        have hq_dvd : q ∣ a * b * c_nat := Nat.dvd_of_mem_primeFactors hq_pf
        rcases hq_pr.dvd_mul.mp hq_dvd with hab_d | hc_d
        · rcases hq_pr.dvd_mul.mp hab_d with ha_d | hb_d
          · have hnb : ¬ q ∣ b := fun h => hq_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d h)
            have hnc : ¬ q ∣ c_nat := fun h => hq_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd ha_d h)
            have heq : (a * b * c_nat).factorization q = a.factorization q := by
              rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
              simp [Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnc]
            rw [heq]
            have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq_pr.pos) _)
              (by exact_mod_cast Nat.le_of_dvd ha (Nat.ordProj_dvd a q) : (q : ℝ) ^ a.factorization q ≤ (a : ℝ))
            rw [Real.log_pow] at h1
            exact le_trans h1 (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat)))
          · have hna : ¬ q ∣ a := fun h => hq_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hb_d)
            have hnc : ¬ q ∣ c_nat := fun h => hq_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hb_d h)
            have heq : (a * b * c_nat).factorization q = b.factorization q := by
              rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
              simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnc]
            rw [heq]
            have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq_pr.pos) _)
              (by exact_mod_cast Nat.le_of_dvd hb (Nat.ordProj_dvd b q) : (q : ℝ) ^ b.factorization q ≤ (b : ℝ))
            rw [Real.log_pow] at h1
            exact le_trans h1 (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat)))
        · have hna : ¬ q ∣ a := fun h => hq_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hc_d)
          have hnb : ¬ q ∣ b := fun h => hq_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hc_d)
          have heq : (a * b * c_nat).factorization q = c_nat.factorization q := by
            rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
            simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
          rw [heq]
          have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq_pr.pos) _)
            (by exact_mod_cast Nat.le_of_dvd hc1 (Nat.ordProj_dvd c_nat q) : (q : ℝ) ^ c_nat.factorization q ≤ (c_nat : ℝ))
          rwa [Real.log_pow] at h1
      have hγ_nn : 0 ≤ γ_fn q := le_trans (by positivity) (Finset.mem_filter.mp hq).2
      have hmir := inv_one_sub_c_eff_rpow_ge hr hκ hγ_nn hγ_le1
      have hγr_le1 : (γ_fn q) ^ (1 / (r : ℝ)) ≤ 1 := Real.rpow_le_one hγ_nn hγ_le1 (by positivity)
      have hγr_nn : 0 ≤ (γ_fn q) ^ (1 / (r : ℝ)) := Real.rpow_nonneg hγ_nn _
      have hden_ge : 1 - c ≤ 1 - c * (γ_fn q) ^ (1 / (r : ℝ)) := by nlinarith only [hc_pos, hγr_le1]
      have hden_pos : 0 < 1 - c * (γ_fn q) ^ (1 / (r : ℝ)) := by linarith only [hden_ge, hc_lt1]
      have hslack : 1 - c * (γ_fn q) ^ (1 / (r : ℝ)) / (1 + δ_c) ≤ (1 + ε / 30) * (1 - c * (γ_fn q) ^ (1 / (r : ℝ))) := by
        have hdiff : (1 - c * (γ_fn q) ^ (1 / (r : ℝ)) / (1 + δ_c)) - (1 - c * (γ_fn q) ^ (1 / (r : ℝ))) =
            c * (γ_fn q) ^ (1 / (r : ℝ)) * (δ_c / (1 + δ_c)) := by field_simp [(by linarith only [hδc_pos] : 1 + δ_c ≠ 0)]; ring
        have hle_δc : c * (γ_fn q) ^ (1 / (r : ℝ)) * (δ_c / (1 + δ_c)) ≤ δ_c := by
          have h1 : c * (γ_fn q) ^ (1 / (r : ℝ)) ≤ 1 := by nlinarith only [hc_pos, hc_lt1, hγr_nn, hγr_le1]
          have h2 : δ_c / (1 + δ_c) ≤ δ_c := div_le_self hδc_pos.le (by linarith only [hδc_pos])
          calc c * (γ_fn q) ^ (1 / (r : ℝ)) * (δ_c / (1 + δ_c))
              ≤ 1 * δ_c := mul_le_mul h1 h2 (by positivity) (by norm_num)
            _ = δ_c := one_mul _
        have h3E : 3 * E = 1 - c := by dsimp only [E, E_eff]; ring
        have hδ_le : δ_c ≤ (ε / 30) * (1 - c * (γ_fn q) ^ (1 / (r : ℝ))) := by
          nlinarith only [hδc_leE, h3E, hden_ge, hε_pos]
        linarith only [hdiff, hle_δc, hδ_le]
      have hnone_q := hnone q hq
      have hden_sl_pos : 0 < 1 - c * (γ_fn q) ^ (1 / (r : ℝ)) / (1 + δ_c) := by
        have h1 : c * (γ_fn q) ^ (1 / (r : ℝ)) / (1 + δ_c) ≤ c * (γ_fn q) ^ (1 / (r : ℝ)) :=
          div_le_self (by positivity) (by linarith only [hδc_pos])
        linarith only [h1, hden_pos]
      have hx_ge : (E + ε / 2) / ((1 + ε / 30) * (1 - c * (γ_fn q) ^ (1 / (r : ℝ)))) ≤ Real.log (q : ℝ) / Real.log (R : ℝ) := by
        calc (E + ε / 2) / ((1 + ε / 30) * (1 - c * (γ_fn q) ^ (1 / (r : ℝ))))
            ≤ (E + ε / 2) / (1 - c * (γ_fn q) ^ (1 / (r : ℝ)) / (1 + δ_c)) :=
              div_le_div_of_nonneg_left (by positivity) hden_sl_pos hslack
          _ ≤ Real.log (q : ℝ) / Real.log (R : ℝ) := (div_le_iff₀ hden_sl_pos).mpr (by linarith only [hnone_q])
      calc ((E + ε / 2) / (1 + ε / 30)) * (γ_fn q / (1 - c))
          ≤ ((E + ε / 2) / (1 + ε / 30)) * (1 / (1 - c * (γ_fn q) ^ (1 / (r : ℝ)))) :=
            mul_le_mul_of_nonneg_left hmir (by positivity)
        _ = (E + ε / 2) / ((1 + ε / 30) * (1 - c * (γ_fn q) ^ (1 / (r : ℝ)))) := by
            rw [_root_.div_mul_div_comm, mul_one]
        _ ≤ Real.log (q : ℝ) / Real.log (R : ℝ) := hx_ge
    have hsum_ge : ((E + ε / 2) / (1 + ε / 30)) * ((3 - ε / 50) / (1 - c)) ≤ 1 := by
      calc ((E + ε / 2) / (1 + ε / 30)) * ((3 - ε / 50) / (1 - c))
          ≤ ((E + ε / 2) / (1 + ε / 30)) * ((∑ q ∈ P_dom, γ_fn q) / (1 - c)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_Pdom_ge (by linarith only [hc_lt1])) (by positivity)
        _ = ∑ q ∈ P_dom, ((E + ε / 2) / (1 + ε / 30)) * (γ_fn q / (1 - c)) := by
            rw [Finset.sum_div, Finset.mul_sum]
        _ ≤ ∑ q ∈ P_dom, (Real.log (q : ℝ) / Real.log (R : ℝ)) := Finset.sum_le_sum hterm_ge
        _ ≤ 1 := hsum_x_le
    have hgt1 : 1 < ((E + ε / 2) / (1 + ε / 30)) * ((3 - ε / 50) / (1 - c)) := by
      have h3E : 1 - c = 3 * E := by dsimp only [E, E_eff]; ring
      rw [h3E, _root_.div_mul_div_comm, one_lt_div (by positivity)]
      nlinarith only [hE_pos, hE_lt3, hε_pos, hε_le]
    linarith only [hsum_ge, hgt1]
  -- Dispatch the good prime `p ∈ P_dom` to whichever of `a`, `b`, `c_nat` it divides!
  obtain ⟨p, hp_dom, hp_good⟩ := hexists_good
  have hp_big_mem : p ∈ P_big := (Finset.mem_filter.mp hp_dom).1
  have hp_pf : p ∈ (a * b * c_nat).primeFactors := (Finset.mem_filter.mp hp_big_mem).1
  have hp_big : (R : ℝ) ^ (ε / 8) < (p : ℝ) := (Finset.mem_filter.mp hp_big_mem).2
  have hp_γ_ge : ε ^ 2 / 1000 ≤ γ_fn p := (Finset.mem_filter.mp hp_dom).2
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hlog_a_le : Real.log (a : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat))
  have hlog_b_le : Real.log (b : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat))
  have hthresh :
      (2 * K_hb + K_s) * (10 / M_bud) ≤ (R : ℝ) ^ (ε / 12) ∧
      (16 * κ * δ_min ^ (-(1 : ℝ) / (r : ℝ)) / ε + 3) * K_s / M_bud ≤ (R : ℝ) ^ (ε / 12) ∧
      (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ (E + ε) ∧
      (10 ^ 6 * (r : ℝ) / (η * ε ^ 2)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (E + ε) ∧
      (4 : ℝ) ≤ (R : ℝ) ^ (ε / 8 * (c * (ε ^ 2 / 1000) ^ (1 / (r : ℝ)) / (1 + δ_c))) ∧
      (10 ^ 6 * (C_pig + 1) / (ε ^ 2 * min ξ_target 1)) * (M_min + 2) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) ∧
      (1 / ξ_target) ≤ (R : ℝ) ^ (ε / 3) ∧ H ≤ (R : ℝ) :=
    ⟨hR_Rt1, hR_Rt2, hR_Rt3, hR_Rt4, hR_Rt5, hR_Rt6, hR_Rt7, hlogc_le_R⟩
  have hp_dvd_abc : p ∣ a * b * c_nat := Nat.dvd_of_mem_primeFactors hp_pf
  rcases hp_pr.dvd_mul.mp hp_dvd_abc with hp_ab | hp_c
  · rcases hp_pr.dvd_mul.mp hp_ab with hp_a | hp_b
    · have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_a h)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hp_a h)
      have hfact_eq : (a * b * c_nat).factorization p = a.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_nb, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_fn p = ((a.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * b * a = a * b * c_nat := by ring
      exact kill_at_prime_r_dim hr hκ hc1 hb ha hcop_bc.symm hcop_ac.symm hcop.symm
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos hKhb1 hKs1
        le_rfl hlog_b_le hlog_a_le hgap_c' hgap_b' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_a, by omega⟩) hp_big
        (by rwa [← hγ_eq]) (by rwa [← hγ_eq]) hH_big
        hratio_ge2 hξcap_pos hMmin_pos horacle hB_pos hB_big hR_r hR_log_big hthresh
    · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_b)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hp_b h)
      have hfact_eq : (a * b * c_nat).factorization p = b.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_fn p = ((b.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * a * b = a * b * c_nat := by ring
      exact kill_at_prime_r_dim hr hκ hc1 ha hb hcop_ac.symm hcop_bc.symm hcop
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos hKhb1 hKs1
        le_rfl hlog_a_le hlog_b_le hgap_c' hgap_a' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_b, by omega⟩) hp_big
        (by rwa [← hγ_eq]) (by rwa [← hγ_eq]) hH_big
        hratio_ge2 hξcap_pos hMmin_pos horacle hB_pos hB_big hR_r hR_log_big hthresh
  · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hp_c)
    have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hp_c)
    have hfact_eq : (a * b * c_nat).factorization p = c_nat.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
      simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nb]
    have hγ_eq : γ_fn p = ((c_nat.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfact_eq]
    exact kill_at_prime_r_dim hr hκ ha hb hc1 hcop hcop_ac hcop_bc
      (Or.inl habc) rfl hε_pos hε_le hH_pos hKhb1 hKs1
      hlog_a_le hlog_b_le le_rfl hgap_a' hgap_b' hsmooth
      (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_c, by omega⟩) hp_big
      (by rwa [← hγ_eq]) (by rwa [← hγ_eq]) hH_big
      hratio_ge2 hξcap_pos hMmin_pos horacle hB_pos hB_big hR_r hR_log_big hthresh

/-- **핵심 정리 59.7 (`conditional_subpolynomial_abc_of_wall1` — Wall 1 → 임의의 $\varepsilon > 0$ 부다항식 `abc`)**:
모든 차원 $r \ge 1$에서 날카로운 Bohr-단체 영점 추정 `BohrSimplexPolyZeroFree r 1`이 성립하면,
임의의 $\varepsilon > 0$에 대해 상수 $C_\varepsilon > 0$가 존재하여 모든 서로소 $a + b = c$에서
$$\log c \le C_\varepsilon \cdot \operatorname{rad}(a b c)^{\varepsilon}$$
가 성립한다! -/
theorem conditional_subpolynomial_abc_of_wall1
    (hwall1 : ∀ r : ℕ, 1 ≤ r → BohrSimplexPolyZeroFree r 1) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ C * ((rad (a * b * c) : ℝ) ^ ε) := by
  intro ε hε
  obtain ⟨r, hr, hEr⟩ := exists_r_E_sharp_lt (ε := ε / 2) (by positivity)
  obtain ⟨C, hC_pos, hC⟩ :=
    conditional_global_abc_of_bohr_simplex_zero_free hr (le_refl (1 : ℝ)) (hwall1 r hr) (ε / 2) (by positivity)
  refine ⟨C, hC_pos, fun a b c ha hb hcop habc => ?_⟩
  have h1 := hC a b c ha hb hcop habc
  have hR_ge1 : (1 : ℝ) ≤ (rad (a * b * c) : ℝ) := by exact_mod_cast rad_pos (a * b * c)
  have hmono : (rad (a * b * c) : ℝ) ^ (E_eff r 1 + ε / 2) ≤ (rad (a * b * c) : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hR_ge1 (by linarith only [hEr])
  exact le_trans h1 (mul_le_mul_of_nonneg_left hmono hC_pos.le)

end MultiDimShearedEngine

end AbcResearch
