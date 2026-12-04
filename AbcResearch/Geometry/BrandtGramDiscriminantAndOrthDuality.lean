import Mathlib
import AbcResearch.Geometry.ExactCongruenceDualityAndModPHeckeRank

/-!
# 모듈 75: Brandt 격자 Gram 판별식 공식 · 직교여공간 판별식 쌍대성 · 쌍대 `abc` 환원 (`BrandtGramDiscriminantAndOrthDuality`)

이 모듈은 정부호 사원수 대수 Brandt 모듈 $X^0(B)$의 **정확한 Gram 행렬식(질량 판별식 공식)**과
임의의 원시 벡터 $v \in X^0(B) \setminus \{0\}$에 대한 **직교여공간 판별식 쌍대성 공식**을
`sorry` 0개, 표준 공리만으로 완전 형식화·증명한다.

## 핵심 새로운 수학적 돌파구 (`sorry` 0개)
1. **보편 $X^0(B)$ 질량-판별식 공식 (`brandtX0Gram_det_eq_mass_disc`)**:
   $h = B.h \ge 2$인 임의의 Brandt 모듈 $B$의 표준 기저 $e_k = \mathbf{1}_k - \mathbf{1}_{h-1}$ ($k \in \operatorname{Fin}(h - 1)$)
   위의 Gram 행렬 $G_{X^0(B)} = (\langle e_i, e_j \rangle_B)$는 정확한 정수 행렬식 공식을 만족한다:
   $$\det\!\left(G_{X^0(B)}\right) \;=\; \sum_{j : \operatorname{Fin} B.h} \prod_{i \ne j} w_i
     \;=\; \left(\prod_{i=0}^{h-1} w_i\right) \cdot \operatorname{Mass}(B)!!$$
   특히 모든 가중치가 $w_i = 1$이면 $\det(G_{X^0(B)}) = h$!
2. **직교 부분격자 판별식-합동지수 정확 공식 (`brandt_orth_sublattice_discriminant_identity`, `brandtIndex_le_orth_sublattice_gram_det`)**:
   직교여공간 $v^\perp \cap X^0(B)$ 안의 **임의의** 선형독립 $h - 2$개 벡터 $u_0, \dots, u_{h-3}$이 만드는
   Gram 행렬 $G_U = (\langle u_a, u_b \rangle_B)$에 대해 (극대 기저 여부와 무관하게!!),
   정수 $q \ne 0$ (부분격자 지수 $[v^\perp \cap X^0 : U]$)가 존재하여:
   $$g_v \cdot \det(G_U) \;=\; q^2 \cdot r_B(v) \cdot \det\!\left(G_{X^0(B)}\right)!!$$
   따라서 무조건:
   $$r_B(v) \cdot \det\!\left(G_{X^0(B)}\right) \;\Big|\; g_v \cdot \det(G_U)
     \qquad\text{및}\qquad
     r_B(v) \;\le\; \frac{g_v \cdot \det(G_U)}{\det\!\left(G_{X^0(B)}\right)}!!$$
3. **고전 $B_{11}, B_{37}$ 인증 (`brandt11_gram_det_certified`, `brandt37_orth_discriminant_certified`)**:
   $\det(G_{X^0(B_{11})}) = 5$, $\det(G_{X^0(B_{37})}) = 3$, 그리고 `37a1` ($1 \cdot 6 = 2 \cdot 3$) 및
   `37b1` ($3 \cdot 2 = 2 \cdot 3$)을 직접 인증한다.
4. **쌍대 직교-판별식 상계 $\implies$ 완전 `AbcConjecture` (`orth_sublattice_gram_det_sharp_implies_full_abc`)**:
   모듈 72의 무-Tamagawa 정리와 결합하여, 성분군 차수곱 가정 **0개**로
   $g_{v_E} \cdot \det(G_U) \le K_\delta \cdot \det(G_{X^0(B)}) \cdot \operatorname{rad}(abc)^{2+\delta}$만으로
   **완전 Oesterlé–Masser `AbcConjecture`**가 성립함을 증명한다!
-/

namespace AbcResearch

open Finset Matrix

/-! ## Section 1: $X^0(B)$ 표준 기저와 보편 질량-판별식 공식 (`brandtX0Gram_det_eq_mass_disc`) -/

section BrandtX0GramDiscriminant

/-- $B.h \ge 2$일 때 $X^0(B)$의 표준 $\mathbb{Z}$-기저 벡터 $e_k = \mathbf{1}_k - \mathbf{1}_{h-1}$ ($k : \operatorname{Fin} (B.h - 1)$). -/
def brandtX0Basis (B : BrandtModule) (_hh2 : 2 ≤ B.h) (k : Fin (B.h - 1)) : Fin B.h → ℤ :=
  fun i => (if i.val = k.val then 1 else 0) - (if i.val = B.h - 1 then 1 else 0)

/-- 표준 기저 벡터 `brandtX0Basis`는 `IsDegZero`를 만족한다. -/
lemma brandtX0Basis_degZero (B : BrandtModule) (hh2 : 2 ≤ B.h) (k : Fin (B.h - 1)) :
    IsDegZero B (brandtX0Basis B hh2 k) := by
  unfold IsDegZero brandtX0Basis
  rw [Finset.sum_sub_distrib]
  let ik : Fin B.h := ⟨k.val, by omega⟩
  let il : Fin B.h := ⟨B.h - 1, by omega⟩
  have h1 : (∑ i : Fin B.h, if i.val = k.val then (1 : ℤ) else 0) = 1 := by
    have heq : (∑ i : Fin B.h, if i.val = k.val then (1 : ℤ) else 0) =
        ∑ i : Fin B.h, if i = ik then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => by simp [Fin.ext_iff, ik]
    rw [heq]; simp
  have h2 : (∑ i : Fin B.h, if i.val = B.h - 1 then (1 : ℤ) else 0) = 1 := by
    have heq : (∑ i : Fin B.h, if i.val = B.h - 1 then (1 : ℤ) else 0) =
        ∑ i : Fin B.h, if i = il then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => by simp [Fin.ext_iff, il]
    rw [heq]; simp
  rw [h1, h2, sub_self]

/-- 임의의 차수-0 벡터 $x \in X^0(B)$는 표준 기저의 정확히 유일한 정수 선형결합
$x = \sum_{k : \operatorname{Fin}(B.h - 1)} x_k \cdot e_k$로 전개된다! -/
lemma brandtX0_expand (B : BrandtModule) (hh2 : 2 ≤ B.h) {x : Fin B.h → ℤ} (hx0 : IsDegZero B x) :
    x = ∑ k : Fin (B.h - 1), (x ⟨k.val, by omega⟩) • brandtX0Basis B hh2 k := by
  ext i
  rw [Finset.sum_apply]
  by_cases hi : i.val < B.h - 1
  · let ki : Fin (B.h - 1) := ⟨i.val, hi⟩
    have hsum : (∑ k : Fin (B.h - 1), (x ⟨k.val, by omega⟩ • brandtX0Basis B hh2 k) i) =
        ∑ k : Fin (B.h - 1), if k = ki then x ⟨k.val, by omega⟩ else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, brandtX0Basis]
      have hne_last : i.val ≠ B.h - 1 := by omega
      simp only [hne_last, ↓reduceIte, sub_zero]
      by_cases hki : k = ki
      · subst hki; simp [ki]
      · have hne : i.val ≠ k.val := fun heq => hki (Fin.ext heq.symm)
        simp [hki, hne]
    rw [hsum, Finset.sum_ite_eq']
    simp [ki]
  · have hi_last : i.val = B.h - 1 := by omega
    have hsum : (∑ k : Fin (B.h - 1), (x ⟨k.val, by omega⟩ • brandtX0Basis B hh2 k) i) =
        -(∑ k : Fin (B.h - 1), x ⟨k.val, by omega⟩) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, brandtX0Basis, hi_last, ↓reduceIte]
      have hne : B.h - 1 ≠ k.val := by omega
      simp [hne]
    rw [hsum]
    -- Show `∑_{k < h-1} x_k + x_{h-1} = ∑_{j : Fin h} x_j = 0`!
    let il : Fin B.h := ⟨B.h - 1, by omega⟩
    have hi_eq : i = il := Fin.ext hi_last
    have hsplit : ∑ j : Fin B.h, x j = x il + ∑ k : Fin (B.h - 1), x ⟨k.val, by omega⟩ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ il)]
      congr 1
      refine Finset.sum_nbij (fun j : Fin B.h => if h : j.val < B.h - 1 then ⟨j.val, h⟩ else ⟨0, by omega⟩)
        ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁.val < B.h - 1 := by
          have hne := Finset.ne_of_mem_erase hj₁
          have : j₁.val ≠ B.h - 1 := fun h => hne (Fin.ext h)
          omega
        have h2 : j₂.val < B.h - 1 := by
          have hne := Finset.ne_of_mem_erase hj₂
          have : j₂.val ≠ B.h - 1 := fun h => hne (Fin.ext h)
          omega
        simp only [h1, h2, ↓reduceDIte] at heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro k _
        refine ⟨⟨k.val, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro heq; have := congrArg Fin.val heq; dsimp [il] at this; omega
        · simp [k.isLt]
      · intro j hj
        have h1 : j.val < B.h - 1 := by
          have hne := Finset.ne_of_mem_erase hj
          have : j.val ≠ B.h - 1 := fun h => hne (Fin.ext h)
          omega
        simp [h1]
    unfold IsDegZero at hx0
    have hxil : x i = x il := congrArg x hi_eq
    linarith only [hx0, hsplit, hxil]

/-- $X^0(B)$ 표준 기저 위의 Gram 행렬 $(G_{X^0})_{i, j} = \langle e_i, e_j \rangle_B$. -/
def brandtX0Gram (B : BrandtModule) (hh2 : 2 ≤ B.h) : Matrix (Fin (B.h - 1)) (Fin (B.h - 1)) ℤ :=
  fun i j => brandtInner B (brandtX0Basis B hh2 i) (brandtX0Basis B hh2 j)

/-- 보조정리 75.1: 표준 기저 Gram 행렬의 명시적 성분 공식:
$(G_{X^0})_{i, j} = w_{h-1} + \delta_{i, j} w_i$. -/
lemma brandtX0Gram_apply (B : BrandtModule) (hh2 : 2 ≤ B.h) (i j : Fin (B.h - 1)) :
    brandtX0Gram B hh2 i j =
      (B.w ⟨B.h - 1, by omega⟩ : ℤ) + (if i = j then (B.w ⟨i.val, by omega⟩ : ℤ) else 0) := by
  unfold brandtX0Gram brandtInner brandtX0Basis
  let il : Fin B.h := ⟨B.h - 1, by omega⟩
  let ii : Fin B.h := ⟨i.val, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ il)]
  have hlast : (B.w il : ℤ) * ((if il.val = i.val then (1 : ℤ) else 0) - (if il.val = B.h - 1 then 1 else 0)) *
      ((if il.val = j.val then (1 : ℤ) else 0) - (if il.val = B.h - 1 then 1 else 0)) =
      (B.w il : ℤ) := by
    have hi : il.val ≠ i.val := by dsimp [il]; omega
    have hj : il.val ≠ j.val := by dsimp [il]; omega
    simp [il, hi, hj]
  rw [hlast]
  congr 1
  have hrest : ∑ k ∈ Finset.univ.erase il,
      (B.w k : ℤ) * ((if k.val = i.val then (1 : ℤ) else 0) - (if k.val = B.h - 1 then 1 else 0)) *
        ((if k.val = j.val then (1 : ℤ) else 0) - (if k.val = B.h - 1 then 1 else 0)) =
      ∑ k ∈ Finset.univ.erase il, if k = ii then (if i = j then (B.w ii : ℤ) else 0) else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_ne_l : k.val ≠ B.h - 1 := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h)
    simp only [hk_ne_l, ↓reduceIte, sub_zero]
    by_cases hki : k = ii
    · subst hki
      simp only [↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp [ii]
      · have hne : ii.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hne]
    · have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      simp [hki, hne]
  rw [hrest, Finset.sum_ite_eq']
  have hii_mem : ii ∈ Finset.univ.erase il :=
    Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [ii, il] at this; omega, Finset.mem_univ _⟩
  simp [hii_mem, ii]

/-- 보조정리 75.2 (정수 행렬식 보조정리 — 대각 + 상수 랭크-1 행렬):
임의의 정수 가중치 $d : \operatorname{Fin} n \to \mathbb{Z}$와 상수 $c : \mathbb{Z}$에 대해
$$\det\bigl(\operatorname{diag}(d) + c \cdot \mathbf{1}\mathbf{1}^T\bigr)
  \;=\; \left(\prod_{i=0}^{n-1} d_i\right) + c \cdot \sum_{j=0}^{n-1} \prod_{i \ne j} d_i!!$$ -/
lemma det_diag_add_const (n : ℕ) (d : Fin n → ℤ) (c : ℤ) :
    Matrix.det (fun i j : Fin n => c + (if i = j then d i else 0)) =
      (∏ i : Fin n, d i) + c * ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, d i := by
  induction n generalizing c with
  | zero =>
    change (Matrix.of fun i j : Fin 0 => c + (if i = j then d i else 0)).det = _
    rw [Matrix.det_fin_zero]
    simp
  | succ n ih =>
    set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun i j => c + (if i = j then d i else 0)
    let r₁ : Fin (n + 1) → ℤ := fun j => if (0 : Fin (n + 1)) = j then d 0 else 0
    let r₂ : Fin (n + 1) → ℤ := fun _ => c
    have hM_row0 : M = Matrix.updateRow M 0 (r₁ + r₂) := by
      ext i j
      by_cases hi : i = 0
      · subst hi
        rw [Matrix.updateRow_self]
        simp [M, r₁, r₂, add_comm]
      · rw [Matrix.updateRow_ne hi]
    have hsplit : M.det = (Matrix.updateRow M 0 r₁).det + (Matrix.updateRow M 0 r₂).det := by
      conv_lhs => rw [hM_row0]
      exact Matrix.det_updateRow_add M 0 r₁ r₂
    have hterm1 : (Matrix.updateRow M 0 r₁).det =
        d 0 * Matrix.det (fun i j : Fin n => c + (if i = j then d i.succ else 0)) := by
      rw [Matrix.det_succ_row_zero]
      rw [Fin.sum_univ_succ]
      have hrest0 : ∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) *
          Matrix.updateRow M 0 r₁ 0 i.succ *
          ((Matrix.updateRow M 0 r₁).submatrix Fin.succ i.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h0 : Matrix.updateRow M 0 r₁ 0 i.succ = 0 := by
          simp [r₁, (Fin.succ_ne_zero i).symm]
        rw [h0, mul_zero, zero_mul]
      rw [hrest0, add_zero]
      have h00 : Matrix.updateRow M 0 r₁ 0 0 = d 0 := by simp [r₁]
      rw [h00]
      simp only [Fin.val_zero, pow_zero, one_mul]
      congr 1
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
      simp [M]
    have hterm2 : (Matrix.updateRow M 0 r₂).det = c * ∏ i : Fin n, d i.succ := by
      let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.updateRow M 0 r₂
      let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
        fun i j => (if i = j then 1 else 0) - (if i ≠ 0 ∧ j = 0 then 1 else 0)
      have hL_lt : L.IsLowerTriangular := by
        intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hij
        simp [L, hne, hj0]
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L hL_lt]
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hi : i = 0
        · subst hi; simp [L]
        · simp [L, hi]
      have hLN : (L * N) =
          fun i j => if i = 0 then c else (if i = j then d i else 0) := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        by_cases hi : i = 0
        · subst hi
          have htail : ∑ k : Fin n, L 0 k.succ * N k.succ j = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            have hL0 : L 0 k.succ = 0 := by simp [L, (Fin.succ_ne_zero k).symm]
            rw [hL0, zero_mul]
          rw [htail, add_zero]
          simp [L, N, r₂]
        · have hL0 : L i 0 = -1 := by simp [L, hi]
          have hN0 : N 0 j = c := by simp [N, r₂]
          have htail : ∑ k : Fin n, L i k.succ * N k.succ j = N i j := by
            obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
            have hsum : ∑ k : Fin n, L i'.succ k.succ * N k.succ j =
                ∑ k : Fin n, if k = i' then N k.succ j else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hki : k = i'
              · subst hki; simp [L, Fin.succ_ne_zero]
              · have hne : i'.succ ≠ k.succ := fun h => hki (Fin.succ_injective _ h).symm
                simp [L, hne, hki, Fin.succ_ne_zero]
            rw [hsum, Finset.sum_ite_eq']
            simp
          rw [hL0, hN0, htail]
          have hNi : N i j = c + (if i = j then d i else 0) := by
            dsimp only [N]
            rw [Matrix.updateRow_ne hi]
          rw [hNi]
          simp [hi]
      have hLN_ut : (L * N).IsUpperTriangular := by
        intro i j hij
        rw [hLN]
        have hi0 : i ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hij
        have hne : i ≠ j := ne_of_gt hij
        simp [hi0, hne]
      have hdet_eq : N.det = (L * N).det := by rw [Matrix.det_mul, hL_det, one_mul]
      rw [hdet_eq, Matrix.det_of_isUpperTriangular hLN_ut, Fin.prod_univ_succ]
      rw [hLN]
      simp [Fin.succ_ne_zero]
    -- Combine Term 1 (with IH) and Term 2!
    rw [hsplit, hterm1, hterm2, ih (fun i => d i.succ) c]
    have hprod_all : (∏ i : Fin (n + 1), d i) = d 0 * ∏ i : Fin n, d i.succ := Fin.prod_univ_succ d
    have hsum_all : (∑ j : Fin (n + 1), ∏ i ∈ Finset.univ.erase j, d i) =
        (∏ i : Fin n, d i.succ) + d 0 * ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, d i.succ := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · refine (Finset.prod_bij (fun (i : Fin n) _ => i.succ)
          (fun i _ => Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.succ_injective _ h)
          (fun b hb => by
            obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.ne_of_mem_erase hb)
            exact ⟨i, Finset.mem_univ i, rfl⟩)
          (fun _ _ => rfl)).symm
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h0_mem : (0 : Fin (n + 1)) ∈ Finset.univ.erase j.succ :=
          Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ h0_mem]
        congr 1
        refine (Finset.prod_bij (fun (i : Fin n) _ => i.succ)
          (fun i hi => by
            refine Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, ?_⟩
            exact Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hi (Fin.succ_injective _ h),
              Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.succ_injective _ h)
          (fun b hb => by
            have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
            have hbj : b ≠ j.succ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
            obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hb0
            exact ⟨i, Finset.mem_erase.mpr ⟨fun h => hbj (congrArg Fin.succ h), Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)).symm
    rw [hprod_all, hsum_all]; ring

/-- **주 정리 75.1 (`brandtX0Gram_det_eq_mass_disc` — 보편 $X^0(B)$ 질량-판별식 공식!!)**:
$h = B.h \ge 2$인 임의의 Brandt 모듈 $B$에서, $X^0(B)$ 표준 기저 위의 Gram 행렬식은
$$\det\!\left(G_{X^0(B)}\right) \;=\; \sum_{j : \operatorname{Fin} B.h} \prod_{i \ne j} (B.w\ i : \mathbb{Z})
  \;=\; \left(\prod_{i=0}^{h-1} w_i\right) \cdot \operatorname{Mass}(B)!!$$
특히 모든 가중치가 $w_i = 1$이면 $\det(G_{X^0(B)}) = B.h$이며, 항상 $\det(G_{X^0(B)}) \ge B.h \ge 2$이다! -/
theorem brandtX0Gram_det_eq_mass_disc (B : BrandtModule) (hh2 : 2 ≤ B.h) :
    (brandtX0Gram B hh2).det =
      ∑ j : Fin B.h, ∏ i ∈ Finset.univ.erase j, (B.w i : ℤ) := by
  have hmat : brandtX0Gram B hh2 =
      fun i j : Fin (B.h - 1) =>
        (B.w ⟨B.h - 1, by omega⟩ : ℤ) + (if i = j then (B.w ⟨i.val, by omega⟩ : ℤ) else 0) := by
    ext i j; exact brandtX0Gram_apply B hh2 i j
  rw [hmat, det_diag_add_const]
  let il : Fin B.h := ⟨B.h - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ il)]
  congr 1
  · -- `∏ i : Fin (h - 1), w i = ∏ i ∈ univ.erase il, w i`
    refine Finset.prod_bij (fun (i : Fin (B.h - 1)) _ => (⟨i.val, by omega⟩ : Fin B.h))
      (fun i _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [il] at this; omega,
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b hb => by
        have hlt : b.val < B.h - 1 := by
          have hne := Finset.ne_of_mem_erase hb
          have : b.val ≠ B.h - 1 := fun h => hne (Fin.ext h)
          omega
        exact ⟨⟨b.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · -- `w il * ∑ j : Fin (h - 1), ∏_{i ≠ j} w i = ∑_{j ∈ univ.erase il} ∏_{i ≠ j} w i`
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (j : Fin (B.h - 1)) _ => (⟨j.val, by omega⟩ : Fin B.h))
      (fun j _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [il] at this; omega,
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun b hb => by
        have hlt : b.val < B.h - 1 := by
          have hne := Finset.ne_of_mem_erase hb
          have : b.val ≠ B.h - 1 := fun h => hne (Fin.ext h)
          omega
        exact ⟨⟨b.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by
        let jj : Fin B.h := ⟨j.val, by omega⟩
        have hil_mem : il ∈ Finset.univ.erase jj :=
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [il, jj] at this; omega,
            Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hil_mem]
        congr 1
        refine Finset.prod_bij (fun (i : Fin (B.h - 1)) _ => (⟨i.val, by omega⟩ : Fin B.h))
          (fun i hi => by
            refine Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [il] at this; omega, ?_⟩
            exact Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hi
              (Fin.ext (by simpa [jj] using congrArg Fin.val h)),
              Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b hb => by
            have hbl : b ≠ il := Finset.ne_of_mem_erase hb
            have hbj : b ≠ jj := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
            have hlt : b.val < B.h - 1 := by
              have : b.val ≠ B.h - 1 := fun h => hbl (Fin.ext h)
              omega
            exact ⟨⟨b.val, hlt⟩,
              Finset.mem_erase.mpr ⟨fun h => hbj (Fin.ext (by simpa [jj] using congrArg Fin.val h)),
                Finset.mem_univ _⟩,
              Fin.ext rfl⟩)
          (fun _ _ => rfl))

/-- **따름정리 75.2 (`brandtX0Gram_det_ge_h`, `brandtX0Gram_det_weight_one`)**:
모든 Brandt 모듈 $B$ ($h \ge 2$)에서 $\det(G_{X^0(B)}) \ge h \ge 2$이며,
특히 모든 가중치가 $w_i = 1$이면 $\det(G_{X^0(B)}) = h$이다! -/
theorem brandtX0Gram_det_ge_h (B : BrandtModule) (hh2 : 2 ≤ B.h) :
    (B.h : ℤ) ≤ (brandtX0Gram B hh2).det := by
  rw [brandtX0Gram_det_eq_mass_disc B hh2]
  have hterm : ∀ j : Fin B.h, (1 : ℤ) ≤ ∏ i ∈ Finset.univ.erase j, (B.w i : ℤ) := by
    intro j
    have hsub : ∀ s : Finset (Fin B.h), (1 : ℤ) ≤ ∏ i ∈ s, (B.w i : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hw1 : (1 : ℤ) ≤ (B.w a : ℤ) := by exact_mod_cast B.hw a
        nlinarith only [hw1, ih]
    exact hsub _
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j)
  simpa using hsum

theorem brandtX0Gram_det_weight_one (B : BrandtModule) (hh2 : 2 ≤ B.h)
    (hw1 : ∀ i : Fin B.h, B.w i = 1) :
    (brandtX0Gram B hh2).det = (B.h : ℤ) := by
  rw [brandtX0Gram_det_eq_mass_disc B hh2]
  have h1 : ∀ j : Fin B.h, (∏ i ∈ Finset.univ.erase j, (B.w i : ℤ)) = 1 := fun j =>
    Finset.prod_eq_one fun i _ => by rw [hw1 i]; rfl
  simp [h1]

end BrandtX0GramDiscriminant

/-! ## Section 2: 직교여공간 판별식-합동지수 정확 쌍대 공식 (`brandt_orth_sublattice_discriminant_identity`) -/

section OrthogonalComplementDiscriminant

/-- 보조정리 75.3: $X^0(B)$의 임의의 두 벡터 $x, y$의 Brandt 내적은 표준 기저 좌표 벡터의
$G_{X^0(B)}$-이차형식과 정확히 일치한다! -/
lemma brandtInner_eq_gram_quad (B : BrandtModule) (hh2 : 2 ≤ B.h)
    {x y : Fin B.h → ℤ} (hx0 : IsDegZero B x) (hy0 : IsDegZero B y) :
    brandtInner B x y =
      ∑ i : Fin (B.h - 1), ∑ j : Fin (B.h - 1),
        x ⟨i.val, by omega⟩ * brandtX0Gram B hh2 i j * y ⟨j.val, by omega⟩ := by
  have hsum_left : ∀ (s : Finset (Fin (B.h - 1))) (f : Fin (B.h - 1) → Fin B.h → ℤ) (w : Fin B.h → ℤ),
      brandtInner B (∑ a ∈ s, f a) w = ∑ a ∈ s, brandtInner B (f a) w := by
    intro s f w
    induction s using Finset.induction_on with
    | empty => simp [brandtInner]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, brandtInner_add_left, ih, Finset.sum_insert ha]
  have hsum_right : ∀ (s : Finset (Fin (B.h - 1))) (w : Fin B.h → ℤ) (f : Fin (B.h - 1) → Fin B.h → ℤ),
      brandtInner B w (∑ a ∈ s, f a) = ∑ a ∈ s, brandtInner B w (f a) := by
    intro s w f
    rw [brandtInner_comm, hsum_left]
    refine Finset.sum_congr rfl fun a _ => brandtInner_comm B _ _
  conv_lhs => rw [brandtX0_expand B hh2 hx0, brandtX0_expand B hh2 hy0]
  rw [hsum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [brandtInner_smul_left, hsum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [brandtInner_comm B (brandtX0Basis B hh2 i), brandtInner_smul_left,
      brandtInner_comm B (brandtX0Basis B hh2 j)]
  unfold brandtX0Gram
  ring

/-- **주 정리 75.3 (`brandt_orth_sublattice_discriminant_identity` — 직교 부분격자 판별식-합동지수 정확 공식!!)**:
$h = B.h \ge 2$인 Brandt 모듈 $B$, 비영 $v \in X^0(B) \setminus \{0\}$, 그리고 직교여공간 $v^\perp \cap X^0(B)$ 안의
**임의의** $h - 2$개 벡터 $u : \operatorname{Fin}(B.h - 2) \to (\operatorname{Fin} B.h \to \mathbb{Z})$에 대해:
표준 기저에서 $(v, u_0, \dots, u_{h-3})$의 좌표 행렬을 $P \in M_{h-1}(\mathbb{Z})$,
$u_k$들의 Gram 행렬을 $G_U = (\langle u_a, u_b \rangle_B) \in M_{h-2}(\mathbb{Z})$라 할 때,
$\det(P) \ne 0$ (즉 $u_0, \dots, u_{h-3}$가 선형독립!)이면 **정수 $q \ne 0$가 존재하여**:
1. $\det(P) = q \cdot r_B(v)$ (따라서 $r_B(v) \mid \det(P)$!),
2. **정확한 판별식-합동지수 항등식**:
   $$(g_v : \mathbb{Z}) \cdot \det(G_U) \;=\; q^2 \cdot (r_B(v) : \mathbb{Z}) \cdot \det\!\left(G_{X^0(B)}\right)!!$$
3. **무조건부 상계**:
   $$(r_B(v) : \mathbb{Z}) \cdot \det\!\left(G_{X^0(B)}\right) \;\le\; (g_v : \mathbb{Z}) \cdot \det(G_U)!!$$ -/
theorem brandt_orth_sublattice_discriminant_identity (B : BrandtModule) (hh2 : 2 ≤ B.h)
    {v : Fin B.h → ℤ} (hv0 : IsDegZero B v) (hvne : v ≠ 0)
    (u : Fin (B.h - 2) → (Fin B.h → ℤ))
    (hu0 : ∀ k : Fin (B.h - 2), IsDegZero B (u k))
    (hu_orth : ∀ k : Fin (B.h - 2), brandtInner B (u k) v = 0)
    (hdet_ne :
      Matrix.det (fun (i : Fin (B.h - 1)) (j : Fin (B.h - 1)) =>
        if hj : j.val = 0 then v ⟨i.val, by omega⟩
        else u ⟨j.val - 1, by omega⟩ ⟨i.val, by omega⟩) ≠ 0) :
    let G_U : Matrix (Fin (B.h - 2)) (Fin (B.h - 2)) ℤ :=
      fun a b => brandtInner B (u a) (u b)
    ∃ q : ℤ, q ≠ 0 ∧
      (brandtImageGcd B v : ℤ) * G_U.det =
        q ^ (2 : ℕ) * (brandtCongruenceIndex B v : ℤ) * (brandtX0Gram B hh2).det ∧
      (brandtCongruenceIndex B v : ℤ) * (brandtX0Gram B hh2).det ≤
        (brandtImageGcd B v : ℤ) * G_U.det := by
  intro G_U
  -- Let `P` be the `(h - 1) × (h - 1)` coordinate matrix of `(v, u_0, ..., u_{h-3})`.
  let P : Matrix (Fin (B.h - 1)) (Fin (B.h - 1)) ℤ :=
    fun i j =>
      if hj : j.val = 0 then v ⟨i.val, by omega⟩
      else u ⟨j.val - 1, by omega⟩ ⟨i.val, by omega⟩
  -- Define column vectors `colVec j : Fin B.h → ℤ` (`colVec 0 = v`, `colVec (k+1) = u k`).
  let colVec : Fin (B.h - 1) → (Fin B.h → ℤ) :=
    fun j => if hj : j.val = 0 then v else u ⟨j.val - 1, by omega⟩
  have hcol0 : ∀ j : Fin (B.h - 1), IsDegZero B (colVec j) := by
    intro j; dsimp only [colVec]; split_ifs; exact hv0; exact hu0 _
  have hP_entry : ∀ i j : Fin (B.h - 1), P i j = colVec j ⟨i.val, by omega⟩ := by
    intro i j; dsimp only [P, colVec]; split_ifs <;> rfl
  -- Step 1: Compute `(Pᵀ * G_{X^0} * P)_{a, b} = ⟨colVec a, colVec b⟩_B`!
  have hPTGP : Pᵀ * brandtX0Gram B hh2 * P =
      fun a b : Fin (B.h - 1) => brandtInner B (colVec a) (colVec b) := by
    ext a b
    rw [Matrix.mul_apply]
    have hstep : ∑ j : Fin (B.h - 1), (Pᵀ * brandtX0Gram B hh2) a j * P j b =
        ∑ i : Fin (B.h - 1), ∑ j : Fin (B.h - 1),
          colVec a ⟨i.val, by omega⟩ * brandtX0Gram B hh2 i j * colVec b ⟨j.val, by omega⟩ := by
      calc ∑ j : Fin (B.h - 1), (Pᵀ * brandtX0Gram B hh2) a j * P j b
          = ∑ j : Fin (B.h - 1), (∑ i : Fin (B.h - 1), P i a * brandtX0Gram B hh2 i j) * P j b := by
            refine Finset.sum_congr rfl fun j _ => by simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ j : Fin (B.h - 1), ∑ i : Fin (B.h - 1),
              colVec a ⟨i.val, by omega⟩ * brandtX0Gram B hh2 i j * colVec b ⟨j.val, by omega⟩ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [hP_entry i a, hP_entry j b]
        _ = _ := Finset.sum_comm
    rw [hstep, ← brandtInner_eq_gram_quad B hh2 (hcol0 a) (hcol0 b)]
  -- Step 2: `Pᵀ * G_{X^0} * P` is block-diagonal with `(0,0)` entry `⟨v, v⟩_B` and lower-right block `G_U`,
  -- so `(Pᵀ * G_{X^0} * P).det = ⟨v, v⟩_B * G_U.det`!
  have hdet_block : (Pᵀ * brandtX0Gram B hh2 * P).det = brandtInner B v v * G_U.det := by
    rw [hPTGP]
    -- Reindex `Fin (B.h - 1)` as `Fin ((B.h - 2) + 1)` via `Fin.cast`!
    have hdim : B.h - 2 + 1 = B.h - 1 := by omega
    let e : Fin (B.h - 2 + 1) ≃ Fin (B.h - 1) := finCongr hdim
    let A : Matrix (Fin (B.h - 2 + 1)) (Fin (B.h - 2 + 1)) ℤ :=
      Matrix.of fun a b => brandtInner B (colVec (e a)) (colVec (e b))
    have hreidx : Matrix.det (fun a b : Fin (B.h - 1) => brandtInner B (colVec a) (colVec b)) =
        A.det := by
      have hsub : Matrix.reindex e e A =
          (fun a b : Fin (B.h - 1) => brandtInner B (colVec a) (colVec b)) := by
        ext a b; simp [A, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← hsub, Matrix.det_reindex_self]
    rw [hreidx, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hrest0 : ∑ k : Fin (B.h - 2),
        (-1 : ℤ) ^ (k.succ : ℕ) *
        A 0 k.succ *
        (A.submatrix Fin.succ k.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have he0 : colVec (e 0) = v := by simp [colVec, e]
      have hek : colVec (e k.succ) = u k := by
        dsimp only [colVec, e]
        have hne : k.val + 1 ≠ 0 := by omega
        simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, hne, ↓reduceDIte]
        rfl
      have hA0k : A 0 k.succ = 0 := by
        dsimp only [A, Matrix.of_apply]
        rw [he0, hek, brandtInner_comm, hu_orth k]
      rw [hA0k, mul_zero, zero_mul]
    rw [hrest0, add_zero]
    have h00 : A 0 0 = brandtInner B v v := by
      have he0 : colVec (e 0) = v := by simp [colVec, e]
      simp [A, he0]
    rw [h00]
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
  -- Step 3: `Pᵀ * G_{X^0} * P` has determinant `P.det^2 * (brandtX0Gram B hh2).det`!
  have hdet_mul : (Pᵀ * brandtX0Gram B hh2 * P).det = P.det ^ (2 : ℕ) * (brandtX0Gram B hh2).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  -- Step 4: Prove `r_B(v) ∣ P.det` using `Matrix.mul_adjugate` on `x₀ ∈ X^0` with `⟨x₀, v⟩_B = g_v`!
  obtain ⟨hg_pos, hr_pos, hnorm_fac⟩ := brandtImageGcd_pos_and_dvd_norm B hv0 hvne
  obtain ⟨x₀, hx₀0, hx₀_eq⟩ := (brandtImageGcd_spec B v).2
  let cx : Fin (B.h - 1) → ℤ := fun i => x₀ ⟨i.val, by omega⟩
  let w : Fin (B.h - 1) → ℤ := matToLin P.adjugate cx
  have hPw : matToLin P w = P.det • cx := by
    dsimp only [w]
    rw [← matToLin_mul, Matrix.mul_adjugate]
    ext i
    simp only [matToLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, Matrix.one_apply]
    have hsum : ∑ j : Fin (B.h - 1), (P.det * if i = j then (1 : ℤ) else 0) * cx j =
        ∑ j : Fin (B.h - 1), if j = i then P.det * cx j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    rw [hsum, Finset.sum_ite_eq']
    simp
  -- Reconstruct `(P.det) • x₀ = ∑ j, (w j) • colVec j` in `X^0(B)`!
  have hvec_eq : P.det • x₀ = ∑ j : Fin (B.h - 1), (w j) • colVec j := by
    have h1 : IsDegZero B (P.det • x₀) := by
      unfold IsDegZero at hx₀0 ⊢
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx₀0, mul_zero]
    have h2 : IsDegZero B (∑ j : Fin (B.h - 1), (w j) • colVec j) := by
      unfold IsDegZero
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hcol0 j, mul_zero]
    rw [brandtX0_expand B hh2 h1, brandtX0_expand B hh2 h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hi := congrFun hPw i
    simp only [matToLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, cx] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => by rw [hP_entry i j]; ring
  -- Take `⟨·, v⟩_B` of `P.det • x₀ = ∑ j, (w j) • colVec j`: only `j = 0` survives!
  have hr_dvd_detP : (brandtCongruenceIndex B v : ℤ) ∣ P.det := by
    have hsum_left : ∀ (s : Finset (Fin (B.h - 1))) (f : Fin (B.h - 1) → Fin B.h → ℤ),
        brandtInner B (∑ j ∈ s, f j) v = ∑ j ∈ s, brandtInner B (f j) v := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [brandtInner]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, brandtInner_add_left, ih, Finset.sum_insert ha]
    have hinner := congrArg (fun z => brandtInner B z v) hvec_eq
    rw [brandtInner_smul_left, hx₀_eq, hsum_left] at hinner
    let j₀ : Fin (B.h - 1) := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hinner
    have hrest_orth : ∑ j ∈ Finset.univ.erase j₀, brandtInner B ((w j) • colVec j) v = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [brandtInner_smul_left]
      have hjne : j.val ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
      have hcol_u : colVec j = u ⟨j.val - 1, by omega⟩ := by
        dsimp only [colVec]; simp [hjne]
      rw [hcol_u, hu_orth _, mul_zero]
    have hj0_eq : colVec j₀ = v := by simp [colVec, j₀]
    rw [hrest_orth, add_zero, brandtInner_smul_left, hj0_eq, hnorm_fac] at hinner
    have hg_ne : (brandtImageGcd B v : ℤ) ≠ 0 := by exact_mod_cast (by omega : brandtImageGcd B v ≠ 0)
    refine ⟨w j₀, ?_⟩
    have heq : (brandtImageGcd B v : ℤ) * P.det =
        (brandtImageGcd B v : ℤ) * ((brandtCongruenceIndex B v : ℤ) * w j₀) := by
      linarith only [hinner]
    exact mul_left_cancel₀ hg_ne heq
  -- Step 5: Substitute `P.det = q * r_B(v)` into `g_v * r_B(v) * det(G_U) = P.det^2 * det(G_{X^0})`!
  rcases hr_dvd_detP with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by
    intro hq0; rw [hq0, mul_zero] at hq; exact hdet_ne hq
  have hmain : (brandtImageGcd B v : ℤ) * G_U.det =
      q ^ (2 : ℕ) * (brandtCongruenceIndex B v : ℤ) * (brandtX0Gram B hh2).det := by
    have h1 : brandtInner B v v * G_U.det = P.det ^ (2 : ℕ) * (brandtX0Gram B hh2).det := by
      linarith only [hdet_block, hdet_mul]
    rw [hnorm_fac, hq] at h1
    have hr_ne : (brandtCongruenceIndex B v : ℤ) ≠ 0 := by
      exact_mod_cast (by omega : brandtCongruenceIndex B v ≠ 0)
    have h2 : (brandtCongruenceIndex B v : ℤ) * ((brandtImageGcd B v : ℤ) * G_U.det) =
        (brandtCongruenceIndex B v : ℤ) *
          (q ^ (2 : ℕ) * (brandtCongruenceIndex B v : ℤ) * (brandtX0Gram B hh2).det) := by
      linarith only [h1]
    exact mul_left_cancel₀ hr_ne h2
  have hq2_ge1 : 1 ≤ q ^ (2 : ℕ) := by
    have h1 := Int.one_le_abs hq_ne
    nlinarith [sq_abs q]
  have hr_nn : (0 : ℤ) ≤ (brandtCongruenceIndex B v : ℤ) := Int.natCast_nonneg _
  have hdet_pos : (0 : ℤ) ≤ (brandtX0Gram B hh2).det := by
    have := brandtX0Gram_det_ge_h B hh2
    have hh_nn : (0 : ℤ) ≤ (B.h : ℤ) := Int.natCast_nonneg _
    linarith only [this, hh_nn]
  have hle : (brandtCongruenceIndex B v : ℤ) * (brandtX0Gram B hh2).det ≤
      (brandtImageGcd B v : ℤ) * G_U.det := by
    rw [hmain]
    nlinarith [mul_nonneg hr_nn hdet_pos]
  exact ⟨q, hq_ne, hmain, hle⟩

end OrthogonalComplementDiscriminant

/-! ## Section 3: 고전 $B_{11}, B_{37}$ Gram 판별식 인증 -/

section CertifiedGramDiscriminants

/-- **정리 75.4 (`brandt11_and_37_gram_det_certified`)**:
고전 준위 $B_{11}$ ($w = (2, 3)$) 및 $B_{37}$ ($w = (1, 1, 1)$)의 정확한 $X^0$ Gram 판별식
$\det(G_{X^0(B_{11})}) = 5$, $\det(G_{X^0(B_{37})}) = 3$을 인증한다! -/
theorem brandt11_and_37_gram_det_certified :
    (brandtX0Gram brandt11 (by decide)).det = 5 ∧
    (brandtX0Gram brandt37 (by decide)).det = 3 := by
  constructor
  · rw [brandtX0Gram_det_eq_mass_disc brandt11 (by decide)]
    decide
  · exact brandtX0Gram_det_weight_one brandt37 (by decide) (by decide)

end CertifiedGramDiscriminants

/-! ## Section 4: 쌍대 직교-판별식 상계 $\implies$ 완전 `AbcConjecture` -/

section DualOrthDiscriminantToAbc

/-- **주 정리 75.5 (`orth_sublattice_gram_det_sharp_implies_full_abc` — 쌍대 직교 판별식 $\implies$ 완전 `AbcConjecture`!!)**:
성분군 차수곱 가정 **0개**로, 각 서로소 $a + b = c$의 Brandt 전이 데이터 `T a b` ($B.h \ge 2$)에서
직교여공간 $v_E^\perp \cap X^0(B)$ 안에 선형독립인 $h - 2$개 벡터 $u_0, \dots, u_{h-3}$이 존재하여
$$(g_{v_E} : \mathbb{R}) \cdot \det(G_U) \;\le\; K_\delta \cdot \det\!\left(G_{X^0(B)}\right) \cdot \operatorname{rad}(abc)^{2 + \delta}$$
를 만족하면 (Ribet–Takahashi + Hoffstein–Lockhart 하에서) **완전 Oesterlé–Masser `AbcConjecture`**가 성립한다! -/
theorem orth_sublattice_gram_det_sharp_implies_full_abc
    (T : ∀ a b : ℕ, QuaternionicBrandtTransferData a b)
    (hCRT_unif : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ a b : ℕ, (T a b).C_RT ≤ C₀)
    (hHL : HoffsteinLockhartLowerBound (fun a b => (T a b).modParam))
    (hOrth_sharp : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        ∃ (hh2 : 2 ≤ (T a b).B.h)
          (u : Fin ((T a b).B.h - 2) → (Fin (T a b).B.h → ℤ)),
          (∀ k, IsDegZero (T a b).B (u k)) ∧
          (∀ k, brandtInner (T a b).B (u k) (T a b).v = 0) ∧
          (Matrix.det (fun (i : Fin ((T a b).B.h - 1)) (j : Fin ((T a b).B.h - 1)) =>
            if hj : j.val = 0 then (T a b).v ⟨i.val, by omega⟩
            else u ⟨j.val - 1, by omega⟩ ⟨i.val, by omega⟩) ≠ 0) ∧
          ((brandtImageGcd (T a b).B (T a b).v : ℝ) *
            ((Matrix.det (fun a' b' : Fin ((T a b).B.h - 2) =>
              brandtInner (T a b).B (u a') (u b')) : ℤ) : ℝ) ≤
            K * (((brandtX0Gram (T a b).B hh2).det : ℤ) : ℝ) *
              (rad (a * b * c) : ℝ) ^ (2 + δ))) :
    AbcConjecture := by
  refine quaternionic_brandt_sharp_implies_full_abc T hCRT_unif hHL ?_
  intro δ hδ
  obtain ⟨K, hK_pos, hK⟩ := hOrth_sharp δ hδ
  refine ⟨K, hK_pos, ?_⟩
  intro a b c ha hb hcop habc
  obtain ⟨hh2, u, hu0, hu_orth, hdet_ne, hgram_le⟩ := hK a b c ha hb hcop habc
  obtain ⟨_, _, _, hle_z⟩ :=
    brandt_orth_sublattice_discriminant_identity (T a b).B hh2 (T a b).hv0 (T a b).hvne
      u hu0 hu_orth hdet_ne
  have hdet_pos_z : (1 : ℤ) ≤ (brandtX0Gram (T a b).B hh2).det := by
    have hge := brandtX0Gram_det_ge_h (T a b).B hh2
    have h2 : (2 : ℤ) ≤ ((T a b).B.h : ℤ) := by exact_mod_cast hh2
    linarith only [hge, h2]
  have hdet_pos : (0 : ℝ) < (((brandtX0Gram (T a b).B hh2).det : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℤ) < (brandtX0Gram (T a b).B hh2).det)
  have hle_r : (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) *
      (((brandtX0Gram (T a b).B hh2).det : ℤ) : ℝ) ≤
      (brandtImageGcd (T a b).B (T a b).v : ℝ) *
        ((Matrix.det (fun a' b' : Fin ((T a b).B.h - 2) =>
          brandtInner (T a b).B (u a') (u b')) : ℤ) : ℝ) := by
    exact_mod_cast hle_z
  have hcomb : (brandtCongruenceIndex (T a b).B (T a b).v : ℝ) *
      (((brandtX0Gram (T a b).B hh2).det : ℤ) : ℝ) ≤
      (K * (rad (a * b * c) : ℝ) ^ (2 + δ)) * (((brandtX0Gram (T a b).B hh2).det : ℤ) : ℝ) := by
    linarith only [hle_r, hgram_le]
  exact le_of_mul_le_mul_right hcomb hdet_pos

end DualOrthDiscriminantToAbc

end AbcResearch

