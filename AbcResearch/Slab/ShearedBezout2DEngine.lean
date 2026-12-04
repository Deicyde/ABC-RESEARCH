import Mathlib
import AbcResearch.Slab.ShearedFilterEngine

/-!
# 모듈 57: 2차원 베주-전단 행렬식 엔진 (`ShearedBezout2DEngine`)

이 모듈은 모듈 55(`ShearedFilterEngine`)의 1차원 비대칭 필터 전단 엔진을 **2차원 쌍둥이($r = 2$)로
확장**하여, 전역 `abc` 상계의 지수를 `1/4` 아래(`~0.2427`)로 돌파하는 핵심 독립 정리들을
`sorry` / `admit` / 커스텀 `axiom` 0개로 형식 증명한다:

1. **`det_rect_sheared_2d_padic_val_ge`**: 2차원 직사각 전단 행렬($D_0 \ge m + D_1$,
   위 블록 $K_0 = \binom{D_0+1}{2}$, 아래 블록 $K_1 = \binom{D_1+1}{2}$)의
   무손실 $p$-진 부치 하계 $v_p(\det M) \ge K_1 \cdot m$.
2. **`affine_bezout_card_le`**: $\mathbb{Q}[X, Y]$에서 서로소 두 다항식 $F, G$의 공통 영점 개수 상계
   $\# Z(F, G) \le \deg(F)\cdot \deg(G)$ (15줄 선형대수 완전열 증명).
3. **`eval_ne_zero_of_irred_trans_inv`**: $\mathbb{Q}[X, Y]$의 차수 $\ge 2$ 기약 다항식이
   비영 평행이동 불변이면 $\mathbb{Q}^2$에 영점이 없음.
4. **`card_filtered_frac_le` & `card_line_inter_sheared_le`**: 1차원 소수부 상계 및 비공명 직선 교점 상계.
5. **`sheared_2d_poly_zero_estimate` & `exists_nonzero_minor_2d_sheared`**: 4-경우 아핀 베주 + 평균화
   논증을 통한 2차원 필터 지수다항식 비소멸 정리 ($L \approx \sqrt{2/\delta}\,D$).
6. **`exists_multi_prime_twin_pair`**: $M$-충돌 다중-소수 비둘기집으로 공분모 $d_0$ 및 비율 조건
   $v_{2,0} \ge \text{ratio} \cdot v_{1,0}$를 만족하는 쌍둥이 $(\beta_1, \beta_2)$ 구성.
-/

namespace AbcResearch

open Nat Finset Matrix MvPolynomial
open scoped Classical

section ShearedBezout2DEngine

/-! ## Section 1: 2차원 직사각 전단 행렬식과 무손실 `p`-진 부치 하계 -/

/-- 2차원 단체 격자 `simplex2D D := {(k₁, k₂) | k₁ + k₂ < D}`. -/
def simplex2D (D : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range D) ×ˢ (Finset.range D)).filter (fun k => k.1 + k.2 < D)

lemma mem_simplex2D {D : ℕ} {k : ℕ × ℕ} : k ∈ simplex2D D ↔ k.1 + k.2 < D := by
  simp only [simplex2D, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

private lemma two_mul_tri_div (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  have hev : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (2 * t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  exact Nat.mul_div_cancel' hev

lemma card_simplex2D (D : ℕ) : (simplex2D D).card = D * (D + 1) / 2 := by
  induction D with
  | zero => simp [simplex2D]
  | succ D ih =>
    have hsplit : simplex2D (D + 1) =
        simplex2D D ∪ (Finset.range (D + 1)).image (fun a => (a, D - a)) := by
      ext ⟨a, b⟩
      simp only [mem_simplex2D, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · intro h
        by_cases hlt : a + b < D
        · exact Or.inl hlt
        · exact Or.inr ⟨a, by omega, rfl, by omega⟩
      · rintro (h | ⟨a', ha', rfl, rfl⟩) <;> omega
    have hdisj : Disjoint (simplex2D D) ((Finset.range (D + 1)).image (fun a => (a, D - a))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      rw [mem_simplex2D] at h1
      rcases Finset.mem_image.mp h2 with ⟨a', ha', hEq⟩
      rw [Finset.mem_range] at ha'
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      omega
    have hinj : Set.InjOn (fun a => (a, D - a)) (Finset.range (D + 1)) := by
      intro a₁ _ a₂ _ h; exact (Prod.mk.inj h).1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj, Finset.card_range]
    have h1 := two_mul_tri_div D
    have h2 := two_mul_tri_div (D + 1)
    nlinarith only [h1, h2]

/-- 2차원 직사각 전단 행렬의 행 인덱스 타입. -/
abbrev Row2D (D₀ D₁ : ℕ) := {k : ℕ × ℕ // k ∈ simplex2D D₀} ⊕ {k : ℕ × ℕ // k ∈ simplex2D D₁}

/-- 2차원 직사각 전단 행렬:
- 위 블록 `inl (k₁, k₂)` (`k₁ + k₂ < D₀`): `C(j₁, k₁) * C(j₂, k₂)`
- 아래 블록 `inr (k₁, k₂)` (`k₁ + k₂ < D₁`): `C(j₁, k₁) * C(j₂, k₂) * α^(i j) * β₁^j₁ * β₂^j₂`. -/
noncomputable def rectSheared2DMatrix (D₀ D₁ : ℕ) (α β₁ β₂ : ℚ) (i : ℕ × ℕ → ℤ)
    (T : Row2D D₀ D₁ → ℕ × ℕ) :
    Matrix (Row2D D₀ D₁) (Row2D D₀ D₁) ℚ :=
  fun r c =>
    match r with
    | Sum.inl k => ((T c).1.choose k.1.1 : ℚ) * ((T c).2.choose k.1.2 : ℚ)
    | Sum.inr k => ((T c).1.choose k.1.1 : ℚ) * ((T c).2.choose k.1.2 : ℚ) *
        α ^ (i (T c)) * β₁ ^ (T c).1 * β₂ ^ (T c).2

/-- 보조: 2변수 이항 전개 `(1 + u₁)^j₁ * (1 + u₂)^j₂ - ∑_{d₁+d₂ < m} C(j₁, d₁) C(j₂, d₂) u₁^d₁ u₂^d₂`는
`QValGe p m`을 만족한다 (`QValGe p 1 u₁`, `QValGe p 1 u₂`일 때). -/
private lemma QValGe_two_var_binom_tail {p m : ℕ} (hp : Nat.Prime p)
    {u₁ u₂ : ℚ} (hu₁ : QValGe p 1 u₁) (hu₂ : QValGe p 1 u₂) (j₁ j₂ : ℕ) :
    QValGe p m ((1 + u₁) ^ j₁ * (1 + u₂) ^ j₂ -
      ∑ d ∈ simplex2D m, (j₁.choose d.1 : ℚ) * (j₂.choose d.2 : ℚ) * u₁ ^ d.1 * u₂ ^ d.2) := by
  have h1 : (1 + u₁) ^ j₁ = ∑ d₁ ∈ Finset.range (j₁ + 1), (j₁.choose d₁ : ℚ) * u₁ ^ d₁ := by
    rw [add_comm 1 u₁, add_pow]
    refine Finset.sum_congr rfl fun d₁ _ => by rw [one_pow, mul_one, mul_comm]
  have h2 : (1 + u₂) ^ j₂ = ∑ d₂ ∈ Finset.range (j₂ + 1), (j₂.choose d₂ : ℚ) * u₂ ^ d₂ := by
    rw [add_comm 1 u₂, add_pow]
    refine Finset.sum_congr rfl fun d₂ _ => by rw [one_pow, mul_one, mul_comm]
  set B : Finset (ℕ × ℕ) := (Finset.range (max (j₁ + 1) m)) ×ˢ (Finset.range (max (j₂ + 1) m))
  have hprod : (1 + u₁) ^ j₁ * (1 + u₂) ^ j₂ =
      ∑ d ∈ B, (j₁.choose d.1 : ℚ) * (j₂.choose d.2 : ℚ) * u₁ ^ d.1 * u₂ ^ d.2 := by
    rw [h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
    have hrearr :
        ∑ d ∈ (Finset.range (j₁ + 1)) ×ˢ (Finset.range (j₂ + 1)),
          ((j₁.choose d.1 : ℚ) * u₁ ^ d.1) * ((j₂.choose d.2 : ℚ) * u₂ ^ d.2) =
        ∑ d ∈ (Finset.range (j₁ + 1)) ×ˢ (Finset.range (j₂ + 1)),
          (j₁.choose d.1 : ℚ) * (j₂.choose d.2 : ℚ) * u₁ ^ d.1 * u₂ ^ d.2 :=
      Finset.sum_congr rfl fun d _ => by ring
    rw [hrearr]
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      rcases Finset.mem_product.mp hd with ⟨h1d, h2d⟩
      rw [Finset.mem_range] at h1d h2d
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · intro d _ hd
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hd
      rcases hd with hge | hge
      · have hc : j₁.choose d.1 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc]
      · have hc : j₂.choose d.2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hc]
  have hsub : simplex2D m ⊆ B := by
    intro d hd
    rw [mem_simplex2D] at hd
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hdiff : (1 + u₁) ^ j₁ * (1 + u₂) ^ j₂ -
      ∑ d ∈ simplex2D m, (j₁.choose d.1 : ℚ) * (j₂.choose d.2 : ℚ) * u₁ ^ d.1 * u₂ ^ d.2 =
      ∑ d ∈ B \ simplex2D m, (j₁.choose d.1 : ℚ) * (j₂.choose d.2 : ℚ) * u₁ ^ d.1 * u₂ ^ d.2 := by
    rw [hprod, ← Finset.sum_sdiff hsub]
    ring
  rw [hdiff]
  refine QValGe_sum hp (B \ simplex2D m) _ fun d hd => ?_
  have hnot : ¬ d.1 + d.2 < m := by
    intro hlt; exact (Finset.mem_sdiff.mp hd).2 (mem_simplex2D.mpr hlt)
  have hge : m ≤ d.1 + d.2 := by omega
  have hq1 : QValGe p (1 * d.1) (u₁ ^ d.1) := QValGe_pow hp hu₁ d.1
  have hq2 : QValGe p (1 * d.2) (u₂ ^ d.2) := QValGe_pow hp hu₂ d.2
  have hq12 : QValGe p (d.1 + d.2) (u₁ ^ d.1 * u₂ ^ d.2) := by
    simpa [one_mul] using QValGe_mul hp hq1 hq2
  have hqm : QValGe p m (u₁ ^ d.1 * u₂ ^ d.2) := QValGe_mono hge hq12
  have hc12 : QValGe p 0 ((j₁.choose d.1 : ℚ) * (j₂.choose d.2 : ℚ)) := by
    simpa using QValGe_mul hp (QValGe_nat p hp (j₁.choose d.1)) (QValGe_nat p hp (j₂.choose d.2))
  have htot := QValGe_mul hp hc12 hqm
  simpa [zero_add, mul_assoc] using htot

/-- **핵심 정리 1 (`det_rect_sheared_2d_padic_val_ge`)**:
2차원 직사각 전단 행렬(`D₀ ≥ m + D₁`)의 행렬식은 무손실로 `QValGe p ((simplex2D D₁).card * m)`를 만족한다. -/
theorem det_rect_sheared_2d_padic_val_ge {p D₀ D₁ m : ℕ} (hp : Nat.Prime p)
    (hD₀ : m + D₁ ≤ D₀)
    {α β₁ β₂ : ℚ} (hαne0 : α ≠ 0) (hα0 : QValGe p 0 α) (hαinv0 : QValGe p 0 α⁻¹)
    (hαm : QValGe p m (α - 1))
    (hβ₁ : QValGe p 1 (β₁ - 1)) (hβ₂ : QValGe p 1 (β₂ - 1))
    (i : ℕ × ℕ → ℤ) (T : Row2D D₀ D₁ → ℕ × ℕ) :
    QValGe p ((simplex2D D₁).card * m) (rectSheared2DMatrix D₀ D₁ α β₁ β₂ i T).det := by
  set u₁ : ℚ := β₁ - 1
  set u₂ : ℚ := β₂ - 1
  have hβ₁_eq : β₁ = 1 + u₁ := by dsimp only [u₁]; ring
  have hβ₂_eq : β₂ = 1 + u₂ := by dsimp only [u₂]; ring
  have h1_0 : QValGe p 0 (1 : ℚ) := by simpa using QValGe_nat p hp 1
  have hβ₁_0 : QValGe p 0 β₁ := by
    rw [hβ₁_eq]; exact QValGe_add hp h1_0 (QValGe_mono (Nat.zero_le 1) hβ₁)
  have hβ₂_0 : QValGe p 0 β₂ := by
    rw [hβ₂_eq]; exact QValGe_add hp h1_0 (QValGe_mono (Nat.zero_le 1) hβ₂)
  -- 단위 하삼각 행렬 `U` 구성: 위 블록은 항등, 아래 블록 `(k₁, k₂)`에서 위 블록 `(r₁, r₂)`를 차감.
  -- `choose_mul_choose_eq_sum j k d`의 정확 형태: `∑ s ∈ range (d+1), k.choose (d-s) * (k+s).choose k * j.choose (k+s)`!
  let coeff (k r : ℕ × ℕ) : ℚ :=
    ∑ d ∈ simplex2D m,
      if k.1 ≤ r.1 ∧ r.1 ≤ k.1 + d.1 ∧ k.2 ≤ r.2 ∧ r.2 ≤ k.2 + d.2 then
        ((k.1.choose (d.1 - (r.1 - k.1)) * r.1.choose k.1 : ℕ) : ℚ) *
        ((k.2.choose (d.2 - (r.2 - k.2)) * r.2.choose k.2 : ℕ) : ℚ) *
        (u₁ ^ d.1 * u₂ ^ d.2)
      else 0
  let Cblk : Matrix {k // k ∈ simplex2D D₁} {k // k ∈ simplex2D D₀} ℚ :=
    Matrix.of (fun k r' => -coeff k.1 r'.1)
  let U : Matrix (Row2D D₀ D₁) (Row2D D₀ D₁) ℚ :=
    Matrix.fromBlocks (1 : Matrix {k // k ∈ simplex2D D₀} _ ℚ) 0 Cblk
      (1 : Matrix {k // k ∈ simplex2D D₁} _ ℚ)
  have hU_det : U.det = 1 := by
    dsimp only [U]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]
  let M := rectSheared2DMatrix D₀ D₁ α β₁ β₂ i T
  let N := U * M
  have hdet_eq : M.det = N.det := by
    dsimp only [N]; rw [Matrix.det_mul, hU_det, one_mul]
  have hN_top : ∀ (r : {k // k ∈ simplex2D D₀}) (c : Row2D D₀ D₁), QValGe p 0 (N (Sum.inl r) c) := by
    intro r c
    have hval : N (Sum.inl r) c = M (Sum.inl r) c := by
      change (U * M) (Sum.inl r) c = _
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [U, Matrix.fromBlocks, Matrix.one_apply]
    rw [hval]
    dsimp only [M, rectSheared2DMatrix]
    simpa using QValGe_mul hp (QValGe_nat p hp ((T c).1.choose r.1.1)) (QValGe_nat p hp ((T c).2.choose r.1.2))
  have hN_bot : ∀ (k : {k // k ∈ simplex2D D₁}) (c : Row2D D₀ D₁), QValGe p m (N (Sum.inr k) c) := by
    intro k c
    set j₁ := (T c).1
    set j₂ := (T c).2
    have hsum_top : ∑ r : {r // r ∈ simplex2D D₀}, coeff k.1 r.1 * ((j₁.choose r.1.1 : ℚ) * (j₂.choose r.1.2 : ℚ)) =
        (j₁.choose k.1.1 : ℚ) * (j₂.choose k.1.2 : ℚ) *
        ∑ d ∈ simplex2D m, (j₁.choose d.1 : ℚ) * (j₂.choose d.2 : ℚ) * u₁ ^ d.1 * u₂ ^ d.2 := by
      have hswap :
          ∑ r : {r // r ∈ simplex2D D₀}, coeff k.1 r.1 * ((j₁.choose r.1.1 : ℚ) * (j₂.choose r.1.2 : ℚ)) =
          ∑ d ∈ simplex2D m, u₁ ^ d.1 * u₂ ^ d.2 *
            ∑ r : {r // r ∈ simplex2D D₀},
              if k.1.1 ≤ r.1.1 ∧ r.1.1 ≤ k.1.1 + d.1 ∧ k.1.2 ≤ r.1.2 ∧ r.1.2 ≤ k.1.2 + d.2 then
                (((k.1.1.choose (d.1 - (r.1.1 - k.1.1)) * r.1.1.choose k.1.1 : ℕ) : ℚ) * (j₁.choose r.1.1 : ℚ)) *
                (((k.1.2.choose (d.2 - (r.1.2 - k.1.2)) * r.1.2.choose k.1.2 : ℕ) : ℚ) * (j₂.choose r.1.2 : ℚ))
              else 0 := by
        simp only [coeff, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hk_lt : k.1.1 + k.1.2 < D₁ := mem_simplex2D.mp k.2
      have hd_lt : d.1 + d.2 < m := mem_simplex2D.mp hd
      have hinner :
          (∑ r : {r // r ∈ simplex2D D₀},
            if k.1.1 ≤ r.1.1 ∧ r.1.1 ≤ k.1.1 + d.1 ∧ k.1.2 ≤ r.1.2 ∧ r.1.2 ≤ k.1.2 + d.2 then
              (((k.1.1.choose (d.1 - (r.1.1 - k.1.1)) * r.1.1.choose k.1.1 : ℕ) : ℚ) * (j₁.choose r.1.1 : ℚ)) *
              (((k.1.2.choose (d.2 - (r.1.2 - k.1.2)) * r.1.2.choose k.1.2 : ℕ) : ℚ) * (j₂.choose r.1.2 : ℚ))
            else 0) =
          (∑ s₁ ∈ Finset.range (d.1 + 1),
            ((k.1.1.choose (d.1 - s₁) * (k.1.1 + s₁).choose k.1.1 : ℕ) : ℚ) * (j₁.choose (k.1.1 + s₁) : ℚ)) *
          (∑ s₂ ∈ Finset.range (d.2 + 1),
            ((k.1.2.choose (d.2 - s₂) * (k.1.2 + s₂).choose k.1.2 : ℕ) : ℚ) * (j₂.choose (k.1.2 + s₂) : ℚ)) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        -- Subtype 합을 `simplex2D D₀` 합으로 내린 뒤 필터링하여 `(range (d.1+1)) × (range (d.2+1))`과 전단사!
        have h1 : (∑ r : {r // r ∈ simplex2D D₀},
            if k.1.1 ≤ r.1.1 ∧ r.1.1 ≤ k.1.1 + d.1 ∧ k.1.2 ≤ r.1.2 ∧ r.1.2 ≤ k.1.2 + d.2 then
              (((k.1.1.choose (d.1 - (r.1.1 - k.1.1)) * r.1.1.choose k.1.1 : ℕ) : ℚ) * (j₁.choose r.1.1 : ℚ)) *
              (((k.1.2.choose (d.2 - (r.1.2 - k.1.2)) * r.1.2.choose k.1.2 : ℕ) : ℚ) * (j₂.choose r.1.2 : ℚ))
            else 0) =
            ∑ r ∈ (simplex2D D₀).filter (fun r => k.1.1 ≤ r.1 ∧ r.1 ≤ k.1.1 + d.1 ∧ k.1.2 ≤ r.2 ∧ r.2 ≤ k.1.2 + d.2),
              (((k.1.1.choose (d.1 - (r.1 - k.1.1)) * r.1.choose k.1.1 : ℕ) : ℚ) * (j₁.choose r.1 : ℚ)) *
              (((k.1.2.choose (d.2 - (r.2 - k.1.2)) * r.2.choose k.1.2 : ℕ) : ℚ) * (j₂.choose r.2 : ℚ)) := by
          rw [Finset.sum_filter, ← Finset.sum_coe_sort (simplex2D D₀)]
        rw [h1]
        refine Finset.sum_bij (fun r _ => (r.1 - k.1.1, r.2 - k.1.2)) ?_ ?_ ?_ ?_
        · intro r hr
          have h := (Finset.mem_filter.mp hr).2
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        · intro r₁ hr₁ r₂ hr₂ hEq
          have h1' := (Finset.mem_filter.mp hr₁).2
          have h2' := (Finset.mem_filter.mp hr₂).2
          rcases Prod.mk.inj hEq with ⟨ha, hb⟩
          exact Prod.ext (by omega) (by omega)
        · intro s hs
          rcases Finset.mem_product.mp hs with ⟨hs1, hs2⟩
          rw [Finset.mem_range] at hs1 hs2
          refine ⟨(k.1.1 + s.1, k.1.2 + s.2), ?_, Prod.ext (by omega) (by omega)⟩
          exact Finset.mem_filter.mpr ⟨mem_simplex2D.mpr (by omega), by omega⟩
        · intro r hr
          have h := (Finset.mem_filter.mp hr).2
          have hr1 : k.1.1 + (r.1 - k.1.1) = r.1 := by omega
          have hr2 : k.1.2 + (r.2 - k.1.2) = r.2 := by omega
          simp only [hr1, hr2]
      rw [hinner]
      have hid1 : (∑ s₁ ∈ Finset.range (d.1 + 1),
          ((k.1.1.choose (d.1 - s₁) * (k.1.1 + s₁).choose k.1.1 : ℕ) : ℚ) * (j₁.choose (k.1.1 + s₁) : ℚ)) =
          (j₁.choose k.1.1 : ℚ) * (j₁.choose d.1 : ℚ) := by
        have hnat := choose_mul_choose_eq_sum j₁ k.1.1 d.1
        have hq := congrArg (Nat.cast (R := ℚ)) hnat
        simp only [Nat.cast_mul, Nat.cast_sum] at hq
        rw [hq]
        refine Finset.sum_congr rfl fun s₁ _ => by push_cast; ring
      have hid2 : (∑ s₂ ∈ Finset.range (d.2 + 1),
          ((k.1.2.choose (d.2 - s₂) * (k.1.2 + s₂).choose k.1.2 : ℕ) : ℚ) * (j₂.choose (k.1.2 + s₂) : ℚ)) =
          (j₂.choose k.1.2 : ℚ) * (j₂.choose d.2 : ℚ) := by
        have hnat := choose_mul_choose_eq_sum j₂ k.1.2 d.2
        have hq := congrArg (Nat.cast (R := ℚ)) hnat
        simp only [Nat.cast_mul, Nat.cast_sum] at hq
        rw [hq]
        refine Finset.sum_congr rfl fun s₂ _ => by push_cast; ring
      rw [hid1, hid2]; ring
    have hN_eq : N (Sum.inr k) c =
        (j₁.choose k.1.1 : ℚ) * (j₂.choose k.1.2 : ℚ) *
        ((α ^ (i (T c)) - 1) * β₁ ^ j₁ * β₂ ^ j₂ +
         ((1 + u₁) ^ j₁ * (1 + u₂) ^ j₂ -
          ∑ d ∈ simplex2D m, (j₁.choose d.1 : ℚ) * (j₂.choose d.2 : ℚ) * u₁ ^ d.1 * u₂ ^ d.2)) := by
      have hmul : N (Sum.inr k) c = M (Sum.inr k) c -
          ∑ r : {r // r ∈ simplex2D D₀}, coeff k.1 r.1 * ((j₁.choose r.1.1 : ℚ) * (j₂.choose r.1.2 : ℚ)) := by
        change (U * M) (Sum.inr k) c = _
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [U, Cblk, M, rectSheared2DMatrix, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.one_apply, neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        dsimp only [j₁, j₂]
        ring
      rw [hmul, hsum_top]
      dsimp only [M, rectSheared2DMatrix, j₁, j₂]
      rw [← hβ₁_eq, ← hβ₂_eq]
      ring
    rw [hN_eq]
    have hterm1 : QValGe p m ((α ^ (i (T c)) - 1) * β₁ ^ j₁ * β₂ ^ j₂) := by
      have hαz := QValGe_zpow_sub_one hp hαne0 hα0 hαinv0 hαm (i (T c))
      have hb1 : QValGe p 0 (β₁ ^ j₁) := by simpa using QValGe_pow hp hβ₁_0 j₁
      have hb2 : QValGe p 0 (β₂ ^ j₂) := by simpa using QValGe_pow hp hβ₂_0 j₂
      simpa using QValGe_mul hp (QValGe_mul hp hαz hb1) hb2
    have hterm2 : QValGe p m ((1 + u₁) ^ j₁ * (1 + u₂) ^ j₂ -
        ∑ d ∈ simplex2D m, (j₁.choose d.1 : ℚ) * (j₂.choose d.2 : ℚ) * u₁ ^ d.1 * u₂ ^ d.2) :=
      QValGe_two_var_binom_tail hp hβ₁ hβ₂ j₁ j₂
    have hsum_q := QValGe_add hp hterm1 hterm2
    have hch : QValGe p 0 ((j₁.choose k.1.1 : ℚ) * (j₂.choose k.1.2 : ℚ)) := by
      simpa using QValGe_mul hp (QValGe_nat p hp (j₁.choose k.1.1)) (QValGe_nat p hp (j₂.choose k.1.2))
    simpa using QValGe_mul hp hch hsum_q
  rw [hdet_eq, Matrix.det_apply]
  refine QValGe_sum hp Finset.univ _ fun σ _ => ?_
  have hprod_q : QValGe p ((simplex2D D₁).card * m) (∏ r : Row2D D₀ D₁, N (σ r) r) := by
    have hreidx : ∏ r : Row2D D₀ D₁, N (σ r) r = ∏ r : Row2D D₀ D₁, N r (σ⁻¹ r) :=
      Fintype.prod_equiv σ _ _ fun r => by simp
    rw [hreidx, Fintype.prod_sum_type]
    have htop_prod : QValGe p 0 (∏ r : {k // k ∈ simplex2D D₀}, N (Sum.inl r) (σ⁻¹ (Sum.inl r))) := by
      have h1 := QValGe_prod hp Finset.univ (fun _ => 0)
        (fun r : {k // k ∈ simplex2D D₀} => N (Sum.inl r) (σ⁻¹ (Sum.inl r)))
        (fun r _ => hN_top r _)
      simpa using h1
    have hbot_prod : QValGe p ((simplex2D D₁).card * m)
        (∏ r : {k // k ∈ simplex2D D₁}, N (Sum.inr r) (σ⁻¹ (Sum.inr r))) := by
      have h1 := QValGe_prod hp Finset.univ (fun _ => m)
        (fun r : {k // k ∈ simplex2D D₁} => N (Sum.inr r) (σ⁻¹ (Sum.inr r)))
        (fun r _ => hN_bot r _)
      simpa [Finset.sum_const, Fintype.card_coe] using h1
    simpa using QValGe_mul hp htop_prod hbot_prod
  have hsign_q : QValGe p 0 (((Equiv.Perm.sign σ : ℤ) : ℚ)) := QValGe_int p hp _
  simpa [Units.smul_def, zsmul_eq_mul] using QValGe_mul hp hsign_q hprod_q

/-! ## Section 2: 아핀 베주 정리 (`affine_bezout_card_le`) 및 2차원 다항식 보조정리 -/

private lemma totalDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ) (n : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma totalDegree_finset_prod_eq {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℚ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [MvPolynomial.totalDegree_mul_of_isDomain ha0 hs0, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- 총차수 `≤ n`인 2변수 다항식 부분공간 `polyDegLe n ⊆ MvPolynomial (Fin 2) ℚ`. -/
noncomputable def polyDegLe (n : ℕ) : Submodule ℚ (MvPolynomial (Fin 2) ℚ) where
  carrier := {P | P.totalDegree ≤ n}
  add_mem' {a b} ha hb := le_trans (MvPolynomial.totalDegree_add a b) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c {x} hx := le_trans (MvPolynomial.totalDegree_smul_le c x) hx

/-- `polyDegLe n`의 단항식 기저 (유한차원성 및 `finrank` 동시 확보). -/
noncomputable def polyDegLeBasis (n : ℕ) :
    Module.Basis {k : ℕ × ℕ // k ∈ simplex2D (n + 1)} ℚ (polyDegLe n) := by
  let mon : {k : ℕ × ℕ // k ∈ simplex2D (n + 1)} → polyDegLe n := fun k =>
    ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![k.1.1, k.1.2]) (1 : ℚ), by
      change (MvPolynomial.monomial _ (1 : ℚ)).totalDegree ≤ n
      rw [MvPolynomial.totalDegree_monomial _ (one_ne_zero)]
      have hlt : k.1.1 + k.1.2 < n + 1 := mem_simplex2D.mp k.2
      have hsum : (Finsupp.equivFunOnFinite.symm ![k.1.1, k.1.2]).sum (fun _ e => e) = k.1.1 + k.1.2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        rfl
      rw [hsum]; omega⟩
  have hli : LinearIndependent ℚ mon := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hval : (∑ j : {k // k ∈ simplex2D (n + 1)}, g j • (mon j).1) = 0 := by
      have h1 := congrArg Subtype.val hg
      simpa [Submodule.coe_sum, Submodule.coe_smul] using h1
    have hc := congrArg (fun P : MvPolynomial (Fin 2) ℚ => P.coeff (Finsupp.equivFunOnFinite.symm ![k.1.1, k.1.2])) hval
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
    change (∑ j : {k // k ∈ simplex2D (n + 1)}, (g j • (mon j).1).coeff (Finsupp.equivFunOnFinite.symm ![k.1.1, k.1.2])) = 0 at hc
    rw [Finset.sum_eq_single k] at hc
    · rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul] at hc
      simp only [mon, MvPolynomial.coeff_monomial, ↓reduceIte, mul_one] at hc
      exact hc
    · intro j _ hjk
      have hne : Finsupp.equivFunOnFinite.symm ![j.1.1, j.1.2] ≠
          Finsupp.equivFunOnFinite.symm ![k.1.1, k.1.2] := by
        intro hEq
        have h0 : j.1.1 = k.1.1 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
        have h1 : j.1.2 = k.1.2 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hEq
        exact hjk (Subtype.ext (Prod.ext h0 h1))
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul]
      simp only [mon, MvPolynomial.coeff_monomial, hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range mon) := by
    intro P _
    have hP_eq : P.1 = ∑ d ∈ P.1.support, MvPolynomial.monomial d (P.1.coeff d) :=
      P.1.as_sum
    have hP_mem : P = ∑ d ∈ P.1.support,
        if hd : (d 0, d 1) ∈ simplex2D (n + 1) then
          (P.1.coeff d) • mon ⟨(d 0, d 1), hd⟩
        else 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      conv_lhs => rw [hP_eq]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_deg : d 0 + d 1 ≤ n := by
        have h1 : d.sum (fun _ e => e) ≤ P.1.totalDegree :=
          Finset.le_sup (f := fun s => s.sum fun _ e => e) hd
        have h2 : P.1.totalDegree ≤ n := P.2
        have h3 : d.sum (fun _ e => e) = d 0 + d 1 := by
          simp [Finsupp.sum_fintype, Fin.sum_univ_two]
        omega
      have hmem : (d 0, d 1) ∈ simplex2D (n + 1) := mem_simplex2D.mpr (by omega)
      simp only [hmem, ↓reduceDIte, Submodule.coe_smul, mon, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hd_eq : d = Finsupp.equivFunOnFinite.symm ![d 0, d 1] := by
        ext i; fin_cases i <;> rfl
      rw [← hd_eq]
    rw [hP_mem]
    refine Submodule.sum_mem _ fun d _ => ?_
    split_ifs with hd
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(d 0, d 1), hd⟩, rfl⟩)
    · exact Submodule.zero_mem _
  exact Module.Basis.mk hli hspan

instance polyDegLe_finite (n : ℕ) : Module.Finite ℚ (polyDegLe n) :=
  Module.Finite.of_basis (polyDegLeBasis n)

lemma finrank_polyDegLe (n : ℕ) :
    Module.finrank ℚ (polyDegLe n) = (n + 1) * (n + 2) / 2 := by
  rw [Module.finrank_eq_card_basis (polyDegLeBasis n), Fintype.card_coe, card_simplex2D (n + 1)]

/-- 2차원 다항식 평가 `eval2Q (x, y) F := MvPolynomial.eval ![x, y] F`. -/
noncomputable def eval2Q (pt : ℚ × ℚ) (F : MvPolynomial (Fin 2) ℚ) : ℚ :=
  MvPolynomial.eval ![pt.1, pt.2] F

/-- **핵심 정리 2 (`affine_bezout_card_le`, 아핀 베주 정리)**:
$\mathbb{Q}[X, Y]$의 비영 서로소 두 다항식 $F, G$의 공통 영점 유한집합 $Z \subset \mathbb{Q}^2$는
`Z.card ≤ F.totalDegree * G.totalDegree`를 만족한다. -/
theorem affine_bezout_card_le {F G : MvPolynomial (Fin 2) ℚ}
    (hF : F ≠ 0) (hG : G ≠ 0) (hcop : IsRelPrime F G)
    (Z : Finset (ℚ × ℚ))
    (hZ : ∀ pt ∈ Z, eval2Q pt F = 0 ∧ eval2Q pt G = 0) :
    Z.card ≤ F.totalDegree * G.totalDegree := by
  set d₁ := F.totalDegree
  set d₂ := G.totalDegree
  by_cases hd1 : d₁ = 0
  · have hF_eq : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd1
    have hc_ne : F.coeff 0 ≠ 0 := fun h0 => hF (by rw [hF_eq, h0, map_zero])
    have hZ_empty : Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro pt hpt
      have h0 := (hZ pt hpt).1
      rw [eval2Q, hF_eq, MvPolynomial.eval_C] at h0
      exact hc_ne h0
    rw [hZ_empty, Finset.card_empty]; exact Nat.zero_le _
  by_cases hd2 : d₂ = 0
  · have hG_eq : G = MvPolynomial.C (G.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd2
    have hc_ne : G.coeff 0 ≠ 0 := fun h0 => hG (by rw [hG_eq, h0, map_zero])
    have hZ_empty : Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro pt hpt
      have h0 := (hZ pt hpt).2
      rw [eval2Q, hG_eq, MvPolynomial.eval_C] at h0
      exact hc_ne h0
    rw [hZ_empty, Finset.card_empty]; exact Nat.zero_le _
  set n : ℕ := Z.card + d₁ + d₂
  -- Step 1: 평가 선형사상 `ev : polyDegLe n →ₗ[ℚ] (Z → ℚ)`은 전사!
  let ev : polyDegLe n →ₗ[ℚ] ({pt // pt ∈ Z} → ℚ) :=
    { toFun := fun P pt => eval2Q pt.1 P.1
      map_add' := fun P Q => by ext pt; simp [eval2Q]
      map_smul' := fun c P => by ext pt; simp [eval2Q] }
  have hev_surj : Function.Surjective ev := by
    let bad : Finset ℚ := (Z ×ˢ Z).image (fun pq =>
      if pq.1.2 = pq.2.2 then 0 else -(pq.1.1 - pq.2.1) / (pq.1.2 - pq.2.2))
    obtain ⟨a, ha⟩ : ∃ a : ℚ, a ∉ bad := Infinite.exists_notMem_finset bad
    have hlin_inj : ∀ p ∈ Z, ∀ q ∈ Z, p.1 + a * p.2 = q.1 + a * q.2 → p = q := by
      intro p hp q hq hEq
      by_cases hy : p.2 = q.2
      · have hx : p.1 = q.1 := by rw [hy] at hEq; linarith
        exact Prod.ext hx hy
      · exfalso
        apply ha
        refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
        simp only [hy, ↓reduceIte]
        have hne : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hy
        field_simp [hne]; linarith
    intro f
    let linPoly : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1
    have hlin_deg : linPoly.totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · simp
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        simp
    let lagr (p : {pt // pt ∈ Z}) : MvPolynomial (Fin 2) ℚ :=
      ∏ q ∈ Z.erase p.1,
        MvPolynomial.C (((p.1.1 + a * p.1.2) - (q.1 + a * q.2))⁻¹) *
        (linPoly - MvPolynomial.C (q.1 + a * q.2))
    have hlagr_deg : ∀ p : {pt // pt ∈ Z}, (lagr p).totalDegree ≤ n := by
      intro p
      have h1 : (lagr p).totalDegree ≤ ∑ _q ∈ Z.erase p.1, 1 := by
        refine le_trans (totalDegree_finset_prod_le _ _) ?_
        refine Finset.sum_le_sum fun q _ => ?_
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hlin_deg (by rw [MvPolynomial.totalDegree_C]; omega))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      have hc : (Z.erase p.1).card ≤ Z.card := Finset.card_erase_le
      omega
    let P_val : MvPolynomial (Fin 2) ℚ := ∑ p : {pt // pt ∈ Z}, MvPolynomial.C (f p) * lagr p
    have hP_deg : P_val.totalDegree ≤ n := by
      refine totalDegree_finset_sum_le _ _ n fun p _ => ?_
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hlagr_deg p
    refine ⟨⟨P_val, hP_deg⟩, ?_⟩
    ext pt
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, eval2Q, P_val, map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_eq_single pt]
    · have hlagr_one : MvPolynomial.eval ![pt.1.1, pt.1.2] (lagr pt) = 1 := by
        dsimp only [lagr]
        rw [map_prod]
        refine Finset.prod_eq_one fun q hq => ?_
        have hqZ : q ∈ Z := Finset.mem_of_mem_erase hq
        have hqne : q ≠ pt.1 := Finset.ne_of_mem_erase hq
        have hdiff_ne : (pt.1.1 + a * pt.1.2) - (q.1 + a * q.2) ≠ 0 := fun h0 =>
          hqne (hlin_inj pt.1 pt.2 q hqZ (sub_eq_zero.mp h0)).symm
        simp only [linPoly, map_mul, map_sub, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact inv_mul_cancel₀ hdiff_ne
      rw [hlagr_one, mul_one]
    · intro p _ hne
      have hlagr_zero : MvPolynomial.eval ![pt.1.1, pt.1.2] (lagr p) = 0 := by
        dsimp only [lagr]
        rw [map_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), pt.2⟩) ?_
        simp [linPoly]
      rw [hlagr_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ pt) h
  -- Step 2: `Φ : Submodule.prod (polyDegLe (Z.card + d₂)) (polyDegLe (Z.card + d₁)) →ₗ[ℚ] polyDegLe n` 정의!
  let Φ : ↥(Submodule.prod (polyDegLe (Z.card + d₂)) (polyDegLe (Z.card + d₁))) →ₗ[ℚ] polyDegLe n :=
    { toFun := fun AB =>
        ⟨AB.1.1 * F + AB.1.2 * G, by
          change (AB.1.1 * F + AB.1.2 * G).totalDegree ≤ n
          have hA : AB.1.1.totalDegree ≤ Z.card + d₂ := AB.2.1
          have hB : AB.1.2.totalDegree ≤ Z.card + d₁ := AB.2.2
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_; omega
          · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_; omega⟩
      map_add' := fun x y => by apply Subtype.ext; dsimp; ring
      map_smul' := fun c x => by
        apply Subtype.ext
        change (c • x.1.1) * F + (c • x.1.2) * G = c • (x.1.1 * F + x.1.2 * G)
        rw [smul_add, smul_mul_assoc, smul_mul_assoc] }
  have hΦ_range_le : LinearMap.range Φ ≤ LinearMap.ker ev := by
    rintro _ ⟨AB, rfl⟩
    rw [LinearMap.mem_ker]; ext pt
    have ⟨hF0, hG0⟩ := hZ pt.1 pt.2
    change eval2Q pt.1 (AB.1.1 * F + AB.1.2 * G) = 0
    simp only [eval2Q, map_add, map_mul] at hF0 hG0 ⊢
    rw [hF0, hG0]; ring
  -- Step 3: `ψ : polyDegLe Z.card ≃ₗ[ℚ] LinearMap.ker Φ`!
  let ψ : polyDegLe Z.card →ₗ[ℚ] LinearMap.ker Φ :=
    { toFun := fun C =>
        ⟨⟨(C.1 * G, -(C.1 * F)), by
            refine ⟨?_, ?_⟩
            · change (C.1 * G).totalDegree ≤ Z.card + d₂
              have hC : C.1.totalDegree ≤ Z.card := C.2
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_; omega
            · change (-(C.1 * F)).totalDegree ≤ Z.card + d₁
              rw [MvPolynomial.totalDegree_neg]
              have hC : C.1.totalDegree ≤ Z.card := C.2
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_; omega⟩,
         by
          rw [LinearMap.mem_ker]; apply Subtype.ext; dsimp [Φ]; ring⟩
      map_add' := fun x y => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> dsimp <;> ring
      map_smul' := fun c x => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · change (c • x.1) * G = c • (x.1 * G); rw [smul_mul_assoc]
        · change -((c • x.1) * F) = c • -(x.1 * F); rw [smul_mul_assoc, smul_neg] }
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · intro C₁ C₂ hEq
      have h1 : C₁.1 * G = C₂.1 * G := congrArg (fun x => x.1.1.1) hEq
      exact Subtype.ext (mul_right_cancel₀ hG h1)
    · rintro ⟨⟨⟨A, B⟩, hAB_mem⟩, hker⟩
      have hAB0 : A * F + B * G = 0 := congrArg (fun x => x.1) hker
      have hFdvd : F ∣ B * G := ⟨-A, by linear_combination hAB0⟩
      have hFdvdB : F ∣ B := hcop.dvd_of_dvd_mul_right hFdvd
      rcases hFdvdB with ⟨C_neg, hB_eq⟩
      set C := -C_neg
      have hB_eq' : B = -(C * F) := by rw [hB_eq]; dsimp only [C]; ring
      have hA_eq : A = C * G := by
        have h1 : (A - C * G) * F = 0 := by linear_combination hAB0 - hB_eq' * G
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hF)
      have hC_deg : C.totalDegree ≤ Z.card := by
        by_cases hC0 : C = 0
        · simp [hC0]
        · have hmul_deg := MvPolynomial.totalDegree_mul_of_isDomain hC0 hG
          have hA_deg : (C * G).totalDegree ≤ Z.card + d₂ := hA_eq ▸ hAB_mem.1
          omega
      refine ⟨⟨C, hC_deg⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact hA_eq.symm
      · exact hB_eq'.symm
  have hkerΦ_rank : Module.finrank ℚ (LinearMap.ker Φ) = Module.finrank ℚ (polyDegLe Z.card) :=
    (LinearEquiv.ofBijective ψ hψ_bij).finrank_eq.symm
  -- Step 4: 차원 계산!
  have hfin_ev : Module.finrank ℚ (LinearMap.range ev) + Module.finrank ℚ (LinearMap.ker ev) =
      Module.finrank ℚ (polyDegLe n) := LinearMap.finrank_range_add_finrank_ker ev
  have hrange_ev : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hev_surj
  have hfin_range_ev : Module.finrank ℚ (LinearMap.range ev) = Z.card := by
    rw [hrange_ev, finrank_top, Module.finrank_pi_fintype]
    simp
  have hdom_fin : Module.Finite ℚ ↥(Submodule.prod (polyDegLe (Z.card + d₂)) (polyDegLe (Z.card + d₁))) :=
    Module.Finite.equiv (Submodule.prodEquiv (polyDegLe (Z.card + d₂)) (polyDegLe (Z.card + d₁))).symm
  have hdom_rank : Module.finrank ℚ ↥(Submodule.prod (polyDegLe (Z.card + d₂)) (polyDegLe (Z.card + d₁))) =
      Module.finrank ℚ (polyDegLe (Z.card + d₂)) + Module.finrank ℚ (polyDegLe (Z.card + d₁)) := by
    rw [(Submodule.prodEquiv (polyDegLe (Z.card + d₂)) (polyDegLe (Z.card + d₁))).finrank_eq,
        Module.finrank_prod]
  have hfin_Φ : Module.finrank ℚ (LinearMap.range Φ) + Module.finrank ℚ (LinearMap.ker Φ) =
      Module.finrank ℚ (polyDegLe (Z.card + d₂)) + Module.finrank ℚ (polyDegLe (Z.card + d₁)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hdom_rank] at h1
    exact h1
  have hfin_range_Φ_le : Module.finrank ℚ (LinearMap.range Φ) ≤ Module.finrank ℚ (LinearMap.ker ev) :=
    Submodule.finrank_mono hΦ_range_le
  rw [hfin_range_ev, finrank_polyDegLe] at hfin_ev
  rw [hkerΦ_rank, finrank_polyDegLe, finrank_polyDegLe, finrank_polyDegLe] at hfin_Φ
  have h1 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := two_mul_tri_div (n + 1)
  have h2 : 2 * ((Z.card + d₂ + 1) * (Z.card + d₂ + 2) / 2) = (Z.card + d₂ + 1) * (Z.card + d₂ + 2) :=
    two_mul_tri_div (Z.card + d₂ + 1)
  have h3 : 2 * ((Z.card + d₁ + 1) * (Z.card + d₁ + 2) / 2) = (Z.card + d₁ + 1) * (Z.card + d₁ + 2) :=
    two_mul_tri_div (Z.card + d₁ + 1)
  have h4 : 2 * ((Z.card + 1) * (Z.card + 2) / 2) = (Z.card + 1) * (Z.card + 2) :=
    two_mul_tri_div (Z.card + 1)
  have h2Z : 2 * Z.card ≤ 2 * (d₁ * d₂) := by
    nlinarith only [h1, h2, h3, h4, hfin_ev, hfin_Φ, hfin_range_Φ_le,
      show n = Z.card + d₁ + d₂ from rfl]
  omega

/-- 보조: 2변수 비영 다항식 `F`는 격자 `(range (L + 1)) × (range (L + 1))` 위에
최대 `F.totalDegree * (L + 1)`개의 영점만 가진다. -/
lemma card_zeros_grid_le {F : MvPolynomial (Fin 2) ℚ} (hF : F ≠ 0) (L : ℕ) :
    (((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter
      (fun pt => eval2Q (pt.1, pt.2) F = 0)).card ≤ F.totalDegree * (L + 1) := by
  let toUni : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.X, Polynomial.C Polynomial.X]
  let fromUni : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0)
  have hfrom_to : ∀ Q : MvPolynomial (Fin 2) ℚ, fromUni (toUni Q) = Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [fromUni, toUni]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      fin_cases i
      · simp [fromUni, toUni]
      · simp [fromUni, toUni]
  have htoUni_eval : ∀ (x y : ℚ) (Q : MvPolynomial (Fin 2) ℚ),
      ((toUni Q).eval (Polynomial.C x)).eval y = eval2Q (x, y) Q := by
    intro x y Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [toUni, eval2Q]
    | add p q hp hq =>
      simp only [eval2Q, map_add, Polynomial.eval_add] at hp hq ⊢
      rw [hp, hq]
    | mul_X p i hp =>
      simp only [eval2Q, map_mul, Polynomial.eval_mul] at hp ⊢
      rw [hp]
      fin_cases i <;> simp [toUni]
  have htoUni_ne : toUni F ≠ 0 := fun h0 => hF (by rw [← hfrom_to F, h0, map_zero])
  set P := toUni F
  set dx := P.natDegree
  set lc : Polynomial ℚ := P.leadingCoeff
  have hlc_ne : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr htoUni_ne
  have hcoeff_eq : ∀ (a b : ℕ) (Q : MvPolynomial (Fin 2) ℚ),
      ((toUni Q).coeff a).coeff b = Q.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) := by
    intro a b Q
    induction Q using MvPolynomial.induction_on generalizing a b with
    | C c =>
      have h1 : toUni (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
        simp [toUni]
      rw [h1, Polynomial.coeff_C, MvPolynomial.coeff_C]
      by_cases ha : a = 0
      · subst ha
        simp only [↓reduceIte, Polynomial.coeff_C]
        by_cases hb : b = 0
        · subst hb
          have hz : (0 : Fin 2 →₀ ℕ) = Finsupp.equivFunOnFinite.symm ![0, 0] := by
            ext i; fin_cases i <;> rfl
          simp [hz]
        · have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.equivFunOnFinite.symm ![0, b] := by
            intro hEq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hEq; exact hb (by simpa using this.symm)
          simp [hb, hne]
      · have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.equivFunOnFinite.symm ![a, b] := by
          intro hEq; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq; exact ha (by simpa using this.symm)
        simp [ha, hne]
    | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    | mul_X p i hp =>
      fin_cases i
      · change ((toUni (p * MvPolynomial.X 0)).coeff a).coeff b =
          (p * MvPolynomial.X 0).coeff (Finsupp.equivFunOnFinite.symm ![a, b])
        have hX0 : toUni (p * MvPolynomial.X 0) = toUni p * Polynomial.X := by simp [toUni]
        rw [hX0]
        cases a with
        | zero =>
          rw [Polynomial.coeff_mul_X_zero, Polynomial.coeff_zero, MvPolynomial.coeff_mul_X']
          split_ifs with h
          · exfalso
            rw [Finsupp.mem_support_iff] at h
            exact h rfl
          · rfl
        | succ a =>
          rw [Polynomial.coeff_mul_X, hp a b, MvPolynomial.coeff_mul_X']
          have hmem : (0 : Fin 2) ∈ (Finsupp.equivFunOnFinite.symm ![a + 1, b]).support := by
            rw [Finsupp.mem_support_iff]; exact Nat.succ_ne_zero a
          simp only [hmem, ↓reduceIte]
          congr 1; ext j; fin_cases j <;> simp [Finsupp.tsub_apply]
      · change ((toUni (p * MvPolynomial.X 1)).coeff a).coeff b =
          (p * MvPolynomial.X 1).coeff (Finsupp.equivFunOnFinite.symm ![a, b])
        have hX1 : toUni (p * MvPolynomial.X 1) = toUni p * Polynomial.C Polynomial.X := by simp [toUni]
        rw [hX1, Polynomial.coeff_mul_C]
        cases b with
        | zero =>
          rw [Polynomial.coeff_mul_X_zero, MvPolynomial.coeff_mul_X']
          split_ifs with h
          · exfalso
            rw [Finsupp.mem_support_iff] at h
            exact h rfl
          · rfl
        | succ b =>
          rw [Polynomial.coeff_mul_X, hp a b, MvPolynomial.coeff_mul_X']
          have hmem : (1 : Fin 2) ∈ (Finsupp.equivFunOnFinite.symm ![a, b + 1]).support := by
            rw [Finsupp.mem_support_iff]; exact Nat.succ_ne_zero b
          simp only [hmem, ↓reduceIte]
          congr 1; ext j; fin_cases j <;> simp [Finsupp.tsub_apply]
  have hdeg_sum : dx + lc.natDegree ≤ F.totalDegree := by
    have hnz : F.coeff (Finsupp.equivFunOnFinite.symm ![dx, lc.natDegree]) ≠ 0 := by
      rw [← hcoeff_eq dx lc.natDegree F]
      exact Polynomial.leadingCoeff_ne_zero.mpr hlc_ne
    have hmem : Finsupp.equivFunOnFinite.symm ![dx, lc.natDegree] ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr hnz
    have h1 : (Finsupp.equivFunOnFinite.symm ![dx, lc.natDegree]).sum (fun _ e => e) ≤ F.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
    have h2 : (Finsupp.equivFunOnFinite.symm ![dx, lc.natDegree]).sum (fun _ e => e) = dx + lc.natDegree := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; rfl
    omega
  let S : Finset (ℕ × ℕ) :=
    ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter (fun pt => eval2Q (pt.1, pt.2) F = 0)
  let sliceX (y : ℕ) : Finset ℕ := (Finset.range (L + 1)).filter (fun x : ℕ => eval2Q (x, y) F = 0)
  have hcard_eq : S.card = ∑ y ∈ Finset.range (L + 1), (sliceX y).card := by
    have hbi : S = (Finset.range (L + 1)).biUnion (fun y => (sliceX y).image (fun x => (x, y))) := by
      ext ⟨x, y⟩
      simp only [S, sliceX, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · exact fun ⟨⟨hx, hy⟩, hz⟩ => ⟨y, hy, x, ⟨hx, hz⟩, rfl, rfl⟩
      · rintro ⟨y', hy', x', ⟨hx', hz'⟩, rfl, rfl⟩; exact ⟨⟨hx', hy'⟩, hz'⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ => Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
    · intro y₁ _ y₂ _ hne
      change Disjoint ((sliceX y₁).image (fun x => (x, y₁))) ((sliceX y₂).image (fun x => (x, y₂)))
      rw [Finset.disjoint_left]
      intro pt h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).2.symm
  let badY : Finset ℕ := (Finset.range (L + 1)).filter (fun y : ℕ => lc.eval (y : ℚ) = 0)
  have hbadY_card : badY.card ≤ lc.natDegree := by
    have hsub : badY.image (Nat.cast (R := ℚ)) ⊆ lc.roots.toFinset := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hlc_ne, Polynomial.IsRoot.def]
      exact (Finset.mem_filter.mp hy).2
    calc badY.card = (badY.image (Nat.cast (R := ℚ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ lc.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ lc.roots.card := Multiset.toFinset_card_le _
      _ ≤ lc.natDegree := Polynomial.card_roots' lc
  have hgood_y : ∀ y ∈ Finset.range (L + 1), y ∉ badY → (sliceX y).card ≤ dx := by
    intro y hy hy_not
    have hlc_y : lc.eval (y : ℚ) ≠ 0 := fun h0 => hy_not (Finset.mem_filter.mpr ⟨hy, h0⟩)
    let Fy : Polynomial ℚ := P.map (Polynomial.evalRingHom (y : ℚ))
    have hFy_coeff : Fy.coeff dx ≠ 0 := by
      rw [Polynomial.coeff_map]; exact hlc_y
    have hFy_ne : Fy ≠ 0 := fun h0 => hFy_coeff (by rw [h0, Polynomial.coeff_zero])
    have hFy_deg : Fy.natDegree ≤ dx := Polynomial.natDegree_map_le
    have hFy_eval : ∀ x : ℕ, Fy.eval (x : ℚ) = eval2Q (x, y) F := fun x => by
      rw [← htoUni_eval x y F]
      dsimp only [Fy, P]
      induction toUni F using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial n a => simp [Polynomial.eval_monomial, Polynomial.map_monomial]
    have hsub : (sliceX y).image (Nat.cast (R := ℚ)) ⊆ Fy.roots.toFinset := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hFy_ne, Polynomial.IsRoot.def, hFy_eval]
      exact (Finset.mem_filter.mp hx).2
    calc (sliceX y).card = ((sliceX y).image (Nat.cast (R := ℚ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ Fy.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Fy.roots.card := Multiset.toFinset_card_le _
      _ ≤ Fy.natDegree := Polynomial.card_roots' Fy
      _ ≤ dx := hFy_deg
  have hsum_split : S.card ≤ badY.card * (L + 1) + (L + 1) * dx := by
    rw [hcard_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1)) (fun y : ℕ => lc.eval (y : ℚ) = 0)]
    have h1 : ∑ y ∈ badY, (sliceX y).card ≤ badY.card * (L + 1) := by
      calc _ ≤ ∑ _y ∈ badY, (L + 1) := Finset.sum_le_sum fun y _ =>
            le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
        _ = badY.card * (L + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ y ∈ (Finset.range (L + 1)).filter (fun y : ℕ => ¬ lc.eval (y : ℚ) = 0),
          (sliceX y).card ≤ (L + 1) * dx := by
      calc _ ≤ ∑ _y ∈ (Finset.range (L + 1)).filter (fun y : ℕ => ¬ lc.eval (y : ℚ) = 0), dx :=
            Finset.sum_le_sum fun y hy => hgood_y y (Finset.mem_filter.mp hy).1
              (fun h => (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp h).2)
        _ = ((Finset.range (L + 1)).filter (fun y : ℕ => ¬ lc.eval (y : ℚ) = 0)).card * dx := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (L + 1) * dx := Nat.mul_le_mul_right dx (le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range]))
    exact Nat.add_le_add h1 h2
  calc S.card ≤ badY.card * (L + 1) + (L + 1) * dx := hsum_split
    _ ≤ lc.natDegree * (L + 1) + (L + 1) * dx := by gcongr
    _ = (dx + lc.natDegree) * (L + 1) := by ring
    _ ≤ F.totalDegree * (L + 1) := Nat.mul_le_mul_right (L + 1) hdeg_sum

/-- 2차원 평행이동 대수 자기동형 `shift2D (w₁, w₂) F := F(X + w₁, Y + w₂)`. -/
noncomputable def shift2D (w : ℚ × ℚ) : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C w.1, MvPolynomial.X 1 + MvPolynomial.C w.2])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C w.1, MvPolynomial.X 1 - MvPolynomial.C w.2])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

lemma eval2Q_shift2D (w pt : ℚ × ℚ) (F : MvPolynomial (Fin 2) ℚ) :
    eval2Q pt (shift2D w F) = eval2Q (pt.1 + w.1, pt.2 + w.2) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [shift2D, eval2Q]
  | add p q hp hq =>
    simp only [eval2Q, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [eval2Q, map_mul] at hp ⊢
    rw [hp]
    fin_cases i <;> simp [shift2D]

lemma shift2D_add (w₁ w₂ : ℚ × ℚ) (F : MvPolynomial (Fin 2) ℚ) :
    shift2D w₁ (shift2D w₂ F) = shift2D (w₁.1 + w₂.1, w₁.2 + w₂.2) F := by
  have hcomp : (shift2D w₁).toAlgHom.comp (shift2D w₂).toAlgHom =
      (shift2D (w₁.1 + w₂.1, w₁.2 + w₂.2)).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · simp [shift2D, map_add]; ring
    · simp [shift2D, map_add]; ring
  exact AlgHom.congr_fun hcomp F

lemma shift2D_zero (F : MvPolynomial (Fin 2) ℚ) : shift2D (0, 0) F = F := by
  have hcomp : (shift2D (0, 0)).toAlgHom = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [shift2D]
  exact AlgHom.congr_fun hcomp F

lemma totalDegree_shift2D (w : ℚ × ℚ) (F : MvPolynomial (Fin 2) ℚ) :
    (shift2D w F).totalDegree = F.totalDegree := by
  have hle : ∀ (v : ℚ × ℚ) (G : MvPolynomial (Fin 2) ℚ), (shift2D v G).totalDegree ≤ G.totalDegree := by
    intro v G
    have hG : shift2D v G = ∑ d ∈ G.support,
        MvPolynomial.C (G.coeff d) *
        (MvPolynomial.X 0 + MvPolynomial.C v.1) ^ (d 0) *
        (MvPolynomial.X 1 + MvPolynomial.C v.2) ^ (d 1) := by
      conv_lhs => rw [G.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
        MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fin.prod_univ_two, map_mul, map_pow, map_pow]
      simp [shift2D, mul_assoc]
    rw [hG]
    refine totalDegree_finset_sum_le _ _ _ fun d hd => ?_
    have h1 : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C v.1).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp))
    have h2 : (MvPolynomial.X (1 : Fin 2) + MvPolynomial.C v.2).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) (by simp))
    have hp1 : ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.C v.1) ^ (d 0)).totalDegree ≤ d 0 := by
      simpa using le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left (d 0) h1)
    have hp2 : ((MvPolynomial.X (1 : Fin 2) + MvPolynomial.C v.2) ^ (d 1)).totalDegree ≤ d 1 := by
      simpa using le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left (d 1) h2)
    have hmul1 : (MvPolynomial.C (G.coeff d) * (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C v.1) ^ (d 0)).totalDegree ≤ d 0 := by
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]; exact hp1
    have hm := le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hmul1 hp2)
    have hsup : d.sum (fun _ e => e) ≤ G.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hd
    have hsum : d.sum (fun _ e => e) = d 0 + d 1 := by simp [Finsupp.sum_fintype, Fin.sum_univ_two]
    omega
  apply le_antisymm (hle w F)
  have hinv : shift2D (-w.1, -w.2) (shift2D w F) = F := by
    rw [shift2D_add]; simp [shift2D_zero]
  calc F.totalDegree = (shift2D (-w.1, -w.2) (shift2D w F)).totalDegree := by rw [hinv]
    _ ≤ (shift2D w F).totalDegree := hle _ _

private lemma isUnit_mvPoly_eq_C {u : (MvPolynomial (Fin 2) ℚ)ˣ} :
    ∃ c : ℚ, c ≠ 0 ∧ (u : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C c := by
  have hu_deg : (u : MvPolynomial (Fin 2) ℚ).totalDegree = 0 := by
    have h1 : (u : MvPolynomial (Fin 2) ℚ) * (↑u⁻¹ : MvPolynomial (Fin 2) ℚ) = 1 := u.mul_inv
    have hne1 : (u : MvPolynomial (Fin 2) ℚ) ≠ 0 := u.ne_zero
    have hne2 : (↑u⁻¹ : MvPolynomial (Fin 2) ℚ) ≠ 0 := u⁻¹.ne_zero
    have hd := MvPolynomial.totalDegree_mul_of_isDomain hne1 hne2
    rw [h1, MvPolynomial.totalDegree_one] at hd; omega
  refine ⟨(u : MvPolynomial (Fin 2) ℚ).coeff 0, ?_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_deg⟩
  intro h0
  have hEq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_deg
  rw [h0, map_zero] at hEq
  exact u.ne_zero hEq

/-- **핵심 정리 3 (`eval_ne_zero_of_irred_trans_inv`)**:
$\mathbb{Q}[X, Y]$의 차수 `≥ 2` 기약 다항식 `F`가 비영 벡터 `v ≠ (0, 0)`에 대해
`Associated (shift2D v F) F`를 만족하면, `F`는 모든 유리점 `pt ∈ ℚ²`에서 0이 아니다! -/
theorem eval_ne_zero_of_irred_trans_inv {F : MvPolynomial (Fin 2) ℚ}
    (hF_irred : Irreducible F) (hF_deg : 2 ≤ F.totalDegree)
    {v : ℚ × ℚ} (hv : v ≠ (0, 0)) (hass : Associated (shift2D v F) F) :
    ∀ pt : ℚ × ℚ, eval2Q pt F ≠ 0 := by
  obtain ⟨u₁, u₂, huv⟩ : ∃ u₁ u₂ : ℚ, v.1 * u₁ + v.2 * u₂ = 1 := by
    by_cases h1 : v.1 ≠ 0
    · exact ⟨v.1⁻¹, 0, by simp [mul_inv_cancel₀ h1]⟩
    · push Not at h1
      have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
      exact ⟨0, v.2⁻¹, by simp [h1, mul_inv_cancel₀ h2]⟩
  let u : ℚ × ℚ := (u₁, u₂)
  let fwd : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.C v.1 * MvPolynomial.X 1 + MvPolynomial.C u₂ * MvPolynomial.X 0,
                          MvPolynomial.C v.2 * MvPolynomial.X 1 - MvPolynomial.C u₁ * MvPolynomial.X 0]
  let bwd : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.C v.2 * MvPolynomial.X 0 - MvPolynomial.C v.1 * MvPolynomial.X 1,
                          MvPolynomial.C u₁ * MvPolynomial.X 0 + MvPolynomial.C u₂ * MvPolynomial.X 1]
  have hC : MvPolynomial.C v.1 * MvPolynomial.C u₁ + MvPolynomial.C v.2 * MvPolynomial.C u₂ =
      (1 : MvPolynomial (Fin 2) ℚ) := by
    rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
  have hfb : fwd.comp bwd = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · rw [AlgHom.comp_apply, AlgHom.id_apply]
      have hb0 : bwd (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.C v.2 * MvPolynomial.X 0 - MvPolynomial.C v.1 * MvPolynomial.X 1 := by
        dsimp only [bwd]; rw [MvPolynomial.aeval_X]; rfl
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hb0]
      simp only [fwd, map_sub, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc MvPolynomial.C v.2 * (MvPolynomial.C v.1 * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C u₂ * MvPolynomial.X 0) -
              MvPolynomial.C v.1 * (MvPolynomial.C v.2 * MvPolynomial.X 1 - MvPolynomial.C u₁ * MvPolynomial.X 0)
          = MvPolynomial.X (0 : Fin 2) * (MvPolynomial.C v.1 * MvPolynomial.C u₁ + MvPolynomial.C v.2 * MvPolynomial.C u₂) := by ring
        _ = MvPolynomial.X (0 : Fin 2) := by rw [hC, mul_one]
    · rw [AlgHom.comp_apply, AlgHom.id_apply]
      have hb1 : bwd (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.C u₁ * MvPolynomial.X 0 + MvPolynomial.C u₂ * MvPolynomial.X 1 := by
        dsimp only [bwd]; rw [MvPolynomial.aeval_X]; rfl
      rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hb1]
      simp only [fwd, map_add, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc MvPolynomial.C u₁ * (MvPolynomial.C v.1 * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C u₂ * MvPolynomial.X 0) +
              MvPolynomial.C u₂ * (MvPolynomial.C v.2 * MvPolynomial.X 1 - MvPolynomial.C u₁ * MvPolynomial.X 0)
          = MvPolynomial.X (1 : Fin 2) * (MvPolynomial.C v.1 * MvPolynomial.C u₁ + MvPolynomial.C v.2 * MvPolynomial.C u₂) := by ring
        _ = MvPolynomial.X (1 : Fin 2) := by rw [hC, mul_one]
  have hbf : bwd.comp fwd = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · rw [AlgHom.comp_apply, AlgHom.id_apply]
      have hf0 : fwd (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.C v.1 * MvPolynomial.X 1 + MvPolynomial.C u₂ * MvPolynomial.X 0 := by
        dsimp only [fwd]; rw [MvPolynomial.aeval_X]; rfl
      rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hf0]
      simp only [bwd, map_add, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc MvPolynomial.C v.1 * (MvPolynomial.C u₁ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C u₂ * MvPolynomial.X 1) +
              MvPolynomial.C u₂ * (MvPolynomial.C v.2 * MvPolynomial.X 0 - MvPolynomial.C v.1 * MvPolynomial.X 1)
          = MvPolynomial.X (0 : Fin 2) * (MvPolynomial.C v.1 * MvPolynomial.C u₁ + MvPolynomial.C v.2 * MvPolynomial.C u₂) := by ring
        _ = MvPolynomial.X (0 : Fin 2) := by rw [hC, mul_one]
    · rw [AlgHom.comp_apply, AlgHom.id_apply]
      have hf1 : fwd (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.C v.2 * MvPolynomial.X 1 - MvPolynomial.C u₁ * MvPolynomial.X 0 := by
        dsimp only [fwd]; rw [MvPolynomial.aeval_X]; rfl
      rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hf1]
      simp only [bwd, map_sub, map_mul, aeval_C, aeval_X, algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc MvPolynomial.C v.2 * (MvPolynomial.C u₁ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C u₂ * MvPolynomial.X 1) -
              MvPolynomial.C u₁ * (MvPolynomial.C v.2 * MvPolynomial.X 0 - MvPolynomial.C v.1 * MvPolynomial.X 1)
          = MvPolynomial.X (1 : Fin 2) * (MvPolynomial.C v.1 * MvPolynomial.C u₁ + MvPolynomial.C v.2 * MvPolynomial.C u₂) := by ring
        _ = MvPolynomial.X (1 : Fin 2) := by rw [hC, mul_one]
  let linEquiv : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    AlgEquiv.ofAlgHom fwd bwd hfb hbf
  set G := linEquiv F
  have hG_irred : Irreducible G := by
    constructor
    · intro hu
      have hF_eq : F = linEquiv.symm G := (linEquiv.symm_apply_apply F).symm
      exact hF_irred.not_isUnit (hF_eq ▸ hu.map linEquiv.symm.toMonoidHom)
    · intro a b hab
      have hF_eq : F = linEquiv.symm a * linEquiv.symm b := by
        rw [← map_mul, ← hab, AlgEquiv.symm_apply_apply]
      rcases hF_irred.isUnit_or_isUnit hF_eq with ha | hb
      · left; simpa using ha.map linEquiv.toMonoidHom
      · right; simpa using hb.map linEquiv.toMonoidHom
  have hshift_comm : shift2D (0, 1) G = linEquiv (shift2D v F) := by
    have hshC : ∀ r : ℚ, shift2D (0, 1) (MvPolynomial.C r) = MvPolynomial.C r := fun r => by simp [shift2D]
    have hlinC : ∀ r : ℚ, linEquiv (MvPolynomial.C r) = MvPolynomial.C r := fun r => by simp [linEquiv, fwd]
    have hcomp : (shift2D (0, 1)).toAlgHom.comp linEquiv.toAlgHom =
        linEquiv.toAlgHom.comp (shift2D v).toAlgHom := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · rw [AlgHom.comp_apply, AlgHom.comp_apply, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
        have h1 : linEquiv.toAlgHom (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.C v.1 * MvPolynomial.X 1 + MvPolynomial.C u₂ * MvPolynomial.X 0 := by
          dsimp only [linEquiv, fwd]; rw [AlgEquiv.coe_toAlgHom, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]; rfl
        have h2 : (shift2D v).toAlgHom (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0 + MvPolynomial.C v.1 := by
          dsimp only [shift2D]; rw [AlgEquiv.coe_toAlgHom, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]; rfl
        rw [h1, h2]
        simp only [AlgEquiv.coe_toAlgHom, map_add, map_mul, hshC, hlinC]
        have hs0 : shift2D (0, 1) (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0 := by
          dsimp only [shift2D]; rw [AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]; simp
        have hs1 : shift2D (0, 1) (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 + 1 := by
          dsimp only [shift2D]; rw [AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]; simp
        have hl0 : linEquiv (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.C v.1 * MvPolynomial.X 1 + MvPolynomial.C u₂ * MvPolynomial.X 0 := h1
        rw [hs0, hs1, hl0]; ring
      · rw [AlgHom.comp_apply, AlgHom.comp_apply, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        have h1 : linEquiv.toAlgHom (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.C v.2 * MvPolynomial.X 1 - MvPolynomial.C u₁ * MvPolynomial.X 0 := by
          dsimp only [linEquiv, fwd]; rw [AlgEquiv.coe_toAlgHom, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]; rfl
        have h2 : (shift2D v).toAlgHom (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 + MvPolynomial.C v.2 := by
          dsimp only [shift2D]; rw [AlgEquiv.coe_toAlgHom, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]; rfl
        rw [h1, h2]
        simp only [AlgEquiv.coe_toAlgHom, map_add, map_sub, map_mul, hshC, hlinC]
        have hs0 : shift2D (0, 1) (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.X 0 := by
          dsimp only [shift2D]; rw [AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]; simp
        have hs1 : shift2D (0, 1) (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.X 1 + 1 := by
          dsimp only [shift2D]; rw [AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]; simp
        have hl1 : linEquiv (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.C v.2 * MvPolynomial.X 1 - MvPolynomial.C u₁ * MvPolynomial.X 0 := h1
        rw [hs0, hs1, hl1]; ring
    exact AlgHom.congr_fun hcomp F
  rcases hass with ⟨unit0, hunit0⟩
  rcases isUnit_mvPoly_eq_C (u := unit0) with ⟨c, hc, hunit0_eq⟩
  rw [hunit0_eq] at hunit0
  have hG_c : shift2D (0, 1) G * MvPolynomial.C c = G := by
    rw [hshift_comm]
    have h1 := congrArg linEquiv hunit0
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq] at h1
    exact h1
  let toZ : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]
  let fromZ : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
  have hfromZ_toZ : ∀ P : MvPolynomial (Fin 2) ℚ, fromZ (toZ P) = P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [fromZ, toZ]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      fin_cases i <;> simp [fromZ, toZ]
  have htoZ_shift : ∀ P : MvPolynomial (Fin 2) ℚ,
      toZ (shift2D (0, 1) P) = (toZ P).comp (Polynomial.X + 1) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [toZ, shift2D]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, Polynomial.add_comp, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, Polynomial.mul_comp, hp]
      fin_cases i <;> simp [toZ, shift2D]
  have hZ_eq : (toZ G).comp (Polynomial.X + 1) * Polynomial.C (Polynomial.C c) = toZ G := by
    have h1 := congrArg toZ hG_c
    rw [map_mul, htoZ_shift] at h1
    simpa [toZ] using h1
  have htoZ_ne : toZ G ≠ 0 := fun h0 => hG_irred.ne_zero (by rw [← hfromZ_toZ G, h0, map_zero])
  have hc_one : c = 1 := by
    set Q := toZ G
    set n := Q.natDegree
    have hX1_eq : (Polynomial.X + (1 : Polynomial (Polynomial ℚ))) = Polynomial.X + Polynomial.C 1 := by simp
    have hcomp_lc : (Q.comp (Polynomial.X + 1)).coeff n = Q.leadingCoeff := by
      have h1 : (Q.comp (Polynomial.X + 1)).natDegree = n := by
        rw [hX1_eq, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
      have h2 : (Q.comp (Polynomial.X + 1)).leadingCoeff = Q.leadingCoeff := by
        rw [hX1_eq, Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega),
            Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
      rw [← h1]; exact h2
    have hcn := congrArg (fun p => p.coeff n) hZ_eq
    rw [Polynomial.coeff_mul_C, hcomp_lc] at hcn
    have hlc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr htoZ_ne
    have hsub : Q.leadingCoeff * (Polynomial.C c - 1) = 0 := by
      rw [mul_sub, mul_one, hcn]
      exact sub_self Q.leadingCoeff
    have hC1 : Polynomial.C c = (1 : Polynomial ℚ) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hlc_ne)
    exact Polynomial.C_injective (by simpa using hC1)
  rw [hc_one, map_one, map_one, mul_one] at hZ_eq
  have hQ_deg0 : (toZ G).natDegree = 0 := by
    by_contra hne0
    set Q := toZ G
    have heval_nat : ∀ k : ℕ, Q.eval (k : Polynomial ℚ) = Q.eval 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := congrArg (fun p => p.eval (k : Polynomial ℚ)) hZ_eq
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h1
        simpa [Nat.cast_succ] using h1.trans ih
    let R := Q - Polynomial.C (Q.eval 0)
    have hR0 : R = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinj : Function.Injective (fun k : ℕ => (k : Polynomial ℚ)) := Nat.cast_injective
      refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
      rintro _ ⟨k, rfl⟩
      simp [R, Polynomial.IsRoot.def, heval_nat k]
    have hQ_C : Q = Polynomial.C (Q.eval 0) := sub_eq_zero.mp hR0
    have hd0 : Q.natDegree = 0 := by rw [hQ_C, Polynomial.natDegree_C]
    exact hne0 hd0
  set g : Polynomial ℚ := (toZ G).coeff 0
  have htoZ_eq : toZ G = Polynomial.C g := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg0
  have hG_eq : G = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) g := by
    have h1 := hfromZ_toZ G
    rw [htoZ_eq] at h1
    rw [← h1]
    simp [fromZ, Polynomial.aeval_def, Polynomial.eval₂RingHom]
  have hg_deg : 2 ≤ g.natDegree := by
    have hG_deg : 2 ≤ G.totalDegree := by
      have hle : F.totalDegree ≤ G.totalDegree := by
        have hF_eq : F = linEquiv.symm G := (linEquiv.symm_apply_apply F).symm
        rw [hF_eq]
        have hP : linEquiv.symm G = ∑ d ∈ G.support,
            MvPolynomial.C (G.coeff d) *
            (MvPolynomial.C v.2 * MvPolynomial.X 0 - MvPolynomial.C v.1 * MvPolynomial.X 1) ^ (d 0) *
            (MvPolynomial.C u₁ * MvPolynomial.X 0 + MvPolynomial.C u₂ * MvPolynomial.X 1) ^ (d 1) := by
          conv_lhs => rw [G.as_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
            MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
            Fin.prod_univ_two, map_mul, map_pow, map_pow]
          simp [linEquiv, bwd, mul_assoc]
        rw [hP]
        refine totalDegree_finset_sum_le _ _ _ fun d hd => ?_
        have hl1 : (MvPolynomial.C v.2 * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C v.1 * MvPolynomial.X 1).totalDegree ≤ 1 :=
          le_trans (MvPolynomial.totalDegree_sub _ _) (max_le
            (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp))
            (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)))
        have hl2 : (MvPolynomial.C u₁ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C u₂ * MvPolynomial.X 1).totalDegree ≤ 1 :=
          le_trans (MvPolynomial.totalDegree_add _ _) (max_le
            (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp))
            (le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)))
        have hp1 : ((MvPolynomial.C v.2 * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C v.1 * MvPolynomial.X 1) ^ (d 0)).totalDegree ≤ d 0 := by
          simpa using le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left (d 0) hl1)
        have hp2 : ((MvPolynomial.C u₁ * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C u₂ * MvPolynomial.X 1) ^ (d 1)).totalDegree ≤ d 1 := by
          simpa using le_trans (MvPolynomial.totalDegree_pow _ _) (Nat.mul_le_mul_left (d 1) hl2)
        have hmul1 : (MvPolynomial.C (G.coeff d) * (MvPolynomial.C v.2 * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C v.1 * MvPolynomial.X 1) ^ (d 0)).totalDegree ≤ d 0 := by
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]; exact hp1
        have hm := le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hmul1 hp2)
        have hsup : d.sum (fun _ e => e) ≤ G.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hd
        have hsum : d.sum (fun _ e => e) = d 0 + d 1 := by simp [Finsupp.sum_fintype, Fin.sum_univ_two]
        omega
      omega
    have hG_deg_le : G.totalDegree ≤ g.natDegree := by
      conv_lhs => rw [hG_eq, Polynomial.as_sum_range_C_mul_X_pow g, map_sum]
      refine totalDegree_finset_sum_le _ _ _ fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [map_mul, Polynomial.aeval_C, algebraMap_eq, map_pow, Polynomial.aeval_X]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      rw [MvPolynomial.totalDegree_X_pow]; omega
    omega
  have hg_irred : Irreducible g := by
    let proj : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]
    have hproj : ∀ p : Polynomial ℚ, proj (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p) = p := by
      intro p; induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | monomial n r => simp [proj, Polynomial.aeval_monomial, Polynomial.C_mul_X_pow_eq_monomial]
    constructor
    · intro hu
      exact hG_irred.not_isUnit (by rw [hG_eq]; exact hu.map (Polynomial.aeval (MvPolynomial.X (0 : Fin 2))).toMonoidHom)
    · intro a b hab
      have hG_ab : G = Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) a *
          Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) b := by
        rw [hG_eq, hab, map_mul]
      rcases hG_irred.isUnit_or_isUnit hG_ab with ha | hb
      · left; rw [← hproj a]; exact ha.map proj.toMonoidHom
      · right; rw [← hproj b]; exact hb.map proj.toMonoidHom
  intro pt hpt0
  have heval_eq : eval2Q pt F = g.eval (v.2 * pt.1 - v.1 * pt.2) := by
    have hF_eq : F = linEquiv.symm G := (linEquiv.symm_apply_apply F).symm
    rw [hF_eq, hG_eq]
    have hcomp : ∀ p : Polynomial ℚ,
        eval2Q pt (linEquiv.symm (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p)) =
        p.eval (v.2 * pt.1 - v.1 * pt.2) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp only [eval2Q, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
      | monomial n r =>
        simp [eval2Q, linEquiv, bwd, Polynomial.aeval_monomial, Polynomial.eval_monomial]
    exact hcomp g
  rw [heval_eq] at hpt0
  have hdvd : Polynomial.X - Polynomial.C (v.2 * pt.1 - v.1 * pt.2) ∣ g :=
    Polynomial.dvd_iff_isRoot.mpr hpt0
  rcases hdvd with ⟨q, hq⟩
  rcases hg_irred.isUnit_or_isUnit hq with h1 | h2
  · have hd0 : (Polynomial.X - Polynomial.C (v.2 * pt.1 - v.1 * pt.2)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit h1
    rw [Polynomial.natDegree_X_sub_C] at hd0; omega
  · have hq0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h2
    have hlin_ne : Polynomial.X - Polynomial.C (v.2 * pt.1 - v.1 * pt.2) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hq_ne : q ≠ 0 := h2.ne_zero
    have hg_d := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul hlin_ne hq_ne, Polynomial.natDegree_X_sub_C, hq0] at hg_d
    omega

/-! ## Section 3: 1차원/2차원 소수부 상하계 및 비공명 직선 교점 상계 -/

/-- 보조: 실수 구간 `[a, b]` (`a ≤ b`)에 포함되는 정수의 개수는 `b - a + 1` 이하이다. -/
private lemma int_card_Icc_real_le {a b : ℝ} (hab : a ≤ b) (S : Finset ℤ)
    (hS : ∀ t ∈ S, a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b) :
    (S.card : ℝ) ≤ b - a + 1 := by
  set lo : ℤ := ⌈a⌉
  set hi : ℤ := ⌊b⌋
  have hsub : S ⊆ Finset.Icc lo hi := by
    intro t ht
    rcases hS t ht with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩
  by_cases hle : lo ≤ hi
  · have hc : S.card ≤ (hi + 1 - lo).toNat := by
      have h1 := Finset.card_le_card hsub
      rwa [Int.card_Icc] at h1
    have hcr : (S.card : ℝ) ≤ (hi : ℝ) - (lo : ℝ) + 1 := by
      have h1 : (S.card : ℝ) ≤ ((hi + 1 - lo).toNat : ℝ) := by exact_mod_cast hc
      have h2 : ((hi + 1 - lo).toNat : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ hi + 1 - lo)
      rw [h2] at h1; push_cast at h1; linarith only [h1]
    have hlo : a ≤ (lo : ℝ) := Int.le_ceil a
    have hhi : (hi : ℝ) ≤ b := Int.floor_le b
    linarith only [hcr, hlo, hhi]
  · have hempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      have hmem := Finset.mem_Icc.mp (hsub ht)
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    linarith only [hab]

/-- **정리 57.4a (`card_filtered_frac_le` — 1차원 이동 소수부 상계)**:
`0 < |ω|`, `0 < δ < 1`일 때, `t ∈ range T` 중 `Int.fract (θ₀ + ω * t) ≤ δ`인 `t`의 개수는
`δ * T + |ω| * T + 2 * δ / |ω| + 2` 이하이다! -/
theorem card_filtered_frac_le {θ₀ ω δ : ℝ} (hω_ne : ω ≠ 0) (hδ_pos : 0 < δ) (T : ℕ) :
    (((Finset.range T).filter (fun t : ℕ => Int.fract (θ₀ + ω * (t : ℝ)) ≤ δ)).card : ℝ) ≤
      δ * (T : ℝ) + |ω| * (T : ℝ) + 2 * δ / |ω| + 2 := by
  by_cases hT0 : T = 0
  · subst hT0; simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero,
      zero_add]
    have : 0 < |ω| := abs_pos.mpr hω_ne
    positivity
  -- 먼저 `ω > 0`인 경우를 증명하고, `ω < 0`은 `t ↦ T - 1 - t` 대칭으로 환원!
  suffices hpos : ∀ (θ : ℝ) (η : ℝ), 0 < η →
      (((Finset.range T).filter (fun t : ℕ => Int.fract (θ + η * (t : ℝ)) ≤ δ)).card : ℝ) ≤
        δ * (T : ℝ) + η * (T : ℝ) + 2 * δ / η + 2 by
    rcases lt_or_gt_of_ne hω_ne with hneg | hgt
    · have hη : 0 < -ω := neg_pos.mpr hneg
      have habs : |ω| = -ω := abs_of_neg hneg
      rw [habs]
      let S₁ := (Finset.range T).filter (fun t : ℕ => Int.fract (θ₀ + ω * (t : ℝ)) ≤ δ)
      let S₂ := (Finset.range T).filter (fun t : ℕ => Int.fract ((θ₀ + ω * ((T - 1 : ℕ) : ℝ)) + (-ω) * (t : ℝ)) ≤ δ)
      have hcard_eq : S₁.card = S₂.card := by
        refine Finset.card_bij (fun t _ => T - 1 - t) ?_ ?_ ?_
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htr, htf⟩
          have htT : t < T := Finset.mem_range.mp htr
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have harg : (θ₀ + ω * ((T - 1 : ℕ) : ℝ)) + (-ω) * ((T - 1 - t : ℕ) : ℝ) = θ₀ + ω * (t : ℝ) := by
            rw [Nat.cast_sub (by omega : t ≤ T - 1)]; ring
          rw [harg]; exact htf
        · intro t₁ ht₁ t₂ ht₂ hEq
          have h1 : t₁ < T := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
          have h2 : t₂ < T := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
          omega
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hsr, hsf⟩
          have hsT : s < T := Finset.mem_range.mp hsr
          refine ⟨T - 1 - s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
          have harg : θ₀ + ω * ((T - 1 - s : ℕ) : ℝ) = (θ₀ + ω * ((T - 1 : ℕ) : ℝ)) + (-ω) * (s : ℝ) := by
            rw [Nat.cast_sub (by omega : s ≤ T - 1)]; ring
          rw [harg]; exact hsf
      rw [hcard_eq]
      exact hpos (θ₀ + ω * ((T - 1 : ℕ) : ℝ)) (-ω) hη
    · rw [abs_of_pos hgt]; exact hpos θ₀ ω hgt
  intro θ η hη
  set n₀ : ℤ := ⌊θ⌋
  set n₁ : ℤ := ⌊θ + η * (T : ℝ)⌋
  have hn0_le_n1 : n₀ ≤ n₁ := Int.floor_mono (by linarith [mul_nonneg hη.le (Nat.cast_nonneg T)])
  let S := (Finset.range T).filter (fun t : ℕ => Int.fract (θ + η * (t : ℝ)) ≤ δ)
  let bucket (k : ℤ) : Finset ℕ := S.filter (fun t => ⌊θ + η * (t : ℝ)⌋ = k)
  have hcover : S ⊆ (Finset.Icc n₀ n₁).biUnion bucket := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htr, _⟩
    have htT : t < T := Finset.mem_range.mp htr
    refine Finset.mem_biUnion.mpr ⟨⌊θ + η * (t : ℝ)⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
    · exact Int.floor_mono (by linarith [mul_nonneg hη.le (Nat.cast_nonneg t)])
    · exact Int.floor_mono (by nlinarith [show (t : ℝ) ≤ (T : ℝ) by exact_mod_cast htT.le])
  have hcard_le_sum : S.card ≤ ∑ k ∈ Finset.Icc n₀ n₁, (bucket k).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hbuck_le : ∀ k ∈ Finset.Icc n₀ n₁, ((bucket k).card : ℝ) ≤ δ / η + 1 := fun k _ => by
    let Bz : Finset ℤ := (bucket k).image (Nat.cast : ℕ → ℤ)
    have hcard_z : (bucket k).card = Bz.card := (Finset.card_image_of_injective _ Nat.cast_injective).symm
    rw [hcard_z]
    have hbounds : ∀ z ∈ Bz, ((k : ℝ) - θ) / η ≤ (z : ℝ) ∧ (z : ℝ) ≤ ((k : ℝ) + δ - θ) / η := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
      rcases Finset.mem_filter.mp ht with ⟨htS, hfl⟩
      have hfr : Int.fract (θ + η * (t : ℝ)) ≤ δ := (Finset.mem_filter.mp htS).2
      rw [Int.fract, hfl] at hfr
      have hlow : (k : ℝ) ≤ θ + η * (t : ℝ) := by rw [← hfl]; exact Int.floor_le _
      rw [div_le_iff₀ hη, le_div_iff₀ hη]
      constructor <;> simp only [Int.cast_natCast] <;> linarith
    have hab : ((k : ℝ) - θ) / η ≤ ((k : ℝ) + δ - θ) / η := by
      rw [div_le_div_iff_of_pos_right hη]; linarith
    have h1 := int_card_Icc_real_le hab Bz hbounds
    have hdiff : ((k : ℝ) + δ - θ) / η - ((k : ℝ) - θ) / η = δ / η := by field_simp [hη.ne']; ring
    linarith only [h1, hdiff]
  have hIcc_card : ((Finset.Icc n₀ n₁).card : ℝ) ≤ η * (T : ℝ) + 2 := by
    have h1 : (Finset.Icc n₀ n₁).card = (n₁ + 1 - n₀).toNat := Int.card_Icc n₀ n₁
    have h2 : (((n₁ + 1 - n₀).toNat : ℕ) : ℝ) = (n₁ : ℝ) - (n₀ : ℝ) + 1 := by
      have := Int.toNat_of_nonneg (by omega : 0 ≤ n₁ + 1 - n₀)
      have hcast : (((n₁ + 1 - n₀).toNat : ℕ) : ℝ) = ((n₁ + 1 - n₀ : ℤ) : ℝ) := by exact_mod_cast this
      rw [hcast]; push_cast; ring
    have hn1_le : (n₁ : ℝ) ≤ θ + η * (T : ℝ) := Int.floor_le _
    have hn0_gt : θ - 1 < (n₀ : ℝ) := Int.sub_one_lt_floor θ
    rw [h1, h2]; linarith only [hn1_le, hn0_gt]
  have hsum_r : (S.card : ℝ) ≤ ((Finset.Icc n₀ n₁).card : ℝ) * (δ / η + 1) := by
    have h1 : (S.card : ℝ) ≤ ∑ k ∈ Finset.Icc n₀ n₁, ((bucket k).card : ℝ) := by
      exact_mod_cast hcard_le_sum
    have h2 : ∑ k ∈ Finset.Icc n₀ n₁, ((bucket k).card : ℝ) ≤
        ∑ _k ∈ Finset.Icc n₀ n₁, (δ / η + 1) := Finset.sum_le_sum hbuck_le
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    exact le_trans h1 h2
  have hprod_le : ((Finset.Icc n₀ n₁).card : ℝ) * (δ / η + 1) ≤ (η * (T : ℝ) + 2) * (δ / η + 1) :=
    mul_le_mul_of_nonneg_right hIcc_card (by positivity)
  have hexpand : (η * (T : ℝ) + 2) * (δ / η + 1) = δ * (T : ℝ) + η * (T : ℝ) + 2 * δ / η + 2 := by
    field_simp [hη.ne']; ring
  linarith only [hsum_r, hprod_le, hexpand]

/-- **정리 57.4b (`card_filtered_frac_shifted_ge` — 1차원 이동 소수부 하계)**:
`0 < ξ`, `0 ≤ a < b ≤ 1`, `ξ < b - a`일 때, `j ∈ range L` 중
`a ≤ Int.fract (θ₀ + ξ * j) ∧ Int.fract (θ₀ + ξ * j) < b`인 `j`의 개수는
`(b - a - ξ) * L - 2 / ξ` 이상이다! -/
theorem card_filtered_frac_shifted_ge {θ₀ ξ a b : ℝ} (hξ : 0 < ξ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hξ_lt : ξ < b - a) (L : ℕ) :
    (b - a - ξ) * (L : ℝ) - 2 / ξ ≤
      (((Finset.range L).filter (fun j : ℕ =>
        a ≤ Int.fract (θ₀ + ξ * (j : ℝ)) ∧ Int.fract (θ₀ + ξ * (j : ℝ)) < b)).card : ℝ) := by
  by_cases hL0 : L = 0
  · subst hL0; simp only [Nat.cast_zero, mul_zero, zero_sub, Finset.range_zero, Finset.filter_empty,
      Finset.card_empty]
    have : 0 < 2 / ξ := by positivity
    linarith only [this]
  set k₀ : ℤ := ⌈θ₀⌉
  set k₁ : ℤ := ⌊θ₀ + ξ * (L : ℝ)⌋
  let S := (Finset.range L).filter (fun j : ℕ =>
    a ≤ Int.fract (θ₀ + ξ * (j : ℝ)) ∧ Int.fract (θ₀ + ξ * (j : ℝ)) < b)
  by_cases hk : k₀ < k₁
  · let A (k : ℤ) : Finset ℕ := (Finset.range L).filter (fun j : ℕ =>
      ((k : ℝ) + a - θ₀) / ξ ≤ (j : ℝ) ∧ (j : ℝ) < ((k : ℝ) + b - θ₀) / ξ)
    have hdisj : (Finset.Ico k₀ k₁ : Set ℤ).PairwiseDisjoint A := by
      intro x hx y hy hxy
      rw [Finset.coe_Ico, Set.mem_Ico] at hx hy
      change Disjoint (A x) (A y)
      rw [Finset.disjoint_left]
      intro j hjx hjy
      rcases (Finset.mem_filter.mp hjx).2 with ⟨hx1, hx2⟩
      rcases (Finset.mem_filter.mp hjy).2 with ⟨hy1, hy2⟩
      rw [div_le_iff₀ hξ] at hx1 hy1
      rw [lt_div_iff₀ hξ] at hx2 hy2
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hstep : (x : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hlt
        linarith only [hx2, hy1, hstep, ha, hb]
      · have hstep : (y : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hgt
        linarith only [hy2, hx1, hstep, ha, hb]
    have hsub : (Finset.Ico k₀ k₁).biUnion A ⊆ S := by
      intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨k, _, hjA⟩
      rcases Finset.mem_filter.mp hjA with ⟨hjL, h1, h2⟩
      rw [div_le_iff₀ hξ] at h1
      rw [lt_div_iff₀ hξ] at h2
      have hfl : ⌊θ₀ + ξ * (j : ℝ)⌋ = k := by
        rw [Int.floor_eq_iff]; constructor <;> linarith only [h1, h2, ha, hb]
      refine Finset.mem_filter.mpr ⟨hjL, ?_, ?_⟩
      · rw [Int.fract, hfl]; linarith only [h1]
      · rw [Int.fract, hfl]; linarith only [h2]
    have hsum_le : ∑ k ∈ Finset.Ico k₀ k₁, ((A k).card : ℝ) ≤ (S.card : ℝ) := by
      have hnat : ∑ k ∈ Finset.Ico k₀ k₁, (A k).card ≤ S.card := by
        rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub
      exact_mod_cast hnat
    have hAk_ge : ∀ k ∈ Finset.Ico k₀ k₁, (b - a) / ξ - 1 ≤ ((A k).card : ℝ) := fun k hkIco => by
      rcases Finset.mem_Ico.mp hkIco with ⟨hk_lo, hk_hi⟩
      have ha_nn : 0 ≤ ((k : ℝ) + a - θ₀) / ξ := by
        refine div_nonneg ?_ hξ.le
        have h1 : θ₀ ≤ (k₀ : ℝ) := Int.le_ceil θ₀
        have h2 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
        linarith only [h1, h2, ha]
      have hab_le : ((k : ℝ) + a - θ₀) / ξ ≤ ((k : ℝ) + b - θ₀) / ξ := by
        rw [div_le_div_iff_of_pos_right hξ]; linarith only [hab]
      have hb_le_L : ((k : ℝ) + b - θ₀) / ξ ≤ (L : ℝ) := by
        rw [div_le_iff₀ hξ]
        have h1 : (k : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hk_hi
        have h2 : (k₁ : ℝ) ≤ θ₀ + ξ * (L : ℝ) := Int.floor_le _
        linarith only [h1, h2, hb]
      set lo : ℕ := ⌈((k : ℝ) + a - θ₀) / ξ⌉₊
      set hi : ℕ := ⌈((k : ℝ) + b - θ₀) / ξ⌉₊
      have hsub_Ico : Finset.Ico lo hi ⊆ A k := by
        intro j hj
        rcases Finset.mem_Ico.mp hj with ⟨hjlo, hjhi⟩
        have hhi_le : hi ≤ L := Nat.ceil_le.mpr hb_le_L
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hjhi hhi_le), ?_, ?_⟩
        · exact le_trans (Nat.le_ceil _) (by exact_mod_cast hjlo)
        · exact Nat.lt_ceil.mp hjhi
      have hcard_nat : hi - lo ≤ (A k).card := by
        simpa only [Nat.card_Ico] using Finset.card_le_card hsub_Ico
      have hlo_le_hi : lo ≤ hi := Nat.ceil_mono hab_le
      have hcard_r : (hi : ℝ) - (lo : ℝ) ≤ ((A k).card : ℝ) := by
        have h1 : ((hi - lo : ℕ) : ℝ) ≤ ((A k).card : ℝ) := by exact_mod_cast hcard_nat
        rwa [Nat.cast_sub hlo_le_hi] at h1
      have hhi_ge : ((k : ℝ) + b - θ₀) / ξ ≤ (hi : ℝ) := Nat.le_ceil _
      have hlo_lt : (lo : ℝ) < ((k : ℝ) + a - θ₀) / ξ + 1 := Nat.ceil_lt_add_one ha_nn
      have hdiff : ((k : ℝ) + b - θ₀) / ξ - ((k : ℝ) + a - θ₀) / ξ = (b - a) / ξ := by
        field_simp [hξ.ne']; ring
      linarith only [hcard_r, hhi_ge, hlo_lt, hdiff]
    have hIco_ge : ξ * (L : ℝ) - 2 ≤ ((Finset.Ico k₀ k₁).card : ℝ) := by
      have h1 : (Finset.Ico k₀ k₁).card = (k₁ - k₀).toNat := Int.card_Ico k₀ k₁
      have h2 : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - (k₀ : ℝ) := by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ k₁ - k₀)
        have hcast : (((k₁ - k₀).toNat : ℕ) : ℝ) = ((k₁ - k₀ : ℤ) : ℝ) := by exact_mod_cast this
        rw [hcast]; push_cast; ring
      have hk0_lt : (k₀ : ℝ) < θ₀ + 1 := Int.ceil_lt_add_one θ₀
      have hk1_gt : θ₀ + ξ * (L : ℝ) - 1 < (k₁ : ℝ) := Int.sub_one_lt_floor _
      rw [h1, h2]; linarith only [hk0_lt, hk1_gt]
    have hsum_ge : ((Finset.Ico k₀ k₁).card : ℝ) * ((b - a) / ξ - 1) ≤ (S.card : ℝ) := by
      have h1 : ∑ _k ∈ Finset.Ico k₀ k₁, ((b - a) / ξ - 1) ≤ ∑ k ∈ Finset.Ico k₀ k₁, ((A k).card : ℝ) :=
        Finset.sum_le_sum hAk_ge
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact le_trans h1 hsum_le
    have hpos_fac : 0 < (b - a) / ξ - 1 := by
      rw [sub_pos, one_lt_div hξ]; exact hξ_lt
    have hmul : (ξ * (L : ℝ) - 2) * ((b - a) / ξ - 1) ≤ ((Finset.Ico k₀ k₁).card : ℝ) * ((b - a) / ξ - 1) :=
      mul_le_mul_of_nonneg_right hIco_ge hpos_fac.le
    have halg : (ξ * (L : ℝ) - 2) * ((b - a) / ξ - 1) = (b - a - ξ) * (L : ℝ) - 2 * (b - a) / ξ + 2 := by
      field_simp [hξ.ne']; ring
    have hba_le : 2 * (b - a) / ξ ≤ 2 / ξ := by
      rw [div_le_div_iff_of_pos_right hξ]; linarith only [ha, hb]
    linarith only [hsum_ge, hmul, halg, hba_le]
  · push Not at hk
    have hk0_lt : (k₀ : ℝ) < θ₀ + 1 := Int.ceil_lt_add_one θ₀
    have hk1_gt : θ₀ + ξ * (L : ℝ) - 1 < (k₁ : ℝ) := Int.sub_one_lt_floor _
    have hk_le : (k₁ : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk
    have hξL_le : ξ * (L : ℝ) ≤ 2 := by linarith only [hk0_lt, hk1_gt, hk_le]
    have hL_le : (L : ℝ) ≤ 2 / ξ := (le_div_iff₀ hξ).mpr (by linarith only [hξL_le])
    have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have h1 : (b - a - ξ) * (L : ℝ) ≤ 1 * (2 / ξ) :=
      mul_le_mul (by linarith only [ha, hb, hξ]) hL_le (Nat.cast_nonneg L) (by norm_num)
    linarith only [h1, hnn]

/-- **정리 57.4c (`card_line_inter_sheared_le` — 비공명 직선과 2차원 필터 집합의 교점 상계)**:
차수 1 다항식 `F : MvPolynomial (Fin 2) ℚ`가 `S = {(j₁, j₂) ∈ simplex2D (L + 1) | fract (ξ₁ j₁ + ξ₂ j₂) ≤ δ}`에서
갖는 영점 개수는, 모든 비영 정수 `(p, q)` (`max |p| |q| ≤ 1/δ`)에 대해
`ω_min ≤ |q * ξ₁ - p * ξ₂| ≤ ω_max`이면 최대 `δ * (L + 1) + ω_max * (L + 1) + 2 * δ / ω_min + 3`개다! -/
theorem card_line_inter_sheared_le {L : ℕ} {ξ₁ ξ₂ δ ω_min ω_max : ℝ}
    (hδ_pos : 0 < δ) (hω_min : 0 < ω_min) (hω_max : 0 ≤ ω_max)
    (hnonres : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → (max (|p| : ℝ) (|q| : ℝ) ≤ 1 / δ) →
      ω_min ≤ |(q : ℝ) * ξ₁ - (p : ℝ) * ξ₂| ∧ |(q : ℝ) * ξ₁ - (p : ℝ) * ξ₂| ≤ ω_max)
    {F : MvPolynomial (Fin 2) ℚ} (hF_deg : F.totalDegree = 1) :
    let S := (simplex2D (L + 1)).filter (fun pt => Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) ≤ δ)
    (((S.filter (fun pt => eval2Q (pt.1, pt.2) F = 0)).card : ℝ)) ≤
      δ * ((L : ℝ) + 1) + ω_max * ((L : ℝ) + 1) + 2 * δ / ω_min + 3 := by
  intro S
  set Z := S.filter (fun pt => eval2Q (pt.1, pt.2) F = 0)
  by_cases hZ_small : Z.card ≤ 1
  · have h1 : (Z.card : ℝ) ≤ 1 := by exact_mod_cast hZ_small
    have h2 : 0 ≤ δ * ((L : ℝ) + 1) + ω_max * ((L : ℝ) + 1) + 2 * δ / ω_min := by positivity
    linarith only [h1, h2]
  -- `Z.card ≥ 2`: `F`는 차수 1이므로 `F = a * X 0 + b * X 1 + c` (`(a, b) ≠ (0, 0)`).
  have hF_form : ∃ a b c : ℚ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ x y : ℚ, eval2Q (x, y) F = a * x + b * y + c := by
    let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
    refine ⟨F.coeff e0, F.coeff e1, F.coeff 0, ?_, ?_⟩
    · by_contra hboth
      push Not at hboth
      have hdeg0 : F.totalDegree = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro d hd
        have hd_le1 : d 0 + d 1 ≤ 1 := by
          have h1 : d.sum (fun _ e => e) ≤ F.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hd
          have h2 : d.sum (fun _ e => e) = d 0 + d 1 := by simp [Finsupp.sum_fintype, Fin.sum_univ_two]
          omega
        have hnz : F.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have h00 : d 0 = 0 ∧ d 1 = 0 := by
          by_cases h0 : d 0 = 1
          · exfalso
            have hd_eq : d = e0 := by
              ext i; fin_cases i <;> simp [e0] <;> omega
            exact hnz (hd_eq ▸ hboth.1)
          · by_cases h1 : d 1 = 1
            · exfalso
              have hd_eq : d = e1 := by
                ext i; fin_cases i <;> simp [e1] <;> omega
              exact hnz (hd_eq ▸ hboth.2)
            · omega
        simp [Finsupp.sum_fintype, Fin.sum_univ_two, h00.1, h00.2]
      omega
    · intro x y
      have hsum : F = MvPolynomial.C (F.coeff 0) + MvPolynomial.C (F.coeff e0) * MvPolynomial.X 0 +
          MvPolynomial.C (F.coeff e1) * MvPolynomial.X 1 := by
        apply MvPolynomial.ext; intro d
        by_cases hd_le : d 0 + d 1 ≤ 1
        · by_cases h0 : d 0 = 1
          · have hd_eq : d = e0 := by ext i; fin_cases i <;> simp [e0] <;> omega
            subst hd_eq
            simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
              MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
            have h1 : (0 : Fin 2 →₀ ℕ) ≠ e0 := by intro h; have := congrArg (fun f => f 0) h; simp [e0] at this
            have h2 : (Finsupp.single (1 : Fin 2) 1) ≠ e0 := by intro h; have := congrArg (fun f => f 0) h; simp [e0] at this
            have h3 : (Finsupp.single (0 : Fin 2) 1) = e0 := rfl
            simp [h1, h2, h3]
          · by_cases h1 : d 1 = 1
            · have hd_eq : d = e1 := by ext i; fin_cases i <;> simp [e1] <;> omega
              subst hd_eq
              simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
                MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
              have h0' : (0 : Fin 2 →₀ ℕ) ≠ e1 := by intro h; have := congrArg (fun f => f 1) h; simp [e1] at this
              have h2' : (Finsupp.single (0 : Fin 2) 1) ≠ e1 := by intro h; have := congrArg (fun f => f 1) h; simp [e1] at this
              have h3' : (Finsupp.single (1 : Fin 2) 1) = e1 := rfl
              simp [h0', h2', h3']
            · have hd_eq : d = 0 := by ext i; fin_cases i <;> simp <;> omega
              subst hd_eq
              simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
                MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
              have h1' : (Finsupp.single (0 : Fin 2) 1) ≠ (0 : Fin 2 →₀ ℕ) := by
                intro h; have := congrArg (fun f => f 0) h; simp at this
              have h2' : (Finsupp.single (1 : Fin 2) 1) ≠ (0 : Fin 2 →₀ ℕ) := by
                intro h; have := congrArg (fun f => f 1) h; simp at this
              simp [h1', h2']
        · have hF0 : F.coeff d = 0 := by
            by_contra hnz
            have hmem : d ∈ F.support := MvPolynomial.mem_support_iff.mpr hnz
            have h1 : d.sum (fun _ e => e) ≤ F.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hmem
            have h2 : d.sum (fun _ e => e) = d 0 + d 1 := by simp [Finsupp.sum_fintype, Fin.sum_univ_two]
            omega
          have h0' : (0 : Fin 2 →₀ ℕ) ≠ d := by intro h; subst h; simp at hd_le
          have h1' : (Finsupp.single (0 : Fin 2) 1) ≠ d := by intro h; subst h; simp at hd_le
          have h2' : (Finsupp.single (1 : Fin 2) 1) ≠ d := by intro h; subst h; simp at hd_le
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
            MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, h0', h1', h2', ↓reduceIte, mul_zero, add_zero, hF0]
      conv_lhs => rw [eval2Q, hsum]
      simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
  rcases hF_form with ⟨a, b, c, hab, hevalF⟩
  -- `Z.card ≥ 2`이므로 서로 다른 두 점 `u, v ∈ Z`를 뽑아 원시 정수 방향벡터 `(q, -p)`를 구성!
  obtain ⟨u, huZ, v, hvZ, huv_ne⟩ : ∃ u ∈ Z, ∃ v ∈ Z, u ≠ v := Finset.one_lt_card.mp (by omega)
  set dx : ℤ := (v.1 : ℤ) - (u.1 : ℤ)
  set dy : ℤ := (v.2 : ℤ) - (u.2 : ℤ)
  have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra h0; push Not at h0
    apply huv_ne; exact Prod.ext (by omega) (by omega)
  set g : ℕ := Int.gcd dx dy
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr hd_ne
  set q : ℤ := dx / (g : ℤ)
  set p : ℤ := -(dy / (g : ℤ))
  have hdx_eq : dx = (g : ℤ) * q := (Int.mul_ediv_cancel' (Int.gcd_dvd_left dx dy)).symm
  have hdy_eq : dy = -((g : ℤ) * p) := by
    have := (Int.mul_ediv_cancel' (Int.gcd_dvd_right dx dy)).symm
    dsimp only [p]; linarith
  have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra h0; push Not at h0
    rcases hd_ne with hx | hy
    · exact hx (by rw [hdx_eq, h0.2, mul_zero])
    · exact hy (by rw [hdy_eq, h0.1, mul_zero, neg_zero])
  have hpq_cop : Int.gcd q p = 1 := by
    have h1 : Int.gcd q (-p) = 1 := by
      have hdiv := Int.gcd_div (Int.gcd_dvd_left dx dy) (Int.gcd_dvd_right dx dy)
      have hneg : -p = dy / (g : ℤ) := by dsimp only [p]; ring
      rw [hneg]; simpa [g, Nat.div_self hg_pos] using hdiv
    simpa [Int.gcd_neg] using h1
  -- 모든 `w ∈ Z`는 `(w.1 - u.1, w.2 - u.2) = t * (q, -p)`인 유일한 정수 `t`를 가진다!
  have hparam : ∀ w ∈ Z, ∃ t : ℤ, (w.1 : ℤ) = (u.1 : ℤ) + q * t ∧ (w.2 : ℤ) = (u.2 : ℤ) - p * t := by
    intro w hwZ
    have hu0 : a * (u.1 : ℚ) + b * (u.2 : ℚ) + c = 0 := by
      rw [← hevalF]; exact (Finset.mem_filter.mp huZ).2
    have hv0 : a * (v.1 : ℚ) + b * (v.2 : ℚ) + c = 0 := by
      rw [← hevalF]; exact (Finset.mem_filter.mp hvZ).2
    have hw0 : a * (w.1 : ℚ) + b * (w.2 : ℚ) + c = 0 := by
      rw [← hevalF]; exact (Finset.mem_filter.mp hwZ).2
    -- `a * dx + b * dy = 0` 및 `a * (w.1 - u.1) + b * (w.2 - u.2) = 0` ⇒ `(w.1 - u.1) * dy = (w.2 - u.2) * dx`!
    have hcross_q : ((w.1 : ℚ) - (u.1 : ℚ)) * (dy : ℚ) = ((w.2 : ℚ) - (u.2 : ℚ)) * (dx : ℚ) := by
      have h1 : a * (dx : ℚ) + b * (dy : ℚ) = 0 := by
        dsimp only [dx, dy]; push_cast; linarith only [hu0, hv0]
      have h2 : a * ((w.1 : ℚ) - (u.1 : ℚ)) + b * ((w.2 : ℚ) - (u.2 : ℚ)) = 0 := by
        linarith only [hu0, hw0]
      rcases hab with ha | hb
      · have h3 : a * (((w.1 : ℚ) - (u.1 : ℚ)) * (dy : ℚ) - ((w.2 : ℚ) - (u.2 : ℚ)) * (dx : ℚ)) = 0 := by
          linear_combination (dy : ℚ) * h2 - ((w.2 : ℚ) - (u.2 : ℚ)) * h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left ha)
      · have h3 : b * (((w.1 : ℚ) - (u.1 : ℚ)) * (dy : ℚ) - ((w.2 : ℚ) - (u.2 : ℚ)) * (dx : ℚ)) = 0 := by
          linear_combination -((dx : ℚ)) * h2 + ((w.1 : ℚ) - (u.1 : ℚ)) * h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hb)
    have hcross_z : ((w.1 : ℤ) - (u.1 : ℤ)) * dy = ((w.2 : ℤ) - (u.2 : ℤ)) * dx := by
      exact_mod_cast hcross_q
    -- `g > 0`를 소거하면 `(w.1 - u.1) * (-p) = (w.2 - u.2) * q`!
    have hqp_z : ((w.1 : ℤ) - (u.1 : ℤ)) * (-p) = ((w.2 : ℤ) - (u.2 : ℤ)) * q := by
      have h1 : (g : ℤ) * (((w.1 : ℤ) - (u.1 : ℤ)) * (-p)) = (g : ℤ) * (((w.2 : ℤ) - (u.2 : ℤ)) * q) := by
        rw [hdx_eq, hdy_eq] at hcross_z; linarith
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') h1
    -- `gcd(q, p) = 1`이므로 `q ∣ (w.1 - u.1)` 및 `p ∣ (w.2 - u.2)`!
    have hcop_nat : q.natAbs.Coprime p.natAbs := by
      simpa [Nat.Coprime, Int.gcd] using hpq_cop
    by_cases hq0 : q ≠ 0
    · have hqdvd : q ∣ ((w.1 : ℤ) - (u.1 : ℤ)) := by
        have h1 : q ∣ ((w.1 : ℤ) - (u.1 : ℤ)) * (-p) := ⟨(w.2 : ℤ) - (u.2 : ℤ), by linarith⟩
        have h1_abs : q.natAbs ∣ ((w.1 : ℤ) - (u.1 : ℤ)).natAbs * p.natAbs := by
          have := Int.natAbs_dvd_natAbs.mpr h1
          rwa [Int.natAbs_mul, Int.natAbs_neg] at this
        have h2_abs : q.natAbs ∣ ((w.1 : ℤ) - (u.1 : ℤ)).natAbs := hcop_nat.dvd_of_dvd_mul_right h1_abs
        exact Int.natAbs_dvd_natAbs.mp h2_abs
      rcases hqdvd with ⟨t, ht⟩
      refine ⟨t, by linarith, ?_⟩
      have h2 : q * ((w.2 : ℤ) - (u.2 : ℤ)) = q * (-p * t) := by
        rw [ht] at hqp_z; linarith
      have h3 := mul_left_cancel₀ hq0 h2
      linarith
    · push Not at hq0
      have hp0 : p ≠ 0 := hpq_ne.resolve_right (not_not.mpr hq0)
      have h1 : (w.1 : ℤ) - (u.1 : ℤ) = 0 := by
        rw [hq0, mul_zero] at hqp_z
        exact (mul_eq_zero.mp hqp_z).resolve_right (neg_ne_zero.mpr hp0)
      have hp_abs : p.natAbs = 1 := by
        rw [hq0] at hcop_nat; simpa using hcop_nat
      have hpdvd : p ∣ ((u.2 : ℤ) - (w.2 : ℤ)) := by
        have : p.natAbs ∣ ((u.2 : ℤ) - (w.2 : ℤ)).natAbs := by rw [hp_abs]; exact one_dvd _
        exact Int.natAbs_dvd_natAbs.mp this
      rcases hpdvd with ⟨t, ht⟩
      exact ⟨t, by rw [hq0]; linarith, by linarith⟩
  -- 각 `w ∈ Z`에 대해 유일한 `t(w) : ℤ`를 추출하고 `t_min`, `t_max` 범위를 분석!
  choose tf htf_x htf_y using hparam
  let Tset : Finset ℤ := Z.attach.image (fun w => tf w.1 w.2)
  have hTset_card : Tset.card = Z.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro w₁ w₂ hEq
      dsimp only at hEq
      have hx1 := htf_x w₁.1 w₁.2; have hy1 := htf_y w₁.1 w₁.2
      have hx2 := htf_x w₂.1 w₂.2; have hy2 := htf_y w₂.1 w₂.2
      rw [hEq] at hx1 hy1
      exact Subtype.ext (Prod.ext (by omega) (by omega))
  have hTset_ne : Tset.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0; have := hTset_card; rw [h0, Finset.card_empty] at this; omega
  set t₀ : ℤ := Tset.min' hTset_ne
  set t₁ : ℤ := Tset.max' hTset_ne
  -- 모든 `t ∈ Tset`는 `0 ≤ t - t₀ ≤ L / max(|p|, |q|)`를 만족!
  have hspan_le : ((t₁ - t₀ : ℤ) : ℝ) * max (|p| : ℝ) (|q| : ℝ) ≤ (L : ℝ) := by
    rcases Finset.mem_image.mp (Finset.min'_mem Tset hTset_ne) with ⟨w₀, _, hw₀_t⟩
    rcases Finset.mem_image.mp (Finset.max'_mem Tset hTset_ne) with ⟨w₁, _, hw₁_t⟩
    have hw0_s : w₀.1.1 + w₀.1.2 < L + 1 := mem_simplex2D.mp (Finset.mem_filter.mp (Finset.mem_filter.mp w₀.2).1).1
    have hw1_s : w₁.1.1 + w₁.1.2 < L + 1 := mem_simplex2D.mp (Finset.mem_filter.mp (Finset.mem_filter.mp w₁.2).1).1
    have hdx_diff : (w₁.1.1 : ℤ) - (w₀.1.1 : ℤ) = q * (t₁ - t₀) := by
      have := htf_x w₀.1 w₀.2; have := htf_x w₁.1 w₁.2; rw [hw₀_t] at *; rw [hw₁_t] at *; linarith
    have hdy_diff : (w₀.1.2 : ℤ) - (w₁.1.2 : ℤ) = p * (t₁ - t₀) := by
      have := htf_y w₀.1 w₀.2; have := htf_y w₁.1 w₁.2; rw [hw₀_t] at *; rw [hw₁_t] at *; linarith
    have ht_nn : (0 : ℝ) ≤ ((t₁ - t₀ : ℤ) : ℝ) := by
      have : t₀ ≤ t₁ := Finset.min'_le Tset t₁ (Finset.max'_mem Tset hTset_ne)
      exact_mod_cast (by omega : 0 ≤ t₁ - t₀)
    have hbq : ((t₁ - t₀ : ℤ) : ℝ) * |(q : ℝ)| ≤ (L : ℝ) := by
      have h1 : |((w₁.1.1 : ℤ) - (w₀.1.1 : ℤ) : ℝ)| ≤ (L : ℝ) := by
        rw [abs_le]; constructor <;> push_cast <;> [linarith [show (w₁.1.1 : ℝ) ≥ 0 by positivity, show (w₀.1.1 : ℝ) ≤ L by exact_mod_cast (by omega : w₀.1.1 ≤ L)];
          linarith [show (w₀.1.1 : ℝ) ≥ 0 by positivity, show (w₁.1.1 : ℝ) ≤ L by exact_mod_cast (by omega : w₁.1.1 ≤ L)]]
      have h2 : (((w₁.1.1 : ℤ) - (w₀.1.1 : ℤ) : ℤ) : ℝ) = (q : ℝ) * ((t₁ - t₀ : ℤ) : ℝ) := by
        exact_mod_cast hdx_diff
      rw [show ((w₁.1.1 : ℤ) - (w₀.1.1 : ℤ) : ℝ) = (((w₁.1.1 : ℤ) - (w₀.1.1 : ℤ) : ℤ) : ℝ) by push_cast; rfl,
          h2, abs_mul, abs_of_nonneg ht_nn, mul_comm] at h1
      exact h1
    have hbp : ((t₁ - t₀ : ℤ) : ℝ) * |(p : ℝ)| ≤ (L : ℝ) := by
      have h1 : |((w₀.1.2 : ℤ) - (w₁.1.2 : ℤ) : ℝ)| ≤ (L : ℝ) := by
        rw [abs_le]; constructor <;> push_cast <;> [linarith [show (w₀.1.2 : ℝ) ≥ 0 by positivity, show (w₁.1.2 : ℝ) ≤ L by exact_mod_cast (by omega : w₁.1.2 ≤ L)];
          linarith [show (w₁.1.2 : ℝ) ≥ 0 by positivity, show (w₀.1.2 : ℝ) ≤ L by exact_mod_cast (by omega : w₀.1.2 ≤ L)]]
      have h2 : (((w₀.1.2 : ℤ) - (w₁.1.2 : ℤ) : ℤ) : ℝ) = (p : ℝ) * ((t₁ - t₀ : ℤ) : ℝ) := by
        exact_mod_cast hdy_diff
      rw [show ((w₀.1.2 : ℤ) - (w₁.1.2 : ℤ) : ℝ) = (((w₀.1.2 : ℤ) - (w₁.1.2 : ℤ) : ℤ) : ℝ) by push_cast; rfl,
          h2, abs_mul, abs_of_nonneg ht_nn, mul_comm] at h1
      exact h1
    rw [mul_max_of_nonneg _ _ ht_nn]
    exact max_le hbp hbq
  have hmax_ge1 : (1 : ℝ) ≤ max (|p| : ℝ) (|q| : ℝ) := by
    rcases hpq_ne with hp | hq
    · exact le_trans (by exact_mod_cast (Int.one_le_abs hp)) (le_max_left _ _)
    · exact le_trans (by exact_mod_cast (Int.one_le_abs hq)) (le_max_right _ _)
  -- Subcase 1: `max(|p|, |q|) > 1 / δ`: 필터링 없이도 전체 점 개수가 `≤ δ * L + 1`!
  by_cases hbig : 1 / δ < max (|p| : ℝ) (|q| : ℝ)
  · have hZ_le_span : (Z.card : ℝ) ≤ ((t₁ - t₀ : ℤ) : ℝ) + 1 := by
      rw [← hTset_card]
      have h1 := int_card_Icc_real_le (a := (t₀ : ℝ)) (b := (t₁ : ℝ))
        (by exact_mod_cast (Finset.min'_le Tset t₁ (Finset.max'_mem Tset hTset_ne)))
        Tset (fun t ht => ⟨by exact_mod_cast (Finset.min'_le Tset t ht),
          by exact_mod_cast (Finset.le_max' Tset t ht)⟩)
      push_cast; linarith only [h1]
    have ht_le_δL : ((t₁ - t₀ : ℤ) : ℝ) ≤ δ * (L : ℝ) := by
      have hpos : 0 < max (|p| : ℝ) (|q| : ℝ) := by linarith only [hmax_ge1]
      have h1 : ((t₁ - t₀ : ℤ) : ℝ) ≤ (L : ℝ) / max (|p| : ℝ) (|q| : ℝ) :=
        (le_div_iff₀ hpos).mpr hspan_le
      have h2 : (L : ℝ) / max (|p| : ℝ) (|q| : ℝ) ≤ (L : ℝ) / (1 / δ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg L) (by positivity) hbig.le
      have h3 : (L : ℝ) / (1 / δ) = δ * (L : ℝ) := by field_simp [hδ_pos.ne']
      linarith only [h1, h2, h3]
    have hnn : 0 ≤ δ + ω_max * ((L : ℝ) + 1) + 2 * δ / ω_min := by positivity
    linarith only [hZ_le_span, ht_le_δL, hnn]
  -- Subcase 2: `max(|p|, |q|) ≤ 1 / δ`: 비공명 조건으로 `card_filtered_frac_le` 적용!
  push Not at hbig
  obtain ⟨hω_lo, hω_hi⟩ := hnonres p q hpq_ne hbig
  set ω : ℝ := (q : ℝ) * ξ₁ - (p : ℝ) * ξ₂
  have hω_ne : ω ≠ 0 := fun h0 => by rw [h0, abs_zero] at hω_lo; linarith
  set T : ℕ := (t₁ - t₀).toNat + 1
  have ht0_le_t1 : t₀ ≤ t₁ := Finset.min'_le Tset t₁ (Finset.max'_mem Tset hTset_ne)
  have hT_le : (T : ℝ) ≤ (L : ℝ) + 1 := by
    have h1 : ((t₁ - t₀ : ℤ) : ℝ) ≤ (L : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((t₁ - t₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ t₁ - t₀)
      nlinarith only [hspan_le, hmax_ge1, hnn]
    have h2 : ((T : ℕ) : ℝ) = ((t₁ - t₀ : ℤ) : ℝ) + 1 := by
      dsimp only [T]; rw [Nat.cast_add, Nat.cast_one]
      have := Int.toNat_of_nonneg (by omega : 0 ≤ t₁ - t₀)
      have hcast : (((t₁ - t₀).toNat : ℕ) : ℝ) = ((t₁ - t₀ : ℤ) : ℝ) := by exact_mod_cast this
      rw [hcast]
    linarith only [h1, h2]
  -- `Tset`의 원소 `t`를 `s := (t - t₀).toNat ∈ range T`로 옮기면 `fract (θ₀ + ω * s) ≤ δ`!
  set θ₀ : ℝ := ξ₁ * ((u.1 : ℝ) + (q : ℝ) * (t₀ : ℝ)) + ξ₂ * ((u.2 : ℝ) - (p : ℝ) * (t₀ : ℝ))
  let Fset := (Finset.range T).filter (fun s : ℕ => Int.fract (θ₀ + ω * (s : ℝ)) ≤ δ)
  have hcard_le : Z.card ≤ Fset.card := by
    rw [← hTset_card]
    have hsub : Tset.image (fun t => (t - t₀).toNat) ⊆ Fset := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, htT, rfl⟩
      have ht_lo : t₀ ≤ t := Finset.min'_le Tset t htT
      have ht_hi : t ≤ t₁ := Finset.le_max' Tset t htT
      rcases Finset.mem_image.mp htT with ⟨w, _, rfl⟩
      have hwS : Int.fract (ξ₁ * (w.1.1 : ℝ) + ξ₂ * (w.1.2 : ℝ)) ≤ δ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp w.2).1).2
      have hwx : (w.1.1 : ℝ) = (u.1 : ℝ) + (q : ℝ) * (tf w.1 w.2 : ℝ) := by
        exact_mod_cast htf_x w.1 w.2
      have hwy : (w.1.2 : ℝ) = (u.2 : ℝ) - (p : ℝ) * (tf w.1 w.2 : ℝ) := by
        exact_mod_cast htf_y w.1 w.2
      have hs_cast : (((tf w.1 w.2 - t₀).toNat : ℕ) : ℝ) = (tf w.1 w.2 : ℝ) - (t₀ : ℝ) := by
        have := Int.toNat_of_nonneg (by omega : 0 ≤ tf w.1 w.2 - t₀)
        have hcast : (((tf w.1 w.2 - t₀).toNat : ℕ) : ℝ) = ((tf w.1 w.2 - t₀ : ℤ) : ℝ) := by exact_mod_cast this
        rw [hcast]; push_cast; ring
      have harg : θ₀ + ω * (((tf w.1 w.2 - t₀).toNat : ℕ) : ℝ) = ξ₁ * (w.1.1 : ℝ) + ξ₂ * (w.1.2 : ℝ) := by
        rw [hs_cast, hwx, hwy]; dsimp only [θ₀, ω]; ring
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [harg]; exact hwS
    have hinj : Set.InjOn (fun t : ℤ => (t - t₀).toNat) Tset := by
      intro a ha b hb hEq
      dsimp only at hEq
      have ha' : t₀ ≤ a := Finset.min'_le Tset a ha
      have hb' : t₀ ≤ b := Finset.min'_le Tset b hb
      omega
    calc Tset.card = (Tset.image (fun t => (t - t₀).toNat)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fset.card := Finset.card_le_card hsub
  have h1 : (Z.card : ℝ) ≤ (Fset.card : ℝ) := by exact_mod_cast hcard_le
  have h2 := card_filtered_frac_le (θ₀ := θ₀) hω_ne hδ_pos T
  have h3 : δ * (T : ℝ) ≤ δ * ((L : ℝ) + 1) := mul_le_mul_of_nonneg_left hT_le hδ_pos.le
  have h4 : |ω| * (T : ℝ) ≤ ω_max * ((L : ℝ) + 1) :=
    mul_le_mul hω_hi hT_le (Nat.cast_nonneg T) hω_max
  have h5 : 2 * δ / |ω| ≤ 2 * δ / ω_min :=
    div_le_div_of_nonneg_left (by positivity) hω_min hω_lo
  linarith only [h1, h2, h3, h4, h5]

/-- 2차원 내부 필터 집합 `S_in`의 기수 하계:
`M ≥ 1`, `0 < ξ₂`, `0 ≤ a < b ≤ 1`, `ξ₂ < b - a`일 때
`#{(j₁, j₂) ∈ simplex2D M | a ≤ fract (ξ₁ j₁ + ξ₂ j₂) < b} ≥ (b - a - ξ₂) * M² / 2 - 2 * M / ξ₂`. -/
theorem card_sheared_2d_inner_ge {ξ₁ ξ₂ a b : ℝ} (hξ₂ : 0 < ξ₂)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hξ₂_lt : ξ₂ < b - a) (M : ℕ) :
    (b - a - ξ₂) * (M : ℝ) ^ 2 / 2 - 2 * (M : ℝ) / ξ₂ ≤
      (((simplex2D M).filter (fun pt =>
        a ≤ Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) ∧
        Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) < b)).card : ℝ) := by
  let Sin := (simplex2D M).filter (fun pt =>
    a ≤ Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) ∧
    Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) < b)
  let slice (j₁ : ℕ) : Finset ℕ := (Finset.range (M - j₁)).filter (fun j₂ : ℕ =>
    a ≤ Int.fract (ξ₁ * (j₁ : ℝ) + ξ₂ * (j₂ : ℝ)) ∧
    Int.fract (ξ₁ * (j₁ : ℝ) + ξ₂ * (j₂ : ℝ)) < b)
  have hcard_eq : Sin.card = ∑ j₁ ∈ Finset.range M, (slice j₁).card := by
    have hbi : Sin = (Finset.range M).biUnion (fun j₁ => (slice j₁).image (fun j₂ => (j₁, j₂))) := by
      ext ⟨j₁, j₂⟩
      simp only [Sin, slice, Finset.mem_filter, mem_simplex2D, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_range, Prod.mk.injEq]
      constructor
      · exact fun ⟨hsum, hfr⟩ => ⟨j₁, by omega, j₂, ⟨by omega, hfr⟩, rfl, rfl⟩
      · rintro ⟨j₁', hj1', j₂', ⟨hj2', hfr⟩, rfl, rfl⟩; exact ⟨by omega, hfr⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j₁ _ => Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)
    · intro x _ y _ hxy
      change Disjoint ((slice x).image (fun j₂ => (x, j₂))) ((slice y).image (fun j₂ => (y, j₂)))
      rw [Finset.disjoint_left]
      intro pt h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hxy (Prod.mk.inj hEq).1.symm
  have hsum_ge : ∑ j₁ ∈ Finset.range M, ((b - a - ξ₂) * ((M - j₁ : ℕ) : ℝ) - 2 / ξ₂) ≤ (Sin.card : ℝ) := by
    rw [hcard_eq, Nat.cast_sum]
    exact Finset.sum_le_sum fun j₁ _ => card_filtered_frac_shifted_ge hξ₂ ha hab hb hξ₂_lt (M - j₁)
  have htri_sum : (M : ℝ) ^ 2 / 2 ≤ ∑ j₁ ∈ Finset.range M, ((M - j₁ : ℕ) : ℝ) := by
    have hnat_gen : ∀ m : ℕ, m * (m + 1) / 2 = ∑ j₁ ∈ Finset.range m, (m - j₁) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ']
        have hshift : ∑ x ∈ Finset.range k, (k + 1 - (x + 1)) = ∑ x ∈ Finset.range k, (k - x) :=
          Finset.sum_congr rfl fun x _ => by omega
        rw [hshift, Nat.sub_zero, ← ih]
        have h1 := two_mul_tri_div k
        have h2 := two_mul_tri_div (k + 1)
        nlinarith only [h1, h2]
    have hnat := hnat_gen M
    have hcast : ((M * (M + 1) / 2 : ℕ) : ℝ) = ∑ j₁ ∈ Finset.range M, ((M - j₁ : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [← hcast]
    have h2 : (2 : ℝ) * ((M * (M + 1) / 2 : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) := by
      exact_mod_cast two_mul_tri_div M
    nlinarith only [h2, Nat.cast_nonneg (α := ℝ) M]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
  have hcoeff_nn : 0 ≤ b - a - ξ₂ := by linarith only [hξ₂_lt]
  have h1 := mul_le_mul_of_nonneg_left htri_sum hcoeff_nn
  have h2 : (M : ℝ) * (2 / ξ₂) = 2 * (M : ℝ) / ξ₂ := by ring
  linarith only [hsum_ge, h1, h2]

/-- 양의 평행이동 집합 `W_set := {(w₁, w₂) ∈ [0, W)² \ {(0, 0)} | fract (ξ₁ w₁ + ξ₂ w₂) < ε_w}`의 기수 하계. -/
theorem card_shift_set_ge {ξ₁ ξ₂ ε_w : ℝ} (hξ₂ : 0 < ξ₂) (hε_lt1 : ε_w ≤ 1)
    (hξ₂_lt : ξ₂ < ε_w) (W : ℕ) :
    (ε_w - ξ₂) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ₂ - 1 ≤
      ((((Finset.range W) ×ˢ (Finset.range W)).filter (fun w : ℕ × ℕ =>
        w ≠ (0, 0) ∧ Int.fract (ξ₁ * (w.1 : ℝ) + ξ₂ * (w.2 : ℝ)) < ε_w)).card : ℝ) := by
  let W0 := ((Finset.range W) ×ˢ (Finset.range W)).filter (fun w : ℕ × ℕ =>
    Int.fract (ξ₁ * (w.1 : ℝ) + ξ₂ * (w.2 : ℝ)) < ε_w)
  let Wset := ((Finset.range W) ×ˢ (Finset.range W)).filter (fun w : ℕ × ℕ =>
    w ≠ (0, 0) ∧ Int.fract (ξ₁ * (w.1 : ℝ) + ξ₂ * (w.2 : ℝ)) < ε_w)
  have hW0_le : W0.card ≤ Wset.card + 1 := by
    have hsub : W0 ⊆ Wset ∪ {(0, 0)} := by
      intro w hw
      by_cases h0 : w = (0, 0)
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h0)
      · rcases Finset.mem_filter.mp hw with ⟨hw1, hw2⟩
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw1, h0, hw2⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  let slice (w₁ : ℕ) : Finset ℕ := (Finset.range W).filter (fun w₂ : ℕ =>
    (0 : ℝ) ≤ Int.fract (ξ₁ * (w₁ : ℝ) + ξ₂ * (w₂ : ℝ)) ∧
    Int.fract (ξ₁ * (w₁ : ℝ) + ξ₂ * (w₂ : ℝ)) < ε_w)
  have hW0_eq : W0.card = ∑ w₁ ∈ Finset.range W, (slice w₁).card := by
    have hbi : W0 = (Finset.range W).biUnion (fun w₁ => (slice w₁).image (fun w₂ => (w₁, w₂))) := by
      ext ⟨w₁, w₂⟩
      simp only [W0, slice, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_range, Prod.mk.injEq]
      constructor
      · exact fun ⟨⟨h1, h2⟩, hfr⟩ => ⟨w₁, h1, w₂, ⟨h2, Int.fract_nonneg _, hfr⟩, rfl, rfl⟩
      · rintro ⟨w₁', h1', w₂', ⟨h2', _, hfr⟩, rfl, rfl⟩; exact ⟨⟨h1', h2'⟩, hfr⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w₁ _ => Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)
    · intro x _ y _ hxy
      change Disjoint ((slice x).image (fun w₂ => (x, w₂))) ((slice y).image (fun w₂ => (y, w₂)))
      rw [Finset.disjoint_left]
      intro pt h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hxy (Prod.mk.inj hEq).1.symm
  have hW0_ge : ∑ _w₁ ∈ Finset.range W, ((ε_w - 0 - ξ₂) * (W : ℝ) - 2 / ξ₂) ≤ (W0.card : ℝ) := by
    rw [hW0_eq, Nat.cast_sum]
    refine Finset.sum_le_sum fun w₁ _ =>
      card_filtered_frac_shifted_ge hξ₂ le_rfl (lt_trans hξ₂ hξ₂_lt) hε_lt1 (by linarith only [hξ₂_lt]) W
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hW0_ge
  have hcast : (W0.card : ℝ) ≤ (Wset.card : ℝ) + 1 := by exact_mod_cast hW0_le
  have halg : (W : ℝ) * ((ε_w - 0 - ξ₂) * (W : ℝ) - 2 / ξ₂) = (ε_w - ξ₂) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ₂ := by ring
  linarith only [hW0_ge, hcast, halg]

/-! ## Section 4: 4-경우 아핀 베주 2차원 영점 추정 및 지수다항식 비소멸 정리 -/

/-- 보조: `Multiset (MvPolynomial (Fin 2) ℚ)`의 기약 인자들에서 서로 associate가 아닌 대표원 `Finset` 추출. -/
private lemma exists_nonassoc_irred_factors {R : MvPolynomial (Fin 2) ℚ} (hR : R ≠ 0) :
    ∃ facs : Finset (MvPolynomial (Fin 2) ℚ),
      (∀ F ∈ facs, Irreducible F) ∧
      (∀ F ∈ facs, ∀ F' ∈ facs, Associated F F' → F = F') ∧
      (∑ F ∈ facs, F.totalDegree ≤ R.totalDegree) ∧
      (∀ pt : ℚ × ℚ, eval2Q pt R = 0 → ∃ F ∈ facs, eval2Q pt F = 0) := by
  set ms := UniqueFactorizationMonoid.factors R
  have hms_irred : ∀ F ∈ ms, Irreducible F := fun F hF =>
    UniqueFactorizationMonoid.irreducible_of_factor F hF
  have hms_prod : Associated ms.prod R := UniqueFactorizationMonoid.factors_prod hR
  -- `ms.toFinset`에 대해 귀납법으로 쌍별 비-associate 대표 집합 추출!
  have hdedup : ∀ (s : Finset (MvPolynomial (Fin 2) ℚ)),
      ∃ t : Finset (MvPolynomial (Fin 2) ℚ),
        t ⊆ s ∧
        (∀ F ∈ t, ∀ F' ∈ t, Associated F F' → F = F') ∧
        (∀ F ∈ s, ∃ F' ∈ t, Associated F F') := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    | insert a s ha ih =>
      rcases ih with ⟨t, hts, ht_na, ht_cov⟩
      by_cases hex : ∃ b ∈ t, Associated a b
      · refine ⟨t, Finset.Subset.trans hts (Finset.subset_insert a s), ht_na, ?_⟩
        intro F hF
        rcases Finset.mem_insert.mp hF with rfl | hFs
        · exact hex
        · exact ht_cov F hFs
      · push Not at hex
        refine ⟨insert a t, Finset.insert_subset_insert a hts, ?_, ?_⟩
        · intro F hF F' hF' hass
          rcases Finset.mem_insert.mp hF with hFa | hFt <;> rcases Finset.mem_insert.mp hF' with hF'a | hF't
          · rw [hFa, hF'a]
          · rw [hFa] at hass; exact absurd hass (hex F' hF't)
          · rw [hF'a] at hass; exact absurd hass.symm (hex F hFt)
          · exact ht_na F hFt F' hF't hass
        · intro F hF
          rcases Finset.mem_insert.mp hF with hFa | hFs
          · rw [hFa]; exact ⟨a, Finset.mem_insert_self a t, Associated.refl a⟩
          · rcases ht_cov F hFs with ⟨F', hF't, hass⟩
            exact ⟨F', Finset.mem_insert_of_mem hF't, hass⟩
  obtain ⟨facs, hfacs_sub, hfacs_na, hfacs_cov⟩ := hdedup ms.toFinset
  refine ⟨facs, ?_, hfacs_na, ?_, ?_⟩
  · intro F hF; exact hms_irred F (Multiset.mem_toFinset.mp (hfacs_sub hF))
  · -- `∑ F ∈ facs, F.totalDegree ≤ (ms.map totalDegree).sum = ms.prod.totalDegree = R.totalDegree`!
    have hdeg_le_ms : ∑ F ∈ facs, F.totalDegree ≤ (ms.map MvPolynomial.totalDegree).sum := by
      have h1 : ∑ F ∈ facs, F.totalDegree ≤ ∑ F ∈ ms.toFinset, F.totalDegree :=
        Finset.sum_le_sum_of_subset hfacs_sub
      have h2 : ∑ F ∈ ms.toFinset, F.totalDegree ≤ (ms.map MvPolynomial.totalDegree).sum := by
        have hsub_ms : ms.toFinset.val ≤ ms := Multiset.dedup_le ms
        have hmap_le : ms.toFinset.val.map MvPolynomial.totalDegree ≤ ms.map MvPolynomial.totalDegree :=
          Multiset.map_le_map hsub_ms
        rcases Multiset.le_iff_exists_add.mp hmap_le with ⟨r, hr⟩
        change (ms.toFinset.val.map MvPolynomial.totalDegree).sum ≤ _
        rw [hr, Multiset.sum_add]
        exact Nat.le_add_right _ _
      exact le_trans h1 h2
    have hms_prod_deg : (ms.map MvPolynomial.totalDegree).sum = ms.prod.totalDegree := by
      have hgen : ∀ (m : Multiset (MvPolynomial (Fin 2) ℚ)),
          (∀ F ∈ m, F ≠ 0) → (m.map MvPolynomial.totalDegree).sum = m.prod.totalDegree := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro _; simp
        | cons a m ih =>
          intro hm
          have ha0 : a ≠ 0 := hm a (Multiset.mem_cons_self a m)
          have hm0 : m.prod ≠ 0 := by
            intro h0
            rcases Multiset.prod_eq_zero_iff.mp h0 with hmem
            exact hm 0 (Multiset.mem_cons_of_mem hmem) rfl
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons,
              MvPolynomial.totalDegree_mul_of_isDomain ha0 hm0,
              ih fun F hF => hm F (Multiset.mem_cons_of_mem hF)]
      exact hgen ms fun F hF => (hms_irred F hF).ne_zero
    have hprod_eq_R : ms.prod.totalDegree = R.totalDegree := by
      rcases hms_prod with ⟨u, hu⟩
      rcases isUnit_mvPoly_eq_C (u := u) with ⟨c, hc, hu_eq⟩
      rw [← hu, hu_eq]
      have hm0 : ms.prod ≠ 0 := fun h0 => hR (by rw [← hu, h0, zero_mul])
      have hc0 : MvPolynomial.C c ≠ (0 : MvPolynomial (Fin 2) ℚ) := by simpa using hc
      rw [MvPolynomial.totalDegree_mul_of_isDomain hm0 hc0, MvPolynomial.totalDegree_C, add_zero]
    omega
  · intro pt hR0
    rcases hms_prod with ⟨u, hu⟩
    rcases isUnit_mvPoly_eq_C (u := u) with ⟨c, hc, hu_eq⟩
    have hprod0 : eval2Q pt ms.prod = 0 := by
      have h1 : eval2Q pt (ms.prod * MvPolynomial.C c) = 0 := by rw [← hu_eq, hu]; exact hR0
      simp only [eval2Q, map_mul, MvPolynomial.eval_C] at h1
      exact (mul_eq_zero.mp h1).resolve_right hc
    -- `ms.prod`의 평가가 0이므로 어떤 `F ∈ ms`가 `eval2Q pt F = 0`!
    have hex_ms : ∃ F ∈ ms, eval2Q pt F = 0 := by
      have hgen : ∀ (m : Multiset (MvPolynomial (Fin 2) ℚ)),
          eval2Q pt m.prod = 0 → ∃ F ∈ m, eval2Q pt F = 0 := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro h; simp [eval2Q] at h
        | cons a m ih =>
          intro h
          rw [Multiset.prod_cons, eval2Q, map_mul] at h
          rcases mul_eq_zero.mp h with ha | hm
          · exact ⟨a, Multiset.mem_cons_self a m, ha⟩
          · rcases ih hm with ⟨F, hFm, hF0⟩
            exact ⟨F, Multiset.mem_cons_of_mem hFm, hF0⟩
      exact hgen ms hprod0
    rcases hex_ms with ⟨F, hFms, hF0⟩
    rcases hfacs_cov F (Multiset.mem_toFinset.mpr hFms) with ⟨F', hF'facs, hass⟩
    rcases hass with ⟨u', hu'⟩
    rcases isUnit_mvPoly_eq_C (u := u') with ⟨c', hc', hu'_eq⟩
    refine ⟨F', hF'facs, ?_⟩
    rw [← hu', hu'_eq, eval2Q, map_mul, MvPolynomial.eval_C]
    exact mul_eq_zero_of_left hF0 c'

/-- 보조: 소원 `p`가 유한곱 `∏ x ∈ s, f x`를 나누면 어떤 `x ∈ s`에 대해 `p ∣ f x`이다. -/
private lemma prime_dvd_finset_prod {ι α : Type*} [CommMonoidWithZero α] {p : α} (hp : _root_.Prime p)
    {s : Finset ι} {f : ι → α} (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hp.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨x, hxs, hpx⟩
      exact ⟨x, Finset.mem_insert_of_mem hxs, hpx⟩

/-- 보조: 기약원 `b`의 약수 `a`는 단원이거나 `b`와 associate이다. -/
private lemma irred_dvd_imp_isUnit_or_assoc {α : Type*} [CommMonoid α] {a b : α}
    (hb : Irreducible b) (hdvd : a ∣ b) : IsUnit a ∨ Associated a b := by
  rcases hdvd with ⟨c, rfl⟩
  rcases hb.isUnit_or_isUnit rfl with hu | hu
  · exact Or.inl hu
  · exact Or.inr (associated_mul_unit_right a c hu)

/-- 보조: 쌍별 비-associate 기약원 집합 `s`의 곱 `∏ F ∈ s, F`가 `H`를 나누려면 각 `F ∈ s`가 `H`를 나누면 충분하다. -/
private lemma finset_prod_dvd_of_irred_nonassoc {s : Finset (MvPolynomial (Fin 2) ℚ)}
    (hirred : ∀ F ∈ s, Irreducible F)
    (hna : ∀ F ∈ s, ∀ F' ∈ s, Associated F F' → F = F')
    {H : MvPolynomial (Fin 2) ℚ} (hdvd : ∀ F ∈ s, F ∣ H) :
    (∏ F ∈ s, F) ∣ H := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_irred : Irreducible a := hirred a (Finset.mem_insert_self a s)
    have ha_prime : Prime a := UniqueFactorizationMonoid.irreducible_iff_prime.mp ha_irred
    have hprod_dvd : (∏ F ∈ s, F) ∣ H :=
      ih (fun F hF => hirred F (Finset.mem_insert_of_mem hF))
         (fun F hF F' hF' h => hna F (Finset.mem_insert_of_mem hF) F' (Finset.mem_insert_of_mem hF') h)
         (fun F hF => hdvd F (Finset.mem_insert_of_mem hF))
    -- `a`와 `∏ F ∈ s, F`가 서로소임을 보여 `a * ∏ F ∈ s, F ∣ H`!
    have hcop : IsRelPrime a (∏ F ∈ s, F) := by
      intro d hda hdprod
      rcases irred_dvd_imp_isUnit_or_assoc ha_irred hda with hu | hass
      · exact hu
      · exfalso
        have ha_dvd_prod : a ∣ ∏ F ∈ s, F := dvd_trans hass.symm.dvd hdprod
        have hex : ∃ F ∈ s, a ∣ F := prime_dvd_finset_prod ha_prime ha_dvd_prod
        rcases hex with ⟨F, hFs, haF⟩
        have hF_irred : Irreducible F := hirred F (Finset.mem_insert_of_mem hFs)
        rcases irred_dvd_imp_isUnit_or_assoc hF_irred haF with hu | hassF
        · exact ha_irred.not_isUnit hu
        · exact ha (hna a (Finset.mem_insert_self a s) F (Finset.mem_insert_of_mem hFs) hassF ▸ hFs)
    rcases hprod_dvd with ⟨Q, hQ⟩
    have haQ : a ∣ Q := hcop.dvd_of_dvd_mul_left (hQ ▸ hdvd a (Finset.mem_insert_self a s))
    rcases haQ with ⟨Q', rfl⟩
    exact ⟨Q', by rw [hQ]; ring⟩

/-- **핵심 정리 4 (`sheared_2d_poly_zero_estimate` — 4-경우 아핀 베주 2차원 영점 추정)**:
`S = {(j₁, j₂) ∈ simplex2D (L + 1) | fract (ξ₁ j₁ + ξ₂ j₂) ≤ δ}` 위에서 소멸하는
총차수 `< D`인 비영 2변수 다항식 `R`이 존재할 수 없음을 증명한다! -/
theorem sheared_2d_poly_zero_estimate {L D W : ℕ} {ξ₁ ξ₂ δ ε_w ω_min ω_max : ℝ}
    (hD_pos : 1 ≤ D) (hW_le : 2 * W ≤ L)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hεw_pos : 0 < ε_w) (hεw_lt_δ : ε_w < δ)
    (hξ₂_pos : 0 < ξ₂) (hξ₂_lt_εw : ξ₂ < ε_w) (hξ₂_lt_gap : ξ₂ < δ - ε_w)
    (hω_min : 0 < ω_min) (hω_max : 0 ≤ ω_max)
    (hnonres : ∀ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) → (max (|p| : ℝ) (|q| : ℝ) ≤ 1 / δ) →
      ω_min ≤ |(q : ℝ) * ξ₁ - (p : ℝ) * ξ₂| ∧ |(q : ℝ) * ξ₁ - (p : ℝ) * ξ₂| ≤ ω_max)
    (hW_pos : (0 : ℝ) < (ε_w - ξ₂) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ₂ - 1)
    (harea_big :
      let LineBd := δ * ((L : ℝ) + 1) + ω_max * ((L : ℝ) + 1) + 2 * δ / ω_min + 3
      let Wlow := (ε_w - ξ₂) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ₂ - 1
      max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) + ((D : ℝ) ^ 2 / (2 * Wlow)) * ((L : ℝ) + 1) <
        (δ - ε_w - ξ₂) * ((L - 2 * W + 1 : ℕ) : ℝ) ^ 2 / 2 - 2 * ((L - 2 * W + 1 : ℕ) : ℝ) / ξ₂)
    {R : MvPolynomial (Fin 2) ℚ} (hR_ne : R ≠ 0) (hR_deg : R.totalDegree < D)
    (hR_zero : ∀ pt ∈ (simplex2D (L + 1)).filter (fun pt => Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) ≤ δ),
      eval2Q (pt.1, pt.2) R = 0) :
    False := by
  set S := (simplex2D (L + 1)).filter (fun pt => Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) ≤ δ)
  set M := L - 2 * W + 1
  set Sin := (simplex2D M).filter (fun pt =>
    (0 : ℝ) ≤ Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) ∧
    Int.fract (ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)) < δ - ε_w)
  set Wset := ((Finset.range W) ×ˢ (Finset.range W)).filter (fun w : ℕ × ℕ =>
    w ≠ (0, 0) ∧ Int.fract (ξ₁ * (w.1 : ℝ) + ξ₂ * (w.2 : ℝ)) < ε_w)
  -- Step 1: `Sin ⊆ S`이고 모든 `pt ∈ Sin, w ∈ Wset`에 대해 `pt + w ∈ S`!
  have hSin_sub : Sin ⊆ S := by
    intro pt hpt
    rcases Finset.mem_filter.mp hpt with ⟨hsimp, _, hfr⟩
    rw [mem_simplex2D] at hsimp
    exact Finset.mem_filter.mpr ⟨mem_simplex2D.mpr (by omega), by linarith only [hfr, hεw_pos]⟩
  have hSin_shift : ∀ pt ∈ Sin, ∀ w ∈ Wset, (pt.1 + w.1, pt.2 + w.2) ∈ S := by
    intro pt hpt w hw
    rcases Finset.mem_filter.mp hpt with ⟨hsimp, _, hfr_pt⟩
    rcases Finset.mem_filter.mp hw with ⟨hw_prod, _, hfr_w⟩
    rcases Finset.mem_product.mp hw_prod with ⟨hw1, hw2⟩
    rw [Finset.mem_range] at hw1 hw2
    rw [mem_simplex2D] at hsimp
    refine Finset.mem_filter.mpr ⟨mem_simplex2D.mpr (by omega), ?_⟩
    set x := ξ₁ * (pt.1 : ℝ) + ξ₂ * (pt.2 : ℝ)
    set y := ξ₁ * (w.1 : ℝ) + ξ₂ * (w.2 : ℝ)
    have harg : ξ₁ * ((pt.1 + w.1 : ℕ) : ℝ) + ξ₂ * ((pt.2 + w.2 : ℕ) : ℝ) = x + y := by
      push_cast; dsimp only [x, y]; ring
    rw [harg]
    have hsum_lt1 : Int.fract x + Int.fract y < 1 := by linarith only [hfr_pt, hfr_w, hδ_lt1]
    have hfl_add : ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ := by
      rw [Int.floor_eq_iff]
      have hx := Int.fract_add_floor x
      have hy := Int.fract_add_floor y
      have hnn1 := Int.fract_nonneg x
      have hnn2 := Int.fract_nonneg y
      push_cast
      constructor <;> linarith only [hx, hy, hnn1, hnn2, hsum_lt1]
    rw [Int.fract, hfl_add]
    have hx := Int.fract_add_floor x
    have hy := Int.fract_add_floor y
    push_cast
    linarith only [hx, hy, hfr_pt, hfr_w]
  -- Step 2: `R`의 비-associate 기약 인자 분해 `linFacs ⊔ nonlinFacs`!
  obtain ⟨facs, hfacs_irred, hfacs_na, hfacs_deg_le, hfacs_zero⟩ := exists_nonassoc_irred_factors hR_ne
  set linFacs := facs.filter (fun F => F.totalDegree = 1)
  set nonlinFacs := facs.filter (fun F => 2 ≤ F.totalDegree ∧
    ∀ v : ℚ × ℚ, v ≠ (0, 0) → ¬ Associated (shift2D v F) F)
  set L_lin : MvPolynomial (Fin 2) ℚ := ∏ F ∈ linFacs, F
  set N_nonlin : MvPolynomial (Fin 2) ℚ := ∏ F ∈ nonlinFacs, F
  have hL_ne : L_lin ≠ 0 := Finset.prod_ne_zero_iff.mpr fun F hF =>
    (hfacs_irred F (Finset.mem_filter.mp hF).1).ne_zero
  have hN_ne : N_nonlin ≠ 0 := Finset.prod_ne_zero_iff.mpr fun F hF =>
    (hfacs_irred F (Finset.mem_filter.mp hF).1).ne_zero
  set dL := L_lin.totalDegree
  set dN := N_nonlin.totalDegree
  have hdL_eq : dL = linFacs.card := by
    dsimp only [dL, L_lin]
    rw [totalDegree_finset_prod_eq _ _ (fun F hF => (hfacs_irred F (Finset.mem_filter.mp hF).1).ne_zero)]
    calc ∑ F ∈ linFacs, F.totalDegree = ∑ _F ∈ linFacs, 1 :=
          Finset.sum_congr rfl fun F hF => (Finset.mem_filter.mp hF).2
      _ = linFacs.card := by simp
  have hdN_eq : dN = ∑ F ∈ nonlinFacs, F.totalDegree :=
    totalDegree_finset_prod_eq _ _ (fun F hF => (hfacs_irred F (Finset.mem_filter.mp hF).1).ne_zero)
  have hdL_add_dN : dL + dN < D := by
    have hdisj : Disjoint linFacs nonlinFacs := by
      rw [Finset.disjoint_left]
      intro F h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2.1
      omega
    have hsub : linFacs ∪ nonlinFacs ⊆ facs :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum1 : dL = ∑ F ∈ linFacs, F.totalDegree :=
      totalDegree_finset_prod_eq _ _ (fun F hF => (hfacs_irred F (Finset.mem_filter.mp hF).1).ne_zero)
    rw [hsum1, hdN_eq, ← Finset.sum_union hdisj]
    exact lt_of_le_of_lt (le_trans (Finset.sum_le_sum_of_subset hsub) hfacs_deg_le) hR_deg
  -- 모든 `pt ∈ S`에서 `L_lin(pt) = 0 ∨ N_nonlin(pt) = 0`!
  have hS_LN : ∀ pt ∈ S, eval2Q (pt.1, pt.2) L_lin = 0 ∨ eval2Q (pt.1, pt.2) N_nonlin = 0 := by
    intro pt hpt
    obtain ⟨F, hFfacs, hF0⟩ := hfacs_zero (pt.1, pt.2) (hR_zero pt hpt)
    have hF_irred : Irreducible F := hfacs_irred F hFfacs
    have hF_deg_pos : 1 ≤ F.totalDegree := by
      by_contra h0
      have hd0 : F.totalDegree = 0 := by omega
      have hFC : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hc0 : F.coeff 0 ≠ 0 := fun hc => hF_irred.ne_zero (by rw [hFC, hc, map_zero])
      have hu : IsUnit F := by
        rw [hFC]
        exact ⟨⟨MvPolynomial.C (F.coeff 0), MvPolynomial.C (F.coeff 0)⁻¹,
          by rw [← map_mul, mul_inv_cancel₀ hc0, map_one],
          by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]⟩, rfl⟩
      exact hF_irred.not_isUnit hu
    by_cases hdeg1 : F.totalDegree = 1
    · left
      have hFlin : F ∈ linFacs := Finset.mem_filter.mpr ⟨hFfacs, hdeg1⟩
      rw [eval2Q, map_prod]
      exact Finset.prod_eq_zero hFlin hF0
    · right
      have hdeg2 : 2 ≤ F.totalDegree := by omega
      have hnot_inv : ∀ v : ℚ × ℚ, v ≠ (0, 0) → ¬ Associated (shift2D v F) F := fun v hv hass =>
        eval_ne_zero_of_irred_trans_inv hF_irred hdeg2 hv hass (pt.1, pt.2) hF0
      have hFnonlin : F ∈ nonlinFacs := Finset.mem_filter.mpr ⟨hFfacs, hdeg2, hnot_inv⟩
      rw [eval2Q, map_prod]
      exact Finset.prod_eq_zero hFnonlin hF0
  -- Step 3: `Wset` 위에서 공통 인자 차수 평균화 (`∃ w ∈ Wset, deg(G_w) * Wset.card ≤ dN² / 2`)!
  have hWset_card_ge : (ε_w - ξ₂) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ₂ - 1 ≤ (Wset.card : ℝ) :=
    card_shift_set_ge hξ₂_pos (le_trans hεw_lt_δ.le hδ_lt1.le) hξ₂_lt_εw W
  have hWset_pos_r : (0 : ℝ) < (Wset.card : ℝ) := lt_of_lt_of_le hW_pos hWset_card_ge
  have hWset_ne : Wset.Nonempty := Finset.card_pos.mp (by exact_mod_cast hWset_pos_r)
  let common (w : ℕ × ℕ) : Finset (MvPolynomial (Fin 2) ℚ) :=
    nonlinFacs.filter (fun F => F ∣ shift2D (w.1, w.2) N_nonlin)
  -- 각 `w ∈ Wset`와 `F ∈ common w`에 대해 `F`는 유일한 `F' ∈ nonlinFacs`의 `shift2D w F'`와 associate이며,
  -- 반대로 각 `(F, F')` 쌍마다 이를 만족하는 `w ∈ Wset`는 최대 1개!
  have hsum_common_le : 2 * ∑ w ∈ Wset, ∑ F ∈ common w, F.totalDegree ≤ dN * dN := by
    have hmem_pair : ∀ w ∈ Wset, ∀ F ∈ common w,
        ∃ F' ∈ nonlinFacs, Associated F (shift2D (w.1, w.2) F') := by
      intro w _ F hF
      rcases Finset.mem_filter.mp hF with ⟨hFn, hFdvd⟩
      have hF_prime : Prime F :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp (hfacs_irred F (Finset.mem_filter.mp hFn).1)
      have hshift_prod : shift2D (w.1, w.2) N_nonlin = ∏ F' ∈ nonlinFacs, shift2D (w.1, w.2) F' :=
        map_prod (shift2D (w.1, w.2)) _ _
      rw [hshift_prod] at hFdvd
      rcases prime_dvd_finset_prod hF_prime hFdvd with ⟨F', hF'n, hFdvdF'⟩
      have hF'_irred : Irreducible (shift2D (w.1, w.2) F') := by
        have hir := hfacs_irred F' (Finset.mem_filter.mp hF'n).1
        constructor
        · intro hu
          exact hir.not_isUnit (by rw [← AlgEquiv.symm_apply_apply (shift2D (w.1, w.2)) F']; exact hu.map (shift2D (w.1, w.2)).symm.toMonoidHom)
        · intro a b hab
          have h1 : F' = (shift2D (w.1, w.2)).symm a * (shift2D (w.1, w.2)).symm b := by
            rw [← map_mul, ← hab, AlgEquiv.symm_apply_apply]
          rcases hir.isUnit_or_isUnit h1 with ha | hb
          · left; simpa using ha.map (shift2D (w.1, w.2)).toMonoidHom
          · right; simpa using hb.map (shift2D (w.1, w.2)).toMonoidHom
      rcases irred_dvd_imp_isUnit_or_assoc hF'_irred hFdvdF' with hu | hass
      · exact absurd hu (hfacs_irred F (Finset.mem_filter.mp hFn).1).not_isUnit
      · exact ⟨F', hF'n, hass⟩
    -- 고정된 `(F, F')`에 대해 `Associated F (shift2D w F')`를 만족하는 `w ∈ Wset`는 최대 1개!
    have huniq_w : ∀ F ∈ nonlinFacs, ∀ F' ∈ nonlinFacs,
        (Wset.filter (fun w => Associated F (shift2D (w.1, w.2) F'))).card ≤ 1 := by
      intro F _ F' hF'n
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      have ha1 := (Finset.mem_filter.mp hw₁).2
      have ha2 := (Finset.mem_filter.mp hw₂).2
      have hass12 : Associated (shift2D (w₁.1, w₁.2) F') (shift2D (w₂.1, w₂.2) F') := ha1.symm.trans ha2
      -- 양변에 `shift2D (-w₂.1, -w₂.2)`를 적용하면 `Associated (shift2D (w₁ - w₂) F') F'`!
      have hass_diff : Associated (shift2D ((w₁.1 : ℚ) - (w₂.1 : ℚ), (w₁.2 : ℚ) - (w₂.2 : ℚ)) F') F' := by
        rcases hass12 with ⟨u, hu⟩
        have h1 := congrArg (shift2D (-(w₂.1 : ℚ), -(w₂.2 : ℚ))) hu
        rw [map_mul, shift2D_add, shift2D_add] at h1
        have harg1 : (-(w₂.1 : ℚ) + (w₁.1 : ℚ), -(w₂.2 : ℚ) + (w₁.2 : ℚ)) =
            ((w₁.1 : ℚ) - (w₂.1 : ℚ), (w₁.2 : ℚ) - (w₂.2 : ℚ)) := by ext <;> ring
        have harg2 : (-(w₂.1 : ℚ) + (w₂.1 : ℚ), -(w₂.2 : ℚ) + (w₂.2 : ℚ)) = (0, 0) := by ext <;> ring
        rw [harg1, harg2, shift2D_zero] at h1
        rcases isUnit_mvPoly_eq_C (u := u) with ⟨c, hc, hu_eq⟩
        rw [hu_eq, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq] at h1
        exact ⟨⟨MvPolynomial.C c, MvPolynomial.C c⁻¹,
          by rw [← map_mul, mul_inv_cancel₀ hc, map_one],
          by rw [← map_mul, inv_mul_cancel₀ hc, map_one]⟩, h1⟩
      by_contra hne
      have hv_ne : ((w₁.1 : ℚ) - (w₂.1 : ℚ), (w₁.2 : ℚ) - (w₂.2 : ℚ)) ≠ (0, 0) := by
        intro h0
        have h1 := sub_eq_zero.mp (Prod.mk.inj h0).1
        have h2 := sub_eq_zero.mp (Prod.mk.inj h0).2
        exact hne (Prod.ext (Nat.cast_injective h1) (Nat.cast_injective h2))
      exact (Finset.mem_filter.mp hF'n).2.2 _ hv_ne hass_diff
    -- 합산 교환으로 `∑ w ∈ Wset, ∑ F ∈ common w, F.totalDegree ≤ ∑ F ∈ nonlinFacs, ∑ F' ∈ nonlinFacs, F.totalDegree`!
    have hstep1 : ∑ w ∈ Wset, ∑ F ∈ common w, F.totalDegree ≤
        ∑ F ∈ nonlinFacs, ∑ F' ∈ nonlinFacs, F.totalDegree := by
      have hle1 : ∑ w ∈ Wset, ∑ F ∈ common w, F.totalDegree ≤
          ∑ w ∈ Wset, ∑ F ∈ nonlinFacs,
            (if ∃ F' ∈ nonlinFacs, Associated F (shift2D (w.1, w.2) F') then F.totalDegree else 0) := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun F hF => ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 (hmem_pair w hw F (Finset.mem_filter.mpr ⟨hF, h1⟩))
        · exact Nat.zero_le _
        · exact le_rfl
      have hle2 : ∑ w ∈ Wset, ∑ F ∈ nonlinFacs,
            (if ∃ F' ∈ nonlinFacs, Associated F (shift2D (w.1, w.2) F') then F.totalDegree else 0) ≤
          ∑ w ∈ Wset, ∑ F ∈ nonlinFacs, ∑ F' ∈ nonlinFacs,
            (if Associated F (shift2D (w.1, w.2) F') then F.totalDegree else 0) := by
        refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun F _ => ?_
        split_ifs with hex
        · rcases hex with ⟨F', hF'n, hass⟩
          calc F.totalDegree = (if Associated F (shift2D (w.1, w.2) F') then F.totalDegree else 0) := by simp [hass]
            _ ≤ ∑ F'' ∈ nonlinFacs, (if Associated F (shift2D (w.1, w.2) F'') then F.totalDegree else 0) :=
              Finset.single_le_sum (f := fun F'' => if Associated F (shift2D (w.1, w.2) F'') then F.totalDegree else 0)
                (fun _ _ => Nat.zero_le _) hF'n
        · exact Nat.zero_le _
      have hswap :
          ∑ w ∈ Wset, ∑ F ∈ nonlinFacs, ∑ F' ∈ nonlinFacs,
            (if Associated F (shift2D (w.1, w.2) F') then F.totalDegree else 0) =
          ∑ F ∈ nonlinFacs, ∑ F' ∈ nonlinFacs,
            ∑ w ∈ Wset, (if Associated F (shift2D (w.1, w.2) F') then F.totalDegree else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun F _ => Finset.sum_comm
      have hle3 :
          ∑ F ∈ nonlinFacs, ∑ F' ∈ nonlinFacs,
            ∑ w ∈ Wset, (if Associated F (shift2D (w.1, w.2) F') then F.totalDegree else 0) ≤
          ∑ F ∈ nonlinFacs, ∑ F' ∈ nonlinFacs, F.totalDegree := by
        refine Finset.sum_le_sum fun F hF => Finset.sum_le_sum fun F' hF' => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        calc (Wset.filter (fun w => Associated F (shift2D (w.1, w.2) F'))).card * F.totalDegree
            ≤ 1 * F.totalDegree := Nat.mul_le_mul_right _ (huniq_w F hF F' hF')
          _ = F.totalDegree := one_mul _
      exact le_trans hle1 (le_trans hle2 (hswap ▸ hle3))
    have hstep2 : 2 * ∑ F ∈ nonlinFacs, ∑ F' ∈ nonlinFacs, F.totalDegree ≤ dN * dN := by
      rw [hdN_eq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun F _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun F' hF' => ?_
      have hdeg2 : 2 ≤ F'.totalDegree := (Finset.mem_filter.mp hF').2.1
      calc 2 * F.totalDegree = F.totalDegree * 2 := mul_comm _ _
        _ ≤ F.totalDegree * F'.totalDegree := Nat.mul_le_mul_left _ hdeg2
    omega
  -- 비둘기집으로 최소 `∑ F ∈ common w, F.totalDegree`를 주는 `w ∈ Wset` 추출!
  obtain ⟨w, hw_mem, hw_min⟩ : ∃ w ∈ Wset,
      2 * (∑ F ∈ common w, F.totalDegree) * Wset.card ≤ dN * dN := by
    obtain ⟨w, hw, hw_le⟩ := Finset.exists_min_image Wset (fun w => ∑ F ∈ common w, F.totalDegree) hWset_ne
    refine ⟨w, hw, ?_⟩
    have hsum_ge : Wset.card * (∑ F ∈ common w, F.totalDegree) ≤
        ∑ w' ∈ Wset, ∑ F ∈ common w', F.totalDegree := by
      calc Wset.card * (∑ F ∈ common w, F.totalDegree) =
            ∑ _w' ∈ Wset, ∑ F ∈ common w, F.totalDegree := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w' ∈ Wset, ∑ F ∈ common w', F.totalDegree := Finset.sum_le_sum hw_le
    nlinarith only [hsum_ge, hsum_common_le]
  -- Step 4: 이 `w`에 대해 `G_w, N₁_w, N₂_w` 분해!
  set G_w : MvPolynomial (Fin 2) ℚ := ∏ F ∈ common w, F
  set N₁_w : MvPolynomial (Fin 2) ℚ := ∏ F ∈ nonlinFacs \ common w, F
  have hG_ne : G_w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun F hF =>
    (hfacs_irred F (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).1).ne_zero
  have hN1_ne : N₁_w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun F hF =>
    (hfacs_irred F (Finset.mem_filter.mp (Finset.mem_sdiff.mp hF).1).1).ne_zero
  have hN_split : N_nonlin = G_w * N₁_w := by
    dsimp only [N_nonlin, G_w, N₁_w]
    rw [mul_comm, Finset.prod_sdiff (Finset.filter_subset _ _)]
  have hG_dvd_shift : G_w ∣ shift2D (w.1, w.2) N_nonlin :=
    finset_prod_dvd_of_irred_nonassoc
      (fun F hF => hfacs_irred F (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).1)
      (fun F hF F' hF' h => hfacs_na F (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).1
        F' (Finset.mem_filter.mp (Finset.mem_filter.mp hF').1).1 h)
      (fun F hF => (Finset.mem_filter.mp hF).2)
  rcases hG_dvd_shift with ⟨N₂_w, hshift_split⟩
  have hN2_ne : N₂_w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hshift_split
    exact hN_ne ((shift2D (w.1, w.2)).injective (by rw [hshift_split, map_zero]))
  have hN1_cop_N2 : IsRelPrime N₁_w N₂_w := by
    intro d hd1 hd2
    by_contra hnotu
    -- `d`는 비단원이므로 기약 인자 `P ∣ d`가 존재!
    have hd0 : d ≠ 0 := fun h0 => hN1_ne (zero_dvd_iff.mp (h0 ▸ hd1))
    obtain ⟨P, hP_irred, hPd⟩ : ∃ P, Irreducible P ∧ P ∣ d := by
      have hfacs_d := UniqueFactorizationMonoid.factors_prod hd0
      have hne_empty : UniqueFactorizationMonoid.factors d ≠ 0 := by
        intro h0; rw [h0, Multiset.prod_zero] at hfacs_d
        exact hnotu (associated_one_iff_isUnit.mp hfacs_d.symm)
      obtain ⟨P, hPm⟩ := Multiset.exists_mem_of_ne_zero hne_empty
      exact ⟨P, UniqueFactorizationMonoid.irreducible_of_factor P hPm,
        dvd_trans (Multiset.dvd_prod hPm) hfacs_d.dvd⟩
    have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irred
    have hP_dvd_N1 : P ∣ N₁_w := dvd_trans hPd hd1
    rcases prime_dvd_finset_prod hP_prime hP_dvd_N1 with ⟨F, hFsdiff, hPF⟩
    have hFn : F ∈ nonlinFacs := (Finset.mem_sdiff.mp hFsdiff).1
    have hF_not_com : F ∉ common w := (Finset.mem_sdiff.mp hFsdiff).2
    have hF_irred : Irreducible F := hfacs_irred F (Finset.mem_filter.mp hFn).1
    rcases irred_dvd_imp_isUnit_or_assoc hF_irred hPF with hu | hass
    · exact hP_irred.not_isUnit hu
    · have hF_dvd_N2 : F ∣ N₂_w := dvd_trans hass.symm.dvd (dvd_trans hPd hd2)
      have hF_dvd_shift : F ∣ shift2D (w.1, w.2) N_nonlin :=
        dvd_trans hF_dvd_N2 ⟨G_w, by rw [hshift_split, mul_comm]⟩
      exact hF_not_com (Finset.mem_filter.mpr ⟨hFn, hF_dvd_shift⟩)
  have hN_cop_Lshift : IsRelPrime N_nonlin (shift2D (w.1, w.2) L_lin) := by
    intro d hdN hdL
    by_contra hnotu
    have hd0 : d ≠ 0 := fun h0 => hN_ne (zero_dvd_iff.mp (h0 ▸ hdN))
    obtain ⟨P, hP_irred, hPd⟩ : ∃ P, Irreducible P ∧ P ∣ d := by
      have hfacs_d := UniqueFactorizationMonoid.factors_prod hd0
      have hne_empty : UniqueFactorizationMonoid.factors d ≠ 0 := by
        intro h0; rw [h0, Multiset.prod_zero] at hfacs_d
        exact hnotu (associated_one_iff_isUnit.mp hfacs_d.symm)
      obtain ⟨P, hPm⟩ := Multiset.exists_mem_of_ne_zero hne_empty
      exact ⟨P, UniqueFactorizationMonoid.irreducible_of_factor P hPm,
        dvd_trans (Multiset.dvd_prod hPm) hfacs_d.dvd⟩
    have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irred
    -- `P ∣ N_nonlin` ⇒ `P.totalDegree ≥ 2`, 반면 `P ∣ shift2D w L_lin` ⇒ `P.totalDegree = 1`, 모순!
    rcases prime_dvd_finset_prod hP_prime (dvd_trans hPd hdN) with ⟨F, hFn, hPF⟩
    have hF_irred := hfacs_irred F (Finset.mem_filter.mp hFn).1
    rcases irred_dvd_imp_isUnit_or_assoc hF_irred hPF with hu | hassN
    · exact hP_irred.not_isUnit hu
    · have hshiftL : shift2D (w.1, w.2) L_lin = ∏ F' ∈ linFacs, shift2D (w.1, w.2) F' :=
        map_prod (shift2D (w.1, w.2)) _ _
      rcases prime_dvd_finset_prod hP_prime (hshiftL ▸ dvd_trans hPd hdL) with ⟨F', hF'l, hPF'⟩
      have hF'_irred : Irreducible (shift2D (w.1, w.2) F') := by
        have hir := hfacs_irred F' (Finset.mem_filter.mp hF'l).1
        constructor
        · intro hu; exact hir.not_isUnit (by rw [← AlgEquiv.symm_apply_apply (shift2D (w.1, w.2)) F']; exact hu.map (shift2D (w.1, w.2)).symm.toMonoidHom)
        · intro a b hab
          have h1 : F' = (shift2D (w.1, w.2)).symm a * (shift2D (w.1, w.2)).symm b := by
            rw [← map_mul, ← hab, AlgEquiv.symm_apply_apply]
          rcases hir.isUnit_or_isUnit h1 with ha | hb
          · left; simpa using ha.map (shift2D (w.1, w.2)).toMonoidHom
          · right; simpa using hb.map (shift2D (w.1, w.2)).toMonoidHom
      rcases irred_dvd_imp_isUnit_or_assoc hF'_irred hPF' with hu | hassL
      · exact hP_irred.not_isUnit hu
      · have hass_deg : ∀ {A B : MvPolynomial (Fin 2) ℚ}, A ≠ 0 → Associated A B → A.totalDegree = B.totalDegree := by
          intro A B hA0 ⟨u, hu⟩
          rcases isUnit_mvPoly_eq_C (u := u) with ⟨c, hc, hu_eq⟩
          rw [← hu, hu_eq, MvPolynomial.totalDegree_mul_of_isDomain hA0 (by simpa using hc),
              MvPolynomial.totalDegree_C, add_zero]
        have hd1 : P.totalDegree = F.totalDegree := hass_deg hP_irred.ne_zero hassN
        have hd2 : P.totalDegree = (shift2D (w.1, w.2) F').totalDegree := hass_deg hP_irred.ne_zero hassL
        rw [totalDegree_shift2D] at hd2
        have hF2 : 2 ≤ F.totalDegree := (Finset.mem_filter.mp hFn).2.1
        have hF'1 : F'.totalDegree = 1 := (Finset.mem_filter.mp hF'l).2
        omega
  -- Step 5: `Sin`을 4개 부분집합의 합집합으로 덮어 기수 상계!
  let Z1 := Sin.filter (fun pt => eval2Q (pt.1, pt.2) L_lin = 0)
  let Z2 := Sin.filter (fun pt => eval2Q (pt.1, pt.2) N_nonlin = 0 ∧ eval2Q (pt.1, pt.2) (shift2D (w.1, w.2) L_lin) = 0)
  let Z3 := Sin.filter (fun pt => eval2Q (pt.1, pt.2) G_w = 0)
  let Z4 := Sin.filter (fun pt => eval2Q (pt.1, pt.2) N₁_w = 0 ∧ eval2Q (pt.1, pt.2) N₂_w = 0)
  have hSin_cover : Sin ⊆ Z1 ∪ Z2 ∪ Z3 ∪ Z4 := by
    intro pt hpt
    have hptS : pt ∈ S := hSin_sub hpt
    have hptwS : (pt.1 + w.1, pt.2 + w.2) ∈ S := hSin_shift pt hpt w hw_mem
    rcases hS_LN pt hptS with hL0 | hN0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpt, hL0⟩)))
    · rcases hS_LN (pt.1 + w.1, pt.2 + w.2) hptwS with hLw0 | hNw0
      · have hLw0' : eval2Q (pt.1, pt.2) (shift2D (w.1, w.2) L_lin) = 0 := by
          rw [eval2Q_shift2D]; simpa [Nat.cast_add] using hLw0
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpt, hN0, hLw0'⟩)))
      · have hNw0' : eval2Q (pt.1, pt.2) (shift2D (w.1, w.2) N_nonlin) = 0 := by
          rw [eval2Q_shift2D]; simpa [Nat.cast_add] using hNw0
        rw [hN_split, eval2Q, map_mul] at hN0
        rw [hshift_split, eval2Q, map_mul] at hNw0'
        rcases mul_eq_zero.mp hN0 with hG0 | hN10
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpt, hG0⟩))
        · rcases mul_eq_zero.mp hNw0' with hG0 | hN20
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpt, hG0⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpt, hN10, hN20⟩)
  have hSin_le_sum : Sin.card ≤ Z1.card + Z2.card + Z3.card + Z4.card := by
    calc Sin.card ≤ (Z1 ∪ Z2 ∪ Z3 ∪ Z4).card := Finset.card_le_card hSin_cover
      _ ≤ (Z1 ∪ Z2 ∪ Z3).card + Z4.card := Finset.card_union_le _ _
      _ ≤ (Z1 ∪ Z2).card + Z3.card + Z4.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ Z1.card + Z2.card + Z3.card + Z4.card := by gcongr; exact Finset.card_union_le _ _
  -- 각 4개 집합의 상계 계산!
  set LineBd : ℝ := δ * ((L : ℝ) + 1) + ω_max * ((L : ℝ) + 1) + 2 * δ / ω_min + 3
  have hZ1_le : (Z1.card : ℝ) ≤ (dL : ℝ) * LineBd := by
    have hcov1 : Z1 ⊆ linFacs.biUnion (fun F => S.filter (fun pt => eval2Q (pt.1, pt.2) F = 0)) := by
      intro pt hpt
      rcases Finset.mem_filter.mp hpt with ⟨hptIn, hL0⟩
      rw [eval2Q, map_prod] at hL0
      rcases Finset.prod_eq_zero_iff.mp hL0 with ⟨F, hFl, hF0⟩
      exact Finset.mem_biUnion.mpr ⟨F, hFl, Finset.mem_filter.mpr ⟨hSin_sub hptIn, hF0⟩⟩
    have h1 : Z1.card ≤ ∑ F ∈ linFacs, (S.filter (fun pt => eval2Q (pt.1, pt.2) F = 0)).card :=
      le_trans (Finset.card_le_card hcov1) Finset.card_biUnion_le
    have h2 : (Z1.card : ℝ) ≤ ∑ F ∈ linFacs, ((S.filter (fun pt => eval2Q (pt.1, pt.2) F = 0)).card : ℝ) := by
      exact_mod_cast h1
    have h3 : ∑ F ∈ linFacs, ((S.filter (fun pt => eval2Q (pt.1, pt.2) F = 0)).card : ℝ) ≤
        ∑ _F ∈ linFacs, LineBd :=
      Finset.sum_le_sum fun F hF => card_line_inter_sheared_le hδ_pos hω_min hω_max hnonres (Finset.mem_filter.mp hF).2
    rw [Finset.sum_const, nsmul_eq_mul, ← hdL_eq] at h3
    exact le_trans h2 h3
  have hZ2_le : Z2.card ≤ dN * dL := by
    let Z2q : Finset (ℚ × ℚ) := Z2.image (fun pt => ((pt.1 : ℚ), (pt.2 : ℚ)))
    have hcard_q : Z2.card = Z2q.card :=
      (Finset.card_image_of_injective _ (fun a b h => Prod.ext (Nat.cast_injective (Prod.mk.inj h).1)
        (Nat.cast_injective (Prod.mk.inj h).2))).symm
    rw [hcard_q]
    have hLsh_ne : shift2D (w.1, w.2) L_lin ≠ 0 := fun h0 =>
      hL_ne ((shift2D (w.1, w.2)).injective (by rw [h0, map_zero]))
    have hbez := affine_bezout_card_le hN_ne hLsh_ne hN_cop_Lshift Z2q (by
      intro pt hpt
      rcases Finset.mem_image.mp hpt with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2)
    rwa [totalDegree_shift2D] at hbez
  have hZ3_le : Z3.card ≤ G_w.totalDegree * (L + 1) := by
    have hsub : Z3 ⊆ ((Finset.range (L + 1)) ×ˢ (Finset.range (L + 1))).filter
        (fun pt => eval2Q (pt.1, pt.2) G_w = 0) := by
      intro pt hpt
      rcases Finset.mem_filter.mp hpt with ⟨hptIn, hG0⟩
      have hs := mem_simplex2D.mp (Finset.mem_filter.mp (hSin_sub hptIn)).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, hG0⟩
    exact le_trans (Finset.card_le_card hsub) (card_zeros_grid_le hG_ne L)
  have hZ4_le : Z4.card ≤ dN * dN := by
    let Z4q : Finset (ℚ × ℚ) := Z4.image (fun pt => ((pt.1 : ℚ), (pt.2 : ℚ)))
    have hcard_q : Z4.card = Z4q.card :=
      (Finset.card_image_of_injective _ (fun a b h => Prod.ext (Nat.cast_injective (Prod.mk.inj h).1)
        (Nat.cast_injective (Prod.mk.inj h).2))).symm
    rw [hcard_q]
    have hbez := affine_bezout_card_le hN1_ne hN2_ne hN1_cop_N2 Z4q (by
      intro pt hpt
      rcases Finset.mem_image.mp hpt with ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.mp hp).2)
    have hd1_le : N₁_w.totalDegree ≤ dN := by
      have := MvPolynomial.totalDegree_mul_of_isDomain hG_ne hN1_ne
      rw [← hN_split] at this; omega
    have hd2_le : N₂_w.totalDegree ≤ dN := by
      have := MvPolynomial.totalDegree_mul_of_isDomain hG_ne hN2_ne
      rw [← hshift_split, totalDegree_shift2D] at this; omega
    exact le_trans hbez (Nat.mul_le_mul hd1_le hd2_le)
  -- Step 6: 4개 상계를 합산해 `harea_big`와 모순!
  have hGw_deg_eq : G_w.totalDegree = ∑ F ∈ common w, F.totalDegree :=
    totalDegree_finset_prod_eq _ _ (fun F hF => (hfacs_irred F (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).1).ne_zero)
  set Wlow : ℝ := (ε_w - ξ₂) * (W : ℝ) ^ 2 - 2 * (W : ℝ) / ξ₂ - 1
  have hGw_deg_le : (G_w.totalDegree : ℝ) ≤ (D : ℝ) ^ 2 / (2 * Wlow) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * (G_w.totalDegree : ℝ) * (Wset.card : ℝ) ≤ (dN : ℝ) * (dN : ℝ) := by
      rw [hGw_deg_eq]; exact_mod_cast hw_min
    have h2 : (dN : ℝ) * (dN : ℝ) ≤ (D : ℝ) ^ 2 := by
      have hdN_le : (dN : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : dN ≤ D)
      nlinarith only [hdN_le, Nat.cast_nonneg (α := ℝ) dN]
    have h3 : 2 * (G_w.totalDegree : ℝ) * Wlow ≤ 2 * (G_w.totalDegree : ℝ) * (Wset.card : ℝ) := by
      have : 0 ≤ 2 * (G_w.totalDegree : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left hWset_card_ge this
    linarith only [h1, h2, h3]
  have hSin_low : (δ - ε_w - ξ₂) * (M : ℝ) ^ 2 / 2 - 2 * (M : ℝ) / ξ₂ ≤ (Sin.card : ℝ) := by
    have h1 := card_sheared_2d_inner_ge (ξ₁ := ξ₁) hξ₂_pos le_rfl (sub_pos.mpr hεw_lt_δ)
      (by linarith only [hδ_lt1, hεw_pos]) (by linarith only [hξ₂_lt_gap]) M
    simpa only [sub_zero] using h1
  have hSin_up : (Sin.card : ℝ) ≤
      (dL : ℝ) * LineBd + (dN : ℝ) * (dL : ℝ) + (dN : ℝ) * (dN : ℝ) +
      ((D : ℝ) ^ 2 / (2 * Wlow)) * ((L : ℝ) + 1) := by
    have hcast : (Sin.card : ℝ) ≤ (Z1.card : ℝ) + (Z2.card : ℝ) + (Z3.card : ℝ) + (Z4.card : ℝ) := by
      exact_mod_cast hSin_le_sum
    have hZ2r : (Z2.card : ℝ) ≤ (dN : ℝ) * (dL : ℝ) := by exact_mod_cast hZ2_le
    have hZ4r : (Z4.card : ℝ) ≤ (dN : ℝ) * (dN : ℝ) := by exact_mod_cast hZ4_le
    have hZ3r : (Z3.card : ℝ) ≤ ((D : ℝ) ^ 2 / (2 * Wlow)) * ((L : ℝ) + 1) := by
      have h1 : (Z3.card : ℝ) ≤ (G_w.totalDegree : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast hZ3_le
      exact le_trans h1 (mul_le_mul_of_nonneg_right hGw_deg_le (by positivity))
    linarith only [hcast, hZ1_le, hZ2r, hZ3r, hZ4r]
  have hmix_le : (dL : ℝ) * LineBd + (dN : ℝ) * (dL : ℝ) + (dN : ℝ) * (dN : ℝ) ≤
      max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) := by
    have hsum_le_D : (dL : ℝ) + (dN : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdL_add_dN.le
    have hD_rpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have h1 : (dN : ℝ) * (dL : ℝ) + (dN : ℝ) * (dN : ℝ) ≤ (dN : ℝ) * (D : ℝ) := by
      nlinarith only [hsum_le_D, Nat.cast_nonneg (α := ℝ) dN]
    have h2 : (dL : ℝ) * LineBd + (dN : ℝ) * (D : ℝ) ≤
        ((dL : ℝ) / (D : ℝ)) * ((D : ℝ) * LineBd) + ((dN : ℝ) / (D : ℝ)) * ((D : ℝ) ^ 2) := by
      have ha : ((dL : ℝ) / (D : ℝ)) * ((D : ℝ) * LineBd) = (dL : ℝ) * LineBd := by
        field_simp [hD_rpos.ne']
      have hb : ((dN : ℝ) / (D : ℝ)) * ((D : ℝ) ^ 2) = (dN : ℝ) * (D : ℝ) := by
        field_simp [hD_rpos.ne']
      linarith only [ha, hb]
    have h3 : ((dL : ℝ) / (D : ℝ)) * ((D : ℝ) * LineBd) + ((dN : ℝ) / (D : ℝ)) * ((D : ℝ) ^ 2) ≤
        (((dL : ℝ) + (dN : ℝ)) / (D : ℝ)) * max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) := by
      have hmax1 : (D : ℝ) * LineBd ≤ max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) := le_max_left _ _
      have hmax2 : (D : ℝ) ^ 2 ≤ max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) := le_max_right _ _
      have ha := mul_le_mul_of_nonneg_left hmax1 (div_nonneg (Nat.cast_nonneg dL) hD_rpos.le)
      have hb := mul_le_mul_of_nonneg_left hmax2 (div_nonneg (Nat.cast_nonneg dN) hD_rpos.le)
      have hadd : ((dL : ℝ) / (D : ℝ)) * max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) +
          ((dN : ℝ) / (D : ℝ)) * max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) =
          (((dL : ℝ) + (dN : ℝ)) / (D : ℝ)) * max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) := by ring
      linarith only [ha, hb, hadd]
    have hfrac_le1 : ((dL : ℝ) + (dN : ℝ)) / (D : ℝ) ≤ 1 := (div_le_one hD_rpos).mpr hsum_le_D
    have hmax_nn : 0 ≤ max ((D : ℝ) * LineBd) ((D : ℝ) ^ 2) := le_trans (sq_nonneg _) (le_max_right _ _)
    have h4 := mul_le_mul_of_nonneg_right hfrac_le1 hmax_nn
    linarith only [h1, h2, h3, h4]
  dsimp only at harea_big
  linarith only [hSin_low, hSin_up, hmix_le, harea_big]

/-- 보조: 2변수 다항식 `P, Q ≠ 0`과 `β₁ ≠ 1`에 대해
`R := C β₁ * P * shift2D (1, 0) Q - shift2D (1, 0) P * Q`는 비영이다! -/
private lemma sheared_2d_elim_ne_zero {P Q : MvPolynomial (Fin 2) ℚ} {β₁ : ℚ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hβ₁ : β₁ ≠ 1) :
    MvPolynomial.C β₁ * P * shift2D (1, 0) Q - shift2D (1, 0) P * Q ≠ 0 := by
  let toUni : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.X, Polynomial.C Polynomial.X]
  let fromUni : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0)
  have hfrom_to : ∀ F : MvPolynomial (Fin 2) ℚ, fromUni (toUni F) = F := by
    intro F; induction F using MvPolynomial.induction_on with
    | C c => simp [fromUni, toUni]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp]; fin_cases i <;> simp [fromUni, toUni]
  have hto_shift : ∀ F : MvPolynomial (Fin 2) ℚ,
      toUni (shift2D (1, 0) F) = (toUni F).comp (Polynomial.X + 1) := by
    intro F; induction F using MvPolynomial.induction_on with
    | C c => simp [toUni, shift2D]
    | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.add_comp, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, Polynomial.mul_comp, hp]
      fin_cases i <;> simp [toUni, shift2D]
  have hP' : toUni P ≠ 0 := fun h0 => hP (by rw [← hfrom_to P, h0, map_zero])
  have hQ' : toUni Q ≠ 0 := fun h0 => hQ (by rw [← hfrom_to Q, h0, map_zero])
  have hX1_eq : (Polynomial.X + (1 : Polynomial (Polynomial ℚ))) = Polynomial.X + Polynomial.C 1 := by simp
  have hdeg_sh : ∀ A : Polynomial (Polynomial ℚ), (A.comp (Polynomial.X + 1)).natDegree = A.natDegree := fun A => by
    rw [hX1_eq, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hlc_sh : ∀ A : Polynomial (Polynomial ℚ), (A.comp (Polynomial.X + 1)).leadingCoeff = A.leadingCoeff := fun A => by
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
  have hC : toUni (MvPolynomial.C β₁) = Polynomial.C (Polynomial.C β₁) := by simp [toUni]
  rw [hC] at h0
  set d := (toUni P).natDegree + (toUni Q).natDegree
  have hcd := congrArg (fun p => p.coeff d) h0
  rw [Polynomial.coeff_zero, Polynomial.coeff_sub] at hcd
  have hc1 : (Polynomial.C (Polynomial.C β₁) * toUni P * (toUni Q).comp (Polynomial.X + 1)).coeff d =
      Polynomial.C β₁ * (toUni P).leadingCoeff * (toUni Q).leadingCoeff := by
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
  have hfac : (Polynomial.C β₁ - 1) * ((toUni P).leadingCoeff * (toUni Q).leadingCoeff) = 0 := by
    linear_combination hcd
  have hne1 : Polynomial.C β₁ - (1 : Polynomial ℚ) ≠ 0 := fun h =>
    hβ₁ (Polynomial.C_injective (by simpa using sub_eq_zero.mp h))
  have hne2 : (toUni P).leadingCoeff * (toUni Q).leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP') (Polynomial.leadingCoeff_ne_zero.mpr hQ')
  exact mul_ne_zero hne1 hne2 hfac

/-- **핵심 정리 5 (`exists_nonzero_minor_2d_sheared` — 2차원 필터 전단 행렬식 비소멸)**:
`S`와 `S'`에 대해, 모든 `pt ∈ S'`가 `pt ∈ S`, `(pt.1 + 1, pt.2) ∈ S`, `i (pt.1 + 1, pt.2) = i pt`를 만족하고,
`S'` 위에서 총차수 `< D₀ + D₁`인 비영 다항식이 소멸할 수 없다면,
`range T ⊆ S`이고 `det (rectSheared2DMatrix D₀ D₁ α β₁ β₂ i T) ≠ 0`인 단사 `T : Row2D D₀ D₁ → ℕ × ℕ`이 존재한다! -/
theorem exists_nonzero_minor_2d_sheared {D₀ D₁ : ℕ}
    {α β₁ β₂ : ℚ} {i : ℕ × ℕ → ℤ} {S S' : Finset (ℕ × ℕ)}
    (hα0 : α ≠ 0) (hβ₁0 : β₁ ≠ 0) (hβ₁1 : β₁ ≠ 1) (hβ₂0 : β₂ ≠ 0)
    (hS'_sub : ∀ pt ∈ S', pt ∈ S)
    (hS'_succ : ∀ pt ∈ S', (pt.1 + 1, pt.2) ∈ S)
    (hS'_const : ∀ pt ∈ S', i (pt.1 + 1, pt.2) = i pt)
    (hpoly_zero : ∀ R : MvPolynomial (Fin 2) ℚ, R ≠ 0 → R.totalDegree < D₀ + D₁ →
      (∀ pt ∈ S', eval2Q (pt.1, pt.2) R = 0) → False) :
    ∃ T : Row2D D₀ D₁ → ℕ × ℕ,
      Function.Injective T ∧
      (∀ c, T c ∈ S) ∧
      (rectSheared2DMatrix D₀ D₁ α β₁ β₂ i T).det ≠ 0 := by
  let colVec : ℕ × ℕ → (Row2D D₀ D₁ → ℚ) := fun pt r =>
    match r with
    | Sum.inl k => (pt.1.choose k.1.1 : ℚ) * (pt.2.choose k.1.2 : ℚ)
    | Sum.inr k => (pt.1.choose k.1.1 : ℚ) * (pt.2.choose k.1.2 : ℚ) * α ^ i pt * β₁ ^ pt.1 * β₂ ^ pt.2
  have hspan : Submodule.span ℚ (colVec '' (S : Set (ℕ × ℕ))) = ⊤ := by
    by_contra hne
    set W := Submodule.span ℚ (colVec '' (S : Set (ℕ × ℕ)))
    obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
    have hW'_ne : W' ≠ ⊥ := by
      intro hbot
      have hsup : W ⊔ W' = ⊤ := hcomp.sup_eq_top
      rw [hbot, sup_bot_eq] at hsup
      exact hne hsup
    obtain ⟨w, hwW', hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'_ne
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Row2D D₀ D₁, w r₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    let proj : (Row2D D₀ D₁ → ℚ) →ₗ[ℚ] ℚ :=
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
    let c : Row2D D₀ D₁ → ℚ := fun r => proj (Pi.single r 1)
    have hc_ne : ∃ r : Row2D D₀ D₁, c r ≠ 0 := by
      by_contra hall; push Not at hall
      have hw_sum : w = ∑ r : Row2D D₀ D₁, w r • Pi.single r (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : proj w = 0 := by
        rw [hw_sum, map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [map_smul]; change w r • c r = 0; rw [hall r, smul_zero]
      exact hproj_w h0
    have hc_vanish : ∀ pt ∈ S, ∑ r : Row2D D₀ D₁, c r * colVec pt r = 0 := fun pt hpt => by
      have hmem : colVec pt ∈ W := Submodule.subset_span ⟨pt, hpt, rfl⟩
      have hvec : colVec pt = ∑ r : Row2D D₀ D₁, colVec pt r • Pi.single r (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : proj (colVec pt) = 0 := hproj_W _ hmem
      rw [hvec, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    -- 2변수 이항 다항식 `binom2D (k₁, k₂) := C(X₀, k₁) * C(X₁, k₂)`!
    let binom1 (v : Fin 2) (k : ℕ) : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.C ((k.factorial : ℚ)⁻¹) * ∏ t ∈ Finset.range k, (MvPolynomial.X v - MvPolynomial.C (t : ℚ))
    have hbinom1_eval : ∀ (v : Fin 2) (k : ℕ) (pt : ℕ × ℕ),
        eval2Q (pt.1, pt.2) (binom1 v k) = ((![pt.1, pt.2] v).choose k : ℚ) := fun v k pt => by
      dsimp only [binom1, eval2Q]
      rw [map_mul, MvPolynomial.eval_C, map_prod]
      have hprod' : ∀ n m : ℕ, ∏ t ∈ Finset.range m, ((n : ℚ) - (t : ℚ)) =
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
      have hsimp : ∏ t ∈ Finset.range k, MvPolynomial.eval ![(pt.1 : ℚ), (pt.2 : ℚ)]
            (MvPolynomial.X v - MvPolynomial.C (t : ℚ)) =
          ∏ t ∈ Finset.range k, ((![pt.1, pt.2] v : ℚ) - (t : ℚ)) :=
        Finset.prod_congr rfl fun t _ => by fin_cases v <;> simp
      rw [hsimp, hprod' (![pt.1, pt.2] v) k, Nat.choose_eq_descFactorial_div_factorial]
      have hdvd : k.factorial ∣ (![pt.1, pt.2] v).descFactorial k := Nat.factorial_dvd_descFactorial _ _
      have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [Nat.cast_div hdvd hfac_ne, inv_mul_eq_div]
    have hbinom1_deg : ∀ v k, (binom1 v k).totalDegree ≤ k := fun v k => by
      dsimp only [binom1]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (totalDegree_finset_prod_le (Finset.range k)
        (fun t : ℕ => (MvPolynomial.X v : MvPolynomial (Fin 2) ℚ) - MvPolynomial.C (t : ℚ))) ?_
      have hle1 : ∀ t ∈ Finset.range k,
          ((MvPolynomial.X v : MvPolynomial (Fin 2) ℚ) - MvPolynomial.C (t : ℚ)).totalDegree ≤ 1 := fun t _ =>
        le_trans (MvPolynomial.totalDegree_sub _ _)
          (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_C]; omega))
      exact le_trans (Finset.sum_le_sum hle1) (by simp)
    let binom2D (k : ℕ × ℕ) : MvPolynomial (Fin 2) ℚ := binom1 0 k.1 * binom1 1 k.2
    have hbinom2D_eval : ∀ k pt : ℕ × ℕ,
        eval2Q (pt.1, pt.2) (binom2D k) = (pt.1.choose k.1 : ℚ) * (pt.2.choose k.2 : ℚ) := fun k pt => by
      dsimp only [binom2D]; rw [eval2Q, map_mul]
      exact congrArg₂ (· * ·) (hbinom1_eval 0 k.1 pt) (hbinom1_eval 1 k.2 pt)
    have hbinom2D_deg : ∀ k : ℕ × ℕ, (binom2D k).totalDegree ≤ k.1 + k.2 := fun k =>
      le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hbinom1_deg 0 k.1) (hbinom1_deg 1 k.2))
    -- 선형독립성: `∑ k ∈ simplex2D D, a k * binom2D k = 0` ⇒ `∀ k, a k = 0`!
    -- 증명: `pt ∈ simplex2D D`에서의 평가값이 `(k₁ + k₂)` 귀납법으로 삼각행렬!
    have hbinom2D_li : ∀ (D : ℕ) (a : {k : ℕ × ℕ // k ∈ simplex2D D} → ℚ),
        (∑ k : {k // k ∈ simplex2D D}, MvPolynomial.C (a k) * binom2D k.1) = 0 →
        ∀ k, a k = 0 := by
      intro D a hsum
      have hstrong : ∀ s : ℕ, ∀ k : {k // k ∈ simplex2D D}, k.1.1 + k.1.2 = s → a k = 0 := by
        intro s
        induction s using Nat.strong_induction_on with
        | ind s ih =>
          intro k hks
          have hev := congrArg (eval2Q (k.1.1, k.1.2)) hsum
          simp only [eval2Q, map_zero, map_sum] at hev
          change ∑ j : {j // j ∈ simplex2D D}, eval2Q (k.1.1, k.1.2) (MvPolynomial.C (a j) * binom2D j.1) = 0 at hev
          rw [Finset.sum_eq_single k] at hev
          · rw [eval2Q, map_mul, MvPolynomial.eval_C] at hev
            change a k * eval2Q (k.1.1, k.1.2) (binom2D k.1) = 0 at hev
            rw [hbinom2D_eval, Nat.choose_self, Nat.choose_self] at hev
            simpa using hev
          · intro j _ hjk
            rw [eval2Q, map_mul, MvPolynomial.eval_C]
            change a j * eval2Q (k.1.1, k.1.2) (binom2D j.1) = 0
            rw [hbinom2D_eval]
            by_cases hlt : j.1.1 + j.1.2 < s
            · rw [ih (j.1.1 + j.1.2) hlt j rfl, zero_mul]
            · -- `j ≠ k`이고 `j₁ + j₂ ≥ k₁ + k₂`이므로 `k₁ < j₁ ∨ k₂ < j₂`, 즉 이항계수가 0!
              have hor : k.1.1 < j.1.1 ∨ k.1.2 < j.1.2 := by
                by_contra hnot; push Not at hnot
                exact hjk (Subtype.ext (Prod.ext (by omega) (by omega)))
              rcases hor with h1 | h2
              · simp [Nat.choose_eq_zero_of_lt h1]
              · simp [Nat.choose_eq_zero_of_lt h2]
          · intro h; exact absurd (Finset.mem_univ k) h
      intro k; exact hstrong (k.1.1 + k.1.2) k rfl
    let P : MvPolynomial (Fin 2) ℚ :=
      ∑ k : {k // k ∈ simplex2D D₀}, MvPolynomial.C (c (Sum.inl k)) * binom2D k.1
    let Q : MvPolynomial (Fin 2) ℚ :=
      ∑ k : {k // k ∈ simplex2D D₁}, MvPolynomial.C (c (Sum.inr k)) * binom2D k.1
    have hPQ_ne : P ≠ 0 ∨ Q ≠ 0 := by
      rcases hc_ne with ⟨r | r, hr⟩
      · left; intro h0; exact hr (hbinom2D_li D₀ (fun k => c (Sum.inl k)) h0 r)
      · right; intro h0; exact hr (hbinom2D_li D₁ (fun k => c (Sum.inr k)) h0 r)
    have hP_deg : P.totalDegree < D₀ ∨ P = 0 := by
      by_cases hD0 : D₀ = 0
      · right; subst hD0
        dsimp only [P]
        exact Finset.sum_eq_zero fun k _ => absurd (mem_simplex2D.mp k.2) (by omega)
      · left
        have hle : P.totalDegree ≤ D₀ - 1 := by
          refine totalDegree_finset_sum_le _ _ (D₀ - 1) fun k _ => ?_
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          have := mem_simplex2D.mp k.2
          exact le_trans (hbinom2D_deg k.1) (by omega)
        omega
    have hQ_deg : Q.totalDegree < D₁ ∨ Q = 0 := by
      by_cases hD1 : D₁ = 0
      · right; subst hD1
        dsimp only [Q]
        exact Finset.sum_eq_zero fun k _ => absurd (mem_simplex2D.mp k.2) (by omega)
      · left
        have hle : Q.totalDegree ≤ D₁ - 1 := by
          refine totalDegree_finset_sum_le _ _ (D₁ - 1) fun k _ => ?_
          refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          have := mem_simplex2D.mp k.2
          exact le_trans (hbinom2D_deg k.1) (by omega)
        omega
    have hPQ_eval : ∀ pt ∈ S,
        eval2Q (pt.1, pt.2) P + eval2Q (pt.1, pt.2) Q * α ^ i pt * β₁ ^ pt.1 * β₂ ^ pt.2 = 0 := by
      intro pt hpt
      have hv := hc_vanish pt hpt
      rw [Fintype.sum_sum_type] at hv
      have hP_ev : eval2Q (pt.1, pt.2) P = ∑ k : {k // k ∈ simplex2D D₀}, c (Sum.inl k) * colVec pt (Sum.inl k) := by
        dsimp only [P, eval2Q, colVec]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, MvPolynomial.eval_C]
        exact congrArg (c (Sum.inl k) * ·) (hbinom2D_eval k.1 pt)
      have hQ_ev : eval2Q (pt.1, pt.2) Q * α ^ i pt * β₁ ^ pt.1 * β₂ ^ pt.2 =
          ∑ k : {k // k ∈ simplex2D D₁}, c (Sum.inr k) * colVec pt (Sum.inr k) := by
        dsimp only [Q, eval2Q, colVec]
        rw [map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, MvPolynomial.eval_C]
        have h2 := hbinom2D_eval k.1 pt
        dsimp only [eval2Q] at h2
        rw [h2]; ring
      rw [hP_ev, hQ_ev]; exact hv
    by_cases hQ0 : Q = 0
    · have hP0 : P ≠ 0 := hPQ_ne.resolve_right (not_not.mpr hQ0)
      have hPd : P.totalDegree < D₀ + D₁ := by rcases hP_deg with h | h; omega; exact absurd h hP0
      refine hpoly_zero P hP0 hPd fun pt hpt => ?_
      have h := hPQ_eval pt (hS'_sub pt hpt)
      rw [hQ0] at h
      have hz : eval2Q (pt.1, pt.2) (0 : MvPolynomial (Fin 2) ℚ) = 0 := by simp [eval2Q]
      rw [hz, zero_mul, zero_mul, zero_mul, add_zero] at h
      exact h
    · by_cases hP0 : P = 0
      · have hQd : Q.totalDegree < D₀ + D₁ := by rcases hQ_deg with h | h; omega; exact absurd h hQ0
        refine hpoly_zero Q hQ0 hQd fun pt hpt => ?_
        have h := hPQ_eval pt (hS'_sub pt hpt)
        rw [hP0] at h
        have hz : eval2Q (pt.1, pt.2) (0 : MvPolynomial (Fin 2) ℚ) = 0 := by simp [eval2Q]
        rw [hz, zero_add] at h
        have hnz : α ^ i pt * (β₁ ^ pt.1 * β₂ ^ pt.2) ≠ 0 :=
          mul_ne_zero (zpow_ne_zero _ hα0) (mul_ne_zero (pow_ne_zero _ hβ₁0) (pow_ne_zero _ hβ₂0))
        rw [mul_assoc, mul_assoc] at h
        exact (mul_eq_zero.mp h).resolve_right hnz
      · let R := MvPolynomial.C β₁ * P * shift2D (1, 0) Q - shift2D (1, 0) P * Q
        have hR0 : R ≠ 0 := sheared_2d_elim_ne_zero hP0 hQ0 hβ₁1
        have hRdeg : R.totalDegree < D₀ + D₁ := by
          have hPd : P.totalDegree < D₀ := hP_deg.resolve_right hP0
          have hQd : Q.totalDegree < D₁ := hQ_deg.resolve_right hQ0
          have h1 : (MvPolynomial.C β₁ * P * shift2D (1, 0) Q).totalDegree ≤ P.totalDegree + Q.totalDegree := by
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [totalDegree_shift2D]
            refine Nat.add_le_add_right ?_ _
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
          have h2 : (shift2D (1, 0) P * Q).totalDegree ≤ P.totalDegree + Q.totalDegree := by
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [totalDegree_shift2D]
          have h3 : R.totalDegree ≤ P.totalDegree + Q.totalDegree :=
            le_trans (MvPolynomial.totalDegree_sub _ _) (max_le h1 h2)
          omega
        refine hpoly_zero R hR0 hRdeg fun pt hpt => ?_
        have h1 := hPQ_eval pt (hS'_sub pt hpt)
        have h2 := hPQ_eval (pt.1 + 1, pt.2) (hS'_succ pt hpt)
        rw [hS'_const pt hpt, pow_succ β₁ pt.1] at h2
        have hP1 : eval2Q (pt.1, pt.2) (shift2D (1, 0) P) = eval2Q ((pt.1 + 1 : ℕ), pt.2) P := by
          rw [eval2Q_shift2D]; simp [Nat.cast_add]
        have hQ1 : eval2Q (pt.1, pt.2) (shift2D (1, 0) Q) = eval2Q ((pt.1 + 1 : ℕ), pt.2) Q := by
          rw [eval2Q_shift2D]; simp [Nat.cast_add]
        have hR_ev : eval2Q (pt.1, pt.2) R =
            β₁ * eval2Q (pt.1, pt.2) P * eval2Q ((pt.1 + 1 : ℕ), pt.2) Q -
            eval2Q ((pt.1 + 1 : ℕ), pt.2) P * eval2Q (pt.1, pt.2) Q := by
          dsimp only [R]; rw [eval2Q, map_sub, map_mul, map_mul, map_mul, MvPolynomial.eval_C]
          change β₁ * eval2Q (pt.1, pt.2) P * eval2Q (pt.1, pt.2) (shift2D (1, 0) Q) -
              eval2Q (pt.1, pt.2) (shift2D (1, 0) P) * eval2Q (pt.1, pt.2) Q = _
          rw [hP1, hQ1]
        rw [hR_ev]
        have hfac : (β₁ * eval2Q (pt.1, pt.2) P * eval2Q ((pt.1 + 1 : ℕ), pt.2) Q -
            eval2Q ((pt.1 + 1 : ℕ), pt.2) P * eval2Q (pt.1, pt.2) Q) *
            (α ^ i pt * β₁ ^ pt.1 * β₂ ^ pt.2) = 0 := by
          linear_combination
            eval2Q ((pt.1 + 1 : ℕ), pt.2) Q * (α ^ i pt * β₁ ^ pt.1 * β₁ * β₂ ^ pt.2) * h1 -
            eval2Q (pt.1, pt.2) Q * (α ^ i pt * β₁ ^ pt.1 * β₂ ^ pt.2) * h2
        have hnz : α ^ i pt * β₁ ^ pt.1 * β₂ ^ pt.2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hα0) (pow_ne_zero _ hβ₁0)) (pow_ne_zero _ hβ₂0)
        exact (mul_eq_zero.mp hfac).resolve_right hnz
  -- Step 2: 기저 추출 (`exists_linearIndependent`)으로 정칙 `T : Row2D D₀ D₁ → ℕ × ℕ` 구성!
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℚ (colVec '' (S : Set (ℕ × ℕ)))
  rw [hspan] at hI_span
  have hI_fin : I.Finite := (Set.Finite.image colVec S.finite_toSet).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  have hI_card : Fintype.card I = Fintype.card (Row2D D₀ D₁) := by
    have hbasis : Module.Basis I ℚ (Row2D D₀ D₁ → ℚ) := Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_span])
    have h1 := Module.finrank_eq_card_basis hbasis
    rw [Module.finrank_pi] at h1
    simpa using h1.symm
  let e : Row2D D₀ D₁ ≃ I := Fintype.equivOfCardEq hI_card.symm
  have hchoose : ∀ c : Row2D D₀ D₁, ∃ pt ∈ S, colVec pt = (e c : Row2D D₀ D₁ → ℚ) := fun c =>
    hI_sub (e c).2
  choose T hT_mem hT_eq using hchoose
  have hT_inj : Function.Injective T := fun c₁ c₂ h => by
    have heq : (e c₁ : Row2D D₀ D₁ → ℚ) = (e c₂ : Row2D D₀ D₁ → ℚ) := by
      rw [← hT_eq c₁, ← hT_eq c₂, h]
    exact e.injective (Subtype.ext heq)
  have hM_det_ne : (rectSheared2DMatrix D₀ D₁ α β₁ β₂ i T).det ≠ 0 := by
    have hcols_li : LinearIndependent ℚ (fun c : Row2D D₀ D₁ => (rectSheared2DMatrix D₀ D₁ α β₁ β₂ i T)ᵀ c) := by
      have hfun : (fun c : Row2D D₀ D₁ => (rectSheared2DMatrix D₀ D₁ α β₁ β₂ i T)ᵀ c) =
          (fun c : Row2D D₀ D₁ => (e c : Row2D D₀ D₁ → ℚ)) := by
        funext c r
        rw [← hT_eq c]
        cases r <;> rfl
      rw [hfun]
      exact hI_li.comp e e.injective
    have hisUnit : IsUnit (rectSheared2DMatrix D₀ D₁ α β₁ β₂ i T)ᵀ :=
      Matrix.linearIndependent_row_iff_isUnit.mp hcols_li
    have hdetT : (rectSheared2DMatrix D₀ D₁ α β₁ β₂ i T)ᵀ.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hisUnit).ne_zero
    rwa [Matrix.det_transpose] at hdetT
  exact ⟨T, hT_inj, hT_mem, hM_det_ne⟩

/-! ## Section 5: 다중-소수 쌍둥이 쌍 `(\beta_1, \beta_2)` 비둘기집 구성 (`exists_multi_prime_twin_pair`) -/

/-- 보조: 소수 `p`가 유한곱 `∏ k ∈ S, f k`을 나누면 어떤 `k ∈ S`에 대해 `p ∣ f k`이다. -/
private lemma nat_prime_dvd_finset_prod' {ι : Type*} {p : ℕ} (hp : p.Prime)
    (S : Finset ι) (f : ι → ℕ) (hdvd : p ∣ ∏ k ∈ S, f k) :
    ∃ k ∈ S, p ∣ f k := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨k, hk, hkd⟩ := ih h2
      exact ⟨k, Finset.mem_insert_of_mem hk, hkd⟩

/-- 보조: 단조 증가 수열의 인접 차분 합은 끝점 차와 같다. -/
private lemma sum_adjacent_sub_eq {n : ℕ} (h : 1 ≤ n) (t : Fin n → ℕ)
    (hmono : ∀ i j : Fin n, i ≤ j → t i ≤ t j) :
    ∑ i : Fin (n - 1), (t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩) =
      t ⟨n - 1, by omega⟩ - t ⟨0, by omega⟩ := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hcast : m + 1 + 1 - 1 = m + 1 := by omega
      have hsum_split :
          ∑ i : Fin (m + 1), (t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩) =
            (∑ i : Fin m, (t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩)) +
              (t ⟨m + 1, by omega⟩ - t ⟨m, by omega⟩) := by
        exact Fin.sum_univ_castSucc (fun i : Fin (m + 1) => t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩)
      have hih : ∑ i : Fin m, (t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩) =
          t ⟨m, by omega⟩ - t ⟨0, by omega⟩ := by
        simpa using ih hm1 (fun i => t ⟨i.1, by omega⟩) (fun i j hij => hmono _ _ hij)
      have hsub1 : t ⟨0, by omega⟩ ≤ t ⟨m, by omega⟩ := hmono ⟨0, by omega⟩ ⟨m, by omega⟩ (by show 0 ≤ m; omega)
      have hsub2 : t ⟨m, by omega⟩ ≤ t ⟨m + 1, by omega⟩ := hmono ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (by show m ≤ m + 1; omega)
      have hgoal : ∑ i : Fin (m + 1), (t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩) =
          t ⟨m + 1, by omega⟩ - t ⟨0, by omega⟩ := by
        rw [hsum_split, hih]
        omega
      simpa using hgoal

/-- **핵심 정리 6 (`exists_multi_prime_twin_pair` — 비공명 다중-소수 쌍둥이 쌍 `(\beta_1, \beta_2)`)**:
공통 분모 `d₀ ∈ [Q/2, Q]`와 부호 반전 `s_flip ∈ {1, -1}`, 그리고 두 벡터 `v₁, v₂ : Fin s → ℤ`와
분자 `d₁, d₂ ∈ [Q/2, Q]`를 구성하여 다음을 동시에 만족한다:
1. `C₀ ≤ v₁(0)`, `ratio * v₁(0) ≤ v₂(0)`, `v₂(0) < U_cnt * C₀` (비공명 + 양의 기울기!),
2. 모든 `k`에 대해 `|v_t(k) - (v_t(0) / e(0)) * e(k)| ≤ 1 / B` (`t = 1, 2`),
3. `β_t := (∏ k, q_k^((s_flip * σ k) * v_t(k))) * d_t / d₀`는
   `β_t ≠ 0`, `β_t ≠ 1`, `QValGe p 0 β_t`, `QValGe p 0 β_t⁻¹`, `QValGe p 1 (β_t - 1)`을 만족한다! -/
theorem exists_multi_prime_twin_pair
    {p s U_cnt C₀ ratio B Q : ℕ} (hs : 1 ≤ s)
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    (hp : p.Prime)
    (hq_prime : ∀ k, (q k).Prime)
    (hq_inj : Function.Injective q)
    (hq_ne_p : ∀ k, q k ≠ p)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (he_pos : ∀ k, 1 ≤ e k)
    (hC0_pos : 1 ≤ C₀) (hratio_ge2 : 2 ≤ ratio) (hB_pos : 1 ≤ B)
    (hQ_ge2 : 2 ≤ Q) (hQ_lt_p : Q < p)
    (hpigeon : (2 * ratio + 1) * ((p - 1) * B ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2)) :
    ∃ (s_flip : ℤ) (v₁ v₂ : Fin s → ℤ) (d₀ d₁ d₂ : ℕ),
      (s_flip = 1 ∨ s_flip = -1) ∧
      Q / 2 ≤ d₀ ∧ d₀ ≤ Q ∧
      Q / 2 ≤ d₁ ∧ d₁ ≤ Q ∧
      Q / 2 ≤ d₂ ∧ d₂ ≤ Q ∧
      (C₀ : ℤ) ≤ v₁ ⟨0, hs⟩ ∧
      (ratio : ℤ) * v₁ ⟨0, hs⟩ ≤ v₂ ⟨0, hs⟩ ∧
      v₂ ⟨0, hs⟩ < ((U_cnt * C₀ : ℕ) : ℤ) ∧
      (∀ k : Fin s,
        |(v₁ k : ℝ) - ((v₁ ⟨0, hs⟩ : ℝ) / (e ⟨0, hs⟩ : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ)) ∧
      (∀ k : Fin s,
        |(v₂ k : ℝ) - ((v₂ ⟨0, hs⟩ : ℝ) / (e ⟨0, hs⟩ : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ)) ∧
      (let β₁ : ℚ := (∏ k : Fin s, (q k : ℚ) ^ ((s_flip * σ k) * v₁ k)) * (d₁ : ℚ) / (d₀ : ℚ)
       let β₂ : ℚ := (∏ k : Fin s, (q k : ℚ) ^ ((s_flip * σ k) * v₂ k)) * (d₂ : ℚ) / (d₀ : ℚ)
       β₁ ≠ 0 ∧ β₁ ≠ 1 ∧ QValGe p 0 β₁ ∧ QValGe p 0 β₁⁻¹ ∧ QValGe p 1 (β₁ - 1) ∧
       β₂ ≠ 0 ∧ β₂ ≠ 1 ∧ QValGe p 0 β₂ ∧ QValGe p 0 β₂⁻¹ ∧ QValGe p 1 (β₂ - 1)) := by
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
  have hdom_gt : Cod.card * (2 * ratio + 1) < Dom.card := by
    rw [hcod_card, Finset.card_product, Finset.card_range, Nat.mul_comm]
    exact lt_of_lt_of_le hpigeon (Nat.mul_le_mul_left U_cnt hD_card)
  -- Generalized Pigeonhole: find fiber `F` of size `≥ 2 * ratio + 2`!
  obtain ⟨y_fib, _, hy_big⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := f) (fun _ _ => Finset.mem_univ _) hdom_gt
  set F : Finset (ℕ × ℕ) := Dom.filter (fun x => f x = y_fib)
  have hF_card : 2 * ratio + 2 ≤ F.card := by omega
  have hF_sub : F ⊆ Dom := Finset.filter_subset _ _
  have hF_eq : ∀ x₁ ∈ F, ∀ x₂ ∈ F, resMap x₁ = resMap x₂ ∧ buckMap x₁.1 = buckMap x₂.1 := fun x₁ hx₁ x₂ hx₂ => by
    have h1 : f x₁ = f x₂ := (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
    have hd1 : x₁ ∈ Dom := hF_sub hx₁
    have hd2 : x₂ ∈ Dom := hF_sub hx₂
    dsimp only [f] at h1
    simp only [hd1, hd2, ↓reduceDIte] at h1
    rcases Prod.mk.inj h1 with ⟨hr, hb⟩
    exact ⟨congrArg Units.val hr, hb⟩
  -- `Prod.fst` is injective on `F` because `Q < p`!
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
  -- Sort the first coordinates `S_t := F.image Prod.fst` into a strictly increasing sequence `t_seq`!
  set S_t : Finset ℕ := F.image Prod.fst
  have hSt_card : 2 * ratio + 2 ≤ S_t.card := by
    rw [Finset.card_image_of_injOn hfst_inj]; exact hF_card
  set m_len : ℕ := S_t.card
  have hm_ge : 2 * ratio + 2 ≤ m_len := hSt_card
  let t_emb : Fin m_len ↪o ℕ := S_t.orderEmbOfFin rfl
  have ht_mem_St : ∀ i : Fin m_len, t_emb i ∈ S_t := fun i => Finset.orderEmbOfFin_mem S_t rfl i
  have hex_d : ∀ i : Fin m_len, ∃ d : ℕ, (t_emb i, d) ∈ F := fun i => by
    rcases Finset.mem_image.mp (ht_mem_St i) with ⟨⟨t', d⟩, hxF, ht'⟩
    dsimp only at ht'; subst ht'; exact ⟨d, hxF⟩
  choose d_seq hd_seq_mem using hex_d
  -- Pick the minimum consecutive gap `i_min : Fin (m_len - 1)`!
  let gap : Fin (m_len - 1) → ℕ := fun i => t_emb ⟨i.1 + 1, by omega⟩ - t_emb ⟨i.1, by omega⟩
  have hne_gap : (Finset.univ : Finset (Fin (m_len - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ gap hne_gap
  have hgap_pos : 1 ≤ gap i_min := by
    have hlt : t_emb ⟨i_min.1, by omega⟩ < t_emb ⟨i_min.1 + 1, by omega⟩ :=
      t_emb.strictMono (by show i_min.1 < i_min.1 + 1; omega)
    dsimp only [gap]; omega
  -- Sum of all gaps = `t_emb (m_len - 1) - t_emb 0 ≥ (m_len - 1) * gap i_min`!
  have hsum_gaps : ∑ i : Fin (m_len - 1), gap i =
      t_emb ⟨m_len - 1, by omega⟩ - t_emb ⟨0, by omega⟩ :=
    sum_adjacent_sub_eq (by omega) (fun i => t_emb i) (fun i j hij => t_emb.monotone hij)
  have hspan_ge : (m_len - 1) * gap i_min ≤ t_emb ⟨m_len - 1, by omega⟩ - t_emb ⟨0, by omega⟩ := by
    rw [← hsum_gaps]
    calc (m_len - 1) * gap i_min
        = ∑ _i : Fin (m_len - 1), gap i_min := by simp
      _ ≤ ∑ i : Fin (m_len - 1), gap i := Finset.sum_le_sum fun i _ => hi_min i (Finset.mem_univ i)
  have ht_le_0 : t_emb ⟨0, by omega⟩ ≤ t_emb ⟨i_min.1, by omega⟩ :=
    t_emb.monotone (by show 0 ≤ i_min.1; omega)
  have ht_le_1 : t_emb ⟨i_min.1, by omega⟩ ≤ t_emb ⟨i_min.1 + 1, by omega⟩ :=
    t_emb.monotone (by show i_min.1 ≤ i_min.1 + 1; omega)
  have ht_le_2 : t_emb ⟨i_min.1 + 1, by omega⟩ ≤ t_emb ⟨m_len - 1, by omega⟩ :=
    t_emb.monotone (by show i_min.1 + 1 ≤ m_len - 1; omega)
  have hboth_sum :
      (t_emb ⟨m_len - 1, by omega⟩ - t_emb ⟨i_min.1, by omega⟩) +
      (t_emb ⟨i_min.1 + 1, by omega⟩ - t_emb ⟨0, by omega⟩) ≥ m_len * gap i_min := by
    have heq : (t_emb ⟨m_len - 1, by omega⟩ - t_emb ⟨i_min.1, by omega⟩) +
        (t_emb ⟨i_min.1 + 1, by omega⟩ - t_emb ⟨0, by omega⟩) =
        (t_emb ⟨m_len - 1, by omega⟩ - t_emb ⟨0, by omega⟩) + gap i_min := by
      dsimp only [gap]; omega
    rw [heq]
    have hm_split : m_len * gap i_min = (m_len - 1) * gap i_min + gap i_min := by
      have : m_len = (m_len - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    omega
  -- Choose `(s_flip, ia, ib, ic)` so that `v₁(0) = C₀ * gap i_min ≥ C₀` and `v₂(0) ≥ ratio * v₁(0)`!
  have hchoose_abc : ∃ (s_flip : ℤ) (ia ib ic : Fin m_len),
      (s_flip = 1 ∨ s_flip = -1) ∧
      s_flip * ((t_emb ib : ℤ) - (t_emb ia : ℤ)) = (gap i_min : ℤ) ∧
      (ratio : ℤ) * (gap i_min : ℤ) ≤ s_flip * ((t_emb ic : ℤ) - (t_emb ia : ℤ)) ∧
      s_flip * ((t_emb ic : ℤ) - (t_emb ia : ℤ)) < (U_cnt : ℤ) := by
    have ht_lt_U : ∀ idx : Fin m_len, t_emb idx < U_cnt := fun idx =>
      Finset.mem_range.mp (Finset.mem_product.mp (hF_sub (hd_seq_mem idx))).1
    by_cases hright : ratio * gap i_min ≤ t_emb ⟨m_len - 1, by omega⟩ - t_emb ⟨i_min.1, by omega⟩
    · refine ⟨1, ⟨i_min.1, by omega⟩, ⟨i_min.1 + 1, by omega⟩, ⟨m_len - 1, by omega⟩,
        Or.inl rfl, ?_, ?_, ?_⟩
      · dsimp only [gap]; omega
      · omega
      · have := ht_lt_U ⟨m_len - 1, by omega⟩; omega
    · have hleft : ratio * gap i_min ≤ t_emb ⟨i_min.1 + 1, by omega⟩ - t_emb ⟨0, by omega⟩ := by
        have hm_mul : (2 * ratio + 2) * gap i_min ≤ m_len * gap i_min := Nat.mul_le_mul_right _ hm_ge
        have hdist : (2 * ratio + 2) * gap i_min = 2 * (ratio * gap i_min) + 2 * gap i_min := by ring
        omega
      refine ⟨-1, ⟨i_min.1 + 1, by omega⟩, ⟨i_min.1, by omega⟩, ⟨0, by omega⟩,
        Or.inr rfl, ?_, ?_, ?_⟩
      · dsimp only [gap]; omega
      · omega
      · have := ht_lt_U ⟨i_min.1 + 1, by omega⟩; omega
  obtain ⟨s_flip, ia, ib, ic, hs_flip, hgap_b, hgap_c_lo, hgap_c_hi⟩ := hchoose_abc
  have hs_sq : s_flip * s_flip = 1 := by rcases hs_flip with rfl | rfl <;> norm_num
  -- Shared helper: given any `ix : Fin m_len` with `1 ≤ s_flip * (t_emb ix - t_emb ia)`,
  -- verify bucket bound + `β ≠ 0, β ≠ 1, QValGe p 0 β, QValGe p 0 β⁻¹, QValGe p 1 (β - 1)`!
  set ua : ℕ := t_emb ia * C₀
  set da : ℕ := d_seq ia
  have hda_mem : da ∈ D_set := (Finset.mem_product.mp (hF_sub (hd_seq_mem ia))).2
  rcases Finset.mem_filter.mp hda_mem with ⟨hda_Icc, hq0_ndvd_da⟩
  rcases Finset.mem_Icc.mp hda_Icc with ⟨hda_lo, hda_hi⟩
  have hda_pos : 0 < da := by omega
  have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_prime k).ne_zero
  have hp_ndvd_q : ∀ k : Fin s, ¬ p ∣ q k := fun k hd =>
    hq_ne_p k ((Nat.prime_dvd_prime_iff_eq hp (hq_prime k)).mp hd).symm
  have hQ0_prod : ∀ e_vec : Fin s → ℤ, QValGe p 0 (∏ k : Fin s, (q k : ℚ) ^ (e_vec k)) := fun e_vec => by
    have h1 : QValGe p (∑ _k : Fin s, 0) (∏ k : Fin s, (q k : ℚ) ^ (e_vec k)) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin s)) ?_ ?_
      · simp only [Finset.prod_empty, Finset.sum_empty]; exact QValGe_nat p hp 1
      · intro k S_f hk ih
        rw [Finset.prod_insert hk, Finset.sum_insert hk, Nat.zero_add]
        have hzk : QValGe p 0 ((q k : ℚ) ^ (e_vec k)) := by
          cases hzk' : e_vec k with
          | ofNat n =>
            rw [Int.ofNat_eq_natCast, zpow_natCast]
            simpa using QValGe_pow hp (QValGe_nat p hp (q k)) n
          | negSucc n =>
            rw [zpow_negSucc, ← inv_pow]
            have hqinv : QValGe p 0 (q k : ℚ)⁻¹ := ⟨1, q k, hp_ndvd_q k, (hq_prime k).pos, by simp⟩
            simpa using QValGe_pow hp hqinv (n + 1)
        simpa using QValGe_mul hp hzk ih
    simpa using h1
  have hbranch : ∀ (ix : Fin m_len),
      (1 : ℤ) ≤ s_flip * ((t_emb ix : ℤ) - (t_emb ia : ℤ)) →
      let ux : ℕ := t_emb ix * C₀
      let dx : ℕ := d_seq ix
      let v : Fin s → ℤ := fun k => s_flip * ((u_fn ux k : ℤ) - (u_fn ua k : ℤ))
      let β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ ((s_flip * σ k) * v k)) * (dx : ℚ) / (da : ℚ)
      Q / 2 ≤ dx ∧ dx ≤ Q ∧
      v k0 = s_flip * ((t_emb ix : ℤ) - (t_emb ia : ℤ)) * (C₀ : ℤ) ∧
      (∀ k : Fin s, |(v k : ℝ) - ((v k0 : ℝ) / (e0 : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ)) ∧
      β ≠ 0 ∧ β ≠ 1 ∧ QValGe p 0 β ∧ QValGe p 0 β⁻¹ ∧ QValGe p 1 (β - 1) := by
    intro ix hpos_t
    set ux : ℕ := t_emb ix * C₀
    set dx : ℕ := d_seq ix
    let v : Fin s → ℤ := fun k => s_flip * ((u_fn ux k : ℤ) - (u_fn ua k : ℤ))
    set β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ ((s_flip * σ k) * v k)) * (dx : ℚ) / (da : ℚ)
    have hdx_mem : dx ∈ D_set := (Finset.mem_product.mp (hF_sub (hd_seq_mem ix))).2
    rcases Finset.mem_filter.mp hdx_mem with ⟨hdx_Icc, hq0_ndvd_dx⟩
    rcases Finset.mem_Icc.mp hdx_Icc with ⟨hdx_lo, hdx_hi⟩
    have hdx_pos : 0 < dx := by omega
    have hres_buck := hF_eq (t_emb ix, dx) (hd_seq_mem ix) (t_emb ia, da) (hd_seq_mem ia)
    have hres_eq : resMap (t_emb ix, dx) = resMap (t_emb ia, da) := hres_buck.1
    have hbuck_eq : buckMap (t_emb ix) = buckMap (t_emb ia) := hres_buck.2
    have hv0_eq : v k0 = s_flip * ((t_emb ix : ℤ) - (t_emb ia : ℤ)) * (C₀ : ℤ) := by
      dsimp only [v]; rw [hu_fn_0, hu_fn_0]; dsimp only [ux, ua]; push_cast; ring
    have hv0_pos : (1 : ℤ) ≤ v k0 := by
      rw [hv0_eq]; nlinarith [hpos_t, (by exact_mod_cast hC0_pos : (1 : ℤ) ≤ C₀)]
    -- Bucket bound!
    have hbuck_bd : ∀ k : Fin s,
        |(v k : ℝ) - ((v k0 : ℝ) / (e0 : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ) := fun k => by
      by_cases hk0 : k = k0
      · subst hk0
        have he0_ne : (e0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he0_pos.ne'
        rw [div_mul_cancel₀ _ he0_ne, sub_self, abs_zero]; positivity
      · have hk_pos : 1 ≤ k.1 := by
          by_contra h0; exact hk0 (Fin.ext (by dsimp only [k0]; omega))
        let j : Fin (s - 1) := ⟨k.1 - 1, by have := k.2; omega⟩
        have hj_eq : (⟨j.1 + 1, by omega⟩ : Fin s) = k := Fin.ext (by dsimp only [j]; omega)
        have hb_eq : (B * ((ux * e k) % e0)) / e0 = (B * ((ua * e k) % e0)) / e0 := by
          have h1 := congrArg (fun g => (g j).1) hbuck_eq
          dsimp only [buckMap] at h1
          rwa [hj_eq] at h1
        set rx : ℕ := (ux * e k) % e0
        set ra : ℕ := (ua * e k) % e0
        have hdivx : (u_fn ux k : ℝ) * (e0 : ℝ) + (rx : ℝ) = (ux : ℝ) * (e k : ℝ) := by
          have hnat := Nat.div_add_mod (ux * e k) e0
          have hnat' : (u_fn ux k) * e0 + rx = ux * e k := by dsimp only [u_fn, rx]; linarith only [hnat]
          exact_mod_cast hnat'
        have hdiva : (u_fn ua k : ℝ) * (e0 : ℝ) + (ra : ℝ) = (ua : ℝ) * (e k : ℝ) := by
          have hnat := Nat.div_add_mod (ua * e k) e0
          have hnat' : (u_fn ua k) * e0 + ra = ua * e k := by dsimp only [u_fn, ra]; linarith only [hnat]
          exact_mod_cast hnat'
        have he0_rpos : (0 : ℝ) < (e0 : ℝ) := by exact_mod_cast he0_pos
        have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
        have hdiff_eq : (v k : ℝ) - ((v k0 : ℝ) / (e0 : ℝ)) * (e k : ℝ) =
            (s_flip : ℝ) * (((ra : ℝ) - (rx : ℝ)) / (e0 : ℝ)) := by
          have hv_r : (v k : ℝ) = (s_flip : ℝ) * ((u_fn ux k : ℝ) - (u_fn ua k : ℝ)) := by
            dsimp only [v]; push_cast; ring
          have hv0_r : (v k0 : ℝ) = (s_flip : ℝ) * ((ux : ℝ) - (ua : ℝ)) := by
            rw [hv0_eq]; dsimp only [ux, ua]; push_cast; ring
          rw [hv_r, hv0_r]
          field_simp [he0_rpos.ne']
          have hlin : ((u_fn ux k : ℝ) - (u_fn ua k : ℝ)) * (e0 : ℝ) - ((ux : ℝ) - (ua : ℝ)) * (e k : ℝ) =
              (ra : ℝ) - (rx : ℝ) := by linarith only [hdivx, hdiva]
          linear_combination (s_flip : ℝ) * hlin
        have hs_abs : |(s_flip : ℝ)| = 1 := by rcases hs_flip with rfl | rfl <;> norm_num
        rw [hdiff_eq, abs_mul, hs_abs, one_mul, abs_div, abs_of_pos he0_rpos,
            div_le_div_iff₀ he0_rpos hB_rpos]
        have hBr_diff : |(B : ℝ) * ((ra : ℝ) - (rx : ℝ))| ≤ (e0 : ℝ) := by
          set b : ℕ := (B * rx) / e0
          have hb1_lo : b * e0 ≤ B * rx := Nat.div_mul_le_self (B * rx) e0
          have hb1_hi : B * rx < (b + 1) * e0 := by
            have h := Nat.lt_div_mul_add (a := B * rx) he0_pos
            calc B * rx < b * e0 + e0 := h
              _ = (b + 1) * e0 := by ring
          have hb2_lo : b * e0 ≤ B * ra := by rw [hb_eq]; exact Nat.div_mul_le_self (B * ra) e0
          have hb2_hi : B * ra < (b + 1) * e0 := by
            have h := Nat.lt_div_mul_add (a := B * ra) he0_pos
            rw [← hb_eq] at h
            calc B * ra < b * e0 + e0 := h
              _ = (b + 1) * e0 := by ring
          rw [abs_le]
          have h1 : ((b * e0 : ℕ) : ℝ) ≤ (B : ℝ) * (rx : ℝ) := by exact_mod_cast hb1_lo
          have h2 : (B : ℝ) * (rx : ℝ) < (((b + 1) * e0 : ℕ) : ℝ) := by exact_mod_cast hb1_hi
          have h3 : ((b * e0 : ℕ) : ℝ) ≤ (B : ℝ) * (ra : ℝ) := by exact_mod_cast hb2_lo
          have h4 : (B : ℝ) * (ra : ℝ) < (((b + 1) * e0 : ℕ) : ℝ) := by exact_mod_cast hb2_hi
          push_cast at h1 h2 h3 h4
          constructor <;> linarith only [h1, h2, h3, h4]
        rw [abs_mul, abs_of_pos hB_rpos] at hBr_diff
        linarith only [hBr_diff]
    -- Exponent simplification: `(s_flip * σ k) * v k = σ k * (u_fn ux k - u_fn ua k)`!
    let ev : Fin s → ℤ := fun k => (s_flip * σ k) * v k
    have hev_eq : ∀ k : Fin s, ev k = σ k * ((u_fn ux k : ℤ) - (u_fn ua k : ℤ)) := fun k => by
      dsimp only [ev, v]
      calc (s_flip * σ k) * (s_flip * ((u_fn ux k : ℤ) - (u_fn ua k : ℤ)))
          = (s_flip * s_flip) * (σ k * ((u_fn ux k : ℤ) - (u_fn ua k : ℤ))) := by ring
        _ = σ k * ((u_fn ux k : ℤ) - (u_fn ua k : ℤ)) := by rw [hs_sq, one_mul]
    have hdx_ne0 : (dx : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdx_pos.ne'
    have hda_ne0 : (da : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hda_pos.ne'
    have hβ_ne0 : β ≠ 0 := by
      dsimp only [β]
      refine div_ne_zero (mul_ne_zero ?_ hdx_ne0) hda_ne0
      exact Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_ne0 k)
    -- Split `β = Num / Den` in `ℕ`:
    set posS := Finset.univ.filter (fun k : Fin s => 0 ≤ ev k)
    set negS := Finset.univ.filter (fun k : Fin s => ¬ 0 ≤ ev k)
    set Num : ℕ := (∏ k ∈ posS, (q k) ^ (ev k).natAbs) * dx
    set Den : ℕ := (∏ k ∈ negS, (q k) ^ (ev k).natAbs) * da
    have hDen_pos : 0 < Den := Nat.mul_pos (Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _) hda_pos
    have hDen_ne0 : (Den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDen_pos.ne'
    have hβ_eq_ND : β = (Num : ℚ) / (Den : ℚ) := by
      dsimp only [β, Num, Den]
      have hprod_split : (∏ k : Fin s, (q k : ℚ) ^ (ev k)) =
          (∏ k ∈ posS, (q k : ℚ) ^ (ev k).natAbs) /
          (∏ k ∈ negS, (q k : ℚ) ^ (ev k).natAbs) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => 0 ≤ ev k)]
        have hpos_eq : ∏ k ∈ posS, (q k : ℚ) ^ (ev k) = ∏ k ∈ posS, (q k : ℚ) ^ (ev k).natAbs :=
          Finset.prod_congr rfl fun k hk => by
            rw [← zpow_natCast, Int.natAbs_of_nonneg (Finset.mem_filter.mp hk).2]
        have hneg_eq : ∏ k ∈ negS, (q k : ℚ) ^ (ev k) = (∏ k ∈ negS, (q k : ℚ) ^ (ev k).natAbs)⁻¹ := by
          rw [← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun k hk => ?_
          have hlt : ev k < 0 := Int.not_le.mp (Finset.mem_filter.mp hk).2
          rw [← zpow_natCast, ← _root_.zpow_neg]; congr 1; omega
        rw [hpos_eq, hneg_eq, div_eq_mul_inv]
      change (∏ k : Fin s, (q k : ℚ) ^ (ev k)) * (dx : ℚ) / (da : ℚ) = _
      rw [hprod_split]; push_cast; ring
    have hβ_ne1 : β ≠ 1 := by
      intro hβ1
      have hND_eq : Num = Den := by
        rw [hβ_eq_ND, div_eq_one_iff_eq hDen_ne0] at hβ1
        exact_mod_cast hβ1
      have hq0_dvd_iff : ∀ (S_sub : Finset (Fin s)) (d : ℕ), ¬ q k0 ∣ d →
          (q k0 ∣ (∏ k ∈ S_sub, (q k) ^ (ev k).natAbs) * d ↔
           ∃ k ∈ S_sub, k = k0 ∧ 0 < (ev k).natAbs) := fun S_sub d hnd => by
        constructor
        · intro hdvd
          have hdvd_prod : q k0 ∣ ∏ k ∈ S_sub, (q k) ^ (ev k).natAbs :=
            ((hq_prime k0).dvd_mul.mp hdvd).resolve_right hnd
          obtain ⟨k, hk, hkdvd⟩ :=
            nat_prime_dvd_finset_prod' (hq_prime k0) S_sub (fun k => (q k) ^ (ev k).natAbs) hdvd_prod
          have hq0_dvd_qk : q k0 ∣ q k := (hq_prime k0).dvd_of_dvd_pow hkdvd
          have hkeq : k = k0 := hq_inj ((Nat.prime_dvd_prime_iff_eq (hq_prime k0) (hq_prime k)).mp hq0_dvd_qk).symm
          have hexp_pos : 0 < (ev k).natAbs := by
            by_contra h0; have he0' : (ev k).natAbs = 0 := by omega
            rw [he0', pow_zero] at hkdvd; exact (hq_prime k0).not_dvd_one hkdvd
          exact ⟨k, hk, hkeq, hexp_pos⟩
        · rintro ⟨k, hk, rfl, hexp⟩
          refine dvd_mul_of_dvd_left (dvd_trans ?_ (Finset.dvd_prod_of_mem _ hk)) d
          exact dvd_pow_self (q k0) hexp.ne'
      have hexp0_pos : 0 < (ev k0).natAbs := by
        dsimp only [ev]
        rcases hs_flip with h1 | h1 <;> rcases hσ k0 with h2 | h2 <;> rw [h1, h2] <;> omega
      by_cases hpos0 : 0 ≤ ev k0
      · have hdvd_N : q k0 ∣ Num :=
          (hq0_dvd_iff posS dx hq0_ndvd_dx).mpr ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos0⟩, rfl, hexp0_pos⟩
        rw [hND_eq] at hdvd_N
        obtain ⟨k, hk, rfl, _⟩ := (hq0_dvd_iff negS da hq0_ndvd_da).mp hdvd_N
        exact (Finset.mem_filter.mp hk).2 hpos0
      · have hdvd_D : q k0 ∣ Den :=
          (hq0_dvd_iff negS da hq0_ndvd_da).mpr ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos0⟩, rfl, hexp0_pos⟩
        rw [← hND_eq] at hdvd_D
        obtain ⟨k, hk, rfl, _⟩ := (hq0_dvd_iff posS dx hq0_ndvd_dx).mp hdvd_D
        exact hpos0 (Finset.mem_filter.mp hk).2
    have hp_ndvd_dx : ¬ p ∣ dx := Nat.not_dvd_of_pos_of_lt hdx_pos (lt_of_le_of_lt hdx_hi hQ_lt_p)
    have hp_ndvd_da : ¬ p ∣ da := Nat.not_dvd_of_pos_of_lt hda_pos (lt_of_le_of_lt hda_hi hQ_lt_p)
    have hβ0 : QValGe p 0 β := by
      dsimp only [β]; rw [div_eq_mul_inv]
      have h1 := QValGe_mul hp (hQ0_prod ev) (QValGe_nat p hp dx)
      have hda_inv : QValGe p 0 (da : ℚ)⁻¹ := ⟨1, da, hp_ndvd_da, hda_pos, by simp⟩
      simpa using QValGe_mul hp h1 hda_inv
    have hβinv0 : QValGe p 0 β⁻¹ := by
      have hinv_eq : β⁻¹ = (∏ k : Fin s, (q k : ℚ) ^ (-(ev k))) * (da : ℚ) / (dx : ℚ) := by
        dsimp only [β]
        rw [inv_div, div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib]
        have hneg : ∏ k : Fin s, ((q k : ℚ) ^ (ev k))⁻¹ = ∏ k : Fin s, (q k : ℚ) ^ (-(ev k)) :=
          Finset.prod_congr rfl fun k _ => (_root_.zpow_neg _ _).symm
        change (da : ℚ) * ((∏ k : Fin s, ((q k : ℚ) ^ (ev k))⁻¹) * (dx : ℚ)⁻¹) = _
        rw [hneg]; ring
      rw [hinv_eq, div_eq_mul_inv]
      have h1 := QValGe_mul hp (hQ0_prod (fun k => -(ev k))) (QValGe_nat p hp da)
      have hdx_inv : QValGe p 0 (dx : ℚ)⁻¹ := ⟨1, dx, hp_ndvd_dx, hdx_pos, by simp⟩
      simpa using QValGe_mul hp h1 hdx_inv
    have hβ1 : QValGe p 1 (β - 1) := by
      have hp_ndvd_Den : ¬ p ∣ Den := fun hd =>
        (hp.dvd_mul.mp hd).elim
          (fun hprod => by
            obtain ⟨k, _, hkdvd⟩ :=
              nat_prime_dvd_finset_prod' hp negS (fun k => (q k) ^ (ev k).natAbs) hprod
            exact hp_ndvd_q k (hp.dvd_of_dvd_pow hkdvd))
          hp_ndvd_da
      have hND_zmod : (Num : ZMod p) = (Den : ZMod p) := by
        have hratio : (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (ev k)) * (dx : ZMod p) = (da : ZMod p) := by
          have hproda_unit : IsUnit (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn ua k : ℤ))) :=
            isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_unit k).ne_zero)
          refine hproda_unit.mul_left_cancel ?_
          have hmul_prod :
              (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn ua k : ℤ))) *
              (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (ev k)) =
              ∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn ux k : ℤ)) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => ?_
            rw [← zpow_add₀ (Units.ne_zero _), hev_eq k]
            congr 1; ring
          calc (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn ua k : ℤ))) *
                ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (ev k)) * (dx : ZMod p))
              = ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn ua k : ℤ))) *
                  (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (ev k))) * (dx : ZMod p) := by ring
            _ = resMap (t_emb ix, dx) := by rw [hmul_prod]
            _ = resMap (t_emb ia, da) := hres_eq
        have hmul_neg := congrArg (fun z : ZMod p => z * ∏ k ∈ negS, (q k : ZMod p) ^ (ev k).natAbs) hratio
        dsimp only [Num, Den]; push_cast
        have hLHS : ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (ev k)) * (dx : ZMod p)) *
            (∏ k ∈ negS, (q k : ZMod p) ^ (ev k).natAbs) =
            (∏ k ∈ posS, (q k : ZMod p) ^ (ev k).natAbs) * (dx : ZMod p) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => 0 ≤ ev k)]
          have hpos_eq : ∏ k ∈ posS, ((hq_unit k).unit : ZMod p) ^ (ev k) =
              ∏ k ∈ posS, (q k : ZMod p) ^ (ev k).natAbs :=
            Finset.prod_congr rfl fun k hk => by
              rw [← zpow_natCast, Int.natAbs_of_nonneg (Finset.mem_filter.mp hk).2]; simp
          have hneg_cancel : (∏ k ∈ negS, ((hq_unit k).unit : ZMod p) ^ (ev k)) *
              (∏ k ∈ negS, (q k : ZMod p) ^ (ev k).natAbs) = 1 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun k hk => ?_
            have hlt : ev k < 0 := Int.not_le.mp (Finset.mem_filter.mp hk).2
            have hcast : ((hq_unit k).unit : ZMod p) = (q k : ZMod p) := by simp
            rw [hcast, ← zpow_natCast, ← zpow_add₀ (hq_unit k).ne_zero]
            have hzero : ev k + ((ev k).natAbs : ℤ) = 0 := by omega
            rw [hzero, zpow_zero]
          calc _ = (∏ k ∈ posS, ((hq_unit k).unit : ZMod p) ^ (ev k)) * (dx : ZMod p) *
                  ((∏ k ∈ negS, ((hq_unit k).unit : ZMod p) ^ (ev k)) *
                    (∏ k ∈ negS, (q k : ZMod p) ^ (ev k).natAbs)) := by ring
            _ = (∏ k ∈ posS, (q k : ZMod p) ^ (ev k).natAbs) * (dx : ZMod p) := by
                rw [hpos_eq, hneg_cancel, mul_one]
        rw [hLHS] at hmul_neg
        rw [hmul_neg]; ring
      have hp_dvd_sub : (p : ℤ) ∣ ((Num : ℤ) - (Den : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hND_zmod, sub_self]
      obtain ⟨t, ht⟩ := hp_dvd_sub
      refine ⟨t, Den, hp_ndvd_Den, hDen_pos, ?_⟩
      rw [hβ_eq_ND]
      have hsub_q : ((Num : ℚ) - (Den : ℚ)) = (p : ℚ) * (t : ℚ) := by
        have hcast : (((Num : ℤ) - (Den : ℤ) : ℤ) : ℚ) = (((p : ℤ) * t : ℤ) : ℚ) := by rw [ht]
        push_cast at hcast; exact hcast
      rw [pow_one, div_sub_one hDen_ne0, hsub_q]
    exact ⟨hdx_lo, hdx_hi, hv0_eq, hbuck_bd, hβ_ne0, hβ_ne1, hβ0, hβinv0, hβ1⟩
  -- Apply `hbranch` to `ib` and `ic`!
  have hpos_b : (1 : ℤ) ≤ s_flip * ((t_emb ib : ℤ) - (t_emb ia : ℤ)) := by omega
  have hpos_c : (1 : ℤ) ≤ s_flip * ((t_emb ic : ℤ) - (t_emb ia : ℤ)) := by
    have hrat2 : (2 : ℤ) ≤ (ratio : ℤ) := by exact_mod_cast hratio_ge2
    have hgap1 : (1 : ℤ) ≤ (gap i_min : ℤ) := by exact_mod_cast hgap_pos
    nlinarith only [hgap_c_lo, hrat2, hgap1]
  obtain ⟨hdb_lo, hdb_hi, hv1_0, hbuck1, hβ1_ne0, hβ1_ne1, hβ1_0, hβ1_inv0, hβ1_1⟩ := hbranch ib hpos_b
  obtain ⟨hdc_lo, hdc_hi, hv2_0, hbuck2, hβ2_ne0, hβ2_ne1, hβ2_0, hβ2_inv0, hβ2_1⟩ := hbranch ic hpos_c
  refine ⟨s_flip,
    fun k => s_flip * ((u_fn (t_emb ib * C₀) k : ℤ) - (u_fn ua k : ℤ)),
    fun k => s_flip * ((u_fn (t_emb ic * C₀) k : ℤ) - (u_fn ua k : ℤ)),
    da, d_seq ib, d_seq ic,
    hs_flip, hda_lo, hda_hi, hdb_lo, hdb_hi, hdc_lo, hdc_hi, ?_, ?_, ?_,
    hbuck1, hbuck2, hβ1_ne0, hβ1_ne1, hβ1_0, hβ1_inv0, hβ1_1,
    hβ2_ne0, hβ2_ne1, hβ2_0, hβ2_inv0, hβ2_1⟩
  · -- `(C₀ : ℤ) ≤ v₁ k0`
    rw [hv1_0, hgap_b]
    have hg1 : (1 : ℤ) ≤ (gap i_min : ℤ) := by exact_mod_cast hgap_pos
    have hc1 : (0 : ℤ) ≤ (C₀ : ℤ) := Nat.cast_nonneg C₀
    nlinarith only [hg1, hc1]
  · -- `(ratio : ℤ) * v₁ k0 ≤ v₂ k0`
    rw [hv1_0, hv2_0, hgap_b]
    have hc0 : (0 : ℤ) ≤ (C₀ : ℤ) := Nat.cast_nonneg C₀
    nlinarith only [hgap_c_lo, hc0]
  · -- `v₂ k0 < U_cnt * C₀`
    rw [hv2_0]
    push_cast
    have hc_pos : (0 : ℤ) < (C₀ : ℤ) := by exact_mod_cast hC0_pos
    nlinarith only [hgap_c_hi, hc_pos]

end ShearedBezout2DEngine

end AbcResearch
