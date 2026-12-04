import Mathlib
import AbcResearch.Baker.ZeroLogBNPadicBaker
import AbcResearch.Core.BesicovitchAndHermite

/-!
# 모듈 43: 무-$(\log B)^n$ 전역 아르키메데스 $n$-로그 Baker 정리 (`ZeroLogBNArchimedeanBaker`)

이 모듈은 모듈 39C2 (`TorusMultiplicityEstimate`) + 모듈 40 (`ZeroLogBNPadicBaker`)의
전역 다중도 추정 및 격자 기하학 엔진에, 본 모듈에서 독창적으로 구축하는
**아르키메데스 슬랩-에르미트 배가 엔진(Archimedean Slab-Hermite Doubling Engine)**을 결합하여,
$(\log B)^n$ 인수가 **완전히 소멸**한 날카로운 전역 아르키메데스 $n$-로그 Baker 정리를
`sorry` / `admit` / 커스텀 `axiom` 없이 증명한다:

$$-\log\left|\sum_{i : \operatorname{Fin} n} (b_i : \mathbb{R}) \log(q_i : \mathbb{R})\right|
  \le 2^{260 n + 100} \cdot n^n \cdot (\log(n + 2))^{4 n} \cdot \Omega \cdot
    \bigl(\log(\Omega B + 2) + n + 2\bigr)^3.$$

## 핵심 돌파 아이디어 — 아르키메데스 슬랩 쌍대성 (Archimedean Slab Duality)
$p$-진 모듈 40에서 `congLattice` (지수 $p^{k_0} \approx e^{100 n}$, 수렴반경 $p^{k_{\mathrm{eff}}} \ge e^{100 n}$)가
수행했던 역할을, 아르키메데스 측에서는 **1차원 초평면 슬랩 비둘기집 절단**:
$$\left|\sum_{i=1}^n \lambda_i \log q_i\right| \le e^{-100 n} \cdot U$$
(부피 손실 $O(n e^{100 n}) = C^n$만으로, $n^n$ 손실 0!)으로 완벽히 대체한다.
그러면 순수 실해석학 에르미트–롤 배가(`hermite_interp_bound_double`)에서
$((4 H)^{H \Delta} / (H \Delta)!) \cdot (e^{-100 n} U)^{H \Delta} \le e^{-100 n H \Delta}$가
분모 소거 인자 $Q_{\mathrm{shift}}(2 H) \le e^{O(n \sqrt{\log n} H U)}$를 단숨에 압도하여
$H \mapsto 2 H$ 배가가 $p$-진과 1:1 대칭으로 성립한다!
-/

namespace AbcResearch

open Finset Matrix

/-! ## Section 1: 전역 최소 부분격자, 1차원 슬랩 비둘기집 절단, 계수-1 아르키메데스 하계 -/

section ArchimedeanSlabAndRankOne

/-- **정리 43.1 (`exists_global_min_sublattice_full`)**:
`n ≥ 1`, 양의 가중치 `w : Fin n → ℕ`, 비영 정수 벡터 `b : Fin n → ℤ`에 대해,
`b`를 포함하는 $\mathbb{Z}^n$의 모든 유한 계수 부분격자 `A : Matrix (Fin r) (Fin n) ℤ` 중
`weightedCovolSq w A`를 **전역 최소화**하는 `(r_star, A_star, C_star)`가 존재하며:
1. `1 ≤ r_star ≤ n`, `A_star`는 `ℚ`-선형독립, `b`는 `A_star` 행들의 정수 일차결합(`b = ∑ u, c u • A_star u`),
2. `1 ≤ C_star ≤ (∏ i, w i)^2`,
3. `b`를 `ℚ`-행공간에 포함하는 임의의 선형독립 `A' : Matrix (Fin j) (Fin n) ℤ`에 대해
   `C_star ≤ weightedCovolSq w A'`! -/
theorem exists_global_min_sublattice_full {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {b : Fin n → ℤ} (hb : b ≠ 0) :
    ∃ (r_star : ℕ) (A_star : Matrix (Fin r_star) (Fin n) ℤ) (C_star : ℕ),
      (1 ≤ r_star ∧ r_star ≤ n ∧
        LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)) ∧
        (∃ c : Fin r_star → ℤ, b = ∑ u : Fin r_star, c u • A_star u)) ∧
      C_star = weightedCovolSq w A_star ∧
      1 ≤ C_star ∧
      C_star ≤ (∏ i : Fin n, w i) ^ 2 ∧
      ∀ (j : ℕ) (A' : Matrix (Fin j) (Fin n) ℤ),
        1 ≤ j → j ≤ n →
        LinearIndependent ℚ (fun a : Fin j => fun i : Fin n => (A' a i : ℚ)) →
        (∃ q : Fin j → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ a : Fin j, q a * (A' a i : ℚ)) →
        C_star ≤ weightedCovolSq w A' := by
  classical
  -- Consider the nonempty set of `weightedCovolSq w A` over all valid `(r, A)` with `b ∈ rowspan_ℚ(A)`!
  let Valid : ℕ → Prop := fun C =>
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin n) ℤ),
      1 ≤ r ∧ r ≤ n ∧
      LinearIndependent ℚ (fun u : Fin r => fun i : Fin n => (A u i : ℚ)) ∧
      (∃ q : Fin r → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r, q u * (A u i : ℚ)) ∧
      C = weightedCovolSq w A
  have hI_covol : weightedCovolSq w (1 : Matrix (Fin n) (Fin n) ℤ) = (∏ i : Fin n, w i) ^ 2 := by
    have hG : weightedGram w (1 : Matrix (Fin n) (Fin n) ℤ) =
        Matrix.diagonal (fun i : Fin n => ((w i : ℤ) ^ 2)) := by
      ext i j
      simp only [weightedGram, weightedMat, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [sq]
        · simp [hij, Ne.symm hij]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    dsimp only [weightedCovolSq]
    rw [hG, Matrix.det_diagonal]
    have hprod : (∏ i : Fin n, (w i : ℤ) ^ 2) = (((∏ i : Fin n, w i) ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [Finset.prod_pow]
    rw [hprod, Int.natAbs_natCast]
  have hvalid_I : Valid ((∏ i : Fin n, w i) ^ 2) := by
    refine ⟨n, (1 : Matrix (Fin n) (Fin n) ℤ), hn, le_rfl, ?_, ?_, hI_covol.symm⟩
    · let hstd := Pi.basisFun ℚ (Fin n)
      convert hstd.linearIndependent using 1
      ext u i; simp [hstd, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    · refine ⟨fun u => (b u : ℚ), fun i => ?_⟩
      simp [Matrix.one_apply]
  have hex : ∃ C, Valid C := ⟨_, hvalid_I⟩
  let C_star : ℕ := Nat.find hex
  have hC_valid : Valid C_star := Nat.find_spec hex
  have hC_min_nat : ∀ C, Valid C → C_star ≤ C := fun C hC => Nat.find_min' hex hC
  obtain ⟨r_star, A_raw, hr1, hrn, hA_ind_raw, hb_rat_raw, hC_eq_raw⟩ := hC_valid
  -- Saturate `A_raw` inside `ℤ^n`: intersect `ℚ-rowspan(A_raw)` with `ℤ^n` to get a primitive `ℤ`-basis `A_star`!
  -- Wait: `A_star` has `weightedCovolSq w A_star ∣ weightedCovolSq w A_raw` so `C_star = weightedCovolSq w A_star`!
  -- Build the saturated submodule `M_sat := { v : Fin n → ℤ | ∃ q : Fin r_star → ℚ, ∀ i, (v i : ℚ) = ∑ u, q u * A_raw u i }`!
  let M_sat : Submodule ℤ (Fin n → ℤ) :=
    { carrier := { v | ∃ q : Fin r_star → ℚ, ∀ i : Fin n, (v i : ℚ) = ∑ u : Fin r_star, q u * (A_raw u i : ℚ) }
      add_mem' := by
        rintro x y ⟨qx, hqx⟩ ⟨qy, hqy⟩
        refine ⟨qx + qy, fun i => ?_⟩
        simp only [Pi.add_apply, Int.cast_add, hqx i, hqy i, add_mul, Finset.sum_add_distrib]
      zero_mem' := ⟨0, fun i => by simp⟩
      smul_mem' := by
        rintro c x ⟨qx, hqx⟩
        refine ⟨(c : ℚ) • qx, fun i => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, hqx i, Finset.mul_sum, mul_assoc] }
  have hM_free : Module.Free ℤ M_sat := inferInstance
  have hM_fin : Module.Finite ℤ M_sat := inferInstance
  let d_sat : ℕ := Module.finrank ℤ M_sat
  let bM : Module.Basis (Fin d_sat) ℤ M_sat := Module.Free.chooseBasis ℤ M_sat |>.reindex
    (Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex]))
  -- Show `d_sat = r_star`!
  have hA_raw_in : ∀ u : Fin r_star, A_raw u ∈ M_sat := fun u =>
    ⟨Pi.single u 1, fun i => by simp [Pi.single_apply]⟩
  let A_sat : Matrix (Fin d_sat) (Fin n) ℤ := fun a i => (bM a : Fin n → ℤ) i
  have hA_sat_ind : LinearIndependent ℚ (fun a : Fin d_sat => fun i : Fin n => (A_sat a i : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Clear denominators of `g : Fin d_sat → ℚ`!
    let D : ℕ := ∏ a : Fin d_sat, (g a).den
    have hD_pos : 0 < D := Finset.prod_pos fun a _ => (g a).pos
    let c_int : Fin d_sat → ℤ := fun a => (g a).num * (D / (g a).den : ℕ)
    have hc_eq : ∀ a, (c_int a : ℚ) = (D : ℚ) * g a := fun a => by
      dsimp only [c_int]
      have hdvd : (g a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
      have hden_ne : ((g a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g a).den_nz
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne, ← mul_div_assoc,
          mul_comm ((g a).num : ℚ), mul_div_assoc, Rat.num_div_den]
    have hsum0 : ∑ a : Fin d_sat, c_int a • bM a = 0 := by
      apply Subtype.ext; ext i
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      have hq0 : ((∑ a : Fin d_sat, c_int a * A_sat a i : ℤ) : ℚ) = 0 := by
        push_cast
        have hrew : ∑ a : Fin d_sat, (c_int a : ℚ) * (A_sat a i : ℚ) =
            (D : ℚ) * ∑ a : Fin d_sat, g a * (A_sat a i : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hc_eq a, mul_assoc]
        rw [hrew, hi, mul_zero]
      have hz0 : ∑ a : Fin d_sat, c_int a * A_sat a i = 0 := by exact_mod_cast hq0
      simpa [A_sat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hz0
    have hc0 := Fintype.linearIndependent_iff.mp bM.linearIndependent c_int hsum0
    intro a
    have h1 := hc_eq a
    rw [hc0 a, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  -- Every row of `A_sat` lies in `ℚ-rowspan(A_raw)` AND every row of `A_raw` lies in `ℤ-rowspan(A_sat)`!
  have hd_eq : d_sat = r_star := by
    -- Express `A_raw` in terms of `bM` (`M : Matrix (Fin r_star) (Fin d_sat) ℤ`) and `A_sat` in terms of `A_raw` (`Q : Matrix (Fin d_sat) (Fin r_star) ℚ`)!
    have hle1 : d_sat ≤ r_star := by
      -- `A_sat` is linearly independent inside `Submodule.span ℚ (Set.range (fun u i => (A_raw u i : ℚ)))`!
      let V : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range fun u : Fin r_star => fun i : Fin n => (A_raw u i : ℚ))
      have hdimV : Module.finrank ℚ V ≤ r_star := by
        calc Module.finrank ℚ V
            ≤ (Set.range fun u : Fin r_star => fun i : Fin n => (A_raw u i : ℚ)).toFinset.card :=
              finrank_span_le_card _
          _ = (Finset.univ.image (fun u : Fin r_star => fun i : Fin n => (A_raw u i : ℚ))).card := by
              rw [Set.toFinset_range]
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = r_star := by simp
      have hinV : ∀ a : Fin d_sat, (fun i : Fin n => (A_sat a i : ℚ)) ∈ V := fun a => by
        obtain ⟨q, hq⟩ := (bM a).property
        have heq : (fun i : Fin n => (A_sat a i : ℚ)) = ∑ u : Fin r_star, q u • (fun i : Fin n => (A_raw u i : ℚ)) := by
          ext i; simpa [A_sat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hq i
        rw [heq]
        exact V.sum_mem fun u _ => V.smul_mem (q u) (Submodule.subset_span ⟨u, rfl⟩)
      have hindV : LinearIndependent ℚ (fun a : Fin d_sat => (⟨fun i => (A_sat a i : ℚ), hinV a⟩ : V)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        apply Fintype.linearIndependent_iff.mp hA_sat_ind g
        have := congrArg Subtype.val hg
        simpa using this
      have hcard := LinearIndependent.fintype_card_le_finrank hindV
      rw [Fintype.card_fin] at hcard
      omega
    have hle2 : r_star ≤ d_sat := by
      let V2 : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range fun a : Fin d_sat => fun i : Fin n => (A_sat a i : ℚ))
      have hdimV2 : Module.finrank ℚ V2 ≤ d_sat := by
        calc Module.finrank ℚ V2
            ≤ (Set.range fun a : Fin d_sat => fun i : Fin n => (A_sat a i : ℚ)).toFinset.card :=
              finrank_span_le_card _
          _ = (Finset.univ.image (fun a : Fin d_sat => fun i : Fin n => (A_sat a i : ℚ))).card := by
              rw [Set.toFinset_range]
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = d_sat := by simp
      have hinV2 : ∀ u : Fin r_star, (fun i : Fin n => (A_raw u i : ℚ)) ∈ V2 := fun u => by
        let x : M_sat := ⟨A_raw u, hA_raw_in u⟩
        have hx_val : A_raw u = ∑ a : Fin d_sat, bM.repr x a • (bM a : Fin n → ℤ) := by
          have h := (congrArg Subtype.val (bM.sum_repr x)).symm
          simp only [Submodule.coe_sum, SetLike.val_smul] at h
          exact h
        have heq : (fun i : Fin n => (A_raw u i : ℚ)) =
            ∑ a : Fin d_sat, ((bM.repr x a : ℤ) : ℚ) • (fun i : Fin n => (A_sat a i : ℚ)) := by
          ext i
          have hi := congrFun hx_val i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          rw [hi]; push_cast; rfl
        rw [heq]
        exact V2.sum_mem fun a _ => V2.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
      have hindV2 : LinearIndependent ℚ (fun u : Fin r_star => (⟨fun i => (A_raw u i : ℚ), hinV2 u⟩ : V2)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        apply Fintype.linearIndependent_iff.mp hA_ind_raw g
        have := congrArg Subtype.val hg
        simpa using this
      have hcard := LinearIndependent.fintype_card_le_finrank hindV2
      rw [Fintype.card_fin] at hcard
      omega
    omega
  -- Reindex `A_sat` to `Fin r_star`!
  let A_star : Matrix (Fin r_star) (Fin n) ℤ := fun u i => A_sat (u.cast hd_eq.symm) i
  have hA_star_ind : LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)) := by
    have hcomp : (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)) =
        (fun a : Fin d_sat => fun i : Fin n => (A_sat a i : ℚ)) ∘ (Fin.castOrderIso hd_eq.symm) := rfl
    rw [hcomp]
    exact hA_sat_ind.comp _ (Fin.castOrderIso hd_eq.symm).injective
  have hb_in_M : b ∈ M_sat := hb_rat_raw
  have hb_int : ∃ c : Fin r_star → ℤ, b = ∑ u : Fin r_star, c u • A_star u := by
    let xb : M_sat := ⟨b, hb_in_M⟩
    refine ⟨fun u => bM.repr xb (u.cast hd_eq.symm), ?_⟩
    have hsum_val : b = ∑ a : Fin d_sat, bM.repr xb a • (bM a : Fin n → ℤ) := by
      have h := (congrArg Subtype.val (bM.sum_repr xb)).symm
      simp only [Submodule.coe_sum, SetLike.val_smul] at h
      exact h
    ext i
    have hi := congrFun hsum_val i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi]
    exact Fintype.sum_equiv (Fin.castOrderIso hd_eq).toEquiv _ _ fun a => by
      dsimp only [A_star, A_sat]
      have hcast : ((Fin.castOrderIso hd_eq).toEquiv a).cast hd_eq.symm = a := by ext; simp
      rw [hcast]
  -- Show `weightedCovolSq w A_star ≤ weightedCovolSq w A_raw = C_star`, hence equality!
  have hcovol_le : weightedCovolSq w A_star ≤ C_star := by
    -- Express `A_raw = T * A_star` with integer matrix `T : Matrix (Fin r_star) (Fin r_star) ℤ`!
    let T : Matrix (Fin r_star) (Fin r_star) ℤ := fun u v =>
      bM.repr ⟨A_raw u, hA_raw_in u⟩ (v.cast hd_eq.symm)
    have hTA : A_raw = T * A_star := by
      ext u i
      let xu : M_sat := ⟨A_raw u, hA_raw_in u⟩
      have hval : A_raw u = ∑ a : Fin d_sat, bM.repr xu a • (bM a : Fin n → ℤ) := by
        have h := (congrArg Subtype.val (bM.sum_repr xu)).symm
        simp only [Submodule.coe_sum, SetLike.val_smul] at h
        exact h
      have hi := congrFun hval i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [hi, Matrix.mul_apply]
      exact Fintype.sum_equiv (Fin.castOrderIso hd_eq).toEquiv _ _ fun a => by
        dsimp only [T, A_star, A_sat, xu]
        have hcast : ((Fin.castOrderIso hd_eq).toEquiv a).cast hd_eq.symm = a := by ext; simp
        rw [hcast]
    have hgram_eq : weightedGram w A_raw = T * weightedGram w A_star * Tᵀ := by
      rw [hTA]
      ext u v
      simp only [weightedGram, weightedMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      calc ∑ i : Fin n, ((w i : ℤ) * ∑ a, T u a * A_star a i) * ((w i : ℤ) * ∑ b, T v b * A_star b i)
          = ∑ i : Fin n, ∑ a : Fin r_star, ∑ b : Fin r_star,
              T u a * ((w i : ℤ) * A_star a i * ((w i : ℤ) * A_star b i)) * T v b := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin r_star, ∑ b : Fin r_star,
              T u a * (∑ i : Fin n, (w i : ℤ) * A_star a i * ((w i : ℤ) * A_star b i)) * T v b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ b : Fin r_star, (∑ a : Fin r_star, T u a *
              (∑ i : Fin n, (w i : ℤ) * A_star a i * ((w i : ℤ) * A_star b i))) * T v b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
    have hdet_raw : (weightedGram w A_raw).det = T.det ^ 2 * (weightedGram w A_star).det := by
      rw [hgram_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    have hdet_raw_pos : 0 < (weightedGram w A_raw).det := by
      have hpos := (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA_ind_raw)).det_pos
      have hcast : ((weightedGram w A_raw).det : ℝ) =
          (weightedMatReal w A_raw * (weightedMatReal w A_raw)ᵀ).det := by
        rw [← weightedGram_map_real w A_raw]
        exact RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A_raw)
      exact_mod_cast (hcast.symm ▸ hpos)
    have hdet_star_pos : 0 < (weightedGram w A_star).det := by
      have hpos := (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA_star_ind)).det_pos
      have hcast : ((weightedGram w A_star).det : ℝ) =
          (weightedMatReal w A_star * (weightedMatReal w A_star)ᵀ).det := by
        rw [← weightedGram_map_real w A_star]
        exact RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A_star)
      exact_mod_cast (hcast.symm ▸ hpos)
    have hT_det_ne : T.det ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num), zero_mul] at hdet_raw; omega
    have hT_sq_ge1 : 1 ≤ T.det ^ 2 := by nlinarith [sq_nonneg T.det, hT_det_ne]
    rw [hC_eq_raw]
    dsimp only [weightedCovolSq]
    rw [hdet_raw]
    have hle_z : (weightedGram w A_star).det ≤ T.det ^ 2 * (weightedGram w A_star).det := by
      nlinarith only [hT_sq_ge1, hdet_star_pos]
    omega
  have hC_star_eq : C_star = weightedCovolSq w A_star := by
    have hvalid_star : Valid (weightedCovolSq w A_star) := by
      refine ⟨r_star, A_star, hr1, hrn, hA_star_ind, ?_, rfl⟩
      obtain ⟨c, hc⟩ := hb_int
      refine ⟨fun u => (c u : ℚ), fun i => ?_⟩
      have hi := congrArg (Int.cast : ℤ → ℚ) (congrFun hc i)
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    exact le_antisymm (hC_min_nat _ hvalid_star) hcovol_le
  have hC1 : 1 ≤ C_star := by
    rw [hC_star_eq]
    have hpos := (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA_star_ind)).det_pos
    have hcast : ((weightedGram w A_star).det : ℝ) =
        (weightedMatReal w A_star * (weightedMatReal w A_star)ᵀ).det := by
      rw [← weightedGram_map_real w A_star]
      exact RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A_star)
    have hdet_pos : 0 < (weightedGram w A_star).det := by exact_mod_cast (hcast.symm ▸ hpos)
    dsimp only [weightedCovolSq]; omega
  refine ⟨r_star, A_star, C_star, ⟨hr1, hrn, hA_star_ind, hb_int⟩, hC_star_eq, hC1,
    hC_min_nat _ hvalid_I, fun j A' hj1 hjn hA'_ind hb_A' =>
      hC_min_nat _ ⟨j, A', hj1, hjn, hA'_ind, hb_A', rfl⟩⟩

/-- **정리 43.2 (`card_lattice_in_clipped_slab_ge` — 아르키메데스 1차원 슬랩 비둘기집 절단)**:
`card_lattice_in_clipped_ball_ge`로 얻은 클리핑 구 격자점 집합에서
1차원 선형형식 $\alpha(\lambda) = \sum_i \lambda_i \log q_i$의 값을 `K_slab`개 구간으로 분할하여
가장 조밀한 구간을 선택하고 기준점을 차감하면:
1. 모든 `lam ∈ S`는 `A`의 정수 행결합,
2. 가중 $\ell_2$-반지름이 $8 \sqrt{r + 1} U$ 이하,
3. 가중 $\ell_\infty$-좌표가 $32 \sqrt{\log(4 n + 4)} U$ 이하,
4. **아르키메데스 슬랩 조건**: $|\sum_i \lambda_i \log q_i| \le \frac{8 (n + 1) U}{K_{\mathrm{slab}}}$,
5. **기수 하계**: $|S| \ge \frac{U^r}{\sqrt{\operatorname{weightedCovolSq}(w, A)} \cdot K_{\mathrm{slab}}}$! -/
theorem card_lattice_in_clipped_slab_ge {r n K_slab : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hK : 1 ≤ K_slab)
    {w q : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (hq2 : ∀ i, 2 ≤ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {A : Matrix (Fin r) (Fin n) ℤ}
    (hA_ind : LinearIndependent ℚ (fun u : Fin r => fun i : Fin n => (A u i : ℚ)))
    {U : ℝ} (hU : 0 < U) :
    ∃ S : Finset (Fin n → ℤ),
      (∀ lam ∈ S, ∃ c : Fin r → ℤ, lam = ∑ u : Fin r, c u • A u) ∧
      (∀ lam ∈ S, ∑ i : Fin n, ((w i : ℝ) * (lam i : ℝ)) ^ 2 ≤
        (8 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2) ∧
      (∀ lam ∈ S, ∀ i : Fin n, (w i : ℝ) * |(lam i : ℝ)| ≤
        32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U) ∧
      (∀ lam ∈ S, |∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| ≤
        8 * ((n : ℝ) + 1) * U / (K_slab : ℝ)) ∧
      U ^ r / (Real.sqrt (weightedCovolSq w A : ℝ) * (K_slab : ℝ)) ≤ (S.card : ℝ) := by
  classical
  have hn : 1 ≤ n := le_trans hr hrn
  obtain ⟨S_raw, hS_span, hS_ball, hS_coord, hS_card⟩ :=
    card_lattice_in_clipped_ball_ge hr hn hw hA_ind hU
  let α : (Fin n → ℤ) → ℝ := fun lam => ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)
  let M_α : ℝ := 4 * ((n : ℝ) + 1) * U
  have hM_pos : 0 < M_α := by positivity
  -- Bound `|α lam| ≤ M_α` for every `lam ∈ S_raw` via Cauchy-Schwarz!
  have hα_bd : ∀ lam ∈ S_raw, |α lam| ≤ M_α := fun lam hlam => by
    have hlog_nn : ∀ i, 0 ≤ Real.log (q i : ℝ) := fun i =>
      Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
    have h1 : |α lam| ≤ ∑ i : Fin n, (w i : ℝ) * |(lam i : ℝ)| := by
      dsimp only [α]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hlog_nn i), mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_log i) (abs_nonneg _)
    have hcs : (∑ i : Fin n, (w i : ℝ) * |(lam i : ℝ)|) ^ 2 ≤
        (n : ℝ) * ∑ i : Fin n, ((w i : ℝ) * (lam i : ℝ)) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i : Fin n => (w i : ℝ) * |(lam i : ℝ)|)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      have hsq : ∀ i : Fin n, ((w i : ℝ) * |(lam i : ℝ)|) ^ 2 = ((w i : ℝ) * (lam i : ℝ)) ^ 2 := fun i => by
        rw [mul_pow, sq_abs, mul_pow]
      simpa only [hsq] using h
    have h2 : (∑ i : Fin n, (w i : ℝ) * |(lam i : ℝ)|) ^ 2 ≤ M_α ^ 2 := by
      have hb := hS_ball lam hlam
      have h3 := le_trans hcs (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n))
      have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : r + 1 ≤ n + 1)
      have hsq_eq : (4 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2 = 16 * ((r + 1 : ℕ) : ℝ) * U ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hsq_eq] at h3
      have h4 : (n : ℝ) * (16 * ((r + 1 : ℕ) : ℝ) * U ^ 2) ≤ (4 * ((n : ℝ) + 1) * U) ^ 2 := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hU2_nn : 0 ≤ U ^ 2 := sq_nonneg U
        have hnr : (n : ℝ) * ((r + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hr1_le, hn_nn]
        nlinarith only [hnr, hU2_nn]
      exact le_trans h3 h4
    have hsum_nn : 0 ≤ ∑ i : Fin n, (w i : ℝ) * |(lam i : ℝ)| :=
      Finset.sum_nonneg fun i _ => by positivity
    exact le_trans h1 (le_of_sq_le_sq h2 hM_pos.le)
  -- Partition `[-M_α, M_α]` into `K_slab` bins of width `δ := 2 * M_α / K_slab`!
  let δ : ℝ := 2 * M_α / (K_slab : ℝ)
  have hK_pos : (0 : ℝ) < (K_slab : ℝ) := by exact_mod_cast hK
  have hδ_pos : 0 < δ := by positivity
  let bin : (Fin n → ℤ) → Fin K_slab := fun lam =>
    ⟨min (K_slab - 1) ⌊(α lam + M_α) / δ⌋₊, by omega⟩
  -- By Pigeonhole, some bin `k₀ : Fin K_slab` has `S_raw.card ≤ K_slab * (fiber k₀).card`!
  have hsum_fib : ∑ k : Fin K_slab, (S_raw.filter fun lam => bin lam = k).card = S_raw.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter (s := S_raw) (t := Finset.univ) (g := bin)
  have hex_k : ∃ k₀ : Fin K_slab, S_raw.card ≤ K_slab * (S_raw.filter fun lam => bin lam = k₀).card := by
    by_contra hall
    push_neg at hall
    have hlt : ∑ k : Fin K_slab, K_slab * (S_raw.filter fun lam => bin lam = k).card <
        ∑ _k : Fin K_slab, S_raw.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) fun k _ => hall k
    rw [← Finset.mul_sum, hsum_fib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hlt
    omega
  obtain ⟨k₀, hk₀⟩ := hex_k
  set F := S_raw.filter fun lam => bin lam = k₀
  -- Show `F` is nonempty (since `S_raw.card ≥ U^r / √C > 0`)!
  have hC_pos : (0 : ℝ) < Real.sqrt (weightedCovolSq w A : ℝ) := by
    have hpos := (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA_ind)).det_pos
    have hcast : ((weightedGram w A).det : ℝ) =
        (weightedMatReal w A * (weightedMatReal w A)ᵀ).det := by
      rw [← weightedGram_map_real w A]
      exact RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A)
    have hdet_pos : 0 < (weightedGram w A).det := by exact_mod_cast (hcast.symm ▸ hpos)
    have hC1 : 1 ≤ weightedCovolSq w A := by dsimp only [weightedCovolSq]; omega
    exact Real.sqrt_pos.mpr (by exact_mod_cast hC1)
  have hS_raw_pos : 0 < S_raw.card := by
    have hpos_r : (0 : ℝ) < (S_raw.card : ℝ) := lt_of_lt_of_le (by positivity) hS_card
    exact_mod_cast hpos_r
  have hF_nonempty : F.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty, mul_zero] at hk₀
    omega
  obtain ⟨lam₀, hlam₀⟩ := hF_nonempty
  have hlam₀_raw : lam₀ ∈ S_raw := (Finset.mem_filter.mp hlam₀).1
  have hlam₀_bin : bin lam₀ = k₀ := (Finset.mem_filter.mp hlam₀).2
  let S : Finset (Fin n → ℤ) := F.image (fun lam => lam - lam₀)
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · -- Span membership:
    intro lam hlam
    rcases Finset.mem_image.mp hlam with ⟨x, hx, rfl⟩
    obtain ⟨cx, hcx⟩ := hS_span x (Finset.mem_filter.mp hx).1
    obtain ⟨c0, hc0⟩ := hS_span lam₀ hlam₀_raw
    refine ⟨cx - c0, ?_⟩
    rw [hcx, hc0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by rw [Pi.sub_apply, sub_smul]
  · -- Weighted `ℓ₂` ball of radius `2 * (4 √(r+1) U) = 8 √(r+1) U`:
    intro lam hlam
    rcases Finset.mem_image.mp hlam with ⟨x, hx, rfl⟩
    have hx_b := hS_ball x (Finset.mem_filter.mp hx).1
    have h0_b := hS_ball lam₀ hlam₀_raw
    calc ∑ i : Fin n, ((w i : ℝ) * ((x - lam₀) i : ℝ)) ^ 2
        ≤ ∑ i : Fin n, (2 * ((w i : ℝ) * (x i : ℝ)) ^ 2 + 2 * ((w i : ℝ) * (lam₀ i : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsub : (w i : ℝ) * ((x - lam₀) i : ℝ) = (w i : ℝ) * (x i : ℝ) - (w i : ℝ) * (lam₀ i : ℝ) := by
            simp [Pi.sub_apply, mul_sub]
          rw [hsub]
          nlinarith [sq_nonneg ((w i : ℝ) * (x i : ℝ) + (w i : ℝ) * (lam₀ i : ℝ))]
      _ = 2 * (∑ i : Fin n, ((w i : ℝ) * (x i : ℝ)) ^ 2) +
          2 * (∑ i : Fin n, ((w i : ℝ) * (lam₀ i : ℝ)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (4 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2 +
          2 * (4 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2 := by linarith only [hx_b, h0_b]
      _ = (8 * Real.sqrt ((r + 1 : ℕ) : ℝ) * U) ^ 2 := by ring
  · -- Coordinate bound:
    intro lam hlam i
    rcases Finset.mem_image.mp hlam with ⟨x, hx, rfl⟩
    have hx_c := hS_coord x (Finset.mem_filter.mp hx).1 i
    have h0_c := hS_coord lam₀ hlam₀_raw i
    have hsub : |(x - lam₀) i| = |(x i : ℝ) - (lam₀ i : ℝ)| := by simp [Pi.sub_apply]
    calc (w i : ℝ) * |((x - lam₀) i : ℝ)|
        = (w i : ℝ) * |(x i : ℝ) - (lam₀ i : ℝ)| := by simp [Pi.sub_apply]
      _ ≤ (w i : ℝ) * (|(x i : ℝ)| + |(lam₀ i : ℝ)|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _)
      _ = (w i : ℝ) * |(x i : ℝ)| + (w i : ℝ) * |(lam₀ i : ℝ)| := mul_add _ _ _
      _ ≤ 32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by linarith only [hx_c, h0_c]
  · -- Slab bound `|α (x - lam₀)| ≤ δ = 8 * (n + 1) * U / K_slab`!
    intro lam hlam
    rcases Finset.mem_image.mp hlam with ⟨x, hx, rfl⟩
    have hx_raw : x ∈ S_raw := (Finset.mem_filter.mp hx).1
    have hx_bin : bin x = k₀ := (Finset.mem_filter.mp hx).2
    have hα_sub : α (x - lam₀) = α x - α lam₀ := by
      dsimp only [α]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp [Pi.sub_apply, sub_mul]
    rw [show ∑ i : Fin n, (((x - lam₀) i : ℤ) : ℝ) * Real.log (q i : ℝ) = α (x - lam₀) from rfl, hα_sub]
    -- Show any `y ∈ S_raw` with `bin y = k₀` has `k₀.val * δ ≤ α y + M_α ≤ (k₀.val + 1) * δ`!
    have hbin_range : ∀ y ∈ S_raw, bin y = k₀ →
        (k₀.val : ℝ) * δ ≤ α y + M_α ∧ α y + M_α ≤ ((k₀.val : ℝ) + 1) * δ := fun y hy hyb => by
      have hαy := abs_le.mp (hα_bd y hy)
      have hnonneg : 0 ≤ (α y + M_α) / δ := div_nonneg (by linarith only [hαy.1]) hδ_pos.le
      have hleK : (α y + M_α) / δ ≤ (K_slab : ℝ) := by
        rw [div_le_iff₀ hδ_pos]
        dsimp only [δ]
        rw [mul_div_cancel₀ _ hK_pos.ne']
        linarith only [hαy.2]
      have hval : min (K_slab - 1) ⌊(α y + M_α) / δ⌋₊ = k₀.val := by
        have := congrArg Fin.val hyb; simpa [bin] using this
      by_cases hfl : ⌊(α y + M_α) / δ⌋₊ ≤ K_slab - 1
      · rw [min_eq_right hfl] at hval
        have hlo : (k₀.val : ℝ) ≤ (α y + M_α) / δ := by rw [← hval]; exact Nat.floor_le hnonneg
        have hhi : (α y + M_α) / δ < (k₀.val : ℝ) + 1 := by rw [← hval]; exact Nat.lt_floor_add_one _
        exact ⟨(le_div_iff₀ hδ_pos).mp hlo, (div_le_iff₀ hδ_pos).mp hhi.le⟩
      · push_neg at hfl
        have hfl_ge : K_slab ≤ ⌊(α y + M_α) / δ⌋₊ := by omega
        have hmin_eq : min (K_slab - 1) ⌊(α y + M_α) / δ⌋₊ = K_slab - 1 := by omega
        rw [hmin_eq] at hval
        have hk_eq : (k₀.val : ℝ) + 1 = (K_slab : ℝ) := by
          have : k₀.val + 1 = K_slab := by omega
          exact_mod_cast this
        have hlo_K : (K_slab : ℝ) ≤ (α y + M_α) / δ :=
          le_trans (by exact_mod_cast hfl_ge) (Nat.floor_le hnonneg)
        have heq_K : (α y + M_α) / δ = (K_slab : ℝ) := le_antisymm hleK hlo_K
        have hval_eq : α y + M_α = (K_slab : ℝ) * δ := (div_eq_iff hδ_pos.ne').mp heq_K
        rw [hval_eq, ← hk_eq]
        exact ⟨by nlinarith only [hδ_pos], le_rfl⟩
    have hrx := hbin_range x hx_raw hx_bin
    have hr0 := hbin_range lam₀ hlam₀_raw hlam₀_bin
    have habs_le : |α x - α lam₀| ≤ δ := by
      rw [abs_le]; constructor <;> linarith only [hrx.1, hrx.2, hr0.1, hr0.2]
    have hδ_eq : δ = 8 * ((n : ℝ) + 1) * U / (K_slab : ℝ) := by dsimp only [δ, M_α]; ring
    linarith only [habs_le, hδ_eq]
  · -- Cardinality lower bound:
    have hcard_S : S.card = F.card :=
      Finset.card_image_of_injective F (fun _ _ hab => sub_left_inj.mp hab)
    rw [hcard_S]
    have hk₀_r : (S_raw.card : ℝ) ≤ (K_slab : ℝ) * (F.card : ℝ) := by exact_mod_cast hk₀
    rw [div_le_iff₀ (mul_pos hC_pos hK_pos)]
    have h1 := (div_le_iff₀ hC_pos).mp hS_card
    calc U ^ r ≤ (S_raw.card : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ) := h1
      _ ≤ ((K_slab : ℝ) * (F.card : ℝ)) * Real.sqrt (weightedCovolSq w A : ℝ) :=
          mul_le_mul_of_nonneg_right hk₀_r hC_pos.le
      _ = (F.card : ℝ) * (Real.sqrt (weightedCovolSq w A : ℝ) * (K_slab : ℝ)) := by ring

/-- **정리 43.3 (`rank_one_archimedean_bound` — 계수 1 아르키메데스 하계)**:
`b = g • A 0` (`g ≠ 0`), `A 0 ≠ 0`, 쌍별 서로소 `q_i ≥ 2`이면:
$$-\log\left|\sum_{i : \operatorname{Fin} n} (b_i : \mathbb{R}) \log(q_i : \mathbb{R})\right|
  \le \sqrt{n} \cdot \sqrt{\operatorname{weightedCovolSq}(w, A)} + 1.$$ -/
theorem rank_one_archimedean_bound {n : ℕ} (hn : 1 ≤ n)
    {q w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {A : Matrix (Fin 1) (Fin n) ℤ} (hA0_ne : A 0 ≠ 0)
    {b : Fin n → ℤ} {g : ℤ} (hg_ne : g ≠ 0) (hb_eq : b = g • A 0) :
    (1 : ℝ) / 2 * Real.exp (-(Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ))) ≤
      |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)| := by
  let a : Fin n → ℤ := A 0
  have hsum_b : ∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ) =
      (g : ℝ) * ∑ i : Fin n, (a i : ℝ) * Real.log (q i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := congrFun hb_eq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [hi, Int.cast_mul, mul_assoc]
  have hg1 : (1 : ℝ) ≤ |(g : ℝ)| := by
    have : 1 ≤ g.natAbs := Int.natAbs_pos.mpr hg_ne
    have : (1 : ℝ) ≤ (g.natAbs : ℝ) := by exact_mod_cast this
    rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hsum_b, abs_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (abs_nonneg _) hg1)
  -- Express `∑ a_i log q_i = log(P_+ / P_-)` with distinct positive integers `P_+ ≠ P_-`!
  let P_pos : ℕ := ∏ i : Fin n, q i ^ (a i).toNat
  let P_neg : ℕ := ∏ i : Fin n, q i ^ (-a i).toNat
  have hPpos_gt0 : 0 < P_pos := Finset.prod_pos fun i _ => pow_pos (by have := hq2 i; omega) _
  have hPneg_gt0 : 0 < P_neg := Finset.prod_pos fun i _ => pow_pos (by have := hq2 i; omega) _
  have hP_ne : P_pos ≠ P_neg := by
    intro heq
    have h1 : ∏ i : Fin n, (q i : ℂ) ^ (a i) = 1 := by
      have hq_ne : ∀ i : Fin n, (q i : ℂ) ≠ 0 := fun i =>
        Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
      have hsp : ∀ i, (q i : ℂ) ^ (a i) = (q i : ℂ) ^ (a i).toNat / (q i : ℂ) ^ (-a i).toNat := fun i => by
        have : a i = ((a i).toNat : ℤ) - ((-a i).toNat : ℤ) := by omega
        conv_lhs => rw [this]
        rw [zpow_sub₀ (hq_ne i), zpow_natCast, zpow_natCast]
      simp_rw [hsp, Finset.prod_div_distrib]
      have heq_c : (∏ i : Fin n, (q i : ℂ) ^ (a i).toNat) = ∏ i : Fin n, (q i : ℂ) ^ (-a i).toNat := by
        have := congrArg (Nat.cast : ℕ → ℂ) heq
        simpa only [P_pos, P_neg, Nat.cast_prod, Nat.cast_pow] using this
      rw [heq_c, div_self (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hq_ne i))]
    exact hA0_ne (prod_zpow_eq_one_imp_zero hq2 hq_cop a h1)
  have hlog_eq : ∑ i : Fin n, (a i : ℝ) * Real.log (q i : ℝ) = Real.log (P_pos : ℝ) - Real.log (P_neg : ℝ) := by
    have hlog_nat : ∀ e : Fin n → ℕ, Real.log ((∏ i : Fin n, q i ^ e i : ℕ) : ℝ) =
        ∑ i : Fin n, (e i : ℝ) * Real.log (q i : ℝ) := fun e => by
      push_cast
      rw [Real.log_prod fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))]
      refine Finset.sum_congr rfl fun i _ => Real.log_pow _ _
    rw [hlog_nat, hlog_nat, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (a i : ℝ) = ((a i).toNat : ℝ) - ((-a i).toNat : ℝ) := by
      have : a i = ((a i).toNat : ℤ) - ((-a i).toNat : ℤ) := by omega
      exact_mod_cast this
    rw [this, sub_mul]
  rw [hlog_eq]
  -- Bound `max(P_pos, P_neg) ≤ exp(√n * √C)`!
  have hC_eq : (weightedCovolSq w A : ℝ) = ∑ i : Fin n, ((w i : ℝ) * (a i : ℝ)) ^ 2 := by
    have hdet : (weightedGram w A).det = ∑ i : Fin n, (w i : ℤ) ^ 2 * (a i) ^ 2 := by
      rw [Matrix.det_fin_one]
      simp only [weightedGram, weightedMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, a]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [weightedCovolSq]
    rw [hdet]
    have hnn : 0 ≤ ∑ i : Fin n, (w i : ℤ) ^ 2 * (a i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
    push_cast
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_le : ∑ i : Fin n, (w i : ℝ) * |(a i : ℝ)| ≤
      Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : Fin n => (w i : ℝ) * |(a i : ℝ)|)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq_eq : ∀ i, ((w i : ℝ) * |(a i : ℝ)|) ^ 2 = ((w i : ℝ) * (a i : ℝ)) ^ 2 := fun i => by
      rw [mul_pow, sq_abs, mul_pow]
    simp_rw [hsq_eq, ← hC_eq] at hcs
    have hrhs_sq : (Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ)) ^ 2 =
        (n : ℝ) * (weightedCovolSq w A : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← hrhs_sq] at hcs
    exact le_of_sq_le_sq hcs (by positivity)
  have hlog_P_le : ∀ (M : ℕ), (M = P_pos ∨ M = P_neg) →
      Real.log (M : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ) := fun M hM => by
    have hle_sum : Real.log (M : ℝ) ≤ ∑ i : Fin n, (w i : ℝ) * |(a i : ℝ)| := by
      have hlog_nn : ∀ i, 0 ≤ Real.log (q i : ℝ) := fun i =>
        Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
      rcases hM with rfl | rfl
      · dsimp only [P_pos]; push_cast
        rw [Real.log_prod fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.log_pow]
        have h1 : ((a i).toNat : ℝ) ≤ |(a i : ℝ)| := by
          have : (a i).toNat ≤ (a i).natAbs := by omega
          calc ((a i).toNat : ℝ) ≤ ((a i).natAbs : ℝ) := by exact_mod_cast this
            _ = |(a i : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        calc ((a i).toNat : ℝ) * Real.log (q i : ℝ) ≤ |(a i : ℝ)| * (w i : ℝ) :=
              mul_le_mul h1 (hw_log i) (hlog_nn i) (abs_nonneg _)
          _ = (w i : ℝ) * |(a i : ℝ)| := mul_comm _ _
      · dsimp only [P_neg]; push_cast
        rw [Real.log_prod fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Real.log_pow]
        have h1 : ((-a i).toNat : ℝ) ≤ |(a i : ℝ)| := by
          have : (-a i).toNat ≤ (a i).natAbs := by omega
          calc ((-a i).toNat : ℝ) ≤ ((a i).natAbs : ℝ) := by exact_mod_cast this
            _ = |(a i : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        calc ((-a i).toNat : ℝ) * Real.log (q i : ℝ) ≤ |(a i : ℝ)| * (w i : ℝ) :=
              mul_le_mul h1 (hw_log i) (hlog_nn i) (abs_nonneg _)
          _ = (w i : ℝ) * |(a i : ℝ)| := mul_comm _ _
    exact le_trans hle_sum hsum_le
  -- Elementary gap: for `x > y ≥ 1` integers, `log x - log y = log(x / y) ≥ 1 - y / x ≥ 1 / x`!
  have hgap : ∀ x y : ℕ, 1 ≤ y → y < x → (1 : ℝ) / (x : ℝ) ≤ Real.log (x : ℝ) - Real.log (y : ℝ) := fun x y hy hlt => by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    have hinv := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
    rw [Real.log_div hy_pos.ne' hx_pos.ne'] at hinv
    have hdiff : (1 : ℝ) / (x : ℝ) ≤ 1 - (y : ℝ) / (x : ℝ) := by
      have : (y : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hlt
      rw [one_sub_div hx_pos.ne', div_le_div_iff_of_pos_right hx_pos]; linarith only [this]
    linarith only [hinv, hdiff]
  rcases lt_or_gt_of_ne hP_ne with hlt | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.log_lt_log (by exact_mod_cast hPpos_gt0) (by exact_mod_cast hlt)))]
    have h1 := hgap P_neg P_pos hPpos_gt0 hlt
    have h2 : (P_neg : ℝ) ≤ Real.exp (Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ)) := by
      rw [← Real.exp_log (by exact_mod_cast hPneg_gt0 : (0 : ℝ) < (P_neg : ℝ))]
      exact Real.exp_le_exp.mpr (hlog_P_le P_neg (Or.inr rfl))
    have h3 : Real.exp (-(Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ))) ≤ 1 / (P_neg : ℝ) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast hPneg_gt0) h2
    linarith only [h1, h3, Real.exp_pos (-(Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ)))]
  · rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log (by exact_mod_cast hPneg_gt0) (by exact_mod_cast hgt)))]
    have h1 := hgap P_pos P_neg hPneg_gt0 hgt
    have h2 : (P_pos : ℝ) ≤ Real.exp (Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ)) := by
      rw [← Real.exp_log (by exact_mod_cast hPpos_gt0 : (0 : ℝ) < (P_pos : ℝ))]
      exact Real.exp_le_exp.mpr (hlog_P_le P_pos (Or.inl rfl))
    have h3 : Real.exp (-(Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ))) ≤ 1 / (P_pos : ℝ) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast hPpos_gt0) h2
    linarith only [h1, h3, Real.exp_pos (-(Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A : ℝ)))]

end ArchimedeanSlabAndRankOne

/-! ## Section 2: 아르키메데스 소행렬 좌표, 에르미트–롤 배가 정리, 반복 외삽 엔진 -/

section ArchimedeanMinorAndHermiteDoubling

/-- **정리 43.4 (`exists_archimedean_minor_coords`)**:
`2 ≤ r_star ≤ n`, 선형독립 정수 행렬 `A_star : Matrix (Fin r_star) (Fin n) ℤ`,
`b ∈ rowspan_ℚ(A_star)` (`b ≠ 0`, `|b i| ≤ B`)에 대해,
정수 선형 좌표 `etaLat : (Fin n → ℤ) → Fin (r_star - 1) → ℤ`,
실수 계수 `β : Fin (r_star - 1) → ℝ`, `tildeAlpha lam := ∑ j, β j * (etaLat lam j : ℝ)`가 존재하여:
1. 모든 `lam ∈ rowspan_ℤ(A_star)`에 대해
   `∃ c_lam : ℝ, |c_lam| ≤ |(lam i₀ : ℝ)|`... 더 구체적으로,
   `∀ R_int, (∀ i, (lam i).natAbs ≤ R_int) → |tildeAlpha lam - ∑ i, (lam i : ℝ) * log (q i)| ≤ (R_int : ℝ) * |∑ i, (b i : ℝ) * log (q i)|`,
2. `∀ R_int, (∀ i, (lam i).natAbs ≤ R_int) → ∀ j, |etaLat lam j| ≤ (2 * B * R_int : ℤ)`,
3. 모든 복소 직교 벡터 `v : Fin n → ℂ` (`∑ b_i v_i = 0`)에 대해
   `∃ α_v : Fin (r_star - 1) → ℂ`, 모든 `lam ∈ rowspan_ℤ(A_star)`에서
   `∑ i, (lam i : ℂ) * v i = ∑ j, α_v j * (etaLat lam j : ℂ)`! -/
theorem exists_archimedean_minor_coords {n r_star B : ℕ}
    (hr2 : 2 ≤ r_star) (hrn : r_star ≤ n) (hB1 : 1 ≤ B)
    {q : Fin n → ℕ}
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hA_ind : LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)))
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) (hb_B : ∀ i : Fin n, (b i).natAbs ≤ B)
    (hb_span : ∃ c : Fin r_star → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ)) :
    ∃ (etaLat : (Fin n → ℤ) → Fin (r_star - 1) → ℤ)
      (tildeAlpha : (Fin n → ℤ) → ℝ)
      (β : Fin (r_star - 1) → ℝ),
      (∀ lam : Fin n → ℤ, (∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) →
        tildeAlpha lam = ∑ j : Fin (r_star - 1), β j * (etaLat lam j : ℝ)) ∧
      (∀ (lam : Fin n → ℤ) (R_int : ℕ),
        (∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) →
        (∀ i : Fin n, (lam i).natAbs ≤ R_int) →
        |tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| ≤
          (R_int : ℝ) * |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)|) ∧
      (∀ (lam : Fin n → ℤ) (R_int : ℕ),
        (∀ i : Fin n, (lam i).natAbs ≤ R_int) →
        ∀ j : Fin (r_star - 1), |etaLat lam j| ≤ (2 * B * R_int : ℤ)) ∧
      (∀ v : Fin n → ℂ, (∑ i : Fin n, (b i : ℂ) * v i = 0) →
        ∃ α_v : Fin (r_star - 1) → ℂ,
          ∀ lam : Fin n → ℤ, (∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) →
            ∑ i : Fin n, (lam i : ℂ) * v i =
              ∑ j : Fin (r_star - 1), α_v j * (etaLat lam j : ℂ)) := by
  classical
  -- Step 1: Extract an invertible `r_star × r_star` column submatrix `A₀ = A_star.submatrix id f₀`!
  let M_Q : Matrix (Fin r_star) (Fin n) ℚ := Matrix.of fun u i => (A_star u i : ℚ)
  have hcol_span : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i : Fin n => fun u : Fin r_star => M_Q u i))) =
      r_star := by
    have hrow_rank : M_Q.rank = r_star := by
      rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
      have hcolT : M_Qᵀ.col = (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)) := rfl
      rw [hcolT, finrank_span_eq_card hA_ind, Fintype.card_fin]
    have hcolM : (fun i : Fin n => fun u : Fin r_star => M_Q u i) = M_Q.col := rfl
    rw [hcolM, Matrix.finrank_span_range_col, hrow_rank]
  obtain ⟨I_col, hI_sub, hI_span, hI_ind⟩ := exists_linearIndependent ℚ (Set.range (fun i : Fin n => fun u : Fin r_star => M_Q u i))
  have hI_fin : I_col.Finite := (Set.finite_range _).subset hI_sub
  let : Fintype I_col := hI_fin.fintype
  have hI_card : Fintype.card I_col = r_star := by
    have h1 := finrank_span_eq_card (R := ℚ) hI_ind
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hI_span, hcol_span] at h1
    exact h1.symm
  let e_I : Fin r_star ≃ I_col := (Fintype.equivFinOfCardEq hI_card).symm
  have hf_ex : ∀ a : Fin r_star, ∃ i : Fin n, (fun u => M_Q u i) = (e_I a).val := fun a => hI_sub (e_I a).property
  choose f₀ hf₀ using hf_ex
  let A₀ : Matrix (Fin r_star) (Fin r_star) ℤ := A_star.submatrix id f₀
  let D₀ : ℤ := A₀.det
  have hD₀_ne : D₀ ≠ 0 := by
    have hA₀_col_ind : LinearIndependent ℚ (fun a : Fin r_star => fun u : Fin r_star => (A₀ u a : ℚ)) := by
      have hcomp : (fun a : Fin r_star => fun u : Fin r_star => (A₀ u a : ℚ)) =
          (fun x : I_col => (x : Fin r_star → ℚ)) ∘ e_I := by
        ext a u; exact congrFun (hf₀ a) u
      rw [hcomp]
      exact hI_ind.comp e_I e_I.injective
    have hA₀_det_q : ((A₀.map (Int.castRingHom ℚ)).det) ≠ 0 := by
      have hT_ind : LinearIndependent ℚ (A₀.map (Int.castRingHom ℚ))ᵀ.row := hA₀_col_ind
      have hunit : IsUnit (A₀.map (Int.castRingHom ℚ))ᵀ :=
        Matrix.linearIndependent_row_iff_isUnit.mp hT_ind
      have hdet_T : (A₀.map (Int.castRingHom ℚ))ᵀ.det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
      rwa [Matrix.det_transpose] at hdet_T
    intro h0
    have hcast : ((A₀.map (Int.castRingHom ℚ)).det) = (D₀ : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) A₀).symm
    rw [hcast, h0, Int.cast_zero] at hA₀_det_q
    exact hA₀_det_q rfl
  -- Step 2: Since `b ≠ 0` and `b ∈ rowspan_ℚ(A_star)`, `b ∘ f₀ ≠ 0`, so pick `a₀` with `b (f₀ a₀) ≠ 0`!
  obtain ⟨qb, hqb⟩ := hb_span
  have ha₀_ex : ∃ a₀ : Fin r_star, b (f₀ a₀) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hqb0 : ∀ u : Fin r_star, qb u = 0 := by
      have hmul0 : qb ᵥ* (A₀.map (Int.castRingHom ℚ)) = 0 := by
        ext a
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply]
        have hba := hqb (f₀ a)
        rw [hall a, Int.cast_zero] at hba
        simpa [A₀] using hba.symm
      have hu : IsUnit (A₀.map (Int.castRingHom ℚ)).det := by
        have hcast : ((A₀.map (Int.castRingHom ℚ)).det) = (D₀ : ℚ) :=
          (RingHom.map_det (Int.castRingHom ℚ) A₀).symm
        rw [hcast]
        exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hD₀_ne)
      have hinv := congrArg (fun v => v ᵥ* (A₀.map (Int.castRingHom ℚ))⁻¹) hmul0
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one, Matrix.zero_vecMul] at hinv
      exact fun u => congrFun hinv u
    apply hb_ne; funext i
    have hi := hqb i
    simp [hqb0] at hi
    exact hi
  obtain ⟨a₀, ha₀_ne⟩ := ha₀_ex
  -- Step 3: Build `idx : Fin (r_star - 1) → Fin r_star` avoiding `a₀`, and `etaLat`!
  let d : ℕ := r_star - 1
  let e_r : Fin r_star ≃ Fin (d + 1) := finCongr (by omega)
  let idx : Fin d → Fin r_star := fun j => e_r.symm ((e_r a₀).succAbove j)
  let etaLat : (Fin n → ℤ) → Fin d → ℤ := fun lam j =>
    b (f₀ a₀) * lam (f₀ (idx j)) - b (f₀ (idx j)) * lam (f₀ a₀)
  have hsum_avoid : ∀ {R : Type} [AddCommMonoid R] (F : Fin r_star → R), F a₀ = 0 →
      ∑ a : Fin r_star, F a = ∑ j : Fin d, F (idx j) := by
    intro R _ F hFa₀
    rw [← Equiv.sum_comp e_r.symm F, Fin.sum_univ_succAbove _ (e_r a₀)]
    simp [idx, hFa₀]
  -- Step 4: Adjugate identity `B_adj := A₀.adjugate`, `A₀ * B_adj = D₀ • 1`!
  let B_adj : Matrix (Fin r_star) (Fin r_star) ℤ := A₀.adjugate
  have hA₀_Badj : A₀ * B_adj = D₀ • (1 : Matrix (Fin r_star) (Fin r_star) ℤ) :=
    Matrix.mul_adjugate A₀
  have hadj_id : ∀ {R : Type} [CommRing R] (v : Fin n → R) (x : Fin n → R) (c : Fin r_star → R),
      (∀ i : Fin n, x i = ∑ u : Fin r_star, c u * (A_star u i : R)) →
      ∑ a : Fin r_star, x (f₀ a) * (∑ u : Fin r_star, (B_adj a u : R) * ∑ i : Fin n, (A_star u i : R) * v i) =
      (D₀ : R) * ∑ i : Fin n, x i * v i := by
    intro R _ v x c hx
    let W : Fin r_star → R := fun u => ∑ i : Fin n, (A_star u i : R) * v i
    have hRHS : ∑ i : Fin n, x i * v i = ∑ u : Fin r_star, c u * W u := by
      simp_rw [hx, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [W]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hLHS : ∑ a : Fin r_star, x (f₀ a) * (∑ u : Fin r_star, (B_adj a u : R) * W u) =
        ∑ u : Fin r_star, (∑ u' : Fin r_star, c u' * (∑ a : Fin r_star, (A₀ u' a : R) * (B_adj a u : R))) * W u := by
      simp_rw [hx (f₀ _), Finset.sum_mul, Finset.mul_sum]
      trans (∑ a : Fin r_star, ∑ u : Fin r_star, ∑ u' : Fin r_star,
          c u' * (A₀ u' a : R) * (B_adj a u : R) * W u)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        refine Finset.sum_congr rfl fun u' _ => by simp [A₀]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
    have hAB_entry : ∀ u' u : Fin r_star,
        ∑ a : Fin r_star, (A₀ u' a : R) * (B_adj a u : R) = if u' = u then (D₀ : R) else 0 := by
      intro u' u
      have h1 := congrFun (congrFun hA₀_Badj u') u
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
      have h2 := congrArg (Int.cast : ℤ → R) h1
      simpa only [Int.cast_sum, Int.cast_mul, mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_zero] using h2
    rw [hRHS, hLHS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [hAB_entry, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]
    ring
  -- Step 5: Define `L_star`, `β`, `tildeAlpha` directly over `ℝ`!
  let L : Fin n → ℝ := fun i => Real.log (q i : ℝ)
  let L_star : Fin r_star → ℝ := fun a =>
    ∑ u : Fin r_star, (B_adj a u : ℝ) * ∑ i : Fin n, (A_star u i : ℝ) * L i
  let β : Fin d → ℝ := fun j => L_star (idx j) / ((D₀ : ℝ) * (b (f₀ a₀) : ℝ))
  let tildeAlpha : (Fin n → ℤ) → ℝ := fun lam => ∑ j : Fin d, β j * (etaLat lam j : ℝ)
  have hD₀r_ne : (D₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD₀_ne
  have hba₀r_ne : (b (f₀ a₀) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha₀_ne
  have htilde_sub_eq : ∀ (lam : Fin n → ℤ), (∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) →
      tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * L i =
        -((lam (f₀ a₀) : ℝ) / (b (f₀ a₀) : ℝ)) * (∑ i : Fin n, (b i : ℝ) * L i) := by
    rintro lam ⟨c, rfl⟩
    have hlam_id := hadj_id L (fun i => ((c ᵥ* A_star) i : ℝ)) (fun u => (c u : ℝ))
      (fun i => by simp [Matrix.vecMul, dotProduct])
    have hb_id := hadj_id L (fun i => (b i : ℝ)) (fun u => (qb u : ℝ)) (fun i => by
      have hi := congrArg (Rat.cast : ℚ → ℝ) (hqb i)
      simpa using hi)
    have hcomb : ∑ j : Fin d, (etaLat (c ᵥ* A_star) j : ℝ) * L_star (idx j) =
        (b (f₀ a₀) : ℝ) * ((D₀ : ℝ) * ∑ i : Fin n, ((c ᵥ* A_star) i : ℝ) * L i) -
        ((c ᵥ* A_star) (f₀ a₀) : ℝ) * ((D₀ : ℝ) * ∑ i : Fin n, (b i : ℝ) * L i) := by
      have hvan0 : ((b (f₀ a₀) : ℝ) * ((c ᵥ* A_star) (f₀ a₀) : ℝ) -
          (b (f₀ a₀) : ℝ) * ((c ᵥ* A_star) (f₀ a₀) : ℝ)) * L_star a₀ = 0 := by ring
      have hfull := hsum_avoid (fun a : Fin r_star =>
          ((b (f₀ a₀) : ℝ) * ((c ᵥ* A_star) (f₀ a) : ℝ) -
           (b (f₀ a) : ℝ) * ((c ᵥ* A_star) (f₀ a₀) : ℝ)) * L_star a) hvan0
      have hrew_j : ∀ j : Fin d,
          (etaLat (c ᵥ* A_star) j : ℝ) * L_star (idx j) =
          ((b (f₀ a₀) : ℝ) * ((c ᵥ* A_star) (f₀ (idx j)) : ℝ) -
           (b (f₀ (idx j)) : ℝ) * ((c ᵥ* A_star) (f₀ a₀) : ℝ)) * L_star (idx j) := fun j => by
        dsimp only [etaLat]; push_cast; ring
      simp_rw [hrew_j, ← hfull, sub_mul, Finset.sum_sub_distrib]
      have hA : ∑ a : Fin r_star, (b (f₀ a₀) : ℝ) * ((c ᵥ* A_star) (f₀ a) : ℝ) * L_star a =
          (b (f₀ a₀) : ℝ) * ∑ a : Fin r_star, ((c ᵥ* A_star) (f₀ a) : ℝ) * L_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hB : ∑ a : Fin r_star, (b (f₀ a) : ℝ) * ((c ᵥ* A_star) (f₀ a₀) : ℝ) * L_star a =
          ((c ᵥ* A_star) (f₀ a₀) : ℝ) * ∑ a : Fin r_star, (b (f₀ a) : ℝ) * L_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hA, hB, hlam_id, hb_id]
    have htilde_eq : tildeAlpha (c ᵥ* A_star) =
        (∑ j : Fin d, (etaLat (c ᵥ* A_star) j : ℝ) * L_star (idx j)) / ((D₀ : ℝ) * (b (f₀ a₀) : ℝ)) := by
      dsimp only [tildeAlpha, β]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [htilde_eq, hcomb]
    field_simp [hD₀r_ne, hba₀r_ne]
    ring
  refine ⟨etaLat, tildeAlpha, β, fun _ _ => rfl, ?_, ?_, ?_⟩
  · -- Real error bound `|tildeAlpha lam - α lam| ≤ R_int * |Λ|`!
    intro lam R_int hspan hlam_R
    rw [htilde_sub_eq lam hspan, abs_mul, abs_neg, abs_div]
    have hb1 : (1 : ℝ) ≤ |(b (f₀ a₀) : ℝ)| := by
      have : 1 ≤ (b (f₀ a₀)).natAbs := Int.natAbs_pos.mpr ha₀_ne
      have : (1 : ℝ) ≤ ((b (f₀ a₀)).natAbs : ℝ) := by exact_mod_cast this
      rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hlam_le : |(lam (f₀ a₀) : ℝ)| ≤ (R_int : ℝ) := by
      have : ((lam (f₀ a₀)).natAbs : ℝ) ≤ (R_int : ℝ) := by exact_mod_cast hlam_R (f₀ a₀)
      rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hdiv_le : |(lam (f₀ a₀) : ℝ)| / |(b (f₀ a₀) : ℝ)| ≤ (R_int : ℝ) := by
      calc |(lam (f₀ a₀) : ℝ)| / |(b (f₀ a₀) : ℝ)| ≤ |(lam (f₀ a₀) : ℝ)| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hb1
        _ = |(lam (f₀ a₀) : ℝ)| := div_one _
        _ ≤ (R_int : ℝ) := hlam_le
    exact mul_le_mul_of_nonneg_right hdiv_le (abs_nonneg _)
  · -- Integer bound `|etaLat lam j| ≤ 2 * B * R_int`!
    intro lam R_int hlam_R j
    dsimp only [etaLat]
    have h1 : |b (f₀ a₀)| ≤ (B : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hb_B (f₀ a₀)
    have h2 : |b (f₀ (idx j))| ≤ (B : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hb_B (f₀ (idx j))
    have h3 : |lam (f₀ (idx j))| ≤ (R_int : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hlam_R (f₀ (idx j))
    have h4 : |lam (f₀ a₀)| ≤ (R_int : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hlam_R (f₀ a₀)
    calc |b (f₀ a₀) * lam (f₀ (idx j)) - b (f₀ (idx j)) * lam (f₀ a₀)|
        ≤ |b (f₀ a₀) * lam (f₀ (idx j))| + |b (f₀ (idx j)) * lam (f₀ a₀)| := abs_sub _ _
      _ = |b (f₀ a₀)| * |lam (f₀ (idx j))| + |b (f₀ (idx j))| * |lam (f₀ a₀)| := by rw [abs_mul, abs_mul]
      _ ≤ (B : ℤ) * (R_int : ℤ) + (B : ℤ) * (R_int : ℤ) :=
          add_le_add (mul_le_mul h1 h3 (abs_nonneg _) (by positivity))
            (mul_le_mul h2 h4 (abs_nonneg _) (by positivity))
      _ = (2 * B * R_int : ℤ) := by push_cast; ring
  · -- Complex orthogonal decomposition for `laurListDeriv_vanish_of_PhiLat_zero`!
    intro v hv_orth
    let V_star : Fin r_star → ℂ := fun a =>
      ∑ u : Fin r_star, (B_adj a u : ℂ) * ∑ i : Fin n, (A_star u i : ℂ) * v i
    let α_v : Fin d → ℂ := fun j => V_star (idx j) / ((D₀ : ℂ) * (b (f₀ a₀) : ℂ))
    have hD₀c_ne : (D₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD₀_ne
    have hba₀c_ne : (b (f₀ a₀) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha₀_ne
    refine ⟨α_v, ?_⟩
    rintro lam ⟨c, rfl⟩
    have hlam_id := hadj_id v (fun i => ((c ᵥ* A_star) i : ℂ)) (fun u => (c u : ℂ))
      (fun i => by simp [Matrix.vecMul, dotProduct])
    have hb_id := hadj_id v (fun i => (b i : ℂ)) (fun u => (qb u : ℂ)) (fun i => by
      have hi := congrArg (Rat.cast : ℚ → ℂ) (hqb i)
      simpa using hi)
    rw [hv_orth, mul_zero] at hb_id
    have hvan0 : ((b (f₀ a₀) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ) -
        (b (f₀ a₀) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ)) * V_star a₀ = 0 := by ring
    have hfull := hsum_avoid (fun a : Fin r_star =>
        ((b (f₀ a₀) : ℂ) * ((c ᵥ* A_star) (f₀ a) : ℂ) -
         (b (f₀ a) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ)) * V_star a) hvan0
    have hcomb : ∑ j : Fin d, (etaLat (c ᵥ* A_star) j : ℂ) * V_star (idx j) =
        (b (f₀ a₀) : ℂ) * ((D₀ : ℂ) * ∑ i : Fin n, ((c ᵥ* A_star) i : ℂ) * v i) := by
      have hrew_j : ∀ j : Fin d,
          (etaLat (c ᵥ* A_star) j : ℂ) * V_star (idx j) =
          ((b (f₀ a₀) : ℂ) * ((c ᵥ* A_star) (f₀ (idx j)) : ℂ) -
           (b (f₀ (idx j)) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ)) * V_star (idx j) := fun j => by
        dsimp only [etaLat]; push_cast; ring
      simp_rw [hrew_j, ← hfull, sub_mul, Finset.sum_sub_distrib]
      have hA : ∑ a : Fin r_star, (b (f₀ a₀) : ℂ) * ((c ᵥ* A_star) (f₀ a) : ℂ) * V_star a =
          (b (f₀ a₀) : ℂ) * ∑ a : Fin r_star, ((c ᵥ* A_star) (f₀ a) : ℂ) * V_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hB : ∑ a : Fin r_star, (b (f₀ a) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ) * V_star a =
          ((c ᵥ* A_star) (f₀ a₀) : ℂ) * ∑ a : Fin r_star, (b (f₀ a) : ℂ) * V_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hA, hB, hlam_id, hb_id, mul_zero, sub_zero]
    have hRHS_eq : ∑ j : Fin d, α_v j * (etaLat (c ᵥ* A_star) j : ℂ) =
        (∑ j : Fin d, (etaLat (c ᵥ* A_star) j : ℂ) * V_star (idx j)) / ((D₀ : ℂ) * (b (f₀ a₀) : ℂ)) := by
      dsimp only [α_v]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hRHS_eq, hcomb]
    field_simp [hD₀c_ne, hba₀c_ne]

private lemma poly_contDiff (P : Polynomial ℝ) : ContDiff ℝ ⊤ (fun t => P.eval t) :=
  Polynomial.contDiff_aeval P ⊤

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

private lemma iteratedDeriv_eval_eq_zero_of_dvd_pow {P : Polynomial ℝ} {x₀ : ℝ} :
    ∀ {k s : ℕ}, (Polynomial.X - Polynomial.C x₀) ^ k ∣ P → s < k →
      iteratedDeriv s (fun t => P.eval t) x₀ = 0 := by
  intro k
  induction k generalizing P with
  | zero => intro s _ hs; omega
  | succ k ih =>
    intro s hdvd hs
    rcases hdvd with ⟨Q, hQ⟩
    cases s with
    | zero =>
      simp only [iteratedDeriv_zero, hQ, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_pow (Nat.succ_ne_zero k), zero_mul]
    | succ s =>
      rw [iteratedDeriv_succ']
      have hderiv_eq : deriv (fun t => P.eval t) = fun t => (Polynomial.derivative P).eval t := by
        funext t; exact P.deriv
      rw [hderiv_eq]
      have hdvd' : (Polynomial.X - Polynomial.C x₀) ^ k ∣ Polynomial.derivative P := by
        rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
        refine dvd_add ?_ ?_
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
        · rw [pow_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact ih hdvd' (by omega)

private lemma iteratedDeriv_poly_eq_zero_of_natDegree_lt {P : Polynomial ℝ} :
    ∀ {S : ℕ}, (∀ k, S ≤ k → P.coeff k = 0) → ∀ t : ℝ, iteratedDeriv S (fun u => P.eval u) t = 0 := by
  intro S
  induction S generalizing P with
  | zero =>
    intro hdeg t
    have hP0 : P = 0 := by ext k; exact hdeg k (Nat.zero_le k)
    simp [hP0, iteratedDeriv_zero]
  | succ S ih =>
    intro hdeg t
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (fun u => P.eval u) = fun u => (Polynomial.derivative P).eval u := by
      funext u; exact P.deriv
    rw [hderiv_eq]
    refine ih (fun k hk => ?_) t
    rw [Polynomial.coeff_derivative, hdeg (k + 1) (by omega), zero_mul]

private lemma iteratedDeriv_monic_pow_eq_factorial :
    ∀ (S : ℕ) (P : Polynomial ℝ), P.natDegree = S → P.Monic →
      ∀ t : ℝ, iteratedDeriv S (fun u => P.eval u) t = (S.factorial : ℝ) := by
  intro S
  induction S with
  | zero =>
    intro P hdeg hmon t
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
    simp [hP1, iteratedDeriv_zero]
  | succ S ih =>
    intro P hdeg hmon t
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (fun u => P.eval u) = fun u => (Polynomial.derivative P).eval u := by
      funext u; exact P.deriv
    rw [hderiv_eq]
    let Q : Polynomial ℝ := Polynomial.C (((S + 1 : ℕ) : ℝ)⁻¹) * Polynomial.derivative P
    have hS1_ne : ((S + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hP'_eq : Polynomial.derivative P = Polynomial.C ((S + 1 : ℕ) : ℝ) * Q := by
      dsimp [Q]; rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hS1_ne, Polynomial.C_1, one_mul]
    have hQ_deg : Q.natDegree = S := by
      have h1 : (Polynomial.derivative P).natDegree = S := by
        have hlc : (Polynomial.derivative P).coeff S ≠ 0 := by
          rw [Polynomial.coeff_derivative, ← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, one_mul]
          exact_mod_cast hS1_ne
        have hle := Polynomial.natDegree_derivative_le P
        have hge := Polynomial.le_natDegree_of_ne_zero hlc
        omega
      dsimp [Q]
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hS1_ne), h1]
    have hQ_monic : Q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg]
      dsimp [Q]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative, ← hdeg, Polynomial.coeff_natDegree,
          hmon.leadingCoeff, one_mul, hdeg]
      have hS1_eq : (S : ℝ) + 1 = ((S + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hS1_eq, inv_mul_cancel₀ hS1_ne]
    have hfn : (fun u => (Polynomial.derivative P).eval u) =
        fun u => ((S + 1 : ℕ) : ℝ) * Q.eval u := by
      funext u; rw [hP'_eq, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hfn, iteratedDeriv_const_mul_field, ih Q hQ_deg hQ_monic t, Nat.factorial_succ]
    push_cast; ring

private lemma iteratedDeriv_taylor_poly {Δ : ℕ} (a : ℕ → ℝ) (x₀ : ℝ) :
    ∀ s < Δ,
      iteratedDeriv s (fun t =>
        (∑ r ∈ Finset.range Δ,
          Polynomial.C (a r / (r.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ r).eval t) x₀ =
      a s := by
  intro s hs
  let term : ℕ → Polynomial ℝ := fun r =>
    Polynomial.C (a r / (r.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ r
  have hsum_eval : (fun t => (∑ r ∈ Finset.range Δ, term r).eval t) =
      fun t => ∑ r ∈ Finset.range Δ, (term r).eval t := by
    funext t; exact poly_eval_finset_sum _ _ _
  have hderiv_sum : ∀ (m : ℕ) (S_set : Finset ℕ) (g : ℕ → ℝ → ℝ),
      (∀ r ∈ S_set, ContDiff ℝ ⊤ (g r)) →
      iteratedDeriv m (fun t => ∑ r ∈ S_set, g r t) x₀ =
        ∑ r ∈ S_set, iteratedDeriv m (g r) x₀ := by
    intro m S_set g hg
    classical
    induction S_set using Finset.induction_on generalizing m with
    | empty =>
      simp only [Finset.sum_empty]
      exact iteratedDeriv_const_zero (x := x₀)
    | insert r S_set hr ih =>
      have hfn : (fun t => ∑ k ∈ insert r S_set, g k t) =
          (fun t => g r t) + (fun t => ∑ k ∈ S_set, g k t) := by
        funext t; exact Finset.sum_insert hr
      rw [hfn, Finset.sum_insert hr, iteratedDeriv_add]
      · rw [ih m (fun k hk => hg k (Finset.mem_insert_of_mem hk))]
      · exact (hg r (Finset.mem_insert_self _ _)).contDiffAt.of_le (by simp)
      · have hcd : ContDiff ℝ ⊤ (fun t => ∑ k ∈ S_set, g k t) :=
          ContDiff.sum fun k hk => hg k (Finset.mem_insert_of_mem hk)
        exact hcd.contDiffAt.of_le (by simp)
  rw [hsum_eval, hderiv_sum s (Finset.range Δ) (fun r t => (term r).eval t)
      (fun r _ => poly_contDiff (term r))]
  rw [Finset.sum_eq_single s]
  · dsimp [term]
    have hfn : (fun t => (Polynomial.C (a s / (s.factorial : ℝ)) *
        (Polynomial.X - Polynomial.C x₀) ^ s).eval t) =
        fun t => (a s / (s.factorial : ℝ)) * ((Polynomial.X - Polynomial.C x₀) ^ s).eval t := by
      funext t; simp [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hfn, iteratedDeriv_const_mul_field]
    have hmon : ((Polynomial.X - Polynomial.C x₀) ^ s).Monic := (Polynomial.monic_X_sub_C x₀).pow s
    have hdeg : ((Polynomial.X - Polynomial.C x₀) ^ s).natDegree = s := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [iteratedDeriv_monic_pow_eq_factorial s _ hdeg hmon x₀]
    have hfac_ne : (s.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac_ne]
  · intro r _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine iteratedDeriv_poly_eq_zero_of_natDegree_lt (fun k hk => ?_) x₀
      dsimp [term]
      rw [Polynomial.coeff_C_mul]
      have hdeg : ((Polynomial.X - Polynomial.C x₀) ^ r).natDegree ≤ r := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : ((Polynomial.X - Polynomial.C x₀) ^ r).natDegree < k),
          mul_zero]
    · exact iteratedDeriv_eval_eq_zero_of_dvd_pow (k := r) (dvd_mul_left _ _) hgt
  · intro hns; exact absurd (Finset.mem_range.mpr hs) hns

set_option maxHeartbeats 800000 in
/-- **정리 43.5 (`hermite_interp_bound_double` — 배가 구간 `[0, 4 h]` 에르미트–롤 보간 상계)**:
노드 `2 * i` (`i < h`)에서 `f`의 미분이 `0 ≤ s < Δ`에 대해 `≤ M_d`이고,
전체 구간 `[0, 4 * h]`에서 `|f^{(h * Δ)}(ξ)| ≤ M_S`이면, 모든 `x ∈ [0, 4 * h]`에 대해:
$$|f(x)| \le \frac{(4 h)^{h \Delta}}{(h \Delta)!} M_S + (8 h)^{h \Delta + 2} M_d.$$
(이 정리를 `g(t) = F(t / 2)`에 적용하면 `s < h`에서의 영점으로부터 `s < 2 * h` 전체로 배가된다!) -/
theorem hermite_interp_bound_double {h Δ : ℕ} (hh : 1 ≤ h) (hΔ : 1 ≤ Δ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {M_S M_d : ℝ} (hMS : 0 ≤ M_S) (hMd : 0 ≤ M_d)
    (hfS : ∀ ξ ∈ Set.Icc (0 : ℝ) (4 * (h : ℝ)), |iteratedDeriv (h * Δ) f ξ| ≤ M_S)
    (hfd : ∀ i : Fin h, ∀ s < Δ, |iteratedDeriv s f ((2 * i.val : ℕ) : ℝ)| ≤ M_d)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (4 * (h : ℝ))) :
    |f x| ≤ ((4 * (h : ℝ)) ^ (h * Δ) / ((h * Δ).factorial : ℝ)) * M_S +
      (8 * (h : ℝ)) ^ (h * Δ + 2) * M_d := by
  set S : ℕ := h * Δ
  have hS_pos : 1 ≤ S := Nat.mul_pos hh hΔ
  let node : Fin h → ℝ := fun i => ((2 * i.val : ℕ) : ℝ)
  have hnode_in : ∀ i : Fin h, node i ∈ Set.Icc (0 : ℝ) (4 * (h : ℝ)) := by
    intro i; dsimp [node]
    have hi := i.isLt
    exact ⟨by positivity, by exact_mod_cast (show 2 * i.val ≤ 4 * h by omega)⟩
  have hnode_sep : ∀ i j : Fin h, i ≠ j → (2 : ℝ) ≤ |node i - node j| := by
    intro i j hij; dsimp [node]
    have hne : i.val ≠ j.val := fun h' => hij (Fin.ext h')
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (by push_cast; linarith [show (i.val : ℝ) + 1 ≤ (j.val : ℝ) by exact_mod_cast hlt])]
      push_cast; linarith [show (i.val : ℝ) + 1 ≤ (j.val : ℝ) by exact_mod_cast hlt]
    · rw [abs_of_pos (by push_cast; linarith [show (j.val : ℝ) + 1 ≤ (i.val : ℝ) by exact_mod_cast hgt])]
      push_cast; linarith [show (j.val : ℝ) + 1 ≤ (i.val : ℝ) by exact_mod_cast hgt]
  let L : Fin h → Polynomial ℝ := fun i =>
    ∏ j ∈ Finset.univ.erase i, Polynomial.C ((node i - node j)⁻¹) * (Polynomial.X - Polynomial.C (node j))
  let geomTrunc : ℝ → Polynomial ℝ := fun c =>
    ∑ k ∈ Finset.range Δ, Polynomial.C ((-c) ^ k) * Polynomial.X ^ k
  let invPoly : Fin h → Polynomial ℝ := fun i =>
    (∏ j ∈ Finset.univ.erase i, geomTrunc ((node i - node j)⁻¹)) ^ Δ
  let fTaylor : Fin h → Polynomial ℝ := fun i =>
    ∑ s ∈ Finset.range Δ, Polynomial.C (iteratedDeriv s f (node i) / (s.factorial : ℝ)) * Polynomial.X ^ s
  let T_u : Fin h → Polynomial ℝ := fun i =>
    ∑ r ∈ Finset.range Δ, Polynomial.C ((fTaylor i * invPoly i).coeff r) * Polynomial.X ^ r
  let T : Fin h → Polynomial ℝ := fun i => (T_u i).comp (Polynomial.X - Polynomial.C (node i))
  let Q : Polynomial ℝ := ∑ i : Fin h, (L i ^ Δ) * T i
  have hQ_deg : ∀ k, S ≤ k → Q.coeff k = 0 := by
    intro k hk; dsimp only [Q]; rw [poly_coeff_finset_sum]
    refine Finset.sum_eq_zero fun i _ => Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hL_deg : (L i).natDegree ≤ h - 1 := by
      dsimp only [L]
      calc Polynomial.natDegree (∏ j ∈ Finset.univ.erase i,
              Polynomial.C ((node i - node j)⁻¹) * (Polynomial.X - Polynomial.C (node j)))
          ≤ ∑ j ∈ Finset.univ.erase i,
              (Polynomial.C ((node i - node j)⁻¹) * (Polynomial.X - Polynomial.C (node j))).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact le_trans Polynomial.natDegree_mul_le (by simp)
        _ = h - 1 := by simp [Finset.card_erase_of_mem]
    have hT_deg : (T i).natDegree ≤ Δ - 1 := by
      dsimp only [T]
      have hTu_deg : (T_u i).natDegree ≤ Δ - 1 := by
        dsimp only [T_u]
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun r hr =>
          le_trans Polynomial.natDegree_mul_le (by simp; have := Finset.mem_range.mp hr; omega)⟩
      calc ((T_u i).comp (Polynomial.X - Polynomial.C (node i))).natDegree
          ≤ (T_u i).natDegree * (Polynomial.X - Polynomial.C (node i)).natDegree := Polynomial.natDegree_comp_le
        _ ≤ Δ - 1 := by rw [Polynomial.natDegree_X_sub_C, mul_one]; exact hTu_deg
    have hprod_deg : (L i ^ Δ * T i).natDegree ≤ (h - 1) * Δ + (Δ - 1) := by
      calc (L i ^ Δ * T i).natDegree
          ≤ (L i ^ Δ).natDegree + (T i).natDegree := Polynomial.natDegree_mul_le
        _ ≤ Δ * (L i).natDegree + (Δ - 1) := add_le_add Polynomial.natDegree_pow_le hT_deg
        _ ≤ Δ * (h - 1) + (Δ - 1) := add_le_add (Nat.mul_le_mul_left Δ hL_deg) le_rfl
        _ = (h - 1) * Δ + (Δ - 1) := by ring
    have hlt_S : (h - 1) * Δ + (Δ - 1) < S := by
      have : (h - 1) * Δ + Δ = h * Δ := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hh]
      dsimp [S]; omega
    omega
  have hQ_interp : ∀ j : Fin h, ∀ s < Δ,
      iteratedDeriv s (fun t => Q.eval t) (node j) = iteratedDeriv s f (node j) := by
    intro j s hs
    have hL_shift : ∀ i : Fin h,
        (L i).comp (Polynomial.X + Polynomial.C (node i)) =
          ∏ k ∈ Finset.univ.erase i, (1 + Polynomial.C ((node i - node k)⁻¹) * Polynomial.X) := by
      intro i; dsimp only [L]; rw [Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne_ik : node i - node k ≠ 0 := by
        have := hnode_sep i k (Finset.ne_of_mem_erase hk).symm
        intro h0; rw [h0, abs_zero] at this; linarith
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hring : Polynomial.C ((node i - node k)⁻¹) * (Polynomial.X + Polynomial.C (node i) - Polynomial.C (node k)) =
          Polynomial.C ((node i - node k)⁻¹ * (node i - node k)) +
            Polynomial.C ((node i - node k)⁻¹) * Polynomial.X := by
        rw [Polynomial.C_mul, Polynomial.C_sub]; ring
      rw [hring, inv_mul_cancel₀ hne_ik, Polynomial.C_1]
    have hgeom_inv : ∀ c : ℝ,
        Polynomial.X ^ Δ ∣ (1 + Polynomial.C c * Polynomial.X) * geomTrunc c - 1 := by
      intro c
      have htel : (1 + Polynomial.C c * Polynomial.X) * geomTrunc c =
          1 - Polynomial.C ((-c) ^ Δ) * Polynomial.X ^ Δ := by
        dsimp only [geomTrunc]; rw [add_mul, one_mul, Finset.mul_sum]
        have hshift : ∑ k ∈ Finset.range Δ,
            Polynomial.C c * Polynomial.X * (Polynomial.C ((-c) ^ k) * Polynomial.X ^ k) =
            ∑ k ∈ Finset.range Δ, -(Polynomial.C ((-c) ^ (k + 1)) * Polynomial.X ^ (k + 1)) :=
          Finset.sum_congr rfl fun k _ => by rw [pow_succ, pow_succ, Polynomial.C_mul, Polynomial.C_neg]; ring
        rw [hshift, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        let a : ℕ → Polynomial ℝ := fun k => Polynomial.C ((-c) ^ k) * Polynomial.X ^ k
        have htele : ∑ k ∈ Finset.range Δ, a k - ∑ k ∈ Finset.range Δ, a (k + 1) = a 0 - a Δ := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' a Δ
        have ha0 : a 0 = 1 := by simp [a]
        simpa [a, ha0] using htele
      rw [htel]; exact ⟨-Polynomial.C ((-c) ^ Δ), by ring⟩
    have hprod_inv : Polynomial.X ^ Δ ∣
        ((L j).comp (Polynomial.X + Polynomial.C (node j))) ^ Δ * invPoly j - 1 := by
      have h1 : ∀ (s_set : Finset (Fin h)) (A B : Fin h → Polynomial ℝ),
          (∀ k ∈ s_set, Polynomial.X ^ Δ ∣ A k * B k - 1) →
          Polynomial.X ^ Δ ∣ (∏ k ∈ s_set, A k) * (∏ k ∈ s_set, B k) - 1 := by
        intro s_set A B hAB; classical
        induction s_set using Finset.induction_on with
        | empty => simp
        | insert a s_set ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h1 := hAB a (Finset.mem_insert_self _ _)
          have h2 := ih (fun k hk => hAB k (Finset.mem_insert_of_mem hk))
          have hid : (A a * ∏ k ∈ s_set, A k) * (B a * ∏ k ∈ s_set, B k) - 1 =
              (A a * B a - 1) * ((∏ k ∈ s_set, A k) * (∏ k ∈ s_set, B k)) +
              ((∏ k ∈ s_set, A k) * (∏ k ∈ s_set, B k) - 1) := by ring
          rw [hid]; exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
      have hbase := h1 (Finset.univ.erase j)
        (fun k => 1 + Polynomial.C ((node j - node k)⁻¹) * Polynomial.X)
        (fun k => geomTrunc ((node j - node k)⁻¹)) (fun k _ => hgeom_inv _)
      rw [← hL_shift j] at hbase
      have hpow : Polynomial.X ^ Δ ∣
          ((L j).comp (Polynomial.X + Polynomial.C (node j)) *
            ∏ k ∈ Finset.univ.erase j, geomTrunc ((node j - node k)⁻¹)) ^ Δ - 1 ^ Δ :=
        dvd_trans hbase (sub_dvd_pow_sub_pow _ 1 Δ)
      rw [mul_pow, one_pow] at hpow; exact hpow
    have hTu_mod : Polynomial.X ^ Δ ∣ fTaylor j * invPoly j - T_u j := by
      rw [Polynomial.X_pow_dvd_iff]; intro d hd
      rw [Polynomial.coeff_sub]; dsimp only [T_u]
      rw [poly_coeff_finset_sum, Finset.sum_eq_single d]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, sub_self]
      · intro r _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro hnd; exact absurd (Finset.mem_range.mpr hd) hnd
    have hdiag_dvd : (Polynomial.X - Polynomial.C (node j)) ^ Δ ∣
        (L j ^ Δ) * T j - (fTaylor j).comp (Polynomial.X - Polynomial.C (node j)) := by
      have h_u : Polynomial.X ^ Δ ∣
          ((L j).comp (Polynomial.X + Polynomial.C (node j))) ^ Δ * T_u j - fTaylor j := by
        have hid : ((L j).comp (Polynomial.X + Polynomial.C (node j))) ^ Δ * T_u j - fTaylor j =
            fTaylor j * (((L j).comp (Polynomial.X + Polynomial.C (node j))) ^ Δ * invPoly j - 1) -
            ((L j).comp (Polynomial.X + Polynomial.C (node j))) ^ Δ * (fTaylor j * invPoly j - T_u j) := by ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right hprod_inv _) (dvd_mul_of_dvd_right hTu_mod _)
      rcases h_u with ⟨W, hW⟩
      refine ⟨W.comp (Polynomial.X - Polynomial.C (node j)), ?_⟩
      have hcomp := congrArg (fun P => P.comp (Polynomial.X - Polynomial.C (node j))) hW
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
      have hcancel : (L j).comp ((Polynomial.X + Polynomial.C (node j)).comp
          (Polynomial.X - Polynomial.C (node j))) = L j := by
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X]
      rw [Polynomial.comp_assoc, hcancel] at hcomp; exact hcomp
    have hQ_sub_dvd : (Polynomial.X - Polynomial.C (node j)) ^ Δ ∣
        Q - (fTaylor j).comp (Polynomial.X - Polynomial.C (node j)) := by
      have hsplit : Q = (L j ^ Δ) * T j + ∑ i ∈ Finset.univ.erase j, (L i ^ Δ) * T i := by
        dsimp only [Q]; exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      rw [hsplit, add_sub_right_comm]
      refine dvd_add hdiag_dvd (Finset.dvd_sum fun i hi => ?_)
      have hj_in : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ j⟩
      have hfactor : Polynomial.X - Polynomial.C (node j) ∣ L i := by
        dsimp only [L]; exact dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hj_in)
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hfactor Δ) _
    have hdiff_zero := iteratedDeriv_eval_eq_zero_of_dvd_pow hQ_sub_dvd hs
    have hfn_sub : (fun t => (Q - (fTaylor j).comp (Polynomial.X - Polynomial.C (node j))).eval t) =
        (fun t => Q.eval t) - (fun t => ((fTaylor j).comp (Polynomial.X - Polynomial.C (node j))).eval t) := by
      funext t; simp [Polynomial.eval_sub]
    rw [hfn_sub, iteratedDeriv_sub ((poly_contDiff Q).contDiffAt.of_le (by simp))
        ((poly_contDiff ((fTaylor j).comp (Polynomial.X - Polynomial.C (node j)))).contDiffAt.of_le (by simp))] at hdiff_zero
    rw [sub_eq_zero.mp hdiff_zero]
    have hcomp_taylor : (fTaylor j).comp (Polynomial.X - Polynomial.C (node j)) =
        ∑ r ∈ Finset.range Δ,
          Polynomial.C (iteratedDeriv r f (node j) / (r.factorial : ℝ)) *
            (Polynomial.X - Polynomial.C (node j)) ^ r := by
      dsimp only [fTaylor]; rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun r _ => by
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hcomp_taylor]
    exact iteratedDeriv_taylor_poly (fun r => iteratedDeriv r f (node j)) (node j) s hs
  -- Bound `|Q.eval x| ≤ (8 * h)^(S + 2) * M_d`!
  have hQ_bound : |Q.eval x| ≤ (8 * (h : ℝ)) ^ (S + 2) * M_d := by
    have h4h_ge1 : (1 : ℝ) ≤ 4 * (h : ℝ) := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith only [hh1]
    have hL_eval : ∀ i : Fin h, |(L i).eval x| ≤ (2 * (h : ℝ)) ^ (h - 1) := by
      intro i; dsimp only [L]; rw [Polynomial.eval_prod, Finset.abs_prod]
      calc ∏ j ∈ Finset.univ.erase i,
            |(Polynomial.C ((node i - node j)⁻¹) * (Polynomial.X - Polynomial.C (node j))).eval x|
          ≤ ∏ _j ∈ Finset.univ.erase i, (2 * (h : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
              abs_mul, abs_inv]
            have hsep : (2 : ℝ) ≤ |node i - node j| := hnode_sep i j (Finset.ne_of_mem_erase hj).symm
            have hnum : |x - node j| ≤ 4 * (h : ℝ) := by
              have hnj := hnode_in j; rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hnj.1, hnj.2]
            rw [inv_mul_eq_div, div_le_iff₀ (by linarith only [hsep])]
            have hh_nn : (0 : ℝ) ≤ (h : ℝ) := by positivity
            nlinarith only [hsep, hnum, hh_nn]
        _ = (2 * (h : ℝ)) ^ (h - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hgeom_l1 : ∀ c : ℝ, |c| ≤ 1 / 2 → polyL1Norm (geomTrunc c) ≤ 2 := by
      intro c hc
      have hdeg : ∀ k, Δ ≤ k → (geomTrunc c).coeff k = 0 := fun k hk => by
        dsimp only [geomTrunc]; rw [poly_coeff_finset_sum]
        refine Finset.sum_eq_zero fun r hr => by
          have := Finset.mem_range.mp hr; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      rw [polyL1Norm_eq_sum_range hdeg]
      calc ∑ k ∈ Finset.range Δ, |(geomTrunc c).coeff k|
          ≤ ∑ k ∈ Finset.range Δ, (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k hk => ?_
            dsimp only [geomTrunc]; rw [poly_coeff_finset_sum, Finset.sum_eq_single k]
            · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, abs_pow, abs_neg]
              exact pow_le_pow_left₀ (abs_nonneg c) hc k
            · intro r _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
            · intro hnk; exact absurd hk hnk
        _ ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) Δ]
            have hrew : ((1 / 2 : ℝ) ^ Δ - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ Δ := by ring
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ Δ := by positivity
            linarith only [hrew, hnn]
    have hinv_l1 : ∀ i : Fin h, polyL1Norm (invPoly i) ≤ (2 : ℝ) ^ ((h - 1) * Δ) := by
      intro i; dsimp only [invPoly]
      calc polyL1Norm ((∏ j ∈ Finset.univ.erase i, geomTrunc ((node i - node j)⁻¹)) ^ Δ)
          ≤ (polyL1Norm (∏ j ∈ Finset.univ.erase i, geomTrunc ((node i - node j)⁻¹))) ^ Δ := polyL1Norm_pow_le _ Δ
        _ ≤ (∏ j ∈ Finset.univ.erase i, polyL1Norm (geomTrunc ((node i - node j)⁻¹))) ^ Δ :=
            pow_le_pow_left₀ (polyL1Norm_nonneg _) (polyL1Norm_prod_le _ _) Δ
        _ ≤ (∏ _j ∈ Finset.univ.erase i, (2 : ℝ)) ^ Δ := by
            refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => polyL1Norm_nonneg _) ?_ Δ
            refine Finset.prod_le_prod₀ (fun _ _ => polyL1Norm_nonneg _) fun j hj => hgeom_l1 _ ?_
            rw [abs_inv]
            have hsep := hnode_sep i j (Finset.ne_of_mem_erase hj).symm
            rw [one_div, inv_le_inv₀ (by linarith only [hsep]) (by norm_num)]; exact hsep
        _ = (2 : ℝ) ^ ((h - 1) * Δ) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hfT_l1 : ∀ i : Fin h, polyL1Norm (fTaylor i) ≤ (Δ : ℝ) * M_d := by
      intro i
      have hdeg : ∀ k, Δ ≤ k → (fTaylor i).coeff k = 0 := fun k hk => by
        dsimp only [fTaylor]; rw [poly_coeff_finset_sum]
        refine Finset.sum_eq_zero fun r hr => by
          have := Finset.mem_range.mp hr; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      rw [polyL1Norm_eq_sum_range hdeg]
      calc ∑ k ∈ Finset.range Δ, |(fTaylor i).coeff k|
          ≤ ∑ _k ∈ Finset.range Δ, M_d := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt := Finset.mem_range.mp hk
            dsimp only [fTaylor]; rw [poly_coeff_finset_sum, Finset.sum_eq_single k]
            · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, abs_div,
                  abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
              have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
              calc |iteratedDeriv k f (node i)| / (k.factorial : ℝ)
                  ≤ |iteratedDeriv k f (node i)| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hfac_ge1
                _ = |iteratedDeriv k f (node i)| := div_one _
                _ ≤ M_d := hfd i k hk_lt
            · intro r _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
            · intro hnk; exact absurd hk hnk
        _ = (Δ : ℝ) * M_d := by simp
    have hTu_l1 : ∀ i : Fin h, polyL1Norm (T_u i) ≤ (Δ : ℝ) * (2 : ℝ) ^ ((h - 1) * Δ) * M_d := by
      intro i
      have hdeg : ∀ k, Δ ≤ k → (T_u i).coeff k = 0 := fun k hk => by
        dsimp only [T_u]; rw [poly_coeff_finset_sum]
        refine Finset.sum_eq_zero fun r hr => by
          have := Finset.mem_range.mp hr; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      have hle_prod : polyL1Norm (T_u i) ≤ polyL1Norm (fTaylor i * invPoly i) := by
        rw [polyL1Norm_eq_sum_range hdeg]
        calc ∑ k ∈ Finset.range Δ, |(T_u i).coeff k|
            = ∑ k ∈ Finset.range Δ, |(fTaylor i * invPoly i).coeff k| := by
              refine Finset.sum_congr rfl fun k hk => ?_
              dsimp only [T_u]; rw [poly_coeff_finset_sum, Finset.sum_eq_single k]
              · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
              · intro r _ hne; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
              · intro hnk; exact absurd hk hnk
          _ ≤ ∑ k ∈ Finset.range (max Δ ((fTaylor i * invPoly i).natDegree + 1)),
                |(fTaylor i * invPoly i).coeff k| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _)) (fun _ _ _ => abs_nonneg _)
          _ = polyL1Norm (fTaylor i * invPoly i) :=
              (polyL1Norm_eq_sum_range fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt
                (by have := le_max_right Δ ((fTaylor i * invPoly i).natDegree + 1); omega)).symm
      calc polyL1Norm (T_u i)
          ≤ polyL1Norm (fTaylor i * invPoly i) := hle_prod
        _ ≤ polyL1Norm (fTaylor i) * polyL1Norm (invPoly i) := polyL1Norm_mul_le _ _
        _ ≤ ((Δ : ℝ) * M_d) * (2 : ℝ) ^ ((h - 1) * Δ) :=
            mul_le_mul (hfT_l1 i) (hinv_l1 i) (polyL1Norm_nonneg _) (by positivity)
        _ = (Δ : ℝ) * (2 : ℝ) ^ ((h - 1) * Δ) * M_d := by ring
    dsimp only [Q]; rw [poly_eval_finset_sum]
    calc |∑ i : Fin h, ((L i ^ Δ) * T i).eval x|
        ≤ ∑ i : Fin h, |((L i ^ Δ) * T i).eval x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin h, ((Δ : ℝ) * (4 * (h : ℝ)) ^ S * M_d) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Polynomial.eval_mul, Polynomial.eval_pow, abs_mul, abs_pow]
          have h1 : |(L i).eval x| ^ Δ ≤ ((2 * (h : ℝ)) ^ (h - 1)) ^ Δ :=
            pow_le_pow_left₀ (abs_nonneg _) (hL_eval i) Δ
          have h2 : |(T i).eval x| ≤ polyL1Norm (T_u i) * (4 * (h : ℝ)) ^ Δ := by
            dsimp only [T]
            rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            refine abs_eval_le_polyL1Norm_mul_pow h4h_ge1 (fun k hk => ?_) ?_
            · dsimp only [T_u]; rw [poly_coeff_finset_sum]
              refine Finset.sum_eq_zero fun r hr => by
                have := Finset.mem_range.mp hr; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
            · have hni := hnode_in i; rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hni.1, hni.2]
          have h2' : |(T i).eval x| ≤ ((Δ : ℝ) * (2 : ℝ) ^ ((h - 1) * Δ) * M_d) * (4 * (h : ℝ)) ^ Δ :=
            le_trans h2 (mul_le_mul_of_nonneg_right (hTu_l1 i) (by positivity))
          calc |(L i).eval x| ^ Δ * |(T i).eval x|
              ≤ ((2 * (h : ℝ)) ^ (h - 1)) ^ Δ * (((Δ : ℝ) * (2 : ℝ) ^ ((h - 1) * Δ) * M_d) * (4 * (h : ℝ)) ^ Δ) :=
                mul_le_mul h1 h2' (abs_nonneg _) (by positivity)
            _ = (Δ : ℝ) * (((4 * (h : ℝ)) ^ ((h - 1) * Δ)) * (4 * (h : ℝ)) ^ Δ) * M_d := by
                calc ((2 * (h : ℝ)) ^ (h - 1)) ^ Δ * (((Δ : ℝ) * (2 : ℝ) ^ ((h - 1) * Δ) * M_d) * (4 * (h : ℝ)) ^ Δ)
                    = (Δ : ℝ) * (((2 * (h : ℝ)) ^ ((h - 1) * Δ) * (2 : ℝ) ^ ((h - 1) * Δ)) * (4 * (h : ℝ)) ^ Δ) * M_d := by
                      rw [← pow_mul]; ring
                  _ = (Δ : ℝ) * (((4 * (h : ℝ)) ^ ((h - 1) * Δ)) * (4 * (h : ℝ)) ^ Δ) * M_d := by
                      rw [← mul_pow, show 2 * (h : ℝ) * 2 = 4 * (h : ℝ) by ring]
            _ = (Δ : ℝ) * (4 * (h : ℝ)) ^ S * M_d := by
                rw [← pow_add]
                have hexp : (h - 1) * Δ + Δ = S := by dsimp [S]; rw [← Nat.add_one_mul, Nat.sub_add_cancel hh]
                rw [hexp]
      _ = (h : ℝ) * (Δ : ℝ) * (4 * (h : ℝ)) ^ S * M_d := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ (8 * (h : ℝ)) ^ (S + 2) * M_d := by
          have hS_le_2S : (h : ℝ) * (Δ : ℝ) ≤ (2 : ℝ) ^ S := by
            have hnat : h * Δ ≤ 2 ^ (h * Δ) := (Nat.lt_two_pow_self).le
            exact_mod_cast hnat
          have h8h_ge1 : (1 : ℝ) ≤ 8 * (h : ℝ) := by
            have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
            linarith only [hh1]
          have hmul_le : (h : ℝ) * (Δ : ℝ) * (4 * (h : ℝ)) ^ S ≤ (8 * (h : ℝ)) ^ (S + 2) := by
            calc (h : ℝ) * (Δ : ℝ) * (4 * (h : ℝ)) ^ S
                ≤ (2 : ℝ) ^ S * (4 * (h : ℝ)) ^ S := mul_le_mul_of_nonneg_right hS_le_2S (by positivity)
              _ = (8 * (h : ℝ)) ^ S := by rw [← mul_pow]; ring_nf
              _ ≤ (8 * (h : ℝ)) ^ (S + 2) := pow_le_pow_right₀ h8h_ge1 (by omega)
          exact mul_le_mul_of_nonneg_right hmul_le hMd
  -- Rolle remainder on `[0, 4 * h]`:
  have hrem : |f x - Q.eval x| ≤ ((4 * (h : ℝ)) ^ S / (S.factorial : ℝ)) * M_S := by
    by_cases hx_node : ∃ i : Fin h, x = node i
    · rcases hx_node with ⟨i, rfl⟩
      have h0 := hQ_interp i 0 (by omega); simp only [iteratedDeriv_zero] at h0
      rw [h0, sub_self, abs_zero]; positivity
    · push_neg at hx_node
      let ω : Polynomial ℝ := ∏ i : Fin h, (Polynomial.X - Polynomial.C (node i)) ^ Δ
      have hω_eval : ∀ t, ω.eval t = ∏ i : Fin h, (t - node i) ^ Δ := fun t => by
        dsimp only [ω]; rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun i _ => by simp
      have hω_ne : ω.eval x ≠ 0 := by
        rw [hω_eval]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero Δ (sub_ne_zero.mpr (hx_node i))
      have hω_abs : |ω.eval x| ≤ (4 * (h : ℝ)) ^ S := by
        rw [hω_eval, Finset.abs_prod]
        calc ∏ i : Fin h, |(x - node i) ^ Δ|
            ≤ ∏ _i : Fin h, (4 * (h : ℝ)) ^ Δ := by
              refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
              rw [abs_pow]; have hni := hnode_in i
              exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hni.1, hni.2]) Δ
          _ = (4 * (h : ℝ)) ^ S := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm Δ h]
      have hω_monic : ω.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C (node i)).pow Δ
      have hω_deg : ω.natDegree = S := by
        dsimp only [ω]
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C (node i)).pow Δ]
        simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, S]
      let c_ratio : ℝ := (f x - Q.eval x) / ω.eval x
      let φ : ℝ → ℝ := fun t => f t - Q.eval t - c_ratio * ω.eval t
      have hφ_cd : ContDiff ℝ ⊤ φ := (hf.sub (poly_contDiff Q)).sub (contDiff_const.mul (poly_contDiff ω))
      let baseList : List (ℝ × ℕ) := (List.finRange h).map fun i => (node i, Δ)
      let pts_all : List (ℝ × ℕ) :=
        baseList.filter (fun p => p.1 < x) ++ [(x, 1)] ++ baseList.filter (fun p => x < p.1)
      have hbase_pair : (baseList.map Prod.fst).Pairwise (· < ·) := by
        dsimp only [baseList]; rw [List.map_map, List.pairwise_map]
        exact (List.pairwise_lt_finRange h).imp fun {i j} hij => by
          dsimp only [Function.comp_apply, node]; exact_mod_cast (show 2 * i.val < 2 * j.val by omega)
      have hbase_disj : ∀ p ∈ baseList, p.1 < x ∨ x < p.1 := fun p hp => by
        rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact lt_or_gt_of_ne (hx_node i).symm
      have hpts_pair : (pts_all.map Prod.fst).Pairwise (· < ·) := by
        dsimp only [pts_all]; simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hbase_pair.sublist (List.Sublist.map Prod.fst List.filter_sublist), by simp, ?_⟩,
          hbase_pair.sublist (List.Sublist.map Prod.fst List.filter_sublist), ?_⟩
        · intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; exact of_decide_eq_true (List.mem_filter.mp hp).2
        · intro a ha b hb
          rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
          have hxq : x < q.1 := of_decide_eq_true (List.mem_filter.mp hq).2
          rcases List.mem_append.mp ha with ha1 | ha2
          · rcases List.mem_map.mp ha1 with ⟨p, hp, rfl⟩
            exact lt_trans (of_decide_eq_true (List.mem_filter.mp hp).2) hxq
          · simp only [List.mem_singleton] at ha2; subst ha2; exact hxq
      have hpts_mem : ∀ p ∈ pts_all, (0 : ℝ) ≤ p.1 ∧ p.1 ≤ 4 * (h : ℝ) ∧ 1 ≤ p.2 := by
        intro p hp; dsimp only [pts_all] at hp
        simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hp
        rcases hp with (⟨hp, _⟩ | rfl) | ⟨hp, _⟩
        · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact ⟨(hnode_in i).1, (hnode_in i).2, hΔ⟩
        · exact ⟨hx.1, hx.2, le_rfl⟩
        · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact ⟨(hnode_in i).1, (hnode_in i).2, hΔ⟩
      have hpts_zero : ∀ p ∈ pts_all, ∀ s < p.2, iteratedDeriv s φ p.1 = 0 := by
        intro p hp s hs; dsimp only [pts_all] at hp
        simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hp
        have hnode_zero : ∀ i : Fin h, s < Δ → iteratedDeriv s φ (node i) = 0 := fun i hsΔ => by
          have h1 : iteratedDeriv s φ (node i) =
              iteratedDeriv s f (node i) - iteratedDeriv s (fun t => Q.eval t) (node i) -
              c_ratio * iteratedDeriv s (fun t => ω.eval t) (node i) := by
            dsimp only [φ]
            have hcd_f : ContDiffAt ℝ s f (node i) := hf.contDiffAt.of_le (by simp)
            have hcd_Q : ContDiffAt ℝ s (fun t => Q.eval t) (node i) := (poly_contDiff Q).contDiffAt.of_le (by simp)
            have hcd_ω : ContDiffAt ℝ s (fun t => c_ratio * ω.eval t) (node i) :=
              (contDiff_const.mul (poly_contDiff ω)).contDiffAt.of_le (by simp)
            change iteratedDeriv s ((fun t => f t - Q.eval t) - (fun t => c_ratio * ω.eval t)) (node i) = _
            rw [iteratedDeriv_sub (hcd_f.sub hcd_Q) hcd_ω,
                show (fun t => f t - Q.eval t) = f - (fun t => Q.eval t) from rfl,
                iteratedDeriv_sub hcd_f hcd_Q, iteratedDeriv_const_mul_field]
          rw [h1, hQ_interp i s hsΔ, sub_self, zero_sub]
          have hω_dvd : (Polynomial.X - Polynomial.C (node i)) ^ Δ ∣ ω :=
            Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
          rw [iteratedDeriv_eval_eq_zero_of_dvd_pow hω_dvd hsΔ, mul_zero, neg_zero]
        rcases hp with (⟨hp, _⟩ | rfl) | ⟨hp, _⟩
        · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hnode_zero i hs
        · have hs0 : s = 0 := by omega
          subst hs0; simp only [iteratedDeriv_zero, φ, c_ratio]; rw [div_mul_cancel₀ _ hω_ne, sub_self]
        · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩; exact hnode_zero i hs
      have hpts_sum : S + 1 ≤ (pts_all.map Prod.snd).sum := by
        have hpart : ((baseList.filter (fun p => p.1 < x)).map Prod.snd).sum +
            ((baseList.filter (fun p => x < p.1)).map Prod.snd).sum = (baseList.map Prod.snd).sum := by
          have haux : ∀ L : List (ℝ × ℕ), (∀ p ∈ L, p.1 < x ∨ x < p.1) →
              ((L.filter (fun p => p.1 < x)).map Prod.snd).sum +
              ((L.filter (fun p => x < p.1)).map Prod.snd).sum = (L.map Prod.snd).sum := by
            intro L; induction L with
            | nil => intro _; simp
            | cons p tl ih =>
              intro hall
              have ih_tl := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
              rcases hall p (by simp) with hlt | hgt
              · simp only [List.filter_cons, decide_eq_true hlt, decide_eq_false (not_lt.mpr hlt.le),
                  Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
              · simp only [List.filter_cons, decide_eq_false (not_lt.mpr hgt.le), decide_eq_true hgt,
                  Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; omega
          exact haux baseList hbase_disj
        have hbase_sum : (baseList.map Prod.snd).sum = S := by
          dsimp only [baseList]; rw [List.map_map]
          have : (List.finRange h).map (Prod.snd ∘ fun i => (node i, Δ)) = List.replicate h Δ := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2; simp
          rw [this, List.sum_replicate, smul_eq_mul]
        dsimp only [pts_all]; simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
        omega
      obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
        exists_iteratedDeriv_eq_zero_of_mult_zeros S 0 (4 * (h : ℝ)) φ hφ_cd pts_all
          hpts_pair hpts_mem hpts_zero hpts_sum
      -- Evaluate `iteratedDeriv S φ ξ = 0`: `iteratedDeriv S Q = 0` and `iteratedDeriv S ω = S!`!
      have hQ_S : iteratedDeriv S (fun t => Q.eval t) ξ = 0 :=
        iteratedDeriv_poly_eq_zero_of_natDegree_lt hQ_deg ξ
      have hω_S : iteratedDeriv S (fun t => ω.eval t) ξ = (S.factorial : ℝ) :=
        iteratedDeriv_monic_pow_eq_factorial S ω hω_deg hω_monic ξ
      have hφ_S : iteratedDeriv S φ ξ =
          iteratedDeriv S f ξ - iteratedDeriv S (fun t => Q.eval t) ξ -
          c_ratio * iteratedDeriv S (fun t => ω.eval t) ξ := by
        dsimp only [φ]
        have hcd_f : ContDiffAt ℝ S f ξ := hf.contDiffAt.of_le (by simp)
        have hcd_Q : ContDiffAt ℝ S (fun t => Q.eval t) ξ := (poly_contDiff Q).contDiffAt.of_le (by simp)
        have hcd_ω : ContDiffAt ℝ S (fun t => c_ratio * ω.eval t) ξ :=
          (contDiff_const.mul (poly_contDiff ω)).contDiffAt.of_le (by simp)
        change iteratedDeriv S ((fun t => f t - Q.eval t) - (fun t => c_ratio * ω.eval t)) ξ = _
        rw [iteratedDeriv_sub (hcd_f.sub hcd_Q) hcd_ω,
            show (fun t => f t - Q.eval t) = f - (fun t => Q.eval t) from rfl,
            iteratedDeriv_sub hcd_f hcd_Q, iteratedDeriv_const_mul_field]
      rw [hφ_S, hQ_S, hω_S, sub_zero] at hξ_zero
      have hfac_ne : (S.factorial : ℝ) ≠ 0 := by positivity
      have hc_eq : c_ratio = iteratedDeriv S f ξ / (S.factorial : ℝ) := by
        have : c_ratio * (S.factorial : ℝ) = iteratedDeriv S f ξ := by linarith only [hξ_zero]
        exact (eq_div_iff hfac_ne).mpr this
      have hdiff_eq : f x - Q.eval x = (iteratedDeriv S f ξ / (S.factorial : ℝ)) * ω.eval x := by
        rw [← hc_eq]; dsimp only [c_ratio]; exact (div_mul_cancel₀ _ hω_ne).symm
      rw [hdiff_eq, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (S.factorial : ℝ))]
      calc |iteratedDeriv S f ξ| / (S.factorial : ℝ) * |ω.eval x|
          ≤ (M_S / (S.factorial : ℝ)) * (4 * (h : ℝ)) ^ S :=
            mul_le_mul (div_le_div_of_nonneg_right (hfS ξ hξ_mem) (by positivity)) hω_abs (abs_nonneg _) (by positivity)
        _ = ((4 * (h : ℝ)) ^ S / (S.factorial : ℝ)) * M_S := by ring
  calc |f x| = |(f x - Q.eval x) + Q.eval x| := by ring_nf
    _ ≤ |f x - Q.eval x| + |Q.eval x| := abs_add_le _ _
    _ ≤ ((4 * (h : ℝ)) ^ S / (S.factorial : ℝ)) * M_S + (8 * (h : ℝ)) ^ (S + 2) * M_d :=
        add_le_add hrem hQ_bound

/-- 실수 다중지수 선형 소멸 보조정리 (다항 계수 전개 없이 `k`에 대한 8줄 귀납법!):
`PhiLat S c etaLat q (τ + σ) s = 0`이 모든 `|σ| ≤ k`에서 성립하면
`∑ lam ∈ S, c lam * (∏ j, etaLat lam j ^ τ j) * (∑ j, β j * etaLat lam j) ^ k * ∏ i, q i ^ (s * lam i) = 0`! -/
private lemma sum_PhiLat_pow_linear_real_eq_zero {n d : ℕ}
    {S : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ} {q : Fin n → ℕ}
    {β : Fin d → ℝ} {s : ℕ} :
    ∀ (k : ℕ) (τ : Fin d → ℕ),
      (∀ σ : Fin d → ℕ, (∑ j : Fin d, σ j) ≤ k →
        PhiLat S c etaLat q (fun j => τ j + σ j) s = 0) →
      ∑ lam ∈ S, (c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
        (∑ j : Fin d, β j * (etaLat lam j : ℝ)) ^ k *
        (∏ i : Fin n, (q i : ℝ) ^ ((s : ℤ) * lam i)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro τ hvan
    have h0 := hvan 0 (by simp)
    have hcast := congrArg (Rat.cast : ℚ → ℝ) h0
    simpa [PhiLat] using hcast
  | succ k ih =>
    intro τ hvan
    have hexpand : ∀ lam ∈ S,
        (c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
          (∑ j : Fin d, β j * (etaLat lam j : ℝ)) ^ (k + 1) *
          (∏ i : Fin n, (q i : ℝ) ^ ((s : ℤ) * lam i)) =
        ∑ j₀ : Fin d, β j₀ * ((c lam : ℝ) *
          (∏ j : Fin d, (etaLat lam j : ℝ) ^ (Function.update τ j₀ (τ j₀ + 1) j)) *
          (∑ j : Fin d, β j * (etaLat lam j : ℝ)) ^ k *
          (∏ i : Fin n, (q i : ℝ) ^ ((s : ℤ) * lam i))) := fun lam _ => by
      rw [pow_succ, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      have hprod : ∏ j : Fin d, (etaLat lam j : ℝ) ^ (Function.update τ j₀ (τ j₀ + 1) j) =
          (etaLat lam j₀ : ℝ) * ∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
            Function.update_self, pow_succ']
        have heq_er : ∏ j ∈ Finset.univ.erase j₀, (etaLat lam j : ℝ) ^ (Function.update τ j₀ (τ j₀ + 1) j) =
            ∏ j ∈ Finset.univ.erase j₀, (etaLat lam j : ℝ) ^ (τ j) :=
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [heq_er]; ring
      rw [hprod]; ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j₀ _ => ?_
    rw [← Finset.mul_sum]
    have hih := ih (Function.update τ j₀ (τ j₀ + 1)) fun σ hσ => by
      let σ' : Fin d → ℕ := Function.update σ j₀ (σ j₀ + 1)
      have hsum' : ∑ j : Fin d, σ' j ≤ k + 1 := by
        have h1 : ∑ j : Fin d, σ' j = (∑ j : Fin d, σ j) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          have heq_er : ∑ j ∈ Finset.univ.erase j₀, σ' j = ∑ j ∈ Finset.univ.erase j₀, σ j :=
            Finset.sum_congr rfl fun j hj => by dsimp only [σ']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          dsimp only [σ']; rw [Function.update_self, heq_er]; ring
        omega
      have hfun : (fun j => Function.update τ j₀ (τ j₀ + 1) j + σ j) = (fun j => τ j + σ' j) := by
        funext j; dsimp only [σ']
        by_cases hj : j = j₀
        · subst hj; simp; ring
        · simp [Function.update_of_ne hj]
      rw [hfun]; exact hvan σ' hsum'
    rw [hih, mul_zero]

/-- 지수함수 합 `f(t) = ∑ x ∈ S, a x * exp (t * α x)`의 `k`-계 도함수 공식! -/
private lemma iteratedDeriv_exp_sum {ι : Type*} (S : Finset ι) (a α : ι → ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun u : ℝ => ∑ x ∈ S, a x * Real.exp (u * α x)) t =
        ∑ x ∈ S, a x * (α x) ^ k * Real.exp (t * α x) := by
  intro k
  induction k generalizing a with
  | zero => intro t; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro t
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun u : ℝ => ∑ x ∈ S, a x * Real.exp (u * α x)) =
        fun u : ℝ => ∑ x ∈ S, (a x * α x) * Real.exp (u * α x) := by
      funext u
      have hterm : ∀ x ∈ S, HasDerivAt (fun y : ℝ => a x * Real.exp (y * α x))
          ((a x * α x) * Real.exp (u * α x)) u := fun x _ => by
        have h1 : HasDerivAt (fun y : ℝ => y * α x) (α x) u := by
          simpa using (hasDerivAt_id u).mul_const (α x)
        have h2 := (h1.exp).const_mul (a x)
        convert h2 using 1; ring
      exact (HasDerivAt.fun_sum hterm).deriv
    rw [hderiv, ih (fun x => a x * α x) t]
    refine Finset.sum_congr rfl fun x _ => by rw [pow_succ']; ring

/-- **정리 43.6 (`archimedean_phase1_double_step` — 아르키메데스 슬랩–에르미트 1단계 배가)**:
`PhiLat S c etaLat q τ s = 0`이 모든 `s < H`, `τ ∈ simplexFinset d T`에서 성립하고,
모든 `lam ∈ S`에서 `|tildeAlpha lam| ≤ ε_slab` (`6 * ε_slab / Δ ≤ exp (-100 * n)`)이며
`|tildeAlpha lam - ∑ i, lam i * log (q i)| ≤ δ_err`이고
`log Λ` (즉 `δ_err`)가 에르미트 계수·분모 크기보다 충분히 작으면,
**모든 `s < 2 * H`, `τ ∈ simplexFinset d (T - Δ)`에서 `PhiLat S c etaLat q τ s = 0`**! -/
theorem archimedean_phase1_double_step {n d H Δ T C_coef E_max : ℕ}
    (hn : 1 ≤ n) (hH : 1 ≤ H) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {S : Finset (Fin n → ℤ)}
    (hL_max : ∀ lam ∈ S, ∀ i, (lam i).natAbs ≤ L_max i)
    {c : (Fin n → ℤ) → ℤ} {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (hS_pos : 1 ≤ S.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    {tildeAlpha : (Fin n → ℤ) → ℝ} {β : Fin d → ℝ}
    (htilde_lin : ∀ lam ∈ S, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℝ))
    {ε_slab δ_err η_floor : ℝ} (hε_pos : 0 < ε_slab) (hδ_nn : 0 ≤ δ_err) (hη_pos : 0 < η_floor)
    (hslab_tilde : ∀ lam ∈ S, |tildeAlpha lam| ≤ ε_slab)
    (hslab_diff : ∀ lam ∈ S, |tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| ≤ δ_err)
    (hslab_ratio : 6 * ε_slab / (Δ : ℝ) ≤ Real.exp (-(100 * (n : ℝ))))
    (hδ_small1 : 2 * (H : ℝ) * δ_err ≤ 1)
    (harch_main : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T : ℝ) * Real.log (E_max : ℝ) +
      2 * (H : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) + 2 * (H : ℝ) * ε_slab + 2 <
      100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ))
    (harch_err : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T : ℝ) * Real.log (E_max : ℝ) +
      2 * (H : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) + 2 * (H : ℝ) * ε_slab +
      ((H * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H : ℝ)) +
      (Δ : ℝ) * Real.log (max 1 ε_slab) + Real.log (4 * (H : ℝ) * δ_err + η_floor) < -2)
    (hvan : ∀ s < H, ∀ τ ∈ simplexFinset d T, PhiLat S c etaLat q τ s = 0) :
    ∀ s < 2 * H, ∀ τ ∈ simplexFinset d (T - Δ), PhiLat S c etaLat q τ s = 0 := by
  intro s hs τ hτ
  by_cases hsH : s < H
  · exact hvan s hsH τ (mem_simplexFinset.mpr (le_trans (mem_simplexFinset.mp hτ) (Nat.sub_le T Δ)))
  -- For `H ≤ s < 2 * H`, apply `hermite_interp_bound_double` to `f(t) = ∑ c_lam (∏ eta^τ) exp((t/2) * tildeAlpha lam)`!
  let a : (Fin n → ℤ) → ℝ := fun lam =>
    (c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j))
  let f : ℝ → ℝ := fun t => ∑ lam ∈ S, a lam * Real.exp (t * (tildeAlpha lam / 2))
  have hf_cd : ContDiff ℝ ⊤ f :=
    ContDiff.sum fun lam _ => contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const))
  let W_shift : ℝ := ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
  have hW_nn : 0 ≤ W_shift := Finset.sum_nonneg fun i _ => by positivity
  -- Bound `|a lam| ≤ C_coef * E_max^T` for `lam ∈ S`!
  have ha_bd : ∀ lam ∈ S, |a lam| ≤ (C_coef : ℝ) * (E_max : ℝ) ^ T := fun lam hlam => by
    dsimp only [a]; rw [abs_mul, Finset.abs_prod]
    have h1 : |(c lam : ℝ)| ≤ (C_coef : ℝ) := by exact_mod_cast hC lam hlam
    have h2 : ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)| ≤ (E_max : ℝ) ^ T := by
      have hτ_le : ∑ j : Fin d, τ j ≤ T := le_trans (mem_simplexFinset.mp hτ) (Nat.sub_le T Δ)
      calc ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)|
          ≤ ∏ j : Fin d, (E_max : ℝ) ^ (τ j) := by
            gcongr with j _; rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hE lam hlam j) _
        _ = (E_max : ℝ) ^ (∑ j : Fin d, τ j) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ (E_max : ℝ) ^ T := pow_le_pow_right₀ (by exact_mod_cast hE_pos) hτ_le
    exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
  let A_tot : ℝ := (S.card : ℝ) * (C_coef : ℝ) * (E_max : ℝ) ^ T
  have hA_pos : 0 < A_tot := by
    have h1 : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
    have h2 : (0 : ℝ) < (C_coef : ℝ) := by exact_mod_cast hC_pos
    have h3 : (0 : ℝ) < (E_max : ℝ) := by exact_mod_cast hE_pos
    positivity
  have hlogA : Real.log A_tot = Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T : ℝ) * Real.log (E_max : ℝ) := by
    have h1 : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
    have h2 : (0 : ℝ) < (C_coef : ℝ) := by exact_mod_cast hC_pos
    have h3 : (0 : ℝ) < (E_max : ℝ) := by exact_mod_cast hE_pos
    dsimp only [A_tot]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne', Real.log_pow]
  -- 1) Derivative bound `M_S` on `[0, 4 * H]`!
  let M_S : ℝ := A_tot * (ε_slab / 2) ^ (H * Δ) * Real.exp (2 * (H : ℝ) * ε_slab)
  have hfS : ∀ ξ ∈ Set.Icc (0 : ℝ) (4 * (H : ℝ)), |iteratedDeriv (H * Δ) f ξ| ≤ M_S := fun ξ hξ => by
    rw [iteratedDeriv_exp_sum S a (fun lam => tildeAlpha lam / 2) (H * Δ) ξ]
    calc |∑ lam ∈ S, a lam * (tildeAlpha lam / 2) ^ (H * Δ) * Real.exp (ξ * (tildeAlpha lam / 2))|
        ≤ ∑ lam ∈ S, |a lam * (tildeAlpha lam / 2) ^ (H * Δ) * Real.exp (ξ * (tildeAlpha lam / 2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _lam ∈ S, ((C_coef : ℝ) * (E_max : ℝ) ^ T * (ε_slab / 2) ^ (H * Δ) * Real.exp (2 * (H : ℝ) * ε_slab)) := by
          refine Finset.sum_le_sum fun lam hlam => ?_
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          have h1 := ha_bd lam hlam
          have h2 : |tildeAlpha lam / 2| ^ (H * Δ) ≤ (ε_slab / 2) ^ (H * Δ) := by
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right (hslab_tilde lam hlam) (by norm_num)
          have h3 : Real.exp (ξ * (tildeAlpha lam / 2)) ≤ Real.exp (2 * (H : ℝ) * ε_slab) := by
            refine Real.exp_le_exp.mpr ?_
            have hle1 : ξ * (tildeAlpha lam / 2) ≤ ξ * (ε_slab / 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((abs_le.mp (hslab_tilde lam hlam)).2) (by norm_num)) hξ.1
            have hle2 : ξ * (ε_slab / 2) ≤ 4 * (H : ℝ) * (ε_slab / 2) :=
              mul_le_mul_of_nonneg_right hξ.2 (by positivity)
            linarith only [hle1, hle2]
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
      _ = M_S := by simp [Finset.sum_const, nsmul_eq_mul, M_S, A_tot]; ring
  -- 2) Node error bound `M_d` at `2 * i` (`i < H`, `k < Δ`)!
  let M_d : ℝ := A_tot * (max 1 ε_slab) ^ Δ * Real.exp (2 * (H : ℝ) * ε_slab) * (4 * (H : ℝ) * δ_err)
  have hprod_exp_eq : ∀ (m : ℕ) (lam : Fin n → ℤ),
      ∏ i : Fin n, (q i : ℝ) ^ ((m : ℤ) * lam i) =
        Real.exp ((m : ℝ) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)) := fun m lam => by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hqi_pos : (0 : ℝ) < (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 0 < q i)
    rw [← Real.rpow_intCast (q i : ℝ), Real.rpow_def_of_pos hqi_pos]
    congr 1; push_cast; ring
  have hdiff_exp_bd : ∀ (m : ℕ) (hm : m < 2 * H) (lam : Fin n → ℤ), lam ∈ S →
      |Real.exp ((m : ℝ) * tildeAlpha lam) - ∏ i : Fin n, (q i : ℝ) ^ ((m : ℤ) * lam i)| ≤
        Real.exp (2 * (H : ℝ) * ε_slab) * (4 * (H : ℝ) * δ_err) := fun m hm lam hlam => by
    rw [hprod_exp_eq m lam]
    set α_lam := ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)
    have hfac : Real.exp ((m : ℝ) * tildeAlpha lam) - Real.exp ((m : ℝ) * α_lam) =
        Real.exp ((m : ℝ) * tildeAlpha lam) * (1 - Real.exp ((m : ℝ) * (α_lam - tildeAlpha lam))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    have harg_le : |(m : ℝ) * (α_lam - tildeAlpha lam)| ≤ 2 * (H : ℝ) * δ_err := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_sub_comm]
      have hm_r : (m : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (le_of_lt hm)
      exact mul_le_mul hm_r (hslab_diff lam hlam) (abs_nonneg _) (by positivity)
    have hexp_sub : |Real.exp ((m : ℝ) * (α_lam - tildeAlpha lam)) - 1| ≤ 4 * (H : ℝ) * δ_err := by
      have h1 := Real.abs_exp_sub_one_le (le_trans harg_le hδ_small1)
      linarith only [h1, harg_le]
    have hexp_m : Real.exp ((m : ℝ) * tildeAlpha lam) ≤ Real.exp (2 * (H : ℝ) * ε_slab) := by
      refine Real.exp_le_exp.mpr ?_
      have hm_r : (m : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (le_of_lt hm)
      calc (m : ℝ) * tildeAlpha lam ≤ (m : ℝ) * ε_slab :=
            mul_le_mul_of_nonneg_left ((abs_le.mp (hslab_tilde lam hlam)).2) (Nat.cast_nonneg m)
        _ ≤ 2 * (H : ℝ) * ε_slab := mul_le_mul_of_nonneg_right hm_r hε_pos.le
    exact mul_le_mul hexp_m hexp_sub (abs_nonneg _) (Real.exp_pos _).le
  have hfd : ∀ i : Fin H, ∀ k < Δ, |iteratedDeriv k f ((2 * i.val : ℕ) : ℝ)| ≤ M_d := fun i k hk => by
    rw [iteratedDeriv_exp_sum S a (fun lam => tildeAlpha lam / 2) k ((2 * i.val : ℕ) : ℝ)]
    have hzero : ∑ lam ∈ S, a lam * (tildeAlpha lam / 2) ^ k *
        (∏ l : Fin n, (q l : ℝ) ^ ((i.val : ℤ) * lam l)) = 0 := by
      have hvan_k : ∀ σ : Fin d → ℕ, (∑ j : Fin d, σ j) ≤ k →
          PhiLat S c etaLat q (fun j => τ j + σ j) i.val = 0 := fun σ hσ => by
        refine hvan i.val i.isLt _ (mem_simplexFinset.mpr ?_)
        rw [Finset.sum_add_distrib]
        have := mem_simplexFinset.mp hτ; omega
      have hlin := sum_PhiLat_pow_linear_real_eq_zero (β := fun j => β j / 2) k τ hvan_k
      rw [← hlin]
      refine Finset.sum_congr rfl fun lam hlam => ?_
      have hα_half : tildeAlpha lam / 2 = ∑ j : Fin d, (β j / 2) * (etaLat lam j : ℝ) := by
        rw [htilde_lin lam hlam, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      dsimp only [a]; rw [hα_half]
    have hsub_eq : ∑ lam ∈ S, a lam * (tildeAlpha lam / 2) ^ k *
          Real.exp (((2 * i.val : ℕ) : ℝ) * (tildeAlpha lam / 2)) =
        ∑ lam ∈ S, a lam * (tildeAlpha lam / 2) ^ k *
          (Real.exp ((i.val : ℝ) * tildeAlpha lam) - ∏ l : Fin n, (q l : ℝ) ^ ((i.val : ℤ) * lam l)) := by
      rw [← sub_zero (∑ lam ∈ S, a lam * (tildeAlpha lam / 2) ^ k *
            Real.exp (((2 * i.val : ℕ) : ℝ) * (tildeAlpha lam / 2))), ← hzero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun lam _ => ?_
      have heq_t : ((2 * i.val : ℕ) : ℝ) * (tildeAlpha lam / 2) = (i.val : ℝ) * tildeAlpha lam := by push_cast; ring
      rw [heq_t, ← mul_sub]
    rw [hsub_eq]
    calc |∑ lam ∈ S, a lam * (tildeAlpha lam / 2) ^ k *
            (Real.exp ((i.val : ℝ) * tildeAlpha lam) - ∏ l : Fin n, (q l : ℝ) ^ ((i.val : ℤ) * lam l))|
        ≤ ∑ lam ∈ S, |a lam * (tildeAlpha lam / 2) ^ k *
            (Real.exp ((i.val : ℝ) * tildeAlpha lam) - ∏ l : Fin n, (q l : ℝ) ^ ((i.val : ℤ) * lam l))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _lam ∈ S, ((C_coef : ℝ) * (E_max : ℝ) ^ T * (max 1 ε_slab) ^ Δ *
            (Real.exp (2 * (H : ℝ) * ε_slab) * (4 * (H : ℝ) * δ_err))) := by
          refine Finset.sum_le_sum fun lam hlam => ?_
          rw [abs_mul, abs_mul, abs_pow]
          have h1 := ha_bd lam hlam
          have h2 : |tildeAlpha lam / 2| ^ k ≤ (max 1 ε_slab) ^ Δ := by
            have hbase : |tildeAlpha lam / 2| ≤ max 1 ε_slab := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have := hslab_tilde lam hlam
              have hle : ε_slab / 2 ≤ ε_slab := by linarith only [hε_pos]
              exact le_trans (div_le_div_of_nonneg_right this (by norm_num)) (le_trans hle (le_max_right 1 _))
            calc |tildeAlpha lam / 2| ^ k ≤ (max 1 ε_slab) ^ k := pow_le_pow_left₀ (abs_nonneg _) hbase k
              _ ≤ (max 1 ε_slab) ^ Δ := pow_le_pow_right₀ (le_max_left 1 _) (le_of_lt hk)
          have h3 := hdiff_exp_bd i.val (by omega) lam hlam
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (abs_nonneg _) (by positivity)
      _ = M_d := by simp [Finset.sum_const, nsmul_eq_mul, M_d, A_tot]; ring
  -- 3) Apply `hermite_interp_bound_double` at `x = 2 * s ∈ [0, 4 * H]`!
  have hx_mem : ((2 * s : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) (4 * (H : ℝ)) :=
    ⟨by positivity, by exact_mod_cast (show 2 * s ≤ 4 * H by omega)⟩
  have hfx := hermite_interp_bound_double hH hΔ hf_cd (by positivity) (by positivity) hfS hfd hx_mem
  -- 4) Bound `Qshift(s) * |PhiLat(τ, s)| < 1` and conclude integer = 0!
  obtain ⟨I_int, hI_eq, _⟩ := Qshift_mul_PhiLat_int hq2 hw_log hL_max hC hE τ s
  have hQ_pos : (0 : ℝ) < (Qshift q L_max s : ℝ) := by
    dsimp only [Qshift]
    exact Nat.cast_pos.mpr (Finset.prod_pos fun i _ => pow_pos (by have := hq2 i; omega) _)
  have hQ_le : (Qshift q L_max s : ℝ) ≤ Real.exp (2 * (H : ℝ) * W_shift) := by
    dsimp only [Qshift, W_shift]; push_cast
    rw [Finset.mul_sum, Real.exp_sum]
    gcongr with i _
    have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
    have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith only [hqi1]
    calc (q i : ℝ) ^ (s * L_max i)
        ≤ (q i : ℝ) ^ (2 * H * L_max i) := pow_le_pow_right₀ hqi1 (Nat.mul_le_mul_right _ (le_of_lt hs))
      _ = Real.exp (((2 * H * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by
          rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
      _ ≤ Real.exp (2 * (H : ℝ) * ((w i : ℝ) * (L_max i : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_; push_cast
          have hnn : 0 ≤ 2 * (H : ℝ) * (L_max i : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_left (hw_log i) hnn
          linarith only [this]
  have hPhi_real : (PhiLat S c etaLat q τ s : ℝ) =
      ∑ lam ∈ S, a lam * ∏ i : Fin n, (q i : ℝ) ^ ((s : ℤ) * lam i) := by
    dsimp only [PhiLat, a]; push_cast; rfl
  have hdiff_s : |f ((2 * s : ℕ) : ℝ) - (PhiLat S c etaLat q τ s : ℝ)| ≤ M_d := by
    rw [hPhi_real]; dsimp only [f]
    rw [← Finset.sum_sub_distrib]
    calc |∑ lam ∈ S, (a lam * Real.exp (((2 * s : ℕ) : ℝ) * (tildeAlpha lam / 2)) -
            a lam * ∏ i : Fin n, (q i : ℝ) ^ ((s : ℤ) * lam i))|
        ≤ ∑ lam ∈ S, |a lam * (Real.exp ((s : ℝ) * tildeAlpha lam) -
            ∏ i : Fin n, (q i : ℝ) ^ ((s : ℤ) * lam i))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun lam _ => ?_)
          have heq : ((2 * s : ℕ) : ℝ) * (tildeAlpha lam / 2) = (s : ℝ) * tildeAlpha lam := by push_cast; ring
          rw [heq, ← mul_sub]
      _ ≤ ∑ _lam ∈ S, ((C_coef : ℝ) * (E_max : ℝ) ^ T *
            (Real.exp (2 * (H : ℝ) * ε_slab) * (4 * (H : ℝ) * δ_err))) := by
          refine Finset.sum_le_sum fun lam hlam => ?_
          rw [abs_mul]
          exact mul_le_mul (ha_bd lam hlam) (hdiff_exp_bd s hs lam hlam) (abs_nonneg _) (by positivity)
      _ = A_tot * Real.exp (2 * (H : ℝ) * ε_slab) * (4 * (H : ℝ) * δ_err) := by
          simp [Finset.sum_const, nsmul_eq_mul, A_tot]; ring
      _ ≤ M_d := by
          dsimp only [M_d]
          have h1 : (1 : ℝ) ≤ (max 1 ε_slab) ^ Δ := one_le_pow₀ (le_max_left 1 _)
          have hnn : 0 ≤ A_tot * Real.exp (2 * (H : ℝ) * ε_slab) * (4 * (H : ℝ) * δ_err) := by positivity
          have hmul := mul_le_mul_of_nonneg_left h1 hnn
          linarith only [hmul]
  -- Bound Term 1 (`Q_shift * ((4 H)^{H Δ} / (H Δ)!) * M_S < 1 / 3`)!
  have hterm1 : (Qshift q L_max s : ℝ) * (((4 * (H : ℝ)) ^ (H * Δ) / ((H * Δ).factorial : ℝ)) * M_S) < 1 / 3 := by
    set S_hd : ℕ := H * Δ
    have hS_hd_pos : 1 ≤ S_hd := Nat.mul_pos hH hΔ
    have hstir : (4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ) * (ε_slab / 2) ^ S_hd ≤
        Real.exp (-(100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ))) := by
      have hS_pos_r : (0 : ℝ) < (S_hd : ℝ) := by exact_mod_cast hS_hd_pos
      have hexp_ge : (S_hd : ℝ) ^ S_hd / (S_hd.factorial : ℝ) ≤ Real.exp (S_hd : ℝ) :=
        Real.pow_div_factorial_le_exp (S_hd : ℝ) hS_pos_r.le S_hd
      have he3 : Real.exp (1 : ℝ) ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have hexp_le3 : Real.exp (S_hd : ℝ) ≤ (3 : ℝ) ^ S_hd := by
        rw [show Real.exp (S_hd : ℝ) = (Real.exp 1) ^ S_hd by rw [← Real.exp_nat_mul, mul_one]]
        exact pow_le_pow_left₀ (Real.exp_pos _).le he3 S_hd
      have hfac : (S_hd : ℝ) ^ S_hd / (S_hd.factorial : ℝ) ≤ (3 : ℝ) ^ S_hd := le_trans hexp_ge hexp_le3
      have hmul := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ (2 * (H : ℝ) * ε_slab / (S_hd : ℝ)) ^ S_hd)
      have hL : (2 * (H : ℝ) * ε_slab / (S_hd : ℝ)) ^ S_hd * ((S_hd : ℝ) ^ S_hd / (S_hd.factorial : ℝ)) =
          (4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ) * (ε_slab / 2) ^ S_hd := by
        rw [div_pow, show 2 * (H : ℝ) * ε_slab = (4 * (H : ℝ)) * (ε_slab / 2) by ring, mul_pow]
        have hSp : (S_hd : ℝ) ^ S_hd ≠ 0 := pow_ne_zero S_hd hS_pos_r.ne'
        have hfp : (S_hd.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hSp, hfp]
      have hR : (2 * (H : ℝ) * ε_slab / (S_hd : ℝ)) ^ S_hd * (3 : ℝ) ^ S_hd = (6 * ε_slab / (Δ : ℝ)) ^ S_hd := by
        rw [← mul_pow]; congr 1
        have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hΔ_ne : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [S_hd]; push_cast; field_simp [hH_ne, hΔ_ne]; ring
      rw [hL, hR] at hmul
      calc (4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ) * (ε_slab / 2) ^ S_hd
          ≤ (6 * ε_slab / (Δ : ℝ)) ^ S_hd := hmul
        _ ≤ (Real.exp (-(100 * (n : ℝ)))) ^ S_hd := pow_le_pow_left₀ (by positivity) hslab_ratio S_hd
        _ = Real.exp (-(100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp only [S_hd]; push_cast; ring
    have hprod_le : (Qshift q L_max s : ℝ) * (((4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ)) * M_S) ≤
        Real.exp (-2) := by
      calc (Qshift q L_max s : ℝ) * (((4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ)) * M_S)
          = (Qshift q L_max s : ℝ) * A_tot * Real.exp (2 * (H : ℝ) * ε_slab) *
              ((4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ) * (ε_slab / 2) ^ S_hd) := by
              dsimp only [M_S]; ring
        _ ≤ Real.exp (2 * (H : ℝ) * W_shift) * Real.exp (Real.log A_tot) * Real.exp (2 * (H : ℝ) * ε_slab) *
              Real.exp (-(100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ))) := by
              rw [Real.exp_log hA_pos]
              have h1 := mul_le_mul_of_nonneg_right hQ_le (by positivity : 0 ≤ A_tot)
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * (H : ℝ) * ε_slab)).le
              exact mul_le_mul h2 hstir (by positivity) (by positivity)
        _ = Real.exp (2 * (H : ℝ) * W_shift + Real.log A_tot + 2 * (H : ℝ) * ε_slab -
              100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
        _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by rw [hlogA]; linarith only [harch_main])
    have hexp_m2 : Real.exp (-2 : ℝ) < 1 / 3 := by
      have he2 : (3 : ℝ) < Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) he2
    exact lt_of_le_of_lt hprod_le hexp_m2
  -- Bound Term 2 (`Q_shift * ((8 H)^{H Δ + 2} + 1) * M_d < 2 / 3`)!
  have hterm2 : (Qshift q L_max s : ℝ) * (((8 * (H : ℝ)) ^ (H * Δ + 2) + 1) * M_d) < 2 / 3 := by
    have h8H_ge1 : (1 : ℝ) ≤ 8 * (H : ℝ) := by
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      linarith only [hH1]
    have hpow_ge1 : (1 : ℝ) ≤ (8 * (H : ℝ)) ^ (H * Δ + 2) := one_le_pow₀ h8H_ge1
    have hadd_le : (8 * (H : ℝ)) ^ (H * Δ + 2) + 1 ≤ 2 * (8 * (H : ℝ)) ^ (H * Δ + 2) := by linarith only [hpow_ge1]
    have hδ_lt_arg : 4 * (H : ℝ) * δ_err ≤ 4 * (H : ℝ) * δ_err + η_floor := by linarith only [hη_pos]
    have harg_pos : 0 < 4 * (H : ℝ) * δ_err + η_floor := by positivity
    have hprod_le : (Qshift q L_max s : ℝ) * (((8 * (H : ℝ)) ^ (H * Δ + 2) + 1) * M_d) ≤ 2 * Real.exp (-2) := by
      have h8H_pos : 0 < 8 * (H : ℝ) := by linarith only [h8H_ge1]
      have hmax_pos : 0 < max 1 ε_slab := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      calc (Qshift q L_max s : ℝ) * (((8 * (H : ℝ)) ^ (H * Δ + 2) + 1) * M_d)
          ≤ Real.exp (2 * (H : ℝ) * W_shift) * (2 * (8 * (H : ℝ)) ^ (H * Δ + 2) *
              (A_tot * (max 1 ε_slab) ^ Δ * Real.exp (2 * (H : ℝ) * ε_slab) *
                (4 * (H : ℝ) * δ_err + η_floor))) := by
              have hM_le : M_d ≤ A_tot * (max 1 ε_slab) ^ Δ * Real.exp (2 * (H : ℝ) * ε_slab) *
                  (4 * (H : ℝ) * δ_err + η_floor) :=
                mul_le_mul_of_nonneg_left hδ_lt_arg (by positivity)
              have h1 := mul_le_mul hadd_le hM_le (by positivity) (by positivity)
              exact mul_le_mul hQ_le h1 (by positivity) (Real.exp_pos _).le
        _ = 2 * (Real.exp (2 * (H : ℝ) * W_shift) * Real.exp (Real.log A_tot) *
              Real.exp (2 * (H : ℝ) * ε_slab) *
              Real.exp (((H * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H : ℝ))) *
              Real.exp ((Δ : ℝ) * Real.log (max 1 ε_slab)) *
              Real.exp (Real.log (4 * (H : ℝ) * δ_err + η_floor))) := by
              rw [Real.exp_log hA_pos, Real.exp_log harg_pos,
                  ← Real.log_pow, Real.exp_log (pow_pos h8H_pos _),
                  ← Real.log_pow, Real.exp_log (pow_pos hmax_pos _)]
              ring
        _ = 2 * Real.exp (2 * (H : ℝ) * W_shift + Real.log A_tot + 2 * (H : ℝ) * ε_slab +
              ((H * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H : ℝ)) +
              (Δ : ℝ) * Real.log (max 1 ε_slab) +
              Real.log (4 * (H : ℝ) * δ_err + η_floor)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        _ ≤ 2 * Real.exp (-2) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              rw [hlogA]; linarith only [harch_err]
    have hexp_m2 : Real.exp (-2 : ℝ) < 1 / 3 := by
      have he2 : (3 : ℝ) < Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) he2
    linarith only [hprod_le, hexp_m2]
  -- Combine: `|I_int| < 1 ⇒ I_int = 0 ⇒ PhiLat = 0`!
  have hI_lt1 : |(I_int : ℝ)| < 1 := by
    have hI_real : (I_int : ℝ) = (Qshift q L_max s : ℝ) * (PhiLat S c etaLat q τ s : ℝ) := by
      have := congrArg (Rat.cast : ℚ → ℝ) hI_eq
      simpa using this.symm
    rw [hI_real, abs_mul, abs_of_pos hQ_pos]
    have htri : |(PhiLat S c etaLat q τ s : ℝ)| ≤ |f ((2 * s : ℕ) : ℝ)| +
        |f ((2 * s : ℕ) : ℝ) - (PhiLat S c etaLat q τ s : ℝ)| := by
      have h1 : (PhiLat S c etaLat q τ s : ℝ) = f ((2 * s : ℕ) : ℝ) - (f ((2 * s : ℕ) : ℝ) - (PhiLat S c etaLat q τ s : ℝ)) := by ring
      conv_lhs => rw [h1]
      exact abs_sub _ _
    have htot : |(PhiLat S c etaLat q τ s : ℝ)| ≤
        ((4 * (H : ℝ)) ^ (H * Δ) / ((H * Δ).factorial : ℝ)) * M_S +
          ((8 * (H : ℝ)) ^ (H * Δ + 2) + 1) * M_d := by
      linarith only [htri, hfx, hdiff_s]
    have hmul := mul_le_mul_of_nonneg_left htot hQ_pos.le
    rw [mul_add] at hmul
    linarith only [hmul, hterm1, hterm2]
  have hI_zero : I_int = 0 := by
    have hlt_z : |I_int| < 1 := by exact_mod_cast hI_lt1
    rw [abs_lt] at hlt_z
    omega
  rw [hI_zero, Int.cast_zero] at hI_eq
  have hQ_ne : (Qshift q L_max s : ℚ) ≠ 0 := by
    dsimp only [Qshift]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by have := hq2 i; omega))
  exact (mul_eq_zero.mp hI_eq).resolve_left hQ_ne

/-- **정리 43.7 (`archimedean_phase1_iterate` — `R`회 반복 아르키메데스 슬랩–에르미트 배가)**:
초기 `H₀, T₀`에서 `R`회 배가하면 모든 `s < 2^R * H₀`, `τ ∈ simplexFinset d (T₀ - R * Δ)`에서
`PhiLat S c etaLat q τ s = 0`! -/
theorem archimedean_phase1_iterate {n d H₀ Δ T₀ C_coef E_max : ℕ}
    (hn : 1 ≤ n) (hH₀ : 1 ≤ H₀) (hΔ : 1 ≤ Δ)
    {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {S : Finset (Fin n → ℤ)}
    (hL_max : ∀ lam ∈ S, ∀ i, (lam i).natAbs ≤ L_max i)
    {c : (Fin n → ℤ) → ℤ} {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (hS_pos : 1 ≤ S.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    {tildeAlpha : (Fin n → ℤ) → ℝ} {β : Fin d → ℝ}
    (htilde_lin : ∀ lam ∈ S, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℝ))
    {ε_slab δ_err η_floor : ℝ} (hε_pos : 0 < ε_slab) (hδ_nn : 0 ≤ δ_err) (hη_pos : 0 < η_floor)
    (hslab_tilde : ∀ lam ∈ S, |tildeAlpha lam| ≤ ε_slab)
    (hslab_diff : ∀ lam ∈ S, |tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| ≤ δ_err)
    (hslab_ratio : 6 * ε_slab / (Δ : ℝ) ≤ Real.exp (-(100 * (n : ℝ))))
    (R : ℕ) (hRΔ : R * Δ ≤ T₀)
    (hδ_small1 : 2 * ((2 ^ R * H₀ : ℕ) : ℝ) * δ_err ≤ 1)
    (harch_const : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) + 2 <
      50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))
    (harch_lin : 2 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) + 2 * ε_slab <
      50 * (n : ℝ) * (Δ : ℝ))
    (harch_err : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) +
      2 * ((2 ^ R * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) +
      2 * ((2 ^ R * H₀ : ℕ) : ℝ) * ε_slab +
      (((2 ^ R * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ R * H₀ : ℕ) : ℝ)) +
      (Δ : ℝ) * Real.log (max 1 ε_slab) +
      Real.log (4 * ((2 ^ R * H₀ : ℕ) : ℝ) * δ_err + η_floor) < -2)
    (hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLat S c etaLat q τ s = 0) :
    ∀ s < 2 ^ R * H₀, ∀ τ ∈ simplexFinset d (T₀ - R * Δ), PhiLat S c etaLat q τ s = 0 := by
  induction R with
  | zero => simpa using hvan₀
  | succ k ih =>
    have hk_le_k1 : 2 ^ k * H₀ ≤ 2 ^ (k + 1) * H₀ :=
      Nat.mul_le_mul_right H₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
    have hk_r : ((2 ^ k * H₀ : ℕ) : ℝ) ≤ ((2 ^ (k + 1) * H₀ : ℕ) : ℝ) := by exact_mod_cast hk_le_k1
    have hH0_le_hk : (H₀ : ℝ) ≤ ((2 ^ k * H₀ : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow k 2 (by norm_num)))
    have hk_pos : 1 ≤ 2 ^ k * H₀ := Nat.mul_pos (Nat.one_le_pow k 2 (by norm_num)) hH₀
    have hk_pos_r : (0 : ℝ) < ((2 ^ k * H₀ : ℕ) : ℝ) := by exact_mod_cast hk_pos
    have hW_nn : 0 ≤ ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ) := Finset.sum_nonneg fun i _ => by positivity
    have hvan_k := ih (le_trans (Nat.mul_le_mul_right Δ (Nat.le_succ k)) hRΔ)
      (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_r (by norm_num)) hδ_nn) hδ_small1)
      (by
        have h1 : 2 * ((2 ^ k * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) ≤
            2 * ((2 ^ (k + 1) * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by gcongr
        have h2 : 2 * ((2 ^ k * H₀ : ℕ) : ℝ) * ε_slab ≤ 2 * ((2 ^ (k + 1) * H₀ : ℕ) : ℝ) * ε_slab := by gcongr
        have h3 : (((2 ^ k * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ k * H₀ : ℕ) : ℝ)) ≤
            (((2 ^ (k + 1) * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ (k + 1) * H₀ : ℕ) : ℝ)) := by
          have hlog_nn : 0 ≤ Real.log (8 * ((2 ^ k * H₀ : ℕ) : ℝ)) := by
            refine Real.log_nonneg ?_
            have h1 : (1 : ℝ) ≤ ((2 ^ k * H₀ : ℕ) : ℝ) := by exact_mod_cast hk_pos
            linarith only [h1]
          have hlog_le : Real.log (8 * ((2 ^ k * H₀ : ℕ) : ℝ)) ≤ Real.log (8 * ((2 ^ (k + 1) * H₀ : ℕ) : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith only [hk_r])
          have hcoef_le : (((2 ^ k * H₀) * Δ + 2 : ℕ) : ℝ) ≤ (((2 ^ (k + 1) * H₀) * Δ + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right Δ hk_le_k1) 2
          exact mul_le_mul hcoef_le hlog_le hlog_nn (by positivity)
        have h4 : Real.log (4 * ((2 ^ k * H₀ : ℕ) : ℝ) * δ_err + η_floor) ≤
            Real.log (4 * ((2 ^ (k + 1) * H₀ : ℕ) : ℝ) * δ_err + η_floor) :=
          Real.log_le_log (by positivity) (by gcongr)
        linarith only [harch_err, h1, h2, h3, h4])
    have hstep := archimedean_phase1_double_step (H := 2 ^ k * H₀) (T := T₀ - k * Δ)
      hn hk_pos hΔ (by
        have hmul_eq : (k + 1) * Δ = k * Δ + Δ := by ring
        omega)
      hq2 hw_log hL_max hC hE hS_pos hC_pos hE_pos htilde_lin
      hε_pos hδ_nn hη_pos hslab_tilde hslab_diff hslab_ratio
      (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_r (by norm_num)) hδ_nn) hδ_small1)
      (by
        have hT_le : ((T₀ - k * Δ : ℕ) : ℝ) * Real.log (E_max : ℝ) ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T₀ (k * Δ))
            (Real.log_nonneg (by exact_mod_cast hE_pos))
        have h1 : 50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) ≤ 50 * (n : ℝ) * ((2 ^ k * H₀ : ℕ) : ℝ) * (Δ : ℝ) := by gcongr
        have h2 := mul_lt_mul_of_pos_left harch_lin hk_pos_r
        linarith only [hT_le, harch_const, h1, h2])
      (by
        have hT_le : ((T₀ - k * Δ : ℕ) : ℝ) * Real.log (E_max : ℝ) ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T₀ (k * Δ))
            (Real.log_nonneg (by exact_mod_cast hE_pos))
        have h1 : 2 * ((2 ^ k * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) ≤
            2 * ((2 ^ (k + 1) * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by gcongr
        have h2 : 2 * ((2 ^ k * H₀ : ℕ) : ℝ) * ε_slab ≤ 2 * ((2 ^ (k + 1) * H₀ : ℕ) : ℝ) * ε_slab := by gcongr
        have h3 : (((2 ^ k * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ k * H₀ : ℕ) : ℝ)) ≤
            (((2 ^ (k + 1) * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ (k + 1) * H₀ : ℕ) : ℝ)) := by
          have hlog_nn : 0 ≤ Real.log (8 * ((2 ^ k * H₀ : ℕ) : ℝ)) := by
            refine Real.log_nonneg ?_
            have h1 : (1 : ℝ) ≤ ((2 ^ k * H₀ : ℕ) : ℝ) := by exact_mod_cast hk_pos
            linarith only [h1]
          have hlog_le : Real.log (8 * ((2 ^ k * H₀ : ℕ) : ℝ)) ≤ Real.log (8 * ((2 ^ (k + 1) * H₀ : ℕ) : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith only [hk_r])
          have hcoef_le : (((2 ^ k * H₀) * Δ + 2 : ℕ) : ℝ) ≤ (((2 ^ (k + 1) * H₀) * Δ + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right Δ hk_le_k1) 2
          exact mul_le_mul hcoef_le hlog_le hlog_nn (by positivity)
        have h4 : Real.log (4 * ((2 ^ k * H₀ : ℕ) : ℝ) * δ_err + η_floor) ≤
            Real.log (4 * ((2 ^ (k + 1) * H₀ : ℕ) : ℝ) * δ_err + η_floor) :=
          Real.log_le_log (by positivity) (by gcongr)
        linarith only [harch_err, hT_le, h1, h2, h3, h4])
      hvan_k
    have hH_eq : 2 * (2 ^ k * H₀) = 2 ^ (k + 1) * H₀ := by rw [pow_succ]; ring
    have hT_eq : T₀ - k * Δ - Δ = T₀ - (k + 1) * Δ := by
      rw [Nat.sub_sub, show k * Δ + Δ = (k + 1) * Δ by ring]
    rw [hH_eq, hT_eq] at hstep
    exact hstep

end ArchimedeanMinorAndHermiteDoubling

/-! ## Section 3: 무-$(\log B)^n$ 전역 아르키메데스 $n$-로그 Baker 주 정리 -/

section SharpenedArchimedeanNLogBaker

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 2500000 in
/-- **핵심 정리 43.8 (`sharp_arch_baker_rank_ge2` — 계수 `r_star ≥ 2` 무-$(\log B)^n$ 아르키메데스 Baker 엔진)**:
최소 부분격자 `(r_star, A_star, C_star)` (`2 ≤ r_star ≤ n`)에 대해,
아르키메데스 슬랩 절단(`card_lattice_in_clipped_slab_ge`) + 소행렬 좌표(`exists_archimedean_minor_coords`)
+ Siegel 보조정리 + `R`회 에르미트–롤 배가(`archimedean_phase1_iterate`)
+ 전역 토러스 다중도 추정(`weighted_torus_multiplicity_estimate`)을 충돌시켜
$$\exp\!\left(-2^{420 n + 120} \cdot n^n \cdot (\log(n + 2))^{4 n} \cdot \Omega \cdot W^3\right)
  \le \left|\sum_{i : \operatorname{Fin} n} (b_i : \mathbb{R}) \log(q_i : \mathbb{R})\right|$$
을 증명한다! -/
private theorem sharp_arch_baker_rank_ge2 {n r_star B : ℕ}
    (hn : 2 ≤ n) (hr2 : 2 ≤ r_star) (hrn : r_star ≤ n) (hB1 : 1 ≤ B)
    {q : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) (hb_B : ∀ i, (b i).natAbs ≤ B)
    (A_star : Matrix (Fin r_star) (Fin n) ℤ) (C_star : ℕ)
    (hsub : 1 ≤ r_star ∧ r_star ≤ n ∧
      LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)) ∧
      (∃ c : Fin r_star → ℤ, b = ∑ u : Fin r_star, c u • A_star u))
    (hC_eq : C_star = weightedCovolSq (intWeight q) A_star)
    (hC1 : 1 ≤ C_star)
    (hC_le : C_star ≤ (∏ i : Fin n, intWeight q i) ^ 2)
    (hmin : ∀ (j : ℕ) (A' : Matrix (Fin j) (Fin n) ℤ),
      1 ≤ j → j ≤ n →
      LinearIndependent ℚ (fun a : Fin j => fun i : Fin n => (A' a i : ℚ)) →
      (∃ q' : Fin j → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ a : Fin j, q' a * (A' a i : ℚ)) →
      C_star ≤ weightedCovolSq (intWeight q) A') :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let W : ℝ := Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    Real.exp (-((2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        Ω * W ^ 3)) ≤ |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)| := by
  classical
  intro Ω W
  by_contra hΛ_not
  push_neg at hΛ_not
  set Λ : ℝ := |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)|
  have hΛ_nn : 0 ≤ Λ := abs_nonneg _
  set L_n : ℝ := Real.log ((n : ℝ) + 2)
  let w : Fin n → ℕ := intWeight q
  have hw : ∀ i, 1 ≤ w i := fun i => intWeight_pos q i
  have hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ) := fun i => by
    have hlt := two_mul_log_lt_intWeight q i
    have hnn : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
    linarith only [hlt, hnn]
  -- Basic positivity & size estimates!
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp05 : Real.exp (0.5 : ℝ) ≤ 2 := by
      have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (0.5 : ℝ)]
    have := Real.log_le_log (Real.exp_pos 0.5) hexp05
    rw [Real.log_exp] at this; linarith
  have hlog2_lt1 : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
  have hlogq_ge : ∀ i, (1 : ℝ) / 2 ≤ Real.log (q i : ℝ) := fun i =>
    le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hq2 i))
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (hlogq_ge i)
  have hΩ_ge : (1 : ℝ) / (2 : ℝ) ^ n ≤ Ω := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ n = ∏ _i : Fin n, ((1 : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
    rw [h1]; dsimp only [Ω]; gcongr with i _; exact hlogq_ge i
  have h2nΩ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have := mul_le_mul_of_nonneg_left hΩ_ge h2n_pos.le
    rwa [mul_div_cancel₀ _ h2n_pos.ne'] at this
  have hlog_arg_nn : 0 ≤ Real.log (Ω * (B : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have h0 : 0 ≤ Ω * (B : ℝ) := by positivity
    linarith only [h0]
  have hW_ge4 : 4 ≤ W := by
    dsimp only [W]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hlog_arg_nn, hn2]
  have hW_pos : 0 < W := by linarith only [hW_ge4]
  have hn_le_W : (n : ℝ) ≤ W := by dsimp only [W]; linarith only [hlog_arg_nn]
  have hlogB_le_W : Real.log (B : ℝ) ≤ W := by
    dsimp only [W]
    have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ n * (Ω * (B : ℝ) + 2) := by
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      nlinarith only [hB1_r, h2nΩ_ge1, h2n_pos]
    have hlog_le := Real.log_le_log (by linarith only [hB1_r]) hB_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hlog_le, hlog2_lt1, hn_nn]
  have hlogΩ_le_W : Real.log Ω ≤ W := by
    dsimp only [W]
    have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have hle : Ω ≤ Ω * (B : ℝ) + 2 := by nlinarith only [hΩ_pos, hB1_r]
    have h1 := Real.log_le_log hΩ_pos hle
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith only [h1, hn_nn]
  have hLn_ge1 : 1 ≤ L_n := by
    have h4 : Real.exp 1 ≤ (n : ℝ) + 2 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn2, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have hLn_pos : 0 < L_n := by linarith only [hLn_ge1]
  have hsqrt4n : Real.sqrt (Real.log (4 * (n : ℝ) + 4)) ≤ 2 * Real.sqrt L_n := by
    have h1 : Real.log (4 * (n : ℝ) + 4) ≤ 4 * L_n := by
      have harg : 4 * (n : ℝ) + 4 ≤ ((n : ℝ) + 2) ^ 4 := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith [sq_nonneg ((n : ℝ) + 2), sq_nonneg ((n : ℝ) - 2)]
      have hlog := Real.log_le_log (by positivity) harg
      rw [Real.log_pow] at hlog; push_cast at hlog; exact hlog
    calc Real.sqrt (Real.log (4 * (n : ℝ) + 4)) ≤ Real.sqrt (4 * L_n) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sqrt L_n := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hsqrt4n_ge1 : 1 ≤ Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := by
    have h1 : 1 ≤ Real.log (4 * (n : ℝ) + 4) := by
      have h4 : Real.exp 1 ≤ 4 * (n : ℝ) + 4 := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hn2, Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := Real.sqrt_le_sqrt h1
  -- Bound `√C_star` and `K_slab`!
  let K_slab : ℕ := ⌈8 * ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ))⌉₊
  have hK_slab_ge : 8 * ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ)) ≤ (K_slab : ℝ) := Nat.le_ceil _
  have hK_slab_pos : 1 ≤ K_slab := by
    have h1 : (1 : ℝ) ≤ 8 * ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ)) := by
      have he1 : (1 : ℝ) ≤ Real.exp (100 * (n : ℝ)) := Real.one_le_exp (by positivity)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith only [he1, hn1]
    dsimp only [K_slab]; exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hK_slab_le : (K_slab : ℝ) ≤ (2 : ℝ) ^ (151 * n + 4) := by
    have hexp100 : Real.exp (100 * (n : ℝ)) ≤ (2 : ℝ) ^ (150 * n) := by
      have he2 : Real.exp (2 : ℝ) ≤ 8 := by
        have he1 : Real.exp (1 : ℝ) ≤ 2.75 := by linarith only [Real.exp_one_lt_d9]
        have hsq : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [hsq]; nlinarith only [he1, Real.exp_pos 1]
      have heq : Real.exp (100 * (n : ℝ)) = (Real.exp 2) ^ (50 * n) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [heq, show (2 : ℝ) ^ (150 * n) = (8 : ℝ) ^ (50 * n) by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]; congr 1; ring]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he2 (50 * n)
    have hlt : (K_slab : ℝ) < 8 * ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ)) := by
      have he1 : (1 : ℝ) ≤ Real.exp (100 * (n : ℝ)) := Real.one_le_exp (by positivity)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith only [he1, hn1]
    have h9 : (K_slab : ℝ) ≤ 9 * ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ)) := by linarith only [hlt, h1_le]
    have hn1_2n : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast (by have := Nat.lt_two_pow_self (n := n); omega : n + 1 ≤ 2 ^ n)
    calc (K_slab : ℝ) ≤ 9 * ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ)) := h9
      _ ≤ 16 * (2 : ℝ) ^ n * (2 : ℝ) ^ (150 * n) := by
          have ha : 9 * ((n : ℝ) + 1) ≤ 16 * (2 : ℝ) ^ n := by nlinarith only [hn1_2n, show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
          exact mul_le_mul ha hexp100 (Real.exp_pos _).le (by positivity)
      _ = (2 : ℝ) ^ (151 * n + 4) := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
  have hsqrtC_ge1 : 1 ≤ Real.sqrt (C_star : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (C_star : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hC1)
  have hsqrtC_pos : 0 < Real.sqrt (C_star : ℝ) := by linarith only [hsqrtC_ge1]
  have hsqrtC_le : Real.sqrt (C_star : ℝ) ≤ (2 : ℝ) ^ (3 * n) * Ω := by
    have h1 : Real.sqrt (C_star : ℝ) ≤ ∏ i : Fin n, (w i : ℝ) := by
      have hsq : (C_star : ℝ) ≤ (∏ i : Fin n, (w i : ℝ)) ^ 2 := by exact_mod_cast hC_le
      calc Real.sqrt (C_star : ℝ) ≤ Real.sqrt ((∏ i : Fin n, (w i : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ∏ i : Fin n, (w i : ℝ) := Real.sqrt_sq (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
    have h2 : ∏ i : Fin n, (w i : ℝ) ≤ (4 : ℝ) ^ n * Ω := prod_intWeight_le_ge2 hq2
    have h48 : (4 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 * n) := by
      rw [show (2 : ℝ) ^ (3 * n) = (8 : ℝ) ^ n by rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h48 hΩ_pos.le))
  have hCK_le : Real.sqrt (C_star : ℝ) * (K_slab : ℝ) ≤ (2 : ℝ) ^ (154 * n + 4) * Ω := by
    calc Real.sqrt (C_star : ℝ) * (K_slab : ℝ)
        ≤ ((2 : ℝ) ^ (3 * n) * Ω) * (2 : ℝ) ^ (151 * n + 4) :=
          mul_le_mul hsqrtC_le hK_slab_le (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (154 * n + 4) * Ω := by
          rw [mul_right_comm, ← pow_add]; congr 2; omega
  have hlog_CK_le : Real.log (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) ≤ 160 * W := by
    have h1 := Real.log_le_log (mul_pos hsqrtC_pos (by exact_mod_cast hK_slab_pos)) hCK_le
    rw [Real.log_mul (by positivity) hΩ_pos.ne', Real.log_pow] at h1
    push_cast at h1
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [h1, hlog2_lt1, hn_le_W, hlogΩ_le_W, hW_ge4, hn_nn]
  -- Step 1: Set exact parameters `d, Γ₀, R, α_ratio, H₀, U, T₀, Δ, H₁, T₁`!
  let d : ℕ := r_star - 1
  have hd1 : 1 ≤ d := by omega
  have hdn : d ≤ n := by omega
  have hdr : d + 1 = r_star := by omega
  let Γ₀ : ℝ := (2 : ℝ) ^ (195 * n + 35) * (n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))
  have hΓ₀_pos : 0 < Γ₀ := by positivity
  have hΓ₀_ge : (2 : ℝ) ^ (195 * n + 35) ≤ Γ₀ := by
    dsimp only [Γ₀]
    have ha : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
    have hb : (1 : ℝ) ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := Real.one_le_rpow hLn_ge1 (by positivity)
    have hab : (1 : ℝ) ≤ (n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by nlinarith only [ha, hb]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (195 * n + 35) := by positivity
    have := mul_le_mul_of_nonneg_left hab hnn
    linarith only [this]
  let R : ℕ := ⌈Real.log Γ₀ / Real.log 2⌉₊ + 1
  have hR_ge20 : 20 ≤ R := by
    have h1 : ((195 * n + 35 : ℕ) : ℝ) ≤ Real.log Γ₀ / Real.log 2 := by
      rw [le_div_iff₀ (by linarith only [hlog2_ge])]
      have hlog := Real.log_le_log (by positivity) hΓ₀_ge
      rwa [Real.log_pow] at hlog
    have h2 : 195 * n + 35 ≤ ⌈Real.log Γ₀ / Real.log 2⌉₊ := by exact_mod_cast le_trans h1 (Nat.le_ceil _)
    dsimp only [R]; omega
  have hR_ge_n : n ≤ R := by
    have h1 : ((195 * n + 35 : ℕ) : ℝ) ≤ Real.log Γ₀ / Real.log 2 := by
      rw [le_div_iff₀ (by linarith only [hlog2_ge])]
      have hlog := Real.log_le_log (by positivity) hΓ₀_ge
      rwa [Real.log_pow] at hlog
    have h2 : 195 * n + 35 ≤ ⌈Real.log Γ₀ / Real.log 2⌉₊ := by exact_mod_cast le_trans h1 (Nat.le_ceil _)
    dsimp only [R]; omega
  have h2R_ge : Γ₀ ≤ (2 : ℝ) ^ R := by
    have h1 : Real.log Γ₀ / Real.log 2 ≤ (R : ℝ) :=
      le_trans (Nat.le_ceil _) (by dsimp only [R]; push_cast; linarith)
    have h2 := (div_le_iff₀ (by linarith only [hlog2_ge])).mp h1
    rw [← Real.log_pow] at h2
    exact (Real.log_le_log_iff hΓ₀_pos (by positivity)).mp h2
  have h2R_le : (2 : ℝ) ^ R ≤ 4 * Γ₀ := by
    have hlogΓ_nn : 0 ≤ Real.log Γ₀ :=
      Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hΓ₀_ge)
    have hlt : (⌈Real.log Γ₀ / Real.log 2⌉₊ : ℝ) < Real.log Γ₀ / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlogΓ_nn (by linarith only [hlog2_ge]))
    have hR_lt : (R : ℝ) < Real.log Γ₀ / Real.log 2 + 2 := by dsimp only [R]; push_cast; linarith only [hlt]
    have hmul := mul_lt_mul_of_pos_right hR_lt (by linarith only [hlog2_ge] : 0 < Real.log 2)
    rw [add_mul, div_mul_cancel₀ _ (by linarith only [hlog2_ge] : Real.log 2 ≠ 0)] at hmul
    have hlog4 : Real.log (4 * Γ₀) = Real.log Γ₀ + 2 * Real.log 2 := by
      rw [Real.log_mul (by norm_num) hΓ₀_pos.ne', show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    rw [← Real.log_pow, ← hlog4] at hmul
    exact le_of_lt ((Real.log_lt_log_iff (by positivity) (by positivity)).mp hmul)
  have hR_le : (R : ℝ) ≤ 450 * (n : ℝ) * L_n := by
    have hlogΓ : Real.log Γ₀ ≤ 215 * (n : ℝ) * L_n := by
      dsimp only [Γ₀]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_rpow hLn_pos]
      have hlogn : Real.log (n : ℝ) ≤ L_n := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
      have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast
      nlinarith only [hlog2_lt1, hlogn, hlogLn, hLn_ge1, hn2]
    have hdiv : Real.log Γ₀ / Real.log 2 ≤ 430 * (n : ℝ) * L_n := by
      rw [div_le_iff₀ (by linarith only [hlog2_ge])]
      nlinarith only [hlogΓ, hlog2_ge, show 0 ≤ (n : ℝ) * L_n by positivity]
    have hlogΓ_nn : 0 ≤ Real.log Γ₀ :=
      Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hΓ₀_ge)
    have hlt : (⌈Real.log Γ₀ / Real.log 2⌉₊ : ℝ) < Real.log Γ₀ / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlogΓ_nn (by linarith only [hlog2_ge]))
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [R]; push_cast; nlinarith only [hlt, hdiv, hn2, hLn_ge1]
  let α_ratio : ℝ := 256 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4))
  have hα_ge : 256 * (R : ℝ) ≤ α_ratio := by
    dsimp only [α_ratio]
    have hnn : 0 ≤ 256 * (R : ℝ) := by positivity
    nlinarith only [hsqrt4n_ge1, hnn]
  have hα_pos : 0 < α_ratio := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    linarith only [hα_ge, hR_pos]
  have hα_le : α_ratio ≤ 230400 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2) := by
    dsimp only [α_ratio]
    have h1 := mul_le_mul hR_le hsqrt4n (Real.sqrt_nonneg _) (by positivity)
    have hLn32 : L_n * Real.sqrt L_n = L_n ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one L_n]
      rw [← Real.rpow_add hLn_pos]
      congr 1; norm_num
    nlinarith only [h1, hLn32]
  have hratio_ge1 : (1 : ℝ) ≤ 16 * α_ratio / (r_star : ℝ) := by
    have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
    rw [one_le_div hr_pos]
    have hrn_r : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    have hRn : (n : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_n
    linarith only [hrn_r, hRn, hα_ge]
  let H₀ : ℕ := ⌈200000 * L_n ^ 2 * W⌉₊
  have hH₀_ge : 200000 * L_n ^ 2 * W ≤ (H₀ : ℝ) := Nat.le_ceil _
  have hH₀_le : (H₀ : ℝ) ≤ 200001 * L_n ^ 2 * W := by
    have hlt : (H₀ : ℝ) < 200000 * L_n ^ 2 * W + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ L_n ^ 2 * W := by nlinarith only [hLn_ge1, hW_ge4]
    linarith only [hlt, h1]
  have hH₀_ge16 : 16 ≤ H₀ := by
    have h1 : (16 : ℝ) ≤ (H₀ : ℝ) := by nlinarith only [hH₀_ge, hLn_ge1, hW_ge4]
    exact_mod_cast h1
  let U : ℝ := 4 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d + 4
  have hU_ge4 : 4 ≤ U := by
    dsimp only [U]
    have h0 : 0 ≤ 4 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by positivity
    linarith only [h0]
  have hU_pos : 0 < U := by linarith only [hU_ge4]
  have hU_le_5 : U ≤ 5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by
    have hpow1 : (1 : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d := one_le_pow₀ hratio_ge1
    have hK1 : (1 : ℝ) ≤ (K_slab : ℝ) := by exact_mod_cast hK_slab_pos
    have hH16 : (16 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀_ge16
    have h1 : 4 ≤ Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by
      have ha : 1 ≤ Real.sqrt (C_star : ℝ) * (K_slab : ℝ) := by nlinarith only [hsqrtC_ge1, hK1]
      have hb : 16 ≤ Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) := by nlinarith only [ha, hH16]
      nlinarith only [hb, hpow1]
    dsimp only [U]; linarith only [h1]
  have hU_le_all : U ≤ 5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) *
      (2 : ℝ) ^ (23 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
    have hbase : 16 * α_ratio / (r_star : ℝ) ≤ (2 : ℝ) ^ 22 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ)) := by
      have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
      rw [div_le_iff₀ hr_pos]
      have hnum : 16 * (230400 : ℝ) ≤ (2 : ℝ) ^ 22 := by norm_num
      have h1 := mul_le_mul_of_nonneg_left hα_le (by norm_num : (0 : ℝ) ≤ 16)
      have h2 : 16 * (230400 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2)) ≤ (2 : ℝ) ^ 22 * L_n ^ ((3 : ℝ) / 2) * (n : ℝ) := by
        have hnn : 0 ≤ (n : ℝ) * L_n ^ ((3 : ℝ) / 2) := by positivity
        nlinarith only [hnum, hnn]
      have h3 : (2 : ℝ) ^ 22 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ)) * (r_star : ℝ) =
          (2 : ℝ) ^ 22 * L_n ^ ((3 : ℝ) / 2) * (n : ℝ) := by field_simp [hr_pos.ne']
      linarith only [h1, h2, h3]
    have hpow_le : (16 * α_ratio / (r_star : ℝ)) ^ d ≤ (2 : ℝ) ^ (23 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hbase d
      rw [mul_pow, mul_pow] at h1
      have h22 : ((2 : ℝ) ^ 22) ^ d ≤ (2 : ℝ) ^ (22 * n) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hLn_d : (L_n ^ ((3 : ℝ) / 2)) ^ d ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
        rw [← Real.rpow_natCast (L_n ^ ((3 : ℝ) / 2)) d, ← Real.rpow_mul hLn_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hLn_ge1 ?_
        have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
        linarith
      have hnr_d : ((n : ℝ) / (r_star : ℝ)) ^ d ≤ (2 : ℝ) ^ n := by
        have hnr1 : (1 : ℝ) ≤ (n : ℝ) / (r_star : ℝ) :=
          (one_le_div (by exact_mod_cast (by omega : 0 < r_star))).mpr (by exact_mod_cast hrn)
        calc ((n : ℝ) / (r_star : ℝ)) ^ d ≤ ((n : ℝ) / (r_star : ℝ)) ^ r_star :=
              pow_le_pow_right₀ hnr1 (by omega)
          _ ≤ (2 : ℝ) ^ n := n_div_d_pow_d_le_two_pow_n (by omega) hrn
      calc (16 * α_ratio / (r_star : ℝ)) ^ d
          ≤ ((2 : ℝ) ^ 22) ^ d * (L_n ^ ((3 : ℝ) / 2)) ^ d * ((n : ℝ) / (r_star : ℝ)) ^ d := h1
        _ ≤ (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * (2 : ℝ) ^ n := by gcongr
        _ = (2 : ℝ) ^ (23 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
            rw [mul_right_comm, ← pow_add]; congr 2; omega
    calc U ≤ 5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := hU_le_5
      _ ≤ 5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) *
            ((2 : ℝ) ^ (23 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := by ring
  let T₀ : ℕ := ⌈α_ratio * U⌉₊
  have hT₀_ge : α_ratio * U ≤ (T₀ : ℝ) := Nat.le_ceil _
  have hT₀_le : (T₀ : ℝ) ≤ α_ratio * U + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hT₀_big : 4 * R ≤ T₀ := by
    have h1 : 4 * (R : ℝ) ≤ (T₀ : ℝ) := by
      have h2 : 4 * (R : ℝ) ≤ α_ratio * U := by nlinarith only [hα_ge, hU_ge4, show (0 : ℝ) ≤ (R : ℝ) from Nat.cast_nonneg R]
      linarith only [h2, hT₀_ge]
    exact_mod_cast h1
  let Δ : ℕ := T₀ / (2 * R)
  have hΔ_ge1 : 1 ≤ Δ := Nat.div_pos (by omega) (by omega)
  have hRΔ_le : 2 * (R * Δ) ≤ T₀ := by
    have h1 : 2 * R * Δ ≤ T₀ := Nat.mul_div_le T₀ (2 * R)
    have h2 : 2 * (R * Δ) = 2 * R * Δ := by ring
    omega
  have hΔ_ge_real : (T₀ : ℝ) / (4 * (R : ℝ)) ≤ (Δ : ℝ) := by
    have h1 : T₀ < 2 * R * (Δ + 1) := by have := Nat.lt_mul_div_succ T₀ (by omega : 0 < 2 * R); dsimp only [Δ]; linarith only [this]
    have h2 : 2 * R * (Δ + 1) ≤ 4 * R * Δ := by
      have hle : Δ + 1 ≤ 2 * Δ := by omega
      have hmul := Nat.mul_le_mul_left (2 * R) hle
      have heq : 2 * R * (2 * Δ) = 4 * R * Δ := by ring
      omega
    have h3 : T₀ ≤ 4 * R * Δ := by omega
    have h3r : (T₀ : ℝ) ≤ 4 * (R : ℝ) * (Δ : ℝ) := by exact_mod_cast h3
    rw [div_le_iff₀ (by positivity)]; linarith only [h3r]
  have hΔ_le_real : (Δ : ℝ) ≤ 512 * Real.sqrt L_n * U := by
    have h1 : 2 * R * Δ ≤ T₀ := Nat.mul_div_le T₀ (2 * R)
    have h1r : 2 * (R : ℝ) * (Δ : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast h1
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hR20 : (20 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge20
    have h2 : (T₀ : ℝ) ≤ 512 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
      have h1a : (1 : ℝ) ≤ 256 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := by nlinarith only [hR20, hsqrt4n_ge1]
      have h1_le : (1 : ℝ) ≤ 256 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by nlinarith only [h1a, hU_ge4]
      dsimp only [α_ratio] at hT₀_le; linarith only [hT₀_le, h1_le]
    have h3 : 2 * (R : ℝ) * (Δ : ℝ) ≤ 1024 * (R : ℝ) * Real.sqrt L_n * U := by
      have hmul : 512 * (R : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤
          512 * (R : ℝ) * (2 * Real.sqrt L_n) * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt4n (by positivity)) hU_pos.le
      linarith only [h1r, h2, hmul]
    nlinarith only [h3, hR_pos]
  let H₁ : ℕ := 2 ^ R * H₀
  let T₁ : ℕ := T₀ - R * Δ
  -- Step 2: Obtain slab lattice set `S` via `card_lattice_in_clipped_slab_ge` and shrink to `S₀` of exact size `2 * E₀`!
  obtain ⟨S, hS_span_sum, hS_ball_nat, hS_coord, hS_slab, hS_card⟩ :=
    card_lattice_in_clipped_slab_ge (by omega : 1 ≤ r_star) hrn hK_slab_pos hw hq2 hw_log hsub.2.2.1 hU_pos
  have hS_span : ∀ lam ∈ S, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star := fun lam hlam => by
    obtain ⟨c, hc⟩ := hS_span_sum lam hlam
    exact ⟨c, by rw [hc]; ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]⟩
  have hS_ball : ∀ lam ∈ S, ∑ i : Fin n, ((w i : ℝ) * (lam i : ℝ)) ^ 2 ≤
      (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := fun lam hlam => by
    simpa [Nat.cast_add, Nat.cast_one] using hS_ball_nat lam hlam
  rw [← hC_eq] at hS_card
  let E₀ : ℕ := H₀ * (simplexFinset d T₀).card
  have hE₀_pos : 1 ≤ E₀ := by
    have h1 : 1 ≤ (simplexFinset d T₀).card := Finset.card_pos.mpr ⟨0, mem_simplexFinset.mpr (by simp)⟩
    exact Nat.mul_pos (by omega) h1
  have h2E₀_le_S : 2 * E₀ ≤ S.card := by
    have h2E₀_r : ((2 * E₀ : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      have hsimp : ((simplexFinset d T₀).card : ℝ) ≤ (8 * ((T₀ : ℝ) + (d : ℝ)) / ((d : ℝ) + 1)) ^ d := by
        rw [card_simplexFinset]
        have hch : (T₀ + d).choose d * d.factorial ≤ (T₀ + d) ^ d := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow (T₀ + d) d
        have h1 : ((T₀ + d).choose d : ℝ) ≤ (((T₀ + d : ℕ) : ℝ) ^ d) / (d.factorial : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast hch
        have h2 : (((d : ℝ) + 1) / 8) ^ d ≤ (d.factorial : ℝ) := by
          have hexp := Real.pow_div_factorial_le_exp ((d : ℝ) + 1) (by positivity) d
          have he_le : Real.exp ((d : ℝ) + 1) ≤ (8 : ℝ) ^ d := by
            have he2 : Real.exp (2 : ℝ) ≤ 8 := by
              have he1 : Real.exp (1 : ℝ) ≤ 2.75 := by linarith only [Real.exp_one_lt_d9]
              have hsq : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
              rw [hsq]; nlinarith only [he1, Real.exp_pos 1]
            have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
            calc Real.exp ((d : ℝ) + 1) ≤ Real.exp ((d : ℝ) * 2) := Real.exp_le_exp.mpr (by linarith only [hd1_r])
              _ = (Real.exp 2) ^ d := by rw [← Real.exp_natCast_mul]
              _ ≤ (8 : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le he2 d
          have hdiv := le_trans hexp he_le
          rw [div_pow, div_le_iff₀ (by positivity)]
          have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
          have hmul := (div_le_iff₀ hfac_pos).mp hdiv
          linarith only [hmul]
        have h3 : (((T₀ + d : ℕ) : ℝ) ^ d) / (d.factorial : ℝ) ≤
            (((T₀ + d : ℕ) : ℝ) ^ d) / ((((d : ℝ) + 1) / 8) ^ d) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2
        have h4 : (((T₀ + d : ℕ) : ℝ) ^ d) / ((((d : ℝ) + 1) / 8) ^ d) =
            (8 * ((T₀ : ℝ) + (d : ℝ)) / ((d : ℝ) + 1)) ^ d := by
          rw [← div_pow]; congr 1; push_cast; field_simp
        exact le_trans h1 (le_trans h3 (le_of_eq h4))
      have hsimp2 : ((simplexFinset d T₀).card : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d := by
        have hTd : (T₀ : ℝ) + (d : ℝ) ≤ 2 * α_ratio * U := by
          have hd_le_R : (d : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : d ≤ R)
          have hR20 : (20 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge20
          have h1 : (d : ℝ) + 1 ≤ α_ratio * U := by nlinarith only [hd_le_R, hR20, hα_ge, hU_ge4]
          linarith only [hT₀_le, h1]
        have hbase : 8 * ((T₀ : ℝ) + (d : ℝ)) / ((d : ℝ) + 1) ≤ (16 * α_ratio / (r_star : ℝ)) * U := by
          have hcast : (d : ℝ) + 1 = (r_star : ℝ) := by exact_mod_cast hdr
          rw [hcast, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by exact_mod_cast (by omega : 0 < r_star))]
          linarith only [hTd]
        calc ((simplexFinset d T₀).card : ℝ)
            ≤ (8 * ((T₀ : ℝ) + (d : ℝ)) / ((d : ℝ) + 1)) ^ d := hsimp
          _ ≤ ((16 * α_ratio / (r_star : ℝ)) * U) ^ d := pow_le_pow_left₀ (by positivity) hbase d
          _ = (16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d := mul_pow _ _ d
      have hU_mul : 2 * (H₀ : ℝ) * ((16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d) ≤
          U ^ r_star / (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) := by
        have hCK_pos : 0 < Real.sqrt (C_star : ℝ) * (K_slab : ℝ) := mul_pos hsqrtC_pos (by exact_mod_cast hK_slab_pos)
        rw [le_div_iff₀ hCK_pos]
        conv_rhs => rw [← hdr, pow_succ]
        have hU_ge_4term : 4 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d ≤ U := by
          dsimp only [U]; linarith only []
        have h1 := mul_le_mul_of_nonneg_left hU_ge_4term (by positivity : 0 ≤ U ^ d)
        have hnn : 0 ≤ U ^ d * (2 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) := by positivity
        have hL : 2 * (H₀ : ℝ) * ((16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d) * (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) =
            U ^ d * (2 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) := by ring
        have h42 : U ^ d * (4 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) =
            2 * (U ^ d * (2 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d)) := by ring
        linarith only [h1, hnn, hL, h42]
      calc ((2 * E₀ : ℕ) : ℝ) = 2 * (H₀ : ℝ) * ((simplexFinset d T₀).card : ℝ) := by dsimp only [E₀]; push_cast; ring
        _ ≤ 2 * (H₀ : ℝ) * ((16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d) := mul_le_mul_of_nonneg_left hsimp2 (by positivity)
        _ ≤ U ^ r_star / (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) := hU_mul
        _ ≤ (S.card : ℝ) := hS_card
    exact_mod_cast h2E₀_r
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq h2E₀_le_S
  -- Step 3: Extract `etaLat, tildeAlpha, β` from `exists_archimedean_minor_coords`!
  have hb_span_explicit : ∃ c : Fin r_star → ℚ,
      ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ) := by
    obtain ⟨c, hc⟩ := hsub.2.2.2
    refine ⟨fun u => (c u : ℚ), fun i => ?_⟩
    have hi := congrArg (Int.cast : ℤ → ℚ) (congrFun hc i)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  obtain ⟨etaLat, tildeAlpha, β, htilde_lin, htilde_diff, heta_bd, hcomplex_decomp⟩ :=
    exists_archimedean_minor_coords hr2 hrn hB1 hsub.2.2.1 hb_ne hb_B hb_span_explicit
  -- Step 4: Build Siegel linear system on `S₀` and get nonzero `c_sol`!
  let L_max : Fin n → ℕ := fun i => ⌊32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ)⌋₊
  have hL_max_S₀ : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ L_max i := fun lam hlam i => by
    have hcoord := hS_coord lam (hS₀_sub hlam) i
    have hwi_pos : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    have habs : ((lam i).natAbs : ℝ) ≤ 32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ) := by
      rw [le_div_iff₀ hwi_pos, mul_comm]
      have heq : ((lam i).natAbs : ℝ) = |(lam i : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [heq]; exact hcoord
    exact Nat.le_floor habs
  let W_shift : ℝ := ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
  have hW_shift_le : W_shift ≤ 32 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
    dsimp only [W_shift]
    calc ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
        ≤ ∑ _i : Fin n, (32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hwi_pos : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
          have hfl : (L_max i : ℝ) ≤ 32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ) := Nat.floor_le (by positivity)
          have := mul_le_mul_of_nonneg_left hfl hwi_pos.le
          rwa [mul_div_cancel₀ _ hwi_pos.ne'] at this
      _ = 32 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let R_int : ℕ := ⌈8 * Real.sqrt ((r_star : ℝ) + 1) * U⌉₊
  have hS₀_Rint : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ R_int := fun lam hlam i => by
    have hball := hS_ball lam (hS₀_sub hlam)
    have hterm : ((w i : ℝ) * (lam i : ℝ)) ^ 2 ≤ (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun j => ((w j : ℝ) * (lam j : ℝ)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hball
    have habs : |(w i : ℝ) * (lam i : ℝ)| ≤ 8 * Real.sqrt ((r_star : ℝ) + 1) * U := by
      have := Real.sqrt_le_sqrt hterm
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (w i))] at habs
    have hwi1 : (1 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw i
    have hlam_r : ((lam i).natAbs : ℝ) ≤ (R_int : ℝ) := by
      have : ((lam i).natAbs : ℝ) = |(lam i : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [this]
      calc |(lam i : ℝ)| ≤ (w i : ℝ) * |(lam i : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hwi1
        _ ≤ 8 * Real.sqrt ((r_star : ℝ) + 1) * U := habs
        _ ≤ (R_int : ℝ) := Nat.le_ceil _
    exact_mod_cast hlam_r
  let E_max : ℕ := 2 * B * R_int
  have hR_int_pos : 1 ≤ R_int := by
    have h1 : (1 : ℝ) ≤ 8 * Real.sqrt ((r_star : ℝ) + 1) * U := by
      have hsq : (1 : ℝ) ≤ Real.sqrt ((r_star : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt ((r_star : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) r_star])
      nlinarith only [hsq, hU_ge4]
    dsimp only [R_int]; exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hE_max_pos : 1 ≤ E_max := by dsimp only [E_max]; exact Nat.mul_pos (by omega) hR_int_pos
  have hE_max_bd : ∀ lam ∈ S₀, ∀ j : Fin d, |etaLat lam j| ≤ (E_max : ℤ) := fun lam hlam j =>
    heta_bd lam R_int (hS₀_Rint lam hlam) j
  let e_row : Fin E₀ ≃ Fin H₀ × {τ // τ ∈ simplexFinset d T₀} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe])).symm
  let e_col : Fin (2 * E₀) ≃ {m // m ∈ S₀} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₀_card])).symm
  let M_mat : Fin E₀ → Fin (2 * E₀) → ℤ := fun row col =>
    let s := (e_row row).1.val
    let τ := (e_row row).2.val
    let lam := (e_col col).val
    (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
      (∏ i : Fin n, (q i : ℤ) ^ (s * ((L_max i : ℤ) + lam i).toNat))
  let M_bd : ℕ := ⌈(E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)⌉₊
  have hM_bd_pos : 1 ≤ M_bd := by
    have h1 : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) := by
      have ha : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ := one_le_pow₀ (by exact_mod_cast hE_max_pos)
      have hb : (1 : ℝ) ≤ Real.exp (2 * (H₀ : ℝ) * W_shift) := Real.one_le_exp (by positivity)
      nlinarith only [ha, hb]
    dsimp only [M_bd]; exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hM_mat_le : ∀ row col, |M_mat row col| ≤ (M_bd : ℤ) := fun row col => by
    have hreal : |(M_mat row col : ℝ)| ≤ (M_bd : ℝ) := by
      dsimp only [M_mat]
      set s := (e_row row).1.val; set τ := (e_row row).2.val; set lam := (e_col col).val
      have hlam : lam ∈ S₀ := (e_col col).property
      push_cast; rw [abs_mul]
      have h1 : |∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)| ≤ (E_max : ℝ) ^ T₀ := by
        rw [Finset.abs_prod]
        have hsum_τ : ∑ j : Fin d, τ j ≤ T₀ := mem_simplexFinset.mp (e_row row).2.property
        calc ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)|
            ≤ ∏ j : Fin d, (E_max : ℝ) ^ (τ j) := by
              gcongr with j _; rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hE_max_bd lam hlam j) _
          _ = (E_max : ℝ) ^ (∑ j : Fin d, τ j) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ (E_max : ℝ) ^ T₀ := pow_le_pow_right₀ (by exact_mod_cast hE_max_pos) hsum_τ
      have h2 : |∏ i : Fin n, (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)| ≤
          Real.exp (2 * (H₀ : ℝ) * W_shift) := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => by positivity)]
        dsimp only [W_shift]; rw [Finset.mul_sum, Real.exp_sum]
        gcongr with i _
        have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
        have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith only [hqi1]
        have hli : (lam i).natAbs ≤ L_max i := hL_max_S₀ lam hlam i
        have hs_lt : s ≤ H₀ := le_of_lt (e_row row).1.isLt
        have hexp_le : s * ((L_max i : ℤ) + lam i).toNat ≤ 2 * H₀ * L_max i := by
          have : ((L_max i : ℤ) + lam i).toNat ≤ 2 * L_max i := by omega
          have := Nat.mul_le_mul hs_lt this; linarith
        calc (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)
            ≤ (q i : ℝ) ^ (2 * H₀ * L_max i) := pow_le_pow_right₀ hqi1 hexp_le
          _ = Real.exp (((2 * H₀ * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by
              rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
          _ ≤ Real.exp (2 * (H₀ : ℝ) * ((w i : ℝ) * (L_max i : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_; push_cast
              have hnn : 0 ≤ 2 * (H₀ : ℝ) * (L_max i : ℝ) := by positivity
              nlinarith only [hw_log i, hnn]
      exact le_trans (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (Nat.le_ceil _)
    exact_mod_cast hreal
  obtain ⟨p_sol, hp_nz, hp_bd, hp_zero⟩ :=
    siegel_lemma_int M_mat hE₀_pos le_rfl hM_bd_pos hM_mat_le
  let c_sol : (Fin n → ℤ) → ℤ := fun m => if hm : m ∈ S₀ then p_sol (e_col.symm ⟨m, hm⟩) else 0
  let C_coef : ℕ := 2 * (2 * E₀) * M_bd
  have hC_coef_pos : 1 ≤ C_coef := by dsimp only [C_coef]; exact Nat.mul_pos (by omega) hM_bd_pos
  have hC_coef_bd : ∀ lam ∈ S₀, |c_sol lam| ≤ (C_coef : ℤ) := fun lam hlam => by
    simp only [c_sol, dif_pos hlam]; exact hp_bd _
  have hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLat S₀ c_sol etaLat q τ s = 0 := by
    intro s hs τ hτ
    have hQ_ne : (Qshift q L_max s : ℚ) ≠ 0 := by
      dsimp only [Qshift]
      exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by have := hq2 i; omega))
    have hmul0 : (Qshift q L_max s : ℚ) * PhiLat S₀ c_sol etaLat q τ s = 0 := by
      have hI_eq : (Qshift q L_max s : ℚ) * PhiLat S₀ c_sol etaLat q τ s =
          ((∑ lam ∈ S₀, c_sol lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
            (∏ i : Fin n, (q i : ℤ) ^ (s * ((L_max i : ℤ) + lam i).toNat)) : ℤ) : ℚ) := by
        dsimp only [Qshift, PhiLat]; rw [Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun lam hlam => ?_
        have hq_ne : ∀ i : Fin n, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
        have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) *
            (∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) =
            ∏ i : Fin n, (q i : ℚ) ^ (s * ((L_max i : ℤ) + lam i).toNat) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hli : (lam i).natAbs ≤ L_max i := hL_max_S₀ lam hlam i
          have htoNat : (((L_max i : ℤ) + lam i).toNat : ℤ) = (L_max i : ℤ) + lam i := Int.toNat_of_nonneg (by omega)
          have hexp : ((s * L_max i : ℕ) : ℤ) + (s : ℤ) * lam i = ((s * ((L_max i : ℤ) + lam i).toNat : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_mul, htoNat]; ring
          rw [← zpow_natCast (q i : ℚ) (s * L_max i), ← zpow_add₀ (hq_ne i), hexp, zpow_natCast]
        calc (∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) *
              ((c_sol lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ τ j) *
                ∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i))
            = (c_sol lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ τ j) *
                ((∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) * ∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) := by ring
          _ = _ := by rw [hprod_eq]
      rw [hI_eq, Int.cast_eq_zero]
      let row := e_row.symm (⟨s, hs⟩, ⟨τ, hτ⟩)
      rw [← hp_zero row]
      trans ∑ x : {m // m ∈ S₀}, M_mat row (e_col.symm x) * p_sol (e_col.symm x)
      · rw [← Finset.sum_attach S₀]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [M_mat, row, c_sol]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, dite_eq_left x.property]; ring
      · exact Fintype.sum_equiv e_col.symm _ _ fun _ => rfl
    exact (mul_eq_zero.mp hmul0).resolve_left hQ_ne
  -- Step 5: Verify slab & Hermite doubling hypotheses and run `archimedean_phase1_iterate`!
  let ε_slab : ℝ := 2 * Real.exp (-(100 * (n : ℝ))) * U
  have hε_pos : 0 < ε_slab := by positivity
  have hε_le_U : ε_slab ≤ U := by
    dsimp only [ε_slab]
    have hexp_le : Real.exp (-(100 * (n : ℝ))) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ Real.exp (100 * (n : ℝ)) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [Real.add_one_le_exp (100 * (n : ℝ)), hn2]
      rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
    have := mul_le_mul_of_nonneg_right hexp_le hU_pos.le
    linarith only [this]
  let δ_err : ℝ := (R_int : ℝ) * Λ
  have hδ_nn : 0 ≤ δ_err := by positivity
  -- Bound `R_int`, `log E_max`, `log S₀.card`, `log C_coef`, `H₁ * Δ`, `log(8 * H₁)`!
  have hRint_le : (R_int : ℝ) ≤ 9 * (n : ℝ) * U := by
    have h1 : Real.sqrt ((r_star : ℝ) + 1) ≤ (n : ℝ) := by
      have : (r_star : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
        have : r_star + 1 ≤ n ^ 2 := by nlinarith only [hn, hrn]
        exact_mod_cast this
      calc Real.sqrt ((r_star : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt this
        _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
    have hlt : (R_int : ℝ) < 8 * Real.sqrt ((r_star : ℝ) + 1) * U + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnU : 1 ≤ (n : ℝ) * U := by nlinarith only [hn2, hU_ge4]
    nlinarith only [h1, hlt, hnU, hU_pos]
  have hlogH₀ : Real.log (H₀ : ℝ) ≤ 15 * W * L_n := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < H₀)) hH₀_le
    rw [Real.log_mul (by positivity) hW_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    have hlog200k : Real.log (200001 : ℝ) ≤ 13 := by
      have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have h13 : (200001 : ℝ) ≤ Real.exp 13 := by
        calc (200001 : ℝ) ≤ (2.7 : ℝ) ^ 13 := by norm_num
          _ ≤ (Real.exp 1) ^ 13 := pow_le_pow_left₀ (by norm_num) he27 13
          _ = Real.exp 13 := by rw [← Real.exp_natCast_mul]; norm_num
      have := Real.log_le_log (by norm_num) h13; rwa [Real.log_exp] at this
    have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
    have hlogW : Real.log W ≤ W := by linarith only [Real.log_le_sub_one_of_pos hW_pos]
    nlinarith only [h1, hlog200k, hlogLn, hlogW, hW_ge4, hLn_ge1]
  have hlogE_le : Real.log (E_max : ℝ) ≤ 250 * W * L_n := by
    have hE_le : (E_max : ℝ) ≤ 18 * (B : ℝ) * (n : ℝ) *
        (5 * (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) * (H₀ : ℝ) * (2 : ℝ) ^ (23 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by
      have h1 : (E_max : ℝ) = 2 * (B : ℝ) * (R_int : ℝ) := by dsimp only [E_max]; push_cast; rfl
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hRint_le (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ))
      have h3 := mul_le_mul_of_nonneg_left hU_le_all (by positivity : (0 : ℝ) ≤ 18 * (B : ℝ) * (n : ℝ))
      linarith only [h2, h3]
    have hCK_pos : 0 < Real.sqrt (C_star : ℝ) * (K_slab : ℝ) := mul_pos hsqrtC_pos (by exact_mod_cast hK_slab_pos)
    have hlog1 := Real.log_le_log (by exact_mod_cast hE_max_pos) hE_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hLn_pos] at hlog1
    have hlog90 : Real.log 18 + Real.log 5 ≤ 5 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      have : (18 * 5 : ℝ) ≤ Real.exp 5 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 6
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    have hlogn : Real.log (n : ℝ) ≤ L_n := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
    have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h23n : ((23 * n : ℕ) : ℝ) * Real.log 2 ≤ 23 * W := by push_cast; nlinarith only [hlog2_lt1, hn_le_W, hn_nn]
    have h32n : ((3 : ℝ) / 2 * (n : ℝ)) * Real.log L_n ≤ 2 * W * L_n := by nlinarith only [hlogLn, hn_le_W, hLn_ge1, hn_nn]
    nlinarith only [hlog1, hlog90, hlogB_le_W, hlogn, hlog_CK_le, hlogH₀, h23n, h32n, hW_ge4, hLn_ge1]
  have hlogU_le : Real.log U ≤ 250 * W * L_n := by
    have hU_le_E : U ≤ (E_max : ℝ) := by
      have h1 : U ≤ (R_int : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt ((r_star : ℝ) + 1) := by
          calc (1 : ℝ) = Real.sqrt 1 := by simp
            _ ≤ Real.sqrt ((r_star : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) r_star])
        have h2 : U ≤ 8 * Real.sqrt ((r_star : ℝ) + 1) * U := by nlinarith only [hsq1, hU_pos]
        exact le_trans h2 (Nat.le_ceil _)
      have h2 : (R_int : ℝ) ≤ (E_max : ℝ) := by
        dsimp only [E_max]; push_cast
        have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
        nlinarith only [hB1_r, show (0 : ℝ) ≤ (R_int : ℝ) from Nat.cast_nonneg R_int]
      exact le_trans h1 h2
    exact le_trans (Real.log_le_log hU_pos hU_le_E) hlogE_le
  have hΔ_ge2 : 64 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤ (Δ : ℝ) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    calc 64 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U
        = (α_ratio * U) / (4 * (R : ℝ)) := by dsimp only [α_ratio]; field_simp [hR_pos.ne']; ring
      _ ≤ (T₀ : ℝ) / (4 * (R : ℝ)) := by gcongr
      _ ≤ (Δ : ℝ) := hΔ_ge_real
  have harch_lin : 2 * W_shift + 2 * ε_slab < 50 * (n : ℝ) * (Δ : ℝ) := by
    have h1 : 2 * W_shift ≤ 64 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by linarith only [hW_shift_le]
    have h2 : 2 * ε_slab ≤ 2 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnsq : (1 : ℝ) ≤ (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := by nlinarith only [hn2, hsqrt4n_ge1]
      have h1U : U ≤ (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by nlinarith only [hnsq, hU_pos]
      linarith only [hε_le_U, h1U]
    have h3 : 3200 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤ 50 * (n : ℝ) * (Δ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hΔ_ge2 (by positivity : (0 : ℝ) ≤ 50 * (n : ℝ))
      linarith only [this]
    have hpos : 0 < (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by positivity
    linarith only [h1, h2, h3, hpos]
  have hslab_ratio : 6 * ε_slab / (Δ : ℝ) ≤ Real.exp (-(100 * (n : ℝ))) := by
    have hΔ_ge_64U : 64 * U ≤ (Δ : ℝ) := by nlinarith only [hΔ_ge2, hsqrt4n_ge1, hU_pos]
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith only [hΔ_ge_64U, hU_pos]
    rw [div_le_iff₀ hΔ_pos]
    dsimp only [ε_slab]
    have hmul := mul_le_mul_of_nonneg_left hΔ_ge_64U (Real.exp_pos (-(100 * (n : ℝ)))).le
    have hnn : 0 ≤ Real.exp (-(100 * (n : ℝ))) * U := by positivity
    linarith only [hmul, hnn]
  -- Bound `log S₀.card + log C_coef + T₀ * log E_max + 2 < 50 * n * H₀ * Δ`!
  have hlogS₀_le : Real.log (S₀.card : ℝ) ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) / 4 := by
    have hS₀_le_E : (S₀.card : ℝ) ≤ 2 * (H₀ : ℝ) * (2 * (T₀ : ℝ)) ^ d := by
      rw [hS₀_card]
      have h1 : ((simplexFinset d T₀).card : ℝ) ≤ (2 * (T₀ : ℝ)) ^ d := by
        rw [card_simplexFinset]
        have hdesc : (T₀ + d).choose d ≤ (T₀ + d) ^ d := by
          have h := Nat.descFactorial_le_pow (T₀ + d) d
          rw [Nat.descFactorial_eq_factorial_mul_choose] at h
          exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)) h
        have hTd : T₀ + d ≤ 2 * T₀ := by omega
        exact_mod_cast le_trans hdesc (Nat.pow_le_pow_left hTd d)
      dsimp only [E₀]; push_cast; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hlog1 := Real.log_le_log (by rw [hS₀_card]; exact_mod_cast (by omega : 0 < 2 * E₀)) hS₀_le_E
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog1
    have hE_ge2 : (2 : ℝ) ≤ (E_max : ℝ) := by dsimp only [E_max]; exact_mod_cast (by nlinarith only [hB1, hR_int_pos] : 2 ≤ 2 * B * R_int)
    have hlogE_ge : (1 : ℝ) / 2 ≤ Real.log (E_max : ℝ) := le_trans hlog2_ge (Real.log_le_log (by norm_num) hE_ge2)
    have hlog2H₀ : Real.log 2 + Real.log (H₀ : ℝ) ≤ (H₀ : ℝ) := by
      have h2 : Real.log (H₀ : ℝ) ≤ (H₀ : ℝ) / 2 := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (H₀ : ℝ) / 2)
        rw [Real.log_div (by positivity) (by norm_num)] at this; linarith only [this, hlog2_lt1]
      have hH16 : (16 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀_ge16
      linarith only [h2, hlog2_lt1, hH16]
    have hH₀_le_T₀ : (H₀ : ℝ) ≤ (T₀ : ℝ) / 100 := by
      have hpow1 : (1 : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d := one_le_pow₀ hratio_ge1
      have hK1 : (1 : ℝ) ≤ (K_slab : ℝ) := by exact_mod_cast hK_slab_pos
      have hH0_nn : (0 : ℝ) ≤ (H₀ : ℝ) := Nat.cast_nonneg H₀
      have h1 : (H₀ : ℝ) ≤ U := by
        have ha : (1 : ℝ) ≤ Real.sqrt (C_star : ℝ) * (K_slab : ℝ) := by nlinarith only [hsqrtC_ge1, hK1]
        have hb : (H₀ : ℝ) ≤ Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) := by nlinarith only [ha, hH0_nn]
        have hc : Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) ≤
            Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by nlinarith only [hb, hpow1, hH0_nn]
        dsimp only [U]; linarith only [hb, hc, hH0_nn]
      have hR20 : (20 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge20
      nlinarith only [h1, hR20, hα_ge, hT₀_ge, hU_ge4]
    have hd_log2T₀ : (d : ℝ) * Real.log (2 * (T₀ : ℝ)) ≤ (T₀ : ℝ) / 20 := by
      have hlog2T : Real.log (2 * (T₀ : ℝ)) ≤ 2 * Real.sqrt (2 * (T₀ : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * (T₀ : ℝ)))
        rw [Real.log_sqrt (by positivity)] at h1; linarith only [h1]
      have hT_big : 3200 * (d : ℝ) ^ 2 ≤ (T₀ : ℝ) := by
        have h1 : (d : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : d ≤ R)
        have hLn2 : (1 : ℝ) ≤ L_n ^ 2 := by nlinarith only [hLn_ge1]
        have hH_n : 100 * (n : ℝ) ≤ (H₀ : ℝ) := by nlinarith only [hH₀_ge, hLn2, hn_le_W, hW_ge4]
        have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
        have hpow1 : (1 : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d := one_le_pow₀ hratio_ge1
        have hK1 : (1 : ℝ) ≤ (K_slab : ℝ) := by exact_mod_cast hK_slab_pos
        have hH0_nn : (0 : ℝ) ≤ (H₀ : ℝ) := Nat.cast_nonneg H₀
        have hU_ge_100d : 100 * (d : ℝ) ≤ U := by
          have ha : (1 : ℝ) ≤ Real.sqrt (C_star : ℝ) * (K_slab : ℝ) := by nlinarith only [hsqrtC_ge1, hK1]
          have hb : (H₀ : ℝ) ≤ Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) := by nlinarith only [ha, hH0_nn]
          have hc : Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) ≤
              Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by nlinarith only [hb, hpow1, hH0_nn]
          dsimp only [U]; linarith only [hb, hc, hH_n, hdn_r]
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have hαd : 256 * (d : ℝ) ≤ α_ratio := by linarith only [h1, hα_ge]
        nlinarith only [hαd, hU_ge_100d, hT₀_ge, hd_nn]
      have hsqrt_le : 2 * (d : ℝ) * Real.sqrt (2 * (T₀ : ℝ)) ≤ (T₀ : ℝ) / 20 := by
        have hsq : (2 * (d : ℝ) * Real.sqrt (2 * (T₀ : ℝ))) ^ 2 ≤ ((T₀ : ℝ) / 20) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith only [hT_big, show (0 : ℝ) ≤ (T₀ : ℝ) from Nat.cast_nonneg T₀]
        exact le_of_sq_le_sq hsq (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlog2T (Nat.cast_nonneg d)
      linarith only [hmul, hsqrt_le]
    nlinarith only [hlog1, hlog2H₀, hH₀_le_T₀, hd_log2T₀, hlogE_ge, show (0 : ℝ) ≤ (T₀ : ℝ) from Nat.cast_nonneg T₀]
  have hlogC_le : Real.log (C_coef : ℝ) ≤ Real.log 4 + Real.log (S₀.card : ℝ) +
      (T₀ : ℝ) * Real.log (E_max : ℝ) + 2 * (H₀ : ℝ) * W_shift := by
    have hM_le : (M_bd : ℝ) ≤ 2 * ((E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)) := by
      have hlt : (M_bd : ℝ) < (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) + 1 := Nat.ceil_lt_add_one (by positivity)
      have ha : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ := one_le_pow₀ (by exact_mod_cast hE_max_pos)
      have hb : (1 : ℝ) ≤ Real.exp (2 * (H₀ : ℝ) * W_shift) := Real.one_le_exp (by positivity)
      have h1 : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) := by nlinarith only [ha, hb]
      linarith only [hlt, h1]
    have hC_le : (C_coef : ℝ) ≤ 4 * (S₀.card : ℝ) * ((E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)) := by
      have hC_nat : C_coef = 2 * S₀.card * M_bd := by dsimp only [C_coef]; rw [hS₀_card]
      have h1 : (C_coef : ℝ) = (2 * (S₀.card : ℝ)) * (M_bd : ℝ) := by
        rw [hC_nat, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hM_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg S₀.card))
      linarith only [h2]
    have hS₀_pos : (0 : ℝ) < (S₀.card : ℝ) := by rw [hS₀_card]; exact_mod_cast (by omega : 0 < 2 * E₀)
    have hE_pos : (0 : ℝ) < (E_max : ℝ) := by exact_mod_cast hE_max_pos
    have h1 := Real.log_le_log (by exact_mod_cast hC_coef_pos) hC_le
    have h4S : (4 * (S₀.card : ℝ)) ≠ 0 := (mul_pos (by norm_num) hS₀_pos).ne'
    have hET : ((E_max : ℝ) ^ T₀) ≠ 0 := (pow_pos hE_pos T₀).ne'
    have hExp : Real.exp (2 * (H₀ : ℝ) * W_shift) ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.log_mul h4S (mul_ne_zero hET hExp), Real.log_mul (by norm_num) hS₀_pos.ne',
        Real.log_mul hET hExp, Real.log_pow, Real.log_exp] at h1
    linarith only [h1]
  have harch_const : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) + 2 <
      50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) := by
    have h2HW : 2 * (H₀ : ℝ) * W_shift < 25 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) := by
      have hpos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
      have h1 : 2 * W_shift < 25 * (n : ℝ) * (Δ : ℝ) := by
        have hW := hW_shift_le
        have h3 : 3200 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤ 50 * (n : ℝ) * (Δ : ℝ) := by
          have := mul_le_mul_of_nonneg_left hΔ_ge2 (by positivity : (0 : ℝ) ≤ 50 * (n : ℝ))
          linarith only [this]
        have hpos2 : 0 < (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by positivity
        linarith only [hW, h3, hpos2]
      have := mul_lt_mul_of_pos_left h1 hpos
      linarith only [this]
    have hlog4_2 : Real.log 4 + 2 ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) := by
      have hE2 : (2 : ℝ) ≤ (E_max : ℝ) := by dsimp only [E_max]; exact_mod_cast (by nlinarith only [hB1, hR_int_pos] : 2 ≤ 2 * B * R_int)
      have hlogE : (1 : ℝ) / 2 ≤ Real.log (E_max : ℝ) := le_trans hlog2_ge (Real.log_le_log (by norm_num) hE2)
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
      have hT8 : (8 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (by omega : 8 ≤ T₀)
      nlinarith only [hlogE, hlog4, hT8]
    have hTE_nn : 0 ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) :=
      mul_nonneg (Nat.cast_nonneg T₀) (Real.log_nonneg (by exact_mod_cast hE_max_pos))
    have hLHS : 4 * (T₀ : ℝ) * Real.log (E_max : ℝ) ≤ 1000 * (T₀ : ℝ) * W * L_n := by
      have h1 := mul_le_mul_of_nonneg_left hlogE_le (Nat.cast_nonneg T₀)
      linarith only [h1]
    have hRHS : 1000 * (T₀ : ℝ) * W * L_n < 25 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) := by
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      have h1 : 25 * (n : ℝ) * (200000 * L_n ^ 2 * W) * ((T₀ : ℝ) / (4 * (R : ℝ))) ≤
          25 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) := by
        have hmul1 := mul_le_mul_of_nonneg_left hH₀_ge (by positivity : (0 : ℝ) ≤ 25 * (n : ℝ))
        exact mul_le_mul hmul1 hΔ_ge_real (by positivity) (by positivity)
      have h2 : 1000 * (T₀ : ℝ) * W * L_n < 25 * (n : ℝ) * (200000 * L_n ^ 2 * W) * ((T₀ : ℝ) / (4 * (R : ℝ))) := by
        rw [mul_div_assoc', lt_div_iff₀ (by positivity)]
        have h3 : 1000 * (T₀ : ℝ) * W * L_n * (4 * (R : ℝ)) ≤
            4000 * (T₀ : ℝ) * W * L_n * (450 * (n : ℝ) * L_n) := by
          have := mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ 4000 * (T₀ : ℝ) * W * L_n)
          linarith only [this]
        have hT_pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast (by omega : 0 < T₀)
        have hpos_all : 0 < (n : ℝ) * L_n ^ 2 * W * (T₀ : ℝ) := by positivity
        linarith only [h3, hpos_all]
      linarith only [h1, h2]
    linarith only [hlogS₀_le, hlogC_le, h2HW, hlog4_2, hTE_nn, hLHS, hRHS]
  -- Bound the master exponential size `H₁ * Δ * (log(8 * H₁) + 200 * n)` against `2^{420 n + 120} * n^n * L_n^{4n} * Ω * W^3`!
  have hmaster_bd : ((H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 200 * (n : ℝ) + 4) +
      2 * (H₁ : ℝ) * W_shift + 2 * (H₁ : ℝ) * ε_slab +
      Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) +
      2 * Real.log (8 * (H₁ : ℝ)) + (Δ : ℝ) * Real.log (max 1 ε_slab) +
      Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) + 10) ≤
      (2 : ℝ) ^ (420 * n + 115) * (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 3 := by
    -- First bound `H₁ * Δ ≤ 2^{390 * n + 75} * n^n * L_n^{3n + 5} * Ω * W^2`!
    have hLn5 : L_n ^ ((3 : ℝ) * (n : ℝ) + 5) ≤ (2 : ℝ) ^ (5 * n) * L_n ^ (4 * n) := by
      have hLn_le_2n : L_n ≤ (2 : ℝ) ^ n := by
        have h1 : L_n ≤ (n : ℝ) + 1 := by linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast (by have := Nat.lt_two_pow_self (n := n); omega : n + 1 ≤ 2 ^ n)
        linarith only [h1, h2]
      have h5 : L_n ^ (5 : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show (2 : ℝ) ^ (5 * n) = ((2 : ℝ) ^ n) ^ 5 by rw [← pow_mul]; congr 1; ring]
        exact pow_le_pow_left₀ hLn_pos.le hLn_le_2n 5
      have h34 : L_n ^ ((3 : ℝ) * (n : ℝ)) ≤ L_n ^ (4 * n) := by
        rw [← Real.rpow_natCast L_n (4 * n)]
        exact Real.rpow_le_rpow_of_exponent_le hLn_ge1 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [Real.rpow_add hLn_pos, mul_comm]
      exact mul_le_mul h5 h34 (by positivity) (by positivity)
    have hH₁Δ_le : (H₁ : ℝ) * (Δ : ℝ) ≤ (2 : ℝ) ^ (400 * n + 100) * (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 2 := by
      have hH₁_le : (H₁ : ℝ) ≤ 4 * Γ₀ * (200001 * L_n ^ 2 * W) := by
        dsimp only [H₁]; push_cast; exact mul_le_mul h2R_le hH₀_le (by positivity) (by positivity)
      have hU2 : U ≤ 5 * ((2 : ℝ) ^ (154 * n + 4) * Ω) * (200001 * L_n ^ 2 * W) *
          (2 : ℝ) ^ (23 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
        calc U ≤ 5 * (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) * (H₀ : ℝ) *
              (2 : ℝ) ^ (23 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by linarith only [hU_le_all]
          _ ≤ _ := by gcongr
      have hΔ_le : (Δ : ℝ) ≤ 512 * Real.sqrt L_n *
          (5 * ((2 : ℝ) ^ (154 * n + 4) * Ω) * (200001 * L_n ^ 2 * W) *
            (2 : ℝ) ^ (23 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := le_trans hΔ_le_real (by gcongr)
      have hmain1 := mul_le_mul hH₁_le hΔ_le (by positivity) (by positivity)
      have hLn_comb : L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 *
          L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) ≤ L_n ^ ((3 : ℝ) * (n : ℝ) + 5) := by
        have hsq : Real.sqrt L_n ≤ L_n := by rw [Real.sqrt_le_left hLn_pos.le]; nlinarith only [hLn_ge1]
        have h1 : L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 ≤ L_n ^ (5 : ℕ) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ L_n ^ 2)) (by positivity : 0 ≤ L_n ^ 2)
          linarith only [this, show L_n ^ 2 * L_n * L_n ^ 2 = L_n ^ (5 : ℕ) by ring]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)))
        have h3 : (L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) * L_n ^ (5 : ℕ) =
            L_n ^ ((3 : ℝ) * (n : ℝ) + 5) := by
          rw [← Real.rpow_add hLn_pos, ← Real.rpow_natCast L_n 5, ← Real.rpow_add hLn_pos]; congr 1; push_cast; ring
        linarith only [h2, h3]
      have hconst_num : (4 : ℝ) * 200001 * 512 * 5 * 200001 ≤ (2 : ℝ) ^ 50 := by norm_num
      have h2pow_le : (2 : ℝ) ^ (195 * n + 35) * (2 : ℝ) ^ (154 * n + 4) * (2 : ℝ) ^ (23 * n) *
          (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ 50 ≤ (2 : ℝ) ^ (400 * n + 100) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (H₁ : ℝ) * (Δ : ℝ)
          ≤ (4 * 200001 * 512 * 5 * 200001) *
            ((2 : ℝ) ^ (195 * n + 35) * (2 : ℝ) ^ (154 * n + 4) * (2 : ℝ) ^ (23 * n)) *
            (n : ℝ) ^ n *
            (L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) *
            Ω * W ^ 2 := by dsimp only [Γ₀] at hmain1; linarith only [hmain1]
        _ ≤ (2 : ℝ) ^ 50 * ((2 : ℝ) ^ (195 * n + 35) * (2 : ℝ) ^ (154 * n + 4) * (2 : ℝ) ^ (23 * n)) *
            (n : ℝ) ^ n * ((2 : ℝ) ^ (5 * n) * L_n ^ (4 * n)) * Ω * W ^ 2 := by
            have hA := mul_le_mul_of_nonneg_right hconst_num (by positivity : 0 ≤ ((2 : ℝ) ^ (195 * n + 35) * (2 : ℝ) ^ (154 * n + 4) * (2 : ℝ) ^ (23 * n)) * (n : ℝ) ^ n)
            have hB := mul_le_mul hA (le_trans hLn_comb hLn5) (by positivity) (by positivity)
            have hC := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ Ω * W ^ 2)
            linarith only [hC]
        _ = ((2 : ℝ) ^ (195 * n + 35) * (2 : ℝ) ^ (154 * n + 4) * (2 : ℝ) ^ (23 * n) * (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ 50) *
            (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 2 := by ring
        _ ≤ _ := by
            have hC := mul_le_mul_of_nonneg_right h2pow_le (by positivity : 0 ≤ (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 2)
            linarith only [hC]
    -- Bound `log(8 * H₁) ≤ 300 * W * L_n`!
    have hlog8H₁ : Real.log (8 * (H₁ : ℝ)) ≤ 300 * W * L_n := by
      have hH₁_pos : (0 : ℝ) < (H₁ : ℝ) := by
        dsimp only [H₁]; exact_mod_cast Nat.mul_pos (Nat.one_le_pow R 2 (by norm_num)) (by omega)
      have h1 : 8 * (H₁ : ℝ) ≤ 32 * Γ₀ * (H₀ : ℝ) := by
        dsimp only [H₁]; push_cast
        have := mul_le_mul_of_nonneg_right h2R_le (Nat.cast_nonneg H₀); linarith only [this]
      have h2 := Real.log_le_log (mul_pos (by norm_num) hH₁_pos) h1
      have hH0_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
      rw [Real.log_mul (mul_pos (by norm_num) hΓ₀_pos).ne' hH0_pos.ne',
          Real.log_mul (by norm_num) hΓ₀_pos.ne'] at h2
      have hlog32 : Real.log 32 ≤ 5 := by
        rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hlog2_lt1]
      have hlogΓ : Real.log Γ₀ ≤ 215 * (n : ℝ) * L_n := by
        dsimp only [Γ₀]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (195 * n + 35) := by positivity
        have hnp : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < n)) n
        have hLp : (0 : ℝ) < L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := Real.rpow_pos_of_pos hLn_pos _
        rw [Real.log_mul (mul_pos h2p hnp).ne' hLp.ne', Real.log_mul h2p.ne' hnp.ne',
            Real.log_pow, Real.log_pow, Real.log_rpow hLn_pos]
        have hlogn : Real.log (n : ℝ) ≤ L_n := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
        have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; nlinarith only [hlog2_lt1, hlogn, hlogLn, hLn_ge1, hn2]
      nlinarith only [h2, hlog32, hlogΓ, hlogH₀, hn_le_W, hW_ge4, hLn_ge1]
    -- Bound every additive term by a small multiple of `H₁ * Δ * W * L_n`!
    have hH₁_ge_H₀ : (H₀ : ℝ) ≤ (H₁ : ℝ) := by
      dsimp only [H₁]; exact_mod_cast Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow R 2 (by norm_num))
    have hH₁_ge1 : (1 : ℝ) ≤ (H₁ : ℝ) := le_trans (by exact_mod_cast (by omega : 1 ≤ H₀)) hH₁_ge_H₀
    have hΔ_ge1_r : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge1
    have h1 : 2 * (H₁ : ℝ) * W_shift + 2 * (H₁ : ℝ) * ε_slab ≤ 50 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) := by
      have := mul_le_mul_of_nonneg_left harch_lin.le (by positivity : 0 ≤ (H₁ : ℝ))
      linarith only [this]
    have h2 : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) + 2 ≤
        50 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) := by
      have hstep : 50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) ≤ 50 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) := by gcongr
      linarith only [harch_const, hstep]
    have h3 : (Δ : ℝ) * Real.log (max 1 ε_slab) ≤ 250 * W * L_n * (H₁ : ℝ) * (Δ : ℝ) := by
      have hmax_le : Real.log (max 1 ε_slab) ≤ 250 * W * L_n := by
        have hle_U : max 1 ε_slab ≤ U := max_le (by linarith only [hU_ge4]) hε_le_U
        exact le_trans (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hle_U) hlogU_le
      have ha := mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg Δ)
      have hb : (Δ : ℝ) * (250 * W * L_n) ≤ (H₁ : ℝ) * ((Δ : ℝ) * (250 * W * L_n)) :=
        le_mul_of_one_le_left (by positivity) hH₁_ge1
      linarith only [ha, hb]
    have h4 : Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) ≤ 600 * W * L_n := by
      have hR_pos_r : (0 : ℝ) < (R_int : ℝ) := by exact_mod_cast hR_int_pos
      have h8H1_pos : (0 : ℝ) < 8 * (H₁ : ℝ) := by linarith only [hH₁_ge1]
      rw [Real.log_mul h8H1_pos.ne' hR_pos_r.ne']
      have hR_le_E : (R_int : ℝ) ≤ (E_max : ℝ) := by
        dsimp only [E_max]; push_cast
        have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
        nlinarith only [hB1_r, show (0 : ℝ) ≤ (R_int : ℝ) from Nat.cast_nonneg R_int]
      have hlogR : Real.log (R_int : ℝ) ≤ 250 * W * L_n :=
        le_trans (Real.log_le_log (by exact_mod_cast hR_int_pos) hR_le_E) hlogE_le
      have hWL_nn : 0 ≤ W * L_n := by positivity
      linarith only [hlog8H₁, hlogR, hWL_nn]
    have hsum_all : ((H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 200 * (n : ℝ) + 4) +
        2 * (H₁ : ℝ) * W_shift + 2 * (H₁ : ℝ) * ε_slab +
        Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) +
        2 * Real.log (8 * (H₁ : ℝ)) + (Δ : ℝ) * Real.log (max 1 ε_slab) +
        Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) + 10) ≤ 2500 * W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := by
      have hHΔ_ge1 : (1 : ℝ) ≤ (H₁ : ℝ) * (Δ : ℝ) := by nlinarith only [hH₁_ge1, hΔ_ge1_r]
      have hWL_ge4 : 4 ≤ W * L_n := by nlinarith only [hW_ge4, hLn_ge1]
      have ha : (H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 200 * (n : ℝ) + 4) ≤
          510 * W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := by
        have hcoef : Real.log (8 * (H₁ : ℝ)) + 200 * (n : ℝ) + 4 ≤ 510 * W * L_n := by
          nlinarith only [hlog8H₁, hn_le_W, hLn_ge1, hW_ge4]
        have := mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ (H₁ : ℝ) * (Δ : ℝ))
        linarith only [this]
      have hb : 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) ≤ 100 * W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := by
        have hcoef : (n : ℝ) ≤ W * L_n := by nlinarith only [hn_le_W, hLn_ge1]
        have := mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ 100 * ((H₁ : ℝ) * (Δ : ℝ)))
        linarith only [this]
      have hc : 2 * Real.log (8 * (H₁ : ℝ)) + Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) + 8 ≤
          1300 * W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := by
        have hbase : 2 * Real.log (8 * (H₁ : ℝ)) + Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) + 8 ≤ 1300 * W * L_n := by
          linarith only [hlog8H₁, h4, hWL_ge4]
        nlinarith only [hbase, hHΔ_ge1, hWL_ge4]
      have hWLHΔ_nn : 0 ≤ W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := by positivity
      linarith only [ha, hb, hc, h1, h2, h3, hWLHΔ_nn]
    have h2500_Ln : 2500 * L_n ≤ (2 : ℝ) ^ (20 * n + 15) := by
      have hLn_le_2n : L_n ≤ (2 : ℝ) ^ n := by
        have h1 : L_n ≤ (n : ℝ) + 1 := by linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast (by have := Nat.lt_two_pow_self (n := n); omega : n + 1 ≤ 2 ^ n)
        linarith only [h1, h2]
      calc 2500 * L_n ≤ (2 : ℝ) ^ 12 * (2 : ℝ) ^ n := mul_le_mul (by norm_num) hLn_le_2n hLn_pos.le (by norm_num)
        _ = (2 : ℝ) ^ (n + 12) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (20 * n + 15) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ 2500 * W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := hsum_all
      _ ≤ (2 : ℝ) ^ (20 * n + 15) * W * ((2 : ℝ) ^ (400 * n + 100) * (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 2) := by
          have ha := mul_le_mul_of_nonneg_right h2500_Ln hW_pos.le
          have hb := mul_le_mul ha hH₁Δ_le (by positivity) (by positivity)
          linarith only [hb]
      _ = (2 : ℝ) ^ (420 * n + 115) * (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 3 := by
          have h2eq : (2 : ℝ) ^ (20 * n + 15) * (2 : ℝ) ^ (400 * n + 100) = (2 : ℝ) ^ (420 * n + 115) := by
            rw [← pow_add]; congr 1; omega
          calc _ = ((2 : ℝ) ^ (20 * n + 15) * (2 : ℝ) ^ (400 * n + 100)) * (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 3 := by ring
            _ = _ := by rw [h2eq]
  -- Deduce `δ_err ≤ exp(-100 * n) * U`, `2 * H₁ * δ_err ≤ 1`, and `harch_err` directly from `hΛ_not` & `hmaster_bd`!
  set B_tot : ℝ := (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 3
  have hB_ge : (2 : ℝ) ^ (420 * n + 115) * (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 3 +
      100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) + 10 ≤ B_tot := by
    have h1 : (2 : ℝ) ^ (420 * n + 115) * (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 3 ≤ B_tot / 32 := by
      have h32 : (2 : ℝ) ^ (420 * n + 120) = 32 * (2 : ℝ) ^ (420 * n + 115) := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_add]; congr 1; omega
      have hBeq : B_tot / 32 = (2 : ℝ) ^ (420 * n + 115) * (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 3 := by
        dsimp only [B_tot]; rw [h32]; ring
      exact le_of_eq hBeq.symm
    have h2 : 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) + 10 ≤
        (2 : ℝ) ^ (420 * n + 115) * (n : ℝ) ^ n * L_n ^ (4 * n) * Ω * W ^ 3 := by
      have hHΔ1 : (1 : ℝ) ≤ (H₁ : ℝ) * (Δ : ℝ) := by
        have hH1 : (1 : ℝ) ≤ (H₁ : ℝ) := by
          dsimp only [H₁]; exact_mod_cast Nat.mul_pos (Nat.one_le_pow R 2 (by norm_num)) (by omega)
        have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge1
        nlinarith only [hH1, hΔ1]
      have h100 : 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) + 10 ≤
          (H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 200 * (n : ℝ) + 4) + 10 := by
        have hlog_nn : 0 ≤ Real.log (8 * (H₁ : ℝ)) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ (H₁ : ℝ) := by
            dsimp only [H₁]; exact_mod_cast Nat.mul_pos (Nat.one_le_pow R 2 (by norm_num)) (by omega)
          linarith only [this])
        nlinarith only [hHΔ1, hlog_nn, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      have hnn_rest : 0 ≤ 2 * (H₁ : ℝ) * W_shift + 2 * (H₁ : ℝ) * ε_slab +
          Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) +
          2 * Real.log (8 * (H₁ : ℝ)) + (Δ : ℝ) * Real.log (max 1 ε_slab) +
          Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) := by
        have hS01 : (1 : ℝ) ≤ (S₀.card : ℝ) := by rw [hS₀_card]; exact_mod_cast (by omega : 1 ≤ 2 * E₀)
        have hC1_r : (1 : ℝ) ≤ (C_coef : ℝ) := by exact_mod_cast hC_coef_pos
        have hE1_r : (1 : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hE_max_pos
        have hH1_r : (1 : ℝ) ≤ (H₁ : ℝ) := by
          dsimp only [H₁]; exact_mod_cast Nat.mul_pos (Nat.one_le_pow R 2 (by norm_num)) (by omega)
        have hR1_r : (1 : ℝ) ≤ (R_int : ℝ) := by exact_mod_cast hR_int_pos
        have h1a : 0 ≤ Real.log (S₀.card : ℝ) := Real.log_nonneg hS01
        have h1b : 0 ≤ Real.log (C_coef : ℝ) := Real.log_nonneg hC1_r
        have h1c : 0 ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hE1_r)
        have h1d : 0 ≤ Real.log (8 * (H₁ : ℝ)) := Real.log_nonneg (by linarith only [hH1_r])
        have h1e : 0 ≤ (Δ : ℝ) * Real.log (max 1 ε_slab) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left 1 _))
        have h1f : 0 ≤ Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) := Real.log_nonneg (by nlinarith only [hH1_r, hR1_r])
        have hWnn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => by positivity
        have h1g : 0 ≤ 2 * (H₁ : ℝ) * W_shift + 2 * (H₁ : ℝ) * ε_slab := by positivity
        linarith only [h1a, h1b, h1c, h1d, h1e, h1f, h1g]
      linarith only [h100, hnn_rest, hmaster_bd]
    have hnn_term : (0 : ℝ) ≤ 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) := by positivity
    linarith only [h1, h2, hnn_term]
  have hδ_le_slab : δ_err ≤ Real.exp (-(100 * (n : ℝ))) * U := by
    have h1 : Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) + 100 * (n : ℝ) ≤ B_tot := by
      have hnn : 0 ≤ (H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 200 * (n : ℝ) + 4) +
          2 * (H₁ : ℝ) * W_shift + 2 * (H₁ : ℝ) * ε_slab +
          Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) +
          2 * Real.log (8 * (H₁ : ℝ)) + (Δ : ℝ) * Real.log (max 1 ε_slab) := by
        have hH1_r : (1 : ℝ) ≤ (H₁ : ℝ) := by
          dsimp only [H₁]; exact_mod_cast Nat.mul_pos (Nat.one_le_pow R 2 (by norm_num)) (by omega)
        have h1a : 0 ≤ Real.log (S₀.card : ℝ) := Real.log_nonneg (by rw [hS₀_card]; exact_mod_cast (by omega : 1 ≤ 2 * E₀))
        have h1b : 0 ≤ Real.log (C_coef : ℝ) := Real.log_nonneg (by exact_mod_cast hC_coef_pos)
        have h1c : 0 ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hE_max_pos))
        have h1d : 0 ≤ Real.log (8 * (H₁ : ℝ)) := Real.log_nonneg (by linarith only [hH1_r])
        have h1e : 0 ≤ (Δ : ℝ) * Real.log (max 1 ε_slab) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left 1 _))
        have hWnn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => by positivity
        have h1f : 0 ≤ (H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 200 * (n : ℝ) + 4) := by positivity
        have h1g : 0 ≤ 2 * (H₁ : ℝ) * W_shift + 2 * (H₁ : ℝ) * ε_slab := by positivity
        linarith only [h1a, h1b, h1c, h1d, h1e, h1f, h1g]
      have hHΔ_nn : 0 ≤ 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) := by positivity
      linarith only [hmaster_bd, hB_ge, hnn, hHΔ_nn]
    have hR_le : (R_int : ℝ) ≤ 8 * (H₁ : ℝ) * (R_int : ℝ) := by
      have hH1_r : (1 : ℝ) ≤ (H₁ : ℝ) := by
        dsimp only [H₁]; exact_mod_cast Nat.mul_pos (Nat.one_le_pow R 2 (by norm_num)) (by omega)
      nlinarith only [hH1_r, show (0 : ℝ) ≤ (R_int : ℝ) from Nat.cast_nonneg R_int]
    calc δ_err = (R_int : ℝ) * Λ := rfl
      _ ≤ (8 * (H₁ : ℝ) * (R_int : ℝ)) * Real.exp (-B_tot) :=
          mul_le_mul hR_le hΛ_not.le hΛ_nn (by positivity)
      _ = Real.exp (Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) - B_tot) := by
          rw [Real.exp_sub, Real.exp_log (by
            have hH1 : (0 : ℝ) < (H₁ : ℝ) := by
              dsimp only [H₁]; exact_mod_cast Nat.mul_pos (Nat.one_le_pow R 2 (by norm_num)) (by omega)
            have hR1 : (0 : ℝ) < (R_int : ℝ) := by exact_mod_cast hR_int_pos
            positivity), Real.exp_neg, ← div_eq_mul_inv]
      _ ≤ Real.exp (-(100 * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [h1])
      _ ≤ Real.exp (-(100 * (n : ℝ))) * U := le_mul_of_one_le_right (Real.exp_pos _).le (by linarith only [hU_ge4])
  have hδ_small1 : 2 * (H₁ : ℝ) * δ_err ≤ 1 := by
    have h1 : Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) ≤ B_tot := by
      have hnn : 0 ≤ (H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 200 * (n : ℝ) + 4) +
          2 * (H₁ : ℝ) * W_shift + 2 * (H₁ : ℝ) * ε_slab +
          Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) +
          2 * Real.log (8 * (H₁ : ℝ)) + (Δ : ℝ) * Real.log (max 1 ε_slab) := by
        have hH1_r : (1 : ℝ) ≤ (H₁ : ℝ) := by
          dsimp only [H₁]; exact_mod_cast Nat.mul_pos (Nat.one_le_pow R 2 (by norm_num)) (by omega)
        have h1a : 0 ≤ Real.log (S₀.card : ℝ) := Real.log_nonneg (by rw [hS₀_card]; exact_mod_cast (by omega : 1 ≤ 2 * E₀))
        have h1b : 0 ≤ Real.log (C_coef : ℝ) := Real.log_nonneg (by exact_mod_cast hC_coef_pos)
        have h1c : 0 ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hE_max_pos))
        have h1d : 0 ≤ Real.log (8 * (H₁ : ℝ)) := Real.log_nonneg (by linarith only [hH1_r])
        have h1e : 0 ≤ (Δ : ℝ) * Real.log (max 1 ε_slab) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left 1 _))
        have hWnn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => by positivity
        have h1f : 0 ≤ (H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 200 * (n : ℝ) + 4) := by positivity
        have h1g : 0 ≤ 2 * (H₁ : ℝ) * W_shift + 2 * (H₁ : ℝ) * ε_slab := by positivity
        linarith only [h1a, h1b, h1c, h1d, h1e, h1f, h1g]
      have hHΔ_nn : 0 ≤ 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) := by positivity
      linarith only [hmaster_bd, hB_ge, hnn, hHΔ_nn]
    calc 2 * (H₁ : ℝ) * δ_err = (2 * (H₁ : ℝ) * (R_int : ℝ)) * Λ := by dsimp only [δ_err]; ring
      _ ≤ (8 * (H₁ : ℝ) * (R_int : ℝ)) * Real.exp (-B_tot) := by
          refine mul_le_mul ?_ hΛ_not.le hΛ_nn (by positivity)
          have hnn : 0 ≤ (H₁ : ℝ) * (R_int : ℝ) := by positivity
          linarith only [hnn]
      _ = Real.exp (Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) - B_tot) := by
          rw [Real.exp_sub, Real.exp_log (by
            have hH1 : (0 : ℝ) < (H₁ : ℝ) := by
              dsimp only [H₁]; exact_mod_cast Nat.mul_pos (Nat.one_le_pow R 2 (by norm_num)) (by omega)
            have hR1 : (0 : ℝ) < (R_int : ℝ) := by exact_mod_cast hR_int_pos
            positivity), Real.exp_neg, ← div_eq_mul_inv]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [h1])
      _ = 1 := Real.exp_zero
  have hslab_tilde : ∀ lam ∈ S₀, |tildeAlpha lam| ≤ ε_slab := fun lam hlam => by
    have hα_bd := hS_slab lam (hS₀_sub hlam)
    have hα_le : |∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| ≤ Real.exp (-(100 * (n : ℝ))) * U := by
      have hK_pos : (0 : ℝ) < (K_slab : ℝ) := by exact_mod_cast hK_slab_pos
      refine le_trans hα_bd ?_
      rw [div_le_iff₀ hK_pos, Real.exp_neg, inv_mul_eq_div, div_mul_eq_mul_div,
          le_div_iff₀ (Real.exp_pos _)]
      have := mul_le_mul_of_nonneg_left hK_slab_ge hU_pos.le
      linarith only [this]
    have hdiff := htilde_diff lam R_int (hS_span lam (hS₀_sub hlam)) (hS₀_Rint lam hlam)
    have htri : |tildeAlpha lam| ≤ |tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| +
        |∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| := by
      have hdecomp : tildeAlpha lam = (tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)) +
          ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ) := by ring
      conv_lhs => rw [hdecomp]
      exact abs_add_le _ _
    dsimp only [ε_slab]; linarith only [htri, hdiff, hδ_le_slab, hα_le]
  have harch_err : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) +
      2 * (H₁ : ℝ) * W_shift + 2 * (H₁ : ℝ) * ε_slab +
      ((H₁ * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H₁ : ℝ)) +
      (Δ : ℝ) * Real.log (max 1 ε_slab) +
      Real.log (4 * (H₁ : ℝ) * δ_err + Real.exp (-B_tot)) < -2 := by
    have hH1_r : (1 : ℝ) ≤ (H₁ : ℝ) := by
      dsimp only [H₁]; exact_mod_cast Nat.mul_pos (Nat.one_le_pow R 2 (by norm_num)) (by omega)
    have hR1_r : (1 : ℝ) ≤ (R_int : ℝ) := by exact_mod_cast hR_int_pos
    have harg_le : 4 * (H₁ : ℝ) * δ_err + Real.exp (-B_tot) ≤ (8 * (H₁ : ℝ) * (R_int : ℝ)) * Real.exp (-B_tot) := by
      have h1 : 4 * (H₁ : ℝ) * δ_err ≤ (4 * (H₁ : ℝ) * (R_int : ℝ)) * Real.exp (-B_tot) := by
        dsimp only [δ_err]
        have := mul_le_mul_of_nonneg_left hΛ_not.le (by positivity : 0 ≤ 4 * (H₁ : ℝ) * (R_int : ℝ))
        linarith only [this]
      have h2 : Real.exp (-B_tot) ≤ (4 * (H₁ : ℝ) * (R_int : ℝ)) * Real.exp (-B_tot) := by
        have h4 : (1 : ℝ) ≤ 4 * (H₁ : ℝ) * (R_int : ℝ) := by nlinarith only [hH1_r, hR1_r]
        exact le_mul_of_one_le_left (Real.exp_pos _).le h4
      linarith only [h1, h2]
    have hlog_arg : Real.log (4 * (H₁ : ℝ) * δ_err + Real.exp (-B_tot)) ≤
        Real.log (8 * (H₁ : ℝ) * (R_int : ℝ)) - B_tot := by
      have h8HR_pos : (0 : ℝ) < 8 * (H₁ : ℝ) * (R_int : ℝ) := by nlinarith only [hH1_r, hR1_r]
      have h1 := Real.log_le_log (add_pos_of_nonneg_of_pos (by positivity) (Real.exp_pos _)) harg_le
      rw [Real.log_mul h8HR_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith only [h1]
    have hcast_eq : ((H₁ * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H₁ : ℝ)) =
        (H₁ : ℝ) * (Δ : ℝ) * Real.log (8 * (H₁ : ℝ)) + 2 * Real.log (8 * (H₁ : ℝ)) := by push_cast; ring
    have hnn_200 : 0 ≤ (H₁ : ℝ) * (Δ : ℝ) * (200 * (n : ℝ) + 4) + 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) := by positivity
    rw [hcast_eq]
    linarith only [hlog_arg, hmaster_bd, hB_ge, hnn_200]
  have hvan_final := archimedean_phase1_iterate (by omega : 1 ≤ n) (by omega : 1 ≤ H₀) hΔ_ge1
    hq2 hw_log hL_max_S₀ hC_coef_bd hE_max_bd
    (by rw [hS₀_card]; omega) hC_coef_pos hE_max_pos
    (fun lam hlam => htilde_lin lam (hS_span lam (hS₀_sub hlam)))
    hε_pos hδ_nn (Real.exp_pos (-B_tot)) hslab_tilde
    (fun lam hlam => htilde_diff lam R_int (hS_span lam (hS₀_sub hlam)) (hS₀_Rint lam hlam))
    hslab_ratio R (by omega) hδ_small1 harch_const harch_lin harch_err hvan₀
  -- Step 6: Build nonzero `P : LaurPoly n` and collide with `weighted_torus_multiplicity_estimate`!
  let P : LaurPoly n := ∑ m ∈ S₀, AddMonoidAlgebra.single m (c_sol m : ℂ)
  have hP_coeff : ∀ m : Fin n → ℤ, P.coeff m = if m ∈ S₀ then (c_sol m : ℂ) else 0 := fun m => by
    have hcsum : ∀ (T : Finset (Fin n → ℤ)) (h : (Fin n → ℤ) → LaurPoly n),
        (∑ u ∈ T, h u).coeff m = ∑ u ∈ T, (h u).coeff m := by
      intro T h; induction T using Finset.induction_on with
      | empty => simp
      | insert a t ha ihT => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihT]
    dsimp only [P]; rw [hcsum]; simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : m ∈ S₀
    · rw [Finset.sum_eq_single m (fun u _ hne => ite_eq_right_iff.mpr fun h => absurd h hne) (fun h => absurd hm h),
          if_pos rfl, if_pos hm]
    · rw [if_neg hm]
      exact Finset.sum_eq_zero fun u hu => ite_eq_right_iff.mpr fun (h : u = m) => absurd (h ▸ hu) hm
  have hP_ne : P ≠ 0 := by
    obtain ⟨col0, hcol0⟩ := hp_nz
    intro hP0
    have h0 := congrArg (fun f : LaurPoly n => f.coeff (e_col col0).val) hP0
    rw [hP_coeff, if_pos (e_col col0).property] at h0
    simp only [c_sol, dif_pos (e_col col0).property,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Int.cast_eq_zero] at h0
    rw [Subtype.eta, Equiv.symm_apply_apply] at h0
    exact hcol0 h0
  let R_ball : ℝ := 8 * Real.sqrt ((r_star : ℝ) + 1) * U
  have hP_supp : ∀ m ∈ P.coeff.support,
      (∃ c : Fin r_star → ℤ, m = c ᵥ* A_star) ∧
      ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤ R_ball ^ 2 := fun m hm => by
    have hm_S₀ : m ∈ S₀ := by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hm) (by rw [hP_coeff, if_neg hnot])
    exact ⟨hS_span m (hS₀_sub hm_S₀), hS_ball m (hS₀_sub hm_S₀)⟩
  have hvan_laur := laurListDeriv_vanish_of_PhiLat_zero hq2
    (fun v hv => by
      obtain ⟨α_v, hα_v⟩ := hcomplex_decomp v hv
      exact ⟨α_v, fun m hm => hα_v m (hS_span m (hS₀_sub hm))⟩)
    hvan_final
  let h_step : ℕ := (H₁ - 1) / r_star
  let M_step : ℕ := (T₁ - 1) / r_star
  have hH₁_big : 2 * r_star + 1 ≤ H₁ := by
    have h2 : H₀ ≤ H₁ := Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow _ _ (by norm_num))
    have hLn2 : (1 : ℝ) ≤ L_n ^ 2 := by nlinarith only [hLn_ge1]
    have hH₀_ge_n : 2 * n + 1 ≤ H₀ := by
      have : (2 * n + 1 : ℝ) ≤ (H₀ : ℝ) := by nlinarith only [hH₀_ge, hLn2, hn_le_W, hW_ge4]
      exact_mod_cast this
    omega
  have hT₁_big : 4 * r_star + 2 ≤ T₁ := by
    have hT₀_100 : 100 * R ≤ T₀ := by
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      exact_mod_cast (by nlinarith only [hα_ge, hU_ge4, hT₀_ge, hR_nn] : 100 * (R : ℝ) ≤ (T₀ : ℝ))
    dsimp only [T₁]; omega
  have hh_step_pos : 1 ≤ h_step := Nat.div_pos (by omega) (by omega)
  have hM_step_pos : 1 ≤ M_step := Nat.div_pos (by omega) (by omega)
  have hH₁_cond : r_star * h_step + 1 ≤ H₁ := by dsimp only [h_step]; have := Nat.mul_div_le (H₁ - 1) r_star; omega
  have hT₁_cond : r_star * M_step + 1 ≤ T₁ := by dsimp only [M_step]; have := Nat.mul_div_le (T₁ - 1) r_star; omega
  have hq_ne_c : ∀ i : Fin n, (q i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
  obtain ⟨j, A', hj1, hjr, hA'_span, hA'_ind, hcases⟩ :=
    weighted_torus_multiplicity_estimate (by omega : 1 ≤ n) (by omega : 1 ≤ r_star) hrn
      hh_step_pos hM_step_pos hH₁_cond hT₁_cond w hw A_star hsub.2.2.1 b hb_ne
      (fun i => (q i : ℂ)) hq_ne_c (prod_zpow_eq_one_imp_zero hq2 hq_cop)
      R_ball (by positivity) P hP_ne hP_supp
      (fun s hs vs hlen horth => hvan_laur s hs vs (le_of_lt hlen) horth)
  -- Step 7: Derive contradiction in BOTH Case 1 and Case 2!
  let D₀ : ℕ := ⌈Real.sqrt (j : ℝ) * R_ball⌉₊
  have hD₀_le : (D₀ : ℝ) ≤ 12 * (r_star : ℝ) * U := by
    have hsqrt_le : Real.sqrt (j : ℝ) * Real.sqrt ((r_star : ℝ) + 1) ≤ (5 : ℝ) / 4 * (r_star : ℝ) := by
      have hj_le : (j : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast hjr
      have hsq : (Real.sqrt (j : ℝ) * Real.sqrt ((r_star : ℝ) + 1)) ^ 2 ≤ ((5 : ℝ) / 4 * (r_star : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg j), Real.sq_sqrt (by positivity)]
        have hr2_r : (2 : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast hr2
        nlinarith only [hj_le, hr2_r]
      exact le_of_sq_le_sq hsq (by positivity)
    have hlt : (D₀ : ℝ) < Real.sqrt (j : ℝ) * R_ball + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : Real.sqrt (j : ℝ) * R_ball ≤ 10 * (r_star : ℝ) * U := by dsimp only [R_ball]; nlinarith only [hsqrt_le, hU_pos]
    have hr2_r : (2 : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast hr2
    nlinarith only [hlt, h1, hr2_r, hU_ge4]
  have hh_step_ge : (H₁ : ℝ) / (2 * (r_star : ℝ)) ≤ (h_step : ℝ) := by
    have h1 : H₁ - 1 < r_star * (h_step + 1) := Nat.lt_mul_div_succ (H₁ - 1) (by omega)
    have h1b : r_star * (h_step + 1) ≤ 2 * r_star * h_step := by
      have hmul := Nat.mul_le_mul_left r_star (by omega : h_step + 1 ≤ 2 * h_step)
      have heq : r_star * (2 * h_step) = 2 * r_star * h_step := by ring
      omega
    have h2r : (H₁ : ℝ) ≤ 2 * (r_star : ℝ) * (h_step : ℝ) := by exact_mod_cast (by omega : H₁ ≤ 2 * r_star * h_step)
    rw [div_le_iff₀ (by positivity)]; linarith only [h2r]
  have hM_step_ge : α_ratio * U / (4 * (r_star : ℝ)) ≤ (M_step : ℝ) := by
    have h1 : T₁ - 1 < r_star * (M_step + 1) := Nat.lt_mul_div_succ (T₁ - 1) (by omega)
    have h1b : r_star * (M_step + 1) ≤ 2 * r_star * M_step := by
      have hmul := Nat.mul_le_mul_left r_star (by omega : M_step + 1 ≤ 2 * M_step)
      have heq : r_star * (2 * M_step) = 2 * r_star * M_step := by ring
      omega
    have h2 : T₀ ≤ 4 * r_star * M_step := by
      have h2T₁ : T₀ ≤ 2 * T₁ := by dsimp only [T₁]; omega
      have h3 : T₁ ≤ 2 * r_star * M_step := by omega
      have h4 : 2 * (2 * r_star * M_step) = 4 * r_star * M_step := by ring
      omega
    have h2r : (T₀ : ℝ) ≤ 4 * (r_star : ℝ) * (M_step : ℝ) := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]; linarith only [h2r, hT₀_ge]
  have hC'_ge1 : 1 ≤ weightedCovolSq w A' := by
    have hpos := (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA'_ind)).det_pos
    have hcast : ((weightedGram w A').det : ℝ) = (weightedMatReal w A' * (weightedMatReal w A')ᵀ).det := by
      rw [← weightedGram_map_real w A']; exact RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A')
    have hdet_pos : 0 < (weightedGram w A').det := by exact_mod_cast (hcast.symm ▸ hpos)
    dsimp only [weightedCovolSq]; omega
  have hsqrtC'_ge1 : 1 ≤ Real.sqrt (weightedCovolSq w A' : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (weightedCovolSq w A' : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hC'_ge1)
  have h2pow_rhs : (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * n)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hjr hrn)
    push_cast; linarith
  rcases hcases with hcase1 | ⟨hb_A', hcase2⟩
  · -- Case 1: `√C' * h_step * M^j ≤ 2^(n/2 + j) * D₀^j`!
    have hLHS_ge : ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j ≤
        Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M_step : ℝ) ^ j := by
      calc ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j
          ≤ 1 * (h_step : ℝ) * (M_step : ℝ) ^ j := by
            rw [one_mul]; exact mul_le_mul hh_step_ge (pow_le_pow_left₀ (by positivity) hM_step_ge j) (by positivity) (by positivity)
        _ ≤ _ := by gcongr
    have hRHS_le : (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j ≤
        (2 : ℝ) ^ (2 * n) * (12 * (r_star : ℝ) * U) ^ j := by gcongr
    have hcomb := le_trans (le_trans hLHS_ge hcase1) hRHS_le
    have hmul : (H₁ : ℝ) * α_ratio ^ j * U ^ j ≤
        (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) * (48 * (r_star : ℝ) ^ 2) ^ j * U ^ j := by
      have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
      have h1 := mul_le_mul_of_nonneg_right hcomb (by positivity : 0 ≤ 2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j)
      have hL : ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j *
          (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j) = (H₁ : ℝ) * α_ratio ^ j * U ^ j := by
        rw [div_pow, mul_pow]; field_simp [hr_pos.ne']
      have hR : (2 : ℝ) ^ (2 * n) * (12 * (r_star : ℝ) * U) ^ j *
          (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j) =
          (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) * (48 * (r_star : ℝ) ^ 2) ^ j * U ^ j := by
        rw [pow_succ, mul_pow, mul_pow, mul_pow, mul_pow,
            show (48 : ℝ) ^ j = (12 : ℝ) ^ j * (4 : ℝ) ^ j by rw [← mul_pow]; norm_num]
        ring
      linarith
    have hcancel := le_of_mul_le_mul_right hmul (pow_pos hU_pos j)
    have h48r_le : 48 * (r_star : ℝ) ^ 2 ≤ α_ratio * (n : ℝ) := by
      have hrn_r : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
      have hR_n : (n : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge_n
      nlinarith only [hrn_r, hR_n, hα_ge, show (0 : ℝ) ≤ (r_star : ℝ) from Nat.cast_nonneg r_star]
    have hpow48 : (48 * (r_star : ℝ) ^ 2) ^ j ≤ α_ratio ^ j * (n : ℝ) ^ n := by
      have h1 : (n : ℝ) ^ j ≤ (n : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (le_trans hjr hrn)
      calc (48 * (r_star : ℝ) ^ 2) ^ j ≤ (α_ratio * (n : ℝ)) ^ j := pow_le_pow_left₀ (by positivity) h48r_le j
        _ = α_ratio ^ j * (n : ℝ) ^ j := mul_pow _ _ j
        _ ≤ α_ratio ^ j * (n : ℝ) ^ n := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hH₁_small : (H₁ : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) * (n : ℝ) ^ n := by
      have hstep1 : (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hrn) (by positivity)
      have hstep2 := mul_le_mul hstep1 hpow48 (by positivity) (by positivity)
      exact le_of_mul_le_mul_right (by linarith only [hcancel, hstep2]) (pow_pos hα_pos j)
    have hH₁_big_r : (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) * (n : ℝ) ^ n < (H₁ : ℝ) := by
      have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h2pow : (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) < (2 : ℝ) ^ (195 * n + 35) := by
        calc (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hn_le_2n (by positivity)
          _ = (2 : ℝ) ^ (3 * n + 1) := by rw [← pow_add]; congr 1; omega
          _ < (2 : ℝ) ^ (195 * n + 35) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have hLn1 : (1 : ℝ) ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := Real.one_le_rpow hLn_ge1 (by positivity)
      have hΓ_gt : (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) * (n : ℝ) ^ n < Γ₀ := by
        dsimp only [Γ₀]
        have h1 := mul_lt_mul_of_pos_right h2pow (by positivity : (0 : ℝ) < (n : ℝ) ^ n)
        have h2 : (2 : ℝ) ^ (195 * n + 35) * (n : ℝ) ^ n ≤
            (2 : ℝ) ^ (195 * n + 35) * (n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hLn1
        linarith only [h1, h2]
      have hH₀1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ H₀)
      dsimp only [H₁]; push_cast
      have h2R_le_H : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ R * (H₀ : ℝ) := le_mul_of_one_le_right (by positivity) hH₀1
      linarith only [hΓ_gt, h2R_ge, h2R_le_H]
    linarith only [hH₁_small, hH₁_big_r]
  · -- Case 2: `b ∈ rowspan_ℚ(A')`, so `C_star ≤ weightedCovolSq w A'` by global minimality!
    have hC_star_le : C_star ≤ weightedCovolSq w A' := hmin j A' hj1 (le_trans hjr hrn) hA'_ind hb_A'
    have hsqrtC_le' : Real.sqrt (C_star : ℝ) ≤ Real.sqrt (weightedCovolSq w A' : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hC_star_le)
    have hLHS_ge : Real.sqrt (C_star : ℝ) * ((H₁ : ℝ) / (2 * (r_star : ℝ))) *
        (α_ratio * U / (4 * (r_star : ℝ))) ^ (j - 1) ≤
        Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M_step : ℝ) ^ (j - 1) :=
      mul_le_mul (mul_le_mul hsqrtC_le' hh_step_ge (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hM_step_ge (j - 1)) (by positivity) (by positivity)
    have hRHS_le : (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j ≤
        (2 : ℝ) ^ (2 * n) * (12 * (r_star : ℝ) * U) ^ j := by gcongr
    have hcomb := le_trans (le_trans hLHS_ge hcase2) hRHS_le
    have hj_sub : j = (j - 1) + 1 := by omega
    have hmul : Real.sqrt (C_star : ℝ) * (H₁ : ℝ) * α_ratio ^ (j - 1) * U ^ (j - 1) ≤
        (2 : ℝ) ^ (2 * n + 1) * 12 * (r_star : ℝ) ^ 2 * (48 * (r_star : ℝ) ^ 2) ^ (j - 1) * U * U ^ (j - 1) := by
      have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
      have h1 := mul_le_mul_of_nonneg_right hcomb (by positivity : 0 ≤ 2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ (j - 1))
      have hL : Real.sqrt (C_star : ℝ) * ((H₁ : ℝ) / (2 * (r_star : ℝ))) *
          (α_ratio * U / (4 * (r_star : ℝ))) ^ (j - 1) *
          (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ (j - 1)) =
          Real.sqrt (C_star : ℝ) * (H₁ : ℝ) * α_ratio ^ (j - 1) * U ^ (j - 1) := by
        rw [div_pow, mul_pow]; field_simp [hr_pos.ne']
      have hR : (2 : ℝ) ^ (2 * n) * (12 * (r_star : ℝ) * U) ^ j *
          (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ (j - 1)) =
          (2 : ℝ) ^ (2 * n + 1) * 12 * (r_star : ℝ) ^ 2 * (48 * (r_star : ℝ) ^ 2) ^ (j - 1) * U * U ^ (j - 1) := by
        rw [show (12 * (r_star : ℝ) * U) ^ j = (12 * (r_star : ℝ) * U) ^ (j - 1) * (12 * (r_star : ℝ) * U) by
              rw [← pow_succ, ← hj_sub],
            pow_succ, mul_pow, mul_pow, mul_pow, mul_pow,
            show (48 : ℝ) ^ (j - 1) = (12 : ℝ) ^ (j - 1) * (4 : ℝ) ^ (j - 1) by rw [← mul_pow]; norm_num]
        ring
      linarith
    have hcancel1 : Real.sqrt (C_star : ℝ) * ((2 : ℝ) ^ R * (H₀ : ℝ)) * α_ratio ^ (j - 1) ≤
        (2 : ℝ) ^ (2 * n + 1) * 12 * (r_star : ℝ) ^ 2 * (48 * (r_star : ℝ) ^ 2) ^ (j - 1) * U := by
      have h := le_of_mul_le_mul_right hmul (pow_pos hU_pos (j - 1))
      dsimp only [H₁] at h; push_cast at h; exact h
    have hd_split : d = (j - 1) + (r_star - j) := by omega
    have hcancel2 : (2 : ℝ) ^ R ≤
        (2 : ℝ) ^ (2 * n + 1) * 60 * (K_slab : ℝ) * (r_star : ℝ) ^ 2 * (48 * (r_star : ℝ) ^ 2) ^ (j - 1) *
          (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j) := by
      have hsub_U := le_trans hcancel1 (mul_le_mul_of_nonneg_left hU_le_5 (by positivity))
      have hR_rew : (2 : ℝ) ^ (2 * n + 1) * 12 * (r_star : ℝ) ^ 2 * (48 * (r_star : ℝ) ^ 2) ^ (j - 1) *
          (5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) =
          ((2 : ℝ) ^ (2 * n + 1) * 60 * (K_slab : ℝ) * (r_star : ℝ) ^ 2 * (48 * (r_star : ℝ) ^ 2) ^ (j - 1) *
            (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j)) *
          (Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * α_ratio ^ (j - 1)) := by
        rw [show 16 * α_ratio / (r_star : ℝ) = (16 / (r_star : ℝ)) * α_ratio by ring, mul_pow, hd_split, pow_add]; ring
      have hL_rew : Real.sqrt (C_star : ℝ) * ((2 : ℝ) ^ R * (H₀ : ℝ)) * α_ratio ^ (j - 1) =
          (2 : ℝ) ^ R * (Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * α_ratio ^ (j - 1)) := by ring
      rw [hL_rew, hR_rew] at hsub_U
      have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
      exact le_of_mul_le_mul_right hsub_U (by positivity)
    have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
    have hr_pow_miracle : (r_star : ℝ) ^ 2 * ((r_star : ℝ) ^ 2) ^ (j - 1) *
        (1 / (r_star : ℝ)) ^ d * (n : ℝ) ^ (r_star - j) ≤ (n : ℝ) * (n : ℝ) ^ n := by
      have hpow_eq : (r_star : ℝ) ^ 2 * ((r_star : ℝ) ^ 2) ^ (j - 1) *
          (1 / (r_star : ℝ)) ^ d * (n : ℝ) ^ (r_star - j) =
          (r_star : ℝ) * (r_star : ℝ) ^ j * ((n : ℝ) / (r_star : ℝ)) ^ (r_star - j) := by
        rw [← pow_mul, _root_.one_div_pow, div_pow]
        have h1 : (r_star : ℝ) ^ 2 * (r_star : ℝ) ^ (2 * (j - 1)) = (r_star : ℝ) ^ (2 * j) := by
          rw [← pow_add]; congr 1; omega
        have h2 : (r_star : ℝ) ^ (2 * j) = (r_star : ℝ) * (r_star : ℝ) ^ j * (r_star : ℝ) ^ (j - 1) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have h3 : (r_star : ℝ) ^ d = (r_star : ℝ) ^ (j - 1) * (r_star : ℝ) ^ (r_star - j) := by
          rw [← pow_add, ← hd_split]
        rw [h1, h2, h3]; field_simp [hr_pos.ne']
      rw [hpow_eq]
      have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) / (r_star : ℝ) := (one_le_div hr_pos).mpr (by exact_mod_cast hrn)
      have hr1 : (1 : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast (by omega : 1 ≤ r_star)
      calc (r_star : ℝ) * (r_star : ℝ) ^ j * ((n : ℝ) / (r_star : ℝ)) ^ (r_star - j)
          ≤ (n : ℝ) * (r_star : ℝ) ^ r_star * ((n : ℝ) / (r_star : ℝ)) ^ r_star := by
            have ha : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
            have hb : (r_star : ℝ) ^ j ≤ (r_star : ℝ) ^ r_star := pow_le_pow_right₀ hr1 hjr
            have hc : ((n : ℝ) / (r_star : ℝ)) ^ (r_star - j) ≤ ((n : ℝ) / (r_star : ℝ)) ^ r_star :=
              pow_le_pow_right₀ hnr_ge1 (Nat.sub_le r_star j)
            gcongr
        _ = (n : ℝ) * (n : ℝ) ^ r_star := by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr_pos.ne']
        _ ≤ (n : ℝ) * (n : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hrn) (Nat.cast_nonneg n)
    have h2R_lt_Γ₀ : (2 : ℝ) ^ R < Γ₀ := by
      have hα_pow : α_ratio ^ (r_star - j) ≤
          (230400 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
        have h23 : (230400 : ℝ) ^ (r_star - j) ≤ (230400 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        have hLn_rj : (L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
          rw [← Real.rpow_natCast (L_n ^ ((3 : ℝ) / 2)) (r_star - j), ← Real.rpow_mul hLn_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le hLn_ge1 ?_
          have : ((r_star - j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r_star - j ≤ n)
          linarith
        calc α_ratio ^ (r_star - j)
            ≤ (230400 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) := pow_le_pow_left₀ hα_pos.le hα_le (r_star - j)
          _ = (230400 : ℝ) ^ (r_star - j) * (n : ℝ) ^ (r_star - j) * (L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) := by rw [mul_pow, mul_pow]
          _ ≤ (230400 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
      have h48_n : (48 : ℝ) ^ (j - 1) ≤ (48 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      have h16_n : (16 : ℝ) ^ d ≤ (16 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hdn
      have hconst_lt : (2 : ℝ) ^ (2 * n + 1) * 60 * (2 : ℝ) ^ (151 * n + 4) * (48 : ℝ) ^ n * (16 : ℝ) ^ n * (230400 : ℝ) ^ n * (n : ℝ) <
          (2 : ℝ) ^ (195 * n + 35) := by
        have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        have h48_16_23 : (48 : ℝ) ^ n * (16 : ℝ) ^ n * (230400 : ℝ) ^ n ≤ (2 : ℝ) ^ (28 * n) := by
          rw [← mul_pow, ← mul_pow, show (2 : ℝ) ^ (28 * n) = ((2 : ℝ) ^ 28) ^ n by rw [← pow_mul]]
          exact pow_le_pow_left₀ (by positivity) (by norm_num) n
        calc (2 : ℝ) ^ (2 * n + 1) * 60 * (2 : ℝ) ^ (151 * n + 4) * (48 : ℝ) ^ n * (16 : ℝ) ^ n * (230400 : ℝ) ^ n * (n : ℝ)
            ≤ (2 : ℝ) ^ (2 * n + 1) * 64 * (2 : ℝ) ^ (151 * n + 4) * (2 : ℝ) ^ (28 * n) * (2 : ℝ) ^ n := by
              have h1 : (2 : ℝ) ^ (2 * n + 1) * 60 * (2 : ℝ) ^ (151 * n + 4) * ((48 : ℝ) ^ n * (16 : ℝ) ^ n * (230400 : ℝ) ^ n) * (n : ℝ) ≤
                  (2 : ℝ) ^ (2 * n + 1) * 64 * (2 : ℝ) ^ (151 * n + 4) * (2 : ℝ) ^ (28 * n) * (2 : ℝ) ^ n := by gcongr; norm_num
              linarith
          _ = (2 : ℝ) ^ (182 * n + 11) := by
              rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          _ < (2 : ℝ) ^ (195 * n + 35) := pow_lt_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ R
          ≤ (2 : ℝ) ^ (2 * n + 1) * 60 * (K_slab : ℝ) * (r_star : ℝ) ^ 2 * (48 * (r_star : ℝ) ^ 2) ^ (j - 1) *
              (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j) := hcancel2
        _ = (2 : ℝ) ^ (2 * n + 1) * 60 * (K_slab : ℝ) * (48 : ℝ) ^ (j - 1) * (16 : ℝ) ^ d *
              ((r_star : ℝ) ^ 2 * ((r_star : ℝ) ^ 2) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d) * α_ratio ^ (r_star - j) := by
              rw [mul_pow, show 16 / (r_star : ℝ) = 16 * (1 / (r_star : ℝ)) by ring, mul_pow]; ring
        _ ≤ (2 : ℝ) ^ (2 * n + 1) * 60 * (2 : ℝ) ^ (151 * n + 4) * (48 : ℝ) ^ n * (16 : ℝ) ^ n *
              ((r_star : ℝ) ^ 2 * ((r_star : ℝ) ^ 2) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d) *
              ((230400 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by gcongr
        _ = ((2 : ℝ) ^ (2 * n + 1) * 60 * (2 : ℝ) ^ (151 * n + 4) * (48 : ℝ) ^ n * (16 : ℝ) ^ n * (230400 : ℝ) ^ n) *
              ((r_star : ℝ) ^ 2 * ((r_star : ℝ) ^ 2) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d * (n : ℝ) ^ (r_star - j)) *
              L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ (2 * n + 1) * 60 * (2 : ℝ) ^ (151 * n + 4) * (48 : ℝ) ^ n * (16 : ℝ) ^ n * (230400 : ℝ) ^ n) *
              ((n : ℝ) * (n : ℝ) ^ n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
        _ = ((2 : ℝ) ^ (2 * n + 1) * 60 * (2 : ℝ) ^ (151 * n + 4) * (48 : ℝ) ^ n * (16 : ℝ) ^ n * (230400 : ℝ) ^ n * (n : ℝ)) *
              ((n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by ring
        _ < (2 : ℝ) ^ (195 * n + 35) * ((n : ℝ) ^ n * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) :=
              mul_lt_mul_of_pos_right hconst_lt (by positivity)
        _ = Γ₀ := by dsimp only [Γ₀]; ring
    linarith only [h2R_ge, h2R_lt_Γ₀]

/-- **주 정리 43.9 (`sharpened_archimedean_n_log_baker` — 무-$(\log B)^n$ 전역 아르키메데스 $n$-로그 Baker 정리)**:
임의의 $n \ge 1$, 쌍별 서로소 정수 $q_0, \dots, q_{n-1} \ge 2$, 비영 정수 벡터 $b \in \mathbb{Z}^n \setminus \{0\}$
($B := \max(1, \max_i |b_i|)$, $\Omega := \prod_i \log q_i$, $W := \log(\Omega B + 2) + n + 2$)에 대해:
$$\exp\!\left(-2^{420 n + 120} \cdot n^n \cdot (\log(n + 2))^{4 n} \cdot \Omega \cdot W^3\right)
  \le \left|\sum_{i : \operatorname{Fin} n} (b_i : \mathbb{R}) \log(q_i : \mathbb{R})\right|.$$ -/
theorem sharpened_archimedean_n_log_baker {n : ℕ} (hn : 1 ≤ n)
    {q : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (b i).natAbs)
    let W : ℝ := Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    Real.exp (-((2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        Ω * W ^ 3)) ≤ |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)| := by
  classical
  intro Ω B W
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hb_B : ∀ i, (b i).natAbs ≤ B := fun i =>
    le_trans (Finset.le_sup (f := fun j : Fin n => (b j).natAbs) (Finset.mem_univ i)) (le_max_right 1 _)
  let w : Fin n → ℕ := intWeight q
  have hw : ∀ i, 1 ≤ w i := fun i => intWeight_pos q i
  have hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ) := fun i => by
    have hlt := two_mul_log_lt_intWeight q i
    have hnn : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
    linarith only [hlt, hnn]
  obtain ⟨r_star, A_star, C_star, hsub, hC_eq, hC1, hC_le, hmin⟩ :=
    exists_global_min_sublattice_full hn hw hb_ne
  by_cases hr1 : r_star = 1
  · subst hr1
    obtain ⟨c_int, hc_int⟩ := hsub.2.2.2
    have hb_eq : b = c_int 0 • A_star 0 := by
      funext i; have := congrFun hc_int i; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hc0_ne : c_int 0 ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hb_eq; exact hb_ne hb_eq
    have hA0_ne : A_star 0 ≠ 0 := by
      intro h0; rw [h0, smul_zero] at hb_eq; exact hb_ne hb_eq
    have hrank1 := rank_one_archimedean_bound hn hq2 hq_cop hw_log hA0_ne hc0_ne hb_eq
    rw [← hC_eq] at hrank1
    -- Show `√n * √C_star + log 2 ≤ 2^{420 n + 120} * n^n * L_n^{4n} * Ω * W^3`!
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hexp05 : Real.exp (0.5 : ℝ) ≤ 2 := by
        have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (0.5 : ℝ)]
      have := Real.log_le_log (Real.exp_pos 0.5) hexp05; rw [Real.log_exp] at this; linarith
    have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => lt_of_lt_of_le (by norm_num) (le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hq2 i)))
    have hΩ_ge : (1 : ℝ) / (2 : ℝ) ^ n ≤ Ω := by
      have h1 : (1 : ℝ) / (2 : ℝ) ^ n = ∏ _i : Fin n, ((1 : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
      rw [h1]; dsimp only [Ω]; gcongr with i _
      exact le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hq2 i))
    have h2nΩ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have := mul_le_mul_of_nonneg_left hΩ_ge h2n_pos.le
      rwa [mul_div_cancel₀ _ h2n_pos.ne'] at this
    have hsqrtC_le : Real.sqrt (C_star : ℝ) ≤ (2 : ℝ) ^ (3 * n) * Ω := by
      have h1 : Real.sqrt (C_star : ℝ) ≤ ∏ i : Fin n, (w i : ℝ) := by
        have hsq : (C_star : ℝ) ≤ (∏ i : Fin n, (w i : ℝ)) ^ 2 := by exact_mod_cast hC_le
        calc Real.sqrt (C_star : ℝ) ≤ Real.sqrt ((∏ i : Fin n, (w i : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = ∏ i : Fin n, (w i : ℝ) := Real.sqrt_sq (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
      have h2 : ∏ i : Fin n, (w i : ℝ) ≤ (4 : ℝ) ^ n * Ω := prod_intWeight_le_ge2 hq2
      have h48 : (4 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 * n) := by
        rw [show (2 : ℝ) ^ (3 * n) = (8 : ℝ) ^ n by rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h48 hΩ_pos.le))
    have hW_ge3 : 3 ≤ W := by
      dsimp only [W]
      have h1 : 0 ≤ Real.log (Ω * (B : ℝ) + 2) := by
        refine Real.log_nonneg ?_
        have h0 : 0 ≤ Ω * (B : ℝ) := by positivity
        linarith only [h0]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [h1, hn1]
    have hLn_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
      have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [hn1, Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
    have hexp_le : Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) + Real.log 2 ≤
        (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω * W ^ 3 := by
      have hsqrtn : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ n := by
        have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hn1]
        have h2 : (n : ℝ) ≤ (n : ℝ) ^ n := by
          calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (n : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hn) hn
        exact le_trans h1 h2
      have hlog2_le : Real.log 2 ≤ (2 : ℝ) ^ n * Ω := by
        have hlog2_1 : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
        linarith only [hlog2_1, h2nΩ_ge1]
      have hLn1 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
      have hW3 : (1 : ℝ) ≤ W ^ 3 := one_le_pow₀ (by linarith only [hW_ge3])
      have hnn1 : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hn)
      have hA : Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) ≤ (2 : ℝ) ^ (3 * n) * (n : ℝ) ^ n * Ω := by
        have := mul_le_mul hsqrtn hsqrtC_le (Real.sqrt_nonneg _) (by positivity)
        linarith only [this]
      have hB : Real.log 2 ≤ (2 : ℝ) ^ n * (n : ℝ) ^ n * Ω := by
        have := mul_le_mul_of_nonneg_left hnn1 (by positivity : 0 ≤ (2 : ℝ) ^ n * Ω)
        linarith only [hlog2_le, this]
      have h2sum : (2 : ℝ) ^ (3 * n) + (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (420 * n + 120) := by
        have ha : (2 : ℝ) ^ (3 * n) ≤ (2 : ℝ) ^ (420 * n + 119) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hb : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (420 * n + 119) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hc : 2 * (2 : ℝ) ^ (420 * n + 119) = (2 : ℝ) ^ (420 * n + 120) := by rw [pow_succ]; ring
        linarith only [ha, hb, hc]
      have hstep1 : Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) + Real.log 2 ≤
          (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * Ω := by
        have := mul_le_mul_of_nonneg_right h2sum (by positivity : 0 ≤ (n : ℝ) ^ n * Ω)
        linarith only [hA, hB, this]
      have hstep2 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * W ^ 3 := by nlinarith only [hLn1, hW3]
      have hstep3 := mul_le_mul_of_nonneg_left hstep2 (by positivity : 0 ≤ (2 : ℝ) ^ (420 * n + 120) * (n : ℝ) ^ n * Ω)
      linarith only [hstep1, hstep3]
    have hhalf_eq : (1 : ℝ) / 2 * Real.exp (-(Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ))) =
        Real.exp (-(Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) + Real.log 2)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num), inv_eq_one_div, mul_comm]
    rw [hhalf_eq] at hrank1
    exact le_trans (Real.exp_le_exp.mpr (by linarith only [hexp_le])) hrank1
  · have hr2 : 2 ≤ r_star := by have := hsub.1; omega
    have hn2 : 2 ≤ n := by have := hsub.2.1; omega
    exact sharp_arch_baker_rank_ge2 hn2 hr2 hsub.2.1 hB1 hq2 hq_cop hb_ne hb_B
      A_star C_star hsub hC_eq hC1 hC_le hmin

end SharpenedArchimedeanNLogBaker

end AbcResearch
