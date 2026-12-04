import Mathlib
import AbcResearch.Baker.ZeroLogBNPadicBaker
import AbcResearch.Core.SignedQuadraticBesicovitch
import AbcResearch.Core.CoprimeRootBesicovitch
import AbcResearch.Baker.CExpArchimedeanBaker

/-!
# 모듈 48: 무-$n^n$ 전역 $p$-진 $n$-로그 Baker 정리 (`CExpPadicBaker`)

이 모듈은 모듈 43 (`ZeroLogBNPadicBaker`)의 전역 $p$-진 $n$-로그 Baker 상계에서
마지막 초지수 인자 **$n^n$을 완전히 제거**한다!

## 핵심 수학적 돌파구 (`sorry` 0개, 표준 공리만 사용)
1. **최소 합동 부분격자의 일반 $\ell$-포화성 (`min_cong_sublattice_saturated`)**:
   - 가중 공체적 제곱 `C_star`를 최소화하는 합동 부분격자 $\Lambda_* \subseteq \mathcal{L}_p(k_0)$는
     임의의 정수 $\ell \ge 2$에 대해 $\mathcal{L}_p(k_0)$ 내부에서 완전 포화된다:
     $v \in \mathcal{L}_p(k_0),\ \ell v \in \Lambda_* \implies v \in \Lambda_*$.
   - 특히 $p = 2, \ell = 3$일 때 $\gcd(3, 2^{k_0 - 1}) = 1$이므로 $\Lambda_*$는 **무조건 3-포화**!
   - 홀수 소수 $p \ge 3, \ell = 2$일 때 부호 불변량 $\sigma(\lambda) \prod q_i^{\lambda_i} \equiv 1 \pmod{p^{k_0}}$
     ($\sigma(\lambda) \in \{+1, -1\}$)가 모든 이등분 라운드에서 닫혀 있으며,
     매 라운드 $2 \lambda \in \Lambda_*$가 자동 보존된다!
2. **통합 이동 $p$-진 1단계 배가 및 유리 분수점 Hermite 평가**:
   - `aShift ℓ k := (ℓ ^ k - 1) / (ℓ - 1)` ($\ell a_k + 1 = a_{k+1}$)를 도입하여,
     $p \ge 3$ ($\ell = 2$, 부호 $\sigma$)과 $p = 2$ ($\ell = 3$, $\sigma \equiv 1$)을
     하나의 `PhiLatPadicShift`와 `padic_phase1_shift_double_step`으로 통합!
   - 분수점 $t = s + \ell^{-(k+1)} \in \mathbb{Z}_p$에서의 Hermite 평가는
     Bézout 정수 근사 $x_{\mathrm{int}} \equiv t \pmod{p^M}$로 기존 `unified_hermite_poly_valGe`를
     **단 10줄**로 직접 호출!
3. **반복 $p$-진 Kummer–Besicovitch 축소 (`K = O(log n)` 라운드)**:
   - 홀수 소수 $p \ge 3$: `SignedQuadraticBesicovitch`의 `signedRadMat` ($2^{n+1} \times 2^{n+1}$)로
     부호·홀짝 쌍 $(\delta, \varepsilon)$ 분리 및 반경 $1/2$ 축소 ($K = \lceil \log_2(32(r_*+1)) \rceil + 1$).
   - 소수 $p = 2$: `CoprimeRootBesicovitch`의 `radMat` ($3^n \times 3^n$)로
     $\bmod 3$ 잉여류 분리 및 반경 $1/3$ 축소 ($K = \lceil \log_3(16(r_*+1)) \rceil$).
   - 최종 축소 로랑 다항식 $P_K$의 가중 반경 $R_{\mathrm{final}} = U / \sqrt{r_* + 1}$에서
     $D_0 \le 2 U$가 되어 **$n^n$ 인자가 완전히 소멸**!
4. **주 정리 (`c_exp_padic_n_log_baker`, `c_exp_padic_n_log_baker_sum`)**:
   서로 다른 소수 $q_0, \dots, q_{n-1}$ ($p \nmid q_i$)에 대해:
   $$V \log p \le 2^{255 n + 95} \cdot (\log(n + 2))^{4 n} \cdot p \cdot \Omega \cdot W^3$$
   (합 버전은 $2^{255 n + 105}$). -/

namespace AbcResearch

open Nat Finset BigOperators Polynomial
open scoped Classical Matrix

/-! ## Section 1: 합동 부분격자 일반 $\ell$-포화성 및 선형 소행렬식 좌표 -/

section PadicLatticeSaturation

/-- 단위행렬의 `u₀`행을 `f`로 교체한 행렬의 행렬식은 정확히 `f u₀`이다. -/
private lemma det_updateRow_one_padic {r : ℕ} (u₀ : Fin r) (f : Fin r → ℚ) :
    ((1 : Matrix (Fin r) (Fin r) ℚ).updateRow u₀ f).det = f u₀ := by
  classical
  let M : Matrix (Fin r) (Fin r) ℚ := (1 : Matrix (Fin r) (Fin r) ℚ).updateRow u₀ f
  change M.det = f u₀
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀)]
    have hdiag : M u₀ u₀ = f u₀ := by simp [M]
    have hrest : ∏ i ∈ Finset.univ.erase u₀, M i i = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne : i ≠ u₀ := Finset.ne_of_mem_erase hi
        simp [M, Matrix.updateRow_ne hne]
    rw [hdiag, hrest, mul_one]
  · intro σ _ hσ
    have hex : ∃ i : Fin r, σ i ≠ u₀ ∧ σ i ≠ i := by
      by_contra hall
      push Not at hall
      apply hσ
      refine Equiv.ext fun i => ?_
      by_cases hsi : σ i = u₀
      · by_contra hne
        have hne' : σ i ≠ i := hne
        let j : Fin r := σ.symm i
        have hσj : σ j = i := σ.apply_symm_apply i
        have hσj_ne : σ j ≠ u₀ := by rw [hσj]; intro h; exact hne' (hsi.trans h.symm)
        have hj_eq : σ j = j := hall j hσj_ne
        have hi_eq_j : i = j := by rw [← hσj, hj_eq]
        have hσi_eq : σ i = i := by
          calc σ i = σ j := congrArg σ hi_eq_j
            _ = i := hσj
        exact hne' hσi_eq
      · exact hall i hsi
    rcases hex with ⟨i, hsi_ne, hsi_ne_i⟩
    have hMi : M (σ i) i = 0 := by
      simp [M, Matrix.updateRow_ne hsi_ne, hsi_ne_i]
    have hprod0 : ∏ j : Fin r, M (σ j) j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hMi
    rw [hprod0, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **정리 48.1 (`min_cong_sublattice_saturated` — 최소 합동 부분격자의 일반 $\ell$-포화성)**:
합동격자 `L := congLattice p k₀ q hcop` 안에서 `weightedCovolSq w A_star = C_star`를 최소화하는
부분격자 `A_star`는 임의의 정수 `ℓ ≥ 2`에 대해 `L` 내부에서 완전 포화되어 있다:
`v ∈ L`이고 `ℓ • v ∈ ℤ-rowspan(A_star)`이면 `v ∈ ℤ-rowspan(A_star)`! -/
theorem min_cong_sublattice_saturated {n r_star p k₀ : ℕ}
    (hr1 : 1 ≤ r_star) (hrn : r_star ≤ n)
    {q w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (hcop : ∀ i, (q i).Coprime (p ^ k₀))
    {b : Fin n → ℤ}
    {A_star : Matrix (Fin r_star) (Fin n) ℤ} {C_star : ℕ}
    (hA_ind : LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)))
    (hA_mem : ∀ u : Fin r_star, A_star u ∈ congLattice p k₀ q hcop)
    (hb_span : ∃ c : Fin r_star → ℚ, (fun i => (b i : ℚ)) = ∑ u : Fin r_star, c u • (fun i => (A_star u i : ℚ)))
    (hC_eq : weightedCovolSq w A_star = C_star)
    (hC1 : 1 ≤ C_star)
    (hmin : ∀ (r' : ℕ) (A' : Matrix (Fin r') (Fin n) ℤ),
      r_star ≤ r' → r' ≤ n →
      LinearIndependent ℚ (fun j : Fin r' => fun i : Fin n => (A' j i : ℚ)) →
      (∀ j : Fin r', A' j ∈ congLattice p k₀ q hcop) →
      (∃ c : Fin r' → ℚ, (fun i => (b i : ℚ)) = ∑ j : Fin r', c j • (fun i => (A' j i : ℚ))) →
      C_star ≤ weightedCovolSq w A')
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {v : Fin n → ℤ} (hv_mem : v ∈ congLattice p k₀ q hcop)
    (hv_span : ∃ c : Fin r_star → ℤ, ((ℓ : ℤ) • v) = c ᵥ* A_star) :
    ∃ c' : Fin r_star → ℤ, v = c' ᵥ* A_star := by
  classical
  rcases hv_span with ⟨c, hc⟩
  let q_vec : Fin r_star → ℤ := fun u => c u / (ℓ : ℤ)
  let r_vec : Fin r_star → ℤ := fun u => c u % (ℓ : ℤ)
  have hℓ_pos_z : (0 : ℤ) < (ℓ : ℤ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hcr : ∀ u, c u = (ℓ : ℤ) * q_vec u + r_vec u := fun u => by
    dsimp only [q_vec, r_vec]
    have := Int.emod_add_mul_ediv (c u) (ℓ : ℤ)
    linarith only [this]
  have hr_bd : ∀ u, 0 ≤ r_vec u ∧ r_vec u < (ℓ : ℤ) := fun u => by
    dsimp only [r_vec]
    exact ⟨Int.emod_nonneg _ hℓ_pos_z.ne', Int.emod_lt_of_pos _ hℓ_pos_z⟩
  by_cases hr0 : ∀ u : Fin r_star, r_vec u = 0
  · refine ⟨q_vec, ?_⟩
    funext i
    have hi := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct] at hi ⊢
    have hsum : ∑ u : Fin r_star, c u * A_star u i = (ℓ : ℤ) * ∑ u : Fin r_star, q_vec u * A_star u i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hcr u, hr0 u, add_zero]; ring
    rw [hsum] at hi
    exact mul_left_cancel₀ hℓ_pos_z.ne' hi
  · exfalso
    push Not at hr0
    rcases hr0 with ⟨u₀, hu₀_ne⟩
    have hu₀_pos : (1 : ℤ) ≤ r_vec u₀ := by have := (hr_bd u₀).1; omega
    have hu₀_lt : r_vec u₀ < (ℓ : ℤ) := (hr_bd u₀).2
    let v' : Fin n → ℤ := fun i => v i - (q_vec ᵥ* A_star) i
    have hv'_mem : v' ∈ congLattice p k₀ q hcop := by
      have hqA_mem : (q_vec ᵥ* A_star) ∈ congLattice p k₀ q hcop := by
        have hvec : q_vec ᵥ* A_star = ∑ u : Fin r_star, q_vec u • A_star u := by
          ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
        rw [hvec]
        exact (congLattice p k₀ q hcop).sum_mem fun u _ =>
          (congLattice p k₀ q hcop).smul_mem (q_vec u) (hA_mem u)
      have hsub : v' = v - (q_vec ᵥ* A_star) := rfl
      rw [hsub]
      exact (congLattice p k₀ q hcop).sub_mem hv_mem hqA_mem
    have hv'_ℓ : ∀ i : Fin n, (ℓ : ℤ) * v' i = (r_vec ᵥ* A_star) i := fun i => by
      have hi := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, v'] at hi ⊢
      have hsum : ∑ u : Fin r_star, c u * A_star u i =
          (ℓ : ℤ) * (∑ u : Fin r_star, q_vec u * A_star u i) + ∑ u : Fin r_star, r_vec u * A_star u i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hcr u]; ring
      linarith only [hi, hsum]
    let A' : Matrix (Fin r_star) (Fin n) ℤ := A_star.updateRow u₀ v'
    let M : Matrix (Fin r_star) (Fin r_star) ℚ :=
      (1 : Matrix (Fin r_star) (Fin r_star) ℚ).updateRow u₀ (fun u => (r_vec u : ℚ) / (ℓ : ℚ))
    have hℓ_q_pos : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hM_det : M.det = (r_vec u₀ : ℚ) / (ℓ : ℚ) := det_updateRow_one_padic u₀ _
    have hM_det_ne : M.det ≠ 0 := by
      rw [hM_det]
      exact div_ne_zero (Int.cast_ne_zero.mpr (by omega)) hℓ_q_pos.ne'
    have hA'_eq : A'.map (Int.cast : ℤ → ℚ) = M * A_star.map (Int.cast : ℤ → ℚ) := by
      ext u i
      simp only [Matrix.map_apply, Matrix.mul_apply, A', M]
      by_cases hu : u = u₀
      · subst hu
        simp only [Matrix.updateRow_self]
        have hℓv : (ℓ : ℚ) * (v' i : ℚ) = ∑ k : Fin r_star, (r_vec k : ℚ) * (A_star k i : ℚ) := by
          have := congrArg (Int.cast : ℤ → ℚ) (hv'_ℓ i)
          simpa [Matrix.vecMul, dotProduct] using this
        have hsum_div : ∑ k : Fin r_star, ((r_vec k : ℚ) / (ℓ : ℚ)) * (A_star k i : ℚ) =
            (∑ k : Fin r_star, (r_vec k : ℚ) * (A_star k i : ℚ)) / (ℓ : ℚ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_div, ← hℓv, mul_div_cancel_left₀ _ hℓ_q_pos.ne']
      · simp only [Matrix.updateRow_ne hu, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_ne
    let Minv : Matrix (Fin r_star) (Fin r_star) ℚ := M⁻¹
    have hMinv_mul : Minv * M = 1 := Matrix.nonsing_inv_mul M hM_unit
    have hmul_Minv : M * Minv = 1 := Matrix.mul_nonsing_inv M hM_unit
    have hA'_ind : LinearIndependent ℚ (fun a : Fin r_star => fun i : Fin n => (A' a i : ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg_mat : g ᵥ* (A'.map (Int.cast : ℤ → ℚ)) = 0 := by
        ext i
        have hi := congrFun hg i
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
      rw [hA'_eq, ← Matrix.vecMul_vecMul] at hg_mat
      have hgm0 : g ᵥ* M = 0 := by
        have hlin := Fintype.linearIndependent_iff.mp hA_ind (g ᵥ* M)
        refine funext fun u => hlin ?_ u
        funext i
        have hi := congrFun hg_mat i
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
      have hg0 : g = 0 := by
        calc g = g ᵥ* 1 := (Matrix.vecMul_one g).symm
          _ = g ᵥ* (M * Minv) := by rw [hmul_Minv]
          _ = (g ᵥ* M) ᵥ* Minv := (Matrix.vecMul_vecMul g M Minv).symm
          _ = 0 ᵥ* Minv := by rw [hgm0]
          _ = 0 := Matrix.zero_vecMul Minv
      intro a; exact congrFun hg0 a
    have hA'_mem : ∀ j : Fin r_star, A' j ∈ congLattice p k₀ q hcop := fun j => by
      dsimp only [A']
      by_cases hj : j = u₀
      · subst hj; simpa only [Matrix.updateRow_self] using hv'_mem
      · simpa only [Matrix.updateRow_ne hj] using hA_mem j
    have hb_A' : ∃ c' : Fin r_star → ℚ,
        (fun i => (b i : ℚ)) = ∑ j : Fin r_star, c' j • (fun i => (A' j i : ℚ)) := by
      rcases hb_span with ⟨cb, hcb⟩
      refine ⟨cb ᵥ* Minv, ?_⟩
      funext i
      have hbi : (b i : ℚ) = (cb ᵥ* A_star.map (Int.cast : ℤ → ℚ)) i := by
        have hi := congrFun hcb i
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
      have hrew : (cb ᵥ* Minv) ᵥ* A'.map (Int.cast : ℤ → ℚ) = cb ᵥ* A_star.map (Int.cast : ℤ → ℚ) := by
        rw [hA'_eq, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hMinv_mul, Matrix.one_mul]
      rw [hbi, ← hrew]
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    let W_mat : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun i => ((w i : ℚ) ^ 2))
    have hgram_eq : ∀ (B : Matrix (Fin r_star) (Fin n) ℤ),
        (weightedGram w B).map (Int.cast : ℤ → ℚ) =
          B.map (Int.cast : ℤ → ℚ) * W_mat * (B.map (Int.cast : ℤ → ℚ))ᵀ := fun B => by
      ext u₁ u₂
      simp only [weightedGram, weightedMat, Matrix.of_apply, Matrix.map_apply, Matrix.mul_apply,
        Matrix.transpose_apply, W_mat, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hgram_rel : (weightedGram w A').map (Int.cast : ℤ → ℚ) =
        M * ((weightedGram w A_star).map (Int.cast : ℤ → ℚ)) * Mᵀ := by
      rw [hgram_eq A', hgram_eq A_star, hA'_eq, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have hdet_rel : ((weightedGram w A').det : ℚ) = M.det ^ 2 * ((weightedGram w A_star).det : ℚ) := by
      have h1 := congrArg Matrix.det hgram_rel
      have hmap_det : ∀ B : Matrix (Fin r_star) (Fin r_star) ℤ,
          (B.map (Int.cast : ℤ → ℚ)).det = (B.det : ℚ) := fun B =>
        (RingHom.map_det (Int.castRingHom ℚ) B).symm
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmap_det, hmap_det] at h1
      linarith only [h1]
    have hdet_pos_star : 0 < (weightedGram w A_star).det := by
      have hpos := (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA_ind)).det_pos
      have hcast : ((weightedGram w A_star).det : ℝ) =
          (weightedMatReal w A_star * (weightedMatReal w A_star)ᵀ).det := by
        rw [← weightedGram_map_real w A_star]
        exact RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A_star)
      exact_mod_cast (hcast.symm ▸ hpos)
    have hdet_pos_A' : 0 < (weightedGram w A').det := by
      have hpos := (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA'_ind)).det_pos
      have hcast : ((weightedGram w A').det : ℝ) =
          (weightedMatReal w A' * (weightedMatReal w A')ᵀ).det := by
        rw [← weightedGram_map_real w A']
        exact RingHom.map_det (Int.castRingHom ℝ) (weightedGram w A')
      exact_mod_cast (hcast.symm ▸ hpos)
    have hC_ge : C_star ≤ weightedCovolSq w A' := hmin r_star A' le_rfl hrn hA'_ind hA'_mem hb_A'
    have hC_star_eq : (C_star : ℚ) = ((weightedGram w A_star).det : ℚ) := by
      rw [← hC_eq]; dsimp only [weightedCovolSq]
      have h := congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg hdet_pos_star.le)
      simpa only [Int.cast_natCast] using h
    have hC'_eq : (weightedCovolSq w A' : ℚ) = ((weightedGram w A').det : ℚ) := by
      dsimp only [weightedCovolSq]
      have h := congrArg (Int.cast : ℤ → ℚ) (Int.natAbs_of_nonneg hdet_pos_A'.le)
      simpa only [Int.cast_natCast] using h
    have hM2_lt1 : M.det ^ 2 < 1 := by
      rw [hM_det, div_pow, div_lt_one (pow_pos hℓ_q_pos 2)]
      have h1 : (0 : ℚ) < (r_vec u₀ : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < r_vec u₀)
      have h2 : (r_vec u₀ : ℚ) < (ℓ : ℚ) := by exact_mod_cast hu₀_lt
      nlinarith only [h1, h2]
    have hC_q_ge : (C_star : ℚ) ≤ (weightedCovolSq w A' : ℚ) := by exact_mod_cast hC_ge
    have hC_q_pos : (0 : ℚ) < (C_star : ℚ) := by exact_mod_cast hC1
    rw [hC'_eq, hdet_rel, ← hC_star_eq] at hC_q_ge
    nlinarith only [hM2_lt1, hC_q_ge, hC_q_pos]

/-- **따름정리 48.2 (`min_cong_sublattice_rat_span_mem`)**:
`v ∈ congLattice p k₀ q hcop`이고 `v ∈ ℚ-rowspan(A_star)`이면 `v ∈ ℤ-rowspan(A_star)`! -/
theorem min_cong_sublattice_rat_span_mem {n r_star p k₀ : ℕ}
    (hr1 : 1 ≤ r_star) (hrn : r_star ≤ n)
    {q w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (hcop : ∀ i, (q i).Coprime (p ^ k₀))
    {b : Fin n → ℤ}
    {A_star : Matrix (Fin r_star) (Fin n) ℤ} {C_star : ℕ}
    (hA_ind : LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)))
    (hA_mem : ∀ u : Fin r_star, A_star u ∈ congLattice p k₀ q hcop)
    (hb_span : ∃ c : Fin r_star → ℚ, (fun i => (b i : ℚ)) = ∑ u : Fin r_star, c u • (fun i => (A_star u i : ℚ)))
    (hC_eq : weightedCovolSq w A_star = C_star)
    (hC1 : 1 ≤ C_star)
    (hmin : ∀ (r' : ℕ) (A' : Matrix (Fin r') (Fin n) ℤ),
      r_star ≤ r' → r' ≤ n →
      LinearIndependent ℚ (fun j : Fin r' => fun i : Fin n => (A' j i : ℚ)) →
      (∀ j : Fin r', A' j ∈ congLattice p k₀ q hcop) →
      (∃ c : Fin r' → ℚ, (fun i => (b i : ℚ)) = ∑ j : Fin r', c j • (fun i => (A' j i : ℚ))) →
      C_star ≤ weightedCovolSq w A')
    {v : Fin n → ℤ} (hv_mem : v ∈ congLattice p k₀ q hcop)
    (hv_rat : ∃ c_q : Fin r_star → ℚ, ∀ i : Fin n, (v i : ℚ) = ∑ u : Fin r_star, c_q u * (A_star u i : ℚ)) :
    ∃ c' : Fin r_star → ℤ, v = c' ᵥ* A_star := by
  rcases hv_rat with ⟨c_q, hc_q⟩
  let D : ℕ := 2 * ∏ u : Fin r_star, (c_q u).den
  have hD_ge2 : 2 ≤ D := by
    have hprod_pos : 1 ≤ ∏ u : Fin r_star, (c_q u).den :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun u _ => (c_q u).den_nz)
    dsimp only [D]; omega
  let c_int : Fin r_star → ℤ := fun u =>
    (c_q u).num * ((2 * ∏ u' ∈ Finset.univ.erase u, (c_q u').den : ℕ) : ℤ)
  have hc_int_cast : ∀ u : Fin r_star, (c_int u : ℚ) = (D : ℚ) * c_q u := fun u => by
    dsimp only [c_int, D]
    have hprod_split : ∏ u' : Fin r_star, (c_q u').den =
        (c_q u).den * ∏ u' ∈ Finset.univ.erase u, (c_q u').den :=
      (Finset.mul_prod_erase Finset.univ (fun u' => (c_q u').den) (Finset.mem_univ u)).symm
    rw [hprod_split]
    have hden_ne : ((c_q u).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c_q u).den_nz
    conv_rhs => arg 2; rw [← Rat.num_div_den (c_q u)]
    push_cast; field_simp [hden_ne]
  have hv_D : ((D : ℤ) • v) = c_int ᵥ* A_star := by
    funext i
    apply Int.cast_injective (α := ℚ)
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Matrix.vecMul, dotProduct,
      Int.cast_sum]
    rw [hc_q i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hc_int_cast u]; ring
  exact min_cong_sublattice_saturated hr1 hrn hw hcop hA_ind hA_mem hb_span hC_eq hC1 hmin
    hD_ge2 hv_mem ⟨c_int, hv_D⟩

/-- 보조: `p = 2`에서 `(3 : ℤ) • v ∈ congLattice 2 k₀ q hcop`이면 `v ∈ congLattice 2 k₀ q hcop`! -/
lemma mem_congLattice_of_three_smul_p2 {n k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {q : Fin n → ℕ} (hq : ∀ i, ¬ 2 ∣ q i)
    (hcop : ∀ i, (q i).Coprime (2 ^ k₀))
    {v : Fin n → ℤ} (h3v : ((3 : ℤ) • v) ∈ congLattice 2 k₀ q hcop) :
    v ∈ congLattice 2 k₀ q hcop := by
  have hpow3 := pow_sub_pow_dvd_of_mem_congLattice h3v
  let X : ℤ := ∏ i : Fin n, (q i : ℤ) ^ (v i).toNat
  let Y : ℤ := ∏ i : Fin n, (q i : ℤ) ^ (-v i).toNat
  have hX_ndvd : ¬ (2 : ℤ) ∣ X := by
    have hnat : ¬ 2 ∣ ∏ i : Fin n, q i ^ (v i).toNat :=
      Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
        (Nat.prime_two.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
    intro hd; exact hnat (Int.ofNat_dvd.mp (by simpa [X] using hd))
  have hY_ndvd : ¬ (2 : ℤ) ∣ Y := by
    have hnat : ¬ 2 ∣ ∏ i : Fin n, q i ^ (-v i).toNat :=
      Nat.prime_two.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
        (Nat.prime_two.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
    intro hd; exact hnat (Int.ofNat_dvd.mp (by simpa [Y] using hd))
  have hX3 : (∏ i : Fin n, (q i : ℤ) ^ (((3 : ℤ) • v) i).toNat) = X ^ 3 := by
    dsimp only [X]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]; congr 1
    simp only [Pi.smul_apply, smul_eq_mul]; omega
  have hY3 : (∏ i : Fin n, (q i : ℤ) ^ (-((3 : ℤ) • v) i).toNat) = Y ^ 3 := by
    dsimp only [Y]; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]; congr 1
    simp only [Pi.smul_apply, smul_eq_mul]; omega
  rw [hX3, hY3] at hpow3
  have hXY_dvd : ((2 : ℤ) ^ k₀) ∣ (X - Y) :=
    int_dvd_sub_of_pow_coprime_dvd Nat.prime_two Nat.prime_three (by norm_num) (by norm_num) hk₀
      hX_ndvd hY_ndvd hpow3
  convert mem_congLattice_of_dvd hcop (by simpa [X, Y] using hXY_dvd) using 1
  funext i; omega

/-- 보조: 홀수 소수 `p ≠ 2`, `k₀ ≥ 1`에 대해 `(∏ q_i^{2 v_i}) ≡ 1 (mod p^{k₀})`이면
부호 `σ ∈ {1, -1}`이 존재하여 `ValGe p k₀ ((σ : ℚ) * ∏ q_i^{v_i} - 1)`! -/
lemma exists_sign_valGe_of_two_smul_mem {n p k₀ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk₀ : 1 ≤ k₀)
    {q : Fin n → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ k₀))
    {v : Fin n → ℤ} (h2v : ((2 : ℤ) • v) ∈ congLattice p k₀ q hcop) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ValGe p (k₀ : ℤ) ((σ : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (v i)) - 1) := by
  have hp : p.Prime := Fact.out
  have hpow2 := pow_sub_pow_dvd_of_mem_congLattice h2v
  let X : ℕ := ∏ i : Fin n, q i ^ (v i).toNat
  let Y : ℕ := ∏ i : Fin n, q i ^ (-v i).toNat
  have hX_ndvd : ¬ p ∣ X := hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
    (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hY_ndvd : ¬ p ∣ Y := hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
    (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hX2 : (∏ i : Fin n, (q i : ℤ) ^ (((2 : ℤ) • v) i).toNat) = (X : ℤ) ^ 2 := by
    dsimp only [X]; push_cast; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; omega
  have hY2 : (∏ i : Fin n, (q i : ℤ) ^ (-((2 : ℤ) • v) i).toNat) = (Y : ℤ) ^ 2 := by
    dsimp only [Y]; push_cast; rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; omega
  rw [hX2, hY2] at hpow2
  have hfac : (X : ℤ) ^ 2 - (Y : ℤ) ^ 2 = ((X : ℤ) - (Y : ℤ)) * ((X : ℤ) + (Y : ℤ)) := by ring
  rw [hfac] at hpow2
  have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ (v i)) = (X : ℚ) / (Y : ℚ) := by
    have hsplit : ∀ i : Fin n, (q i : ℚ) ^ (v i) = (q i : ℚ) ^ (v i).toNat / (q i : ℚ) ^ (-v i).toNat := fun i => by
      have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hq i (h0 ▸ dvd_zero p)
      have hv_eq : v i = ((v i).toNat : ℤ) - ((-v i).toNat : ℤ) := by omega
      conv_lhs => rw [hv_eq]
      rw [zpow_sub₀ hqi_ne, zpow_natCast, zpow_natCast]
    simp_rw [hsplit, Finset.prod_div_distrib]; simp [X, Y]
  have hY_ne : (Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hY_ndvd (h0 ▸ dvd_zero p)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hplus : (p : ℤ) ∣ ((X : ℤ) + (Y : ℤ))
  · -- Then `p ∤ (X - Y)` since `2 X = (X + Y) + (X - Y)` and `p ∤ 2 X`!
    have hminus_ndvd : ¬ (p : ℤ) ∣ ((X : ℤ) - (Y : ℤ)) := fun hmin => by
      have h2X : (p : ℤ) ∣ (2 * (X : ℤ)) := by
        have : 2 * (X : ℤ) = ((X : ℤ) + (Y : ℤ)) + ((X : ℤ) - (Y : ℤ)) := by ring
        rw [this]; exact dvd_add hplus hmin
      have h2_ndvd : ¬ (p : ℤ) ∣ 2 := fun h2 =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.ofNat_dvd.mp h2))
      exact (hp_int.dvd_or_dvd h2X).elim h2_ndvd fun hX => hX_ndvd (Int.ofNat_dvd.mp hX)
    have hcop_m : IsCoprime ((p : ℤ) ^ k₀) ((X : ℤ) - (Y : ℤ)) :=
      (hp_int.coprime_iff_not_dvd.mpr hminus_ndvd).pow_left
    have hdvd_p : ((p : ℤ) ^ k₀) ∣ ((X : ℤ) + (Y : ℤ)) := hcop_m.dvd_of_dvd_mul_left hpow2
    refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hprod_eq]
    have hrew : ((-1 : ℤ) : ℚ) * ((X : ℚ) / (Y : ℚ)) - 1 =
        (-(((X : ℤ) + (Y : ℤ) : ℤ) : ℚ)) / (Y : ℚ) := by push_cast; field_simp [hY_ne]; ring
    rw [hrew]
    exact valGe_div_nat_of_not_dvd (valGe_neg (valGe_int_of_dvd hdvd_p)) hY_ndvd
  · have hcop_p : IsCoprime ((p : ℤ) ^ k₀) ((X : ℤ) + (Y : ℤ)) :=
      (hp_int.coprime_iff_not_dvd.mpr hplus).pow_left
    have hdvd_m : ((p : ℤ) ^ k₀) ∣ ((X : ℤ) - (Y : ℤ)) := hcop_p.dvd_of_dvd_mul_right hpow2
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [hprod_eq]
    have hrew : ((1 : ℤ) : ℚ) * ((X : ℚ) / (Y : ℚ)) - 1 =
        ((((X : ℤ) - (Y : ℤ) : ℤ) : ℚ)) / (Y : ℚ) := by push_cast; field_simp [hY_ne]
    rw [hrew]
    exact valGe_div_nat_of_not_dvd (valGe_int_of_dvd hdvd_m) hY_ndvd

/-- **정리 48.3 (`exists_primitive_minor_coords_linear`)**:
`exists_primitive_minor_coords`의 선형성(`etaLat (x+y)`, `etaLat (m•x)`)과
**전체 `ℚ`-선형생성공간** (`∃ c : Fin r_star → ℚ`) 위의 `tildeAlpha` 근사를 동시에 추출! -/
theorem exists_primitive_minor_coords_linear {n r_star p S_log B : ℕ} [Fact p.Prime]
    (hr2 : 2 ≤ r_star) (hrn : r_star ≤ n) (hB1 : 1 ≤ B)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    {q w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (hq : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hA_ind : LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)))
    (hA_mem : ∀ u : Fin r_star, A_star u ∈ congLattice p (congDepth n p) q hcop)
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) (hb_B : ∀ i, (b i).natAbs ≤ B)
    (hb_span : ∃ c : Fin r_star → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ))
    {V_lin : ℤ}
    (hV_lin : ValGe p V_lin (∑ i : Fin n, (b i : ℚ) * congLog p S_log (q i))) :
    ∃ (g₀ : ℕ) (etaLat : (Fin n → ℤ) → Fin (r_star - 1) → ℤ)
      (tildeAlpha : (Fin n → ℤ) → ℚ) (β : Fin (r_star - 1) → ℚ),
      1 ≤ g₀ ∧ g₀ ≤ B ∧
      (∀ x y : Fin n → ℤ, ∀ j, etaLat (x + y) j = etaLat x j + etaLat y j) ∧
      (∀ (m : ℤ) (x : Fin n → ℤ), ∀ j, etaLat (m • x) j = m * etaLat x j) ∧
      (∀ lam : Fin n → ℤ, tildeAlpha lam = ∑ j : Fin (r_star - 1), β j * (etaLat lam j : ℚ)) ∧
      (∀ lam : Fin n → ℤ, (∃ c : Fin r_star → ℚ, ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ)) →
        ValGe p (V_lin - (multiplicity p g₀ : ℤ))
          (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i))) ∧
      (∀ (lam : Fin n → ℤ) (R_int : ℕ), (∀ i, (lam i).natAbs ≤ R_int) →
        ∀ j : Fin (r_star - 1), |etaLat lam j| ≤ (2 * B * R_int : ℤ)) ∧
      (∀ v : Fin n → ℂ, (∑ i : Fin n, (b i : ℂ) * v i = 0) →
        ∃ α_v : Fin (r_star - 1) → ℂ, ∀ lam : Fin n → ℤ,
          (∃ c : Fin r_star → ℚ, ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ)) →
          ∑ i : Fin n, (lam i : ℂ) * v i = ∑ j : Fin (r_star - 1), α_v j * (etaLat lam j : ℂ)) := by
  classical
  have hp : p.Prime := Fact.out
  let Aw : Matrix (Fin r_star) (Fin n) ℝ := weightedMatReal w A_star
  obtain ⟨f₀, _, hf_cb⟩ := exists_max_minor_sq_ge hrn Aw
  let A₀ : Matrix (Fin r_star) (Fin r_star) ℤ := A_star.submatrix id f₀
  have hAw_pos : 0 < (Aw * Awᵀ).det :=
    (weightedGram_real_posDef hw (linearIndependent_real_of_rat hA_ind)).det_pos
  have hAw_sub_det : (Aw.submatrix id f₀).det = (A₀.det : ℝ) * ∏ a : Fin r_star, (w (f₀ a) : ℝ) := by
    have hfac : Aw.submatrix id f₀ =
        (A₀.map (Int.cast : ℤ → ℝ)) * Matrix.diagonal (fun a : Fin r_star => (w (f₀ a) : ℝ)) := by
      ext a c; simp [Aw, A₀, weightedMatReal, Matrix.mul_diagonal]; ring
    have hdet_map : (A₀.map (Int.cast : ℤ → ℝ)).det = (A₀.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) A₀).symm
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal, hdet_map]
  let D₀ : ℤ := A₀.det
  have hD₀_ne : D₀ ≠ 0 := by
    intro h0
    have : (Aw.submatrix id f₀).det = 0 := by rw [hAw_sub_det, show A₀.det = 0 from h0, Int.cast_zero, zero_mul]
    rw [this, zero_pow two_ne_zero, mul_zero] at hf_cb
    linarith only [hAw_pos, hf_cb]
  let b₀ : Fin r_star → ℤ := fun a => b (f₀ a)
  obtain ⟨qb, hqb⟩ := hb_span
  have hb₀_ne : ∃ a : Fin r_star, b₀ a ≠ 0 := by
    by_contra hall; push Not at hall
    let A₀q : Matrix (Fin r_star) (Fin r_star) ℚ := A₀.map (Int.cast : ℤ → ℚ)
    have hA₀q_det : IsUnit A₀q.det := by
      have hdet_q : A₀q.det = (A₀.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) A₀).symm
      rw [isUnit_iff_ne_zero, hdet_q]; exact Int.cast_ne_zero.mpr hD₀_ne
    have hmul0 : qb ᵥ* A₀q = 0 := by
      ext a
      have hba : (b (f₀ a) : ℚ) = 0 := by exact_mod_cast hall a
      have hqb_a := hqb (f₀ a); rw [hba] at hqb_a
      simpa [A₀q, A₀, Matrix.vecMul, dotProduct] using hqb_a.symm
    have hqb0 : qb = 0 := by
      have h1 := congrArg (fun v => v ᵥ* A₀q⁻¹) hmul0
      rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A₀q hA₀q_det, Matrix.vecMul_one] at h1
      exact h1
    apply hb_ne; funext i; have hi := hqb i; simp [hqb0] at hi; exact Int.cast_eq_zero.mp hi
  let g₀ : ℕ := Finset.univ.gcd (fun a : Fin r_star => (b₀ a).natAbs)
  obtain ⟨a_nz, ha_nz⟩ := hb₀_ne
  have hg₀_pos : 1 ≤ g₀ := by
    have hne0 : g₀ ≠ 0 := fun h0 => by
      have hd : g₀ ∣ (b₀ a_nz).natAbs := Finset.gcd_dvd (Finset.mem_univ a_nz)
      rw [h0, zero_dvd_iff] at hd; exact ha_nz (Int.natAbs_eq_zero.mp hd)
    omega
  have hg₀_le_B : g₀ ≤ B :=
    le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr ha_nz) (Finset.gcd_dvd (Finset.mem_univ a_nz))) (hb_B (f₀ a_nz))
  have hg₀_dvd : ∀ a : Fin r_star, (g₀ : ℤ) ∣ b₀ a := fun a =>
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ a))
  let btilde : Fin r_star → ℤ := fun a => b₀ a / (g₀ : ℤ)
  have hbtilde_mul : ∀ a : Fin r_star, (g₀ : ℤ) * btilde a = b₀ a := fun a => Int.mul_ediv_cancel' (hg₀_dvd a)
  have hbtilde_le_B : ∀ a : Fin r_star, |btilde a| ≤ (B : ℤ) := fun a => by
    have h1 : (g₀ : ℤ) * |btilde a| = |b₀ a| := by
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℤ) g₀), ← abs_mul, hbtilde_mul a]
    have h2 : |btilde a| ≤ (g₀ : ℤ) * |btilde a| := by
      have : (1 : ℤ) ≤ (g₀ : ℤ) := by exact_mod_cast hg₀_pos
      nlinarith only [this, abs_nonneg (btilde a)]
    have h3 : |b₀ a| ≤ (B : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb_B (f₀ a)
    linarith only [h1, h2, h3]
  have ha₀_ex : ∃ a₀ : Fin r_star, ¬ p ∣ (btilde a₀).natAbs := by
    by_contra hall; push Not at hall
    have hd_all : ∀ a ∈ (Finset.univ : Finset (Fin r_star)), p * g₀ ∣ (b₀ a).natAbs := fun a _ => by
      have hmul_abs : (b₀ a).natAbs = g₀ * (btilde a).natAbs := by
        simpa [Int.natAbs_mul] using (congrArg Int.natAbs (hbtilde_mul a)).symm
      rw [hmul_abs]; obtain ⟨k, hk⟩ := hall a; exact ⟨k, by rw [hk]; ring⟩
    have hle := Nat.le_of_dvd (by omega) (Finset.dvd_gcd hd_all)
    have hp2 := hp.two_le; nlinarith only [hle, hp2, hg₀_pos]
  obtain ⟨a₀, ha₀_ndvd⟩ := ha₀_ex
  have hbtilde_a₀_ne : btilde a₀ ≠ 0 := fun h0 => ha₀_ndvd (by simp [h0])
  let d : ℕ := r_star - 1
  let e_r : Fin r_star ≃ Fin (d + 1) := finCongr (by omega)
  let idx : Fin d → Fin r_star := fun j => e_r.symm ((e_r a₀).succAbove j)
  let etaLat : (Fin n → ℤ) → Fin d → ℤ := fun lam j =>
    btilde a₀ * lam (f₀ (idx j)) - btilde (idx j) * lam (f₀ a₀)
  have hsum_avoid : ∀ {R : Type} [AddCommMonoid R] (F : Fin r_star → R), F a₀ = 0 →
      ∑ a : Fin r_star, F a = ∑ j : Fin d, F (idx j) := by
    intro R _ F hFa₀
    rw [← Equiv.sum_comp e_r.symm F, Fin.sum_univ_succAbove _ (e_r a₀)]
    simp [idx, hFa₀]
  let B_adj : Matrix (Fin r_star) (Fin r_star) ℤ := A₀.adjugate
  have hA₀_Badj : A₀ * B_adj = D₀ • (1 : Matrix (Fin r_star) (Fin r_star) ℤ) := Matrix.mul_adjugate A₀
  have hadj_id : ∀ {R : Type} [CommRing R] (v : Fin n → R) (x : Fin n → R) (c : Fin r_star → R),
      (∀ i : Fin n, x i = ∑ u : Fin r_star, c u * (A_star u i : R)) →
      ∑ a : Fin r_star, x (f₀ a) * (∑ u : Fin r_star, (B_adj a u : R) * ∑ i : Fin n, (A_star u i : R) * v i) =
      (D₀ : R) * ∑ i : Fin n, x i * v i := by
    intro R _ v x c hx
    let Wv : Fin r_star → R := fun u => ∑ i : Fin n, (A_star u i : R) * v i
    have hRHS : ∑ i : Fin n, x i * v i = ∑ u : Fin r_star, c u * Wv u := by
      simp_rw [hx, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [Wv]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hLHS : ∑ a : Fin r_star, x (f₀ a) * (∑ u : Fin r_star, (B_adj a u : R) * Wv u) =
        ∑ u : Fin r_star, (∑ u' : Fin r_star, c u' * (∑ a : Fin r_star, (A₀ u' a : R) * (B_adj a u : R))) * Wv u := by
      simp_rw [hx (f₀ _), Finset.sum_mul, Finset.mul_sum]
      trans (∑ a : Fin r_star, ∑ u : Fin r_star, ∑ u' : Fin r_star,
          c u' * (A₀ u' a : R) * (B_adj a u : R) * Wv u)
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by simp [A₀]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    have hAB_entry : ∀ u' u : Fin r_star,
        ∑ a : Fin r_star, (A₀ u' a : R) * (B_adj a u : R) = if u' = u then (D₀ : R) else 0 := fun u' u => by
      have h1 := congrFun (congrFun hA₀_Badj u') u
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
      simpa only [Int.cast_sum, Int.cast_mul, mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_zero] using
        congrArg (Int.cast : ℤ → R) h1
    rw [hRHS, hLHS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [hAB_entry, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_pos trivial]; ring
  let L : Fin n → ℚ := fun i => congLog p S_log (q i)
  let L_star : Fin r_star → ℚ := fun a =>
    ∑ u : Fin r_star, (B_adj a u : ℚ) * ∑ i : Fin n, (A_star u i : ℚ) * L i
  let β : Fin d → ℚ := fun j => L_star (idx j) / ((D₀ : ℚ) * (btilde a₀ : ℚ))
  let tildeAlpha : (Fin n → ℤ) → ℚ := fun lam => ∑ j : Fin d, β j * (etaLat lam j : ℚ)
  have hD₀q_ne : (D₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD₀_ne
  have hbtilde_q_ne : (btilde a₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbtilde_a₀_ne
  have hg₀_q_ne : (g₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htilde_sub_eq : ∀ (lam : Fin n → ℤ),
      (∃ c : Fin r_star → ℚ, ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ)) →
      tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * L i =
        -((lam (f₀ a₀) : ℚ) / ((g₀ : ℚ) * (btilde a₀ : ℚ))) * (∑ i : Fin n, (b i : ℚ) * L i) := by
    rintro lam ⟨c, hc⟩
    have hlam_id := hadj_id L (fun i => (lam i : ℚ)) c hc
    have hb_id := hadj_id L (fun i => (b i : ℚ)) qb hqb
    have hbtilde_id : ∑ a : Fin r_star, (btilde a : ℚ) * L_star a =
        ((D₀ : ℚ) / (g₀ : ℚ)) * ∑ i : Fin n, (b i : ℚ) * L i := by
      have h1 : (g₀ : ℚ) * ∑ a : Fin r_star, (btilde a : ℚ) * L_star a =
          (D₀ : ℚ) * ∑ i : Fin n, (b i : ℚ) * L i := by
        rw [Finset.mul_sum]
        calc ∑ a : Fin r_star, (g₀ : ℚ) * ((btilde a : ℚ) * L_star a)
            = ∑ a : Fin r_star, (b (f₀ a) : ℚ) * L_star a :=
              Finset.sum_congr rfl fun a _ => by
                have h := congrArg (Int.cast : ℤ → ℚ) (hbtilde_mul a)
                push_cast at h; dsimp only [b₀] at h; rw [← mul_assoc, h]
          _ = (D₀ : ℚ) * ∑ i : Fin n, (b i : ℚ) * L i := hb_id
      field_simp [hg₀_q_ne]; linarith only [h1]
    have hcomb : ∑ j : Fin d, (etaLat lam j : ℚ) * L_star (idx j) =
        (btilde a₀ : ℚ) * ((D₀ : ℚ) * ∑ i : Fin n, (lam i : ℚ) * L i) -
        (lam (f₀ a₀) : ℚ) * (((D₀ : ℚ) / (g₀ : ℚ)) * ∑ i : Fin n, (b i : ℚ) * L i) := by
      have hvan0 : ((btilde a₀ : ℚ) * (lam (f₀ a₀) : ℚ) - (btilde a₀ : ℚ) * (lam (f₀ a₀) : ℚ)) * L_star a₀ = 0 := by ring
      have hfull := hsum_avoid (fun a : Fin r_star =>
          ((btilde a₀ : ℚ) * (lam (f₀ a) : ℚ) - (btilde a : ℚ) * (lam (f₀ a₀) : ℚ)) * L_star a) hvan0
      have hrew_j : ∀ j : Fin d, (etaLat lam j : ℚ) * L_star (idx j) =
          ((btilde a₀ : ℚ) * (lam (f₀ (idx j)) : ℚ) - (btilde (idx j) : ℚ) * (lam (f₀ a₀) : ℚ)) * L_star (idx j) := fun j => by
        dsimp only [etaLat]; push_cast; ring
      rw [Finset.sum_congr rfl fun j _ => hrew_j j, ← hfull]
      simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]
      have hA : ∑ a : Fin r_star, (btilde a₀ : ℚ) * (lam (f₀ a) : ℚ) * L_star a =
          (btilde a₀ : ℚ) * ∑ a : Fin r_star, (lam (f₀ a) : ℚ) * L_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hB : ∑ a : Fin r_star, (btilde a : ℚ) * (lam (f₀ a₀) : ℚ) * L_star a =
          (lam (f₀ a₀) : ℚ) * ∑ a : Fin r_star, (btilde a : ℚ) * L_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hA, hB, hlam_id, hbtilde_id]
    have htilde_eq : tildeAlpha lam =
        (∑ j : Fin d, (etaLat lam j : ℚ) * L_star (idx j)) / ((D₀ : ℚ) * (btilde a₀ : ℚ)) := by
      dsimp only [tildeAlpha, β]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [htilde_eq, hcomb]; field_simp [hD₀q_ne, hbtilde_q_ne, hg₀_q_ne]; ring
  refine ⟨g₀, etaLat, tildeAlpha, β, hg₀_pos, hg₀_le_B,
    fun x y j => by dsimp only [etaLat]; simp only [Pi.add_apply]; ring,
    fun m x j => by dsimp only [etaLat]; simp only [Pi.smul_apply, smul_eq_mul]; ring,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro lam hspan
    rw [htilde_sub_eq lam hspan]
    have hrew : -((lam (f₀ a₀) : ℚ) / ((g₀ : ℚ) * (btilde a₀ : ℚ))) * (∑ i : Fin n, (b i : ℚ) * L i) =
        (-(lam (f₀ a₀) : ℚ)) * (((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / (btilde a₀ : ℚ)) := by ring
    rw [hrew]
    have hdiv_g : ValGe p (V_lin - (multiplicity p g₀ : ℤ)) ((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) :=
      valGe_div_nat (p := p) (by omega) hV_lin
    have hdiv_b : ValGe p (V_lin - (multiplicity p g₀ : ℤ))
        (((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / (btilde a₀ : ℚ)) := by
      have hba : (btilde a₀ : ℚ) = (if 0 ≤ btilde a₀ then 1 else -1) * ((btilde a₀).natAbs : ℚ) := by
        split_ifs with h0
        · rw [one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
        · have hneg : -((btilde a₀).natAbs : ℤ) = btilde a₀ := by omega
          have hc := congrArg (Int.cast : ℤ → ℚ) hneg
          simp only [Int.cast_neg, Int.cast_natCast] at hc
          linarith only [hc]
      rw [hba]; split_ifs
      · rw [one_mul]; exact valGe_div_nat_of_not_dvd hdiv_g ha₀_ndvd
      · have : ((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / (-1 * ((btilde a₀).natAbs : ℚ)) =
            -(((∑ i : Fin n, (b i : ℚ) * L i) / (g₀ : ℚ)) / ((btilde a₀).natAbs : ℚ)) := by ring
        rw [this]; exact valGe_neg (valGe_div_nat_of_not_dvd hdiv_g ha₀_ndvd)
    simpa only [zero_add] using valGe_mul (valGe_neg (valGe_int_zero (lam (f₀ a₀)))) hdiv_b
  · intro lam R_int hR j
    dsimp only [etaLat]
    have h1 : |btilde a₀ * lam (f₀ (idx j))| ≤ (B * R_int : ℤ) := by
      rw [abs_mul]; exact mul_le_mul (hbtilde_le_B a₀) (by rw [Int.abs_eq_natAbs]; exact_mod_cast hR _)
        (abs_nonneg _) (by positivity)
    have h2 : |btilde (idx j) * lam (f₀ a₀)| ≤ (B * R_int : ℤ) := by
      rw [abs_mul]; exact mul_le_mul (hbtilde_le_B (idx j)) (by rw [Int.abs_eq_natAbs]; exact_mod_cast hR _)
        (abs_nonneg _) (by positivity)
    have htri := abs_sub (btilde a₀ * lam (f₀ (idx j))) (btilde (idx j) * lam (f₀ a₀))
    linarith only [htri, h1, h2]
  · intro v hv
    let V_star : Fin r_star → ℂ := fun a =>
      ∑ u : Fin r_star, (B_adj a u : ℂ) * ∑ i : Fin n, (A_star u i : ℂ) * v i
    let α_v : Fin d → ℂ := fun j => V_star (idx j) / ((D₀ : ℂ) * (btilde a₀ : ℂ))
    have hD₀c_ne : (D₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD₀_ne
    have hbt_c_ne : (btilde a₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hbtilde_a₀_ne
    have hg₀_c_ne : (g₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqb_c : ∀ i : Fin n, (b i : ℂ) = ∑ u : Fin r_star, (qb u : ℂ) * (A_star u i : ℂ) := fun i => by
      simpa only [Rat.cast_intCast, Rat.cast_sum, Rat.cast_mul] using congrArg (Rat.cast : ℚ → ℂ) (hqb i)
    have hb_id_c := hadj_id v (fun i => (b i : ℂ)) (fun u => (qb u : ℂ)) hqb_c
    rw [hv, mul_zero] at hb_id_c
    have hbtilde_id_c : ∑ a : Fin r_star, (btilde a : ℂ) * V_star a = 0 := by
      have h1 : (g₀ : ℂ) * ∑ a : Fin r_star, (btilde a : ℂ) * V_star a = 0 := by
        rw [Finset.mul_sum, ← hb_id_c]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h := congrArg (Int.cast : ℤ → ℂ) (hbtilde_mul a)
        push_cast at h; dsimp only [b₀] at h; rw [← mul_assoc, h]
      exact (mul_eq_zero.mp h1).resolve_left hg₀_c_ne
    refine ⟨α_v, fun lam hspan => ?_⟩
    rcases hspan with ⟨c, hc⟩
    have hc_c : ∀ i : Fin n, (lam i : ℂ) = ∑ u : Fin r_star, (c u : ℂ) * (A_star u i : ℂ) := fun i => by
      simpa only [Rat.cast_intCast, Rat.cast_sum, Rat.cast_mul] using congrArg (Rat.cast : ℚ → ℂ) (hc i)
    have hlam_id_c := hadj_id v (fun i => (lam i : ℂ)) (fun u => (c u : ℂ)) hc_c
    have hvan0 : ((btilde a₀ : ℂ) * (lam (f₀ a₀) : ℂ) - (btilde a₀ : ℂ) * (lam (f₀ a₀) : ℂ)) * V_star a₀ = 0 := by ring
    have hfull := hsum_avoid (fun a : Fin r_star =>
        ((btilde a₀ : ℂ) * (lam (f₀ a) : ℂ) - (btilde a : ℂ) * (lam (f₀ a₀) : ℂ)) * V_star a) hvan0
    have hrew_j : ∀ j : Fin d, (etaLat lam j : ℂ) * V_star (idx j) =
        ((btilde a₀ : ℂ) * (lam (f₀ (idx j)) : ℂ) - (btilde (idx j) : ℂ) * (lam (f₀ a₀) : ℂ)) * V_star (idx j) := fun j => by
      dsimp only [etaLat]; push_cast; ring
    have hcomb : ∑ j : Fin d, (etaLat lam j : ℂ) * V_star (idx j) =
        (btilde a₀ : ℂ) * ((D₀ : ℂ) * ∑ i : Fin n, (lam i : ℂ) * v i) := by
      rw [Finset.sum_congr rfl fun j _ => hrew_j j, ← hfull]
      simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]
      have hA : ∑ a : Fin r_star, (btilde a₀ : ℂ) * (lam (f₀ a) : ℂ) * V_star a =
          (btilde a₀ : ℂ) * ∑ a : Fin r_star, (lam (f₀ a) : ℂ) * V_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hB : ∑ a : Fin r_star, (btilde a : ℂ) * (lam (f₀ a₀) : ℂ) * V_star a =
          (lam (f₀ a₀) : ℂ) * ∑ a : Fin r_star, (btilde a : ℂ) * V_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hA, hB, hlam_id_c, hbtilde_id_c, mul_zero, sub_zero]
    have hsum_α : ∑ j : Fin d, α_v j * (etaLat lam j : ℂ) =
        (∑ j : Fin d, (etaLat lam j : ℂ) * V_star (idx j)) / ((D₀ : ℂ) * (btilde a₀ : ℂ)) := by
      dsimp only [α_v]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_α, hcomb]; field_simp [hD₀c_ne, hbt_c_ne]

end PadicLatticeSaturation

/-! ## Section 2: 통합 이동 $p$-진 1단계 배가 및 분수점 Hermite 평가 -/

section ShiftedPadicPhase1

/-- 이동 지수 `aShift ℓ k := (ℓ ^ k - 1) / (ℓ - 1)`.
`ℓ = 2`일 때 `2 ^ k - 1`, `ℓ = 3`일 때 `(3 ^ k - 1) / 2`이며,
항상 `ℓ * aShift ℓ k + 1 = aShift ℓ (k + 1)`을 만족한다! -/
def aShift (ℓ k : ℕ) : ℕ := (ℓ ^ k - 1) / (ℓ - 1)

lemma aShift_zero (ℓ : ℕ) : aShift ℓ 0 = 0 := by simp [aShift]

lemma aShift_le_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ) : aShift ℓ k ≤ ℓ ^ k := by
  dsimp only [aShift]
  exact le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)

lemma aShift_succ_two (k : ℕ) : 2 * aShift 2 k + 1 = aShift 2 (k + 1) := by
  dsimp only [aShift]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

lemma aShift_succ_three (k : ℕ) : 3 * aShift 3 k + 1 = aShift 3 (k + 1) := by
  dsimp only [aShift]
  have h3m1 : 3 - 1 = 2 := by norm_num
  rw [h3m1]
  have hdvd : ∀ m : ℕ, 2 ∣ (3 ^ m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ t ih =>
      rcases ih with ⟨c, hc⟩
      have h1 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by norm_num)
      refine ⟨3 * c + 1, ?_⟩
      have hpow : 3 ^ (t + 1) = 3 * 3 ^ t := by ring
      omega
  rcases hdvd k with ⟨c, hc⟩
  have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have hdiv1 : (3 ^ k - 1) / 2 = c := by rw [hc]; omega
  have hdiv2 : (3 ^ (k + 1) - 1) / 2 = 3 * c + 1 := by omega
  omega

/-- 통합 이동·부호 $p$-진 보조함수 `PhiLatPadicShift`:
$$\Phi^{\text{pad}}_{\ell, k}(\tau; s) =
  \sum_{\lambda \in S} c(\lambda) \left(\prod_{j < d} \eta(\lambda, j)^{\tau_j}\right)
    \cdot \left(\sigma(\lambda) \prod_{i < n} q_i^{\lambda_i}\right)^{\ell^k s + a_{\text{shift}}(\ell, k)}.$$ -/
def PhiLatPadicShift {n d : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℤ)
    (σ : (Fin n → ℤ) → ℤ) (etaLat : (Fin n → ℤ) → Fin d → ℤ) (q : Fin n → ℕ)
    (ℓ k : ℕ) (τ : Fin d → ℕ) (s : ℕ) : ℚ :=
  ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
    ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ (ℓ ^ k * s + aShift ℓ k)

lemma PhiLatPadicShift_zero {n d : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℤ)
    (etaLat : (Fin n → ℤ) → Fin d → ℤ) (q : Fin n → ℕ) (ℓ : ℕ) (τ : Fin d → ℕ) (s : ℕ) :
    PhiLatPadicShift S c (fun _ => 1) etaLat q ℓ 0 τ s = PhiLat S c etaLat q τ s := by
  dsimp only [PhiLatPadicShift, PhiLat]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [aShift_zero, pow_zero, one_mul, add_zero, Int.cast_one, one_mul, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]

/-- 분모 소거 인자 `QshiftL q L_max s = ∏_i q_i^{2 * (s + 1) * L_max i}`. -/
def QshiftL {n : ℕ} (q L_max : Fin n → ℕ) (s : ℕ) : ℕ :=
  ∏ i : Fin n, q i ^ (2 * (s + 1) * L_max i)

/-- `QshiftL q L_max s * PhiLatPadicShift ...`은 정확한 정수이며,
절댓값이 `|S| * C_coef * E_max^{∑ τ_j} * exp(4 * (s + 1) * W_shift)` 이하! -/
lemma QshiftL_mul_PhiLatPadicShift_int {n d ℓ k : ℕ} (hℓ : 2 ≤ ℓ)
    {S : Finset (Fin n → ℤ)} {c σ : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    (hσ : ∀ lam ∈ S, σ lam = 1 ∨ σ lam = -1)
    (hL_max : ∀ lam ∈ S, ∀ i, ℓ ^ k * (lam i).natAbs ≤ 2 * L_max i)
    {C_coef E_max : ℕ} (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (τ : Fin d → ℕ) (s : ℕ) :
    ∃ I : ℤ,
      ((QshiftL q L_max s : ℚ) * PhiLatPadicShift S c σ etaLat q ℓ k τ s = (I : ℚ)) ∧
      (|(I : ℝ)| ≤ (S.card : ℝ) * (C_coef : ℝ) * ((E_max : ℝ) ^ (∑ j : Fin d, τ j)) *
        Real.exp (4 * ((s : ℝ) + 1) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) := by
  let m : ℕ := ℓ ^ k * s + aShift ℓ k
  have hm_le : m ≤ (s + 1) * ℓ ^ k := by
    have ha := aShift_le_pow hℓ k
    dsimp only [m]; nlinarith only [ha]
  have hexp_nn : ∀ lam ∈ S, ∀ i : Fin n,
      0 ≤ ((2 * (s + 1) * L_max i : ℕ) : ℤ) + (m : ℤ) * lam i := fun lam hlam i => by
    have hli : m * (lam i).natAbs ≤ 2 * (s + 1) * L_max i := by
      have h1 := Nat.mul_le_mul_right (lam i).natAbs hm_le
      have h2 := Nat.mul_le_mul_left (s + 1) (hL_max lam hlam i)
      have heq1 : (s + 1) * ℓ ^ k * (lam i).natAbs = (s + 1) * (ℓ ^ k * (lam i).natAbs) := by ring
      have heq2 : (s + 1) * (2 * L_max i) = 2 * (s + 1) * L_max i := by ring
      omega
    have habs : -((lam i).natAbs : ℤ) ≤ lam i := by
      have := neg_abs_le (lam i); rwa [Int.abs_eq_natAbs] at this
    have hmul : -((m * (lam i).natAbs : ℕ) : ℤ) ≤ (m : ℤ) * lam i := by
      rw [Nat.cast_mul]; nlinarith only [habs, Int.natCast_nonneg m]
    have hli_z : ((m * (lam i).natAbs : ℕ) : ℤ) ≤ ((2 * (s + 1) * L_max i : ℕ) : ℤ) := by exact_mod_cast hli
    linarith only [hmul, hli_z]
  let I : ℤ := ∑ lam ∈ S, c lam * (σ lam) ^ m * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
    ∏ i : Fin n, (q i : ℤ) ^ (((2 * (s + 1) * L_max i : ℕ) : ℤ) + (m : ℤ) * lam i).toNat
  refine ⟨I, ?_, ?_⟩
  · dsimp only [QshiftL, PhiLatPadicShift, I]
    rw [Finset.mul_sum]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast,
      Nat.cast_prod, Nat.cast_pow]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    rw [mul_pow, ← Finset.prod_pow]
    have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ (2 * (s + 1) * L_max i)) *
        (∏ i : Fin n, ((q i : ℚ) ^ (lam i)) ^ m) =
        ∏ i : Fin n, (q i : ℚ) ^ (((2 * (s + 1) * L_max i : ℕ) : ℤ) + (m : ℤ) * lam i).toNat := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
      rw [← zpow_natCast (q i : ℚ) (2 * (s + 1) * L_max i), ← zpow_natCast ((q i : ℚ) ^ (lam i)) m,
          ← _root_.zpow_mul, mul_comm (lam i) (m : ℤ), ← zpow_add₀ hqi_ne,
          ← zpow_natCast (q i : ℚ)]
      congr 1; exact (Int.toNat_of_nonneg (hexp_nn lam hlam i)).symm
    calc (∏ i : Fin n, (q i : ℚ) ^ (2 * (s + 1) * L_max i)) *
          ((c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            ((σ lam : ℚ) ^ m * ∏ i : Fin n, ((q i : ℚ) ^ (lam i)) ^ m))
        = (c lam : ℚ) * (σ lam : ℚ) ^ m * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            ((∏ i : Fin n, (q i : ℚ) ^ (2 * (s + 1) * L_max i)) *
              ∏ i : Fin n, ((q i : ℚ) ^ (lam i)) ^ m) := by ring
      _ = _ := by rw [hprod_eq]
  · dsimp only [I]; push_cast
    calc |∑ lam ∈ S, (c lam : ℝ) * (σ lam : ℝ) ^ m * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            ∏ i : Fin n, (q i : ℝ) ^ (((2 * (s + 1) * L_max i : ℕ) : ℤ) + (m : ℤ) * lam i).toNat|
        ≤ ∑ lam ∈ S, |(c lam : ℝ) * (σ lam : ℝ) ^ m * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            ∏ i : Fin n, (q i : ℝ) ^ (((2 * (s + 1) * L_max i : ℕ) : ℤ) + (m : ℤ) * lam i).toNat| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _lam ∈ S, ((C_coef : ℝ) * ((E_max : ℝ) ^ (∑ j : Fin d, τ j)) *
            Real.exp (4 * ((s : ℝ) + 1) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) := by
          refine Finset.sum_le_sum fun lam hlam => ?_
          rw [abs_mul, abs_mul, abs_mul, abs_pow]
          have hσ1 : |(σ lam : ℝ)| = 1 := by
            rcases hσ lam hlam with h1 | h1 <;> simp [h1]
          rw [hσ1, one_pow, mul_one]
          have hc_le : |(c lam : ℝ)| ≤ (C_coef : ℝ) := by exact_mod_cast hC lam hlam
          have heta_le : |∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)| ≤ (E_max : ℝ) ^ (∑ j : Fin d, τ j) := by
            rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
            gcongr with j _; rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hE lam hlam j) _
          have hqprod_le : |∏ i : Fin n, (q i : ℝ) ^ (((2 * (s + 1) * L_max i : ℕ) : ℤ) + (m : ℤ) * lam i).toNat| ≤
              Real.exp (4 * ((s : ℝ) + 1) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
            rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _)]
            rw [Finset.mul_sum, Real.exp_sum]
            gcongr with i _
            have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
            have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith only [hqi1]
            have hli : m * (lam i).natAbs ≤ 2 * (s + 1) * L_max i := by
              have h1 := Nat.mul_le_mul_right (lam i).natAbs hm_le
              have h2 := Nat.mul_le_mul_left (s + 1) (hL_max lam hlam i)
              have heq1 : (s + 1) * ℓ ^ k * (lam i).natAbs = (s + 1) * (ℓ ^ k * (lam i).natAbs) := by ring
              have heq2 : (s + 1) * (2 * L_max i) = 2 * (s + 1) * L_max i := by ring
              omega
            have hexp_ub : (((2 * (s + 1) * L_max i : ℕ) : ℤ) + (m : ℤ) * lam i).toNat ≤ 4 * (s + 1) * L_max i := by
              have hl : lam i ≤ ((lam i).natAbs : ℤ) := by
                have := le_abs_self (lam i); rwa [Int.abs_eq_natAbs] at this
              have hmul : (m : ℤ) * lam i ≤ ((m * (lam i).natAbs : ℕ) : ℤ) := by
                rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg m)
              have hsum_z : ((2 * (s + 1) * L_max i : ℕ) : ℤ) + (m : ℤ) * lam i ≤ ((4 * (s + 1) * L_max i : ℕ) : ℤ) := by
                have hli_z : ((m * (lam i).natAbs : ℕ) : ℤ) ≤ ((2 * (s + 1) * L_max i : ℕ) : ℤ) := by exact_mod_cast hli
                push_cast at hmul hli_z ⊢; linarith only [hmul, hli_z]
              exact Int.toNat_le.mpr hsum_z
            calc (q i : ℝ) ^ (((2 * (s + 1) * L_max i : ℕ) : ℤ) + (m : ℤ) * lam i).toNat
                ≤ (q i : ℝ) ^ (4 * (s + 1) * L_max i) := pow_le_pow_right₀ hqi1 hexp_ub
              _ = Real.exp (((4 * (s + 1) * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by
                  rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
              _ ≤ Real.exp (4 * ((s : ℝ) + 1) * ((w i : ℝ) * (L_max i : ℝ))) := by
                  refine Real.exp_le_exp.mpr ?_; push_cast
                  have hnn : 0 ≤ 4 * ((s : ℝ) + 1) * (L_max i : ℝ) := by positivity
                  have := mul_le_mul_of_nonneg_left (hw_log i) hnn; linarith only [this]
          exact mul_le_mul (mul_le_mul hc_le heta_le (abs_nonneg _) (Nat.cast_nonneg _))
            hqprod_le (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      _ = (S.card : ℝ) * (C_coef : ℝ) * ((E_max : ℝ) ^ (∑ j : Fin d, τ j)) *
            Real.exp (4 * ((s : ℝ) + 1) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- 보조: 홀수 소수 `p ≠ 2`에서 `(2 : ℤ) • lam ∈ congLattice p (congDepth n p) q hcop`이고
`ValGe p (congDepth n p) ((σ : ℚ) * ∏ q_i^{lam_i} - 1)` (`σ ∈ {±1}`)이면:
1) `ValGe p (congEffDepth n p) (∑ i, lam i * congLog p S (q i))`,
2) 모든 `m : ℕ`에 대해 `ValGe p (S / 2) (truncExp S (m * α) - ((σ : ℚ) * ∏ q_i^{lam_i}) ^ m)`! -/
lemma signed_congLog_valGe {n p S : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hS8 : 8 ≤ S) (hSk : 2 * (congDepth n p + 2) ≤ S)
    {q : Fin n → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    {lam : Fin n → ℤ} (h2lam : ((2 : ℤ) • lam) ∈ congLattice p (congDepth n p) q hcop) :
    ValGe p (congEffDepth n p : ℤ) (∑ i : Fin n, (lam i : ℚ) * congLog p S (q i)) := by
  have hp : p.Prime := Fact.out
  have h2_ndvd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have h2α := unified_congLattice_alpha_valGe hS8 hSk hq hcop h2lam
  have heq : ∑ i : Fin n, ((((2 : ℤ) • lam) i : ℤ) : ℚ) * congLog p S (q i) =
      (2 : ℚ) * ∑ i : Fin n, (lam i : ℚ) * congLog p S (q i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [heq] at h2α
  have hdiv := valGe_div_nat_of_not_dvd h2α h2_ndvd
  simpa only [Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℚ) ≠ 0)] using hdiv

lemma signed_truncExp_congr_prod {n p S : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp2 : p ≠ 2)
    (hS8 : 8 ≤ S) (hSk : 2 * (congDepth n p + 2) ≤ S)
    {q : Fin n → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    {lam : Fin n → ℤ} (h2lam : ((2 : ℤ) • lam) ∈ congLattice p (congDepth n p) q hcop)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hσ_cong : ValGe p (congDepth n p : ℤ) ((σ : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (lam i)) - 1))
    (m : ℕ) :
    let α : ℚ := ∑ i : Fin n, (lam i : ℚ) * congLog p S (q i)
    ValGe p ((S / 2 : ℕ) : ℤ)
      (truncExp S ((m : ℚ) * α) - ((σ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m) := by
  intro α
  have hp : p.Prime := Fact.out
  have h2_ndvd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hα_eff : ValGe p (congEffDepth n p : ℤ) α := signed_congLog_valGe hp2 hS8 hSk hq hcop h2lam
  have hmα_eff : ValGe p (congEffDepth n p : ℤ) ((m : ℚ) * α) := by
    simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m) hα_eff
  let A : ℚ := truncExp S ((m : ℚ) * α)
  let B : ℚ := ((σ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m
  have hσ2 : (σ : ℚ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- 1) `ValGe p (S / 2) (A ^ 2 - B ^ 2)` via `unified_truncExp_congr_prod` on `2 • lam`!
  have hA2_exp : ValGe p ((S / 2 : ℕ) : ℤ) (A ^ 2 - truncExp S ((2 : ℚ) * ((m : ℚ) * α))) := by
    by_cases hp5 : 5 ≤ p
    · have hmα1 : ValGe p 1 ((m : ℚ) * α) := valGe_mono (by exact_mod_cast congEffDepth_ge_one n p) hmα_eff
      have h := valGe1_truncExp_pow hp5 S hmα1 2
      refine valGe_mono ?_ (by simpa only [Nat.cast_ofNat] using h)
      omega
    · have hke80 := congEffDepth_ge_80_of_lt_5 hn hp hp5
      have hmα3 : ValGe p 3 ((m : ℚ) * α) := valGe_mono (by exact_mod_cast (by omega : 3 ≤ congEffDepth n p)) hmα_eff
      have h := truncExp_pow_valGe (p := p) S hmα3 2
      refine valGe_mono ?_ (by simpa only [Nat.cast_ofNat] using h)
      omega
  have h2mα_eq : (2 : ℚ) * ((m : ℚ) * α) =
      (m : ℚ) * ∑ i : Fin n, ((((2 : ℤ) • lam) i : ℤ) : ℚ) * congLog p S (q i) := by
    dsimp only [α]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hB2_eq : B ^ 2 = ∏ i : Fin n, (q i : ℚ) ^ ((m : ℤ) * ((2 : ℤ) • lam) i) := by
    dsimp only [B]
    rw [← pow_mul, mul_comm m 2, pow_mul, mul_pow, hσ2, one_mul, ← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast ((q i : ℚ) ^ (lam i)) 2, ← _root_.zpow_mul,
        ← zpow_natCast _ m, ← _root_.zpow_mul]
    congr 1; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have h2lam_cong := unified_truncExp_congr_prod hn hS8 hSk hq hcop h2lam m
  have hA2B2 : ValGe p ((S / 2 : ℕ) : ℤ) (A ^ 2 - B ^ 2) := by
    have hrew : A ^ 2 - B ^ 2 =
        (A ^ 2 - truncExp S ((2 : ℚ) * ((m : ℚ) * α))) +
        (truncExp S ((m : ℚ) * ∑ i : Fin n, ((((2 : ℤ) • lam) i : ℤ) : ℚ) * congLog p S (q i)) -
          ∏ i : Fin n, (q i : ℚ) ^ ((m : ℤ) * ((2 : ℤ) • lam) i)) := by
      rw [← h2mα_eq, ← hB2_eq]; ring
    rw [hrew]; exact valGe_add hA2_exp h2lam_cong
  -- 2) `A ≡ 1 (mod p)` and `B ≡ 1 (mod p)`, so `A + B ≡ 2 (mod p)`, hence `v_p(A + B) = 0`!
  have hA_sub1 : ValGe p 1 (A - 1) := by
    by_cases hp5 : 5 ≤ p
    · exact valGe1_truncExp_sub_one hp5 (by omega) (valGe_mono (by exact_mod_cast congEffDepth_ge_one n p) hmα_eff)
    · have hke80 := congEffDepth_ge_80_of_lt_5 hn hp hp5
      have hk_cond : (5 ≤ p → 1 ≤ congEffDepth n p) ∧ (¬ 5 ≤ p → 4 ≤ congEffDepth n p) :=
        ⟨fun _ => congEffDepth_ge_one n p, fun _ => by omega⟩
      have hsub1 := valGe_truncExp_sub_of_le_kEff hk_cond (by omega : 1 ≤ S) hmα_eff
      have ht1 : truncExp 1 ((m : ℚ) * α) = 1 := by simp [truncExp]
      rw [ht1] at hsub1
      exact valGe_mono (by exact_mod_cast (by omega : 1 ≤ 3 * congEffDepth n p * 1 / 4)) hsub1
  have hB_sub1 : ValGe p 1 (B - 1) := by
    let u : ℚ := (σ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)
    have hu1 : ValGe p 1 (u - 1) := valGe_mono (by exact_mod_cast congDepth_pos n p) hσ_cong
    have hu0 : ValGe p 0 u := by
      have : u = (u - 1) + 1 := by ring
      rw [this]; exact valGe_add (valGe_mono (by norm_num) hu1) (valGe_int_zero 1)
    have hgeom : B - 1 = (u - 1) * ∑ j ∈ Finset.range m, u ^ j := by
      dsimp only [B, u]; have := geom_sum_mul u m; linarith only [this]
    rw [hgeom]
    have hsum0 : ValGe p 0 (∑ j ∈ Finset.range m, u ^ j) :=
      valGe_sum fun j _ => by simpa only [mul_zero] using valGe_pow hu0 j
    simpa only [add_zero] using valGe_mul hu1 hsum0
  have hAB_sub2 : ValGe p 1 ((A + B) - 2) := by
    have : (A + B) - 2 = (A - 1) + (B - 1) := by ring
    rw [this]; exact valGe_add hA_sub1 hB_sub1
  have h2_val0 : (2 : ℚ) ≠ 0 ∧ padicValRat p (2 : ℚ) = 0 := by
    refine ⟨by norm_num, ?_⟩
    have h1 : padicValRat p ((2 : ℕ) : ℚ) = (multiplicity p 2 : ℤ) := padicValRat.of_nat
    have h0 : multiplicity p 2 = 0 := multiplicity_eq_zero_of_not_dvd h2_ndvd
    simpa only [Nat.cast_ofNat, h0, CharP.cast_eq_zero] using h1
  have hAB_ne : A + B ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at hAB_sub2
    have hneg := valGe_neg hAB_sub2
    rw [neg_neg] at hneg
    rcases hneg with h20 | hv
    · norm_num at h20
    · rw [h2_val0.2] at hv; omega
  have hAB_val0 : padicValRat p (A + B) = 0 := by
    have hAB_eq : A + B = 2 + ((A + B) - 2) := by ring
    by_cases hdiff0 : (A + B) - 2 = 0
    · have : A + B = 2 := by linarith only [hdiff0]
      rw [this]; exact h2_val0.2
    · rcases hAB_sub2 with h0 | hval
      · exact absurd h0 hdiff0
      · have hlt : padicValRat p (2 : ℚ) < padicValRat p ((A + B) - 2) := by rw [h2_val0.2]; omega
        rw [hAB_eq, padicValRat.add_eq_min (hAB_eq ▸ hAB_ne) h2_val0.1 hdiff0 hlt.ne,
            min_eq_left hlt.le, h2_val0.2]
  have hAB_inv0 : ValGe p 0 (A + B)⁻¹ := by
    right; rw [padicValRat.inv, hAB_val0, neg_zero]
  have hsplit : A - B = (A ^ 2 - B ^ 2) * (A + B)⁻¹ := by field_simp [hAB_ne]; ring
  rw [hsplit]
  simpa only [add_zero] using valGe_mul hA2B2 hAB_inv0

/-- 보조: `PhiLatPadicShift = 0`에서 임의의 선형결합 거듭제곱 합 `∑ c * η^τ * (∑ β_j η_j)^t * (σ ∏ q^λ)^m = 0` 도출! -/
lemma sum_PhiLatPadicShift_pow_linear_eq_zero {n d T ℓ k : ℕ}
    {S : Finset (Fin n → ℤ)} {c σ : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ} {q : Fin n → ℕ} {s : ℕ}
    (hvan : ∀ τ ∈ simplexFinset d T, PhiLatPadicShift S c σ etaLat q ℓ k τ s = 0)
    (β : Fin d → ℚ) :
    ∀ (t : ℕ) (τ₀ : Fin d → ℕ), t + ∑ j : Fin d, τ₀ j ≤ T →
      ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ₀ j)) *
        (∑ j : Fin d, β j * (etaLat lam j : ℚ)) ^ t *
        ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ (ℓ ^ k * s + aShift ℓ k) = 0 := by
  intro t
  induction t with
  | zero =>
    intro τ₀ hτ₀
    have hmem : τ₀ ∈ simplexFinset d T := mem_simplexFinset.mpr (by simpa using hτ₀)
    have h0 := hvan τ₀ hmem
    simpa [PhiLatPadicShift] using h0
  | succ t ih =>
    intro τ₀ hτ₀
    have hsplit : ∀ lam ∈ S,
        (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ₀ j)) *
          (∑ j : Fin d, β j * (etaLat lam j : ℚ)) ^ (t + 1) *
          ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ (ℓ ^ k * s + aShift ℓ k) =
        ∑ j₀ : Fin d, β j₀ * ((c lam : ℚ) *
          (∏ j : Fin d, (etaLat lam j : ℚ) ^ (Function.update τ₀ j₀ (τ₀ j₀ + 1) j)) *
          (∑ j : Fin d, β j * (etaLat lam j : ℚ)) ^ t *
          ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ (ℓ ^ k * s + aShift ℓ k)) := fun lam _ => by
      calc (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ₀ j)) *
            (∑ j : Fin d, β j * (etaLat lam j : ℚ)) ^ (t + 1) *
            ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ (ℓ ^ k * s + aShift ℓ k)
          = ((c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ₀ j)) *
              (∑ j : Fin d, β j * (etaLat lam j : ℚ)) ^ t *
              ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ (ℓ ^ k * s + aShift ℓ k)) *
              (∑ j₀ : Fin d, β j₀ * (etaLat lam j₀ : ℚ)) := by rw [pow_succ]; ring
        _ = ∑ j₀ : Fin d, ((c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ₀ j)) *
              (∑ j : Fin d, β j * (etaLat lam j : ℚ)) ^ t *
              ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ (ℓ ^ k * s + aShift ℓ k)) *
              (β j₀ * (etaLat lam j₀ : ℚ)) := Finset.mul_sum _ _ _
        _ = _ := by
            refine Finset.sum_congr rfl fun j₀ _ => ?_
            have hprod : ∏ j : Fin d, (etaLat lam j : ℚ) ^ (Function.update τ₀ j₀ (τ₀ j₀ + 1) j) =
                (etaLat lam j₀ : ℚ) * ∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ₀ j) := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
                  ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
                  Function.update_self, _root_.pow_succ']
              have heq_er : ∏ j ∈ Finset.univ.erase j₀, (etaLat lam j : ℚ) ^ (Function.update τ₀ j₀ (τ₀ j₀ + 1) j) =
                  ∏ j ∈ Finset.univ.erase j₀, (etaLat lam j : ℚ) ^ (τ₀ j) :=
                Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
              rw [heq_er]; ring
            rw [hprod]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j₀ _ => ?_
    rw [← Finset.mul_sum]
    have hsum_upd : ∑ j : Fin d, Function.update τ₀ j₀ (τ₀ j₀ + 1) j = (∑ j : Fin d, τ₀ j) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self]
      have heq_er : ∑ j ∈ Finset.univ.erase j₀, Function.update τ₀ j₀ (τ₀ j₀ + 1) j =
          ∑ j ∈ Finset.univ.erase j₀, τ₀ j :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [heq_er]; ring
    have hih := ih (Function.update τ₀ j₀ (τ₀ j₀ + 1)) (by omega)
    rw [hih, mul_zero]

set_option maxHeartbeats 600000 in
/-- **정리 48.4 (`padic_hermite_eval_poly_valGe` — 통합 이동 $p$-진 Hermite 보간 다항식 평가)**:
`PhiLatPadicShift`가 `s < h`, `τ ∈ simplexFinset d T`에서 소멸할 때,
`P(X) = ∑ c * η^τ * truncExpPoly (h*Δ) (ℓ^k * tildeAlpha) (aShift ℓ k * tildeAlpha)`는
임의의 `p`-진 정수 유리수 `x : ℚ` (`ValGe p 0 x`)에 대해
`ValGe p (k_eff * h * Δ / 8) (P.eval x)`를 만족한다!
(핵심 기법: `x ≡ x_int (mod p^M)`인 정수 `x_int : ℤ`를 Bézout으로 잡아 기존 `unified_hermite_poly_valGe` 직접 호출!) -/
theorem padic_hermite_eval_poly_valGe {n d p S_log h Δ T ℓ k : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hh : 16 ≤ h) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hℓ : 2 ≤ ℓ)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    (hS_hd : 2 * (h * Δ) ≤ S_log) (hS_khd : 2 * (congEffDepth n p * h * Δ) ≤ S_log)
    {q : Fin n → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {S : Finset (Fin n → ℤ)} {c σ : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    {tildeAlpha : (Fin n → ℤ) → ℚ} {β : Fin d → ℚ} {V_eff : ℤ}
    (hV_eff : ((congEffDepth n p * h * Δ : ℕ) : ℤ) ≤ V_eff)
    (htilde_lin : ∀ lam ∈ S, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℚ))
    (hα_val : ∀ lam ∈ S, ValGe p (congEffDepth n p : ℤ) (∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (htilde_val : ∀ lam ∈ S, ValGe p (congEffDepth n p : ℤ) (tildeAlpha lam))
    (htilde_diff : ∀ lam ∈ S,
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (hcongr : ∀ lam ∈ S, ∀ m : ℕ,
      ValGe p ((S_log / 2 : ℕ) : ℤ)
        (truncExp S_log ((m : ℚ) * ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) -
          ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m))
    (hvan : ∀ s < h, ∀ τ ∈ simplexFinset d T, PhiLatPadicShift S c σ etaLat q ℓ k τ s = 0)
    (τ : Fin d → ℕ) (hτ : τ ∈ simplexFinset d (T - Δ))
    (x : ℚ) (hx0 : ValGe p 0 x) :
    let M_cut : ℕ := h * Δ
    ValGe p ((congEffDepth n p * h * Δ / 8 : ℕ) : ℤ)
      (∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
        truncExp M_cut ((((ℓ ^ k : ℕ) : ℚ) * x + (aShift ℓ k : ℚ)) * tildeAlpha lam)) := by
  intro M_cut
  have hp : p.Prime := Fact.out
  let k_eff := congEffDepth n p
  have hk_eff_cond : (5 ≤ p → 1 ≤ k_eff) ∧ (¬ 5 ≤ p → 4 ≤ k_eff) :=
    ⟨fun _ => congEffDepth_ge_one n p,
     fun hlt => le_trans (by norm_num : 4 ≤ 80) (congEffDepth_ge_80_of_lt_5 hn hp hlt)⟩
  let P : ℚ[X] := ∑ lam ∈ S,
    Polynomial.C ((c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j))) *
      truncExpPoly M_cut (((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) ((aShift ℓ k : ℚ) * tildeAlpha lam)
  have hdeg : ∀ j ≥ h * Δ, P.coeff j = 0 := by
    intro j hj
    dsimp only [P]
    change (Polynomial.lcoeff ℚ j) (∑ lam ∈ S, _) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun lam _ => ?_
    change (Polynomial.C _ * truncExpPoly M_cut _ _).coeff j = 0
    rw [Polynomial.coeff_C_mul, truncExpPoly_coeff_eq_zero M_cut _ _ hj, mul_zero]
  have hterm_approx : ∀ lam ∈ S, ∀ (m M_c : ℕ), M_c ≤ S_log →
      ValGe p (min ((3 * k_eff * M_c / 4 : ℕ) : ℤ) ((k_eff * h * Δ : ℕ) : ℤ))
        (truncExp M_c ((m : ℚ) * tildeAlpha lam) -
          ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m) := fun lam hlam m M_c hMc => by
    let α_lam : ℚ := ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)
    have hm_tilde : ValGe p (k_eff : ℤ) ((m : ℚ) * tildeAlpha lam) := by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m) (htilde_val lam hlam)
    have hm_α : ValGe p (k_eff : ℤ) ((m : ℚ) * α_lam) := by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m) (hα_val lam hlam)
    have hpart1 : ValGe p ((3 * k_eff * M_c / 4 : ℕ) : ℤ)
        (truncExp M_c ((m : ℚ) * tildeAlpha lam) - truncExp S_log ((m : ℚ) * tildeAlpha lam)) := by
      simpa only [neg_sub] using valGe_neg (valGe_truncExp_sub_of_le_kEff hk_eff_cond hMc hm_tilde)
    have hpart2 : ValGe p V_eff
        (truncExp S_log ((m : ℚ) * tildeAlpha lam) - truncExp S_log ((m : ℚ) * α_lam)) := by
      have hdiff_m : ValGe p V_eff ((m : ℚ) * tildeAlpha lam - (m : ℚ) * α_lam) := by
        rw [← mul_sub]; simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m) (htilde_diff lam hlam)
      exact valGe_truncExp_sub_truncExp_of_kEff hk_eff_cond hm_tilde hm_α hdiff_m
    have hpart3 := hcongr lam hlam m
    have hrew : truncExp M_c ((m : ℚ) * tildeAlpha lam) - ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m =
        (truncExp M_c ((m : ℚ) * tildeAlpha lam) - truncExp S_log ((m : ℚ) * tildeAlpha lam)) +
        (truncExp S_log ((m : ℚ) * tildeAlpha lam) - truncExp S_log ((m : ℚ) * α_lam)) +
        (truncExp S_log ((m : ℚ) * α_lam) - ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m) := by ring
    rw [hrew]
    refine valGe_add (valGe_add (valGe_mono (min_le_left _ _) hpart1)
      (valGe_mono (le_trans (min_le_right _ _) hV_eff) hpart2))
      (valGe_mono (le_trans (min_le_right _ _) (by dsimp only [k_eff]; omega)) hpart3)
  have hpow_fac0 : ∀ lam ∈ S, ∀ t : ℕ,
      ValGe p 0 ((((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) ^ t / (t.factorial : ℚ)) := fun lam hlam t => by
    have hlt_val : ValGe p (k_eff : ℤ) (((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) := by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) (ℓ ^ k)) (htilde_val lam hlam)
    have hdiv := valGe_div_nat (p := p) (Nat.factorial_ne_zero t) (valGe_pow hlt_val t)
    refine valGe_mono ?_ hdiv
    by_cases hp5 : 5 ≤ p
    · have hfac := four_mul_padicValNat_factorial_le (p := p) (n := t) hp5
      have hke := hk_eff_cond.1 hp5
      have hle : multiplicity p t.factorial ≤ t * k_eff := by nlinarith only [hfac, hke]
      have hle_z : (multiplicity p t.factorial : ℤ) ≤ (t : ℤ) * (k_eff : ℤ) := by exact_mod_cast hle
      linarith only [hle_z]
    · have hfac := padicVal_factorial_le (p := p) t
      have hke := hk_eff_cond.2 hp5
      have hle : multiplicity p t.factorial ≤ t * k_eff := by nlinarith only [hfac, hke]
      have hle_z : (multiplicity p t.factorial : ℤ) ≤ (t : ℤ) * (k_eff : ℤ) := by exact_mod_cast hle
      linarith only [hle_z]
  let M_tay : ℤ := ((3 * k_eff * ((h - 1) * Δ) / 4 : ℕ) : ℤ)
  have htaylor : ∀ (i : Fin h) (t : ℕ), t < Δ →
      ValGe p M_tay ((P.comp (Polynomial.X + Polynomial.C (i.val : ℚ))).coeff t) := by
    intro i t ht
    have htM : t ≤ M_cut := le_trans (le_of_lt ht) (Nat.le_mul_of_pos_left Δ (by omega))
    let m_i : ℕ := ℓ ^ k * i.val + aShift ℓ k
    have hcoeff_eq : (P.comp (Polynomial.X + Polynomial.C (i.val : ℚ))).coeff t =
        ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          (truncExp (M_cut - t) ((m_i : ℚ) * tildeAlpha lam) *
            ((((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) ^ t / (t.factorial : ℚ))) := by
      dsimp only [P]
      rw [Polynomial.sum_comp]
      change (Polynomial.lcoeff ℚ t) (∑ lam ∈ S, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      change ((Polynomial.C _ * truncExpPoly M_cut _ _).comp _).coeff t = _
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul,
          truncExpPoly_comp_shift_coeff M_cut _ _ (i.val : ℚ) htM]
      congr 2; dsimp only [m_i]; push_cast; ring
    have hzero_sum : ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
        ((((σ lam : ℚ) * ∏ j : Fin n, (q j : ℚ) ^ (lam j)) ^ m_i) *
          ((((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) ^ t / (t.factorial : ℚ))) = 0 := by
      have hpull : ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          ((((σ lam : ℚ) * ∏ j : Fin n, (q j : ℚ) ^ (lam j)) ^ m_i) *
            ((((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) ^ t / (t.factorial : ℚ))) =
          ((((ℓ ^ k : ℕ) : ℚ) ^ t) / (t.factorial : ℚ)) * ∑ lam ∈ S,
            (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            (∑ j : Fin d, β j * (etaLat lam j : ℚ)) ^ t *
            ((σ lam : ℚ) * ∏ j : Fin n, (q j : ℚ) ^ (lam j)) ^ m_i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam hlam => ?_
        rw [← htilde_lin lam hlam, mul_pow]; ring
      rw [hpull]
      have hτ_le := mem_simplexFinset.mp hτ
      have h0 := sum_PhiLatPadicShift_pow_linear_eq_zero (hvan i.val i.isLt) β t τ (by omega)
      dsimp only [m_i]; rw [h0, mul_zero]
    rw [hcoeff_eq, ← sub_zero (∑ lam ∈ S, _), ← hzero_sum, ← Finset.sum_sub_distrib]
    refine valGe_sum fun lam hlam => ?_
    have hrew : (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          (truncExp (M_cut - t) ((m_i : ℚ) * tildeAlpha lam) *
            ((((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) ^ t / (t.factorial : ℚ))) -
        (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          ((((σ lam : ℚ) * ∏ j : Fin n, (q j : ℚ) ^ (lam j)) ^ m_i) *
            ((((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) ^ t / (t.factorial : ℚ))) =
        (((c lam * ∏ j : Fin d, (etaLat lam j) ^ (τ j) : ℤ) : ℚ)) *
          ((truncExp (M_cut - t) ((m_i : ℚ) * tildeAlpha lam) -
            ((σ lam : ℚ) * ∏ j : Fin n, (q j : ℚ) ^ (lam j)) ^ m_i) *
            ((((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) ^ t / (t.factorial : ℚ))) := by push_cast; ring
    rw [hrew]
    have happrox := hterm_approx lam hlam m_i (M_cut - t) (by omega)
    have hMtay_le : M_tay ≤ min ((3 * k_eff * (M_cut - t) / 4 : ℕ) : ℤ) ((k_eff * h * Δ : ℕ) : ℤ) := by
      rw [le_min_iff]; constructor
      · have h1 : (h - 1) * Δ ≤ M_cut - t := by
          have : (h - 1) * Δ + Δ = h * Δ := by
            have := Nat.sub_add_cancel (by omega : 1 ≤ h)
            calc (h - 1) * Δ + Δ = (h - 1 + 1) * Δ := by ring
              _ = h * Δ := by rw [this]
          omega
        dsimp only [M_tay]
        exact_mod_cast Nat.div_le_div_right (c := 4) (Nat.mul_le_mul_left (3 * k_eff) h1)
      · have h1 : (h - 1) * Δ ≤ h * Δ := Nat.mul_le_mul_right Δ (Nat.sub_le h 1)
        have h2 : 3 * k_eff * ((h - 1) * Δ) ≤ 3 * (k_eff * h * Δ) := by nlinarith only [h1]
        dsimp only [M_tay]; exact_mod_cast (by omega : 3 * k_eff * ((h - 1) * Δ) / 4 ≤ k_eff * h * Δ)
    have hprod_mid : ValGe p M_tay
        ((truncExp (M_cut - t) ((m_i : ℚ) * tildeAlpha lam) -
          ((σ lam : ℚ) * ∏ j : Fin n, (q j : ℚ) ^ (lam j)) ^ m_i) *
          ((((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) ^ t / (t.factorial : ℚ))) := by
      simpa only [add_zero] using valGe_mul (valGe_mono hMtay_le happrox) (hpow_fac0 lam hlam t)
    simpa only [zero_add] using valGe_mul (valGe_int_zero _) hprod_mid
  -- Approximate `x : ℚ` (`ValGe p 0 x`) by an integer `x_int : ℤ` mod `p ^ M_int`!
  let M_int : ℕ := k_eff * h * Δ
  have hx_approx : ∃ x_int : ℤ, ValGe p (M_int : ℤ) ((x_int : ℚ) - x) := by
    by_cases hx_zero : x = 0
    · exact ⟨0, by rw [hx_zero]; simp [ValGe]⟩
    · have hden_ndvd : ¬ p ∣ x.den := by
        intro hd
        have h1 : 1 ≤ multiplicity p x.den := by
          rw [← Nat.factorization_def x.den hp]; exact (hp.dvd_iff_one_le_factorization x.den_nz).mp hd
        have hnum_cop : ¬ p ∣ x.num.natAbs := fun hn => hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hn hd)
        have hnum0 : multiplicity p x.num.natAbs = 0 := multiplicity_eq_zero_of_not_dvd hnum_cop
        rcases hx0 with h0 | hval
        · exact hx_zero h0
        · have hnum_ne : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hx_zero)
          have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
          have hsplit : padicValRat p x = (padicValInt p x.num : ℤ) - (multiplicity p x.den : ℤ) := by
            conv_lhs => rw [← Rat.num_div_den x]
            rw [padicValRat.div hnum_ne hden_ne, padicValRat.of_int, padicValRat.of_nat]
          rw [hsplit, padicValInt, hnum0] at hval; omega
      have hcop_den : IsCoprime (x.den : ℤ) ((p : ℤ) ^ M_int) := by
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact (hp_int.coprime_iff_not_dvd.mpr fun hd => hden_ndvd (Int.ofNat_dvd.mp hd)).symm.pow_right
      obtain ⟨u, v, huv⟩ := hcop_den
      refine ⟨x.num * u, ?_⟩
      have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hrew : ((x.num * u : ℤ) : ℚ) - x =
          ((-(x.num * v) * (p : ℤ) ^ M_int : ℤ) : ℚ) / (x.den : ℚ) := by
        conv_lhs => arg 2; rw [← Rat.num_div_den x]
        have huv_q : (x.den : ℚ) * (u : ℚ) + (p : ℚ) ^ M_int * (v : ℚ) = 1 := by
          have := congrArg (Int.cast : ℤ → ℚ) huv; push_cast at this; linarith only [this]
        push_cast
        rw [eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
        linear_combination (x.num : ℚ) * huv_q
      rw [hrew]
      exact valGe_div_nat_of_not_dvd (valGe_int_of_dvd ⟨-(x.num * v), by ring⟩) hden_ndvd
  obtain ⟨x_int, hx_int⟩ := hx_approx
  have hherm := unified_hermite_poly_valGe hh hΔ hdeg htaylor x_int
  have hP_int_val : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ) (P.eval (x_int : ℚ)) := by
    refine valGe_mono ?_ hherm
    have h15 : 15 * h ≤ 16 * (h - 1) := by omega
    have h45 : 45 * (k_eff * h * Δ) ≤ 16 * (3 * k_eff * ((h - 1) * Δ)) := by
      have hmul := Nat.mul_le_mul_right (3 * k_eff * Δ) h15
      have hL : 45 * (k_eff * h * Δ) = 15 * h * (3 * k_eff * Δ) := by ring
      have hR : 16 * (3 * k_eff * ((h - 1) * Δ)) = 16 * (h - 1) * (3 * k_eff * Δ) := by ring
      omega
    split_ifs with hp5
    · have hke1 : 1 ≤ k_eff := hk_eff_cond.1 hp5
      have hhd_le : h * Δ ≤ k_eff * h * Δ := by
        have := Nat.mul_le_mul_right (h * Δ) hke1; simpa [mul_assoc] using this
      dsimp only [M_tay]; omega
    · have hke80 : 80 ≤ k_eff := congEffDepth_ge_80_of_lt_5 hn hp hp5
      have hhd_le : 80 * (h * Δ) ≤ k_eff * h * Δ := by
        have := Nat.mul_le_mul_right (h * Δ) hke80; simpa [mul_assoc] using this
      dsimp only [M_tay]; omega
  -- Compare `P.eval x` with `P.eval x_int` using `valGe_truncExp_sub_truncExp_of_kEff`!
  have hP_eval_eq : ∀ y : ℚ, P.eval y =
      ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
        truncExp M_cut ((((ℓ ^ k : ℕ) : ℚ) * y + (aShift ℓ k : ℚ)) * tildeAlpha lam) := fun y => by
    dsimp only [P]
    change Polynomial.evalRingHom y (∑ lam ∈ S, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    change (Polynomial.C _ * truncExpPoly M_cut _ _).eval y = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, truncExpPoly_eval]
    congr 2; ring
  have hP_diff : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ) (P.eval (x_int : ℚ) - P.eval x) := by
    rw [hP_eval_eq (x_int : ℚ), hP_eval_eq x, ← Finset.sum_sub_distrib]
    refine valGe_sum fun lam hlam => ?_
    have hrew : (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          truncExp M_cut ((((ℓ ^ k : ℕ) : ℚ) * (x_int : ℚ) + (aShift ℓ k : ℚ)) * tildeAlpha lam) -
        (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          truncExp M_cut ((((ℓ ^ k : ℕ) : ℚ) * x + (aShift ℓ k : ℚ)) * tildeAlpha lam) =
        (((c lam * ∏ j : Fin d, (etaLat lam j) ^ (τ j) : ℤ) : ℚ)) *
          (truncExp M_cut ((((ℓ ^ k : ℕ) : ℚ) * (x_int : ℚ) + (aShift ℓ k : ℚ)) * tildeAlpha lam) -
           truncExp M_cut ((((ℓ ^ k : ℕ) : ℚ) * x + (aShift ℓ k : ℚ)) * tildeAlpha lam)) := by push_cast; ring
    rw [hrew]
    have ha_val : ValGe p (k_eff : ℤ) ((((ℓ ^ k : ℕ) : ℚ) * (x_int : ℚ) + (aShift ℓ k : ℚ)) * tildeAlpha lam) := by
      have hc0 : ValGe p 0 (((ℓ ^ k : ℕ) : ℚ) * (x_int : ℚ) + (aShift ℓ k : ℚ)) :=
        valGe_add (by simpa using valGe_mul (valGe_nat_zero (ℓ ^ k)) (valGe_int_zero x_int)) (valGe_nat_zero _)
      simpa only [zero_add] using valGe_mul hc0 (htilde_val lam hlam)
    have hb_val : ValGe p (k_eff : ℤ) ((((ℓ ^ k : ℕ) : ℚ) * x + (aShift ℓ k : ℚ)) * tildeAlpha lam) := by
      have hc0 : ValGe p 0 (((ℓ ^ k : ℕ) : ℚ) * x + (aShift ℓ k : ℚ)) :=
        valGe_add (by simpa using valGe_mul (valGe_nat_zero (ℓ ^ k)) hx0) (valGe_nat_zero _)
      simpa only [zero_add] using valGe_mul hc0 (htilde_val lam hlam)
    have hab_val : ValGe p (M_int : ℤ)
        (((((ℓ ^ k : ℕ) : ℚ) * (x_int : ℚ) + (aShift ℓ k : ℚ)) * tildeAlpha lam) -
         ((((ℓ ^ k : ℕ) : ℚ) * x + (aShift ℓ k : ℚ)) * tildeAlpha lam)) := by
      have hsub : ((((ℓ ^ k : ℕ) : ℚ) * (x_int : ℚ) + (aShift ℓ k : ℚ)) * tildeAlpha lam) -
          ((((ℓ ^ k : ℕ) : ℚ) * x + (aShift ℓ k : ℚ)) * tildeAlpha lam) =
          ((x_int : ℚ) - x) * (((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) := by ring
      rw [hsub]
      have hfac0 : ValGe p 0 (((ℓ ^ k : ℕ) : ℚ) * tildeAlpha lam) := by
        refine valGe_mono ?_ (by simpa only [zero_add] using valGe_mul (valGe_nat_zero (ℓ ^ k)) (htilde_val lam hlam))
        omega
      simpa only [add_zero] using valGe_mul hx_int hfac0
    have htdiff := valGe_truncExp_sub_truncExp_of_kEff (S := M_cut) hk_eff_cond ha_val hb_val hab_val
    have hmono := valGe_mono (show ((k_eff * h * Δ / 8 : ℕ) : ℤ) ≤ (M_int : ℤ) by dsimp only [M_int]; omega) htdiff
    simpa only [zero_add] using valGe_mul (valGe_int_zero _) hmono
  have hP_x : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ) (P.eval x) := by
    have : P.eval x = P.eval (x_int : ℚ) - (P.eval (x_int : ℚ) - P.eval x) := by ring
    rw [this]; exact valGe_sub hP_int_val hP_diff
  rwa [hP_eval_eq x] at hP_x

/-- **정리 48.5 (`padic_phase1_shift_double_step`)**:
통합 이동·부호 보조함수 `PhiLatPadicShift`에 대한 **1단계 $p$-진 슈바르츠 배가** (`h → 2*h`, `T → T - Δ`)! -/
theorem padic_phase1_shift_double_step {n d p S_log h Δ T C_coef E_max ℓ k : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hh : 16 ≤ h) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hℓ : 2 ≤ ℓ)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    (hS_hd : 2 * (h * Δ) ≤ S_log) (hS_khd : 2 * (congEffDepth n p * h * Δ) ≤ S_log)
    {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i) (hq : ∀ i, ¬ p ∣ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {S : Finset (Fin n → ℤ)} {c σ : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (hσ : ∀ lam ∈ S, σ lam = 1 ∨ σ lam = -1)
    (hL_max : ∀ lam ∈ S, ∀ i, ℓ ^ k * (lam i).natAbs ≤ 2 * L_max i)
    (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (hS_pos : 1 ≤ S.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    {tildeAlpha : (Fin n → ℤ) → ℚ} {β : Fin d → ℚ} {V_eff : ℤ}
    (hV_eff : ((congEffDepth n p * h * Δ : ℕ) : ℤ) ≤ V_eff)
    (htilde_lin : ∀ lam ∈ S, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℚ))
    (hα_val : ∀ lam ∈ S, ValGe p (congEffDepth n p : ℤ) (∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (htilde_val : ∀ lam ∈ S, ValGe p (congEffDepth n p : ℤ) (tildeAlpha lam))
    (htilde_diff : ∀ lam ∈ S,
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (hcongr : ∀ lam ∈ S, ∀ m : ℕ,
      ValGe p ((S_log / 2 : ℕ) : ℤ)
        (truncExp S_log ((m : ℚ) * ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) -
          ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m))
    (harch : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T : ℝ) * Real.log (E_max : ℝ) +
      8 * (h : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
      ((congEffDepth n p * h * Δ / 8 : ℕ) : ℝ) * Real.log (p : ℝ))
    (hvan : ∀ s < h, ∀ τ ∈ simplexFinset d T, PhiLatPadicShift S c σ etaLat q ℓ k τ s = 0) :
    ∀ s < 2 * h, ∀ τ ∈ simplexFinset d (T - Δ), PhiLatPadicShift S c σ etaLat q ℓ k τ s = 0 := by
  intro s hs τ hτ
  have hp : p.Prime := Fact.out
  let k_eff := congEffDepth n p
  let M_cut : ℕ := h * Δ
  let m_s : ℕ := ℓ ^ k * s + aShift ℓ k
  have hk_eff_cond : (5 ≤ p → 1 ≤ k_eff) ∧ (¬ 5 ≤ p → 4 ≤ k_eff) :=
    ⟨fun _ => congEffDepth_ge_one n p,
     fun hlt => le_trans (by norm_num : 4 ≤ 80) (congEffDepth_ge_80_of_lt_5 hn hp hlt)⟩
  have hP_val := padic_hermite_eval_poly_valGe hn hh hΔ hΔT hℓ hS8 hSk hS_hd hS_khd hq
    hV_eff htilde_lin hα_val htilde_val htilde_diff hcongr hvan τ hτ (s : ℚ) (valGe_nat_zero s)
  have hdiff_val : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ)
      ((∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          truncExp M_cut ((((ℓ ^ k : ℕ) : ℚ) * (s : ℚ) + (aShift ℓ k : ℚ)) * tildeAlpha lam)) -
        PhiLatPadicShift S c σ etaLat q ℓ k τ s) := by
    dsimp only [PhiLatPadicShift]; rw [← Finset.sum_sub_distrib]
    refine valGe_sum fun lam hlam => ?_
    have hms_eq : (((ℓ ^ k : ℕ) : ℚ) * (s : ℚ) + (aShift ℓ k : ℚ)) = (m_s : ℚ) := by
      dsimp only [m_s]; push_cast; ring
    rw [hms_eq]
    have hrew : (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) * truncExp M_cut ((m_s : ℚ) * tildeAlpha lam) -
        (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s =
        (((c lam * ∏ j : Fin d, (etaLat lam j) ^ (τ j) : ℤ) : ℚ)) *
          (truncExp M_cut ((m_s : ℚ) * tildeAlpha lam) -
            ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s) := by push_cast; ring
    rw [hrew]
    let α_lam : ℚ := ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)
    have hm_tilde : ValGe p (k_eff : ℤ) ((m_s : ℚ) * tildeAlpha lam) := by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m_s) (htilde_val lam hlam)
    have hm_α : ValGe p (k_eff : ℤ) ((m_s : ℚ) * α_lam) := by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m_s) (hα_val lam hlam)
    have h1 : ValGe p ((3 * k_eff * M_cut / 4 : ℕ) : ℤ)
        (truncExp M_cut ((m_s : ℚ) * tildeAlpha lam) - truncExp S_log ((m_s : ℚ) * tildeAlpha lam)) := by
      simpa only [neg_sub] using valGe_neg (valGe_truncExp_sub_of_le_kEff hk_eff_cond (by omega) hm_tilde)
    have h2 : ValGe p V_eff
        (truncExp S_log ((m_s : ℚ) * tildeAlpha lam) - truncExp S_log ((m_s : ℚ) * α_lam)) := by
      have hd : ValGe p V_eff ((m_s : ℚ) * tildeAlpha lam - (m_s : ℚ) * α_lam) := by
        rw [← mul_sub]; simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m_s) (htilde_diff lam hlam)
      exact valGe_truncExp_sub_truncExp_of_kEff hk_eff_cond hm_tilde hm_α hd
    have h3 := hcongr lam hlam m_s
    have hsplit : truncExp M_cut ((m_s : ℚ) * tildeAlpha lam) - ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s =
        (truncExp M_cut ((m_s : ℚ) * tildeAlpha lam) - truncExp S_log ((m_s : ℚ) * tildeAlpha lam)) +
        (truncExp S_log ((m_s : ℚ) * tildeAlpha lam) - truncExp S_log ((m_s : ℚ) * α_lam)) +
        (truncExp S_log ((m_s : ℚ) * α_lam) - ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s) := by ring
    rw [hsplit]
    have hcomb : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ) _ :=
      valGe_add (valGe_add
        (valGe_mono (by
          dsimp only [M_cut]
          have heq1 : k_eff * h * Δ = k_eff * (h * Δ) := by ring
          have heq2 : 3 * k_eff * (h * Δ) = 3 * (k_eff * (h * Δ)) := by ring
          rw [heq1, heq2]; omega) h1)
        (valGe_mono (le_trans (by dsimp only [k_eff]; omega) hV_eff) h2))
        (valGe_mono (by dsimp only [k_eff]; omega) h3)
    simpa only [zero_add] using valGe_mul (valGe_int_zero _) hcomb
  have hPhi_val : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ) (PhiLatPadicShift S c σ etaLat q ℓ k τ s) := by
    have : PhiLatPadicShift S c σ etaLat q ℓ k τ s =
        (∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          truncExp M_cut ((((ℓ ^ k : ℕ) : ℚ) * (s : ℚ) + (aShift ℓ k : ℚ)) * tildeAlpha lam)) -
        ((∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          truncExp M_cut ((((ℓ ^ k : ℕ) : ℚ) * (s : ℚ) + (aShift ℓ k : ℚ)) * tildeAlpha lam)) -
          PhiLatPadicShift S c σ etaLat q ℓ k τ s) := by ring
    rw [this]; exact valGe_sub hP_val hdiff_val
  obtain ⟨I, hI_eq, hI_abs⟩ := QshiftL_mul_PhiLatPadicShift_int hℓ hq2 hw_log hσ hL_max hC hE τ s
  have hI_val : ValGe p ((k_eff * h * Δ / 8 : ℕ) : ℤ) (I : ℚ) := by
    rw [← hI_eq]; simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) (QshiftL q L_max s)) hPhi_val
  have hI_zero : I = 0 := by
    by_contra hI_ne
    have hlb : (p : ℝ) ^ (k_eff * h * Δ / 8) ≤ |(I : ℝ)| := (pow_le_abs_of_valGe_int hI_val).resolve_left hI_ne
    have hτ_le : ∑ j : Fin d, τ j ≤ T := le_trans (mem_simplexFinset.mp hτ) (Nat.sub_le T Δ)
    have hE_pow : (E_max : ℝ) ^ (∑ j : Fin d, τ j) ≤ (E_max : ℝ) ^ T :=
      pow_le_pow_right₀ (by exact_mod_cast hE_pos) hτ_le
    have hW_nn : 0 ≤ ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hs1_le : (s : ℝ) + 1 ≤ 2 * (h : ℝ) := by exact_mod_cast (by omega : s + 1 ≤ 2 * h)
    have hexp_le : Real.exp (4 * ((s : ℝ) + 1) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) ≤
        Real.exp (8 * (h : ℝ) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hs1_le, hW_nn])
    have hub : |(I : ℝ)| ≤ (S.card : ℝ) * (C_coef : ℝ) * (E_max : ℝ) ^ T *
        Real.exp (8 * (h : ℝ) * ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) :=
      le_trans hI_abs (mul_le_mul (mul_le_mul_of_nonneg_left hE_pow (by positivity)) hexp_le
        (Real.exp_pos _).le (by positivity))
    have hcomb := le_trans hlb hub
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlog := Real.log_le_log (pow_pos hp_pos _) hcomb
    have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
    have hC_pos_r : (0 : ℝ) < (C_coef : ℝ) := by exact_mod_cast hC_pos
    have hE_pos_r : (0 : ℝ) < (E_max : ℝ) := by exact_mod_cast hE_pos
    rw [Real.log_pow,
        Real.log_mul (mul_pos (mul_pos hS_pos_r hC_pos_r) (pow_pos hE_pos_r T)).ne' (Real.exp_pos _).ne',
        Real.log_mul (mul_pos hS_pos_r hC_pos_r).ne' (pow_pos hE_pos_r T).ne',
        Real.log_mul hS_pos_r.ne' hC_pos_r.ne', Real.log_pow, Real.log_exp] at hlog
    linarith only [hlog, harch]
  have hQ_ne : (QshiftL q L_max s : ℚ) ≠ 0 := by
    dsimp only [QshiftL]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by have := hq2 i; omega))
  rw [hI_zero, Int.cast_zero] at hI_eq
  exact (mul_eq_zero.mp hI_eq).resolve_left hQ_ne

/-- **정리 48.6 (`padic_phase1_shift_iterate`)**:
통합 이동·부호 `PhiLatPadicShift`에 대한 `R`회 반복 배가 `(H₀, T₀) → (2^R * H₀, T₀ - R * Δ)`! -/
theorem padic_phase1_shift_iterate {n d p S_log H₀ Δ T₀ C_coef E_max ℓ k : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hH₀ : 16 ≤ H₀) (hΔ : 1 ≤ Δ) (hℓ : 2 ≤ ℓ)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i) (hq : ∀ i, ¬ p ∣ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {S : Finset (Fin n → ℤ)} {c σ : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (hσ : ∀ lam ∈ S, σ lam = 1 ∨ σ lam = -1)
    (hL_max : ∀ lam ∈ S, ∀ i, ℓ ^ k * (lam i).natAbs ≤ 2 * L_max i)
    (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (hS_pos : 1 ≤ S.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    {tildeAlpha : (Fin n → ℤ) → ℚ} {β : Fin d → ℚ} {V_eff : ℤ}
    (htilde_lin : ∀ lam ∈ S, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℚ))
    (hα_val : ∀ lam ∈ S, ValGe p (congEffDepth n p : ℤ) (∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (htilde_val : ∀ lam ∈ S, ValGe p (congEffDepth n p : ℤ) (tildeAlpha lam))
    (htilde_diff : ∀ lam ∈ S,
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (hcongr : ∀ lam ∈ S, ∀ m : ℕ,
      ValGe p ((S_log / 2 : ℕ) : ℤ)
        (truncExp S_log ((m : ℚ) * ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) -
          ((σ lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m))
    (R : ℕ) (hRΔ : R * Δ ≤ T₀)
    (hS_hd : 2 * (2 ^ R * H₀ * Δ) ≤ S_log)
    (hS_khd : 2 * (congEffDepth n p * (2 ^ R * H₀) * Δ) ≤ S_log)
    (hV_eff : ((congEffDepth n p * (2 ^ R * H₀) * Δ : ℕ) : ℤ) ≤ V_eff)
    (harch_const : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) <
      (congEffDepth n p * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32)
    (harch_lin : 8 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
      (congEffDepth n p * Δ : ℝ) * Real.log (p : ℝ) / 32)
    (hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLatPadicShift S c σ etaLat q ℓ k τ s = 0) :
    ∀ s < 2 ^ R * H₀, ∀ τ ∈ simplexFinset d (T₀ - R * Δ), PhiLatPadicShift S c σ etaLat q ℓ k τ s = 0 := by
  induction R with
  | zero => simpa using hvan₀
  | succ r ih =>
    have hp : p.Prime := Fact.out
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hpow_le : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ r)
    have hpow_mul : 2 ^ r * H₀ ≤ 2 ^ (r + 1) * H₀ := Nat.mul_le_mul_right H₀ hpow_le
    have hhd_le : 2 ^ r * H₀ * Δ ≤ 2 ^ (r + 1) * H₀ * Δ := Nat.mul_le_mul_right Δ hpow_mul
    have hkhd_le : congEffDepth n p * (2 ^ r * H₀) * Δ ≤ congEffDepth n p * (2 ^ (r + 1) * H₀) * Δ :=
      Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left _ hpow_mul)
    have hrΔ_le : r * Δ ≤ (r + 1) * Δ := Nat.mul_le_mul_right Δ (Nat.le_succ r)
    have hvan_r := ih (le_trans hrΔ_le hRΔ) (by omega) (by omega) (le_trans (by exact_mod_cast hkhd_le) hV_eff)
    have h2r_ge : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have hhr : 16 ≤ 2 ^ r * H₀ := by have := Nat.mul_le_mul_right H₀ h2r_ge; omega
    have harch_r : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + ((T₀ - r * Δ : ℕ) : ℝ) * Real.log (E_max : ℝ) +
        8 * ((2 ^ r * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
        ((congEffDepth n p * (2 ^ r * H₀) * Δ / 8 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      have hE_ge1 : (1 : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hE_pos
      have hT_le : ((T₀ - r * Δ : ℕ) : ℝ) * Real.log (E_max : ℝ) ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T₀ (r * Δ)) (Real.log_nonneg hE_ge1)
      have hconst_r : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + ((T₀ - r * Δ : ℕ) : ℝ) * Real.log (E_max : ℝ) <
          (congEffDepth n p * (2 ^ r * H₀) * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
        have hke_nn : 0 ≤ (congEffDepth n p : ℝ) * (Δ : ℝ) * Real.log (p : ℝ) / 32 := by positivity
        have hH_le : (H₀ : ℝ) ≤ ((2 ^ r * H₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left H₀ h2r_ge
        have hmul := mul_le_mul_of_nonneg_left hH_le hke_nn
        have h1 : (congEffDepth n p * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32 ≤
            (congEffDepth n p * (2 ^ r * H₀) * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
          push_cast at hmul ⊢; linarith only [hmul]
        linarith only [hT_le, harch_const, h1]
      have hlin_r : 8 * ((2 ^ r * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
          (congEffDepth n p * (2 ^ r * H₀) * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
        have hhr_pos : (0 : ℝ) < ((2 ^ r * H₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ r * H₀)
        have hmul := mul_lt_mul_of_pos_left harch_lin hhr_pos
        push_cast at hmul ⊢; linarith only [hmul]
      have hdiv_ge : (congEffDepth n p * (2 ^ r * H₀) * Δ : ℝ) / 16 ≤
          ((congEffDepth n p * (2 ^ r * H₀) * Δ / 8 : ℕ) : ℝ) := by
        have hke1 : 1 ≤ congEffDepth n p := congEffDepth_ge_one n p
        have hbig : 16 ≤ congEffDepth n p * (2 ^ r * H₀) * Δ := by
          have ha : 16 ≤ congEffDepth n p * (2 ^ r * H₀) := le_trans hhr (Nat.le_mul_of_pos_left _ hke1)
          exact le_trans ha (Nat.le_mul_of_pos_right _ hΔ)
        have hnat : congEffDepth n p * (2 ^ r * H₀) * Δ ≤ 16 * (congEffDepth n p * (2 ^ r * H₀) * Δ / 8) := by omega
        have hcast : ((congEffDepth n p * (2 ^ r * H₀) * Δ : ℕ) : ℝ) ≤
            16 * ((congEffDepth n p * (2 ^ r * H₀) * Δ / 8 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast; linarith only [hcast]
      have hdiv_log := mul_le_mul_of_nonneg_right hdiv_ge hlogp.le
      linarith only [hconst_r, hlin_r, hdiv_log]
    have hstep := padic_phase1_shift_double_step hn hhr hΔ
      (by have h1 : (r + 1) * Δ = r * Δ + Δ := by { ring }; omega : Δ ≤ T₀ - r * Δ) hℓ
      hS8 hSk (by omega) (by omega) hq2 hq hw_log hσ hL_max hC hE hS_pos hC_pos hE_pos
      (le_trans (by exact_mod_cast hkhd_le) hV_eff) htilde_lin hα_val htilde_val htilde_diff hcongr
      harch_r hvan_r
    intro s hs τ hτ
    have hs' : s < 2 * (2 ^ r * H₀) := by
      have : 2 ^ (r + 1) * H₀ = 2 * (2 ^ r * H₀) := by ring
      omega
    have hτ' : τ ∈ simplexFinset d ((T₀ - r * Δ) - Δ) := by
      have : T₀ - (r + 1) * Δ = (T₀ - r * Δ) - Δ := by rw [Nat.sub_sub]; congr 1; ring
      rwa [← this]
    exact hstep s hs' τ hτ'

end ShiftedPadicPhase1

/-! ## Section 3: 반복 $p$-진 Kummer–Besicovitch 축소 ($p \ge 3$ 이등분 및 $p = 2$ 삼등분) -/

section PadicKummerHalving

/-- 보조: `ValGe p 0 x`인 임의의 유리수 `x : ℚ`와 `M : ℕ`에 대해
`ValGe p M ((x_int : ℚ) - x)`인 정수 `x_int : ℤ`가 존재한다 (Bézout 정수 근사!). -/
lemma exists_int_valGe_sub {p M : ℕ} [Fact p.Prime] {x : ℚ} (hx0 : ValGe p 0 x) :
    ∃ x_int : ℤ, ValGe p (M : ℤ) ((x_int : ℚ) - x) := by
  have hp : p.Prime := Fact.out
  by_cases hx_zero : x = 0
  · exact ⟨0, by rw [hx_zero]; simp [ValGe]⟩
  · have hden_ndvd : ¬ p ∣ x.den := by
      intro hd
      have h1 : 1 ≤ multiplicity p x.den := by
        rw [← Nat.factorization_def x.den hp]; exact (hp.dvd_iff_one_le_factorization x.den_nz).mp hd
      have hnum_cop : ¬ p ∣ x.num.natAbs := fun hn => hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hn hd)
      have hnum0 : multiplicity p x.num.natAbs = 0 := multiplicity_eq_zero_of_not_dvd hnum_cop
      rcases hx0 with h0 | hval
      · exact hx_zero h0
      · have hnum_ne : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hx_zero)
        have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
        have hsplit : padicValRat p x = (padicValInt p x.num : ℤ) - (multiplicity p x.den : ℤ) := by
          conv_lhs => rw [← Rat.num_div_den x]
          rw [padicValRat.div hnum_ne hden_ne, padicValRat.of_int, padicValRat.of_nat]
        rw [hsplit, padicValInt, hnum0] at hval; omega
    have hcop_den : IsCoprime (x.den : ℤ) ((p : ℤ) ^ M) := by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hp_int.coprime_iff_not_dvd.mpr fun hd => hden_ndvd (Int.ofNat_dvd.mp hd)).symm.pow_right
    obtain ⟨u, v, huv⟩ := hcop_den
    refine ⟨x.num * u, ?_⟩
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hrew : ((x.num * u : ℤ) : ℚ) - x =
        ((-(x.num * v) * (p : ℤ) ^ M : ℤ) : ℚ) / (x.den : ℚ) := by
      conv_lhs => arg 2; rw [← Rat.num_div_den x]
      have huv_q : (x.den : ℚ) * (u : ℚ) + (p : ℚ) ^ M * (v : ℚ) = 1 := by
        have := congrArg (Int.cast : ℤ → ℚ) huv; push_cast at this; linarith only [this]
      push_cast
      rw [eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
      linear_combination (x.num : ℚ) * huv_q
    rw [hrew]
    exact valGe_div_nat_of_not_dvd (valGe_int_of_dvd ⟨-(x.num * v), by ring⟩) hden_ndvd

/-- 보조: 정수 `I : ℤ`가 `ValGe p M (I : ℚ)`를 만족하면 `(p : ℤ) ^ M ∣ I`! -/
lemma int_pow_dvd_of_valGe_int {p M : ℕ} [Fact p.Prime] {I : ℤ}
    (hval : ValGe p (M : ℤ) (I : ℚ)) : ((p : ℤ) ^ M) ∣ I := by
  have hp : p.Prime := Fact.out
  by_cases hI0 : I = 0
  · rw [hI0]; exact dvd_zero _
  · rcases hval with h0 | hv
    · exact absurd (Int.cast_eq_zero.mp h0) hI0
    · rw [padicValRat.of_int, padicValInt] at hv
      have hM_le : M ≤ multiplicity p I.natAbs := by exact_mod_cast hv
      have hnat_dvd : p ^ M ∣ I.natAbs :=
        dvd_trans (Nat.pow_dvd_pow p hM_le) (pow_multiplicity_dvd p I.natAbs)
      have h1 : ((p : ℤ) ^ M).natAbs ∣ I.natAbs := by simpa only [Int.natAbs_pow, Int.natAbs_natCast] using hnat_dvd
      exact Int.natAbs_dvd_natAbs.mp h1

/-- 일반 다변수 이항 역전 보조정리 (`ℓ ≥ 1`, `ℓ = 2` 및 `ℓ = 3` 통합!):
`∑_{x ∈ T} g(x) * ∏_j (u_j + ℓ * v_j(x))^{τ_j} = 0`이 모든 `|τ| ≤ M`에서 성립하면,
`∑_{x ∈ T} g(x) * ∏_j v_j(x)^{σ_j} = 0`도 모든 `|σ| ≤ M`에서 성립한다! -/
lemma multivar_binomial_shift_cancel_gen {ι : Type*} {d M ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (T : Finset ι) (g : ι → ℚ) (u : Fin d → ℚ) (v : ι → Fin d → ℚ)
    (hvan : ∀ τ ∈ simplexFinset d M,
      ∑ x ∈ T, g x * (∏ j : Fin d, (u j + (ℓ : ℚ) * v x j) ^ (τ j)) = 0) :
    ∀ σ ∈ simplexFinset d M,
      ∑ x ∈ T, g x * (∏ j : Fin d, (v x j) ^ (σ j)) = 0 := by
  suffices h : ∀ N ≤ M, ∀ σ : Fin d → ℕ, (∑ j : Fin d, σ j) = N →
      ∑ x ∈ T, g x * (∏ j : Fin d, (v x j) ^ (σ j)) = 0 by
    intro σ hσ; exact h (∑ j : Fin d, σ j) (mem_simplexFinset.mp hσ) σ rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hNM σ hσ_sum
    have hexpand : ∀ x : ι,
        ∏ j : Fin d, (u j + (ℓ : ℚ) * v x j) ^ (σ j) =
          (ℓ : ℚ) ^ N * (∏ j : Fin d, (v x j) ^ (σ j)) +
          ∑ τ ∈ (Fintype.piFinset fun j : Fin d => Finset.range (σ j + 1)).erase σ,
            (∏ j : Fin d, ((σ j).choose (τ j) : ℚ) * (u j) ^ (σ j - τ j) * (ℓ : ℚ) ^ (τ j)) *
              (∏ j : Fin d, (v x j) ^ (τ j)) := fun x => by
      have hbin : ∀ j : Fin d, (u j + (ℓ : ℚ) * v x j) ^ (σ j) =
          ∑ t ∈ Finset.range (σ j + 1),
            ((σ j).choose t : ℚ) * (u j) ^ (σ j - t) * (ℓ : ℚ) ^ t * (v x j) ^ t := fun j => by
        rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun t _ => by rw [mul_pow]; ring
      have hfull : ∏ j : Fin d, (u j + (ℓ : ℚ) * v x j) ^ (σ j) =
          ∑ τ ∈ Fintype.piFinset (fun j : Fin d => Finset.range (σ j + 1)),
            (∏ j : Fin d, ((σ j).choose (τ j) : ℚ) * (u j) ^ (σ j - τ j) * (ℓ : ℚ) ^ (τ j)) *
              (∏ j : Fin d, (v x j) ^ (τ j)) := by
        simp_rw [hbin]; rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun τ _ => by rw [← Finset.prod_mul_distrib]
      rw [hfull]
      have hσ_mem : σ ∈ Fintype.piFinset (fun j : Fin d => Finset.range (σ j + 1)) :=
        Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (Nat.lt_succ_self _)
      rw [← Finset.add_sum_erase _ _ hσ_mem]; congr 1
      have htop : ∏ j : Fin d, ((σ j).choose (σ j) : ℚ) * (u j) ^ (σ j - σ j) * (ℓ : ℚ) ^ (σ j) =
          (ℓ : ℚ) ^ N := by
        have h1 : ∀ j : Fin d, ((σ j).choose (σ j) : ℚ) * (u j) ^ (σ j - σ j) * (ℓ : ℚ) ^ (σ j) =
            (ℓ : ℚ) ^ (σ j) := fun j => by simp
        simp_rw [h1, Finset.prod_pow_eq_pow_sum, hσ_sum]
      rw [htop]
    have h0 := hvan σ (mem_simplexFinset.mpr (by omega))
    have hsplit : ∑ x ∈ T, g x * (∏ j : Fin d, (u j + (ℓ : ℚ) * v x j) ^ (σ j)) =
        (ℓ : ℚ) ^ N * (∑ x ∈ T, g x * (∏ j : Fin d, (v x j) ^ (σ j))) +
        ∑ τ ∈ (Fintype.piFinset fun j : Fin d => Finset.range (σ j + 1)).erase σ,
          (∏ j : Fin d, ((σ j).choose (τ j) : ℚ) * (u j) ^ (σ j - τ j) * (ℓ : ℚ) ^ (τ j)) *
            (∑ x ∈ T, g x * (∏ j : Fin d, (v x j) ^ (τ j))) := by
      simp_rw [hexpand, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun x _ => by ring
    have hlower : ∑ τ ∈ (Fintype.piFinset fun j : Fin d => Finset.range (σ j + 1)).erase σ,
          (∏ j : Fin d, ((σ j).choose (τ j) : ℚ) * (u j) ^ (σ j - τ j) * (ℓ : ℚ) ^ (τ j)) *
            (∑ x ∈ T, g x * (∏ j : Fin d, (v x j) ^ (τ j))) = 0 := by
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have hτ_ne : τ ≠ σ := Finset.ne_of_mem_erase hτ
      have hτ_le : ∀ j, τ j ≤ σ j := fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_of_mem_erase hτ) j))
      have hτ_lt : ∑ j : Fin d, τ j < N := by
        rw [← hσ_sum]
        refine Finset.sum_lt_sum (fun j _ => hτ_le j) ?_
        by_contra hall; push Not at hall; apply hτ_ne; funext j
        have h1 := hτ_le j; have h2 := hall j (Finset.mem_univ j); omega
      rw [ih (∑ j : Fin d, τ j) hτ_lt (by omega) τ rfl, mul_zero]
    rw [hsplit, hlower, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero N (Nat.cast_ne_zero.mpr (by omega)))

/-- 보조: 홀수 소수 `p ≥ 3`에서 `signedRadMat q C`의 행렬식 절댓값 상계 (고유값 곱 직접 상계, `L_max i = 0`인 대형 소수 자동 소거!). -/
lemma signedRadMat_det_abs_le {n : ℕ} {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {C : SignedIdx n → ℤ} {M_C : ℝ} (hMC_pos : 1 ≤ M_C)
    (hC_bd : ∀ α : SignedIdx n, |(C α : ℝ)| ≤ M_C)
    (hC_zero : ∀ α : SignedIdx n, ∀ i : Fin n, L_max i = 0 → (α.2 i).val ≠ 0 → C α = 0) :
    |((signedRadMat q C).det : ℝ)| ≤
      ((2 : ℝ) ^ (n + 1) * M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) ^ (2 ^ (n + 1)) := by
  have hdetC := signedRadMat_det_eq_prod_complex (fun i => (by have := hq2 i; omega : 0 < q i)) C
  have habs_eq : |((signedRadMat q C).det : ℝ)| = ‖((signedRadMat q C).det : ℂ)‖ :=
    (Complex.norm_intCast _).symm
  rw [habs_eq, hdetC, norm_prod]
  have hcard : Fintype.card (SignedIdx n) = 2 ^ (n + 1) := by
    simp only [SignedIdx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ']
  have heig : ∀ s : SignedIdx n, ‖signedRadEigenval q C s‖ ≤
      (2 : ℝ) ^ (n + 1) * M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := fun s => by
    dsimp only [signedRadEigenval]
    calc ‖∑ α : SignedIdx n, (C α : ℂ) * ((((-1 : ℂ) ^ s.1.val * Complex.I) ^ α.1.val) *
            ∏ j : Fin n, (((-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) ^ (α.2 j).val))‖
        ≤ ∑ α : SignedIdx n, ‖(C α : ℂ) * ((((-1 : ℂ) ^ s.1.val * Complex.I) ^ α.1.val) *
            ∏ j : Fin n, (((-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) ^ (α.2 j).val))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _α : SignedIdx n, (M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) := by
          refine Finset.sum_le_sum fun α _ => ?_
          by_cases hC0 : C α = 0
          · rw [hC0, Int.cast_zero, zero_mul, norm_zero]
            exact mul_nonneg (by linarith only [hMC_pos]) (Real.exp_pos _).le
          · rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_pow, norm_neg, norm_one,
                one_pow, Complex.norm_I, one_mul, one_pow, one_mul, norm_prod]
            have hC_norm : ‖(C α : ℂ)‖ ≤ M_C := by
              rw [Complex.norm_intCast]; exact hC_bd α
            have hprod_le : ∏ j : Fin n, ‖((-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) ^ (α.2 j).val‖ ≤
                Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
              rw [Real.exp_sum]
              gcongr with j _
              rw [norm_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
              have hq_pos : (0 : ℝ) < (q j : ℝ) := by have := hq2 j; exact_mod_cast (by omega : 0 < q j)
              have hq1 : (1 : ℝ) ≤ (q j : ℝ) := by have := hq2 j; exact_mod_cast (by omega : 1 ≤ q j)
              have hval : (α.2 j).val = 0 ∨ (α.2 j).val = 1 := by omega
              rcases hval with h0 | h1
              · rw [h0, pow_zero]
                exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              · have hLj_pos : 1 ≤ L_max j := by
                  by_contra h0'; push Not at h0'
                  exact hC0 (hC_zero α j (by omega) (by omega))
                have hsqrt_le : Real.sqrt (q j : ℝ) ≤ (q j : ℝ) := by
                  rw [Real.sqrt_le_left hq_pos.le]; nlinarith only [hq1]
                rw [h1, pow_one]
                calc Real.sqrt (q j : ℝ) ≤ (q j : ℝ) := hsqrt_le
                  _ = Real.exp (Real.log (q j : ℝ)) := (Real.exp_log hq_pos).symm
                  _ ≤ Real.exp ((w j : ℝ) * (L_max j : ℝ)) := by
                      refine Real.exp_le_exp.mpr ?_
                      have hLj1 : (1 : ℝ) ≤ (L_max j : ℝ) := by exact_mod_cast hLj_pos
                      have hw_nn : (0 : ℝ) ≤ (w j : ℝ) := Nat.cast_nonneg _
                      nlinarith only [hw_log j, hLj1, hw_nn]
            exact mul_le_mul hC_norm hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith only [hMC_pos])
      _ = (2 : ℝ) ^ (n + 1) * M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; push_cast; ring
  calc ∏ s : SignedIdx n, ‖signedRadEigenval q C s‖
      ≤ ∏ _s : SignedIdx n, ((2 : ℝ) ^ (n + 1) * M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) := by
        gcongr with s _; exact heig s
    _ = ((2 : ℝ) ^ (n + 1) * M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) ^ (2 ^ (n + 1)) := by
        rw [Finset.prod_const, Finset.card_univ, hcard]

/-- 보조: `radMat` (`ℓ = 3`)의 행렬식 절댓값 상계 (고유값 곱 직접 상계, `L_max i = 0` 자동 소거!). -/
lemma radMat3_det_abs_le {n : ℕ} {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {C : RadIdx n 3 → ℤ} {M_C : ℝ} (hMC_pos : 1 ≤ M_C)
    (hC_bd : ∀ ε : RadIdx n 3, |(C ε : ℝ)| ≤ M_C)
    (hC_zero : ∀ ε : RadIdx n 3, ∀ i : Fin n, L_max i = 0 → (ε i).val ≠ 0 → C ε = 0) :
    |((radMat (by norm_num : 0 < 3) q C).det : ℝ)| ≤
      ((3 : ℝ) ^ n * M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) ^ (3 ^ n) := by
  have hdetC := radMat_det_eq_prod_complex (by norm_num : 0 < 3) (fun i => (by have := hq2 i; omega : 0 < q i)) C
  have habs_eq : |((radMat (by norm_num : 0 < 3) q C).det : ℝ)| =
      ‖((radMat (by norm_num : 0 < 3) q C).det : ℂ)‖ :=
    (Complex.norm_intCast _).symm
  rw [habs_eq, hdetC, norm_prod]
  have hcard : Fintype.card (RadIdx n 3) = 3 ^ n := by
    simp [RadIdx, Fintype.card_fin]
  have hzeta_norm : ‖radZeta 3‖ = 1 := by
    dsimp only [radZeta]
    rw [show (2 : ℂ) * ↑Real.pi * Complex.I / (3 : ℕ) = (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have heig : ∀ a : RadIdx n 3, ‖radEigenval q C a‖ ≤
      (3 : ℝ) ^ n * M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := fun a => by
    dsimp only [radEigenval]
    calc ‖∑ ε : RadIdx n 3, (C ε : ℂ) *
            ∏ i : Fin n, (radZeta 3 ^ (a i).val * (((q i : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) ^ (ε i).val‖
        ≤ ∑ ε : RadIdx n 3, ‖(C ε : ℂ) *
            ∏ i : Fin n, (radZeta 3 ^ (a i).val * (((q i : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) ^ (ε i).val‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ε : RadIdx n 3, (M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) := by
          refine Finset.sum_le_sum fun ε _ => ?_
          by_cases hC0 : C ε = 0
          · rw [hC0, Int.cast_zero, zero_mul, norm_zero]
            exact mul_nonneg (by linarith only [hMC_pos]) (Real.exp_pos _).le
          · rw [norm_mul, norm_prod]
            have hC_norm : ‖(C ε : ℂ)‖ ≤ M_C := by rw [Complex.norm_intCast]; exact hC_bd ε
            have hprod_le : ∏ i : Fin n, ‖(radZeta 3 ^ (a i).val * (((q i : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) ^ (ε i).val‖ ≤
                Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
              rw [Real.exp_sum]
              gcongr with i _
              rw [norm_pow, norm_mul, norm_pow, hzeta_norm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
              have hq_pos : (0 : ℝ) < (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 0 < q i)
              have hq1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
              by_cases hε0 : (ε i).val = 0
              · rw [hε0, pow_zero]
                exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              · have hLi_pos : 1 ≤ L_max i := by
                  by_contra h0'; push Not at h0'
                  exact hC0 (hC_zero ε i (by omega) hε0)
                rw [abs_of_nonneg (Real.rpow_nonneg hq_pos.le _),
                    ← Real.rpow_natCast ((q i : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hq_pos.le]
                have hexp_le : (1 : ℝ) / 3 * ((ε i).val : ℝ) ≤ 1 := by
                  have hlt : ((ε i).val : ℝ) ≤ 2 := by exact_mod_cast (by omega : (ε i).val ≤ 2)
                  linarith only [hlt]
                calc (q i : ℝ) ^ ((1 : ℝ) / 3 * ((ε i).val : ℝ)) ≤ (q i : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hq1 hexp_le
                  _ = (q i : ℝ) := Real.rpow_one _
                  _ = Real.exp (Real.log (q i : ℝ)) := (Real.exp_log hq_pos).symm
                  _ ≤ Real.exp ((w i : ℝ) * (L_max i : ℝ)) := by
                      refine Real.exp_le_exp.mpr ?_
                      have hLi1 : (1 : ℝ) ≤ (L_max i : ℝ) := by exact_mod_cast hLi_pos
                      have hw_nn : (0 : ℝ) ≤ (w i : ℝ) := Nat.cast_nonneg _
                      nlinarith only [hw_log i, hLi1, hw_nn]
            exact mul_le_mul hC_norm hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith only [hMC_pos])
      _ = (3 : ℝ) ^ n * M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; push_cast; ring
  calc ∏ a : RadIdx n 3, ‖radEigenval q C a‖
      ≤ ∏ _a : RadIdx n 3, ((3 : ℝ) ^ n * M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) := by
        gcongr with a _; exact heig a
    _ = ((3 : ℝ) ^ n * M_C * Real.exp (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ))) ^ (3 ^ n) := by
        rw [Finset.prod_const, Finset.card_univ, hcard]

/-- 보조: `p ≥ 5` 및 `p ∈ {2, 3}` 통합 `truncExp S (a + b) ≡ truncExp S a * truncExp S b (mod p^(S/2))`! -/
lemma unified_truncExp_add_valGe {n p S : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hS : 8 ≤ S)
    {a b : ℚ} (ha : ValGe p (congEffDepth n p : ℤ) a) (hb : ValGe p (congEffDepth n p : ℤ) b) :
    ValGe p ((S / 2 : ℕ) : ℤ) (truncExp S a * truncExp S b - truncExp S (a + b)) := by
  have hp : p.Prime := Fact.out
  by_cases hp5 : 5 ≤ p
  · have ha1 : ValGe p 1 a := valGe_mono (by exact_mod_cast congEffDepth_ge_one n p) ha
    have hb1 : ValGe p 1 b := valGe_mono (by exact_mod_cast congEffDepth_ge_one n p) hb
    exact valGe_mono (by exact_mod_cast (by omega : S / 2 ≤ S - S / 4)) (valGe1_truncExp_add hp5 S ha1 hb1)
  · have hke80 := congEffDepth_ge_80_of_lt_5 hn hp hp5
    have ha3 : ValGe p 3 a := valGe_mono (by exact_mod_cast (by omega : 3 ≤ congEffDepth n p)) ha
    have hb3 : ValGe p 3 b := valGe_mono (by exact_mod_cast (by omega : 3 ≤ congEffDepth n p)) hb
    exact valGe_mono (by omega) (truncExp_add_valGe (p := p) S ha3 hb3)

/-- 보조: `p ≥ 5` 및 `p ∈ {2, 3}` 통합 `truncExp S a ^ r ≡ truncExp S (r * a) (mod p^(S/2))`! -/
lemma unified_truncExp_pow_valGe {n p S : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hS : 8 ≤ S)
    {a : ℚ} (ha : ValGe p (congEffDepth n p : ℤ) a) (r : ℕ) :
    ValGe p ((S / 2 : ℕ) : ℤ) (truncExp S a ^ r - truncExp S ((r : ℚ) * a)) := by
  have hp : p.Prime := Fact.out
  by_cases hp5 : 5 ≤ p
  · have ha1 : ValGe p 1 a := valGe_mono (by exact_mod_cast congEffDepth_ge_one n p) ha
    exact valGe_mono (by exact_mod_cast (by omega : S / 2 ≤ S - S / 4)) (valGe1_truncExp_pow hp5 S ha1 r)
  · have hke80 := congEffDepth_ge_80_of_lt_5 hn hp hp5
    have ha3 : ValGe p 3 a := valGe_mono (by exact_mod_cast (by omega : 3 ≤ congEffDepth n p)) ha
    exact valGe_mono (by omega) (truncExp_pow_valGe (p := p) S ha3 r)

/-- 보조: `p ≥ 5` 및 `p ∈ {2, 3}` 통합 `ValGe p 0 (truncExp S a)`! -/
lemma unified_truncExp_valGe_zero {n p S : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    {a : ℚ} (ha : ValGe p (congEffDepth n p : ℤ) a) :
    ValGe p 0 (truncExp S a) := by
  have hp : p.Prime := Fact.out
  by_cases hp5 : 5 ≤ p
  · exact valGe1_truncExp hp5 (valGe_mono (by exact_mod_cast congEffDepth_ge_one n p) ha) S
  · have hke80 := congEffDepth_ge_80_of_lt_5 hn hp hp5
    exact valGe_truncExp (p := p) (valGe_mono (by exact_mod_cast (by omega : 3 ≤ congEffDepth n p)) ha) S

/-- 보조: 홀수 소수 `p ≠ 2`에서 `ξ_lam = truncExp S_log ((1/2) * α_lam)`의 정수 근사 `ξ_int`와
`Zsqrtd g` 제곱근 `r_neg, r_i` 사이의 유일 부호 `sgn ∈ {1, -1}` 추출! -/
lemma signed_zsqrtd_half_root {n p S_log M g : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (hp2 : p ≠ 2)
    (hM1 : 1 ≤ M) (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log) (hMS : 2 * M ≤ S_log)
    (hg_nsq : ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p))
    {q : Fin n → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    {r_neg : Zsqrtd (g : ℤ)} {r : Fin n → Zsqrtd (g : ℤ)}
    (hr_neg : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (r_neg ^ 2 - (-1 : Zsqrtd (g : ℤ))))
    (hr : ∀ i : Fin n, (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (r i ^ 2 - (q i : Zsqrtd (g : ℤ))))
    {lam : Fin n → ℤ} (h2lam : ((2 : ℤ) • lam) ∈ congLattice p (congDepth n p) q hcop)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hσ_cong : ValGe p (congDepth n p : ℤ) ((σ : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (lam i)) - 1)) :
    let α_lam : ℚ := ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)
    let δ : Fin 2 := if σ = 1 then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩
    let μ : Fin n → ℤ := fun i => lam i / 2
    let ε : Fin n → Fin 2 := fun i => ⟨(lam i % 2).toNat, by omega⟩
    let Qp : ℤ := ∏ i : Fin n, (q i : ℤ) ^ (μ i).toNat
    let Qn : ℤ := ∏ i : Fin n, (q i : ℤ) ^ (-μ i).toNat
    ∃ (ξ_int sgn : ℤ), (sgn = 1 ∨ sgn = -1) ∧
      ValGe p (M : ℤ) ((ξ_int : ℚ) - truncExp S_log ((1 / 2 : ℚ) * α_lam)) ∧
      (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        ((ξ_int : Zsqrtd (g : ℤ)) * (Qn : Zsqrtd (g : ℤ)) -
         (sgn : Zsqrtd (g : ℤ)) * (Qp : Zsqrtd (g : ℤ)) *
           (r_neg ^ δ.val * ∏ i : Fin n, r i ^ (ε i).val)) := by
  intro α_lam δ μ ε Qp Qn
  have hp : p.Prime := Fact.out
  have h2_ndvd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hα_eff : ValGe p (congEffDepth n p : ℤ) α_lam := signed_congLog_valGe hp2 hS8 hSk hq hcop h2lam
  have hhalf_eff : ValGe p (congEffDepth n p : ℤ) ((1 / 2 : ℚ) * α_lam) := by
    have hdiv := valGe_div_nat_of_not_dvd hα_eff h2_ndvd
    have heq : (1 / 2 : ℚ) * α_lam = α_lam / ((2 : ℕ) : ℚ) := by push_cast; ring
    rwa [heq]
  have hξ0 : ValGe p 0 (truncExp S_log ((1 / 2 : ℚ) * α_lam)) :=
    unified_truncExp_valGe_zero hn hhalf_eff
  obtain ⟨ξ_int, hξ_int⟩ := exists_int_valGe_sub (p := p) (M := M) hξ0
  -- Show `p^M ∣ (ξ_int^2 * Qn^2 - σ * Qp^2 * ∏ q_i^(ε i))` in `ℤ`!
  have hξ_sq_rat : ValGe p (M : ℤ) ((ξ_int : ℚ) ^ 2 - (σ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) := by
    have h1 : ValGe p (M : ℤ) ((ξ_int : ℚ) ^ 2 - truncExp S_log ((1 / 2 : ℚ) * α_lam) ^ 2) := by
      have hfac : (ξ_int : ℚ) ^ 2 - truncExp S_log ((1 / 2 : ℚ) * α_lam) ^ 2 =
          ((ξ_int : ℚ) - truncExp S_log ((1 / 2 : ℚ) * α_lam)) *
          ((ξ_int : ℚ) + truncExp S_log ((1 / 2 : ℚ) * α_lam)) := by ring
      rw [hfac]; simpa only [add_zero] using valGe_mul hξ_int (valGe_add (valGe_int_zero _) hξ0)
    have h2 : ValGe p ((S_log / 2 : ℕ) : ℤ)
        (truncExp S_log ((1 / 2 : ℚ) * α_lam) ^ 2 - truncExp S_log α_lam) := by
      have h := unified_truncExp_pow_valGe hn hS8 hhalf_eff 2
      have heq : ((2 : ℕ) : ℚ) * ((1 / 2 : ℚ) * α_lam) = α_lam := by push_cast; ring
      rwa [heq] at h
    have h3 : ValGe p ((S_log / 2 : ℕ) : ℤ)
        (truncExp S_log α_lam - (σ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) := by
      have h := signed_truncExp_congr_prod hn hp2 hS8 hSk hq hcop h2lam hσ hσ_cong 1
      simpa only [Nat.cast_one, one_mul, pow_one] using h
    have hrew : (ξ_int : ℚ) ^ 2 - (σ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i) =
        ((ξ_int : ℚ) ^ 2 - truncExp S_log ((1 / 2 : ℚ) * α_lam) ^ 2) +
        (truncExp S_log ((1 / 2 : ℚ) * α_lam) ^ 2 - truncExp S_log α_lam) +
        (truncExp S_log α_lam - (σ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) := by ring
    rw [hrew]
    refine valGe_add (valGe_add h1 (valGe_mono (by omega) h2)) (valGe_mono (by omega) h3)
  have hprod_decomp : (Qn : ℚ) ^ 2 * (∏ i : Fin n, (q i : ℚ) ^ (lam i)) =
      (Qp : ℚ) ^ 2 * ∏ i : Fin n, (q i : ℚ) ^ (ε i).val := by
    dsimp only [Qp, Qn]
    push_cast; rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hq i (h0 ▸ dvd_zero p)
    rw [← zpow_natCast ((q i : ℚ) ^ (-μ i).toNat) 2, ← zpow_natCast ((q i : ℚ) ^ (μ i).toNat) 2,
        ← zpow_natCast (q i : ℚ) (-μ i).toNat, ← zpow_natCast (q i : ℚ) (μ i).toNat,
        ← zpow_natCast (q i : ℚ) (ε i).val, ← _root_.zpow_mul, ← _root_.zpow_mul,
        ← zpow_add₀ hqi_ne, ← zpow_add₀ hqi_ne]
    congr 1
    have hdivmod : 2 * μ i + ((ε i).val : ℤ) = lam i := by
      dsimp only [μ, ε]
      have h1 : 0 ≤ lam i % 2 := Int.emod_nonneg (lam i) (by norm_num)
      have h2 := Int.toNat_of_nonneg h1
      have h3 := Int.emod_add_mul_ediv (lam i) 2
      omega
    have hμ_split : ((μ i).toNat : ℤ) - ((-μ i).toNat : ℤ) = μ i := by omega
    push_cast; linarith only [hdivmod, hμ_split]
  have hsq_int_dvd : ((p : ℤ) ^ M) ∣
      (ξ_int ^ 2 * Qn ^ 2 - σ * Qp ^ 2 * ∏ i : Fin n, (q i : ℤ) ^ (ε i).val) := by
    apply int_pow_dvd_of_valGe_int
    have hrew : ((ξ_int ^ 2 * Qn ^ 2 - σ * Qp ^ 2 * ∏ i : Fin n, (q i : ℤ) ^ (ε i).val : ℤ) : ℚ) =
        (Qn : ℚ) ^ 2 * ((ξ_int : ℚ) ^ 2 - (σ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) := by
      push_cast; linear_combination (σ : ℚ) * hprod_decomp
    have hQn2 : ValGe p 0 ((Qn : ℚ) ^ 2) := by
      rw [← Int.cast_pow]; exact valGe_int_zero (Qn ^ 2)
    rw [hrew]; simpa only [zero_add] using valGe_mul hQn2 hξ_sq_rat
  -- Lift to `Zsqrtd g`: compare `u := ξ_int * Qn` and `v := Qp * r_neg^δ * ∏ r_i^(ε i)`!
  let u : Zsqrtd (g : ℤ) := (ξ_int : Zsqrtd (g : ℤ)) * (Qn : Zsqrtd (g : ℤ))
  let v : Zsqrtd (g : ℤ) := (Qp : Zsqrtd (g : ℤ)) * (r_neg ^ δ.val * ∏ i : Fin n, r i ^ (ε i).val)
  have hP_dvd_sq : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (u ^ 2 - v ^ 2) := by
    have hσ_eq : ((-1 : ℤ) ^ δ.val : Zsqrtd (g : ℤ)) = (σ : Zsqrtd (g : ℤ)) := by
      dsimp only [δ]; rcases hσ with rfl | rfl <;> simp
    have h1 : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        (u ^ 2 - (σ : Zsqrtd (g : ℤ)) * (Qp : Zsqrtd (g : ℤ)) ^ 2 * ∏ i : Fin n, (q i : Zsqrtd (g : ℤ)) ^ (ε i).val) := by
      rcases hsq_int_dvd with ⟨t, ht⟩
      refine ⟨(t : Zsqrtd (g : ℤ)), ?_⟩
      have hcast := congrArg (Int.cast : ℤ → Zsqrtd (g : ℤ)) ht
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_prod, Int.cast_natCast, u, mul_pow] using hcast
    have hrneg_pow : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        ((r_neg ^ δ.val) ^ 2 - (σ : Zsqrtd (g : ℤ))) := by
      dsimp only [δ]
      rcases hσ with rfl | rfl
      · simp
      · simpa using hr_neg
    have hprod_r : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        ((∏ i : Fin n, r i ^ (ε i).val) ^ 2 - ∏ i : Fin n, (q i : Zsqrtd (g : ℤ)) ^ (ε i).val) := by
      rw [← Finset.prod_pow]
      have hterm : ∀ i : Fin n, (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          ((r i ^ (ε i).val) ^ 2 - (q i : Zsqrtd (g : ℤ)) ^ (ε i).val) := fun i => by
        have hcases : (ε i).val = 0 ∨ (ε i).val = 1 := by omega
        rcases hcases with h0 | h1'
        · simp [h0]
        · simpa [h1'] using hr i
      have hprod_sub : ∀ (s : Finset (Fin n)) (a b : Fin n → Zsqrtd (g : ℤ)),
          (∀ i ∈ s, (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (a i - b i)) →
          (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _ _ _; simp
        | insert a t ha ihT =>
          intro f₁ f₂ hfg
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hrew : f₁ a * ∏ i ∈ t, f₁ i - f₂ a * ∏ i ∈ t, f₂ i =
              (f₁ a - f₂ a) * ∏ i ∈ t, f₁ i + f₂ a * (∏ i ∈ t, f₁ i - ∏ i ∈ t, f₂ i) := by ring
          rw [hrew]
          exact dvd_add (dvd_mul_of_dvd_left (hfg a (Finset.mem_insert_self a t)) _)
            (dvd_mul_of_dvd_right (ihT f₁ f₂ fun i hi => hfg i (Finset.mem_insert_of_mem hi)) _)
      exact hprod_sub Finset.univ _ _ fun i _ => hterm i
    have h2 : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        (v ^ 2 - (σ : Zsqrtd (g : ℤ)) * (Qp : Zsqrtd (g : ℤ)) ^ 2 * ∏ i : Fin n, (q i : Zsqrtd (g : ℤ)) ^ (ε i).val) := by
      have hrew : v ^ 2 - (σ : Zsqrtd (g : ℤ)) * (Qp : Zsqrtd (g : ℤ)) ^ 2 * ∏ i : Fin n, (q i : Zsqrtd (g : ℤ)) ^ (ε i).val =
          (Qp : Zsqrtd (g : ℤ)) ^ 2 * (((r_neg ^ δ.val) ^ 2 - (σ : Zsqrtd (g : ℤ))) * (∏ i : Fin n, r i ^ (ε i).val) ^ 2 +
            (σ : Zsqrtd (g : ℤ)) * ((∏ i : Fin n, r i ^ (ε i).val) ^ 2 - ∏ i : Fin n, (q i : Zsqrtd (g : ℤ)) ^ (ε i).val)) := by
        dsimp only [v]; ring
      rw [hrew]
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hrneg_pow _) (dvd_mul_of_dvd_right hprod_r _)) _
    have hrew : u ^ 2 - v ^ 2 =
        (u ^ 2 - (σ : Zsqrtd (g : ℤ)) * (Qp : Zsqrtd (g : ℤ)) ^ 2 * ∏ i : Fin n, (q i : Zsqrtd (g : ℤ)) ^ (ε i).val) -
        (v ^ 2 - (σ : Zsqrtd (g : ℤ)) * (Qp : Zsqrtd (g : ℤ)) ^ 2 * ∏ i : Fin n, (q i : Zsqrtd (g : ℤ)) ^ (ε i).val) := by ring
    rw [hrew]; exact dvd_sub h1 h2
  -- Show `p ∤ 2 * u` (since `ξ_int ≡ 1 (mod p)` and `p ∤ Qn`), hence NOT both `p ∣ u - v` and `p ∣ u + v`!
  have hu_ndvd : ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (2 * u) := by
    intro hd
    rw [zsqrtd_int_dvd_iff] at hd
    have hre : (2 * u).re = 2 * ξ_int * Qn := by
      dsimp only [u]; simp [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
    rw [hre] at hd
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h2z_ndvd : ¬ (p : ℤ) ∣ 2 := fun h => h2_ndvd (Int.ofNat_dvd.mp h)
    have hQn_ndvd : ¬ (p : ℤ) ∣ Qn := fun h => by
      have hnat : p ∣ ∏ i : Fin n, q i ^ (-μ i).toNat := Int.ofNat_dvd.mp (by simpa [Qn] using h)
      exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
        (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)) hnat
    have hξ_ndvd : ¬ (p : ℤ) ∣ ξ_int := fun h => by
      have hξ_sub1 : ValGe p 1 (truncExp S_log ((1 / 2 : ℚ) * α_lam) - 1) := by
        by_cases hp5 : 5 ≤ p
        · exact valGe1_truncExp_sub_one hp5 (by omega) (valGe_mono (by exact_mod_cast congEffDepth_ge_one n p) hhalf_eff)
        · have hke80 := congEffDepth_ge_80_of_lt_5 hn hp hp5
          have hk_cond : (5 ≤ p → 1 ≤ congEffDepth n p) ∧ (¬ 5 ≤ p → 4 ≤ congEffDepth n p) :=
            ⟨fun _ => congEffDepth_ge_one n p, fun _ => by omega⟩
          have hsub1 := valGe_truncExp_sub_of_le_kEff hk_cond (by omega : 1 ≤ S_log) hhalf_eff
          have ht1 : truncExp 1 ((1 / 2 : ℚ) * α_lam) = 1 := by simp [truncExp]
          rw [ht1] at hsub1
          refine valGe_mono ?_ hsub1; omega
      have h1 : ValGe p 1 ((ξ_int : ℚ) - 1) := by
        have : (ξ_int : ℚ) - 1 = ((ξ_int : ℚ) - truncExp S_log ((1 / 2 : ℚ) * α_lam)) +
            (truncExp S_log ((1 / 2 : ℚ) * α_lam) - 1) := by ring
        rw [this]; exact valGe_add (valGe_mono (by exact_mod_cast hM1) hξ_int) hξ_sub1
      have h1_val : ValGe p 1 (1 : ℚ) := by
        have : (1 : ℚ) = (ξ_int : ℚ) - ((ξ_int : ℚ) - 1) := by ring
        rw [this]; exact valGe_sub (valGe_int_of_dvd (by simpa using h)) h1
      rcases h1_val with h0 | hv
      · norm_num at h0
      · simp at hv
    have h2ξ : (p : ℤ) ∣ (2 * ξ_int) ∨ (p : ℤ) ∣ Qn := hp_int.dvd_or_dvd hd.1
    rcases h2ξ with h2ξ | hQn
    · exact (hp_int.dvd_or_dvd h2ξ).elim h2z_ndvd hξ_ndvd
    · exact hQn_ndvd hQn
  by_cases hplus : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u + v)
  · have hminus_ndvd : ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u - v) := fun hm =>
      hu_ndvd (by have h2u : 2 * u = (u + v) + (u - v) := by { ring }; rw [h2u]; exact dvd_add hplus hm)
    have hsq_neg : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (u ^ 2 - (-v) ^ 2) := by
      simpa only [neg_sq] using hP_dvd_sq
    have hres := zsqrtd_sq_sub_dvd_pow hp hg_nsq hsq_neg (by simpa only [sub_eq_add_neg] using hminus_ndvd)
    refine ⟨ξ_int, -1, Or.inr rfl, hξ_int, ?_⟩
    have hrew : (ξ_int : Zsqrtd (g : ℤ)) * (Qn : Zsqrtd (g : ℤ)) -
        ((-1 : ℤ) : Zsqrtd (g : ℤ)) * (Qp : Zsqrtd (g : ℤ)) * (r_neg ^ δ.val * ∏ i : Fin n, r i ^ (ε i).val) =
        u - (-v) := by dsimp only [u, v]; push_cast; ring
    rwa [hrew]
  · have hres := zsqrtd_sq_sub_dvd_pow hp hg_nsq hP_dvd_sq hplus
    refine ⟨ξ_int, 1, Or.inl rfl, hξ_int, ?_⟩
    have hrew : (ξ_int : Zsqrtd (g : ℤ)) * (Qn : Zsqrtd (g : ℤ)) -
        ((1 : ℤ) : Zsqrtd (g : ℤ)) * (Qp : Zsqrtd (g : ℤ)) * (r_neg ^ δ.val * ∏ i : Fin n, r i ^ (ε i).val) =
        u - v := by dsimp only [u, v]; push_cast; ring
    rwa [hrew]

set_option maxHeartbeats 800000 in
/-- **핵심 정리 48.7 (`padic_kummer_halving_step_odd` — 홀수 소수 $p \ge 3$ 1회 $p$-진 Kummer–Besicovitch 반감)**:
라운드 `k` 데이터 `(S_k, c_k, σ_k, z_k)`에서 `R_step = n + 4`회 배가 +
분수점 `s + 2^{-(k+1)}` Hermite 평가 + `signedRadMat` ($2^{n+1} \times 2^{n+1}$) 충돌을 통해
다음 라운드 `k + 1` 데이터 `(S_{k+1}, c_{k+1}, σ_{k+1}, z_{k+1})`을 구성한다! -/
theorem padic_kummer_halving_step_odd {n r_star d p S_log H₀ Δ T₀ T_curr C_coef E_max k : ℕ}
    [Fact p.Prime] (hn : 1 ≤ n) (hp2 : p ≠ 2) (hH₀ : 16 ≤ H₀) (hΔ : 1 ≤ Δ)
    (hT_le : T_curr ≤ T₀) (hstep_T : (n + 5) * Δ ≤ T_curr)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    (hS_hd : 2 * (2 ^ (n + 4) * H₀ * Δ) ≤ S_log)
    (hS_khd : 2 * (congEffDepth n p * (2 ^ (n + 4) * H₀) * Δ) ≤ S_log)
    {q L_max w : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hq_p : ∀ i, ¬ p ∣ q i) (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hsat : ∀ v : Fin n → ℤ, v ∈ congLattice p (congDepth n p) q hcop →
      (∃ c_q : Fin r_star → ℚ, ∀ i : Fin n, (v i : ℚ) = ∑ u : Fin r_star, c_q u * (A_star u i : ℚ)) →
      ∃ c : Fin r_star → ℤ, v = c ᵥ* A_star)
    (hA_mem : ∀ u : Fin r_star, A_star u ∈ congLattice p (congDepth n p) q hcop)
    {S₀ S_k : Finset (Fin n → ℤ)}
    (hS₀_span : ∀ lam ∈ S₀, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star)
    (hL_max_S₀ : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ L_max i)
    {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (heta_add : ∀ x y j, etaLat (x + y) j = etaLat x j + etaLat y j)
    (heta_smul : ∀ (m : ℤ) x j, etaLat (m • x) j = m * etaLat x j)
    (hE_S₀ : ∀ lam ∈ S₀, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    {tildeAlpha : (Fin n → ℤ) → ℚ} {β : Fin d → ℚ} {V_eff : ℤ}
    (hV_eff : ((congEffDepth n p * (2 ^ (n + 4) * H₀) * Δ : ℕ) : ℤ) ≤ V_eff)
    (htilde_lin : ∀ lam : Fin n → ℤ, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℚ))
    (htilde_diff : ∀ lam : Fin n → ℤ,
      (∃ c : Fin r_star → ℚ, ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ)) →
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (hS₀_pos : 1 ≤ S₀.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    (harch_const : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) +
      ((n + 1 : ℕ) : ℝ) * Real.log 2 < (congEffDepth n p * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32)
    (harch_lin : 8 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
      (congEffDepth n p * Δ : ℝ) * Real.log (p : ℝ) / 32)
    {c_k σ_k : (Fin n → ℤ) → ℤ} {z_k : Fin n → ℤ}
    (hSk_card : S_k.card ≤ S₀.card)
    (hSk_two_span : ∀ lam ∈ S_k, ∃ c : Fin r_star → ℤ, ((2 : ℤ) • lam) = c ᵥ* A_star)
    (hσk : ∀ lam ∈ S_k, σ_k lam = 1 ∨ σ_k lam = -1)
    (hσk_cong : ∀ lam ∈ S_k, ValGe p (congDepth n p : ℤ)
      ((σ_k lam : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (lam i)) - 1))
    (hck_nz : ∃ lam ∈ S_k, c_k lam ≠ 0)
    (hck_bd : ∀ lam ∈ S_k, |c_k lam| ≤ (C_coef : ℤ))
    (hzk : z_k = 0 ∨ -z_k ∈ S₀)
    (hSk_diff : ∀ lam ∈ S_k, ((2 ^ k : ℤ) • lam) - z_k ∈ S₀)
    (hvan_k : ∀ s < H₀, ∀ τ ∈ simplexFinset d T_curr, PhiLatPadicShift S_k c_k σ_k etaLat q 2 k τ s = 0) :
    ∃ (S_next : Finset (Fin n → ℤ)) (c_next σ_next : (Fin n → ℤ) → ℤ) (z_next : Fin n → ℤ),
      S_next.card ≤ S₀.card ∧
      (∀ lam ∈ S_next, ∃ c : Fin r_star → ℤ, ((2 : ℤ) • lam) = c ᵥ* A_star) ∧
      (∀ lam ∈ S_next, σ_next lam = 1 ∨ σ_next lam = -1) ∧
      (∀ lam ∈ S_next, ValGe p (congDepth n p : ℤ)
        ((σ_next lam : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (lam i)) - 1)) ∧
      (∃ lam ∈ S_next, c_next lam ≠ 0) ∧
      (∀ lam ∈ S_next, |c_next lam| ≤ (C_coef : ℤ)) ∧
      (z_next = 0 ∨ -z_next ∈ S₀) ∧
      (∀ lam ∈ S_next, ((2 ^ (k + 1) : ℤ) • lam) - z_next ∈ S₀) ∧
      (∀ s < H₀, ∀ τ ∈ simplexFinset d (T_curr - (n + 5) * Δ),
        PhiLatPadicShift S_next c_next σ_next etaLat q 2 (k + 1) τ s = 0) := by
  classical
  have hp : p.Prime := Fact.out
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hprime i).two_le
  have h2_ndvd : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  let k_eff := congEffDepth n p
  have hk_eff_cond : (5 ≤ p → 1 ≤ k_eff) ∧ (¬ 5 ≤ p → 4 ≤ k_eff) :=
    ⟨fun _ => congEffDepth_ge_one n p,
     fun hlt => le_trans (by norm_num : 4 ≤ 80) (congEffDepth_ge_80_of_lt_5 hn hp hlt)⟩
  -- Basic uniform bounds on `S_k` from `2^k • lam - z_k ∈ S₀`!
  have hSk_pos : 1 ≤ S_k.card := by rcases hck_nz with ⟨l0, hl0, _⟩; exact Finset.card_pos.mpr ⟨l0, hl0⟩
  have heta_zero : ∀ j, etaLat 0 j = 0 := fun j => by have := heta_smul 0 0 j; simpa using this
  have heta_neg : ∀ x j, etaLat (-x) j = -etaLat x j := fun x j => by have := heta_smul (-1) x j; simpa using this
  have hzk_L : ∀ i, (z_k i).natAbs ≤ L_max i := fun i => by
    rcases hzk with rfl | hneg
    · simp
    · simpa using hL_max_S₀ (-z_k) hneg i
  have hzk_E : ∀ j, |etaLat z_k j| ≤ (E_max : ℤ) := fun j => by
    rcases hzk with rfl | hneg
    · simp [heta_zero]
    · have := hE_S₀ (-z_k) hneg j; rwa [heta_neg, abs_neg] at this
  have hSk_L : ∀ lam ∈ S_k, ∀ i, 2 ^ k * (lam i).natAbs ≤ 2 * L_max i := fun lam hlam i => by
    let u := ((2 ^ k : ℤ) • lam) - z_k
    have hu_mem : u ∈ S₀ := hSk_diff lam hlam
    have heq : (2 ^ k : ℤ) * lam i = u i + z_k i := by dsimp only [u]; simp
    have hnat : 2 ^ k * (lam i).natAbs = ((2 ^ k : ℤ) * lam i).natAbs := by
      rw [Int.natAbs_mul, show ((2 ^ k : ℤ)).natAbs = 2 ^ k by exact_mod_cast Int.natAbs_natCast (2 ^ k)]
    rw [hnat, heq]
    exact le_trans (Int.natAbs_add_le _ _) (by have := hL_max_S₀ u hu_mem i; have := hzk_L i; omega)
  have hSk_E : ∀ lam ∈ S_k, ∀ j, |etaLat lam j| ≤ ((2 * E_max : ℕ) : ℤ) := fun lam hlam j => by
    let u := ((2 ^ k : ℤ) • lam) - z_k
    have hu_mem : u ∈ S₀ := hSk_diff lam hlam
    have hdecomp : (2 ^ k : ℤ) • lam = u + z_k := by dsimp only [u]; abel
    have h1 : (2 ^ k : ℤ) * etaLat lam j = etaLat u j + etaLat z_k j := by rw [← heta_smul, hdecomp, heta_add]
    have habs : |(2 ^ k : ℤ) * etaLat lam j| ≤ (2 * E_max : ℤ) := by
      rw [h1]; exact le_trans (abs_add_le _ _) (by have := hE_S₀ u hu_mem j; have := hzk_E j; omega)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 ^ k : ℤ))] at habs
    have h2k1 : (1 : ℤ) ≤ (2 ^ k : ℤ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    push_cast; nlinarith only [habs, h2k1, abs_nonneg (etaLat lam j)]
  have hSk_2cong : ∀ lam ∈ S_k, ((2 : ℤ) • lam) ∈ congLattice p (congDepth n p) q hcop := fun lam hlam => by
    rcases hSk_two_span lam hlam with ⟨c, hc⟩
    have hvec : c ᵥ* A_star = ∑ u : Fin r_star, c u • A_star u := by
      ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hc, hvec]
    exact (congLattice p (congDepth n p) q hcop).sum_mem fun u _ =>
      (congLattice p (congDepth n p) q hcop).smul_mem (c u) (hA_mem u)
  have hSk_rat : ∀ lam ∈ S_k, ∃ c : Fin r_star → ℚ,
      ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ) := fun lam hlam => by
    rcases hSk_two_span lam hlam with ⟨c, hc⟩
    refine ⟨fun u => (c u : ℚ) / 2, fun i => ?_⟩
    have hi := congrArg (Int.cast : ℤ → ℚ) (congrFun hc i)
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat, Matrix.vecMul, dotProduct,
      Int.cast_sum] at hi
    have hsum : ∑ u : Fin r_star, ((c u : ℚ) / 2) * (A_star u i : ℚ) =
        (∑ u : Fin r_star, (c u : ℚ) * (A_star u i : ℚ)) / 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsum, ← hi]; ring
  have hSk_α_val : ∀ lam ∈ S_k, ValGe p (k_eff : ℤ) (∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) :=
    fun lam hlam => signed_congLog_valGe hp2 hS8 hSk hq_p hcop (hSk_2cong lam hlam)
  have hSk_tilde_diff : ∀ lam ∈ S_k,
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) :=
    fun lam hlam => htilde_diff lam (hSk_rat lam hlam)
  have hke_le_V : (k_eff : ℤ) ≤ V_eff := by
    have h1 : 1 ≤ 2 ^ (n + 4) * H₀ * Δ :=
      Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ 2 (by norm_num)) (by omega)) hΔ
    have h2 : k_eff ≤ k_eff * (2 ^ (n + 4) * H₀) * Δ := by
      calc k_eff = k_eff * 1 := (mul_one _).symm
        _ ≤ k_eff * (2 ^ (n + 4) * H₀ * Δ) := Nat.mul_le_mul_left k_eff h1
        _ = k_eff * (2 ^ (n + 4) * H₀) * Δ := by ring
    exact le_trans (by exact_mod_cast h2) hV_eff
  have hSk_tilde_val : ∀ lam ∈ S_k, ValGe p (k_eff : ℤ) (tildeAlpha lam) := fun lam hlam => by
    have hrew : tildeAlpha lam =
        (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) +
        ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i) := by ring
    rw [hrew]; exact valGe_add (valGe_mono hke_le_V (hSk_tilde_diff lam hlam)) (hSk_α_val lam hlam)
  have hSk_congr : ∀ lam ∈ S_k, ∀ m : ℕ,
      ValGe p ((S_log / 2 : ℕ) : ℤ)
        (truncExp S_log ((m : ℚ) * ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) -
          ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m) := fun lam hlam m =>
    signed_truncExp_congr_prod hn hp2 hS8 hSk hq_p hcop (hSk_2cong lam hlam) (hσk lam hlam) (hσk_cong lam hlam) m
  -- Step 1: Run `R_step = n + 4` shifted p-adic Phase-1 doublings up to `H_big = 2^(n + 4) * H₀`!
  let R_step : ℕ := n + 4
  let H_big : ℕ := 2 ^ R_step * H₀
  let T_mid : ℕ := T_curr - R_step * Δ
  have hlogSk_le : Real.log (S_k.card : ℝ) ≤ Real.log (S₀.card : ℝ) :=
    Real.log_le_log (by exact_mod_cast hSk_pos) (by exact_mod_cast hSk_card)
  have hTcurr_logE : (T_curr : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) ≤ (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT_le)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * E_max)))
  have hvan_big : ∀ s < H_big, ∀ τ ∈ simplexFinset d T_mid,
      PhiLatPadicShift S_k c_k σ_k etaLat q 2 k τ s = 0 :=
    padic_phase1_shift_iterate hn hH₀ hΔ (by norm_num) hS8 hSk hq2 hq_p hw_log
      hσk hSk_L hck_bd hSk_E hSk_pos hC_pos (by omega)
      (fun lam _ => htilde_lin lam) hSk_α_val hSk_tilde_val hSk_tilde_diff hSk_congr
      R_step (by dsimp only [R_step]; have := Nat.mul_le_mul_right Δ (by omega : n + 4 ≤ n + 5); omega)
      hS_hd hS_khd hV_eff
      (by
        have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
        linarith only [hlogSk_le, hTcurr_logE, harch_const, hnn])
      harch_lin hvan_k
  -- Step 2: Prepare `Zsqrtd g` square roots mod `p ^ M_padic` and per-`lam` signs `sgn_lam`!
  let M_padic : ℕ := k_eff * H_big * Δ / 8
  have hHbig_ge16 : 16 ≤ H_big := le_trans hH₀ (Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow _ 2 (by norm_num)))
  have hM_padic_pos : 1 ≤ M_padic := by
    have hke1 : 1 ≤ k_eff := congEffDepth_ge_one n p
    have ha : 16 ≤ k_eff * H_big := le_trans hHbig_ge16 (Nat.le_mul_of_pos_left H_big hke1)
    have hb : 16 ≤ k_eff * H_big * Δ := le_trans ha (Nat.le_mul_of_pos_right _ hΔ)
    dsimp only [M_padic]; omega
  obtain ⟨g, hg_ndvd, hg_nsq⟩ := exists_quad_nonresidue_nat hp hp2
  obtain ⟨r_neg, _, hr_neg⟩ := exists_zsqrtd_sq_root_mod hp hp2 hM_padic_pos hg_ndvd hg_nsq (a := -1)
    (fun h => hp.not_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp h)))
  have hr_ex : ∀ i : Fin n, ∃ r_i : Zsqrtd (g : ℤ),
      (((p : ℤ) ^ M_padic : ℤ) : Zsqrtd (g : ℤ)) ∣ (r_i ^ 2 - (q i : Zsqrtd (g : ℤ))) := fun i => by
    obtain ⟨r_i, _, hri⟩ := exists_zsqrtd_sq_root_mod hp hp2 hM_padic_pos hg_ndvd hg_nsq (a := (q i : ℤ))
      (fun h => hq_p i (Int.ofNat_dvd.mp h))
    exact ⟨r_i, by simpa only [Int.cast_natCast] using hri⟩
  choose r hr using hr_ex
  let α_idx : (Fin n → ℤ) → SignedIdx n := fun lam =>
    (if σ_k lam = 1 then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩,
     fun i => ⟨(lam i % 2).toNat, by omega⟩)
  let μ_vec : (Fin n → ℤ) → Fin n → ℤ := fun lam i => lam i / 2
  have hroot_ex : ∀ lam : Fin n → ℤ, ∃ p_pair : ℤ × ℤ,
      lam ∈ S_k → (p_pair.2 = 1 ∨ p_pair.2 = -1) ∧
      ValGe p (M_padic : ℤ) ((p_pair.1 : ℚ) -
        truncExp S_log ((1 / 2 : ℚ) * ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i))) ∧
      (((p : ℤ) ^ M_padic : ℤ) : Zsqrtd (g : ℤ)) ∣
        ((p_pair.1 : Zsqrtd (g : ℤ)) * ((∏ i : Fin n, (q i : ℤ) ^ (-μ_vec lam i).toNat : ℤ) : Zsqrtd (g : ℤ)) -
         (p_pair.2 : Zsqrtd (g : ℤ)) * ((∏ i : Fin n, (q i : ℤ) ^ (μ_vec lam i).toNat : ℤ) : Zsqrtd (g : ℤ)) *
           (r_neg ^ (α_idx lam).1.val * ∏ i : Fin n, r i ^ ((α_idx lam).2 i).val)) := fun lam => by
    by_cases hlam : lam ∈ S_k
    · obtain ⟨ξ_int, sgn, hsgn, hξ, hdvd⟩ := signed_zsqrtd_half_root hn hp2 hM_padic_pos hS8 hSk
        (by dsimp only [M_padic, H_big, R_step, k_eff]; omega) hg_nsq hq_p hcop hr_neg hr
        (hSk_2cong lam hlam) (hσk lam hlam) (hσk_cong lam hlam)
      exact ⟨(ξ_int, sgn), fun _ => ⟨hsgn, hξ, hdvd⟩⟩
    · exact ⟨(0, 1), fun h => absurd h hlam⟩
  choose root_pair hroot_pair using hroot_ex
  let ξ_int : (Fin n → ℤ) → ℤ := fun lam => (root_pair lam).1
  let sgn_k : (Fin n → ℤ) → ℤ := fun lam => (root_pair lam).2
  -- Step 3: For every `s < H₀` and `τ ∈ simplexFinset d (T_curr - (n + 5) * Δ)`, EVERY `SignedIdx n` class sum vanishes!
  have hT_mid_sub : T_mid - Δ = T_curr - (n + 5) * Δ := by
    dsimp only [T_mid, R_step]; rw [Nat.sub_sub]; congr 1; ring
  have hclass_van : ∀ s < H₀, ∀ τ ∈ simplexFinset d (T_curr - (n + 5) * Δ),
      ∀ α : SignedIdx n,
        ∑ lam ∈ S_k.filter (fun l => α_idx l = α),
          (sgn_k lam : ℚ) * (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ (2 ^ k * s + aShift 2 k) *
            (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) = 0 := by
    intro s hs τ hτ
    let m_s : ℕ := 2 ^ k * s + aShift 2 k
    let x_frac : ℚ := (s : ℚ) + 1 / ((2 ^ (k + 1) : ℕ) : ℚ)
    have hx_val0 : ValGe p 0 x_frac := by
      dsimp only [x_frac]
      refine valGe_add (valGe_nat_zero s) ?_
      exact valGe_div_nat_of_not_dvd (valGe_nat_zero 1) (fun hd => h2_ndvd (hp.dvd_of_dvd_pow hd))
    have hP_val := padic_hermite_eval_poly_valGe hn hHbig_ge16 hΔ
      (by dsimp only [T_mid, R_step]; have : (n + 4) * Δ + Δ = (n + 5) * Δ := by { ring }; omega : Δ ≤ T_mid) (by norm_num : 2 ≤ 2)
      hS8 hSk hS_hd hS_khd hq_p hV_eff (fun lam _ => htilde_lin lam)
      hSk_α_val hSk_tilde_val hSk_tilde_diff hSk_congr hvan_big τ (hT_mid_sub.symm ▸ hτ) x_frac hx_val0
    -- Compare `P.eval x_frac` with `∑ lam ∈ S_k, c_k lam * η^τ * (σ ∏ q^λ)^m_s * ξ_int lam`!
    have happrox_sum : ValGe p (M_padic : ℤ)
        (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ)) := by
      let M_cut := H_big * Δ
      have hdiff : ValGe p (M_padic : ℤ)
          ((∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              truncExp M_cut ((((2 ^ k : ℕ) : ℚ) * x_frac + (aShift 2 k : ℚ)) * tildeAlpha lam)) -
           (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ))) := by
        rw [← Finset.sum_sub_distrib]
        refine valGe_sum fun lam hlam => ?_
        have hcoeff_eq : (((2 ^ k : ℕ) : ℚ) * x_frac + (aShift 2 k : ℚ)) = (m_s : ℚ) + 1 / 2 := by
          dsimp only [x_frac, m_s]; push_cast; rw [pow_succ]; field_simp; ring
        rw [hcoeff_eq]
        let α_lam : ℚ := ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)
        have hms_half0 : ValGe p 0 ((m_s : ℚ) + 1 / 2) :=
          valGe_add (valGe_nat_zero m_s) (valGe_div_nat_of_not_dvd (valGe_nat_zero 1) h2_ndvd)
        have ha_t : ValGe p (k_eff : ℤ) (((m_s : ℚ) + 1 / 2) * tildeAlpha lam) := by
          simpa only [zero_add] using valGe_mul hms_half0 (hSk_tilde_val lam hlam)
        have ha_α : ValGe p (k_eff : ℤ) (((m_s : ℚ) + 1 / 2) * α_lam) := by
          simpa only [zero_add] using valGe_mul hms_half0 (hSk_α_val lam hlam)
        have hm_α : ValGe p (k_eff : ℤ) ((m_s : ℚ) * α_lam) := by
          simpa only [zero_add] using valGe_mul (valGe_nat_zero m_s) (hSk_α_val lam hlam)
        have hhalf_α : ValGe p (k_eff : ℤ) ((1 / 2 : ℚ) * α_lam) := by
          simpa only [zero_add, Nat.cast_one, Nat.cast_ofNat] using valGe_mul (valGe_div_nat_of_not_dvd (valGe_nat_zero 1) h2_ndvd) (hSk_α_val lam hlam)
        have h1 : ValGe p (M_padic : ℤ)
            (truncExp M_cut (((m_s : ℚ) + 1 / 2) * tildeAlpha lam) -
             truncExp S_log (((m_s : ℚ) + 1 / 2) * tildeAlpha lam)) := by
          have hsub := valGe_neg (valGe_truncExp_sub_of_le_kEff (M_cut := M_cut) (S := S_log) hk_eff_cond (by dsimp only [M_cut, H_big, R_step]; omega) ha_t)
          rw [neg_sub] at hsub
          refine valGe_mono ?_ hsub
          dsimp only [M_padic, M_cut]
          have heq1 : k_eff * H_big * Δ = k_eff * (H_big * Δ) := by ring
          have heq2 : 3 * k_eff * (H_big * Δ) = 3 * (k_eff * (H_big * Δ)) := by ring
          rw [heq1, heq2]; omega
        have h2 : ValGe p (M_padic : ℤ)
            (truncExp S_log (((m_s : ℚ) + 1 / 2) * tildeAlpha lam) -
             truncExp S_log (((m_s : ℚ) + 1 / 2) * α_lam)) := by
          have hsub_in : ValGe p V_eff (((m_s : ℚ) + 1 / 2) * tildeAlpha lam - ((m_s : ℚ) + 1 / 2) * α_lam) := by
            rw [← mul_sub]; simpa only [zero_add] using valGe_mul hms_half0 (hSk_tilde_diff lam hlam)
          refine valGe_mono (le_trans ?_ hV_eff) (valGe_truncExp_sub_truncExp_of_kEff hk_eff_cond ha_t ha_α hsub_in)
          dsimp only [M_padic, H_big, R_step, k_eff]; omega
        have h3 : ValGe p (M_padic : ℤ)
            (truncExp S_log (((m_s : ℚ) + 1 / 2) * α_lam) -
             truncExp S_log ((m_s : ℚ) * α_lam) * truncExp S_log ((1 / 2 : ℚ) * α_lam)) := by
          have hadd := valGe_neg (unified_truncExp_add_valGe hn hS8 hm_α hhalf_α)
          rw [neg_sub, ← add_mul] at hadd
          refine valGe_mono ?_ hadd
          dsimp only [M_padic, H_big, R_step, k_eff]; omega
        have h4 : ValGe p (M_padic : ℤ)
            (truncExp S_log ((m_s : ℚ) * α_lam) * truncExp S_log ((1 / 2 : ℚ) * α_lam) -
             ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ)) := by
          have hA := valGe_mono
            (show (M_padic : ℤ) ≤ ((S_log / 2 : ℕ) : ℤ) by dsimp only [M_padic, H_big, R_step, k_eff]; omega)
            (hSk_congr lam hlam m_s)
          have hB := valGe_neg (hroot_pair lam hlam).2.1
          rw [neg_sub] at hB
          have hB0 : ValGe p 0 (truncExp S_log ((1 / 2 : ℚ) * α_lam)) := unified_truncExp_valGe_zero hn hhalf_α
          have hP0 : ValGe p 0 (((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s) := by
            have hu1 : ValGe p 1 ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i) - 1) :=
              valGe_mono (by exact_mod_cast congDepth_pos n p) (hσk_cong lam hlam)
            have hu0 : ValGe p 0 ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) := by
              have : (σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i) =
                  ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i) - 1) + 1 := by ring
              rw [this]; exact valGe_add (valGe_mono (by norm_num) hu1) (valGe_int_zero 1)
            simpa only [mul_zero] using valGe_pow hu0 m_s
          have hrew : truncExp S_log ((m_s : ℚ) * α_lam) * truncExp S_log ((1 / 2 : ℚ) * α_lam) -
              ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ) =
              (truncExp S_log ((m_s : ℚ) * α_lam) - ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s) *
                truncExp S_log ((1 / 2 : ℚ) * α_lam) +
              ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
                (truncExp S_log ((1 / 2 : ℚ) * α_lam) - (ξ_int lam : ℚ)) := by ring
          rw [hrew]
          exact valGe_add (by simpa only [add_zero] using valGe_mul hA hB0)
            (by simpa only [zero_add] using valGe_mul hP0 hB)
        have htot : ValGe p (M_padic : ℤ)
            (truncExp M_cut (((m_s : ℚ) + 1 / 2) * tildeAlpha lam) -
             ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ)) := by
          have hrew : truncExp M_cut (((m_s : ℚ) + 1 / 2) * tildeAlpha lam) -
              ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ) =
              (truncExp M_cut (((m_s : ℚ) + 1 / 2) * tildeAlpha lam) - truncExp S_log (((m_s : ℚ) + 1 / 2) * tildeAlpha lam)) +
              (truncExp S_log (((m_s : ℚ) + 1 / 2) * tildeAlpha lam) - truncExp S_log (((m_s : ℚ) + 1 / 2) * α_lam)) +
              (truncExp S_log (((m_s : ℚ) + 1 / 2) * α_lam) - truncExp S_log ((m_s : ℚ) * α_lam) * truncExp S_log ((1 / 2 : ℚ) * α_lam)) +
              (truncExp S_log ((m_s : ℚ) * α_lam) * truncExp S_log ((1 / 2 : ℚ) * α_lam) -
                ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ)) := by ring
          rw [hrew]; exact valGe_add (valGe_add (valGe_add h1 h2) h3) h4
        have hpull : (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              truncExp M_cut (((m_s : ℚ) + 1 / 2) * tildeAlpha lam) -
            (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ) =
            (((c_k lam * ∏ j : Fin d, (etaLat lam j) ^ (τ j) : ℤ) : ℚ)) *
              (truncExp M_cut (((m_s : ℚ) + 1 / 2) * tildeAlpha lam) -
                ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ)) := by push_cast; ring
        rw [hpull]; simpa only [zero_add] using valGe_mul (valGe_int_zero _) htot
      have : (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ)) =
          (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            truncExp M_cut ((((2 ^ k : ℕ) : ℚ) * x_frac + (aShift 2 k : ℚ)) * tildeAlpha lam)) -
          ((∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            truncExp M_cut ((((2 ^ k : ℕ) : ℚ) * x_frac + (aShift 2 k : ℚ)) * tildeAlpha lam)) -
          (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ))) := by ring
      rw [this]; exact valGe_sub hP_val hdiff
    -- Clear denominators with `Q_half := ∏ i, q i ^ ((2 * s + 3) * L_max i)` and apply `signedRadMat`!
    let Q_half : ℕ := ∏ i : Fin n, q i ^ ((2 * s + 3) * L_max i)
    have hμ_le_L : ∀ lam ∈ S_k, ∀ i : Fin n, (μ_vec lam i).natAbs ≤ L_max i := fun lam hlam i => by
      have h1 : (lam i).natAbs ≤ 2 * L_max i := by
        have h2k1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have := hSk_L lam hlam i
        have := Nat.mul_le_mul_right (lam i).natAbs h2k1; omega
      dsimp only [μ_vec]; omega
    have hms_le : m_s ≤ (s + 1) * 2 ^ k := by
      have ha := aShift_le_pow (by norm_num : 2 ≤ 2) k
      dsimp only [m_s]; nlinarith only [ha]
    have hexp_half_nn : ∀ lam ∈ S_k, ∀ i : Fin n,
        0 ≤ (((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i := fun lam hlam i => by
      have hli : m_s * (lam i).natAbs ≤ 2 * (s + 1) * L_max i := by
        have h1 := Nat.mul_le_mul_right (lam i).natAbs hms_le
        have h2 := Nat.mul_le_mul_left (s + 1) (hSk_L lam hlam i)
        have heq1 : (s + 1) * 2 ^ k * (lam i).natAbs = (s + 1) * (2 ^ k * (lam i).natAbs) := by ring
        have heq2 : (s + 1) * (2 * L_max i) = 2 * (s + 1) * L_max i := by ring
        omega
      have habs : -((lam i).natAbs : ℤ) ≤ lam i := by
        have := neg_abs_le (lam i); rwa [Int.abs_eq_natAbs] at this
      have hmul : -((m_s * (lam i).natAbs : ℕ) : ℤ) ≤ (m_s : ℤ) * lam i := by
        rw [Nat.cast_mul]; nlinarith only [habs, Int.natCast_nonneg m_s]
      have hμ_lb : -((L_max i : ℕ) : ℤ) ≤ μ_vec lam i := by
        have := neg_abs_le (μ_vec lam i); rw [Int.abs_eq_natAbs] at this
        have := hμ_le_L lam hlam i; omega
      have hli_z : ((m_s * (lam i).natAbs : ℕ) : ℤ) ≤ ((2 * (s + 1) * L_max i : ℕ) : ℤ) := by exact_mod_cast hli
      push_cast at hmul hli_z ⊢; linarith only [hmul, hμ_lb, hli_z]
    have hexp_rem_nn : ∀ lam ∈ S_k, ∀ i : Fin n,
        0 ≤ (((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i - ((-μ_vec lam i).toNat : ℤ) := fun lam hlam i => by
      have h1 := hexp_half_nn lam hlam i
      have h2 : ((-μ_vec lam i).toNat : ℤ) ≤ ((L_max i : ℕ) : ℤ) := by
        have := hμ_le_L lam hlam i; omega
      have h3 : (μ_vec lam i : ℤ) = ((μ_vec lam i).toNat : ℤ) - ((-μ_vec lam i).toNat : ℤ) := by omega
      have h4 : -(((-μ_vec lam i).toNat : ℤ)) ≤ μ_vec lam i := by omega
      have h5 : 0 ≤ (((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i - ((-μ_vec lam i).toNat : ℤ) := by
        have hli : m_s * (lam i).natAbs ≤ 2 * (s + 1) * L_max i := by
          have ha := Nat.mul_le_mul_right (lam i).natAbs hms_le
          have hb := Nat.mul_le_mul_left (s + 1) (hSk_L lam hlam i)
          have heq1 : (s + 1) * 2 ^ k * (lam i).natAbs = (s + 1) * (2 ^ k * (lam i).natAbs) := by ring
          have heq2 : (s + 1) * (2 * L_max i) = 2 * (s + 1) * L_max i := by ring
          omega
        have habs : -((lam i).natAbs : ℤ) ≤ lam i := by
          have := neg_abs_le (lam i); rwa [Int.abs_eq_natAbs] at this
        have hmul : -((m_s * (lam i).natAbs : ℕ) : ℤ) ≤ (m_s : ℤ) * lam i := by
          rw [Nat.cast_mul]; nlinarith only [habs, Int.natCast_nonneg m_s]
        have hli_z : ((m_s * (lam i).natAbs : ℕ) : ℤ) ≤ ((2 * (s + 1) * L_max i : ℕ) : ℤ) := by exact_mod_cast hli
        push_cast at hmul hli_z ⊢; linarith only [hmul, h2, hli_z]
      exact h5
    let C_cls : SignedIdx n → ℤ := fun α =>
      ∑ lam ∈ S_k.filter (fun l => α_idx l = α),
        sgn_k lam * c_k lam * (σ_k lam) ^ m_s * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
          ∏ i : Fin n, (q i : ℤ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat
    -- Show `p^M_padic ∣ ∑ α, (C_cls α : Zsqrtd g) * (r_neg^α.1 * ∏ r_i^(α.2 i))`!
    have hsum_zsqrtd_dvd : (((p : ℤ) ^ M_padic : ℤ) : Zsqrtd (g : ℤ)) ∣
        ∑ α : SignedIdx n, (C_cls α : Zsqrtd (g : ℤ)) * (r_neg ^ α.1.val * ∏ i : Fin n, r i ^ (α.2 i).val) := by
      let W_lam : (Fin n → ℤ) → ℤ := fun lam =>
        c_k lam * (σ_k lam) ^ m_s * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
          ∏ i : Fin n, (q i : ℤ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i - ((-μ_vec lam i).toNat : ℤ)).toNat
      have hI_int_dvd : ((p : ℤ) ^ M_padic) ∣
          ∑ lam ∈ S_k, W_lam lam * (ξ_int lam * ∏ i : Fin n, (q i : ℤ) ^ (-μ_vec lam i).toNat) := by
        apply int_pow_dvd_of_valGe_int
        have hI_eq : ((∑ lam ∈ S_k, W_lam lam * (ξ_int lam * ∏ i : Fin n, (q i : ℤ) ^ (-μ_vec lam i).toNat) : ℤ) : ℚ) =
            (Q_half : ℚ) * ∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (ξ_int lam : ℚ) := by
          dsimp only [Q_half, W_lam]; rw [Finset.mul_sum]; push_cast
          refine Finset.sum_congr rfl fun lam hlam => ?_
          rw [mul_pow, ← Finset.prod_pow]
          have hprod : (∏ i : Fin n, (q i : ℚ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i - ((-μ_vec lam i).toNat : ℤ)).toNat) *
              (∏ i : Fin n, (q i : ℚ) ^ (-μ_vec lam i).toNat) =
              (∏ i : Fin n, (q i : ℚ) ^ ((2 * s + 3) * L_max i)) * ∏ i : Fin n, ((q i : ℚ) ^ (lam i)) ^ m_s := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
            rw [← zpow_natCast (q i : ℚ), ← zpow_natCast (q i : ℚ), ← zpow_add₀ hqi_ne,
                ← zpow_natCast (q i : ℚ) ((2 * s + 3) * L_max i), ← zpow_natCast ((q i : ℚ) ^ (lam i)) m_s,
                ← _root_.zpow_mul, mul_comm (lam i) (m_s : ℤ), ← zpow_add₀ hqi_ne]
            congr 1; rw [Int.toNat_of_nonneg (hexp_rem_nn lam hlam i)]; ring
          calc (c_k lam : ℚ) * (σ_k lam : ℚ) ^ m_s * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
                (∏ i : Fin n, (q i : ℚ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i - ((-μ_vec lam i).toNat : ℤ)).toNat) *
                ((ξ_int lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (-μ_vec lam i).toNat)
              = (c_k lam : ℚ) * (σ_k lam : ℚ) ^ m_s * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) * (ξ_int lam : ℚ) *
                ((∏ i : Fin n, (q i : ℚ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i - ((-μ_vec lam i).toNat : ℤ)).toNat) *
                 ∏ i : Fin n, (q i : ℚ) ^ (-μ_vec lam i).toNat) := by ring
            _ = _ := by rw [hprod]; ring
        rw [hI_eq]
        simpa only [zero_add] using valGe_mul (valGe_nat_zero Q_half) happrox_sum
      have hC_rewrite : ∑ α : SignedIdx n, (C_cls α : Zsqrtd (g : ℤ)) * (r_neg ^ α.1.val * ∏ i : Fin n, r i ^ (α.2 i).val) =
          ∑ lam ∈ S_k, (W_lam lam : Zsqrtd (g : ℤ)) *
            ((sgn_k lam : Zsqrtd (g : ℤ)) * ((∏ i : Fin n, (q i : ℤ) ^ (μ_vec lam i).toNat : ℤ) : Zsqrtd (g : ℤ)) *
              (r_neg ^ (α_idx lam).1.val * ∏ i : Fin n, r i ^ ((α_idx lam).2 i).val)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := S_k) (t := Finset.univ) (g := α_idx) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun α _ => ?_
        dsimp only [C_cls]
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun lam hlam_f => ?_
        have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
        have hα_eq : α_idx lam = α := (Finset.mem_filter.mp hlam_f).2
        rw [hα_eq]
        have hprod_z : (∏ i : Fin n, (q i : ℤ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat) =
            (∏ i : Fin n, (q i : ℤ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i - ((-μ_vec lam i).toNat : ℤ)).toNat) *
            (∏ i : Fin n, (q i : ℤ) ^ (μ_vec lam i).toNat) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add]; congr 1
          have h1 := hexp_half_nn lam hlam i
          have h2 := hexp_rem_nn lam hlam i
          have hμ_sp : ((μ_vec lam i).toNat : ℤ) - ((-μ_vec lam i).toNat : ℤ) = μ_vec lam i := by omega
          omega
        have hprod_z' := congrArg (Int.cast : ℤ → Zsqrtd (g : ℤ)) hprod_z
        simp only [Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast] at hprod_z'
        dsimp only [W_lam]
        simp only [Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
        rw [hprod_z']; ring
      have hdiff_dvd : (((p : ℤ) ^ M_padic : ℤ) : Zsqrtd (g : ℤ)) ∣
          ((∑ lam ∈ S_k, (W_lam lam : Zsqrtd (g : ℤ)) *
              ((ξ_int lam : Zsqrtd (g : ℤ)) * ((∏ i : Fin n, (q i : ℤ) ^ (-μ_vec lam i).toNat : ℤ) : Zsqrtd (g : ℤ)))) -
           (∑ α : SignedIdx n, (C_cls α : Zsqrtd (g : ℤ)) * (r_neg ^ α.1.val * ∏ i : Fin n, r i ^ (α.2 i).val))) := by
        rw [hC_rewrite, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun lam hlam => ?_
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right (hroot_pair lam hlam).2.2 _
      have hI_zsqrtd : (((p : ℤ) ^ M_padic : ℤ) : Zsqrtd (g : ℤ)) ∣
          ∑ lam ∈ S_k, (W_lam lam : Zsqrtd (g : ℤ)) *
            ((ξ_int lam : Zsqrtd (g : ℤ)) * ((∏ i : Fin n, (q i : ℤ) ^ (-μ_vec lam i).toNat : ℤ) : Zsqrtd (g : ℤ))) := by
        rcases hI_int_dvd with ⟨t, ht⟩
        refine ⟨(t : Zsqrtd (g : ℤ)), ?_⟩
        have hc := congrArg (Int.cast : ℤ → Zsqrtd (g : ℤ)) ht
        simpa only [Int.cast_sum, Int.cast_mul] using hc
      have hsub_back := dvd_sub hI_zsqrtd hdiff_dvd
      simpa only [sub_sub_cancel] using hsub_back
    have hdet_dvd : ((p : ℤ) ^ M_padic) ∣ (signedRadMat q C_cls).det :=
      signedRadMat_padic_dvd hr_neg hr hsum_zsqrtd_dvd
    -- Bound `|C_cls α|` and prove `(signedRadMat q C_cls).det = 0`, hence `∀ α, C_cls α = 0`!
    let W_shift : ℝ := ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
    let M_C : ℝ := (S₀.card : ℝ) * (C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T₀ * Real.exp ((4 * (H₀ : ℝ) + 4) * W_shift)
    have hW_nn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hMC_ge1 : 1 ≤ M_C := by
      have ha : (1 : ℝ) ≤ (S₀.card : ℝ) := by exact_mod_cast hS₀_pos
      have hb : (1 : ℝ) ≤ (C_coef : ℝ) := by exact_mod_cast hC_pos
      have hc : (1 : ℝ) ≤ ((2 * E_max : ℕ) : ℝ) ^ T₀ := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * E_max))
      have hd : (1 : ℝ) ≤ Real.exp ((4 * (H₀ : ℝ) + 4) * W_shift) := Real.one_le_exp (by positivity)
      have hab : (1 : ℝ) ≤ (S₀.card : ℝ) * (C_coef : ℝ) := by nlinarith only [ha, hb]
      have habc : (1 : ℝ) ≤ (S₀.card : ℝ) * (C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T₀ := by nlinarith only [hab, hc]
      dsimp only [M_C]; nlinarith only [habc, hd]
    have hC_bd : ∀ α : SignedIdx n, |(C_cls α : ℝ)| ≤ M_C := fun α => by
      dsimp only [C_cls]; push_cast
      calc |∑ lam ∈ S_k.filter (fun l => α_idx l = α), _|
          ≤ ∑ lam ∈ S_k.filter (fun l => α_idx l = α),
              |(sgn_k lam : ℝ) * (c_k lam : ℝ) * (σ_k lam : ℝ) ^ m_s *
                (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
                ∏ i : Fin n, (q i : ℝ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _lam ∈ S_k.filter (fun l => α_idx l = α),
              ((C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T₀ * Real.exp ((4 * (H₀ : ℝ) + 4) * W_shift)) := by
            refine Finset.sum_le_sum fun lam hlam_f => ?_
            have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow]
            have hsgn1 : |(sgn_k lam : ℝ)| = 1 := by
              rcases (hroot_pair lam hlam).1 with h1 | h1 <;> simp [sgn_k, h1]
            have hσ1 : |(σ_k lam : ℝ)| = 1 := by
              rcases hσk lam hlam with h1 | h1 <;> simp [h1]
            rw [hsgn1, hσ1, one_pow, one_mul, mul_one]
            have hc_le : |(c_k lam : ℝ)| ≤ (C_coef : ℝ) := by exact_mod_cast hck_bd lam hlam
            have hτ_T₀ : ∑ j : Fin d, τ j ≤ T₀ := le_trans (mem_simplexFinset.mp hτ) (le_trans (Nat.sub_le _ _) hT_le)
            have heta_le : |∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)| ≤ ((2 * E_max : ℕ) : ℝ) ^ T₀ := by
              rw [Finset.abs_prod]
              calc ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)|
                  ≤ ∏ j : Fin d, ((2 * E_max : ℕ) : ℝ) ^ (τ j) := by
                    gcongr with j _; rw [abs_pow]
                    exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hSk_E lam hlam j) _
                _ = ((2 * E_max : ℕ) : ℝ) ^ (∑ j : Fin d, τ j) := Finset.prod_pow_eq_pow_sum _ _ _
                _ ≤ ((2 * E_max : ℕ) : ℝ) ^ T₀ := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 2 * E_max)) hτ_T₀
            have hq_le : |∏ i : Fin n, (q i : ℝ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat| ≤
                Real.exp ((4 * (H₀ : ℝ) + 4) * W_shift) := by
              rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)]
              dsimp only [W_shift]; rw [Finset.mul_sum, Real.exp_sum]
              gcongr with i _
              have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
              have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith only [hqi1]
              have hexp_ub : ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat ≤
                  (4 * H₀ + 4) * L_max i := by
                have hli : m_s * (lam i).natAbs ≤ 2 * (s + 1) * L_max i := by
                  have ha := Nat.mul_le_mul_right (lam i).natAbs hms_le
                  have hb := Nat.mul_le_mul_left (s + 1) (hSk_L lam hlam i)
                  have heq1 : (s + 1) * 2 ^ k * (lam i).natAbs = (s + 1) * (2 ^ k * (lam i).natAbs) := by ring
                  have heq2 : (s + 1) * (2 * L_max i) = 2 * (s + 1) * L_max i := by ring
                  omega
                have hl : lam i ≤ ((lam i).natAbs : ℤ) := by have := le_abs_self (lam i); rwa [Int.abs_eq_natAbs] at this
                have hmul : (m_s : ℤ) * lam i ≤ ((m_s * (lam i).natAbs : ℕ) : ℤ) := by
                  rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg m_s)
                have hμ_ub : μ_vec lam i ≤ (L_max i : ℤ) := by
                  have := le_abs_self (μ_vec lam i); rw [Int.abs_eq_natAbs] at this
                  have := hμ_le_L lam hlam i; omega
                have hli_z : ((m_s * (lam i).natAbs : ℕ) : ℤ) ≤ ((2 * (s + 1) * L_max i : ℕ) : ℤ) := by exact_mod_cast hli
                have hs_z : (s : ℤ) + 1 ≤ (H₀ : ℤ) := by exact_mod_cast hs
                have hL_nn : (0 : ℤ) ≤ (L_max i : ℤ) := Nat.cast_nonneg _
                have hsum_z : (((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i ≤
                    (((4 * H₀ + 4) * L_max i : ℕ) : ℤ) := by
                  push_cast at hmul hli_z ⊢; nlinarith only [hmul, hμ_ub, hli_z, hs_z, hL_nn]
                exact Int.toNat_le.mpr hsum_z
              calc (q i : ℝ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat
                  ≤ (q i : ℝ) ^ ((4 * H₀ + 4) * L_max i) := pow_le_pow_right₀ hqi1 hexp_ub
                _ = Real.exp ((((4 * H₀ + 4) * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by
                    rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
                _ ≤ Real.exp ((4 * (H₀ : ℝ) + 4) * ((w i : ℝ) * (L_max i : ℝ))) := by
                    refine Real.exp_le_exp.mpr ?_; push_cast
                    have hnn : 0 ≤ (4 * (H₀ : ℝ) + 4) * (L_max i : ℝ) := by positivity
                    have := mul_le_mul_of_nonneg_left (hw_log i) hnn; linarith only [this]
            exact mul_le_mul (mul_le_mul hc_le heta_le (abs_nonneg _) (Nat.cast_nonneg _)) hq_le (abs_nonneg _) (by positivity)
        _ ≤ M_C := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_le : ((S_k.filter (fun l => α_idx l = α)).card : ℝ) ≤ (S₀.card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_filter_le _ _) hSk_card
            have := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ (C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T₀ * Real.exp ((4 * (H₀ : ℝ) + 4) * W_shift))
            dsimp only [M_C]; linarith only [this]
    have hC_zero : ∀ α : SignedIdx n, ∀ i : Fin n, L_max i = 0 → (α.2 i).val ≠ 0 → C_cls α = 0 := fun α i hLi hαi => by
      dsimp only [C_cls]
      refine Finset.sum_eq_zero fun lam hlam_f => ?_
      exfalso
      have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
      have hα_eq : α_idx lam = α := (Finset.mem_filter.mp hlam_f).2
      have hli0 : lam i = 0 := by
        have h1 := hSk_L lam hlam i; rw [hLi] at h1
        have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have h0 : 2 ^ k * (lam i).natAbs = 0 := by omega
        exact Int.natAbs_eq_zero.mp ((Nat.mul_eq_zero.mp h0).resolve_left (by omega))
      have hval0 : (α.2 i).val = 0 := by
        rw [← hα_eq]; dsimp only [α_idx]; simp [hli0]
      exact hαi hval0
    have hdet0 : (signedRadMat q C_cls).det = 0 := by
      by_contra hdet_ne
      have hlb : (p : ℝ) ^ M_padic ≤ |((signedRadMat q C_cls).det : ℝ)| := by
        have hval : ValGe p (M_padic : ℤ) (((signedRadMat q C_cls).det : ℤ) : ℚ) := valGe_int_of_dvd hdet_dvd
        exact (pow_le_abs_of_valGe_int hval).resolve_left hdet_ne
      have hub := signedRadMat_det_abs_le hq2 hw_log hMC_ge1 hC_bd hC_zero
      have hcomb := le_trans hlb hub
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      have hlog := Real.log_le_log (pow_pos hp_pos M_padic) hcomb
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hMC_pos : 0 < M_C := by linarith only [hMC_ge1]
      rw [Real.log_pow, Real.log_pow,
          Real.log_mul (mul_pos h2n_pos hMC_pos).ne' (Real.exp_pos _).ne',
          Real.log_mul h2n_pos.ne' hMC_pos.ne', Real.log_pow, Real.log_exp] at hlog
      have hlogMC : Real.log M_C = Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) +
          (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) + (4 * (H₀ : ℝ) + 4) * W_shift := by
        have hS0p : (0 : ℝ) < (S₀.card : ℝ) := by exact_mod_cast hS₀_pos
        have hCp : (0 : ℝ) < (C_coef : ℝ) := by exact_mod_cast hC_pos
        have hEp : (0 : ℝ) < ((2 * E_max : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * E_max)
        dsimp only [M_C]
        rw [Real.log_mul (mul_pos (mul_pos hS0p hCp) (pow_pos hEp T₀)).ne' (Real.exp_pos _).ne',
            Real.log_mul (mul_pos hS0p hCp).ne' (pow_pos hEp T₀).ne',
            Real.log_mul hS0p.ne' hCp.ne', Real.log_pow, Real.log_exp]
      rw [hlogMC] at hlog
      have hRHS_lt : ((n + 1 : ℕ) : ℝ) * Real.log 2 +
          (Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) +
            (4 * (H₀ : ℝ) + 4) * W_shift) + W_shift <
          (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 2 := by
        have hlin_H : (4 * (H₀ : ℝ) + 5) * W_shift ≤ 8 * (H₀ : ℝ) * W_shift := by
          have hH16 : (16 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀
          nlinarith only [hH16, hW_nn]
        have hlin2 : 8 * (H₀ : ℝ) * W_shift < (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
          have hH0p : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
          have h := mul_lt_mul_of_pos_left harch_lin hH0p
          dsimp only [W_shift, k_eff]; linarith only [h]
        have hpos_rhs : 0 < (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) := by
          have h1 : (0 : ℝ) < (k_eff : ℝ) := by exact_mod_cast congEffDepth_ge_one n p
          have h2 : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
          have h3 : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
          positivity
        dsimp only [k_eff] at *
        linarith only [harch_const, hlin_H, hlin2, hpos_rhs]
      have hM_ge : ((2 ^ (n + 1) : ℕ) : ℝ) * ((k_eff * H₀ * Δ : ℝ) / 2) ≤ (M_padic : ℝ) := by
        have hke1 : 1 ≤ k_eff := congEffDepth_ge_one n p
        have hbig : 16 ≤ k_eff * H_big * Δ := by
          have ha : 16 ≤ k_eff * H_big := le_trans hHbig_ge16 (Nat.le_mul_of_pos_left H_big hke1)
          exact le_trans ha (Nat.le_mul_of_pos_right _ hΔ)
        have hpow_split : 2 ^ (n + 4) = 8 * 2 ^ (n + 1) := by
          rw [show n + 4 = (n + 1) + 3 by omega, pow_add]; ring
        have hnat : 2 ^ (n + 1) * (k_eff * H₀ * Δ) ≤ 2 * M_padic := by
          dsimp only [M_padic, H_big, R_step]
          have hmul_eq : k_eff * (2 ^ (n + 4) * H₀) * Δ = 8 * (2 ^ (n + 1) * (k_eff * H₀ * Δ)) := by
            rw [hpow_split]; ring
          rw [hmul_eq]; omega
        have hcast : ((2 ^ (n + 1) * (k_eff * H₀ * Δ) : ℕ) : ℝ) ≤ 2 * (M_padic : ℝ) := by exact_mod_cast hnat
        push_cast at hcast ⊢; linarith only [hcast]
      have hL_ge : ((2 ^ (n + 1) : ℕ) : ℝ) * ((k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 2) ≤
          (M_padic : ℝ) * Real.log (p : ℝ) := by
        have := mul_le_mul_of_nonneg_right hM_ge hlogp.le; linarith only [this]
      have hR_lt : ((2 ^ (n + 1) : ℕ) : ℝ) *
          (((n + 1 : ℕ) : ℝ) * Real.log 2 +
            (Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) +
              (4 * (H₀ : ℝ) + 4) * W_shift) + W_shift) <
          ((2 ^ (n + 1) : ℕ) : ℝ) * ((k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 2) :=
        mul_lt_mul_of_pos_left hRHS_lt (by positivity)
      linarith only [hlog, hL_ge, hR_lt]
    -- Therefore EVERY `C_cls α = 0`, so dividing by `Q_half ≠ 0` gives `hclass_van`!
    intro α
    have hCα0 : C_cls α = 0 := by
      by_contra hne
      exact signedRadMat_det_ne_zero hinj hprime ⟨α, hne⟩ hdet0
    have hQ_ne : (Q_half : ℚ) ≠ 0 := by
      dsimp only [Q_half]
      exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by have := hq2 i; omega))
    have hmul_eq : (Q_half : ℚ) *
        (∑ lam ∈ S_k.filter (fun l => α_idx l = α),
          (sgn_k lam : ℚ) * (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
            (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i))) = (C_cls α : ℚ) := by
      dsimp only [Q_half, C_cls]; rw [Finset.mul_sum]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast,
        Nat.cast_prod, Nat.cast_pow]
      refine Finset.sum_congr rfl fun lam hlam_f => ?_
      have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
      rw [mul_pow, ← Finset.prod_pow]
      have hprod : (∏ i : Fin n, (q i : ℚ) ^ ((2 * s + 3) * L_max i)) *
          ((∏ i : Fin n, ((q i : ℚ) ^ (lam i)) ^ m_s) * ∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) =
          ∏ i : Fin n, (q i : ℚ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
        rw [← zpow_natCast (q i : ℚ) ((2 * s + 3) * L_max i), ← zpow_natCast ((q i : ℚ) ^ (lam i)) m_s,
            ← _root_.zpow_mul, mul_comm (lam i) (m_s : ℤ), ← zpow_add₀ hqi_ne, ← zpow_add₀ hqi_ne,
            ← zpow_natCast (q i : ℚ)]
        congr 1; rw [Int.toNat_of_nonneg (hexp_half_nn lam hlam i)]; ring
      calc (∏ i : Fin n, (q i : ℚ) ^ ((2 * s + 3) * L_max i)) *
            ((sgn_k lam : ℚ) * (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              ((σ_k lam : ℚ) ^ m_s * ∏ i : Fin n, ((q i : ℚ) ^ (lam i)) ^ m_s) *
              ∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i))
          = (sgn_k lam : ℚ) * (c_k lam : ℚ) * (σ_k lam : ℚ) ^ m_s * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            ((∏ i : Fin n, (q i : ℚ) ^ ((2 * s + 3) * L_max i)) *
             ((∏ i : Fin n, ((q i : ℚ) ^ (lam i)) ^ m_s) * ∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i))) := by ring
        _ = _ := by rw [hprod]
    rw [hCα0, Int.cast_zero] at hmul_eq
    exact (mul_eq_zero.mp hmul_eq).resolve_left hQ_ne
  -- Step 4: Pick a nonzero class `α₀ = α_idx lam₀`, halve `ν = (lam - lam₀) / 2`, extract signs `σ_next`, and shift!
  rcases hck_nz with ⟨lam₀, hlam₀_mem, hck_lam₀⟩
  let α₀ : SignedIdx n := α_idx lam₀
  let F₀ : Finset (Fin n → ℤ) := S_k.filter (fun l => α_idx l = α₀)
  let halfMap : (Fin n → ℤ) → (Fin n → ℤ) := fun lam i => (lam i - lam₀ i) / 2
  let S_next : Finset (Fin n → ℤ) := F₀.image halfMap
  let z_next : Fin n → ℤ := z_k - (2 ^ k : ℤ) • lam₀
  have hF₀_prop : ∀ lam ∈ F₀, lam ∈ S_k ∧ σ_k lam = σ_k lam₀ ∧
      (∀ i, lam i = lam₀ i + 2 * halfMap lam i) ∧
      (∀ i, μ_vec lam i = μ_vec lam₀ i + halfMap lam i) := fun lam hlam_f => by
    have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
    have hα_eq : α_idx lam = α₀ := (Finset.mem_filter.mp hlam_f).2
    have hσ_eq : σ_k lam = σ_k lam₀ := by
      have h1 : (α_idx lam).1 = (α_idx lam₀).1 := congrArg Prod.fst hα_eq
      rcases hσk lam hlam with ha | ha <;> rcases hσk lam₀ hlam₀_mem with hb | hb <;>
        simp [α_idx, ha, hb] at h1 ⊢
    have hmod_eq : ∀ i, lam i % 2 = lam₀ i % 2 := fun i => by
      have h2 := congrArg Fin.val (congrFun (congrArg Prod.snd hα_eq) i)
      dsimp only [α_idx, α₀] at h2
      have ha : 0 ≤ lam i % 2 := Int.emod_nonneg _ (by norm_num)
      have hb : 0 ≤ lam₀ i % 2 := Int.emod_nonneg _ (by norm_num)
      have h1 := Int.toNat_of_nonneg ha
      have h2' := Int.toNat_of_nonneg hb
      omega
    refine ⟨hlam, hσ_eq, fun i => ?_, fun i => ?_⟩
    · have hm := hmod_eq i; dsimp only [halfMap]; omega
    · have hm := hmod_eq i; dsimp only [μ_vec, halfMap]; omega
  -- Prove `2 • ν ∈ congLattice` and `2 • ν ∈ ℤ-rowspan(A_star)` for every `ν ∈ S_next`!
  have hSnext_2cong : ∀ ν ∈ S_next, ((2 : ℤ) • ν) ∈ congLattice p (congDepth n p) q hcop ∧
      ∃ c : Fin r_star → ℤ, ((2 : ℤ) • ν) = c ᵥ* A_star := fun ν hν => by
    rcases Finset.mem_image.mp hν with ⟨lam, hlam_f, rfl⟩
    have ⟨hlam, hσ_eq, h2eq, _⟩ := hF₀_prop lam hlam_f
    have h2ν_eq : (2 : ℤ) • halfMap lam = lam - lam₀ := by
      funext i; simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; linarith only [h2eq i]
    have h2ν_cong : ((2 : ℤ) • halfMap lam) ∈ congLattice p (congDepth n p) q hcop := by
      -- Since `σ_k lam = σ_k lam₀`, `(∏ q_i^(lam_i - lam₀_i)) = (σ lam ∏ q_i^lam) / (σ lam₀ ∏ q_i^lam₀) ≡ 1 (mod p^{k₀})`!
      rw [h2ν_eq]
      let u_l : ℚ := (σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)
      let u_0 : ℚ := (σ_k lam₀ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam₀ i)
      have hu_l : ValGe p (congDepth n p : ℤ) (u_l - 1) := hσk_cong lam hlam
      have hu_0 : ValGe p (congDepth n p : ℤ) (u_0 - 1) := hσk_cong lam₀ hlam₀_mem
      let X : ℕ := ∏ i : Fin n, q i ^ (lam i - lam₀ i).toNat
      let Y : ℕ := ∏ i : Fin n, q i ^ (-(lam i - lam₀ i)).toNat
      have hX_ndvd : ¬ p ∣ X := hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
        (hp.coprime_iff_not_dvd.mpr (hq_p i)).pow_right _)
      have hY_ndvd : ¬ p ∣ Y := hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
        (hp.coprime_iff_not_dvd.mpr (hq_p i)).pow_right _)
      have hprod_rat : u_l / u_0 = (X : ℚ) / (Y : ℚ) := by
        dsimp only [u_l, u_0, X, Y]; rw [hσ_eq]
        have hσ_ne : (σ_k lam₀ : ℚ) ≠ 0 := by rcases hσk lam₀ hlam₀_mem with h1 | h1 <;> simp [h1]
        rw [mul_div_mul_left _ _ hσ_ne, ← Finset.prod_div_distrib]
        have hsplit : ∀ i : Fin n, (q i : ℚ) ^ (lam i) / (q i : ℚ) ^ (lam₀ i) =
            (q i : ℚ) ^ (lam i - lam₀ i).toNat / (q i : ℚ) ^ (-(lam i - lam₀ i)).toNat := fun i => by
          have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
          conv_lhs =>
            rw [← zpow_sub₀ hqi_ne,
                show lam i - lam₀ i = ((lam i - lam₀ i).toNat : ℤ) - ((-(lam i - lam₀ i)).toNat : ℤ) by omega,
                zpow_sub₀ hqi_ne, zpow_natCast, zpow_natCast]
        simp_rw [hsplit, Finset.prod_div_distrib]; push_cast; rfl
      have hu0_ne : u_0 ≠ 0 := by
        dsimp only [u_0]
        refine mul_ne_zero (by rcases hσk lam₀ hlam₀_mem with h1 | h1 <;> simp [h1])
          (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega)))
      have hu0_inv0 : ValGe p 0 u_0⁻¹ := by
        have h0_val0 : padicValRat p u_0 = 0 := by
          by_cases hdiff0 : u_0 - 1 = 0
          · have : u_0 = 1 := by linarith only [hdiff0]
            rw [this]; simp
          · have hu0_1 : ValGe p 1 (u_0 - 1) := valGe_mono (by exact_mod_cast congDepth_pos n p) hu_0
            rcases hu0_1 with h0 | hv
            · exact absurd h0 hdiff0
            · have hrew : u_0 = 1 + (u_0 - 1) := by ring
              rw [hrew, padicValRat.add_eq_min (hrew ▸ hu0_ne) one_ne_zero hdiff0 (by rw [padicValRat.one]; omega),
                  padicValRat.one, min_eq_left (by omega)]
        right; rw [padicValRat.inv, h0_val0, neg_zero]
      have hdiv_sub1 : ValGe p (congDepth n p : ℤ) (u_l / u_0 - 1) := by
        have hrew : u_l / u_0 - 1 = ((u_l - 1) - (u_0 - 1)) * u_0⁻¹ := by field_simp [hu0_ne]; ring
        rw [hrew]; simpa only [add_zero] using valGe_mul (valGe_sub hu_l hu_0) hu0_inv0
      rw [hprod_rat] at hdiv_sub1
      have hXY_val : ValGe p (congDepth n p : ℤ) (((X : ℤ) - (Y : ℤ) : ℤ) : ℚ) := by
        have hY_ne : (Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hY_ndvd (h0 ▸ dvd_zero p)
        have hrew : (((X : ℤ) - (Y : ℤ) : ℤ) : ℚ) = (Y : ℚ) * ((X : ℚ) / (Y : ℚ) - 1) := by
          push_cast; field_simp [hY_ne]
        rw [hrew]; simpa only [zero_add] using valGe_mul (valGe_nat_zero Y) hdiv_sub1
      have hXY_dvd : ((p : ℤ) ^ congDepth n p) ∣
          (∏ i : Fin n, (q i : ℤ) ^ (lam i - lam₀ i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-(lam i - lam₀ i)).toNat) := by
        simpa only [X, Y, Nat.cast_prod, Nat.cast_pow] using int_pow_dvd_of_valGe_int hXY_val
      convert mem_congLattice_of_dvd hcop hXY_dvd using 1
      funext i; simp only [Pi.sub_apply]; omega
    have h2ν_rat : ∃ c_q : Fin r_star → ℚ,
        ∀ i : Fin n, ((((2 : ℤ) • halfMap lam) i : ℤ) : ℚ) = ∑ u : Fin r_star, c_q u * (A_star u i : ℚ) := by
      obtain ⟨c1, hc1⟩ := hSk_rat lam hlam
      obtain ⟨c0, hc0⟩ := hSk_rat lam₀ hlam₀_mem
      refine ⟨fun u => c1 u - c0 u, fun i => ?_⟩
      rw [h2ν_eq]; simp only [Pi.sub_apply, Int.cast_sub, hc1 i, hc0 i, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    exact ⟨h2ν_cong, hsat _ h2ν_cong h2ν_rat⟩
  -- Choose canonical sign `σ_next ν ∈ {1, -1}` via `exists_sign_valGe_of_two_smul_mem`!
  have hσnext_ex : ∀ ν : Fin n → ℤ, ∃ s_v : ℤ,
      ν ∈ S_next → (s_v = 1 ∨ s_v = -1) ∧
      ValGe p (congDepth n p : ℤ) ((s_v : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) - 1) := fun ν => by
    by_cases hν : ν ∈ S_next
    · obtain ⟨s_v, hs1, hs2⟩ := exists_sign_valGe_of_two_smul_mem hp2 (congDepth_pos n p) hq_p hcop (hSnext_2cong ν hν).1
      exact ⟨s_v, fun _ => ⟨hs1, hs2⟩⟩
    · exact ⟨1, fun h => absurd h hν⟩
  choose σ_next hσ_next using hσnext_ex
  let c_next : (Fin n → ℤ) → ℤ := fun ν =>
    sgn_k ((2 : ℤ) • ν + lam₀) * σ_next ν * c_k ((2 : ℤ) • ν + lam₀)
  have hrecover : ∀ lam ∈ F₀, (2 : ℤ) • halfMap lam + lam₀ = lam := fun lam hlam_f => by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [(hF₀_prop lam hlam_f).2.2.1 i]
  have hhalf_inj : Set.InjOn halfMap (F₀ : Set (Fin n → ℤ)) := fun l1 hl1 l2 hl2 heq => by
    calc l1 = (2 : ℤ) • halfMap l1 + lam₀ := (hrecover l1 hl1).symm
      _ = (2 : ℤ) • halfMap l2 + lam₀ := by rw [heq]
      _ = l2 := hrecover l2 hl2
  refine ⟨S_next, c_next, σ_next, z_next,
    le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) hSk_card),
    fun ν hν => (hSnext_2cong ν hν).2,
    fun ν hν => (hσ_next ν hν).1,
    fun ν hν => (hσ_next ν hν).2,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- Nonzero coefficient at `0 = halfMap lam₀ ∈ S_next`!
    have hlam₀_F : lam₀ ∈ F₀ := Finset.mem_filter.mpr ⟨hlam₀_mem, rfl⟩
    have h0_mem : (0 : Fin n → ℤ) ∈ S_next := by
      refine Finset.mem_image.mpr ⟨lam₀, hlam₀_F, ?_⟩
      funext i; simp [halfMap]
    refine ⟨0, h0_mem, ?_⟩
    dsimp only [c_next]
    rw [smul_zero, zero_add]
    have hsgn_ne : sgn_k lam₀ ≠ 0 := by rcases (hroot_pair lam₀ hlam₀_mem).1 with h1 | h1 <;> simp [sgn_k, h1]
    have hσ_ne : σ_next 0 ≠ 0 := by rcases (hσ_next 0 h0_mem).1 with h1 | h1 <;> simp [h1]
    exact mul_ne_zero (mul_ne_zero hsgn_ne hσ_ne) hck_lam₀
  · -- Coefficient bound `|c_next ν| ≤ C_coef`!
    intro ν hν
    rcases Finset.mem_image.mp hν with ⟨lam, hlam_f, rfl⟩
    have hlam := (Finset.mem_filter.mp hlam_f).1
    dsimp only [c_next]; rw [hrecover lam hlam_f, abs_mul, abs_mul]
    have hsgn1 : |sgn_k lam| = 1 := by rcases (hroot_pair lam hlam).1 with h1 | h1 <;> simp [sgn_k, h1]
    have hσ1 : |σ_next (halfMap lam)| = 1 := by rcases (hσ_next _ hν).1 with h1 | h1 <;> simp [h1]
    rw [hsgn1, hσ1, mul_one, one_mul]; exact hck_bd lam hlam
  · -- `-z_next = 2^k • lam₀ - z_k ∈ S₀`!
    right
    have hneg_eq : -z_next = ((2 ^ k : ℤ) • lam₀) - z_k := by dsimp only [z_next]; abel
    rw [hneg_eq]; exact hSk_diff lam₀ hlam₀_mem
  · -- `2^(k+1) • ν - z_next = 2^k • lam - z_k ∈ S₀`!
    intro ν hν
    rcases Finset.mem_image.mp hν with ⟨lam, hlam_f, rfl⟩
    have hlam := (Finset.mem_filter.mp hlam_f).1
    have heq : ((2 ^ (k + 1) : ℤ) • halfMap lam) - z_next = ((2 ^ k : ℤ) • lam) - z_k := by
      have hrec := hrecover lam hlam_f
      funext i
      have hi := congrFun hrec i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, z_next] at hi ⊢
      rw [pow_succ]; linear_combination (2 ^ k : ℤ) * hi
    rw [heq]; exact hSk_diff lam hlam
  · -- Vanishing of `PhiLatPadicShift` at round `k + 1` via `multivar_binomial_shift_cancel_gen`!
    intro s hs
    let m_s : ℕ := 2 ^ k * s + aShift 2 k
    let m_next : ℕ := 2 ^ (k + 1) * s + aShift 2 (k + 1)
    have hm_rel : m_next = 2 * m_s + 1 := by
      dsimp only [m_next, m_s]; rw [← aShift_succ_two k, pow_succ]; ring
    let base₀ : ℚ := ((σ_k lam₀ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam₀ i)) ^ m_s *
        ∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam₀ i)
    have hbase₀_ne : base₀ ≠ 0 := by
      dsimp only [base₀]
      refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero
        (by rcases hσk lam₀ hlam₀_mem with h1 | h1 <;> simp [h1])
        (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega)))))
        (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega)))
    have hshift_van : ∀ τ ∈ simplexFinset d (T_curr - (n + 5) * Δ),
        ∑ ν ∈ S_next,
          ((c_next ν : ℚ) * ((σ_next ν : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ m_next) *
          (∏ j : Fin d, ((etaLat lam₀ j : ℚ) + (2 : ℚ) * (etaLat ν j : ℚ)) ^ (τ j)) = 0 := by
      intro τ hτ
      have h0 := hclass_van s hs τ hτ α₀
      have hrew_sum : ∑ lam ∈ F₀,
            (sgn_k lam : ℚ) * (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
              (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) =
          base₀ * ∑ ν ∈ S_next,
            ((c_next ν : ℚ) * ((σ_next ν : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ m_next) *
            (∏ j : Fin d, ((etaLat lam₀ j : ℚ) + (2 : ℚ) * (etaLat ν j : ℚ)) ^ (τ j)) := by
        dsimp only [S_next]
        rw [Finset.sum_image hhalf_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam hlam_f => ?_
        have ⟨hlam, hσ_eq, h2eq, hμ_eq⟩ := hF₀_prop lam hlam_f
        let ν := halfMap lam
        have hν_mem : ν ∈ S_next := Finset.mem_image_of_mem halfMap hlam_f
        have heta_eq : ∀ j : Fin d, (etaLat lam j : ℚ) = (etaLat lam₀ j : ℚ) + (2 : ℚ) * (etaLat ν j : ℚ) := fun j => by
          have h1 : etaLat lam j = etaLat ((2 : ℤ) • ν + lam₀) j := by rw [hrecover lam hlam_f]
          rw [h1, heta_add, heta_smul]; push_cast; ring
        have hσnext2 : (σ_next ν : ℚ) ^ 2 = 1 := by rcases (hσ_next ν hν_mem).1 with h1 | h1 <;> simp [h1]
        have hq_lam : (∏ i : Fin n, (q i : ℚ) ^ (lam i)) =
            (∏ i : Fin n, (q i : ℚ) ^ (lam₀ i)) * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ 2 := by
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
          rw [h2eq i, zpow_add₀ hqi_ne, ← zpow_natCast ((q i : ℚ) ^ (ν i)) 2, ← _root_.zpow_mul, mul_comm (ν i)]
          rfl
        have hq_μ : (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) =
            (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam₀ i)) * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
          rw [hμ_eq i, zpow_add₀ hqi_ne]
        have hprod_rel : ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
              (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) =
            base₀ * (σ_next ν : ℚ) * ((σ_next ν : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ m_next := by
          rw [hσ_eq, hq_lam, hq_μ, hm_rel, pow_succ _ (2 * m_s), pow_mul, mul_pow (σ_next ν : ℚ), hσnext2, one_mul]
          dsimp only [base₀]
          have hσ_mul : (σ_next ν : ℚ) * ((σ_next ν : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (ν i)) =
              ∏ i : Fin n, (q i : ℚ) ^ (ν i) := by
            calc _ = (σ_next ν : ℚ) ^ 2 * ∏ i : Fin n, (q i : ℚ) ^ (ν i) := by ring
              _ = _ := by rw [hσnext2, one_mul]
          calc ((σ_k lam₀ : ℚ) * ((∏ i : Fin n, (q i : ℚ) ^ (lam₀ i)) * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ 2)) ^ m_s *
                ((∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam₀ i)) * ∏ i : Fin n, (q i : ℚ) ^ (ν i))
              = ((σ_k lam₀ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam₀ i)) ^ m_s *
                (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam₀ i)) *
                ((∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ 2) ^ m_s * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) := by
                  rw [← mul_assoc (σ_k lam₀ : ℚ), mul_pow]; ring
            _ = ((σ_k lam₀ : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam₀ i)) ^ m_s *
                (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam₀ i)) *
                ((∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ 2) ^ m_s *
                ((σ_next ν : ℚ) * ((σ_next ν : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (ν i))) := by rw [hσ_mul]
            _ = _ := by ring
        have heta_prod : (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) =
            ∏ j : Fin d, ((etaLat lam₀ j : ℚ) + (2 : ℚ) * (etaLat ν j : ℚ)) ^ (τ j) :=
          Finset.prod_congr rfl fun j _ => by rw [heta_eq j]
        dsimp only [c_next]; rw [hrecover lam hlam_f, heta_prod]; push_cast
        calc (sgn_k lam : ℚ) * (c_k lam : ℚ) * (∏ j : Fin d, ((etaLat lam₀ j : ℚ) + 2 * (etaLat ν j : ℚ)) ^ (τ j)) *
              ((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i))
            = (sgn_k lam : ℚ) * (c_k lam : ℚ) * (∏ j : Fin d, ((etaLat lam₀ j : ℚ) + 2 * (etaLat ν j : ℚ)) ^ (τ j)) *
              (((σ_k lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i))) := by ring
          _ = (sgn_k lam : ℚ) * (c_k lam : ℚ) * (∏ j : Fin d, ((etaLat lam₀ j : ℚ) + 2 * (etaLat ν j : ℚ)) ^ (τ j)) *
              (base₀ * (σ_next ν : ℚ) * ((σ_next ν : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ m_next) := by rw [hprod_rel]
          _ = _ := by ring
      rw [hrew_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left hbase₀_ne
    have hcancel := multivar_binomial_shift_cancel_gen (ℓ := 2) (by norm_num) S_next
      (fun ν => (c_next ν : ℚ) * ((σ_next ν : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ m_next)
      (fun j => (etaLat lam₀ j : ℚ)) (fun ν j => (etaLat ν j : ℚ)) hshift_van
    intro τ hτ
    have h0 := hcancel τ hτ
    dsimp only [PhiLatPadicShift]
    rw [← h0]; refine Finset.sum_congr rfl fun ν _ => by dsimp only [m_next]; ring

/-- **정리 48.8 (`padic_kummer_halving_iterate_odd`)**:
홀수 소수 `p ≥ 3`에 대한 `K`회 반복 $p$-진 Kummer–Besicovitch 반감! -/
theorem padic_kummer_halving_iterate_odd {n r_star d p S_log H₀ Δ T₀ C_coef E_max : ℕ}
    [Fact p.Prime] (hn : 1 ≤ n) (hp2 : p ≠ 2) (hH₀ : 16 ≤ H₀) (hΔ : 1 ≤ Δ)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    (hS_hd : 2 * (2 ^ (n + 4) * H₀ * Δ) ≤ S_log)
    (hS_khd : 2 * (congEffDepth n p * (2 ^ (n + 4) * H₀) * Δ) ≤ S_log)
    {q L_max w : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hq_p : ∀ i, ¬ p ∣ q i) (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hsat : ∀ v : Fin n → ℤ, v ∈ congLattice p (congDepth n p) q hcop →
      (∃ c_q : Fin r_star → ℚ, ∀ i : Fin n, (v i : ℚ) = ∑ u : Fin r_star, c_q u * (A_star u i : ℚ)) →
      ∃ c : Fin r_star → ℤ, v = c ᵥ* A_star)
    (hA_mem : ∀ u : Fin r_star, A_star u ∈ congLattice p (congDepth n p) q hcop)
    {S₀ : Finset (Fin n → ℤ)}
    (hS₀_span : ∀ lam ∈ S₀, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star)
    (hL_max_S₀ : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ L_max i)
    {c₀ : (Fin n → ℤ) → ℤ}
    (hc₀_nz : ∃ lam ∈ S₀, c₀ lam ≠ 0)
    (hc₀_bd : ∀ lam ∈ S₀, |c₀ lam| ≤ (C_coef : ℤ))
    {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (heta_add : ∀ x y j, etaLat (x + y) j = etaLat x j + etaLat y j)
    (heta_smul : ∀ (m : ℤ) x j, etaLat (m • x) j = m * etaLat x j)
    (hE_S₀ : ∀ lam ∈ S₀, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    {tildeAlpha : (Fin n → ℤ) → ℚ} {β : Fin d → ℚ} {V_eff : ℤ}
    (hV_eff : ((congEffDepth n p * (2 ^ (n + 4) * H₀) * Δ : ℕ) : ℤ) ≤ V_eff)
    (htilde_lin : ∀ lam : Fin n → ℤ, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℚ))
    (htilde_diff : ∀ lam : Fin n → ℤ,
      (∃ c : Fin r_star → ℚ, ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ)) →
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (hS₀_pos : 1 ≤ S₀.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    (harch_const : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) +
      ((n + 1 : ℕ) : ℝ) * Real.log 2 < (congEffDepth n p * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32)
    (harch_lin : 8 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
      (congEffDepth n p * Δ : ℝ) * Real.log (p : ℝ) / 32)
    (hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLat S₀ c₀ etaLat q τ s = 0)
    (K : ℕ) (hKΔ : K * (n + 5) * Δ ≤ T₀) :
    ∃ (S_K : Finset (Fin n → ℤ)) (c_K σ_K : (Fin n → ℤ) → ℤ) (z_K : Fin n → ℤ),
      S_K.card ≤ S₀.card ∧
      (∀ lam ∈ S_K, ∃ c : Fin r_star → ℤ, ((2 : ℤ) • lam) = c ᵥ* A_star) ∧
      (∀ lam ∈ S_K, σ_K lam = 1 ∨ σ_K lam = -1) ∧
      (∀ lam ∈ S_K, ValGe p (congDepth n p : ℤ)
        ((σ_K lam : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (lam i)) - 1)) ∧
      (∃ lam ∈ S_K, c_K lam ≠ 0) ∧
      (∀ lam ∈ S_K, |c_K lam| ≤ (C_coef : ℤ)) ∧
      (z_K = 0 ∨ -z_K ∈ S₀) ∧
      (∀ lam ∈ S_K, ((2 ^ K : ℤ) • lam) - z_K ∈ S₀) ∧
      (∀ s < H₀, ∀ τ ∈ simplexFinset d (T₀ - K * (n + 5) * Δ),
        PhiLatPadicShift S_K c_K σ_K etaLat q 2 K τ s = 0) := by
  have hp : p.Prime := Fact.out
  induction K with
  | zero =>
    refine ⟨S₀, c₀, (fun _ => 1), 0, le_rfl, ?_, fun _ _ => Or.inl rfl, ?_, hc₀_nz, hc₀_bd,
      Or.inl rfl, fun lam hlam => by simpa using hlam, ?_⟩
    · intro lam hlam
      rcases hS₀_span lam hlam with ⟨c, hc⟩
      refine ⟨(2 : ℤ) • c, ?_⟩
      funext i; rw [hc]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    · intro lam hlam
      have hmem : lam ∈ congLattice p (congDepth n p) q hcop := by
        rcases hS₀_span lam hlam with ⟨c, hc⟩
        have hvec : c ᵥ* A_star = ∑ u : Fin r_star, c u • A_star u := by
          ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
        rw [hc, hvec]
        exact (congLattice p (congDepth n p) q hcop).sum_mem fun u _ =>
          (congLattice p (congDepth n p) q hcop).smul_mem (c u) (hA_mem u)
      have hdvd := pow_sub_pow_dvd_of_mem_congLattice hmem
      let X : ℕ := ∏ i : Fin n, q i ^ (lam i).toNat
      let Y : ℕ := ∏ i : Fin n, q i ^ (-lam i).toNat
      have hY_ndvd : ¬ p ∣ Y := hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
        (hp.coprime_iff_not_dvd.mpr (hq_p i)).pow_right _)
      have hY_ne : (Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hY_ndvd (h0 ▸ dvd_zero p)
      have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ (lam i)) = (X : ℚ) / (Y : ℚ) := by
        have hsplit : ∀ i : Fin n, (q i : ℚ) ^ (lam i) = (q i : ℚ) ^ (lam i).toNat / (q i : ℚ) ^ (-lam i).toNat := fun i => by
          have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (hprime i).two_le; omega)
          have hli : lam i = ((lam i).toNat : ℤ) - ((-lam i).toNat : ℤ) := by omega
          conv_lhs => rw [hli]
          rw [zpow_sub₀ hqi_ne, zpow_natCast, zpow_natCast]
        simp_rw [hsplit, Finset.prod_div_distrib]; simp [X, Y]
      rw [Int.cast_one, one_mul, hprod_eq]
      have hrew : (X : ℚ) / (Y : ℚ) - 1 = ((((X : ℤ) - (Y : ℤ) : ℤ) : ℚ)) / (Y : ℚ) := by
        push_cast; field_simp [hY_ne]
      rw [hrew]
      exact valGe_div_nat_of_not_dvd (valGe_int_of_dvd (by simpa [X, Y] using hdvd)) hY_ndvd
    · intro s hs τ hτ
      rw [PhiLatPadicShift_zero]; exact hvan₀ s hs τ (by simpa using hτ)
  | succ k ih =>
    have hkΔ : k * (n + 5) * Δ ≤ T₀ := by
      have h1 : k * (n + 5) ≤ (k + 1) * (n + 5) := Nat.mul_le_mul_right (n + 5) (Nat.le_succ k)
      exact le_trans (Nat.mul_le_mul_right Δ h1) hKΔ
    obtain ⟨S_k, c_k, σ_k, z_k, hcard, hspan, hσ, hσc, hnz, hbd, hzk, hdiff, hvan⟩ := ih hkΔ
    have hstep_T : (n + 5) * Δ ≤ T₀ - k * (n + 5) * Δ := by
      have : k * (n + 5) * Δ + (n + 5) * Δ = (k + 1) * (n + 5) * Δ := by ring
      omega
    obtain ⟨S_n, c_n, σ_n, z_n, hcard', hspan', hσ', hσc', hnz', hbd', hzk', hdiff', hvan'⟩ :=
      padic_kummer_halving_step_odd hn hp2 hH₀ hΔ (Nat.sub_le _ _) hstep_T hS8 hSk hS_hd hS_khd
        hprime hinj hq_p hcop hw_log hsat hA_mem hS₀_span hL_max_S₀ heta_add heta_smul hE_S₀
        hV_eff htilde_lin htilde_diff hS₀_pos hC_pos hE_pos harch_const harch_lin
        hcard hspan hσ hσc hnz hbd hzk hdiff hvan
    refine ⟨S_n, c_n, σ_n, z_n, hcard', hspan', hσ', hσc', hnz', hbd', hzk', hdiff', ?_⟩
    have hT_eq : T₀ - k * (n + 5) * Δ - (n + 5) * Δ = T₀ - (k + 1) * (n + 5) * Δ := by
      rw [Nat.sub_sub]; congr 1; ring
    rwa [hT_eq] at hvan'

/-- 보조: `ValGe p 0`의 유한곱도 `ValGe p 0`이다. -/
private lemma valGe_prod_zero {ι : Type*} {p : ℕ} [Fact p.Prime] {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, ValGe p 0 (f i)) : ValGe p 0 (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using valGe_nat_zero (p := p) 1
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    simpa only [add_zero] using valGe_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

set_option maxHeartbeats 800000 in
/-- **정리 48.9 (`padic_kummer_halving_step_p2` — `p = 2, ℓ = 3` 1회 Kummer–Besicovitch 삼등분 축소)**:
`p = 2`일 때 `ℓ = 3` (`gcd(3, 2 · 1) = 1`)과 `CoprimeRootBesicovitch`의 `3^n × 3^n` 정수 곱셈행렬 `radMat`을 사용하여
부호 모호성 없이 정확히 1회 삼등분 (`lam ↦ (lam - lam₀) / 3`)을 수행하고,
`mem_congLattice_of_three_smul_p2` + `hsat`로 `Λ_*` 멤버십을 매 라운드 완벽히 보존한다! -/
theorem padic_kummer_halving_step_p2 {n r_star d p S_log H₀ Δ T₀ T_curr C_coef E_max k : ℕ}
    [Fact p.Prime] (hn : 1 ≤ n) (hp2 : p = 2) (hH₀ : 16 ≤ H₀) (hΔ : 1 ≤ Δ)
    (hT_le : T_curr ≤ T₀) (hT_big : (2 * n + 5) * Δ ≤ T_curr)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    (hS_hd : 2 * (2 ^ (2 * n + 4) * H₀ * Δ) ≤ S_log)
    (hS_khd : 2 * (congEffDepth n p * (2 ^ (2 * n + 4) * H₀) * Δ) ≤ S_log)
    {q L_max w : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hq_p : ∀ i, ¬ p ∣ q i) (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hsat : ∀ v : Fin n → ℤ, v ∈ congLattice p (congDepth n p) q hcop →
      (∃ c_q : Fin r_star → ℚ, ∀ i : Fin n, (v i : ℚ) = ∑ u : Fin r_star, c_q u * (A_star u i : ℚ)) →
      ∃ c : Fin r_star → ℤ, v = c ᵥ* A_star)
    (hA_mem : ∀ u : Fin r_star, A_star u ∈ congLattice p (congDepth n p) q hcop)
    {S₀ S_k : Finset (Fin n → ℤ)}
    (hS₀_span : ∀ lam ∈ S₀, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star)
    (hL_max_S₀ : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ L_max i)
    {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (heta_add : ∀ x y j, etaLat (x + y) j = etaLat x j + etaLat y j)
    (heta_smul : ∀ (m : ℤ) x j, etaLat (m • x) j = m * etaLat x j)
    (hE_S₀ : ∀ lam ∈ S₀, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    {tildeAlpha : (Fin n → ℤ) → ℚ} {β : Fin d → ℚ} {V_eff : ℤ}
    (hV_eff : ((congEffDepth n p * (2 ^ (2 * n + 4) * H₀) * Δ : ℕ) : ℤ) ≤ V_eff)
    (htilde_lin : ∀ lam : Fin n → ℤ, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℚ))
    (htilde_diff : ∀ lam : Fin n → ℤ,
      (∃ c : Fin r_star → ℚ, ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ)) →
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (hS₀_pos : 1 ≤ S₀.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    (harch_const : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) +
      (n : ℝ) * Real.log 3 < (congEffDepth n p * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32)
    (harch_lin : 8 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
      (congEffDepth n p * Δ : ℝ) * Real.log (p : ℝ) / 32)
    {c_k : (Fin n → ℤ) → ℤ} {z_k : Fin n → ℤ}
    (hSk_card : S_k.card ≤ S₀.card)
    (hSk_span : ∀ lam ∈ S_k, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star)
    (hck_nz : ∃ lam ∈ S_k, c_k lam ≠ 0)
    (hck_bd : ∀ lam ∈ S_k, |c_k lam| ≤ (C_coef : ℤ))
    (hzk_mem : z_k = 0 ∨ -z_k ∈ S₀)
    (hSk_diff : ∀ lam ∈ S_k, ((3 ^ k : ℤ) • lam) - z_k ∈ S₀)
    (hvan_k : ∀ s < H₀, ∀ τ ∈ simplexFinset d T_curr,
      PhiLatPadicShift S_k c_k (fun _ => 1) etaLat q 3 k τ s = 0) :
    ∃ (S_next : Finset (Fin n → ℤ)) (c_next : (Fin n → ℤ) → ℤ) (z_next : Fin n → ℤ),
      S_next.card ≤ S_k.card ∧
      (∀ ν ∈ S_next, ∃ c : Fin r_star → ℤ, ν = c ᵥ* A_star) ∧
      (∃ ν ∈ S_next, c_next ν ≠ 0) ∧
      (∀ ν ∈ S_next, |c_next ν| ≤ (C_coef : ℤ)) ∧
      (z_next = 0 ∨ -z_next ∈ S₀) ∧
      (∀ ν ∈ S_next, ((3 ^ (k + 1) : ℤ) • ν) - z_next ∈ S₀) ∧
      (∀ s < H₀, ∀ τ ∈ simplexFinset d (T_curr - (2 * n + 5) * Δ),
        PhiLatPadicShift S_next c_next (fun _ => 1) etaLat q 3 (k + 1) τ s = 0) := by
  have hp : p.Prime := Fact.out
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hprime i).two_le
  have h3_ndvd_p : ¬ 3 ∣ p := by rw [hp2]; norm_num
  have h3_ndvd_pm1 : ¬ 3 ∣ (p - 1) := by rw [hp2]; norm_num
  have hp_ndvd_3 : ¬ p ∣ 3 := by rw [hp2]; norm_num
  have hSk_pos : 1 ≤ S_k.card := by
    rcases hck_nz with ⟨lam0, hlam0, _⟩; exact Finset.card_pos.mpr ⟨lam0, hlam0⟩
  have heta_zero : ∀ j, etaLat 0 j = 0 := fun j => by have := heta_smul 0 0 j; simpa using this
  have heta_neg : ∀ x j, etaLat (-x) j = -etaLat x j := fun x j => by have := heta_smul (-1) x j; simpa using this
  have hzk_L : ∀ i, (z_k i).natAbs ≤ L_max i := fun i => by
    rcases hzk_mem with rfl | hneg
    · simp
    · have := hL_max_S₀ (-z_k) hneg i; simpa using this
  have hzk_E : ∀ j, |etaLat z_k j| ≤ (E_max : ℤ) := fun j => by
    rcases hzk_mem with rfl | hneg
    · simp [heta_zero]
    · have := hE_S₀ (-z_k) hneg j; rwa [heta_neg, abs_neg] at this
  have hSk_L : ∀ lam ∈ S_k, ∀ i, 3 ^ k * (lam i).natAbs ≤ 2 * L_max i := fun lam hlam i => by
    let u := ((3 ^ k : ℤ) • lam) - z_k
    have hu_mem : u ∈ S₀ := hSk_diff lam hlam
    have heq : (3 ^ k : ℤ) * lam i = u i + z_k i := by dsimp only [u]; simp
    have hnat : 3 ^ k * (lam i).natAbs = ((3 ^ k : ℤ) * lam i).natAbs := by
      rw [Int.natAbs_mul, show ((3 ^ k : ℤ)).natAbs = 3 ^ k by exact_mod_cast Int.natAbs_natCast (3 ^ k)]
    rw [hnat, heq]
    exact le_trans (Int.natAbs_add_le _ _) (by have := hL_max_S₀ u hu_mem i; have := hzk_L i; omega)
  have hSk_E : ∀ lam ∈ S_k, ∀ j, |etaLat lam j| ≤ ((2 * E_max : ℕ) : ℤ) := fun lam hlam j => by
    let u := ((3 ^ k : ℤ) • lam) - z_k
    have hu_mem : u ∈ S₀ := hSk_diff lam hlam
    have hdecomp : (3 ^ k : ℤ) • lam = u + z_k := by dsimp only [u]; abel
    have h1 : (3 ^ k : ℤ) * etaLat lam j = etaLat u j + etaLat z_k j := by rw [← heta_smul, hdecomp, heta_add]
    have habs : |(3 ^ k : ℤ) * etaLat lam j| ≤ (2 * E_max : ℤ) := by
      rw [h1]; exact le_trans (abs_add_le _ _) (by have := hE_S₀ u hu_mem j; have := hzk_E j; omega)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 ^ k : ℤ))] at habs
    have h3k1 : (1 : ℤ) ≤ (3 ^ k : ℤ) := by exact_mod_cast Nat.one_le_pow k 3 (by norm_num)
    push_cast; nlinarith only [habs, h3k1, abs_nonneg (etaLat lam j)]
  have hSk_qspan : ∀ lam ∈ S_k,
      ∃ c_q : Fin r_star → ℚ, ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c_q u * (A_star u i : ℚ) := fun lam hlam => by
    rcases hSk_span lam hlam with ⟨c, hc⟩
    refine ⟨fun u => (c u : ℚ), fun i => ?_⟩
    have hi := congrFun hc i
    simp only [Matrix.vecMul, dotProduct] at hi
    have hcast := congrArg (Int.cast : ℤ → ℚ) hi
    simpa only [Int.cast_sum, Int.cast_mul] using hcast
  have hSk_cong : ∀ lam ∈ S_k, lam ∈ congLattice p (congDepth n p) q hcop := fun lam hlam => by
    rcases hSk_span lam hlam with ⟨c, hc⟩
    have hvec : c ᵥ* A_star = ∑ u : Fin r_star, c u • A_star u := by
      ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hc, hvec]
    exact (congLattice p (congDepth n p) q hcop).sum_mem fun u _ =>
      (congLattice p (congDepth n p) q hcop).smul_mem (c u) (hA_mem u)
  let k_eff : ℕ := congEffDepth n p
  have hk_eff_pos : 1 ≤ k_eff := congEffDepth_ge_one n p
  have hk_eff_cond : (5 ≤ p → 1 ≤ k_eff) ∧ (¬ 5 ≤ p → 4 ≤ k_eff) :=
    ⟨fun _ => congEffDepth_ge_one n p,
     fun hlt => le_trans (by norm_num : 4 ≤ 80) (congEffDepth_ge_80_of_lt_5 hn hp hlt)⟩
  have hSk_α_val : ∀ lam ∈ S_k,
      ValGe p (k_eff : ℤ) (∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) := fun lam hlam =>
    unified_congLattice_alpha_valGe hS8 hSk hq_p hcop (hSk_cong lam hlam)
  have hSk_tilde_diff : ∀ lam ∈ S_k,
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) := fun lam hlam =>
    htilde_diff lam (hSk_qspan lam hlam)
  have hSk_tilde_val : ∀ lam ∈ S_k, ValGe p (k_eff : ℤ) (tildeAlpha lam) := fun lam hlam => by
    have hV_ge_k : (k_eff : ℤ) ≤ V_eff := le_trans (by
      have h1 : 1 ≤ 2 ^ (2 * n + 4) * H₀ * Δ := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (by omega)) hΔ
      have : k_eff ≤ k_eff * (2 ^ (2 * n + 4) * H₀) * Δ := by
        have ha : k_eff * 1 ≤ k_eff * (2 ^ (2 * n + 4) * H₀) :=
          Nat.mul_le_mul_left k_eff (Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (by omega))
        have hb : k_eff * (2 ^ (2 * n + 4) * H₀) * 1 ≤ k_eff * (2 ^ (2 * n + 4) * H₀) * Δ :=
          Nat.mul_le_mul_left _ hΔ
        omega
      exact_mod_cast this) hV_eff
    have hsub := valGe_mono hV_ge_k (hSk_tilde_diff lam hlam)
    have hrew : tildeAlpha lam = (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) +
        ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i) := by ring
    rw [hrew]; exact valGe_add hsub (hSk_α_val lam hlam)
  have hSk_congr : ∀ lam ∈ S_k, ∀ m : ℕ,
      ValGe p ((S_log / 2 : ℕ) : ℤ)
        (truncExp S_log ((m : ℚ) * ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) -
          ((1 : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m) := fun lam hlam m => by
    have hprod_eq : ((1 : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m =
        ∏ i : Fin n, (q i : ℚ) ^ ((m : ℤ) * lam i) := by
      rw [one_mul, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast ((q i : ℚ) ^ (lam i)) m, ← _root_.zpow_mul, mul_comm]
    rw [hprod_eq]
    exact unified_truncExp_congr_prod hn hS8 hSk hq_p hcop (hSk_cong lam hlam) m
  -- Step 1: Phase 1 doubling `R_step := 2 * n + 4` times (`H_big = 2^(2n+4) * H₀`, `T_big = T_curr - (2n+4) * Δ`)!
  let R_step : ℕ := 2 * n + 4
  let H_big : ℕ := 2 ^ R_step * H₀
  have hR_step_T : R_step * Δ ≤ T_curr := by
    have : R_step ≤ 2 * n + 5 := by dsimp only [R_step]; omega
    exact le_trans (Nat.mul_le_mul_right Δ this) hT_big
  have hlogSk_le : Real.log (S_k.card : ℝ) ≤ Real.log (S₀.card : ℝ) :=
    Real.log_le_log (by exact_mod_cast hSk_pos) (by exact_mod_cast hSk_card)
  have hTcurr_logE : (T_curr : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) ≤ (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hT_le) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * E_max)))
  have harch_const_p1 : Real.log (S_k.card : ℝ) + Real.log (C_coef : ℝ) +
      (T_curr : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) < (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 16 := by
    have hlog3_nn : 0 ≤ (n : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    have hpos : 0 < (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) := by
      have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp2r])
      have h1 : 0 < (k_eff * H₀ * Δ : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hk_eff_pos (by omega)) hΔ
      exact mul_pos h1 hlogp
    dsimp only [k_eff] at hpos ⊢; linarith only [harch_const, hlogSk_le, hTcurr_logE, hlog3_nn, hpos]
  have harch_lin_p1 : 8 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) < (k_eff * Δ : ℝ) * Real.log (p : ℝ) / 16 := by
    have hpos : 0 < (k_eff * Δ : ℝ) * Real.log (p : ℝ) := by
      have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp2r])
      have h1 : 0 < (k_eff * Δ : ℝ) := by exact_mod_cast Nat.mul_pos hk_eff_pos hΔ
      exact mul_pos h1 hlogp
    dsimp only [k_eff] at hpos ⊢; linarith only [harch_lin, hpos]
  have hvan_big : ∀ s < H_big, ∀ τ ∈ simplexFinset d (T_curr - R_step * Δ),
      PhiLatPadicShift S_k c_k (fun _ => 1) etaLat q 3 k τ s = 0 :=
    padic_phase1_shift_iterate hn hH₀ hΔ (by norm_num : 2 ≤ 3) hS8 hSk hq2 hq_p hw_log
      (fun _ _ => Or.inl rfl) hSk_L hck_bd hSk_E hSk_pos hC_pos (by omega : 1 ≤ 2 * E_max)
      (fun lam _ => htilde_lin lam) hSk_α_val hSk_tilde_val hSk_tilde_diff hSk_congr
      R_step hR_step_T hS_hd hS_khd hV_eff
      (by
        have hnn : 0 ≤ (n : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
        linarith only [harch_const, hlogSk_le, hTcurr_logE, hnn])
      harch_lin hvan_k
  -- Step 2: Obtain mod `2^M_padic` cube roots `r : Fin n → ℕ` via `exists_coprime_pow_root_mod`!
  let M_cut : ℕ := H_big * Δ
  let M_padic : ℕ := k_eff * H_big * Δ / 8
  have hM_padic_eq : M_padic = 2 ^ (2 * n + 1) * (k_eff * H₀ * Δ) := by
    dsimp only [M_padic, H_big, R_step]
    have hrew : k_eff * (2 ^ (2 * n + 4) * H₀) * Δ = 8 * (2 ^ (2 * n + 1) * (k_eff * H₀ * Δ)) := by
      rw [show 2 ^ (2 * n + 4) = 8 * 2 ^ (2 * n + 1) by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega]
      ring
    rw [hrew, Nat.mul_div_cancel_left _ (by norm_num)]
  have hM_padic_pos : 1 ≤ M_padic := by
    rw [hM_padic_eq]
    exact Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (Nat.mul_pos (Nat.mul_pos hk_eff_pos (by omega)) hΔ)
  have hM_padic_half : M_padic ≤ S_log / 2 := by dsimp only [M_padic, H_big, R_step, k_eff]; omega
  have hr_exists : ∀ i : Fin n, ∃ ri : ℕ, ¬ p ∣ ri ∧ ((p : ℤ) ^ M_padic) ∣ ((ri : ℤ) ^ 3 - (q i : ℤ)) := fun i =>
    exists_coprime_pow_root_mod hp Nat.prime_three h3_ndvd_p h3_ndvd_pm1 hM_padic_pos (hq_p i)
  let r : Fin n → ℕ := fun i => (hr_exists i).choose
  have hr_ndvd : ∀ i : Fin n, ¬ p ∣ r i := fun i => (hr_exists i).choose_spec.1
  have hr_pow : ∀ i : Fin n, ((p : ℤ) ^ M_padic) ∣ ((r i : ℤ) ^ 3 - (q i : ℤ)) := fun i => (hr_exists i).choose_spec.2
  let μ_vec : (Fin n → ℤ) → Fin n → ℤ := fun lam i => lam i / 3
  let eps_vec : (Fin n → ℤ) → RadIdx n 3 := fun lam i => ⟨(lam i % 3).toNat, by omega⟩
  -- For every `lam ∈ S_k`, prove `ValGe p M_padic (truncExp S_log ((1/3) * α_lam) - (∏ q_i^(μ_i)) * (∏ r_i^(ε_i)))`!
  have hcube_approx : ∀ lam ∈ S_k,
      ValGe p (M_padic : ℤ)
        (truncExp S_log ((1 / 3 : ℚ) * (∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i))) -
          (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) * (∏ i : Fin n, (r i : ℚ) ^ (eps_vec lam i).val)) := fun lam hlam => by
    let α_lam : ℚ := ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)
    let ξ : ℚ := truncExp S_log ((1 / 3 : ℚ) * α_lam)
    let u : ℚ := (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) * (∏ i : Fin n, (r i : ℚ) ^ (eps_vec lam i).val)
    have hthird_eff : ValGe p (k_eff : ℤ) ((1 / 3 : ℚ) * α_lam) := by
      have hdiv := valGe_div_nat_of_not_dvd (hSk_α_val lam hlam) hp_ndvd_3
      have heq : (1 / 3 : ℚ) * α_lam = α_lam / ((3 : ℕ) : ℚ) := by push_cast; ring
      rwa [heq]
    have hξ0 : ValGe p 0 ξ := unified_truncExp_valGe_zero hn hthird_eff
    have hξ3_prod : ValGe p (M_padic : ℤ) (ξ ^ 3 - ∏ i : Fin n, (q i : ℚ) ^ (lam i)) := by
      have h1 : ValGe p ((S_log / 2 : ℕ) : ℤ) (ξ ^ 3 - truncExp S_log α_lam) := by
        have h := unified_truncExp_pow_valGe hn hS8 hthird_eff 3
        have heq : ((3 : ℕ) : ℚ) * ((1 / 3 : ℚ) * α_lam) = α_lam := by push_cast; ring
        rwa [heq] at h
      have h2 : ValGe p ((S_log / 2 : ℕ) : ℤ) (truncExp S_log α_lam - ∏ i : Fin n, (q i : ℚ) ^ (lam i)) := by
        simpa only [Nat.cast_one, one_mul, pow_one] using hSk_congr lam hlam 1
      have hrew : ξ ^ 3 - ∏ i : Fin n, (q i : ℚ) ^ (lam i) =
          (ξ ^ 3 - truncExp S_log α_lam) + (truncExp S_log α_lam - ∏ i : Fin n, (q i : ℚ) ^ (lam i)) := by ring
      rw [hrew]
      exact valGe_add (valGe_mono (by exact_mod_cast hM_padic_half) h1) (valGe_mono (by exact_mod_cast hM_padic_half) h2)
    have hq_zpow_val0 : ∀ (i : Fin n) (e : ℤ), ValGe p 0 ((q i : ℚ) ^ e) := fun i e => by
      have hval_q : padicValRat p (q i : ℚ) = 0 := by
        rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (hq_p i)]; simp
      right; rw [padicValRat.zpow (q i : ℚ), hval_q, mul_zero]
    have hr_pow_val0 : ∀ (i : Fin n) (e : ℕ), ValGe p 0 ((r i : ℚ) ^ e) := fun i e =>
      by simpa only [mul_zero] using valGe_pow (valGe_nat_zero (r i)) e
    have hu0 : ValGe p 0 u := by
      simpa only [add_zero] using valGe_mul (valGe_prod_zero fun i _ => hq_zpow_val0 i (μ_vec lam i))
        (valGe_prod_zero fun i _ => hr_pow_val0 i (eps_vec lam i).val)
    have hu_ne : u ≠ 0 := by
      refine mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega)))
        (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr fun h0 => hr_ndvd i (h0 ▸ dvd_zero p)))
    have hu_inv : ValGe p 0 u⁻¹ := by
      have hr_inv : ∀ (i : Fin n) (e : ℕ), ValGe p 0 (((r i : ℚ) ^ e)⁻¹) := fun i e => by
        have hval_r : padicValRat p (r i : ℚ) = 0 := by
          rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (hr_ndvd i)]; simp
        right; rw [padicValRat.inv, padicValRat.pow (r i : ℚ), hval_r, mul_zero, neg_zero]
      have hrew : u⁻¹ = (∏ i : Fin n, (q i : ℚ) ^ (-μ_vec lam i)) * (∏ i : Fin n, ((r i : ℚ) ^ (eps_vec lam i).val)⁻¹) := by
        dsimp only [u]; rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
        congr 1; refine Finset.prod_congr rfl fun i _ => (zpow_neg _ _).symm
      rw [hrew]
      simpa only [add_zero] using valGe_mul (valGe_prod_zero fun i _ => hq_zpow_val0 i (-μ_vec lam i))
        (valGe_prod_zero fun i _ => hr_inv i (eps_vec lam i).val)
    have hu3_prod : ValGe p (M_padic : ℤ) (u ^ 3 - ∏ i : Fin n, (q i : ℚ) ^ (lam i)) := by
      have hprod_split : (∏ i : Fin n, (q i : ℚ) ^ (lam i)) =
          (∏ i : Fin n, (q i : ℚ) ^ (3 * μ_vec lam i)) * (∏ i : Fin n, (q i : ℚ) ^ (eps_vec lam i).val) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
        rw [← zpow_natCast (q i : ℚ) (eps_vec lam i).val, ← zpow_add₀ hqi_ne]
        congr 1
        dsimp only [μ_vec, eps_vec]
        have h1 : 0 ≤ lam i % 3 := Int.emod_nonneg (lam i) (by norm_num)
        have h2 := Int.toNat_of_nonneg h1
        have h3 := Int.emod_add_mul_ediv (lam i) 3
        omega
      have hu3_eq : u ^ 3 = (∏ i : Fin n, (q i : ℚ) ^ (3 * μ_vec lam i)) *
          (∏ i : Fin n, ((r i : ℚ) ^ 3) ^ (eps_vec lam i).val) := by
        dsimp only [u]; rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [← zpow_natCast ((q i : ℚ) ^ (μ_vec lam i)) 3, ← _root_.zpow_mul, mul_comm]; rfl
        · refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hu3_eq, hprod_split, ← mul_sub]
      have hfac1 : ValGe p 0 (∏ i : Fin n, (q i : ℚ) ^ (3 * μ_vec lam i)) :=
        valGe_prod_zero fun i _ => hq_zpow_val0 i (3 * μ_vec lam i)
      have hfac2 : ValGe p (M_padic : ℤ)
          ((∏ i : Fin n, ((r i : ℚ) ^ 3) ^ (eps_vec lam i).val) - ∏ i : Fin n, (q i : ℚ) ^ (eps_vec lam i).val) := by
        have hint_dvd : ((p : ℤ) ^ M_padic) ∣
            ((∏ i : Fin n, ((r i : ℤ) ^ 3) ^ (eps_vec lam i).val) - ∏ i : Fin n, (q i : ℤ) ^ (eps_vec lam i).val) := by
          have hterm : ∀ i : Fin n, ((p : ℤ) ^ M_padic) ∣
              (((r i : ℤ) ^ 3) ^ (eps_vec lam i).val - (q i : ℤ) ^ (eps_vec lam i).val) := fun i =>
            dvd_trans (hr_pow i) (sub_dvd_pow_sub_pow _ _ _)
          have hprod_sub : ∀ (s : Finset (Fin n)) (a b : Fin n → ℤ),
              (∀ i ∈ s, ((p : ℤ) ^ M_padic) ∣ (a i - b i)) →
              ((p : ℤ) ^ M_padic) ∣ (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by
            intro s; induction s using Finset.induction_on with
            | empty => intro _ _ _; simp
            | insert a t ha ihT =>
              intro f₁ f₂ hfg
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have hrew : f₁ a * ∏ x ∈ t, f₁ x - f₂ a * ∏ x ∈ t, f₂ x =
                  (f₁ a - f₂ a) * ∏ x ∈ t, f₁ x + f₂ a * (∏ x ∈ t, f₁ x - ∏ x ∈ t, f₂ x) := by ring
              rw [hrew]
              exact dvd_add (dvd_mul_of_dvd_left (hfg a (Finset.mem_insert_self a t)) _)
                (dvd_mul_of_dvd_right (ihT f₁ f₂ fun x hx => hfg x (Finset.mem_insert_of_mem hx)) _)
          exact hprod_sub Finset.univ _ _ fun i _ => hterm i
        have hv := valGe_int_of_dvd hint_dvd
        simpa only [Int.cast_sub, Int.cast_prod, Int.cast_pow, Int.cast_natCast] using hv
      simpa only [zero_add] using valGe_mul hfac1 hfac2
    have hξ3_u3 : ValGe p (M_padic : ℤ) (ξ ^ 3 - u ^ 3) := by
      have hrew : ξ ^ 3 - u ^ 3 = (ξ ^ 3 - ∏ i : Fin n, (q i : ℚ) ^ (lam i)) -
          (u ^ 3 - ∏ i : Fin n, (q i : ℚ) ^ (lam i)) := by ring
      rw [hrew]; exact valGe_sub hξ3_prod hu3_prod
    -- Prove `ξ ≠ 0` and `ValGe p 0 ξ⁻¹` from `ValGe p 1 (ξ^3 - 1)`!
    have hprod_cong1 : ValGe p 1 ((∏ i : Fin n, (q i : ℚ) ^ (lam i)) - 1) := by
      have hdvd := pow_sub_pow_dvd_of_mem_congLattice (hSk_cong lam hlam)
      let X : ℕ := ∏ i : Fin n, q i ^ (lam i).toNat
      let Y : ℕ := ∏ i : Fin n, q i ^ (-lam i).toNat
      have hY_ndvd : ¬ p ∣ Y := hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
        (hp.coprime_iff_not_dvd.mpr (hq_p i)).pow_right _)
      have hY_ne : (Y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hY_ndvd (h0 ▸ dvd_zero p)
      have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ (lam i)) = (X : ℚ) / (Y : ℚ) := by
        have hsplit : ∀ i : Fin n, (q i : ℚ) ^ (lam i) = (q i : ℚ) ^ (lam i).toNat / (q i : ℚ) ^ (-lam i).toNat := fun i => by
          have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
          have hli : lam i = ((lam i).toNat : ℤ) - ((-lam i).toNat : ℤ) := by omega
          conv_lhs => rw [hli]
          rw [zpow_sub₀ hqi_ne, zpow_natCast, zpow_natCast]
        simp_rw [hsplit, Finset.prod_div_distrib]; simp [X, Y]
      rw [hprod_eq]
      have hrew : (X : ℚ) / (Y : ℚ) - 1 = ((((X : ℤ) - (Y : ℤ) : ℤ) : ℚ)) / (Y : ℚ) := by
        push_cast; field_simp [hY_ne]
      rw [hrew]
      exact valGe_mono (by exact_mod_cast congDepth_pos n p)
        (valGe_div_nat_of_not_dvd (valGe_int_of_dvd (by simpa [X, Y] using hdvd)) hY_ndvd)
    have hξ3_one : ValGe p 1 (ξ ^ 3 - 1) := by
      have hrew : ξ ^ 3 - 1 = (ξ ^ 3 - ∏ i : Fin n, (q i : ℚ) ^ (lam i)) +
          ((∏ i : Fin n, (q i : ℚ) ^ (lam i)) - 1) := by ring
      rw [hrew]
      exact valGe_add (valGe_mono (by exact_mod_cast hM_padic_pos) hξ3_prod) hprod_cong1
    have hξ_ne : ξ ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by norm_num : 3 ≠ 0), zero_sub] at hξ3_one
      rcases hξ3_one with h | h
      · norm_num at h
      · rw [padicValRat.neg, padicValRat.one] at h; omega
    have hξ_inv : ValGe p 0 ξ⁻¹ := by
      rcases hξ0 with h0 | hv0
      · exact absurd h0 hξ_ne
      · by_cases hv_pos : 1 ≤ padicValRat p ξ
        · exfalso
          have hv3 : ValGe p 1 (ξ ^ 3) := by
            right; rw [padicValRat.pow ξ]; omega
          have hneg1 : ValGe p 1 (-1 : ℚ) := by
            have : (-1 : ℚ) = (ξ ^ 3 - 1) - ξ ^ 3 := by ring
            rw [this]; exact valGe_sub hξ3_one hv3
          rcases hneg1 with h | h
          · norm_num at h
          · rw [padicValRat.neg, padicValRat.one] at h; omega
        · right; rw [padicValRat.inv]; omega
    exact valGe_sub_of_pow_coprime_valGe Nat.prime_three h3_ndvd_p h3_ndvd_pm1 hM_padic_pos
      hξ0 hu0 hξ_inv hu_inv hξ_ne hu_ne hξ3_u3
  -- Step 3: For every `s < H₀`, `τ ∈ simplexFinset d (T_curr - (2n+5)*Δ)`, show every mod-3 class sum vanishes!
  have hclass_van : ∀ s < H₀, ∀ τ ∈ simplexFinset d (T_curr - (2 * n + 5) * Δ), ∀ ε : RadIdx n 3,
      ∑ lam ∈ S_k.filter (fun l => eps_vec l = ε),
        (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ (3 ^ k * s + aShift 3 k) *
          (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) = 0 := by
    intro s hs τ hτ
    let x_frac : ℚ := (s : ℚ) + 1 / ((3 ^ (k + 1) : ℕ) : ℚ)
    let m_s : ℕ := 3 ^ k * s + aShift 3 k
    have hx_val0 : ValGe p 0 x_frac :=
      valGe_add (valGe_nat_zero s)
        (valGe_div_nat_of_not_dvd (valGe_nat_zero 1) fun h => hp_ndvd_3 (hp.dvd_of_dvd_pow h))
    -- Evaluate Hermite-interpolated `P_τ` at `x_frac = s + 1 / 3^(k+1)`!
    have hP_val : ValGe p (M_padic : ℤ)
        (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          truncExp M_cut ((((3 ^ k : ℕ) : ℚ) * x_frac + (aShift 3 k : ℚ)) * tildeAlpha lam)) := by
      have hT_big_eq : T_curr - R_step * Δ - Δ = T_curr - (2 * n + 5) * Δ := by
        dsimp only [R_step]; rw [Nat.sub_sub]; congr 1; ring
      have hHbig_ge16 : 16 ≤ H_big := le_trans hH₀ (Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow _ 2 (by norm_num)))
      have hH_big_T : Δ ≤ T_curr - R_step * Δ := by
        have : R_step * Δ + Δ = (2 * n + 5) * Δ := by dsimp only [R_step]; ring
        omega
      exact padic_hermite_eval_poly_valGe hn hHbig_ge16 hΔ hH_big_T (by norm_num : 2 ≤ 3)
        hS8 hSk hS_hd hS_khd hq_p hV_eff (fun lam _ => htilde_lin lam)
        hSk_α_val hSk_tilde_val hSk_tilde_diff hSk_congr hvan_big τ (hT_big_eq.symm ▸ hτ) x_frac hx_val0
    -- Approximate `truncExp M_cut ((m_s + 1/3) * tildeAlpha lam)` by `(∏ q_i^(lam_i))^m_s * u_lam`!
    have happrox_sum : ValGe p (M_padic : ℤ)
        (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
          ((∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) * (∏ i : Fin n, (r i : ℚ) ^ (eps_vec lam i).val))) := by
      have hdiff : ValGe p (M_padic : ℤ)
          ((∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              truncExp M_cut ((((3 ^ k : ℕ) : ℚ) * x_frac + (aShift 3 k : ℚ)) * tildeAlpha lam)) -
           (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
              ((∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) * (∏ i : Fin n, (r i : ℚ) ^ (eps_vec lam i).val)))) := by
        rw [← Finset.sum_sub_distrib]
        refine valGe_sum fun lam hlam => ?_
        have hcoeff_eq : (((3 ^ k : ℕ) : ℚ) * x_frac + (aShift 3 k : ℚ)) = (m_s : ℚ) + 1 / 3 := by
          dsimp only [x_frac, m_s]; push_cast; rw [pow_succ]; field_simp; ring
        rw [hcoeff_eq]
        let α_lam : ℚ := ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)
        let u_lam : ℚ := (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) * (∏ i : Fin n, (r i : ℚ) ^ (eps_vec lam i).val)
        have hms_third0 : ValGe p 0 ((m_s : ℚ) + 1 / 3) :=
          valGe_add (valGe_nat_zero m_s) (valGe_div_nat_of_not_dvd (valGe_nat_zero 1) hp_ndvd_3)
        have ha_t : ValGe p (k_eff : ℤ) (((m_s : ℚ) + 1 / 3) * tildeAlpha lam) := by
          simpa only [zero_add] using valGe_mul hms_third0 (hSk_tilde_val lam hlam)
        have ha_α : ValGe p (k_eff : ℤ) (((m_s : ℚ) + 1 / 3) * α_lam) := by
          simpa only [zero_add] using valGe_mul hms_third0 (hSk_α_val lam hlam)
        have hm_α : ValGe p (k_eff : ℤ) ((m_s : ℚ) * α_lam) := by
          simpa only [zero_add] using valGe_mul (valGe_nat_zero m_s) (hSk_α_val lam hlam)
        have hthird_α : ValGe p (k_eff : ℤ) ((1 / 3 : ℚ) * α_lam) := by
          simpa only [zero_add, Nat.cast_one, Nat.cast_ofNat] using valGe_mul (valGe_div_nat_of_not_dvd (valGe_nat_zero 1) hp_ndvd_3) (hSk_α_val lam hlam)
        have h1 : ValGe p (M_padic : ℤ)
            (truncExp M_cut (((m_s : ℚ) + 1 / 3) * tildeAlpha lam) -
             truncExp S_log (((m_s : ℚ) + 1 / 3) * tildeAlpha lam)) := by
          have hsub := valGe_neg (valGe_truncExp_sub_of_le_kEff (M_cut := M_cut) (S := S_log) hk_eff_cond (by dsimp only [M_cut, H_big, R_step]; omega) ha_t)
          rw [neg_sub] at hsub
          refine valGe_mono ?_ hsub
          dsimp only [M_padic, M_cut]
          have heq1 : k_eff * H_big * Δ = k_eff * (H_big * Δ) := by ring
          have heq2 : 3 * k_eff * (H_big * Δ) = 3 * (k_eff * (H_big * Δ)) := by ring
          rw [heq1, heq2]; omega
        have h2 : ValGe p (M_padic : ℤ)
            (truncExp S_log (((m_s : ℚ) + 1 / 3) * tildeAlpha lam) -
             truncExp S_log (((m_s : ℚ) + 1 / 3) * α_lam)) := by
          have hsub_in : ValGe p V_eff (((m_s : ℚ) + 1 / 3) * tildeAlpha lam - ((m_s : ℚ) + 1 / 3) * α_lam) := by
            rw [← mul_sub]; simpa only [zero_add] using valGe_mul hms_third0 (hSk_tilde_diff lam hlam)
          refine valGe_mono (le_trans ?_ hV_eff) (valGe_truncExp_sub_truncExp_of_kEff hk_eff_cond ha_t ha_α hsub_in)
          dsimp only [M_padic, H_big, R_step, k_eff]; omega
        have h3 : ValGe p (M_padic : ℤ)
            (truncExp S_log (((m_s : ℚ) + 1 / 3) * α_lam) -
             truncExp S_log ((m_s : ℚ) * α_lam) * truncExp S_log ((1 / 3 : ℚ) * α_lam)) := by
          have hadd := valGe_neg (unified_truncExp_add_valGe hn hS8 hm_α hthird_α)
          rw [neg_sub, ← add_mul] at hadd
          exact valGe_mono (by exact_mod_cast hM_padic_half) hadd
        have h4 : ValGe p (M_padic : ℤ)
            (truncExp S_log ((m_s : ℚ) * α_lam) * truncExp S_log ((1 / 3 : ℚ) * α_lam) -
             (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * u_lam) := by
          have hA : ValGe p (M_padic : ℤ)
              (truncExp S_log ((m_s : ℚ) * α_lam) - (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s) := by
            simpa only [one_mul] using valGe_mono (by exact_mod_cast hM_padic_half) (hSk_congr lam hlam m_s)
          have hB : ValGe p (M_padic : ℤ) (truncExp S_log ((1 / 3 : ℚ) * α_lam) - u_lam) := hcube_approx lam hlam
          have hB0 : ValGe p 0 (truncExp S_log ((1 / 3 : ℚ) * α_lam)) := unified_truncExp_valGe_zero hn hthird_α
          have hP0 : ValGe p 0 ((∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s) := by
            have hq_zpow0 : ∀ i : Fin n, ValGe p 0 ((q i : ℚ) ^ (lam i)) := fun i => by
              have hval_q : padicValRat p (q i : ℚ) = 0 := by
                rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd (hq_p i)]; simp
              right; rw [padicValRat.zpow (q i : ℚ), hval_q, mul_zero]
            simpa only [mul_zero] using valGe_pow (valGe_prod_zero fun i _ => hq_zpow0 i) m_s
          have hrew : truncExp S_log ((m_s : ℚ) * α_lam) * truncExp S_log ((1 / 3 : ℚ) * α_lam) -
              (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * u_lam =
              (truncExp S_log ((m_s : ℚ) * α_lam) - (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s) *
                truncExp S_log ((1 / 3 : ℚ) * α_lam) +
              (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
                (truncExp S_log ((1 / 3 : ℚ) * α_lam) - u_lam) := by ring
          rw [hrew]
          exact valGe_add (by simpa only [add_zero] using valGe_mul hA hB0)
            (by simpa only [zero_add] using valGe_mul hP0 hB)
        have htot : ValGe p (M_padic : ℤ)
            (truncExp M_cut (((m_s : ℚ) + 1 / 3) * tildeAlpha lam) -
             (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * u_lam) := by
          have hrew : truncExp M_cut (((m_s : ℚ) + 1 / 3) * tildeAlpha lam) -
              (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * u_lam =
              (truncExp M_cut (((m_s : ℚ) + 1 / 3) * tildeAlpha lam) - truncExp S_log (((m_s : ℚ) + 1 / 3) * tildeAlpha lam)) +
              (truncExp S_log (((m_s : ℚ) + 1 / 3) * tildeAlpha lam) - truncExp S_log (((m_s : ℚ) + 1 / 3) * α_lam)) +
              (truncExp S_log (((m_s : ℚ) + 1 / 3) * α_lam) - truncExp S_log ((m_s : ℚ) * α_lam) * truncExp S_log ((1 / 3 : ℚ) * α_lam)) +
              (truncExp S_log ((m_s : ℚ) * α_lam) * truncExp S_log ((1 / 3 : ℚ) * α_lam) -
                (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * u_lam) := by ring
          rw [hrew]; exact valGe_add (valGe_add (valGe_add h1 h2) h3) h4
        have hpull : (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              truncExp M_cut (((m_s : ℚ) + 1 / 3) * tildeAlpha lam) -
            (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * u_lam =
            (((c_k lam * ∏ j : Fin d, (etaLat lam j) ^ (τ j) : ℤ) : ℚ)) *
              (truncExp M_cut (((m_s : ℚ) + 1 / 3) * tildeAlpha lam) -
                (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * u_lam) := by push_cast; ring
        rw [hpull]; simpa only [zero_add] using valGe_mul (valGe_int_zero _) htot
      have hrew : (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
            ((∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) * (∏ i : Fin n, (r i : ℚ) ^ (eps_vec lam i).val))) =
          (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            truncExp M_cut ((((3 ^ k : ℕ) : ℚ) * x_frac + (aShift 3 k : ℚ)) * tildeAlpha lam)) -
          ((∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            truncExp M_cut ((((3 ^ k : ℕ) : ℚ) * x_frac + (aShift 3 k : ℚ)) * tildeAlpha lam)) -
          (∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
            ((∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) * (∏ i : Fin n, (r i : ℚ) ^ (eps_vec lam i).val)))) := by ring
      rw [hrew]; exact valGe_sub hP_val hdiff
    -- Clear denominators with `Q_third := ∏ i, q i ^ ((2 * s + 3) * L_max i)` and apply `radMat (ℓ = 3)`!
    let Q_third : ℕ := ∏ i : Fin n, q i ^ ((2 * s + 3) * L_max i)
    have hμ_le_L : ∀ lam ∈ S_k, ∀ i : Fin n, (μ_vec lam i).natAbs ≤ L_max i := fun lam hlam i => by
      have h1 : (lam i).natAbs ≤ 2 * L_max i := by
        have h3k1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
        have := hSk_L lam hlam i
        have := Nat.mul_le_mul_right (lam i).natAbs h3k1; omega
      dsimp only [μ_vec]; omega
    have hms_le : m_s ≤ (s + 1) * 3 ^ k := by
      have ha := aShift_le_pow (by norm_num : 2 ≤ 3) k
      dsimp only [m_s]; nlinarith only [ha]
    have hexp_nn : ∀ lam ∈ S_k, ∀ i : Fin n,
        0 ≤ (((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i := fun lam hlam i => by
      have hli : m_s * (lam i).natAbs ≤ 2 * (s + 1) * L_max i := by
        have h1 := Nat.mul_le_mul_right (lam i).natAbs hms_le
        have h2 := Nat.mul_le_mul_left (s + 1) (hSk_L lam hlam i)
        have heq1 : (s + 1) * 3 ^ k * (lam i).natAbs = (s + 1) * (3 ^ k * (lam i).natAbs) := by ring
        have heq2 : (s + 1) * (2 * L_max i) = 2 * (s + 1) * L_max i := by ring
        omega
      have habs : -((lam i).natAbs : ℤ) ≤ lam i := by
        have := neg_abs_le (lam i); rwa [Int.abs_eq_natAbs] at this
      have hmul : -((m_s * (lam i).natAbs : ℕ) : ℤ) ≤ (m_s : ℤ) * lam i := by
        rw [Nat.cast_mul]; nlinarith only [habs, Int.natCast_nonneg m_s]
      have hμ_lb : -((L_max i : ℕ) : ℤ) ≤ μ_vec lam i := by
        have := neg_abs_le (μ_vec lam i); rw [Int.abs_eq_natAbs] at this
        have := hμ_le_L lam hlam i; omega
      have hli_z : ((m_s * (lam i).natAbs : ℕ) : ℤ) ≤ ((2 * (s + 1) * L_max i : ℕ) : ℤ) := by exact_mod_cast hli
      push_cast at hmul hli_z ⊢; linarith only [hmul, hμ_lb, hli_z]
    let C_cls : RadIdx n 3 → ℤ := fun ε =>
      ∑ lam ∈ S_k.filter (fun l => eps_vec l = ε),
        c_k lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
          ∏ i : Fin n, (q i : ℤ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat
    have heval_dvd : ((p : ℤ) ^ M_padic) ∣
        (∑ ε : RadIdx n 3, C_cls ε * ∏ i : Fin n, (r i : ℤ) ^ (ε i).val) := by
      apply int_pow_dvd_of_valGe_int
      have hrew : ((∑ ε : RadIdx n 3, C_cls ε * ∏ i : Fin n, (r i : ℤ) ^ (ε i).val : ℤ) : ℚ) =
          (Q_third : ℚ) * ∑ lam ∈ S_k, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
            ((∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) * (∏ i : Fin n, (r i : ℚ) ^ (eps_vec lam i).val)) := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_fiberwise_of_maps_to (s := S_k) (t := Finset.univ) (g := eps_vec) (fun _ _ => Finset.mem_univ _)]
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
        refine Finset.sum_congr rfl fun ε _ => ?_
        dsimp only [C_cls]
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun lam hlam_f => ?_
        have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
        have hε_eq : eps_vec lam = ε := (Finset.mem_filter.mp hlam_f).2
        rw [hε_eq]
        have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat) =
            (Q_third : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) := by
          dsimp only [Q_third]; push_cast
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
          rw [← zpow_natCast (q i : ℚ), ← zpow_natCast (q i : ℚ) ((2 * s + 3) * L_max i),
              ← zpow_natCast ((q i : ℚ) ^ (lam i)) m_s, ← _root_.zpow_mul, mul_comm (lam i) (m_s : ℤ),
              ← zpow_add₀ hqi_ne, ← zpow_add₀ hqi_ne]
          congr 1; exact Int.toNat_of_nonneg (hexp_nn lam hlam i)
        rw [hprod_eq]; ring
      rw [hrew]; simpa only [zero_add] using valGe_mul (valGe_nat_zero Q_third) happrox_sum
    have hdet_dvd : ((p : ℤ) ^ M_padic) ∣ (radMat (by norm_num : 0 < 3) q C_cls).det :=
      radMat_padic_dvd (by norm_num : 0 < 3) (r := fun i => (r i : ℤ)) hr_pow heval_dvd
    -- Bound `|C_cls ε|` and apply `radMat3_det_abs_le` + `besicovitch_prime_root_det_ne_zero`!
    let W_shift : ℝ := ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
    let M_C : ℝ := (S₀.card : ℝ) * (C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T₀ * Real.exp ((4 * (H₀ : ℝ) + 4) * W_shift)
    have hW_nn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hMC_ge1 : 1 ≤ M_C := by
      have ha : (1 : ℝ) ≤ (S₀.card : ℝ) := by exact_mod_cast hS₀_pos
      have hb : (1 : ℝ) ≤ (C_coef : ℝ) := by exact_mod_cast hC_pos
      have hc : (1 : ℝ) ≤ ((2 * E_max : ℕ) : ℝ) ^ T₀ := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * E_max))
      have hd : (1 : ℝ) ≤ Real.exp ((4 * (H₀ : ℝ) + 4) * W_shift) := Real.one_le_exp (by positivity)
      have hab : (1 : ℝ) ≤ (S₀.card : ℝ) * (C_coef : ℝ) := by nlinarith only [ha, hb]
      have habc : (1 : ℝ) ≤ (S₀.card : ℝ) * (C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T₀ := by nlinarith only [hab, hc]
      dsimp only [M_C]; nlinarith only [habc, hd]
    have hC_bd : ∀ ε : RadIdx n 3, |(C_cls ε : ℝ)| ≤ M_C := fun ε => by
      dsimp only [C_cls]; push_cast
      calc |∑ lam ∈ S_k.filter (fun l => eps_vec l = ε), _|
          ≤ ∑ lam ∈ S_k.filter (fun l => eps_vec l = ε),
              |(c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
                ∏ i : Fin n, (q i : ℝ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _lam ∈ S_k.filter (fun l => eps_vec l = ε),
              ((C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T₀ * Real.exp ((4 * (H₀ : ℝ) + 4) * W_shift)) := by
            refine Finset.sum_le_sum fun lam hlam_f => ?_
            have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
            rw [abs_mul, abs_mul]
            have hc_le : |(c_k lam : ℝ)| ≤ (C_coef : ℝ) := by exact_mod_cast hck_bd lam hlam
            have hτ_T₀ : ∑ j : Fin d, τ j ≤ T₀ := le_trans (mem_simplexFinset.mp hτ) (le_trans (Nat.sub_le _ _) hT_le)
            have heta_le : |∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)| ≤ ((2 * E_max : ℕ) : ℝ) ^ T₀ := by
              rw [Finset.abs_prod]
              calc ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)|
                  ≤ ∏ j : Fin d, ((2 * E_max : ℕ) : ℝ) ^ (τ j) := by
                    gcongr with j _; rw [abs_pow]
                    exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hSk_E lam hlam j) _
                _ = ((2 * E_max : ℕ) : ℝ) ^ (∑ j : Fin d, τ j) := Finset.prod_pow_eq_pow_sum _ _ _
                _ ≤ ((2 * E_max : ℕ) : ℝ) ^ T₀ := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 2 * E_max)) hτ_T₀
            have hq_le : |∏ i : Fin n, (q i : ℝ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat| ≤
                Real.exp ((4 * (H₀ : ℝ) + 4) * W_shift) := by
              rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)]
              dsimp only [W_shift]; rw [Finset.mul_sum, Real.exp_sum]
              gcongr with i _
              have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
              have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith only [hqi1]
              have hexp_ub : ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat ≤
                  (4 * H₀ + 4) * L_max i := by
                have hli : m_s * (lam i).natAbs ≤ 2 * (s + 1) * L_max i := by
                  have ha := Nat.mul_le_mul_right (lam i).natAbs hms_le
                  have hb := Nat.mul_le_mul_left (s + 1) (hSk_L lam hlam i)
                  have heq1 : (s + 1) * 3 ^ k * (lam i).natAbs = (s + 1) * (3 ^ k * (lam i).natAbs) := by ring
                  have heq2 : (s + 1) * (2 * L_max i) = 2 * (s + 1) * L_max i := by ring
                  omega
                have hl : lam i ≤ ((lam i).natAbs : ℤ) := by have := le_abs_self (lam i); rwa [Int.abs_eq_natAbs] at this
                have hmul : (m_s : ℤ) * lam i ≤ ((m_s * (lam i).natAbs : ℕ) : ℤ) := by
                  rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg m_s)
                have hμ_ub : μ_vec lam i ≤ (L_max i : ℤ) := by
                  have := le_abs_self (μ_vec lam i); rw [Int.abs_eq_natAbs] at this
                  have := hμ_le_L lam hlam i; omega
                have hli_z : ((m_s * (lam i).natAbs : ℕ) : ℤ) ≤ ((2 * (s + 1) * L_max i : ℕ) : ℤ) := by exact_mod_cast hli
                have hs_z : (s : ℤ) + 1 ≤ (H₀ : ℤ) := by exact_mod_cast hs
                have hL_nn : (0 : ℤ) ≤ (L_max i : ℤ) := Nat.cast_nonneg _
                have hsum_z : (((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i ≤
                    (((4 * H₀ + 4) * L_max i : ℕ) : ℤ) := by
                  push_cast at hmul hli_z ⊢; nlinarith only [hmul, hμ_ub, hli_z, hs_z, hL_nn]
                exact Int.toNat_le.mpr hsum_z
              calc (q i : ℝ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat
                  ≤ (q i : ℝ) ^ ((4 * H₀ + 4) * L_max i) := pow_le_pow_right₀ hqi1 hexp_ub
                _ = Real.exp ((((4 * H₀ + 4) * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by
                    rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
                _ ≤ Real.exp ((4 * (H₀ : ℝ) + 4) * ((w i : ℝ) * (L_max i : ℝ))) := by
                    refine Real.exp_le_exp.mpr ?_; push_cast
                    have hnn : 0 ≤ (4 * (H₀ : ℝ) + 4) * (L_max i : ℝ) := by positivity
                    have := mul_le_mul_of_nonneg_left (hw_log i) hnn; linarith only [this]
            exact mul_le_mul (mul_le_mul hc_le heta_le (abs_nonneg _) (Nat.cast_nonneg _)) hq_le (abs_nonneg _) (by positivity)
        _ ≤ M_C := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_le : ((S_k.filter (fun l => eps_vec l = ε)).card : ℝ) ≤ (S₀.card : ℝ) := by
              exact_mod_cast le_trans (Finset.card_filter_le _ _) hSk_card
            have := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ (C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T₀ * Real.exp ((4 * (H₀ : ℝ) + 4) * W_shift))
            dsimp only [M_C]; linarith only [this]
    have hC_zero : ∀ ε : RadIdx n 3, ∀ i : Fin n, L_max i = 0 → (ε i).val ≠ 0 → C_cls ε = 0 := fun ε i hLi hεi => by
      dsimp only [C_cls]
      refine Finset.sum_eq_zero fun lam hlam_f => ?_
      exfalso
      have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
      have hε_eq : eps_vec lam = ε := (Finset.mem_filter.mp hlam_f).2
      have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
      have hli0 : lam i = 0 := by
        have h := hSk_L lam hlam i
        rw [hLi, mul_zero] at h
        have hna : (lam i).natAbs = 0 := by
          rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h) with h0 | h0
          · omega
          · exact h0
        exact Int.natAbs_eq_zero.mp hna
      have : (ε i).val = 0 := by
        rw [← hε_eq]; dsimp only [eps_vec]; simp [hli0]
      exact hεi this
    have hdet_lt : |((radMat (by norm_num : 0 < 3) q C_cls).det : ℝ)| < (p : ℝ) ^ M_padic := by
      have hdet_le := radMat3_det_abs_le hq2 hw_log hMC_ge1 hC_bd hC_zero
      have hbase_pos : 0 < (3 : ℝ) ^ n * M_C * Real.exp W_shift := by positivity
      have hlog_base : Real.log ((3 : ℝ) ^ n * M_C * Real.exp W_shift) <
          (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) := by
        have hS₀_pos_r : (0 : ℝ) < (S₀.card : ℝ) := by exact_mod_cast hS₀_pos
        have hC_pos_r : (0 : ℝ) < (C_coef : ℝ) := by exact_mod_cast hC_pos
        have hE_pos_r : (0 : ℝ) < ((2 * E_max : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * E_max)
        have hlog_MC : Real.log M_C = Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) +
            (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) + (4 * (H₀ : ℝ) + 4) * W_shift := by
          dsimp only [M_C]
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
              Real.log_mul (by positivity) (pow_pos hE_pos_r T₀).ne',
              Real.log_mul hS₀_pos_r.ne' hC_pos_r.ne', Real.log_pow, Real.log_exp]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by linarith only [hMC_ge1]),
            Real.log_pow, Real.log_exp, hlog_MC]
        have hH₀_ge16_r : (16 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀
        have hlin_H : (4 * (H₀ : ℝ) + 5) * W_shift < (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
          have h1 : (4 * (H₀ : ℝ) + 5) * W_shift ≤ (H₀ : ℝ) * (8 * W_shift) := by nlinarith only [hW_nn, hH₀_ge16_r]
          have h2 := mul_lt_mul_of_pos_left harch_lin (by linarith only [hH₀_ge16_r] : (0 : ℝ) < (H₀ : ℝ))
          dsimp only [k_eff]; push_cast; linarith only [h1, h2]
        have hpos_rhs : 0 < (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) := by
          have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp2r])
          have h1 : 0 < (k_eff * H₀ * Δ : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hk_eff_pos (by omega)) hΔ
          exact mul_pos h1 hlogp
        dsimp only [k_eff] at hpos_rhs hlin_H ⊢; linarith only [harch_const, hlin_H, hpos_rhs]
      have h3n_le_2 : (3 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n + 1) := by
        have hnat : 3 ^ n ≤ 2 ^ (2 * n + 1) := by
          calc 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
            _ = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            _ ≤ 2 ^ (2 * n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hnat
      have hlog_pow : Real.log (((3 : ℝ) ^ n * M_C * Real.exp W_shift) ^ (3 ^ n)) <
          Real.log ((p : ℝ) ^ M_padic) := by
        rw [Real.log_pow, Real.log_pow, hM_padic_eq]
        push_cast
        have h1 : (3 : ℝ) ^ n * Real.log ((3 : ℝ) ^ n * M_C * Real.exp W_shift) <
            (3 : ℝ) ^ n * ((k_eff : ℝ) * (H₀ : ℝ) * (Δ : ℝ) * Real.log (p : ℝ)) :=
          mul_lt_mul_of_pos_left (by simpa [Nat.cast_mul] using hlog_base) (pow_pos (by norm_num) n)
        have hrhs_nn : 0 ≤ (k_eff : ℝ) * (H₀ : ℝ) * (Δ : ℝ) * Real.log (p : ℝ) := by
          have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hp2r]))
        have h2 := mul_le_mul_of_nonneg_right h3n_le_2 hrhs_nn
        linarith only [h1, h2]
      exact lt_of_le_of_lt hdet_le ((Real.log_lt_log_iff (pow_pos hbase_pos _) (pow_pos (by exact_mod_cast hp.pos) _)).mp hlog_pow)
    have hdet_zero : (radMat (by norm_num : 0 < 3) q C_cls).det = 0 := by
      by_contra hne
      rcases hdet_dvd with ⟨t, ht⟩
      have ht_ne : t ≠ 0 := fun h0 => hne (by rw [ht, h0, mul_zero])
      have ht1 : (1 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast Int.one_le_abs ht_ne
      have habs : (p : ℝ) ^ M_padic ≤ |((radMat (by norm_num : 0 < 3) q C_cls).det : ℝ)| := by
        have hcast : ((radMat (by norm_num : 0 < 3) q C_cls).det : ℝ) = (p : ℝ) ^ M_padic * (t : ℝ) := by exact_mod_cast ht
        rw [hcast, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ M_padic)]
        exact le_mul_of_one_le_right (by positivity) ht1
      linarith only [habs, hdet_lt]
    have hC_all_zero : ∀ ε : RadIdx n 3, C_cls ε = 0 := by
      intro ε; by_contra hne
      exact besicovitch_prime_root_det_ne_zero Nat.prime_three hinj hprime ⟨ε, hne⟩ hdet_zero
    intro ε
    have hC0 : (C_cls ε : ℚ) = 0 := by rw [hC_all_zero ε, Int.cast_zero]
    have hQ_ne : (Q_third : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (by have := hq2 i; omega))
    have hrew : (C_cls ε : ℚ) = (Q_third : ℚ) * ∑ lam ∈ S_k.filter (fun l => eps_vec l = ε),
        (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
          (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) := by
      dsimp only [C_cls]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam hlam_f => ?_
      have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
      have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ ((((2 * s + 3) * L_max i : ℕ) : ℤ) + (m_s : ℤ) * lam i + μ_vec lam i).toNat) =
          (Q_third : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) := by
        dsimp only [Q_third]; push_cast
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
        rw [← zpow_natCast (q i : ℚ), ← zpow_natCast (q i : ℚ) ((2 * s + 3) * L_max i),
            ← zpow_natCast ((q i : ℚ) ^ (lam i)) m_s, ← _root_.zpow_mul, mul_comm (lam i) (m_s : ℤ),
            ← zpow_add₀ hqi_ne, ← zpow_add₀ hqi_ne]
        congr 1; exact Int.toNat_of_nonneg (hexp_nn lam hlam i)
      rw [hprod_eq]; ring
    rw [hrew] at hC0
    exact (mul_eq_zero.mp hC0).resolve_left hQ_ne
  -- Step 4: Pick `lam₀ ∈ S_k` with `c_k lam₀ ≠ 0`, shift & divide by 3!
  rcases hck_nz with ⟨lam₀, hlam₀_mem, hck_lam₀⟩
  let ε₀ : RadIdx n 3 := eps_vec lam₀
  let F₀ : Finset (Fin n → ℤ) := S_k.filter (fun l => eps_vec l = ε₀)
  have hlam₀_F₀ : lam₀ ∈ F₀ := Finset.mem_filter.mpr ⟨hlam₀_mem, rfl⟩
  let halfMap : (Fin n → ℤ) → (Fin n → ℤ) := fun lam i => (lam i - lam₀ i) / 3
  have hF₀_prop : ∀ lam ∈ F₀, lam ∈ S_k ∧
      (∀ i : Fin n, lam i = 3 * halfMap lam i + lam₀ i) ∧
      (∀ i : Fin n, μ_vec lam i = halfMap lam i + μ_vec lam₀ i) := fun lam hlam_f => by
    have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
    have hε_eq : eps_vec lam = ε₀ := (Finset.mem_filter.mp hlam_f).2
    have hmod_eq : ∀ i : Fin n, lam i % 3 = lam₀ i % 3 := fun i => by
      have hi := congrArg Fin.val (congrFun hε_eq i)
      dsimp only [eps_vec, ε₀] at hi
      have h1 : 0 ≤ lam i % 3 := Int.emod_nonneg (lam i) (by norm_num)
      have h2 : 0 ≤ lam₀ i % 3 := Int.emod_nonneg (lam₀ i) (by norm_num)
      omega
    have h3eq : ∀ i : Fin n, lam i = 3 * halfMap lam i + lam₀ i := fun i => by
      dsimp only [halfMap]
      have h1 := Int.emod_add_mul_ediv (lam i) 3
      have h2 := Int.emod_add_mul_ediv (lam₀ i) 3
      have h3 := hmod_eq i
      have hdvd : (3 : ℤ) ∣ (lam i - lam₀ i) := ⟨lam i / 3 - lam₀ i / 3, by omega⟩
      have := Int.mul_ediv_cancel' hdvd; omega
    have hμ_eq : ∀ i : Fin n, μ_vec lam i = halfMap lam i + μ_vec lam₀ i := fun i => by
      dsimp only [μ_vec, halfMap]
      have h1 := Int.emod_add_mul_ediv (lam i) 3
      have h2 := Int.emod_add_mul_ediv (lam₀ i) 3
      have h3 := hmod_eq i
      have h4 := h3eq i
      omega
    exact ⟨hlam, h3eq, hμ_eq⟩
  have hrecover : ∀ lam ∈ F₀, (3 : ℤ) • halfMap lam + lam₀ = lam := fun lam hlam_f => by
    funext i; have := (hF₀_prop lam hlam_f).2.1 i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
  have hhalf_inj : Set.InjOn halfMap F₀ := fun l₁ hl₁ l₂ hl₂ heq => by
    rw [← hrecover l₁ hl₁, ← hrecover l₂ hl₂, heq]
  let S_next : Finset (Fin n → ℤ) := F₀.image halfMap
  let c_next : (Fin n → ℤ) → ℤ := fun ν => c_k ((3 : ℤ) • ν + lam₀)
  let z_next : Fin n → ℤ := z_k - (3 ^ k : ℤ) • lam₀
  refine ⟨S_next, c_next, z_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans Finset.card_image_le (Finset.card_filter_le _ _)
  · -- `ν ∈ S_next ⇒ ν ∈ ℤ-rowspan(A_star)` via `mem_congLattice_of_three_smul_p2` + `hsat`!
    intro ν hν
    rcases Finset.mem_image.mp hν with ⟨lam, hlam_f, rfl⟩
    have hlam := (Finset.mem_filter.mp hlam_f).1
    have h3eq : (3 : ℤ) • halfMap lam = lam - lam₀ := by
      have hrec := hrecover lam hlam_f
      funext i; have := congrFun hrec i; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this ⊢; omega
    have h3_cong : ((3 : ℤ) • halfMap lam) ∈ congLattice p (congDepth n p) q hcop := by
      rw [h3eq]; exact (congLattice p (congDepth n p) q hcop).sub_mem (hSk_cong lam hlam) (hSk_cong lam₀ hlam₀_mem)
    have hν_cong : halfMap lam ∈ congLattice p (congDepth n p) q hcop := by
      subst hp2
      exact mem_congLattice_of_three_smul_p2 (congDepth_pos n 2) hq_p hcop h3_cong
    rcases hSk_span lam hlam with ⟨c₁, hc₁⟩
    rcases hSk_span lam₀ hlam₀_mem with ⟨c₀, hc₀⟩
    refine hsat (halfMap lam) hν_cong ⟨fun u => ((c₁ u - c₀ u : ℤ) : ℚ) / 3, fun i => ?_⟩
    have h3i : (3 : ℤ) * halfMap lam i = ∑ u : Fin r_star, (c₁ u - c₀ u) * A_star u i := by
      have h1 := congrFun h3eq i
      have h2 := congrFun hc₁ i
      have h3 := congrFun hc₀ i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.vecMul, dotProduct] at h1 h2 h3
      rw [h1, h2, h3, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    have h3q : (3 : ℚ) * (halfMap lam i : ℚ) = ∑ u : Fin r_star, ((c₁ u - c₀ u : ℤ) : ℚ) * (A_star u i : ℚ) := by
      exact_mod_cast h3i
    have hdiv : ∑ u : Fin r_star, (((c₁ u - c₀ u : ℤ) : ℚ) / 3) * (A_star u i : ℚ) =
        (∑ u : Fin r_star, ((c₁ u - c₀ u : ℤ) : ℚ) * (A_star u i : ℚ)) / 3 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [hdiv, ← h3q]; ring
  · refine ⟨0, ?_, ?_⟩
    · have h0eq : halfMap lam₀ = 0 := by funext i; simp [halfMap]
      rw [← h0eq]; exact Finset.mem_image_of_mem halfMap hlam₀_F₀
    · simpa [c_next] using hck_lam₀
  · intro ν hν
    rcases Finset.mem_image.mp hν with ⟨lam, hlam_f, rfl⟩
    dsimp only [c_next]; rw [hrecover lam hlam_f]
    exact hck_bd lam (Finset.mem_filter.mp hlam_f).1
  · right
    have hneg_eq : -z_next = ((3 ^ k : ℤ) • lam₀) - z_k := by dsimp only [z_next]; abel
    rw [hneg_eq]; exact hSk_diff lam₀ hlam₀_mem
  · intro ν hν
    rcases Finset.mem_image.mp hν with ⟨lam, hlam_f, rfl⟩
    have hlam := (Finset.mem_filter.mp hlam_f).1
    have heq : ((3 ^ (k + 1) : ℤ) • halfMap lam) - z_next = ((3 ^ k : ℤ) • lam) - z_k := by
      have hrec := hrecover lam hlam_f
      funext i
      have hi := congrFun hrec i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, z_next] at hi ⊢
      rw [pow_succ]; linear_combination (3 ^ k : ℤ) * hi
    rw [heq]; exact hSk_diff lam hlam
  · -- Vanishing of `PhiLatPadicShift` at round `k + 1` via `multivar_binomial_shift_cancel_gen (ℓ := 3)`!
    intro s hs
    let m_s : ℕ := 3 ^ k * s + aShift 3 k
    let m_next : ℕ := 3 ^ (k + 1) * s + aShift 3 (k + 1)
    have hm_rel : m_next = 3 * m_s + 1 := by
      dsimp only [m_next, m_s]; rw [← aShift_succ_three k, pow_succ]; ring
    let base₀ : ℚ := (∏ i : Fin n, (q i : ℚ) ^ (lam₀ i)) ^ m_s *
        ∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam₀ i)
    have hbase₀_ne : base₀ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))))
        (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega)))
    have hshift_van : ∀ τ ∈ simplexFinset d (T_curr - (2 * n + 5) * Δ),
        ∑ ν ∈ S_next,
          ((c_next ν : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ m_next) *
          (∏ j : Fin d, ((etaLat lam₀ j : ℚ) + (3 : ℚ) * (etaLat ν j : ℚ)) ^ (τ j)) = 0 := by
      intro τ hτ
      have h0 := hclass_van s hs τ hτ ε₀
      have hrew_sum : ∑ lam ∈ F₀,
            (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
              (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) =
          base₀ * ∑ ν ∈ S_next,
            ((c_next ν : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ m_next) *
            (∏ j : Fin d, ((etaLat lam₀ j : ℚ) + (3 : ℚ) * (etaLat ν j : ℚ)) ^ (τ j)) := by
        dsimp only [S_next]
        rw [Finset.sum_image hhalf_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam hlam_f => ?_
        have ⟨_, h3eq, hμ_eq⟩ := hF₀_prop lam hlam_f
        let ν := halfMap lam
        have heta_eq : ∀ j : Fin d, (etaLat lam j : ℚ) = (etaLat lam₀ j : ℚ) + (3 : ℚ) * (etaLat ν j : ℚ) := fun j => by
          have h1 : etaLat lam j = etaLat ((3 : ℤ) • ν + lam₀) j := by rw [hrecover lam hlam_f]
          rw [h1, heta_add, heta_smul]; push_cast; ring
        have hq_lam : (∏ i : Fin n, (q i : ℚ) ^ (lam i)) =
            (∏ i : Fin n, (q i : ℚ) ^ (lam₀ i)) * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ 3 := by
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
          rw [h3eq i, zpow_add₀ hqi_ne, ← zpow_natCast ((q i : ℚ) ^ (ν i)) 3, ← _root_.zpow_mul,
              show ((3 : ℕ) : ℤ) = 3 by norm_num, mul_comm (ν i) 3, mul_comm]
        have hq_μ : (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) =
            (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam₀ i)) * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
          rw [hμ_eq i, zpow_add₀ hqi_ne, mul_comm]
        have hprod_rel : (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s *
              (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i)) =
            base₀ * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ m_next := by
          rw [hq_lam, hq_μ, hm_rel, pow_succ _ (3 * m_s), pow_mul, mul_pow]
          dsimp only [base₀]; ring
        have heta_prod : (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) =
            ∏ j : Fin d, ((etaLat lam₀ j : ℚ) + (3 : ℚ) * (etaLat ν j : ℚ)) ^ (τ j) :=
          Finset.prod_congr rfl fun j _ => by rw [heta_eq j]
        dsimp only [c_next]; rw [hrecover lam hlam_f, heta_prod]
        calc (c_k lam : ℚ) * (∏ j : Fin d, ((etaLat lam₀ j : ℚ) + 3 * (etaLat ν j : ℚ)) ^ (τ j)) *
              (∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i))
            = (c_k lam : ℚ) * (∏ j : Fin d, ((etaLat lam₀ j : ℚ) + 3 * (etaLat ν j : ℚ)) ^ (τ j)) *
              ((∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m_s * (∏ i : Fin n, (q i : ℚ) ^ (μ_vec lam i))) := by ring
          _ = (c_k lam : ℚ) * (∏ j : Fin d, ((etaLat lam₀ j : ℚ) + 3 * (etaLat ν j : ℚ)) ^ (τ j)) *
              (base₀ * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ m_next) := by rw [hprod_rel]
          _ = _ := by ring
      rw [hrew_sum] at h0
      exact (mul_eq_zero.mp h0).resolve_left hbase₀_ne
    have hcancel := multivar_binomial_shift_cancel_gen (ℓ := 3) (by norm_num) S_next
      (fun ν => (c_next ν : ℚ) * (∏ i : Fin n, (q i : ℚ) ^ (ν i)) ^ m_next)
      (fun j => (etaLat lam₀ j : ℚ)) (fun ν j => (etaLat ν j : ℚ)) hshift_van
    intro τ hτ
    have h0 := hcancel τ hτ
    dsimp only [PhiLatPadicShift]
    rw [← h0]; refine Finset.sum_congr rfl fun ν _ => by dsimp only [m_next]; simp only [Int.cast_one, one_mul]; ring

/-- **정리 48.10 (`padic_kummer_halving_iterate_p2`)**:
소수 `p = 2`에 대한 `K`회 반복 Kummer–Besicovitch 삼등분 축소! -/
theorem padic_kummer_halving_iterate_p2 {n r_star d p S_log H₀ Δ T₀ C_coef E_max : ℕ}
    [Fact p.Prime] (hn : 1 ≤ n) (hp2 : p = 2) (hH₀ : 16 ≤ H₀) (hΔ : 1 ≤ Δ)
    (hS8 : 8 ≤ S_log) (hSk : 2 * (congDepth n p + 2) ≤ S_log)
    (hS_hd : 2 * (2 ^ (2 * n + 4) * H₀ * Δ) ≤ S_log)
    (hS_khd : 2 * (congEffDepth n p * (2 ^ (2 * n + 4) * H₀) * Δ) ≤ S_log)
    {q L_max w : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hq_p : ∀ i, ¬ p ∣ q i) (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hsat : ∀ v : Fin n → ℤ, v ∈ congLattice p (congDepth n p) q hcop →
      (∃ c_q : Fin r_star → ℚ, ∀ i : Fin n, (v i : ℚ) = ∑ u : Fin r_star, c_q u * (A_star u i : ℚ)) →
      ∃ c : Fin r_star → ℤ, v = c ᵥ* A_star)
    (hA_mem : ∀ u : Fin r_star, A_star u ∈ congLattice p (congDepth n p) q hcop)
    {S₀ : Finset (Fin n → ℤ)}
    (hS₀_span : ∀ lam ∈ S₀, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star)
    (hL_max_S₀ : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ L_max i)
    {c₀ : (Fin n → ℤ) → ℤ}
    (hc₀_nz : ∃ lam ∈ S₀, c₀ lam ≠ 0)
    (hc₀_bd : ∀ lam ∈ S₀, |c₀ lam| ≤ (C_coef : ℤ))
    {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (heta_add : ∀ x y j, etaLat (x + y) j = etaLat x j + etaLat y j)
    (heta_smul : ∀ (m : ℤ) x j, etaLat (m • x) j = m * etaLat x j)
    (hE_S₀ : ∀ lam ∈ S₀, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    {tildeAlpha : (Fin n → ℤ) → ℚ} {β : Fin d → ℚ} {V_eff : ℤ}
    (hV_eff : ((congEffDepth n p * (2 ^ (2 * n + 4) * H₀) * Δ : ℕ) : ℤ) ≤ V_eff)
    (htilde_lin : ∀ lam : Fin n → ℤ, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℚ))
    (htilde_diff : ∀ lam : Fin n → ℤ,
      (∃ c : Fin r_star → ℚ, ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ)) →
      ValGe p V_eff (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)))
    (hS₀_pos : 1 ≤ S₀.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    (harch_const : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) +
      (n : ℝ) * Real.log 3 < (congEffDepth n p * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32)
    (harch_lin : 8 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) <
      (congEffDepth n p * Δ : ℝ) * Real.log (p : ℝ) / 32)
    (hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLat S₀ c₀ etaLat q τ s = 0)
    (K : ℕ) (hKΔ : K * (2 * n + 5) * Δ ≤ T₀) :
    ∃ (S_K : Finset (Fin n → ℤ)) (c_K : (Fin n → ℤ) → ℤ) (z_K : Fin n → ℤ),
      S_K.card ≤ S₀.card ∧
      (∀ lam ∈ S_K, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) ∧
      (∃ lam ∈ S_K, c_K lam ≠ 0) ∧
      (∀ lam ∈ S_K, |c_K lam| ≤ (C_coef : ℤ)) ∧
      (z_K = 0 ∨ -z_K ∈ S₀) ∧
      (∀ lam ∈ S_K, ((3 ^ K : ℤ) • lam) - z_K ∈ S₀) ∧
      (∀ s < H₀, ∀ τ ∈ simplexFinset d (T₀ - K * (2 * n + 5) * Δ),
        PhiLatPadicShift S_K c_K (fun _ => 1) etaLat q 3 K τ s = 0) := by
  induction K with
  | zero =>
    refine ⟨S₀, c₀, 0, le_rfl, hS₀_span, hc₀_nz, hc₀_bd, Or.inl rfl,
      fun lam hlam => by simpa using hlam, ?_⟩
    intro s hs τ hτ
    rw [PhiLatPadicShift_zero]; exact hvan₀ s hs τ (by simpa using hτ)
  | succ k ih =>
    have hkΔ : k * (2 * n + 5) * Δ ≤ T₀ := by
      have h1 : k * (2 * n + 5) ≤ (k + 1) * (2 * n + 5) := Nat.mul_le_mul_right (2 * n + 5) (Nat.le_succ k)
      exact le_trans (Nat.mul_le_mul_right Δ h1) hKΔ
    obtain ⟨S_k, c_k, z_k, hcard, hspan, hnz, hbd, hzk, hdiff, hvan⟩ := ih hkΔ
    have hstep_T : (2 * n + 5) * Δ ≤ T₀ - k * (2 * n + 5) * Δ := by
      have : k * (2 * n + 5) * Δ + (2 * n + 5) * Δ = (k + 1) * (2 * n + 5) * Δ := by ring
      omega
    obtain ⟨S_n, c_n, z_n, hcard', hspan', hnz', hbd', hzk', hdiff', hvan'⟩ :=
      padic_kummer_halving_step_p2 hn hp2 hH₀ hΔ (Nat.sub_le _ _) hstep_T hS8 hSk hS_hd hS_khd
        hprime hinj hq_p hcop hw_log hsat hA_mem hS₀_span hL_max_S₀ heta_add heta_smul hE_S₀
        hV_eff htilde_lin htilde_diff hS₀_pos hC_pos hE_pos harch_const harch_lin
        hcard hspan hnz hbd hzk hdiff hvan
    refine ⟨S_n, c_n, z_n, le_trans hcard' hcard, hspan', hnz', hbd', hzk', hdiff', ?_⟩
    have hT_eq : T₀ - k * (2 * n + 5) * Δ - (2 * n + 5) * Δ = T₀ - (k + 1) * (2 * n + 5) * Δ := by
      rw [Nat.sub_sub]; congr 1; ring
    rwa [hT_eq] at hvan'

/-- 보조: 서로소 `q_i ≥ 2`와 `1 ≤ m_pow`에 대해 `∏ ((q i : ℂ)^m_pow)^(v i) = 1 → v = 0`! -/
lemma prod_zpow_pow_eq_one_imp_zero {n m_pow : ℕ} (hm : 1 ≤ m_pow) {q : Fin n → ℕ}
    (hq2 : ∀ i, 2 ≤ q i) (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j)) :
    ∀ v : Fin n → ℤ, (∏ i : Fin n, ((q i : ℂ) ^ m_pow) ^ (v i)) = 1 → v = 0 := by
  intro v hv
  have hv' : (∏ i : Fin n, (q i : ℂ) ^ ((m_pow : ℤ) * v i)) = 1 := by
    rw [← hv]; refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast (q i : ℂ) m_pow, ← _root_.zpow_mul]
  have h0 := prod_zpow_eq_one_imp_zero hq2 hq_cop ((m_pow : ℤ) • v) (by simpa only [Pi.smul_apply, smul_eq_mul] using hv')
  funext i
  have hi : (m_pow : ℤ) * v i = 0 := congrFun h0 i
  exact (mul_eq_zero.mp hi).resolve_left (Int.natCast_ne_zero.mpr (by omega))

/-- **보조정리 48.11 (`laurListDeriv_vanish_of_PhiLatPadicShift_zero`)**:
`PhiLatPadicShift S_K c_K σ_K etaLat q ℓ K τ s = 0` (`s < H₁, |τ| ≤ T₁`)과
`scale * m_pow = ℓ ^ K`, `(σ_K m)^(ℓ^K) = 1`로부터
축소 로랑 다항식 `P_K := ∑ m ∈ S_K, single ((scale : ℤ) • m) (c_K m * (σ_K m)^(aShift ℓ K) * ∏ q_i^(aShift ℓ K * m i))`의
모든 `b^⊥`-방향 고계 로랑 미분 (`s < H₁`, `vs.length ≤ T₁`)이 `γ_K^s` (`γ_K i = q_i ^ m_pow`)에서 소멸한다! -/
theorem laurListDeriv_vanish_of_PhiLatPadicShift_zero {n d ℓ K scale m_pow H₁ T₁ : ℕ}
    (hscale : 1 ≤ scale) (hscale_pow : scale * m_pow = ℓ ^ K)
    {q : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    {S_K : Finset (Fin n → ℤ)} {c_K σ_K : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ} {b : Fin n → ℤ}
    (hσ_pow : ∀ m ∈ S_K, (σ_K m : ℚ) ^ (ℓ ^ K) = 1)
    (hdecomp : ∀ v : Fin n → ℂ, (∑ i : Fin n, (b i : ℂ) * v i = 0) →
      ∃ α : Fin d → ℂ, ∀ m ∈ S_K, ∑ i : Fin n, (m i : ℂ) * v i = ∑ j : Fin d, α j * (etaLat m j : ℂ))
    (hvan : ∀ s < H₁, ∀ τ ∈ simplexFinset d T₁, PhiLatPadicShift S_K c_K σ_K etaLat q ℓ K τ s = 0) :
    let P_K : LaurPoly n :=
      ∑ m ∈ S_K, AddMonoidAlgebra.single ((scale : ℤ) • m)
        ((c_K m : ℂ) * (σ_K m : ℂ) ^ (aShift ℓ K) * ∏ i : Fin n, (q i : ℂ) ^ (((aShift ℓ K : ℕ) : ℤ) * m i))
    let γ_K : Fin n → ℂ := fun i => (q i : ℂ) ^ m_pow
    ∀ s < H₁, ∀ vs : List (Fin n → ℂ), vs.length ≤ T₁ →
      (∀ v ∈ vs, ∑ i : Fin n, (b i : ℂ) * v i = 0) →
      laurEval (fun i => (γ_K i) ^ (s : ℤ))
        (fun i => zpow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))))
        (laurListDeriv vs P_K) = 0 := by
  intro P_K γ_K s hs vs hlen horth
  have hγ_ne : ∀ i : Fin n, (γ_K i) ^ (s : ℤ) ≠ 0 := fun i =>
    zpow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega)))
  have hsum_eval : laurEval (fun i => (γ_K i) ^ (s : ℤ)) hγ_ne (laurListDeriv vs P_K) =
      ∑ m ∈ S_K,
        (c_K m : ℂ) * (σ_K m : ℂ) ^ (ℓ ^ K * s + aShift ℓ K) *
        (∏ i : Fin n, (q i : ℂ) ^ (((ℓ ^ K * s + aShift ℓ K : ℕ) : ℤ) * m i)) *
        ((scale : ℂ) ^ vs.length * (vs.map (fun v => ∑ i : Fin n, (m i : ℂ) * v i)).prod) := by
    have hlin : ∀ (V : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → LaurPoly n),
        laurListDeriv vs (∑ m ∈ V, f m) = ∑ m ∈ V, laurListDeriv vs (f m) := by
      intro V f; induction V using Finset.induction_on with
      | empty => simp [laurListDeriv_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, laurListDeriv_add, ih]
    dsimp only [P_K]; rw [hlin, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [laurEval_laurListDeriv_single]
    have hσ_eq : (σ_K m : ℂ) ^ (ℓ ^ K * s + aShift ℓ K) = (σ_K m : ℂ) ^ (aShift ℓ K) := by
      have h1 : (σ_K m : ℂ) ^ (ℓ ^ K) = 1 := by exact_mod_cast hσ_pow m hm
      rw [pow_add, pow_mul, h1, one_pow, one_mul]
    have hprod_q : (∏ i : Fin n, (q i : ℂ) ^ (((aShift ℓ K : ℕ) : ℤ) * m i)) *
          (∏ i : Fin n, ((γ_K i) ^ (s : ℤ)) ^ (((scale : ℤ) • m) i)) =
        ∏ i : Fin n, (q i : ℂ) ^ (((ℓ ^ K * s + aShift ℓ K : ℕ) : ℤ) * m i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hqi_ne : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
      dsimp only [γ_K]
      rw [zpow_natCast, ← pow_mul, ← zpow_natCast (q i : ℂ) (m_pow * s), ← _root_.zpow_mul, ← zpow_add₀ hqi_ne]
      congr 1; simp only [Pi.smul_apply, smul_eq_mul]
      have hsp : ((ℓ ^ K : ℕ) : ℤ) = (scale : ℤ) * (m_pow : ℤ) := by exact_mod_cast hscale_pow.symm
      rw [Nat.cast_add, Nat.cast_mul (ℓ ^ K) s, hsp]; push_cast; ring
    have hscale_list_gen : ∀ l : List (Fin n → ℂ),
        (l.map (fun v => ∑ i : Fin n, (((scale : ℤ) • m) i : ℂ) * v i)).prod =
        (scale : ℂ) ^ l.length * (l.map (fun v => ∑ i : Fin n, (m i : ℂ) * v i)).prod := by
      intro l; induction l with
      | nil => simp
      | cons v t iht =>
        have hv_eq : (∑ i : Fin n, (((scale : ℤ) • m) i : ℂ) * v i) =
            (scale : ℂ) * ∑ i : Fin n, (m i : ℂ) * v i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by
            simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        rw [hv_eq, iht, pow_succ]; ring
    have hscale_list := hscale_list_gen vs
    rw [hσ_eq, hscale_list]
    calc (c_K m : ℂ) * (σ_K m : ℂ) ^ aShift ℓ K *
          (∏ i : Fin n, (q i : ℂ) ^ (((aShift ℓ K : ℕ) : ℤ) * m i)) *
          ((scale : ℂ) ^ vs.length * (vs.map (fun v => ∑ i : Fin n, (m i : ℂ) * v i)).prod) *
          (∏ i : Fin n, (γ_K i ^ (s : ℤ)) ^ ((scale : ℤ) • m) i)
        = (c_K m : ℂ) * (σ_K m : ℂ) ^ aShift ℓ K *
          ((∏ i : Fin n, (q i : ℂ) ^ (((aShift ℓ K : ℕ) : ℤ) * m i)) *
            (∏ i : Fin n, (γ_K i ^ (s : ℤ)) ^ ((scale : ℤ) • m) i)) *
          ((scale : ℂ) ^ vs.length * (vs.map (fun v => ∑ i : Fin n, (m i : ℂ) * v i)).prod) := by ring
      _ = _ := by rw [hprod_q]
  rw [hsum_eval]
  -- Expand `(vs.map (fun v => ∑ i, m i * v i)).prod` as a `ℂ`-linear combination of `∏ j, (etaLat m j)^(τ j)` (`|τ| = vs.length ≤ T₁`)!
  have hvan_C : ∀ τ ∈ simplexFinset d T₁,
      ∑ m ∈ S_K, (c_K m : ℂ) * (σ_K m : ℂ) ^ (ℓ ^ K * s + aShift ℓ K) *
        (∏ i : Fin n, (q i : ℂ) ^ (((ℓ ^ K * s + aShift ℓ K : ℕ) : ℤ) * m i)) *
        (∏ j : Fin d, (etaLat m j : ℂ) ^ (τ j)) = 0 := fun τ hτ => by
    have hq0 := hvan s hs τ hτ
    have hcast := congrArg (Rat.cast : ℚ → ℂ) hq0
    rw [Rat.cast_zero] at hcast
    rw [← hcast]; dsimp only [PhiLatPadicShift]
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_prod, Rat.cast_zpow,
      Rat.cast_intCast, Rat.cast_natCast]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, ← Finset.prod_pow]
    have hprod_eq : (∏ i : Fin n, ((q i : ℂ) ^ (m i)) ^ (ℓ ^ K * s + aShift ℓ K)) =
        ∏ i : Fin n, (q i : ℂ) ^ (((ℓ ^ K * s + aShift ℓ K : ℕ) : ℤ) * m i) :=
      Finset.prod_congr rfl fun i _ => by
        rw [← zpow_natCast ((q i : ℂ) ^ (m i)) (ℓ ^ K * s + aShift ℓ K), ← _root_.zpow_mul, mul_comm]
    rw [hprod_eq]; ring
  have hpoly_van : ∀ (l : List (Fin n → ℂ)), (∀ v ∈ l, ∑ i : Fin n, (b i : ℂ) * v i = 0) →
      ∀ (k_rem : ℕ), l.length + k_rem ≤ T₁ →
      ∀ τ : Fin d → ℕ, ∑ j : Fin d, τ j = k_rem →
      ∑ m ∈ S_K, (c_K m : ℂ) * (σ_K m : ℂ) ^ (ℓ ^ K * s + aShift ℓ K) *
        (∏ i : Fin n, (q i : ℂ) ^ (((ℓ ^ K * s + aShift ℓ K : ℕ) : ℤ) * m i)) *
        ((∏ j : Fin d, (etaLat m j : ℂ) ^ (τ j)) *
          (l.map (fun v => ∑ i : Fin n, (m i : ℂ) * v i)).prod) = 0 := by
    intro l; induction l with
    | nil =>
      intro _ k_rem hle τ hτsum
      simp only [List.map_nil, List.prod_nil, mul_one]
      exact hvan_C τ (mem_simplexFinset.mpr (by simp at hle; omega))
    | cons v t iht =>
      intro horth_l k_rem hle τ hτsum
      obtain ⟨α, hα⟩ := hdecomp v (horth_l v (List.mem_cons_self ..))
      have hrew : ∑ m ∈ S_K, (c_K m : ℂ) * (σ_K m : ℂ) ^ (ℓ ^ K * s + aShift ℓ K) *
            (∏ i : Fin n, (q i : ℂ) ^ (((ℓ ^ K * s + aShift ℓ K : ℕ) : ℤ) * m i)) *
            ((∏ j : Fin d, (etaLat m j : ℂ) ^ (τ j)) *
              ((v :: t).map (fun u => ∑ i : Fin n, (m i : ℂ) * u i)).prod) =
          ∑ j0 : Fin d, α j0 *
            ∑ m ∈ S_K, (c_K m : ℂ) * (σ_K m : ℂ) ^ (ℓ ^ K * s + aShift ℓ K) *
              (∏ i : Fin n, (q i : ℂ) ^ (((ℓ ^ K * s + aShift ℓ K : ℕ) : ℤ) * m i)) *
              ((∏ j : Fin d, (etaLat m j : ℂ) ^ (Function.update τ j0 (τ j0 + 1) j)) *
                (t.map (fun u => ∑ i : Fin n, (m i : ℂ) * u i)).prod) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [List.map_cons, List.prod_cons, hα m hm]
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j0 _ => ?_
        have hupd : ∏ j : Fin d, (etaLat m j : ℂ) ^ (Function.update τ j0 (τ j0 + 1) j) =
            (etaLat m j0 : ℂ) * ∏ j : Fin d, (etaLat m j : ℂ) ^ (τ j) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0),
              ← Finset.mul_prod_erase _ (fun j => (etaLat m j : ℂ) ^ (τ j)) (Finset.mem_univ j0)]
          simp only [Function.update_self, _root_.pow_succ']
          have hrest : ∏ j ∈ Finset.univ.erase j0, (etaLat m j : ℂ) ^ (Function.update τ j0 (τ j0 + 1) j) =
              ∏ j ∈ Finset.univ.erase j0, (etaLat m j : ℂ) ^ (τ j) :=
            Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
          rw [hrest]; ring
        rw [hupd]; ring
      rw [hrew]
      refine Finset.sum_eq_zero fun j0 _ => ?_
      have hsum_upd : ∑ j : Fin d, Function.update τ j0 (τ j0 + 1) j = k_rem + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), Function.update_self]
        have hrest : ∑ j ∈ Finset.univ.erase j0, Function.update τ j0 (τ j0 + 1) j =
            ∑ j ∈ Finset.univ.erase j0, τ j :=
          Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [hrest]
        have horig := Finset.add_sum_erase Finset.univ τ (Finset.mem_univ j0)
        omega
      rw [iht (fun u hu => horth_l u (List.mem_cons_of_mem v hu)) (k_rem + 1) (by simp at hle; omega)
        (Function.update τ j0 (τ j0 + 1)) hsum_upd, mul_zero]
  have hmain := hpoly_van vs horth 0 (by omega) 0 (by simp)
  have hpull : ∑ m ∈ S_K, (c_K m : ℂ) * (σ_K m : ℂ) ^ (ℓ ^ K * s + aShift ℓ K) *
        (∏ i : Fin n, (q i : ℂ) ^ (((ℓ ^ K * s + aShift ℓ K : ℕ) : ℤ) * m i)) *
        ((scale : ℂ) ^ vs.length * (vs.map (fun v => ∑ i : Fin n, (m i : ℂ) * v i)).prod) =
      (scale : ℂ) ^ vs.length *
      ∑ m ∈ S_K, (c_K m : ℂ) * (σ_K m : ℂ) ^ (ℓ ^ K * s + aShift ℓ K) *
        (∏ i : Fin n, (q i : ℂ) ^ (((ℓ ^ K * s + aShift ℓ K : ℕ) : ℤ) * m i)) *
        ((∏ j : Fin d, (etaLat m j : ℂ) ^ ((0 : Fin d → ℕ) j)) *
          (vs.map (fun v => ∑ i : Fin n, (m i : ℂ) * v i)).prod) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]; ring
  rw [hpull, hmain, mul_zero]

end PadicKummerHalving

/-! ## 4. 주 정리: 무-$n^n$ 전역 $p$-진 $n$-로그 Baker 정리 (`CExpPadicMain`) -/

section CExpPadicMain

/-- 보조 48.12a (`congLattice_l1_norm_gt`): 합동격자 `congLattice p k q hcop`의 모든 영이 아닌 벡터는
가중 `ℓ₁` 노름 `> k * log p`를 갖는다! -/
private lemma congLattice_l1_norm_gt {n p k : ℕ} (hp : p.Prime)
    {q w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    (hcop : ∀ i, (q i).Coprime (p ^ k))
    {lam : Fin n → ℤ} (hlam_mem : lam ∈ congLattice p k q hcop) (hlam_ne : lam ≠ 0) :
    (k : ℝ) * Real.log (p : ℝ) < ∑ i : Fin n, (w i : ℝ) * |(lam i : ℝ)| := by
  have hdvd := pow_sub_pow_dvd_of_mem_congLattice hlam_mem
  set P_pos : ℕ := ∏ i : Fin n, q i ^ (lam i).toNat
  set P_neg : ℕ := ∏ i : Fin n, q i ^ (-lam i).toNat
  have hP_pos_gt0 : 0 < P_pos := Finset.prod_pos fun i _ => pow_pos (by have := hq2 i; omega) _
  have hP_neg_gt0 : 0 < P_neg := Finset.prod_pos fun i _ => pow_pos (by have := hq2 i; omega) _
  have hP_ne : P_pos ≠ P_neg := by
    intro heq
    have h1 : ∏ i : Fin n, (q i : ℂ) ^ (lam i) = 1 := by
      have hq_ne : ∀ i : Fin n, (q i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
      have hsplit : ∀ i : Fin n, (q i : ℂ) ^ (lam i) = (q i : ℂ) ^ (lam i).toNat / (q i : ℂ) ^ (-lam i).toNat := fun i => by
        conv_lhs => rw [show lam i = ((lam i).toNat : ℤ) - ((-lam i).toNat : ℤ) by omega]
        rw [zpow_sub₀ (hq_ne i), zpow_natCast, zpow_natCast]
      simp_rw [hsplit, Finset.prod_div_distrib]
      have hc : (∏ i : Fin n, (q i : ℂ) ^ (lam i).toNat) = ∏ i : Fin n, (q i : ℂ) ^ (-lam i).toNat := by
        simpa only [P_pos, P_neg, Nat.cast_prod, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℂ) heq
      rw [hc, div_self (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hq_ne i))]
    exact hlam_ne (prod_zpow_eq_one_imp_zero hq2 hq_cop lam h1)
  have hdiff_pos : 0 < ((P_pos : ℤ) - (P_neg : ℤ)).natAbs :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hP_ne))
  have hdvd_nat : p ^ k ∣ ((P_pos : ℤ) - (P_neg : ℤ)).natAbs := by
    have h1 : ((p : ℤ) ^ k) ∣ ((P_pos : ℤ) - (P_neg : ℤ)) := by
      simpa only [P_pos, P_neg, Nat.cast_prod, Nat.cast_pow] using hdvd
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h1
  have hpk_le : p ^ k ≤ ((P_pos : ℤ) - (P_neg : ℤ)).natAbs := Nat.le_of_dvd hdiff_pos hdvd_nat
  have hdiff_lt_max : ((P_pos : ℤ) - (P_neg : ℤ)).natAbs < max P_pos P_neg := by
    rcases le_or_gt P_pos P_neg with hle | hlt
    · have : ((P_pos : ℤ) - (P_neg : ℤ)).natAbs = P_neg - P_pos := by omega
      rw [this, max_eq_right hle]; omega
    · have : ((P_pos : ℤ) - (P_neg : ℤ)).natAbs = P_pos - P_neg := by omega
      rw [this, max_eq_left hlt.le]; omega
  have hmax_le_prod : max P_pos P_neg ≤ ∏ i : Fin n, q i ^ (lam i).natAbs := by
    refine max_le ?_ ?_
    · exact Finset.prod_le_prod' fun i _ =>
        Nat.pow_le_pow_right (by have := hq2 i; omega) (by omega)
    · exact Finset.prod_le_prod' fun i _ =>
        Nat.pow_le_pow_right (by have := hq2 i; omega) (by omega)
  have hpk_lt_prod : (p : ℝ) ^ k < ∏ i : Fin n, (q i : ℝ) ^ (lam i).natAbs := by
    have hnat : p ^ k < ∏ i : Fin n, q i ^ (lam i).natAbs := lt_of_lt_of_le (lt_of_le_of_lt hpk_le hdiff_lt_max) hmax_le_prod
    have hcast : ((p ^ k : ℕ) : ℝ) < ((∏ i : Fin n, q i ^ (lam i).natAbs : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_pow, Nat.cast_prod] using hcast
  have hlog := Real.log_lt_log (pow_pos (by exact_mod_cast hp.pos) k) hpk_lt_prod
  rw [Real.log_pow, Real.log_prod (fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega)))] at hlog
  calc (k : ℝ) * Real.log (p : ℝ)
      < ∑ i : Fin n, Real.log ((q i : ℝ) ^ (lam i).natAbs) := hlog
    _ = ∑ i : Fin n, ((lam i).natAbs : ℝ) * Real.log (q i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => Real.log_pow _ _
    _ ≤ ∑ i : Fin n, (w i : ℝ) * |(lam i : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => ?_
        have habs : ((lam i).natAbs : ℝ) = |(lam i : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [habs, mul_comm]; exact mul_le_mul_of_nonneg_right (hw_log i) (abs_nonneg _)

/-- 보조 48.12b (`congLattice_sublattice_covol_ge`): Blichfeldt 격자점 하계로부터
합동격자의 임의의 계수 `j` 부분격자 `A'`에 대해 `√(weightedCovolSq w A') ≥ (K_p / (4 n))^j`! -/
private lemma congLattice_sublattice_covol_ge {n j p k : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hp : p.Prime) {q w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hq_cop : ∀ i j', i ≠ j' → (q i).Coprime (q j'))
    (hw : ∀ i, 1 ≤ w i) (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    (hcop : ∀ i, (q i).Coprime (p ^ k))
    {A' : Matrix (Fin j) (Fin n) ℤ}
    (hA'_ind : LinearIndependent ℚ (fun u : Fin j => fun i : Fin n => (A' u i : ℚ)))
    (hA'_mem : ∀ u : Fin j, A' u ∈ congLattice p k q hcop)
    {K_p : ℝ} (hKp_pos : 0 < K_p) (hKp_le : K_p ≤ (k : ℝ) * Real.log (p : ℝ)) :
    (K_p / (4 * (n : ℝ))) ^ j ≤ Real.sqrt (weightedCovolSq w A' : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let U₀ : ℝ := K_p / (4 * (n : ℝ))
  have hU₀_pos : 0 < U₀ := div_pos hKp_pos (by positivity)
  obtain ⟨S, hS_span, _, hS_l1, hS_card⟩ := card_lattice_in_weighted_ball_ge hj1 hw hA'_ind hU₀_pos
  have hS_sub : S ⊆ {0} := by
    intro lam hlam
    rw [Finset.mem_singleton]
    by_contra hne
    obtain ⟨c, hc⟩ := hS_span lam hlam
    have hlam_mem : lam ∈ congLattice p k q hcop := by
      rw [hc]; exact (congLattice p k q hcop).sum_mem fun u _ =>
        (congLattice p k q hcop).smul_mem (c u) (hA'_mem u)
    have hgt : K_p < ∑ i : Fin n, (w i : ℝ) * |(lam i : ℝ)| :=
      lt_of_le_of_lt hKp_le (congLattice_l1_norm_gt hp hq2 hq_cop hw_log hcop hlam_mem hne)
    have hle : ∑ i : Fin n, (w i : ℝ) * |(lam i : ℝ)| ≤ K_p := by
      have hsq : (2 * Real.sqrt (n : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) ^ 2 ≤ (4 * (n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by positivity)]
        have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * n)
        nlinarith only [hj1_le, hn_pos]
      have hcoeff : 2 * Real.sqrt (n : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) :=
        le_of_sq_le_sq hsq (by positivity)
      have h1 : 2 * Real.sqrt (n : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) * U₀ ≤ K_p := by
        dsimp only [U₀]
        calc 2 * Real.sqrt (n : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) * (K_p / (4 * (n : ℝ)))
            ≤ (4 * (n : ℝ)) * (K_p / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
          _ = K_p := by field_simp [hn_pos.ne']
      exact le_trans (hS_l1 lam hlam) h1
    linarith only [hgt, hle]
  have hcard_le1 : (S.card : ℝ) ≤ 1 := by
    have : S.card ≤ 1 := le_trans (Finset.card_le_card hS_sub) (by simp)
    exact_mod_cast this
  have hC_pos : 0 < Real.sqrt (weightedCovolSq w A' : ℝ) := by
    have h1 := (weightedGram_det_pos hw hA'_ind).2.1
    exact Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < weightedCovolSq w A'))
  have hdiv_le1 : U₀ ^ j / Real.sqrt (weightedCovolSq w A' : ℝ) ≤ 1 := le_trans hS_card hcard_le1
  rwa [div_le_one hC_pos] at hdiv_le1

/-- 보조 48.12c (`exists_global_min_sublattice_ge2`): `2 ≤ n`일 때 계수 `2 ≤ r_star ≤ n`인
최소 가중 공체적 합동 부분격자 `(r_star, A_star, C_star)`의 존재성! -/
private theorem exists_global_min_sublattice_ge2 {n p k : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    {q : Fin n → ℕ} (hcop : ∀ i, (q i).Coprime (p ^ k))
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {b : Fin n → ℤ} (hb_mem : b ∈ congLattice p k q hcop) :
    ∃ (r_star : ℕ) (A_star : Matrix (Fin r_star) (Fin n) ℤ) (C_star : ℕ),
      2 ≤ r_star ∧
      IsSublatticeContaining (congLattice p k q hcop) b r_star A_star ∧
      weightedCovolSq w A_star = C_star ∧
      1 ≤ C_star ∧
      C_star ≤ (p ^ k) ^ 2 * (∏ i : Fin n, w i) ^ 2 ∧
      (∀ (r' : ℕ) (A' : Matrix (Fin r') (Fin n) ℤ),
        2 ≤ r' → r' ≤ n →
        LinearIndependent ℚ (fun j : Fin r' => fun i : Fin n => (A' j i : ℚ)) →
        (∀ j : Fin r', A' j ∈ congLattice p k q hcop) →
        (∃ c : Fin r' → ℚ, (fun i => (b i : ℚ)) = ∑ j : Fin r', c j • (fun i => (A' j i : ℚ))) →
        C_star ≤ weightedCovolSq w A') := by
  classical
  let L := congLattice p k q hcop
  have hcard := congLattice_quotient_card_le hp hcop
  haveI : Finite ((Fin n → ℤ) ⧸ L) := Nat.finite_of_card_ne_zero hcard.2.ne'
  obtain ⟨A0, hind0, hmem0, hspan0, hdet0⟩ := exists_basis_of_finite_index_sublattice L inferInstance
  let P : ℕ → Prop := fun C =>
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin n) ℤ),
      2 ≤ r ∧ IsSublatticeContaining L b r A ∧ weightedCovolSq w A = C
  have hP0 : P (weightedCovolSq w A0) :=
    ⟨n, A0, hn, ⟨by omega, le_rfl, hind0, hmem0, hspan0 b hb_mem⟩, rfl⟩
  have hex : ∃ C, P C := ⟨weightedCovolSq w A0, hP0⟩
  let C_star : ℕ := Nat.find hex
  obtain ⟨r_star, A_star, hr2_star, hsub_star, hcov_star⟩ := Nat.find_spec hex
  have hC_ge1 : 1 ≤ C_star := by
    have h1 := (weightedGram_det_pos hw hsub_star.2.2.1).2.1
    omega
  have hC_le : C_star ≤ (p ^ k) ^ 2 * (∏ i : Fin n, w i) ^ 2 := by
    have h1 : C_star ≤ weightedCovolSq w A0 := Nat.find_min' hex hP0
    rw [weightedCovolSq_square, hdet0] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard.1 2))
  refine ⟨r_star, A_star, C_star, hr2_star, hsub_star, hcov_star, hC_ge1, hC_le, ?_⟩
  intro r' A' hr' hr'n hind' hmem' hb_q
  obtain ⟨A_sat, hsub_sat, hcov_le⟩ :=
    exists_saturated_sublattice hb_mem (by omega : 1 ≤ r') hr'n hind' hmem' hb_q
  have hmin : C_star ≤ weightedCovolSq w A_sat :=
    Nat.find_min' hex ⟨r', A_sat, hr', hsub_sat, rfl⟩
  exact le_trans hmin hcov_le

/-- 보조 48.12d (`rank_one_rat_span_padic_val_bound`): `b, v₀ ∈ congLattice`이고 `b ∈ ℚ · v₀`이면
1차원 원시 생성원 `v_lat`에 대한 LTE로 `V log p ≤ 2 √n √(weightedCovolSq w ![v₀]) + log(max 2 B)`! -/
private lemma rank_one_rat_span_padic_val_bound {n p k V B : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hB1 : 1 ≤ B)
    {q : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hq_p : ∀ i, ¬ p ∣ q i)
    (hcop : ∀ i, (q i).Coprime (p ^ k))
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) (hb_B : ∀ i, (b i).natAbs ≤ B)
    (hb_mem : b ∈ congLattice p k q hcop)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat))
    {A1 : Matrix (Fin 1) (Fin n) ℤ}
    (hA1_mem : A1 0 ∈ congLattice p k q hcop)
    (hA1_ne : A1 0 ≠ 0)
    (hb_rat : ∃ c_q : ℚ, ∀ i : Fin n, (b i : ℚ) = c_q * (A1 0 i : ℚ)) :
    (V : ℝ) * Real.log (p : ℝ) ≤
      2 * Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq (intWeight q) A1 : ℝ) +
        Real.log ((max 2 B : ℕ) : ℝ) := by
  classical
  let v₀ : Fin n → ℤ := A1 0
  let L1 : Set (Fin n → ℤ) := {x | x ∈ congLattice p k q hcop ∧ ∃ t : ℚ, ∀ i : Fin n, (x i : ℚ) = t * (v₀ i : ℚ)}
  let P_min : ℕ → Prop := fun s => ∃ x ∈ L1, x ≠ 0 ∧ ∑ i : Fin n, (x i).natAbs = s
  have hv₀_mem : v₀ ∈ L1 := ⟨hA1_mem, 1, fun i => by simp [v₀]⟩
  have hex_min : ∃ s, P_min s := ⟨∑ i : Fin n, (v₀ i).natAbs, v₀, hv₀_mem, hA1_ne, rfl⟩
  let s₀ : ℕ := Nat.find hex_min
  obtain ⟨v_lat, hv_L1, hv_ne, hv_sum⟩ := Nat.find_spec hex_min
  have hs₀_pos : 0 < s₀ := by
    dsimp only [s₀]; rw [← hv_sum]; by_contra h0; push Not at h0
    have hzero : ∀ i : Fin n, (v_lat i).natAbs = 0 := fun i =>
      Nat.eq_zero_of_le_zero (le_trans (Finset.single_le_sum (f := fun j : Fin n => (v_lat j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h0)
    exact hv_ne (funext fun i => Int.natAbs_eq_zero.mp (hzero i))
  obtain ⟨t_lat, ht_lat⟩ := hv_L1.2
  have ht_lat_ne : t_lat ≠ 0 := by
    intro h0; exact hv_ne (funext fun i => Int.cast_injective (α := ℚ) (by simpa [h0] using ht_lat i))
  have hgen : ∀ x ∈ L1, ∃ g : ℤ, x = g • v_lat := fun x hx => by
    obtain ⟨t_x, ht_x⟩ := hx.2
    let q_x : ℚ := t_x / t_lat
    have hxq : ∀ i : Fin n, (x i : ℚ) = q_x * (v_lat i : ℚ) := fun i => by
      rw [ht_x i, ht_lat i]; dsimp only [q_x]; field_simp [ht_lat_ne]
    let g : ℤ := ⌊q_x⌋
    let r : ℚ := q_x - (g : ℚ)
    have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le q_x)
    have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q_x)
    let y : Fin n → ℤ := x - g • v_lat
    have hy_eq : ∀ i : Fin n, (y i : ℚ) = r * (v_lat i : ℚ) := fun i => by
      dsimp only [y, r]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]
      rw [hxq i]; ring
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_ne)
      have hy_L1 : y ∈ L1 := by
        refine ⟨(congLattice p k q hcop).sub_mem hx.1 ((congLattice p k q hcop).smul_mem g hv_L1.1), r * t_lat, fun i => ?_⟩
        rw [hy_eq i, ht_lat i]; ring
      have hy_ne : y ≠ 0 := by
        intro h0
        apply hv_ne; funext i
        have hi := congrFun h0 i
        have hqi : (y i : ℚ) = 0 := by simp [hi]
        rw [hy_eq i] at hqi
        exact Int.cast_injective (α := ℚ) ((mul_eq_zero.mp hqi).resolve_left hr_pos.ne')
      have hy_sum_lt : ∑ i : Fin n, (y i).natAbs < s₀ := by
        have hsum_q : ((∑ i : Fin n, (y i).natAbs : ℕ) : ℚ) < (s₀ : ℚ) := by
          dsimp only [s₀]; rw [← hv_sum, Nat.cast_sum, Nat.cast_sum]
          have hterm : ∀ i : Fin n, ((y i).natAbs : ℚ) = r * ((v_lat i).natAbs : ℚ) := fun i => by
            have h1 : ((y i).natAbs : ℚ) = |(y i : ℚ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have h2 : ((v_lat i).natAbs : ℚ) = |(v_lat i : ℚ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [h1, h2, hy_eq i, abs_mul, abs_of_pos hr_pos]
          simp_rw [hterm, ← Finset.mul_sum]
          have hs_pos_q : (0 : ℚ) < ∑ i : Fin n, ((v_lat i).natAbs : ℚ) := by
            rw [← Nat.cast_sum, hv_sum]; exact_mod_cast hs₀_pos
          nlinarith only [hr1, hs_pos_q]
        exact_mod_cast hsum_q
      exact Nat.find_min hex_min hy_sum_lt ⟨y, hy_L1, hy_ne, rfl⟩
    refine ⟨g, funext fun i => Int.cast_injective (α := ℚ) ?_⟩
    have h0 : (y i : ℚ) = 0 := by rw [hy_eq i, hr_zero, zero_mul]
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, sub_eq_zero] at h0
    simpa [Pi.smul_apply, smul_eq_mul] using h0
  obtain ⟨m_int, hm_eq⟩ := hgen v₀ hv₀_mem
  have hm_ne : m_int ≠ 0 := fun h0 => hA1_ne (by simpa [h0] using hm_eq)
  obtain ⟨g_int, hg_eq⟩ := hgen b ⟨hb_mem, hb_rat⟩
  let A_lat : Matrix (Fin 1) (Fin n) ℤ := Matrix.of ![v_lat]
  have hcov_le : weightedCovolSq (intWeight q) A_lat ≤ weightedCovolSq (intWeight q) A1 := by
    have hdet_eq : ∀ (M : Matrix (Fin 1) (Fin n) ℤ),
        (weightedGram (intWeight q) M).det = ∑ i : Fin n, ((intWeight q i : ℤ) * M 0 i) ^ 2 := fun M => by
      rw [Matrix.det_fin_one]
      simp only [weightedGram, weightedMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hdet_lat : (weightedGram (intWeight q) A_lat).det = ∑ i : Fin n, ((intWeight q i : ℤ) * v_lat i) ^ 2 := by
      simpa [A_lat] using hdet_eq A_lat
    have hdet_A1 : (weightedGram (intWeight q) A1).det = m_int ^ 2 * (weightedGram (intWeight q) A_lat).det := by
      rw [hdet_eq A1, hdet_lat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : A1 0 i = m_int * v_lat i := by simpa [v₀, Pi.smul_apply, smul_eq_mul] using congrFun hm_eq i
      rw [hi]; ring
    have hdet_nn : 0 ≤ (weightedGram (intWeight q) A_lat).det := by
      rw [hdet_lat]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hm_sq : 1 ≤ m_int.natAbs ^ 2 := by
      have : 1 ≤ m_int.natAbs := Int.natAbs_pos.mpr hm_ne
      nlinarith only [this]
    dsimp only [weightedCovolSq]; rw [hdet_A1, Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hdiff_ne_nat : ∏ i : Fin n, q i ^ (b i).toNat ≠ ∏ i : Fin n, q i ^ (-b i).toNat := by
    intro heq_n
    have h1 : ∏ i : Fin n, (q i : ℂ) ^ (b i) = 1 := by
      have hq_ne : ∀ i : Fin n, (q i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
      have hsplit : ∀ i : Fin n, (q i : ℂ) ^ (b i) = (q i : ℂ) ^ (b i).toNat / (q i : ℂ) ^ (-b i).toNat := fun i => by
        conv_lhs => rw [show b i = ((b i).toNat : ℤ) - ((-b i).toNat : ℤ) by omega]
        rw [zpow_sub₀ (hq_ne i), zpow_natCast, zpow_natCast]
      simp_rw [hsplit, Finset.prod_div_distrib]
      have hpos_c : (∏ i : Fin n, (q i : ℂ) ^ (b i).toNat) = ∏ i : Fin n, (q i : ℂ) ^ (-b i).toNat := by
        simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℂ) heq_n
      rw [hpos_c, div_self (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hq_ne i))]
    exact hb_ne (prod_zpow_eq_one_imp_zero hq2 hq_cop b h1)
  have hV_le_mult : V ≤ multiplicity p ((∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs) := by
    have hdvd_nat : p ^ V ∣ (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs := by
      simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd
    have hdiff_ne : (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs ≠ 0 := fun h0 =>
      hdiff_ne_nat (by exact_mod_cast sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
    exact (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.pos_of_ne_zero hdiff_ne⟩).le_multiplicity_of_pow_dvd hdvd_nat
  have hb_eq_A : (fun i => ((b i).toNat : ℤ) - ((-b i).toNat : ℤ)) = g_int • A_lat 0 := by
    funext i; have h1 : ((b i).toNat : ℤ) - ((-b i).toNat : ℤ) = b i := by omega
    simpa [A_lat, h1] using congrFun hg_eq i
  have hrank1 := rank_one_padic_val_bound_ge2 (B := max 2 B) hp hk (le_max_left 2 B)
    hq2 (fun i => (hp.coprime_iff_not_dvd.mpr (hq_p i)).symm) hcop
    (u := fun i => (b i).toNat) (v := fun i => (-b i).toNat)
    (fun i => le_trans (by omega) (le_trans (hb_B i) (le_max_right 2 B)))
    (fun i => le_trans (by omega) (le_trans (hb_B i) (le_max_right 2 B)))
    (fun i => by omega) hdiff_ne_nat (A := A_lat) (g := g_int) (by change v_lat ∈ congLattice p k q hcop; exact hv_L1.1) hb_eq_A
  dsimp only at hrank1
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hsqrt_mono : Real.sqrt (weightedCovolSq (intWeight q) A_lat : ℝ) ≤
      Real.sqrt (weightedCovolSq (intWeight q) A1 : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hcov_le)
  have hV_r : (V : ℝ) * Real.log (p : ℝ) ≤
      (multiplicity p ((∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs) : ℝ) *
        Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hV_le_mult) hlogp_pos.le
  nlinarith only [hV_r, hrank1, hsqrt_mono, Real.sqrt_nonneg (n : ℝ)]

/-- 보조 48.12 (`sharp_c_exp_padic_V_big`): 날카로운 스칼라 부등식 `k_eff * H₁ * Δ + v_p(g₀) + 2 < V`
(`1 / (log p)^3` 절감 포함, ZERO `n^n`!). -/
private lemma sharp_c_exp_padic_V_big
    {n p V k_eff H₀ R_final Δ C_star g₀ : ℕ}
    {L_n Ω W U K_p : ℝ}
    (hn : 2 ≤ n) (hp : p.Prime)
    (hLn_ge1 : 1 ≤ L_n) (hLn_le_n1 : L_n ≤ (n : ℝ) + 1)
    (hΩ_pos : 0 < Ω) (hW_ge4 : 4 ≤ W)
    (hKp_eq : K_p = (k_eff : ℝ) * Real.log (p : ℝ))
    (hlogp_le_Kp : Real.log (p : ℝ) ≤ K_p)
    (hvp_g₀_le : (multiplicity p g₀ : ℝ) * Real.log (p : ℝ) ≤ W)
    (hlogp_le_W : Real.log (p : ℝ) ≤ W)
    (hsqrtC_le : Real.sqrt (C_star : ℝ) ≤ 81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω)
    (hH₀_le_sharp : (H₀ : ℝ) ≤ 150001000 * (n : ℝ) * L_n ^ 2 * W / K_p)
    (h2R_le : (2 : ℝ) ^ R_final ≤ 4 * (((2 ^ (35 * n + 25) : ℕ) : ℝ) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))))
    (hU_le_sharp : U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) *
      ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)))
    (hΔ_le_sharp : (Δ : ℝ) ≤ 51200 * (n : ℝ) * Real.sqrt L_n * U / K_p)
    (hV_not : ((2 ^ (251 * n + 95) : ℕ) : ℝ) * L_n ^ (4 * n) *
        ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) + 105 * W <
        (V : ℝ) * Real.log (p : ℝ)) :
    k_eff * (2 ^ R_final * H₀) * Δ + multiplicity p g₀ + 2 < V := by
  let H₁ : ℕ := 2 ^ R_final * H₀
  let Γ₀ : ℝ := ((2 ^ (35 * n + 25) : ℕ) : ℝ) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))
  have hLn_pos : 0 < L_n := by linarith only [hLn_ge1]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp2])
  have hKp_pos : 0 < K_p := lt_of_lt_of_le hlogp_pos hlogp_le_Kp
  have hΓ₀_pos : 0 < Γ₀ := mul_pos (by positivity) (Real.rpow_pos_of_pos hLn_pos _)
  have hLn5 : L_n ^ ((3 : ℝ) * (n : ℝ) + 5) ≤ (2 : ℝ) ^ (5 * n) * L_n ^ (4 * n) := by
    have hLn_le_2n : L_n ≤ (2 : ℝ) ^ n := by
      have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast (by have := Nat.lt_two_pow_self (n := n); omega : n + 1 ≤ 2 ^ n)
      linarith only [hLn_le_n1, h2]
    have h5 : L_n ^ (5 : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (2 : ℝ) ^ (5 * n) = ((2 : ℝ) ^ n) ^ 5 by rw [← pow_mul]; congr 1; ring]
      exact pow_le_pow_left₀ hLn_pos.le hLn_le_2n 5
    have h34 : L_n ^ ((3 : ℝ) * (n : ℝ)) ≤ L_n ^ (4 * n) := by
      rw [← Real.rpow_natCast L_n (4 * n)]
      exact Real.rpow_le_rpow_of_exponent_le hLn_ge1 (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n])
    rw [Real.rpow_add hLn_pos, mul_comm]
    exact mul_le_mul h5 h34 (Real.rpow_nonneg hLn_pos.le _) (pow_nonneg (by norm_num) _)
  have hprod_le : ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      ((2 ^ (251 * n + 95) : ℕ) : ℝ) * L_n ^ (4 * n) *
        ((p : ℝ) * Ω / Real.log (p : ℝ)) * (W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by
    have hH₁_le : (H₁ : ℝ) ≤ 4 * Γ₀ * (150001000 * (n : ℝ) * L_n ^ 2 * W / K_p) := by
      dsimp only [H₁]; push_cast
      exact mul_le_mul h2R_le hH₀_le_sharp (Nat.cast_nonneg _) (by linarith only [hΓ₀_pos])
    have hU2 : U ≤ 5 * (81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) * (150001000 * (n : ℝ) * L_n ^ 2 * W / K_p) *
        ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
      calc U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) *
            ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := hU_le_sharp
        _ ≤ _ := by gcongr
    have hΔ_le : (Δ : ℝ) ≤ 51200 * (n : ℝ) * Real.sqrt L_n *
        (5 * (81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) * (150001000 * (n : ℝ) * L_n ^ 2 * W / K_p) *
          ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) / K_p :=
      le_trans hΔ_le_sharp (div_le_div_of_nonneg_right (by gcongr) hKp_pos.le)
    have hmain1 : ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ) ≤
        K_p * (4 * Γ₀ * (150001000 * (n : ℝ) * L_n ^ 2 * W / K_p)) *
          (51200 * (n : ℝ) * Real.sqrt L_n *
            (5 * (81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) * (150001000 * (n : ℝ) * L_n ^ 2 * W / K_p) *
              ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) / K_p) := by
      have hrew : ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ) = K_p * (H₁ : ℝ) * (Δ : ℝ) := by
        rw [hKp_eq]; push_cast; ring
      rw [hrew]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hH₁_le hKp_pos.le) hΔ_le (Nat.cast_nonneg _) (by positivity)
    have hinv_Kp : (1 : ℝ) / K_p ^ 2 ≤ 1 / (Real.log (p : ℝ)) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hlogp_pos 2) (pow_le_pow_left₀ hlogp_pos.le hlogp_le_Kp 2)
    have hLn_comb : L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 *
        L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) ≤ L_n ^ ((3 : ℝ) * (n : ℝ) + 5) := by
      have hsq : Real.sqrt L_n ≤ L_n := by rw [Real.sqrt_le_left hLn_pos.le]; nlinarith only [hLn_ge1]
      have h1 : L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 ≤ L_n ^ (5 : ℕ) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg L_n)) (sq_nonneg L_n)
        linarith only [this, show L_n ^ 2 * L_n * L_n ^ 2 = L_n ^ (5 : ℕ) by ring]
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.rpow_nonneg hLn_pos.le ((3 : ℝ) / 2 * (n : ℝ))) (Real.rpow_nonneg hLn_pos.le ((3 : ℝ) / 2 * (n : ℝ))))
      have h3 : (L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) * L_n ^ (5 : ℕ) =
          L_n ^ ((3 : ℝ) * (n : ℝ) + 5) := by
        rw [← Real.rpow_add hLn_pos, ← Real.rpow_natCast L_n 5, ← Real.rpow_add hLn_pos]; congr 1; push_cast; ring
      linarith only [h2, h3]
    have hconst_num : (4 : ℝ) * 150001000 * 51200 * 5 * 81 * 150001000 * (2 : ℝ) ^ 7 ≤ ((2 ^ 90 : ℕ) : ℝ) := by norm_num
    have hn4 : (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * n) := by
      rw [show (2 : ℝ) ^ (4 * n) = ((2 : ℝ) ^ n) ^ 4 by rw [← pow_mul]; congr 1; ring]
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) 4
    have h2pow_eq : ((2 ^ (35 * n + 25) : ℕ) : ℝ) * (2 : ℝ) ^ (152 * n) * (2 : ℝ) ^ (22 * n) *
        (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ (4 * n) * ((2 ^ 90 : ℕ) : ℝ) ≤ ((2 ^ (251 * n + 95) : ℕ) : ℝ) := by
      have hnat : 2 ^ (35 * n + 25) * 2 ^ (152 * n) * 2 ^ (22 * n) * 2 ^ (5 * n) * 2 ^ (4 * n) * 2 ^ 90 ≤
          2 ^ (251 * n + 95) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hcast : ((2 ^ (35 * n + 25) * 2 ^ (152 * n) * 2 ^ (22 * n) * 2 ^ (5 * n) * 2 ^ (4 * n) * 2 ^ 90 : ℕ) : ℝ) ≤
          ((2 ^ (251 * n + 95) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hrew_rhs : K_p * (4 * Γ₀ * (150001000 * (n : ℝ) * L_n ^ 2 * W / K_p)) *
          (51200 * (n : ℝ) * Real.sqrt L_n *
            (5 * (81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) * (150001000 * (n : ℝ) * L_n ^ 2 * W / K_p) *
              ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) / K_p) =
        ((4 : ℝ) * 150001000 * 51200 * 5 * 81 * 150001000 * (2 : ℝ) ^ 7) *
          (((2 ^ (35 * n + 25) : ℕ) : ℝ) * (2 : ℝ) ^ (152 * n) * (2 : ℝ) ^ (22 * n)) *
          (n : ℝ) ^ 4 *
          (L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (W ^ 2 * (1 / K_p ^ 2)) := by
      dsimp only [Γ₀]; field_simp [hKp_pos.ne', hlogp_pos.ne']
    rw [hrew_rhs] at hmain1
    calc ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ)
        ≤ ((4 : ℝ) * 150001000 * 51200 * 5 * 81 * 150001000 * (2 : ℝ) ^ 7) *
          (((2 ^ (35 * n + 25) : ℕ) : ℝ) * (2 : ℝ) ^ (152 * n) * (2 : ℝ) ^ (22 * n)) *
          (n : ℝ) ^ 4 *
          (L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (W ^ 2 * (1 / K_p ^ 2)) := hmain1
      _ ≤ ((2 ^ 90 : ℕ) : ℝ) * (((2 ^ (35 * n + 25) : ℕ) : ℝ) * (2 : ℝ) ^ (152 * n) * (2 : ℝ) ^ (22 * n)) *
          (2 : ℝ) ^ (4 * n) * ((2 : ℝ) ^ (5 * n) * L_n ^ (4 * n)) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (W ^ 2 * (1 / (Real.log (p : ℝ)) ^ 2)) := by
          have hLn_fin := le_trans hLn_comb hLn5
          gcongr
      _ = (((2 ^ (35 * n + 25) : ℕ) : ℝ) * (2 : ℝ) ^ (152 * n) * (2 : ℝ) ^ (22 * n) *
          (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ (4 * n) * ((2 ^ 90 : ℕ) : ℝ)) * L_n ^ (4 * n) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hsmall : ((multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ 105 * W := by
    push_cast; linarith only [hvp_g₀_le, hlogp_le_W, hW_ge4]
  have hsum_lt : ((k_eff * H₁ * Δ + multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) <
      (V : ℝ) * Real.log (p : ℝ) := by
    have hadd : ((k_eff * H₁ * Δ + multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) =
        ((k_eff * H₁ * Δ : ℕ) : ℝ) * Real.log (p : ℝ) + ((multiplicity p g₀ + 2 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      push_cast; ring
    have hmono : ((2 ^ (251 * n + 95) : ℕ) : ℝ) * L_n ^ (4 * n) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (W ^ 2 / (Real.log (p : ℝ)) ^ 2) ≤
        ((2 ^ (251 * n + 95) : ℕ) : ℝ) * L_n ^ (4 * n) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by
      gcongr; linarith
    rw [hadd]; linarith only [hprod_le, hmono, hsmall, hV_not]
  exact_mod_cast lt_of_mul_lt_mul_right hsum_lt hlogp_pos.le

/-- 보조 48.13 (`sharp_c_exp_padic_torus_contradiction`):
홀수 `p` (`m_pow = 2^(K-1)`) 및 `p = 2` (`m_pow = 3^K`) 양쪽 모두에 공통 적용되는
날카로운 무-$n^n$ 가중 토러스 다중도 정리!
- `hcase1` (`b ∉ span_ℚ(A')`): 민코프스키 공체적 하계 `(K_p / (4 n))^j`로 즉시 모순!
- `hcase2` (`b ∈ span_ℚ(A')`, `j ≥ 2`): `2 ≤ r'` 최소성으로 즉시 모순!
- `hcase2` (`b ∈ span_ℚ(A')`, `j = 1`): `√(weightedCovolSq w A') ≤ √C_* / log p`인 계수 1 부분격자 반환! -/
private lemma sharp_c_exp_padic_torus_contradiction
    {n r_star d m_pow R_final R_tot H₀ T₀ Δ C_star p : ℕ}
    {L_n W α_ratio U K_p : ℝ}
    (hn : 2 ≤ n) (hr2 : 2 ≤ r_star) (hrn : r_star ≤ n) (hdn : d ≤ n) (hdr : d + 1 = r_star)
    (hm_pow : 1 ≤ m_pow) (hH₀_ge16 : 16 ≤ H₀) (hRtot_ge_n : n ≤ R_tot) (hRΔ_le : 2 * (R_tot * Δ) ≤ T₀)
    (hT₀_100 : 100 * R_tot ≤ T₀)
    (hLn_ge1 : 1 ≤ L_n)
    (hU_ge4 : 4 ≤ U) (hα_pos : 0 < α_ratio) (hKp_pos : 0 < K_p)
    (hKp_α_ge : 8 * (r_star : ℝ) ≤ K_p * α_ratio / (4 * (n : ℝ)))
    (hα_le : α_ratio ≤ 102400 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2))
    (hT₀_ge : α_ratio * U ≤ (T₀ : ℝ))
    (hU_le_5 : U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d)
    (hU_le_sharp : U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) *
      ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)))
    (h2R_ge : (2 : ℝ) ^ (35 * n + 25) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) ≤ (2 : ℝ) ^ R_final)
    (hp : p.Prime) {q w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i) (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hw : ∀ i, 1 ≤ w i) (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hA_ind : LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)))
    (hA_mem : ∀ u : Fin r_star, A_star u ∈ congLattice p (congDepth n p) q hcop)
    {b : Fin n → ℤ} (hb_ne : b ≠ 0)
    (hmin_ge2 : ∀ (r' : ℕ) (A' : Matrix (Fin r') (Fin n) ℤ),
      2 ≤ r' → r' ≤ n →
      LinearIndependent ℚ (fun u : Fin r' => fun i : Fin n => (A' u i : ℚ)) →
      (∀ u : Fin r', A' u ∈ congLattice p (congDepth n p) q hcop) →
      (∃ c : Fin r' → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r', c u * (A' u i : ℚ)) →
      C_star ≤ weightedCovolSq w A')
    (hcovol_ge : ∀ (j : ℕ) (A' : Matrix (Fin j) (Fin n) ℤ),
      1 ≤ j → j ≤ n →
      LinearIndependent ℚ (fun u : Fin j => fun i : Fin n => (A' u i : ℚ)) →
      (∀ u : Fin j, A' u ∈ congLattice p (congDepth n p) q hcop) →
      (K_p / (4 * (n : ℝ))) ^ j ≤ Real.sqrt (weightedCovolSq w A' : ℝ))
    {P_K : LaurPoly n} (hPK_ne : P_K ≠ 0)
    (hPK_supp : ∀ m ∈ P_K.coeff.support,
      (∃ c : Fin r_star → ℤ, m = c ᵥ* A_star) ∧
      ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤ (U / Real.sqrt ((r_star : ℝ) + 1)) ^ 2)
    (hvan_laur : ∀ s < 2 ^ R_final * H₀, ∀ vs : List (Fin n → ℂ), vs.length ≤ T₀ - R_tot * Δ →
      (∀ v ∈ vs, ∑ i : Fin n, (b i : ℂ) * v i = 0) →
      laurEval (fun i => ((q i : ℂ) ^ m_pow) ^ (s : ℤ))
        (fun i => zpow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))))
        (laurListDeriv vs P_K) = 0) :
    ∃ A1 : Matrix (Fin 1) (Fin n) ℤ,
      A1 0 ∈ congLattice p (congDepth n p) q hcop ∧
      A1 0 ≠ 0 ∧
      (∃ c_q : ℚ, ∀ i : Fin n, (b i : ℚ) = c_q * (A1 0 i : ℚ)) ∧
      Real.sqrt (weightedCovolSq w A1 : ℝ) ≤ Real.sqrt (C_star : ℝ) / Real.log (p : ℝ) := by
  let H₁ : ℕ := 2 ^ R_final * H₀
  let T₁ : ℕ := T₀ - R_tot * Δ
  let Γ₀ : ℝ := (2 : ℝ) ^ (35 * n + 25) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))
  let R_final_ball : ℝ := U / Real.sqrt ((r_star : ℝ) + 1)
  have hLn_pos : 0 < L_n := by linarith only [hLn_ge1]
  have hU_pos : 0 < U := by linarith only [hU_ge4]
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hΓ₀_ge : (2 : ℝ) ^ (35 * n + 25) ≤ Γ₀ :=
    le_mul_of_one_le_right (pow_nonneg (by norm_num) _) (Real.one_le_rpow hLn_ge1 (by positivity))
  let h_step : ℕ := (H₁ - 1) / r_star
  let M_step : ℕ := (T₁ - 1) / r_star
  have hH₁_big : 2 * r_star + 1 ≤ H₁ := by
    have h2R_gt : (2 * n + 1 : ℝ) < (2 : ℝ) ^ R_final := by
      have hn_le : (2 * n + 1 : ℝ) < (2 : ℝ) ^ (35 * n + 25) := by
        have hnat : 2 * n + 1 < 2 ^ (35 * n + 25) := by
          have := Nat.lt_two_pow_self (n := 2 * n + 1)
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast hnat
      linarith only [hn_le, hΓ₀_ge, h2R_ge]
    have h2R_nat : 2 * n + 1 ≤ 2 ^ R_final := by
      have : ((2 * n + 1 : ℕ) : ℝ) < ((2 ^ R_final : ℕ) : ℝ) := by push_cast; linarith only [h2R_gt]
      exact le_of_lt (by exact_mod_cast this)
    have h1 : 2 ^ R_final ≤ H₁ := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hT₁_big : 4 * r_star + 2 ≤ T₁ := by dsimp only [T₁]; omega
  have hh_step_pos : 1 ≤ h_step := Nat.div_pos (by omega) (by omega)
  have hM_step_pos : 1 ≤ M_step := Nat.div_pos (by omega) (by omega)
  have hH₁_cond : r_star * h_step + 1 ≤ H₁ := by dsimp only [h_step]; have := Nat.mul_div_le (H₁ - 1) r_star; omega
  have hT₁_cond : r_star * M_step + 1 ≤ T₁ := by dsimp only [M_step]; have := Nat.mul_div_le (T₁ - 1) r_star; omega
  let γ_K : Fin n → ℂ := fun i => (q i : ℂ) ^ m_pow
  have hγ_ne_c : ∀ i : Fin n, γ_K i ≠ 0 := fun i =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))
  obtain ⟨j, A', hj1, hjr, hA'_span, hA'_ind, hcases⟩ :=
    weighted_torus_multiplicity_estimate (by omega : 1 ≤ n) (by omega : 1 ≤ r_star) hrn
      hh_step_pos hM_step_pos hH₁_cond hT₁_cond w hw A_star hA_ind b hb_ne
      γ_K hγ_ne_c (prod_zpow_pow_eq_one_imp_zero hm_pow hq2 hq_cop)
      R_final_ball (by positivity) P_K hPK_ne hPK_supp
      (fun s hs vs hlen horth => hvan_laur s hs vs (le_of_lt hlen) horth)
  let D₀ : ℕ := ⌈Real.sqrt (j : ℝ) * R_final_ball⌉₊
  have hD₀_le : (D₀ : ℝ) ≤ 2 * U := by
    have hsqrt_le : Real.sqrt (j : ℝ) / Real.sqrt ((r_star : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.sqrt_le_sqrt (by have hjr_r : (j : ℝ) ≤ (r_star : ℝ) := Nat.cast_le.mpr hjr; linarith only [hjr_r])
    have hprod_le : Real.sqrt (j : ℝ) * R_final_ball ≤ U := by
      have heq : Real.sqrt (j : ℝ) * R_final_ball = U * (Real.sqrt (j : ℝ) / Real.sqrt ((r_star : ℝ) + 1)) := by
        dsimp only [R_final_ball]; ring
      rw [heq]
      exact mul_le_of_le_one_right hU_pos.le hsqrt_le
    have hlt : (D₀ : ℝ) < Real.sqrt (j : ℝ) * R_final_ball + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt, hprod_le, hU_ge4]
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
  have hA'_cong : ∀ u : Fin j, A' u ∈ congLattice p (congDepth n p) q hcop := fun u => by
    obtain ⟨c, hc⟩ := hA'_span u
    have hvec : c ᵥ* A_star = ∑ v : Fin r_star, c v • A_star v := by
      ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hc, hvec]
    exact (congLattice p (congDepth n p) q hcop).sum_mem fun v _ =>
      (congLattice p (congDepth n p) q hcop).smul_mem (c v) (hA_mem v)
  have h2pow_rhs : (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * n)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hjn : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hjr hrn)
    push_cast; linarith only [hjn, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  rcases hcases with hcase1 | ⟨hb_A', hcase2⟩
  · exfalso
    have hcov_j := hcovol_ge j A' hj1 (le_trans hjr hrn) hA'_ind hA'_cong
    have hLHS_ge : (K_p / (4 * (n : ℝ))) ^ j * ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j ≤
        Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M_step : ℝ) ^ j :=
      mul_le_mul (mul_le_mul hcov_j hh_step_ge (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hM_step_ge j) (by positivity) (by positivity)
    have hRHS_le : (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * n) * (2 * U) ^ j := by gcongr
    have hcomb := le_trans (le_trans hLHS_ge hcase1) hRHS_le
    have hmul : (H₁ : ℝ) * (K_p * α_ratio / (4 * (n : ℝ))) ^ j * U ^ j ≤
        (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ j * U ^ j := by
      have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 := mul_le_mul_of_nonneg_right hcomb (by positivity : 0 ≤ 2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j)
      have hL : (K_p / (4 * (n : ℝ))) ^ j * ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j *
          (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j) = (H₁ : ℝ) * (K_p * α_ratio / (4 * (n : ℝ))) ^ j * U ^ j := by
        simp only [div_pow, mul_pow]; field_simp [hr_pos.ne', hn_pos.ne']
      have hR : (2 : ℝ) ^ (2 * n) * (2 * U) ^ j * (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j) =
          (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ j * U ^ j := by
        rw [pow_succ, mul_pow, mul_pow, mul_pow,
            show (8 : ℝ) ^ j = (2 : ℝ) ^ j * (4 : ℝ) ^ j by rw [← mul_pow]; norm_num]
        ring
      linarith only [h1, hL, hR]
    have hcancel := le_of_mul_le_mul_right hmul (pow_pos hU_pos j)
    have hH₁_small : (H₁ : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hrn : (r_star : ℝ) ≤ (n : ℝ)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1)))
        (pow_le_pow_left₀ (by positivity) hKp_α_ge j) (by positivity) (by positivity)
      exact le_of_mul_le_mul_right (by linarith only [hcancel, h1]) (pow_pos (by positivity) j)
    have hH₁_big_r : (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) < (H₁ : ℝ) := by
      have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h2pow : (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) < (2 : ℝ) ^ (35 * n + 25) := by
        calc (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hn_le_2n (by positivity)
          _ = (2 : ℝ) ^ (3 * n + 1) := by rw [← pow_add]; congr 1; omega
          _ < (2 : ℝ) ^ (35 * n + 25) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have hH₀1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ H₀)
      dsimp only [H₁]; push_cast
      have h2R_le_H : (2 : ℝ) ^ R_final ≤ (2 : ℝ) ^ R_final * (H₀ : ℝ) := le_mul_of_one_le_right (by positivity) hH₀1
      linarith only [h2pow, hΓ₀_ge, h2R_ge, h2R_le_H]
    linarith only [hH₁_small, hH₁_big_r]
  · by_cases hj_eq1 : j = 1
    · subst hj_eq1
      have hA'_ne : A' 0 ≠ 0 := by
        intro h0
        have hzero : (fun i : Fin n => (A' 0 i : ℚ)) = 0 := by ext i; simp [h0]
        exact hA'_ind.ne_zero 0 hzero
      obtain ⟨c_vec, hc_vec⟩ := hb_A'
      have hLHS_ge : Real.sqrt (weightedCovolSq w A' : ℝ) * ((H₁ : ℝ) / (2 * (r_star : ℝ))) ≤
          Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M_step : ℝ) ^ (1 - 1) := by
        simp only [Nat.sub_self, pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_left hh_step_ge (Real.sqrt_nonneg _)
      have hRHS_le : (2 : ℝ) ^ ((n : ℝ) / 2 + ((1 : ℕ) : ℝ)) * (D₀ : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * n) * (2 * U) := by
        rw [pow_one]
        exact mul_le_mul h2pow_rhs hD₀_le (Nat.cast_nonneg _) (by positivity)
      have hcomb := le_trans (le_trans hLHS_ge hcase2) hRHS_le
      have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
      have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
      have hmul_r : Real.sqrt (weightedCovolSq w A' : ℝ) * (2 : ℝ) ^ R_final * (H₀ : ℝ) ≤
          4 * (2 : ℝ) ^ (2 * n) * (r_star : ℝ) * U := by
        have h1 := mul_le_mul_of_nonneg_right hcomb (by positivity : 0 ≤ 2 * (r_star : ℝ))
        have hL : Real.sqrt (weightedCovolSq w A' : ℝ) * ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (2 * (r_star : ℝ)) =
            Real.sqrt (weightedCovolSq w A' : ℝ) * (2 : ℝ) ^ R_final * (H₀ : ℝ) := by
          dsimp only [H₁]; push_cast; field_simp [hr_pos.ne']
        linarith only [h1, hL]
      have hsub_U : Real.sqrt (weightedCovolSq w A' : ℝ) * (2 : ℝ) ^ R_final * (H₀ : ℝ) ≤
          (20 * (2 : ℝ) ^ (24 * n + 7) * (r_star : ℝ) * (n : ℝ) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) *
            (Real.sqrt (C_star : ℝ) / Real.log (p : ℝ)) * (H₀ : ℝ) := by
        have h1 := le_trans hmul_r (mul_le_mul_of_nonneg_left hU_le_sharp (by positivity))
        have hrew : 4 * (2 : ℝ) ^ (2 * n) * (r_star : ℝ) *
            (5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) *
              (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) =
            (20 * (2 : ℝ) ^ (24 * n + 7) * (r_star : ℝ) * (n : ℝ) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) *
              (Real.sqrt (C_star : ℝ) / Real.log (p : ℝ)) * (H₀ : ℝ) := by
          have hp2 : (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ 7 * (2 : ℝ) ^ (22 * n) = (2 : ℝ) ^ (24 * n + 7) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hgoal : 4 * (2 : ℝ) ^ (2 * n) * (r_star : ℝ) *
              (5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) *
                (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) =
              20 * ((2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ 7 * (2 : ℝ) ^ (22 * n)) * (r_star : ℝ) * (n : ℝ) *
                L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * (Real.sqrt (C_star : ℝ) / Real.log (p : ℝ)) * (H₀ : ℝ) := by ring
          rw [hgoal, hp2]
        linarith only [h1, hrew]
      have hcancel_H : Real.sqrt (weightedCovolSq w A' : ℝ) * (2 : ℝ) ^ R_final ≤
          (20 * (2 : ℝ) ^ (24 * n + 7) * (r_star : ℝ) * (n : ℝ) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) *
            (Real.sqrt (C_star : ℝ) / Real.log (p : ℝ)) :=
        le_of_mul_le_mul_right hsub_U hH₀_pos
      have hcoeff_le : 20 * (2 : ℝ) ^ (24 * n + 7) * (r_star : ℝ) * (n : ℝ) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) ≤
          (2 : ℝ) ^ R_final := by
        have hr_le_2n : (r_star : ℝ) ≤ (2 : ℝ) ^ n :=
          le_trans (by exact_mod_cast hrn : (r_star : ℝ) ≤ (n : ℝ)) (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
        have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
        have h1 : 20 * (2 : ℝ) ^ (24 * n + 7) * (r_star : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (35 * n + 25) := by
          calc 20 * (2 : ℝ) ^ (24 * n + 7) * (r_star : ℝ) * (n : ℝ)
              ≤ (2 : ℝ) ^ 5 * (2 : ℝ) ^ (24 * n + 7) * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by gcongr; norm_num
            _ = (2 : ℝ) ^ (26 * n + 12) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
            _ ≤ (2 : ℝ) ^ (35 * n + 25) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2R_ge
      have hfinal_mul : Real.sqrt (weightedCovolSq w A' : ℝ) * (2 : ℝ) ^ R_final ≤
          (Real.sqrt (C_star : ℝ) / Real.log (p : ℝ)) * (2 : ℝ) ^ R_final := by
        have h1 := mul_le_mul_of_nonneg_right hcoeff_le (by positivity : 0 ≤ Real.sqrt (C_star : ℝ) / Real.log (p : ℝ))
        linarith only [hcancel_H, h1]
      refine ⟨A', hA'_cong 0, hA'_ne, ⟨c_vec 0, fun i => by simpa using hc_vec i⟩,
        le_of_mul_le_mul_right hfinal_mul (by positivity)⟩
    · exfalso
      have hj2 : 2 ≤ j := by omega
      have hC_star_le : C_star ≤ weightedCovolSq w A' :=
        hmin_ge2 j A' hj2 (le_trans hjr hrn) hA'_ind hA'_cong hb_A'
      have hsqrtC_le' : Real.sqrt (C_star : ℝ) ≤ Real.sqrt (weightedCovolSq w A' : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hC_star_le)
      have hLHS_ge : Real.sqrt (C_star : ℝ) * ((H₁ : ℝ) / (2 * (r_star : ℝ))) *
          (α_ratio * U / (4 * (r_star : ℝ))) ^ (j - 1) ≤
          Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M_step : ℝ) ^ (j - 1) :=
        mul_le_mul (mul_le_mul hsqrtC_le' hh_step_ge (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) hM_step_ge (j - 1)) (by positivity) (by positivity)
      have hRHS_le : (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * n) * (2 * U) ^ j := by gcongr
      have hcomb := le_trans (le_trans hLHS_ge hcase2) hRHS_le
      have hj_sub : j = (j - 1) + 1 := by omega
      have hmul : Real.sqrt (C_star : ℝ) * (H₁ : ℝ) * α_ratio ^ (j - 1) * U ^ (j - 1) ≤
          (2 : ℝ) ^ (2 * n + 1) * 2 * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) * U * U ^ (j - 1) := by
        have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
        have h1 := mul_le_mul_of_nonneg_right hcomb (by positivity : 0 ≤ 2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ (j - 1))
        have hL : Real.sqrt (C_star : ℝ) * ((H₁ : ℝ) / (2 * (r_star : ℝ))) *
            (α_ratio * U / (4 * (r_star : ℝ))) ^ (j - 1) *
            (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ (j - 1)) =
            Real.sqrt (C_star : ℝ) * (H₁ : ℝ) * α_ratio ^ (j - 1) * U ^ (j - 1) := by
          rw [div_pow, mul_pow]; field_simp [hr_pos.ne']
        have hR : (2 : ℝ) ^ (2 * n) * (2 * U) ^ j * (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ (j - 1)) =
            (2 : ℝ) ^ (2 * n + 1) * 2 * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) * U * U ^ (j - 1) := by
          rw [show (2 * U) ^ j = (2 * U) ^ (j - 1) * (2 * U) by rw [← pow_succ, ← hj_sub],
              pow_succ, mul_pow, mul_pow, mul_pow,
              show (8 : ℝ) ^ (j - 1) = (2 : ℝ) ^ (j - 1) * (4 : ℝ) ^ (j - 1) by rw [← mul_pow]; norm_num]
          ring
        linarith only [h1, hL, hR]
      have hcancel1 : Real.sqrt (C_star : ℝ) * ((2 : ℝ) ^ R_final * (H₀ : ℝ)) * α_ratio ^ (j - 1) ≤
          (2 : ℝ) ^ (2 * n + 1) * 2 * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) * U := by
        have h := le_of_mul_le_mul_right hmul (pow_pos hU_pos (j - 1))
        dsimp only [H₁] at h; push_cast at h; exact h
      have hd_split : d = (j - 1) + (r_star - j) := by omega
      have hcancel2 : (2 : ℝ) ^ R_final ≤
          (2 : ℝ) ^ (2 * n + 1) * 10 * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) *
            (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j) := by
        have hsub_U := le_trans hcancel1 (mul_le_mul_of_nonneg_left hU_le_5 (by positivity))
        have hR_rew : (2 : ℝ) ^ (2 * n + 1) * 2 * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) *
            (5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) =
            ((2 : ℝ) ^ (2 * n + 1) * 10 * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) *
              (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j)) *
            (Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * α_ratio ^ (j - 1)) := by
          rw [show 16 * α_ratio / (r_star : ℝ) = (16 / (r_star : ℝ)) * α_ratio by ring, mul_pow, hd_split, pow_add]; ring
        have hL_rew : Real.sqrt (C_star : ℝ) * ((2 : ℝ) ^ R_final * (H₀ : ℝ)) * α_ratio ^ (j - 1) =
            (2 : ℝ) ^ R_final * (Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * α_ratio ^ (j - 1)) := by ring
        rw [hL_rew, hR_rew] at hsub_U
        have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
        have hC_star_pos : (0 : ℝ) < Real.sqrt (C_star : ℝ) := by
          have hC_pos_r : (0 : ℝ) < (C_star : ℝ) := by
            have : 0 < C_star := by
              by_contra h0; push Not at h0
              have h0eq : C_star = 0 := by omega
              have hU0 : U ≤ 0 := by simpa [h0eq] using hU_le_5
              linarith only [hU0, hU_pos]
            exact_mod_cast this
          exact Real.sqrt_pos.mpr hC_pos_r
        exact le_of_mul_le_mul_right hsub_U (by positivity)
      have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
      have hr_pow_miracle : (r_star : ℝ) * (r_star : ℝ) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d * (n : ℝ) ^ (r_star - j) ≤
          (2 : ℝ) ^ (2 * n) := by
        have hpow_eq : (r_star : ℝ) * (r_star : ℝ) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d * (n : ℝ) ^ (r_star - j) =
            (r_star : ℝ) * ((n : ℝ) / (r_star : ℝ)) ^ (r_star - j) := by
          rw [_root_.one_div_pow, div_pow, hd_split, pow_add]
          field_simp [hr_pos.ne']
        rw [hpow_eq]
        have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) / (r_star : ℝ) := (one_le_div hr_pos).mpr (by exact_mod_cast hrn)
        have hr_le_2n : (r_star : ℝ) ≤ (2 : ℝ) ^ n :=
          le_trans (by exact_mod_cast hrn : (r_star : ℝ) ≤ (n : ℝ)) (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
        have hnr_le_2n : ((n : ℝ) / (r_star : ℝ)) ^ (r_star - j) ≤ (2 : ℝ) ^ n :=
          le_trans (pow_le_pow_right₀ hnr_ge1 (Nat.sub_le r_star j)) (n_div_d_pow_d_le_two_pow_n (by omega) hrn)
        calc (r_star : ℝ) * ((n : ℝ) / (r_star : ℝ)) ^ (r_star - j)
            ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := mul_le_mul hr_le_2n hnr_le_2n (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_add]; congr 1; omega
      have h2R_lt_Γ₀ : (2 : ℝ) ^ R_final < Γ₀ := by
        have hα_pow : α_ratio ^ (r_star - j) ≤
            (102400 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
          have h10 : (102400 : ℝ) ^ (r_star - j) ≤ (102400 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
          have hLn_rj : (L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
            rw [← Real.rpow_natCast (L_n ^ ((3 : ℝ) / 2)) (r_star - j), ← Real.rpow_mul hLn_pos.le]
            refine Real.rpow_le_rpow_of_exponent_le hLn_ge1 ?_
            have hsub_n : ((r_star - j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r_star - j ≤ n)
            linarith only [hsub_n]
          calc α_ratio ^ (r_star - j)
              ≤ (102400 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) := pow_le_pow_left₀ hα_pos.le hα_le (r_star - j)
            _ = (102400 : ℝ) ^ (r_star - j) * (n : ℝ) ^ (r_star - j) * (L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) := by rw [mul_pow, mul_pow]
            _ ≤ (102400 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
        have h8_n : (8 : ℝ) ^ (j - 1) ≤ (8 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        have h16_n : (16 : ℝ) ^ d ≤ (16 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hdn
        have hconst_lt : (2 : ℝ) ^ (2 * n + 1) * 10 * (8 : ℝ) ^ n * (16 : ℝ) ^ n *
            (102400 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) < (2 : ℝ) ^ (35 * n + 25) := by
          have h8_16_10 : (8 : ℝ) ^ n * (16 : ℝ) ^ n * (102400 : ℝ) ^ n ≤ (2 : ℝ) ^ (24 * n) := by
            rw [← mul_pow, ← mul_pow, show (2 : ℝ) ^ (24 * n) = ((2 : ℝ) ^ 24) ^ n by rw [← pow_mul]]
            exact pow_le_pow_left₀ (by positivity) (by norm_num) n
          calc (2 : ℝ) ^ (2 * n + 1) * 10 * (8 : ℝ) ^ n * (16 : ℝ) ^ n * (102400 : ℝ) ^ n * (2 : ℝ) ^ (2 * n)
              ≤ (2 : ℝ) ^ (2 * n + 1) * 16 * (2 : ℝ) ^ (24 * n) * (2 : ℝ) ^ (2 * n) := by
                have h1 : (2 : ℝ) ^ (2 * n + 1) * 10 * ((8 : ℝ) ^ n * (16 : ℝ) ^ n * (102400 : ℝ) ^ n) * (2 : ℝ) ^ (2 * n) ≤
                    (2 : ℝ) ^ (2 * n + 1) * 16 * (2 : ℝ) ^ (24 * n) * (2 : ℝ) ^ (2 * n) := by gcongr; norm_num
                linarith only [h1]
            _ = (2 : ℝ) ^ (28 * n + 5) := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
            _ < (2 : ℝ) ^ (35 * n + 25) := pow_lt_pow_right₀ (by norm_num) (by omega)
        calc (2 : ℝ) ^ R_final
            ≤ (2 : ℝ) ^ (2 * n + 1) * 10 * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) *
                (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j) := hcancel2
          _ = (2 : ℝ) ^ (2 * n + 1) * 10 * (8 : ℝ) ^ (j - 1) * (16 : ℝ) ^ d *
                ((r_star : ℝ) * (r_star : ℝ) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d) * α_ratio ^ (r_star - j) := by
                rw [mul_pow, show 16 / (r_star : ℝ) = 16 * (1 / (r_star : ℝ)) by ring, mul_pow]; ring
          _ ≤ (2 : ℝ) ^ (2 * n + 1) * 10 * (8 : ℝ) ^ n * (16 : ℝ) ^ n *
                ((r_star : ℝ) * (r_star : ℝ) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d) *
                ((102400 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by gcongr
          _ = ((2 : ℝ) ^ (2 * n + 1) * 10 * (8 : ℝ) ^ n * (16 : ℝ) ^ n * (102400 : ℝ) ^ n) *
                ((r_star : ℝ) * (r_star : ℝ) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d * (n : ℝ) ^ (r_star - j)) *
                L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by ring
          _ ≤ ((2 : ℝ) ^ (2 * n + 1) * 10 * (8 : ℝ) ^ n * (16 : ℝ) ^ n * (102400 : ℝ) ^ n) *
                (2 : ℝ) ^ (2 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
          _ < (2 : ℝ) ^ (35 * n + 25) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) :=
                mul_lt_mul_of_pos_right hconst_lt (by positivity)
          _ = Γ₀ := rfl
      linarith only [h2R_ge, h2R_lt_Γ₀]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1500000 in
/-- **핵심 정리 48.14 (`c_exp_padic_baker_rank_ge2` — 계수 `r_star ≥ 2` 무-$n^n$ $p$-진 Baker 엔진)**:
반복 Kummer–Besicovitch 축소 (홀수 `p`: 2-등분 + 부호행렬, `p = 2`: 3-등분 + `radMat`)로
로랑 다항식의 가중 반지름을 `U / √(r_star + 1)` 이하로 축소시킨 뒤
`c_exp_padic_torus_contradiction`과 충돌시켜 $n^n$ 인자 없이
$$V \log p \le 2^{255 n + 95} \cdot (\log(n + 2))^{4 n} \cdot p \cdot \Omega \cdot W^3$$
을 증명한다! -/
private theorem sharp_c_exp_padic_baker_rank_ge2 {n r_star p V B : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hr2 : 2 ≤ r_star) (hrn : r_star ≤ n) (hB1 : 1 ≤ B)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hq_p : ∀ i, ¬ p ∣ q i)
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) (hb_B : ∀ i, (b i).natAbs ≤ B)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat))
    (hcop : ∀ i, (q i).Coprime (p ^ congDepth n p))
    (hb_mem : b ∈ congLattice p (congDepth n p) q hcop)
    {A_star : Matrix (Fin r_star) (Fin n) ℤ} {C_star : ℕ}
    (hsub : 1 ≤ r_star ∧ r_star ≤ n ∧
      LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)) ∧
      (∀ u : Fin r_star, A_star u ∈ congLattice p (congDepth n p) q hcop) ∧
      (∃ c : Fin r_star → ℤ, b = ∑ u : Fin r_star, c u • A_star u))
    (hC_eq : C_star = weightedCovolSq (intWeight q) A_star)
    (hC1 : 1 ≤ C_star)
    (hC_le : C_star ≤ (p ^ congDepth n p) ^ 2 * (∏ i : Fin n, intWeight q i) ^ 2)
    (hmin_ge2 : ∀ (r' : ℕ) (A' : Matrix (Fin r') (Fin n) ℤ),
      2 ≤ r' → r' ≤ n →
      LinearIndependent ℚ (fun u : Fin r' => fun i : Fin n => (A' u i : ℚ)) →
      (∀ u : Fin r', A' u ∈ congLattice p (congDepth n p) q hcop) →
      (∃ c : Fin r' → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r', c u * (A' u i : ℚ)) →
      C_star ≤ weightedCovolSq (intWeight q) A') :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (251 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) + 105 * W := by
  classical
  intro Ω W
  rw [show (2 : ℝ) ^ (251 * n + 95) = ((2 ^ (251 * n + 95) : ℕ) : ℝ) by push_cast; rfl]
  by_contra hV_not
  push Not at hV_not
  have hp : p.Prime := Fact.out
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hprime i).two_le
  have hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j) := fun i j hij =>
    (Nat.coprime_primes (hprime i) (hprime j)).mpr fun heq => hij (hinj heq)
  let w : Fin n → ℕ := intWeight q
  have hw : ∀ i, 1 ≤ w i := fun i => intWeight_pos q i
  have hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ) := fun i => by
    have h1 := two_mul_log_lt_intWeight q i
    have h2 : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
    dsimp only [w]; linarith only [h1, h2]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp2_r])
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ =>
    Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
  let L_n : ℝ := Real.log ((n : ℝ) + 2)
  have hLn_ge1 : 1 ≤ L_n := by
    have h4 : Real.exp 1 ≤ (n : ℝ) + 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [this, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
  have hLn_pos : 0 < L_n := by linarith only [hLn_ge1]
  have hLn_le_n1 : L_n ≤ (n : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)
    dsimp only [L_n]; linarith only [h]
  have h2nΩ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
    have hlogq : ∀ i, (1 : ℝ) / 2 ≤ Real.log (q i : ℝ) := fun i =>
      le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hq2 i))
    have hΩ_ge : (1 : ℝ) / (2 : ℝ) ^ n ≤ Ω := by
      have h1 : (1 : ℝ) / (2 : ℝ) ^ n = ∏ _i : Fin n, ((1 : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
      rw [h1]; dsimp only [Ω]; gcongr with i _; exact hlogq i
    have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have := mul_le_mul_of_nonneg_left hΩ_ge h2p.le
    rwa [mul_div_cancel₀ _ h2p.ne'] at this
  have hlog_arg_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
    linarith only [hnn]
  have hW_ge4 : 4 ≤ W := by
    dsimp only [W]; have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hlog_arg_nn, hn2]
  have hW_pos : 0 < W := by linarith only [hW_ge4]
  have hn_le_W : (n : ℝ) ≤ W := by dsimp only [W]; linarith only [hlog_arg_nn]
  have hlogp_le_W : Real.log (p : ℝ) ≤ W := by
    dsimp only [W]
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
      have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
      have hBΩ : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω * (B : ℝ) := by nlinarith only [h2nΩ_ge1, hB1_r]
      nlinarith only [hp_pos, hBΩ, show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    have h1 := Real.log_le_log hp_pos hp_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    nlinarith only [h1, hlog2_lt1, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hlogB_le_W : Real.log (B : ℝ) ≤ W := by
    dsimp only [W]
    have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
      have hpΩ : (1 : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω) := by nlinarith only [h2nΩ_ge1, hp2_r]
      nlinarith only [hB1_r, hpΩ, show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    have h1 := Real.log_le_log (by linarith only [hB1_r]) hB_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    nlinarith only [h1, hlog2_lt1, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hlogpΩ_le_W : Real.log ((p : ℝ) * Ω) ≤ W := by
    dsimp only [W]
    have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have hpΩ_pos : 0 < (p : ℝ) * Ω := mul_pos hp_pos hΩ_pos
    have h1 : (p : ℝ) * Ω ≤ (p : ℝ) * Ω * (B : ℝ) + 2 := by nlinarith only [hpΩ_pos, hB1_r]
    have h2 := Real.log_le_log (mul_pos hp_pos hΩ_pos) h1
    linarith only [h2, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hsqrt4n : Real.sqrt (Real.log (4 * (n : ℝ) + 4)) ≤ 2 * Real.sqrt L_n := by
    have hle : Real.log (4 * (n : ℝ) + 4) ≤ 4 * L_n := by
      have harg : 4 * (n : ℝ) + 4 ≤ ((n : ℝ) + 2) ^ (4 : ℕ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hn2, sq_nonneg ((n : ℝ) + 2), sq_nonneg ((n : ℝ) - 2)]
      have h1 := Real.log_le_log (by positivity) harg
      rwa [Real.log_pow] at h1
    calc Real.sqrt (Real.log (4 * (n : ℝ) + 4)) ≤ Real.sqrt (4 * L_n) := Real.sqrt_le_sqrt hle
      _ = 2 * Real.sqrt L_n := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hsqrt4n_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := by
    have h1 : (1 : ℝ) ≤ Real.log (4 * (n : ℝ) + 4) := by
      have h4 : Real.exp 1 ≤ 4 * (n : ℝ) + 4 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [this, Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h4; rwa [Real.log_exp] at this
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := Real.sqrt_le_sqrt h1
  have hsqrtC_ge1 : (1 : ℝ) ≤ Real.sqrt (C_star : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (C_star : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hC1)
  have hsqrtC_pos : 0 < Real.sqrt (C_star : ℝ) := by linarith only [hsqrtC_ge1]
  have hsqrtC_le : Real.sqrt (C_star : ℝ) ≤ 81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω := by
    have h1 : Real.sqrt (C_star : ℝ) ≤ (p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ)) := by
      have hsq : (C_star : ℝ) ≤ ((p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ))) ^ 2 := by
        rw [mul_pow]; exact_mod_cast hC_le
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have h2 := pow_congDepth_le (n := n) hp
    have h3 : (∏ i : Fin n, (w i : ℝ)) ≤ (4 : ℝ) ^ n * Ω := prod_intWeight_le_ge2 hq2
    have hexp : Real.exp (100 * (n : ℝ)) ≤ (2 : ℝ) ^ (150 * n) := by
      have he2 : Real.exp 2 ≤ 8 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have he3 : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
        nlinarith only [hsq, he3, Real.exp_pos 1]
      calc Real.exp (100 * (n : ℝ)) = Real.exp ((50 * n : ℕ) * (2 : ℝ)) := by push_cast; ring_nf
        _ = (Real.exp 2) ^ (50 * n) := by rw [Real.exp_natCast_mul]
        _ ≤ (8 : ℝ) ^ (50 * n) := pow_le_pow_left₀ (Real.exp_pos 2).le he2 _
        _ = ((2 : ℝ) ^ 3) ^ (50 * n) := by norm_num
        _ = (2 : ℝ) ^ (150 * n) := by rw [← pow_mul]; congr 1; ring
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    calc Real.sqrt (C_star : ℝ)
        ≤ (p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ)) := h1
      _ ≤ (81 * Real.exp (100 * (n : ℝ)) * (p : ℝ)) * ((4 : ℝ) ^ n * Ω) := mul_le_mul h2 h3 (by positivity) (by positivity)
      _ ≤ (81 * (2 : ℝ) ^ (150 * n) * (p : ℝ)) * ((2 : ℝ) ^ (2 * n) * Ω) := by rw [h4]; gcongr
      _ = 81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω := by
          have : (2 : ℝ) ^ (150 * n) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (152 * n) := by rw [← pow_add]; congr 1; omega
          linear_combination (81 * (p : ℝ) * Ω) * this
  have hlogC_star_le : Real.log (Real.sqrt (C_star : ℝ)) ≤ 160 * W := by
    have h1 := Real.log_le_log hsqrtC_pos hsqrtC_le
    have hrew : 81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω = (81 * (2 : ℝ) ^ (152 * n)) * ((p : ℝ) * Ω) := by ring
    rw [hrew, Real.log_mul (by positivity) (mul_pos hp_pos hΩ_pos).ne',
        Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hlog81 : Real.log 81 ≤ 7 := by
      have := Real.log_le_log (by norm_num) (by norm_num : (81 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ))
      rw [Real.log_pow] at this; push_cast at this; linarith only [this, hlog2_lt1]
    push_cast at h1; nlinarith only [h1, hlog81, hlog2_lt1, hlogpΩ_le_W, hn_le_W, hW_ge4]
  -- Step 1: Opaque ZERO-`n^n` parameters `d, Γ₀, R_final, K, R_tot, α_ratio, H₀, U, T₀, Δ, H₁, T₁, S_log`!
  let d : ℕ := r_star - 1
  have hd1 : 1 ≤ d := by omega
  have hdn : d ≤ n := by omega
  have hdr : d + 1 = r_star := by omega
  let k_eff : ℕ := congEffDepth n p
  have hk_eff_pos : 1 ≤ k_eff := congEffDepth_ge_one n p
  let Γ₀ : ℝ := ((2 ^ (35 * n + 25) : ℕ) : ℝ) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))
  have hΓ₀_pos : 0 < Γ₀ := by positivity
  have hΓ₀_ge : ((2 ^ (35 * n + 25) : ℕ) : ℝ) ≤ Γ₀ :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hLn_ge1 (by positivity))
  obtain ⟨R_final, hRfin_def⟩ : ∃ x : ℕ, x = ⌈Real.log Γ₀ / Real.log 2⌉₊ + 1 := ⟨_, rfl⟩
  have hRfin_ge : 35 * n + 25 ≤ R_final := by
    have h1 : ((35 * n + 25 : ℕ) : ℝ) ≤ Real.log Γ₀ / Real.log 2 := by
      rw [le_div_iff₀ (by linarith only [hlog2_ge])]
      have hlog := Real.log_le_log (by positivity) hΓ₀_ge
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    have h2 : 35 * n + 25 ≤ ⌈Real.log Γ₀ / Real.log 2⌉₊ := by exact_mod_cast le_trans h1 (Nat.le_ceil _)
    rw [hRfin_def]; omega
  have h2R_ge : Γ₀ ≤ (2 : ℝ) ^ R_final := by
    have h1 : Real.log Γ₀ / Real.log 2 ≤ (R_final : ℝ) :=
      le_trans (Nat.le_ceil _) (by rw [hRfin_def]; push_cast; linarith)
    have h2 := (div_le_iff₀ (by linarith only [hlog2_ge])).mp h1
    rw [← Real.log_pow] at h2
    exact (Real.log_le_log_iff hΓ₀_pos (by positivity)).mp h2
  have h2R_le : (2 : ℝ) ^ R_final ≤ 4 * Γ₀ := by
    have hlogΓ_nn : 0 ≤ Real.log Γ₀ := Real.log_nonneg (le_trans (by exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)) hΓ₀_ge)
    have hlt : (⌈Real.log Γ₀ / Real.log 2⌉₊ : ℝ) < Real.log Γ₀ / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlogΓ_nn (by linarith only [hlog2_ge]))
    have hR_lt : (R_final : ℝ) < Real.log Γ₀ / Real.log 2 + 2 := by rw [hRfin_def]; push_cast; linarith only [hlt]
    have hmul := mul_lt_mul_of_pos_right hR_lt (by linarith only [hlog2_ge] : 0 < Real.log 2)
    rw [add_mul, div_mul_cancel₀ _ (by linarith only [hlog2_ge] : Real.log 2 ≠ 0)] at hmul
    have hlog4 : Real.log (4 * Γ₀) = Real.log Γ₀ + 2 * Real.log 2 := by
      rw [Real.log_mul (by norm_num) hΓ₀_pos.ne', show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    rw [← Real.log_pow, ← hlog4] at hmul
    exact le_of_lt ((Real.log_lt_log_iff (by positivity) (by positivity)).mp hmul)
  have hRfin_le : (R_final : ℝ) ≤ 100 * (n : ℝ) * L_n := by
    have hlogΓ : Real.log Γ₀ ≤ 49 * (n : ℝ) * L_n := by
      dsimp only [Γ₀]; rw [Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_rpow hLn_pos]
      have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith only [hlog2_lt1, hlogLn, hLn_ge1, hn2]
    have hdiv : Real.log Γ₀ / Real.log 2 ≤ 98 * (n : ℝ) * L_n := by
      rw [div_le_iff₀ (by linarith only [hlog2_ge])]
      nlinarith only [hlogΓ, hlog2_ge, show 0 ≤ (n : ℝ) * L_n by positivity]
    have hlogΓ_nn : 0 ≤ Real.log Γ₀ := Real.log_nonneg (le_trans (by exact_mod_cast Nat.one_le_pow _ 2 (by norm_num)) hΓ₀_ge)
    have hlt : (⌈Real.log Γ₀ / Real.log 2⌉₊ : ℝ) < Real.log Γ₀ / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlogΓ_nn (by linarith only [hlog2_ge]))
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hRfin_def]; push_cast; nlinarith only [hlt, hdiv, hn2, hLn_ge1]
  clear hRfin_def
  -- Halving rounds `K`: `Nat.clog 3 (16 * (r_star + 1))` if `p = 2`, else `Nat.clog 2 (32 * (r_star + 1)) + 1`!
  obtain ⟨K, hK_def⟩ : ∃ x : ℕ, x = if p = 2 then Nat.clog 3 (16 * (r_star + 1)) else Nat.clog 2 (32 * (r_star + 1)) + 1 := ⟨_, rfl⟩
  have hK_le : (K : ℝ) ≤ 16 * L_n := by
    rw [hK_def]; split_ifs with hp2_eq
    · set k3 := Nat.clog 3 (16 * (r_star + 1))
      by_cases hk0 : k3 = 0
      · rw [hk0, Nat.cast_zero]; positivity
      · have hlt : 3 ^ (k3 - 1) < 16 * (r_star + 1) :=
          (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 3)).mp (by omega)
        have hle : (3 : ℝ) ^ (k3 - 1) ≤ 32 * (n : ℝ) := by exact_mod_cast (show 3 ^ (k3 - 1) ≤ 32 * n by omega)
        have hlog := Real.log_le_log (by positivity) hle
        rw [Real.log_pow, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega))] at hlog
        have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
          have := Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
          rwa [Real.log_exp] at this
        have hlog32 : Real.log 32 ≤ 5 := by
          rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hlog2_lt1]
        have hlogn : Real.log (n : ℝ) ≤ L_n := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith only [])
        have hk_cast : ((k3 - 1 : ℕ) : ℝ) = (k3 : ℝ) - 1 := Nat.cast_sub (by omega)
        rw [hk_cast] at hlog
        have hk1_nn : (0 : ℝ) ≤ (k3 : ℝ) - 1 := by
          have hk3_1 : (1 : ℝ) ≤ (k3 : ℝ) := by exact_mod_cast (by omega : 1 ≤ k3)
          linarith only [hk3_1]
        nlinarith only [hlog, hlog3_ge1, hlog32, hlogn, hLn_ge1, hk1_nn]
    · set k2 := Nat.clog 2 (32 * (r_star + 1))
      have hk2_le : (k2 : ℝ) ≤ 15 * L_n := by
        by_cases hk0 : k2 = 0
        · rw [hk0, Nat.cast_zero]; positivity
        · have hlt : 2 ^ (k2 - 1) < 32 * (r_star + 1) :=
            (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
          have hle : (2 : ℝ) ^ (k2 - 1) ≤ 64 * (n : ℝ) := by exact_mod_cast (show 2 ^ (k2 - 1) ≤ 64 * n by omega)
          have hlog := Real.log_le_log (by positivity) hle
          rw [Real.log_pow, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega))] at hlog
          have hlog64 : Real.log 64 ≤ 6 := by
            rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hlog2_lt1]
          have hlogn : Real.log (n : ℝ) ≤ L_n := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith only [])
          have hk_cast : ((k2 - 1 : ℕ) : ℝ) = (k2 : ℝ) - 1 := Nat.cast_sub (by omega)
          rw [hk_cast] at hlog
          have hk1_nn : (0 : ℝ) ≤ (k2 : ℝ) - 1 := by
            have hk2_1 : (1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ k2)
            linarith only [hk2_1]
          nlinarith only [hlog, hlog64, hlogn, hlog2_ge, hLn_ge1, hk1_nn]
      push_cast; linarith only [hk2_le, hLn_ge1]
  let R_tot : ℕ := K * (2 * n + 5) + R_final
  have hRtot_ge_Rfin : R_final ≤ R_tot := Nat.le_add_left _ _
  have hRtot_ge20 : 20 ≤ R_tot := by omega
  have hRtot_ge_n : n ≤ R_tot := by omega
  have hRtot_pos_r : (0 : ℝ) < (R_tot : ℝ) := by exact_mod_cast (by omega : 0 < R_tot)
  have hRtot_le : (R_tot : ℝ) ≤ 200 * (n : ℝ) * L_n := by
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2n5 : 2 * (n : ℝ) + 5 ≤ 5 * (n : ℝ) := by linarith only [hn2_r]
    have hKn : (K : ℝ) * (2 * (n : ℝ) + 5) ≤ 80 * (n : ℝ) * L_n := by
      have h1 := mul_le_mul hK_le h2n5 (by positivity) (by positivity); linarith only [h1]
    dsimp only [R_tot]; push_cast; linarith only [hKn, hRfin_le]
  let K_p : ℝ := (k_eff : ℝ) * Real.log (p : ℝ)
  have hke_logp_ge : 100 * (n : ℝ) ≤ K_p := congEffDepth_mul_log_ge hp
  have hlogp_le_Kp : Real.log (p : ℝ) ≤ K_p := by
    have hk1 : (1 : ℝ) ≤ (k_eff : ℝ) := by exact_mod_cast hk_eff_pos
    dsimp only [K_p]; nlinarith only [hk1, hlogp_pos]
  have hKp_pos : 0 < K_p := lt_of_lt_of_le hlogp_pos hlogp_le_Kp
  have hKp_le_k0 : K_p ≤ (congDepth n p : ℝ) * Real.log (p : ℝ) := by
    have hke_le_k0 : k_eff ≤ congDepth n p := congEffDepth_le_congDepth n p
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hke_le_k0) hlogp_pos.le
  have hke_logp_le : K_p ≤ 105 * W := by
    have hk0_le : (congDepth n p : ℝ) * Real.log (p : ℝ) ≤ 100 * (n : ℝ) + 5 * Real.log (p : ℝ) := by
      unfold congDepth; split_ifs with hp5
      · by_cases hle1 : (100 * (n : ℝ)) / Real.log (p : ℝ) ≤ 1
        · have hceil1 : ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
          rw [show max 1 ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ = 1 by omega]; push_cast
          linarith only [hlogp_pos, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
        · push Not at hle1
          have hceil_lt : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) < (100 * (n : ℝ)) / Real.log (p : ℝ) + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')]
          have hmul := mul_le_mul_of_nonneg_right hceil_lt.le hlogp_pos.le
          rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne', one_mul] at hmul; linarith only [hmul, hlogp_pos]
      · have hceil_lt : (⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ : ℝ) < (100 * (n : ℝ)) / Real.log (p : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hmul := mul_le_mul_of_nonneg_right (by push_cast; linarith only [hceil_lt] :
            ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ + 4 : ℕ) : ℝ) ≤ (100 * (n : ℝ)) / Real.log (p : ℝ) + 5) hlogp_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne'] at hmul; linarith only [hmul]
    linarith only [hKp_le_k0, hk0_le, hn_le_W, hlogp_le_W]
  have hcovol_ge : ∀ (j : ℕ) (A' : Matrix (Fin j) (Fin n) ℤ),
      1 ≤ j → j ≤ n →
      LinearIndependent ℚ (fun u : Fin j => fun i : Fin n => (A' u i : ℚ)) →
      (∀ u : Fin j, A' u ∈ congLattice p (congDepth n p) q hcop) →
      (K_p / (4 * (n : ℝ))) ^ j ≤ Real.sqrt (weightedCovolSq w A' : ℝ) := fun j A' hj1 hjn hAi hAm =>
    congLattice_sublattice_covol_ge hn hj1 hjn hp hq2 hq_cop hw hw_log hcop hAi hAm hKp_pos hKp_le_k0
  have hsqrtC_ge_Kp : (K_p / (4 * (n : ℝ))) ^ r_star ≤ Real.sqrt (C_star : ℝ) := by
    rw [hC_eq]; exact hcovol_ge r_star A_star (by omega) hrn hsub.2.2.1 hsub.2.2.2.1
  let α_ratio : ℝ := 25600 * (R_tot : ℝ) * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) / K_p
  have hα_pos : 0 < α_ratio := by positivity
  have hKp_α_eq : K_p * α_ratio / (4 * (n : ℝ)) = 6400 * (R_tot : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only [α_ratio]; field_simp [hKp_pos.ne', hn_pos.ne']; ring
  have hKp_α_ge_Rtot : 6400 * (R_tot : ℝ) ≤ K_p * α_ratio / (4 * (n : ℝ)) := by
    rw [hKp_α_eq]; nlinarith only [hsqrt4n_ge1, show (0 : ℝ) ≤ 6400 * (R_tot : ℝ) by positivity]
  have hKp_α_ge : 8 * (r_star : ℝ) ≤ K_p * α_ratio / (4 * (n : ℝ)) := by
    have hrR : (r_star : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast (le_trans hrn hRtot_ge_n)
    linarith only [hKp_α_ge_Rtot, hrR]
  have hα_le : α_ratio ≤ 102400 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2) := by
    have hLn32 : L_n * Real.sqrt L_n = L_n ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]; conv_lhs => arg 1; rw [← Real.rpow_one L_n]
      rw [← Real.rpow_add hLn_pos]; congr 1; norm_num
    have hnum : 25600 * (R_tot : ℝ) * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) ≤
        10240000 * (n : ℝ) ^ 2 * L_n ^ ((3 : ℝ) / 2) := by
      have h1 := mul_le_mul hRtot_le hsqrt4n (Real.sqrt_nonneg _) (by positivity)
      have h2 : (R_tot : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) ≤ 400 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2) := by
        nlinarith only [h1, hLn32]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 25600 * (n : ℝ))
      linarith only [h3]
    dsimp only [α_ratio]; rw [div_le_iff₀ hKp_pos]
    have hmul := mul_le_mul_of_nonneg_left hke_logp_ge (by positivity : (0 : ℝ) ≤ 102400 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2))
    linarith only [hnum, hmul]
  have hα_le_logp : α_ratio ≤ 10240000 * (n : ℝ) ^ 2 * L_n ^ ((3 : ℝ) / 2) / Real.log (p : ℝ) := by
    have hLn32 : L_n * Real.sqrt L_n = L_n ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]; conv_lhs => arg 1; rw [← Real.rpow_one L_n]
      rw [← Real.rpow_add hLn_pos]; congr 1; norm_num
    have hnum : 25600 * (R_tot : ℝ) * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) ≤
        10240000 * (n : ℝ) ^ 2 * L_n ^ ((3 : ℝ) / 2) := by
      have h1 := mul_le_mul hRtot_le hsqrt4n (Real.sqrt_nonneg _) (by positivity)
      have h2 : (R_tot : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) ≤ 400 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2) := by
        nlinarith only [h1, hLn32]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 25600 * (n : ℝ))
      linarith only [h3]
    dsimp only [α_ratio]
    exact le_trans (div_le_div_of_nonneg_right hnum hKp_pos.le) (div_le_div_of_nonneg_left (by positivity) hlogp_pos hlogp_le_Kp)
  have hCα_ge : (4096 : ℝ) ≤ Real.sqrt (C_star : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
    have hsplit : (K_p / (4 * (n : ℝ))) ^ r_star * (16 * α_ratio / (r_star : ℝ)) ^ d =
        (K_p / (4 * (n : ℝ))) * (4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ))) ^ d := by
      have hpow_r : (K_p / (4 * (n : ℝ))) ^ r_star = (K_p / (4 * (n : ℝ))) ^ d * (K_p / (4 * (n : ℝ))) := by
        rw [← hdr, pow_add, pow_one]
      rw [hpow_r]
      calc (K_p / (4 * (n : ℝ))) ^ d * (K_p / (4 * (n : ℝ))) * (16 * α_ratio / (r_star : ℝ)) ^ d
          = (K_p / (4 * (n : ℝ))) * ((K_p / (4 * (n : ℝ))) * (16 * α_ratio / (r_star : ℝ))) ^ d := by rw [mul_pow]; ring
        _ = _ := by congr 2; field_simp [hn_pos.ne', hr_pos.ne']; ring
    have hbase_ge : (102400 : ℝ) ≤ 4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ)) := by
      have hrew : 4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ)) = 16 * (K_p * α_ratio / (4 * (n : ℝ))) / (r_star : ℝ) := by
        field_simp [hn_pos.ne', hr_pos.ne']; ring
      rw [hrew, le_div_iff₀ hr_pos]
      have hrR : (r_star : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast (le_trans hrn hRtot_ge_n)
      linarith only [hKp_α_ge_Rtot, hrR]
    have hpow_ge : (102400 : ℝ) ≤ (4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ))) ^ d := by
      calc (102400 : ℝ) = (102400 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (102400 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
        _ ≤ (4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ))) ^ d := pow_le_pow_left₀ (by norm_num) hbase_ge d
    have hKp4 : (25 : ℝ) ≤ K_p / (4 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hke_logp_ge]
    have h1 := mul_le_mul_of_nonneg_right hsqrtC_ge_Kp (by positivity : (0 : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d)
    rw [hsplit] at h1
    nlinarith only [h1, hKp4, hpow_ge]
  obtain ⟨H₀, hH₀_def⟩ : ∃ x : ℕ, x = ⌈150000000 * (n : ℝ) * L_n ^ 2 * W / K_p⌉₊ := ⟨_, rfl⟩
  have hH₀_ge_sharp : 150000000 * (n : ℝ) * L_n ^ 2 * W / K_p ≤ (H₀ : ℝ) := by rw [hH₀_def]; exact Nat.le_ceil _
  have hH₀_ge_n : 1000000 * (n : ℝ) ≤ (H₀ : ℝ) := by
    have hLn2 : (1 : ℝ) ≤ L_n ^ 2 := by nlinarith only [hLn_ge1]
    have h1 : 1000000 * (n : ℝ) * K_p ≤ 150000000 * (n : ℝ) * L_n ^ 2 * W := by
      have h2 : 1000000 * (n : ℝ) * (105 * W) ≤ 150000000 * (n : ℝ) * L_n ^ 2 * W := by
        have hnn : 0 ≤ (n : ℝ) * W := by positivity
        nlinarith only [hLn2, hnn]
      have h3 := mul_le_mul_of_nonneg_left hke_logp_le (by positivity : (0 : ℝ) ≤ 1000000 * (n : ℝ))
      linarith only [h2, h3]
    have hdiv : 1000000 * (n : ℝ) ≤ 150000000 * (n : ℝ) * L_n ^ 2 * W / K_p := (le_div_iff₀ hKp_pos).mpr h1
    linarith only [hdiv, hH₀_ge_sharp]
  have hH₀_le_sharp : (H₀ : ℝ) ≤ 150001000 * (n : ℝ) * L_n ^ 2 * W / K_p := by
    have hlt : (H₀ : ℝ) < 150000000 * (n : ℝ) * L_n ^ 2 * W / K_p + 1 := by rw [hH₀_def]; exact Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1000 * (n : ℝ) * L_n ^ 2 * W / K_p := by
      rw [le_div_iff₀ hKp_pos]
      have hLn2 : (1 : ℝ) ≤ L_n ^ 2 := by nlinarith only [hLn_ge1]
      have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : 105 * W ≤ 1000 * (n : ℝ) * L_n ^ 2 * W := by
        have h2a : (105 : ℝ) ≤ 1000 * (n : ℝ) * L_n ^ 2 := by nlinarith only [hLn2, hn2_r]
        nlinarith only [h2a, hW_ge4]
      linarith only [hke_logp_le, h2]
    have hadd : 150000000 * (n : ℝ) * L_n ^ 2 * W / K_p + 1000 * (n : ℝ) * L_n ^ 2 * W / K_p =
        150001000 * (n : ℝ) * L_n ^ 2 * W / K_p := by ring
    linarith only [hlt, h1, hadd]
  have hH₀_le : (H₀ : ℝ) ≤ 1500010 * L_n ^ 2 * W := by
    have h1 : 150001000 * (n : ℝ) * L_n ^ 2 * W / K_p ≤ 1500010 * L_n ^ 2 * W := by
      rw [div_le_iff₀ hKp_pos]
      have hmul := mul_le_mul_of_nonneg_left hke_logp_ge (by positivity : (0 : ℝ) ≤ 1500010 * L_n ^ 2 * W)
      linarith only [hmul]
    linarith only [hH₀_le_sharp, h1]
  have hH₀_ge16 : 16 ≤ H₀ := by
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast (by linarith only [hH₀_ge_n, hn2_r] : (16 : ℝ) ≤ (H₀ : ℝ))
  obtain ⟨U, hU_def⟩ : ∃ x : ℝ, x = 4 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d + 4 := ⟨_, rfl⟩
  have hU_ge4 : 4 ≤ U := by
    rw [hU_def]
    have h0 : 0 ≤ 4 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by positivity
    linarith only [h0]
  have hU_pos : 0 < U := by linarith only [hU_ge4]
  have hU_le_5 : U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by
    have hH16 : (16 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀_ge16
    have hb : 4 ≤ Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := by
      have h1 : 4096 * 16 ≤ (Real.sqrt (C_star : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) * (H₀ : ℝ) :=
        mul_le_mul hCα_ge hH16 (by positivity) (by positivity)
      linarith only [h1]
    rw [hU_def]; linarith only [hb]
  have hbase_le : 16 * α_ratio / (r_star : ℝ) ≤ (2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ)) := by
    have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
    rw [div_le_iff₀ hr_pos]
    have hnum : 16 * (102400 : ℝ) ≤ (2 : ℝ) ^ 21 := by norm_num
    have h1 := mul_le_mul_of_nonneg_left hα_le (by norm_num : (0 : ℝ) ≤ 16)
    have h2 : 16 * (102400 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2)) ≤ (2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * (n : ℝ) := by
      nlinarith only [hnum, show 0 ≤ (n : ℝ) * L_n ^ ((3 : ℝ) / 2) by positivity]
    have h3 : (2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ)) * (r_star : ℝ) =
        (2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * (n : ℝ) := by field_simp [hr_pos.ne']
    linarith only [h1, h2, h3]
  have hbase_le_sharp : 16 * α_ratio / (r_star : ℝ) ≤
      ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * ((2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ))) := by
    have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
    rw [div_le_iff₀ hr_pos]
    have hnum : 16 * (10240000 : ℝ) ≤ (2 : ℝ) ^ 7 * (2 : ℝ) ^ 21 := by norm_num
    have h1 := mul_le_mul_of_nonneg_left hα_le_logp (by norm_num : (0 : ℝ) ≤ 16)
    have h2 : 16 * (10240000 * (n : ℝ) ^ 2 * L_n ^ ((3 : ℝ) / 2) / Real.log (p : ℝ)) ≤
        ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * ((2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ))) * (r_star : ℝ) := by
      have hrew : ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * ((2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ))) * (r_star : ℝ) =
          ((2 : ℝ) ^ 7 * (2 : ℝ) ^ 21) * ((n : ℝ) ^ 2 * L_n ^ ((3 : ℝ) / 2) / Real.log (p : ℝ)) := by
        field_simp [hr_pos.ne', hlogp_pos.ne']
      rw [hrew]
      have hnn : 0 ≤ (n : ℝ) ^ 2 * L_n ^ ((3 : ℝ) / 2) / Real.log (p : ℝ) := by positivity
      have hL : 16 * (10240000 * (n : ℝ) ^ 2 * L_n ^ ((3 : ℝ) / 2) / Real.log (p : ℝ)) =
          (16 * (10240000 : ℝ)) * ((n : ℝ) ^ 2 * L_n ^ ((3 : ℝ) / 2) / Real.log (p : ℝ)) := by ring
      have := mul_le_mul_of_nonneg_right hnum hnn
      linarith only [this, hL]
    linarith only [h1, h2]
  have hpow_base_le : ((2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ))) ^ d ≤
      (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
    rw [mul_pow, mul_pow]
    have h21 : ((2 : ℝ) ^ 21) ^ d ≤ (2 : ℝ) ^ (21 * n) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hLn_d : (L_n ^ ((3 : ℝ) / 2)) ^ d ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
      rw [← Real.rpow_natCast (L_n ^ ((3 : ℝ) / 2)) d, ← Real.rpow_mul hLn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hLn_ge1 (by
        have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
        linarith only [hdn_r])
    have hnr_d : ((n : ℝ) / (r_star : ℝ)) ^ d ≤ (2 : ℝ) ^ n := by
      have hnr1 : (1 : ℝ) ≤ (n : ℝ) / (r_star : ℝ) :=
        (one_le_div (by exact_mod_cast (by omega : 0 < r_star))).mpr (by exact_mod_cast hrn)
      exact le_trans (pow_le_pow_right₀ hnr1 (by omega)) (n_div_d_pow_d_le_two_pow_n (by omega) hrn)
    calc ((2 : ℝ) ^ 21) ^ d * (L_n ^ ((3 : ℝ) / 2)) ^ d * ((n : ℝ) / (r_star : ℝ)) ^ d
        ≤ (2 : ℝ) ^ (21 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * (2 : ℝ) ^ n := by gcongr
      _ = (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by rw [mul_right_comm, ← pow_add]; congr 2; omega
  have hU_le_all : U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
    have hpow_le : (16 * α_ratio / (r_star : ℝ)) ^ d ≤ (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) :=
      le_trans (pow_le_pow_left₀ (by positivity) hbase_le d) hpow_base_le
    calc U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := hU_le_5
      _ ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * ((2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := by ring
  have hU_le_sharp : U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) *
      ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * (2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
    have hpow_sharp : (16 * α_ratio / (r_star : ℝ)) ^ d ≤
        ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * ((2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_eq, pow_add, pow_one, mul_comm]
      have h1 := mul_le_mul hbase_le_sharp (pow_le_pow_left₀ (by positivity) hbase_le (d - 1)) (by positivity) (by positivity)
      have hcomb : ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * ((2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ))) *
            ((2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ))) ^ (d - 1) =
          ((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * (((2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ))) ^ d) := by
        set B_base : ℝ := (2 : ℝ) ^ 21 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ))
        have hpow_d : B_base * B_base ^ (d - 1) = B_base ^ d := by
          conv_rhs => rw [hd_eq, pow_add, pow_one, mul_comm]
        rw [mul_assoc, hpow_d]
      rw [hcomb] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hpow_base_le (by positivity))
    calc U ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := hU_le_5
      _ ≤ 5 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) *
          (((2 : ℝ) ^ 7 * (n : ℝ) / Real.log (p : ℝ)) * ((2 : ℝ) ^ (22 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow_sharp (by positivity)
      _ = _ := by ring
  have hαU_ge : 100000 * (R_tot : ℝ) * (H₀ : ℝ) ≤ α_ratio * U := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
    have hU4 : 4 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d ≤ U := by rw [hU_def]; linarith only []
    have hsplit : α_ratio * ((K_p / (4 * (n : ℝ))) ^ r_star * (16 * α_ratio / (r_star : ℝ)) ^ d) =
        (K_p * α_ratio / (4 * (n : ℝ))) * (4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ))) ^ d := by
      have hpow_r : (K_p / (4 * (n : ℝ))) ^ r_star = (K_p / (4 * (n : ℝ))) ^ d * (K_p / (4 * (n : ℝ))) := by
        rw [← hdr, pow_add, pow_one]
      rw [hpow_r]
      calc α_ratio * ((K_p / (4 * (n : ℝ))) ^ d * (K_p / (4 * (n : ℝ))) * (16 * α_ratio / (r_star : ℝ)) ^ d)
          = (K_p * α_ratio / (4 * (n : ℝ))) * ((K_p / (4 * (n : ℝ))) * (16 * α_ratio / (r_star : ℝ))) ^ d := by rw [mul_pow]; ring
        _ = _ := by congr 2; field_simp [hn_pos.ne', hr_pos.ne']; ring
    have hbase_ge : (102400 : ℝ) ≤ 4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ)) := by
      have hrew : 4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ)) = 16 * (K_p * α_ratio / (4 * (n : ℝ))) / (r_star : ℝ) := by
        field_simp [hn_pos.ne', hr_pos.ne']; ring
      rw [hrew, le_div_iff₀ hr_pos]
      have hrR : (r_star : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast (le_trans hrn hRtot_ge_n)
      linarith only [hKp_α_ge_Rtot, hrR]
    have hpow_ge : (102400 : ℝ) ≤ (4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ))) ^ d := by
      calc (102400 : ℝ) = (102400 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (102400 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd1
        _ ≤ (4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ))) ^ d := pow_le_pow_left₀ (by norm_num) hbase_ge d
    have h1 : 4 * (H₀ : ℝ) * (α_ratio * ((K_p / (4 * (n : ℝ))) ^ r_star * (16 * α_ratio / (r_star : ℝ)) ^ d)) ≤ α_ratio * U := by
      have hA := mul_le_mul_of_nonneg_left hU4 hα_pos.le
      have hB := mul_le_mul_of_nonneg_right hsqrtC_ge_Kp (by positivity : (0 : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d)
      have hC := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 4 * (H₀ : ℝ) * α_ratio)
      linarith only [hA, hC]
    rw [hsplit] at h1
    have h2 : 6400 * (R_tot : ℝ) * 102400 ≤ (K_p * α_ratio / (4 * (n : ℝ))) * (4 * K_p * α_ratio / ((n : ℝ) * (r_star : ℝ))) ^ d :=
      mul_le_mul hKp_α_ge_Rtot hpow_ge (by positivity) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (H₀ : ℝ))
    have hRH_nn : 0 ≤ (R_tot : ℝ) * (H₀ : ℝ) := by positivity
    linarith only [h1, h3, hRH_nn]
  obtain ⟨T₀, hT₀_def⟩ : ∃ x : ℕ, x = ⌈α_ratio * U⌉₊ := ⟨_, rfl⟩
  have hT₀_ge : α_ratio * U ≤ (T₀ : ℝ) := by rw [hT₀_def]; exact Nat.le_ceil _
  have hT₀_le : (T₀ : ℝ) ≤ α_ratio * U + 1 := by rw [hT₀_def]; exact le_of_lt (Nat.ceil_lt_add_one (mul_nonneg hα_pos.le hU_pos.le))
  have hT₀_100 : 100 * R_tot ≤ T₀ := by
    have hH1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ H₀)
    have h1 : 100 * (R_tot : ℝ) ≤ (T₀ : ℝ) := by nlinarith only [hαU_ge, hT₀_ge, hH1, hRtot_pos_r]
    exact_mod_cast h1
  have hT₀_big : 4 * R_tot ≤ T₀ := by omega
  let Δ : ℕ := T₀ / (2 * R_tot)
  have hΔ_ge1 : 1 ≤ Δ := Nat.div_pos (by omega) (by omega)
  have hRΔ_le : 2 * (R_tot * Δ) ≤ T₀ := by
    have h1 : 2 * R_tot * Δ ≤ T₀ := Nat.mul_div_le T₀ (2 * R_tot)
    have h2 : 2 * (R_tot * Δ) = 2 * R_tot * Δ := by ring
    omega
  have hΔ_ge_real : (T₀ : ℝ) / (4 * (R_tot : ℝ)) ≤ (Δ : ℝ) := by
    have h1 : T₀ < 2 * R_tot * (Δ + 1) := by
      have := Nat.lt_mul_div_succ T₀ (by omega : 0 < 2 * R_tot); dsimp only [Δ]; linarith only [this]
    have h2 : 2 * R_tot * (Δ + 1) ≤ 4 * R_tot * Δ := by
      have hmul := Nat.mul_le_mul_left (2 * R_tot) (by omega : Δ + 1 ≤ 2 * Δ)
      have heq : 2 * R_tot * (2 * Δ) = 4 * R_tot * Δ := by ring
      omega
    have h3r : (T₀ : ℝ) ≤ 4 * (R_tot : ℝ) * (Δ : ℝ) := by exact_mod_cast (by omega : T₀ ≤ 4 * R_tot * Δ)
    rw [div_le_iff₀ (mul_pos (by norm_num) hRtot_pos_r)]; linarith only [h3r]
  have hΔ_le_sharp : (Δ : ℝ) ≤ 51200 * (n : ℝ) * Real.sqrt L_n * U / K_p := by
    have h1r : 2 * (R_tot : ℝ) * (Δ : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (Nat.mul_div_le T₀ (2 * R_tot))
    have h1_le_αU : (1 : ℝ) ≤ α_ratio * U := by
      have hR1 : (1 : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast (by omega : 1 ≤ R_tot)
      have hH1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ H₀)
      nlinarith only [hαU_ge, hR1, hH1]
    have hT2 : (T₀ : ℝ) ≤ 2 * α_ratio * U := by linarith only [hT₀_le, h1_le_αU]
    have hΔ_α : (Δ : ℝ) ≤ α_ratio * U / (R_tot : ℝ) := by
      rw [le_div_iff₀ hRtot_pos_r]; linarith only [h1r, hT2]
    have hα_div : α_ratio * U / (R_tot : ℝ) = 25600 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / K_p := by
      dsimp only [α_ratio]; field_simp [hRtot_pos_r.ne', hKp_pos.ne']
    rw [hα_div] at hΔ_α
    have hnum := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt4n (by positivity : (0 : ℝ) ≤ 25600 * (n : ℝ))) hU_pos.le
    have hdiv := div_le_div_of_nonneg_right hnum hKp_pos.le
    have hrew : 25600 * (n : ℝ) * (2 * Real.sqrt L_n) * U / K_p = 51200 * (n : ℝ) * Real.sqrt L_n * U / K_p := by ring
    linarith only [hΔ_α, hdiv, hrew]
  let H₁ : ℕ := 2 ^ R_final * H₀
  let T₁ : ℕ := T₀ - R_tot * Δ
  let S_log : ℕ := 2 * (V + congDepth n p + k_eff * H₁ * Δ + H₁ * Δ + 10)
  -- Step 2: Obtain lattice ball `S` and shrink to `S₀` of exact size `2 * E₀`!
  obtain ⟨S, hS_span_sum, hS_ball_nat, hS_coord, hS_card⟩ :=
    card_lattice_in_clipped_ball_ge (by omega : 1 ≤ r_star) (by omega : 1 ≤ n) hw hsub.2.2.1 hU_pos
  have hS_span : ∀ lam ∈ S, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star := fun lam hlam => by
    obtain ⟨c, hc⟩ := hS_span_sum lam hlam
    exact ⟨c, by rw [hc]; ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]⟩
  have hS_ball : ∀ lam ∈ S, ∑ i : Fin n, ((w i : ℝ) * (lam i : ℝ)) ^ 2 ≤
      (4 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := fun lam hlam => by
    simpa [Nat.cast_add, Nat.cast_one] using hS_ball_nat lam hlam
  rw [← hC_eq] at hS_card
  let E₀ : ℕ := H₀ * (simplexFinset d T₀).card
  have hE₀_pos : 1 ≤ E₀ := Nat.mul_pos (by omega) (Finset.card_pos.mpr ⟨0, mem_simplexFinset.mpr (by simp)⟩)
  have h2E₀_le_S : 2 * E₀ ≤ S.card := by
    have h2E₀_r : ((2 * E₀ : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      have hsimp : ((simplexFinset d T₀).card : ℝ) ≤ (8 * ((T₀ : ℝ) + (d : ℝ)) / (r_star : ℝ)) ^ d := by
        rw [card_simplexFinset]
        have h1 : (T₀ + d).choose d * d.factorial ≤ (T₀ + d) ^ d := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow (T₀ + d) d
        have hfact_r : ((d : ℝ) / 4) ^ d ≤ (d.factorial : ℝ) := by
          have hexp := Real.pow_div_factorial_le_exp (d : ℝ) (Nat.cast_nonneg d) d
          have he4 : Real.exp (d : ℝ) ≤ (4 : ℝ) ^ d := by
            rw [show (d : ℝ) = (d : ℕ) * (1 : ℝ) by ring, Real.exp_natCast_mul]
            exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) d
          have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
          rw [div_le_iff₀ hfac_pos] at hexp
          rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ d)]
          have hmul := mul_le_mul_of_nonneg_right he4 hfac_pos.le
          linarith only [hexp, hmul]
        have hTd_pow : (((T₀ + d).choose d : ℕ) : ℝ) ≤ ((T₀ : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos d)]
          have h1r : (((T₀ + d).choose d : ℕ) : ℝ) * (d.factorial : ℝ) ≤ (((T₀ + d : ℕ) : ℝ)) ^ d := by exact_mod_cast h1
          simpa [Nat.cast_add] using h1r
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hstep1 : ((T₀ : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) ≤ (4 * ((T₀ : ℝ) + (d : ℝ)) / (d : ℝ)) ^ d := by
          rw [div_pow, mul_pow, show (4 : ℝ) ^ d * ((T₀ : ℝ) + (d : ℝ)) ^ d / (d : ℝ) ^ d =
              ((T₀ : ℝ) + (d : ℝ)) ^ d / ((d : ℝ) / 4) ^ d by rw [div_pow]; field_simp [hd_pos.ne']]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfact_r
        have hr_le_2d : (r_star : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : r_star ≤ 2 * d)
        have hstep2 : 4 * ((T₀ : ℝ) + (d : ℝ)) / (d : ℝ) ≤ 8 * ((T₀ : ℝ) + (d : ℝ)) / (r_star : ℝ) := by
          rw [div_le_div_iff₀ hd_pos (by exact_mod_cast (by omega : 0 < r_star))]
          nlinarith only [hr_le_2d, show 0 ≤ (T₀ : ℝ) + (d : ℝ) by positivity]
        exact le_trans hTd_pow (le_trans hstep1 (pow_le_pow_left₀ (by positivity) hstep2 d))
      have hTd : (T₀ : ℝ) + (d : ℝ) ≤ 2 * α_ratio * U := by
        have hαU : (d : ℝ) + 1 ≤ α_ratio * U := by
          have hdR : (d : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast (by omega : d ≤ R_tot)
          have hH1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ H₀)
          have hR1 : (1 : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast (by omega : 1 ≤ R_tot)
          nlinarith only [hdR, hR1, hH1, hαU_ge]
        linarith only [hT₀_le, hαU]
      have hsimp2 : ((simplexFinset d T₀).card : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d := by
        calc ((simplexFinset d T₀).card : ℝ) ≤ (8 * ((T₀ : ℝ) + (d : ℝ)) / (r_star : ℝ)) ^ d := hsimp
          _ ≤ (16 * α_ratio * U / (r_star : ℝ)) ^ d :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith only [hTd]) (Nat.cast_nonneg r_star)) d
          _ = ((16 * α_ratio / (r_star : ℝ)) * U) ^ d := by congr 1; ring
          _ = (16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d := mul_pow _ _ d
      have hU_mul : 2 * (H₀ : ℝ) * ((16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d) ≤ U ^ r_star / Real.sqrt (C_star : ℝ) := by
        rw [le_div_iff₀ hsqrtC_pos]; conv_rhs => rw [← hdr, pow_succ]
        have hU_ge_4term : 4 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d ≤ U := by rw [hU_def]; linarith only []
        have h1 := mul_le_mul_of_nonneg_left hU_ge_4term (pow_nonneg hU_pos.le d)
        have hnn : 0 ≤ U ^ d * (2 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) := by positivity
        linarith only [h1, hnn,
          show 2 * (H₀ : ℝ) * ((16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d) * Real.sqrt (C_star : ℝ) =
            U ^ d * (2 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) by ring,
          show U ^ d * (4 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) =
            2 * (U ^ d * (2 * Real.sqrt (C_star : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d)) by ring]
      calc ((2 * E₀ : ℕ) : ℝ) = 2 * (H₀ : ℝ) * ((simplexFinset d T₀).card : ℝ) := by dsimp only [E₀]; push_cast; ring
        _ ≤ 2 * (H₀ : ℝ) * ((16 * α_ratio / (r_star : ℝ)) ^ d * U ^ d) := mul_le_mul_of_nonneg_left hsimp2 (by positivity)
        _ ≤ U ^ r_star / Real.sqrt (C_star : ℝ) := hU_mul
        _ ≤ (S.card : ℝ) := hS_card
    exact_mod_cast h2E₀_r
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq h2E₀_le_S
  have hS₀_pos : 1 ≤ S₀.card := by rw [hS₀_card]; omega
  -- Step 3: Extract `g₀, etaLat, tildeAlpha, β` on the FULL `ℚ`-rowspan of `A_star` via `exists_primitive_minor_coords_linear`!
  have hS_log8 : 8 ≤ S_log := by dsimp only [S_log]; omega
  have hS_log_k : 2 * (congDepth n p + 2) ≤ S_log := by dsimp only [S_log]; omega
  have hV_lin_raw := unified_linear_form_valGe hS_log8 hq_p hdvd
  rw [show min ((V : ℤ) - 2) ((S_log / 2 : ℕ) : ℤ) = (V : ℤ) - 2 by dsimp only [S_log]; omega] at hV_lin_raw
  have hb_span_explicit : ∃ c : Fin r_star → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ) := by
    obtain ⟨c, hc⟩ := hsub.2.2.2.2
    refine ⟨fun u => (c u : ℚ), fun i => ?_⟩
    have hi := congrArg (Int.cast : ℤ → ℚ) (congrFun hc i)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hV_lin : ValGe p ((V : ℤ) - 2) (∑ i : Fin n, (b i : ℚ) * congLog p S_log (q i)) := by
    have hrew : ∑ i : Fin n, (((b i).toNat : ℤ) - ((-b i).toNat : ℤ) : ℤ) * congLog p S_log (q i) =
        ∑ i : Fin n, (b i : ℚ) * congLog p S_log (q i) :=
      Finset.sum_congr rfl fun i _ => by
        have hbi : ((b i).toNat : ℤ) - ((-b i).toNat : ℤ) = b i := by omega
        rw [hbi]
    simpa only [← hrew] using hV_lin_raw
  obtain ⟨g₀, etaLat, tildeAlpha, β, hg₀_pos, hg₀_le_B, heta_add, heta_smul,
      htilde_lin, htilde_diff_qspan, heta_bd, hcomplex_decomp⟩ :=
    exists_primitive_minor_coords_linear hr2 hrn hB1 hS_log8 hS_log_k hw hq_p hcop
      hsub.2.2.1 hsub.2.2.2.1 hb_ne hb_B hb_span_explicit hV_lin
  -- Step 4: Verify `k_eff * H₁ * Δ + v_p(g₀) + 2 < V` via `sharp_c_exp_padic_V_big`!
  have hvp_g₀_le : (multiplicity p g₀ : ℝ) * Real.log (p : ℝ) ≤ W := by
    have hle_r : (p : ℝ) ^ multiplicity p g₀ ≤ (B : ℝ) := by
      exact_mod_cast le_trans (Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p g₀)) hg₀_le_B
    have hlog := Real.log_le_log (pow_pos hp_pos _) hle_r; rw [Real.log_pow] at hlog; linarith only [hlog, hlogB_le_W]
  have hV_big : k_eff * H₁ * Δ + multiplicity p g₀ + 2 < V :=
    sharp_c_exp_padic_V_big hn hp hLn_ge1 hLn_le_n1 hΩ_pos hW_ge4 rfl
      hlogp_le_Kp hvp_g₀_le hlogp_le_W hsqrtC_le hH₀_le_sharp h2R_le hU_le_sharp hΔ_le_sharp hV_not
  have hV_eff_ge_H₁ : ((k_eff * H₁ * Δ : ℕ) : ℤ) ≤ (V : ℤ) - 2 - (multiplicity p g₀ : ℤ) := by omega
  -- Step 5: Siegel linear system on `S₀` and scalar bounds `harch_lin`, `harch_const`!
  let L_max : Fin n → ℕ := fun i => ⌊16 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ)⌋₊
  have hL_max_S₀ : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ L_max i := fun lam hlam i => by
    have hcoord := hS_coord lam (hS₀_sub hlam) i
    have hwi_pos : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    have habs : ((lam i).natAbs : ℝ) ≤ 16 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ) := by
      rw [le_div_iff₀ hwi_pos, mul_comm, show ((lam i).natAbs : ℝ) = |(lam i : ℝ)| by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      exact hcoord
    exact Nat.le_floor habs
  let W_shift : ℝ := ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
  have hW_shift_le : W_shift ≤ 16 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
    dsimp only [W_shift]
    calc ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
        ≤ ∑ _i : Fin n, (16 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hwi_pos : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
          have := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity) : (L_max i : ℝ) ≤ _) hwi_pos.le
          rwa [mul_div_cancel₀ _ hwi_pos.ne'] at this
      _ = 16 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨R_int, hR_int_def⟩ : ∃ x : ℕ, x = ⌈4 * Real.sqrt ((r_star : ℝ) + 1) * U⌉₊ := ⟨_, rfl⟩
  have hR_int_ge : 4 * Real.sqrt ((r_star : ℝ) + 1) * U ≤ (R_int : ℝ) := by rw [hR_int_def]; exact Nat.le_ceil _
  have hR_int_pos : 1 ≤ R_int := by
    have hsq : (1 : ℝ) ≤ Real.sqrt ((r_star : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt ((r_star : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) r_star])
    exact_mod_cast (by nlinarith only [hsq, hU_ge4, hR_int_ge] : (1 : ℝ) ≤ (R_int : ℝ))
  have hS₀_Rint : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ R_int := fun lam hlam i => by
    have hterm : ((w i : ℝ) * (lam i : ℝ)) ^ 2 ≤ (4 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun k : Fin n => ((w k : ℝ) * (lam k : ℝ)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) (hS_ball lam (hS₀_sub hlam))
    have habs : (w i : ℝ) * |(lam i : ℝ)| ≤ 4 * Real.sqrt ((r_star : ℝ) + 1) * U := by
      have := Real.sqrt_le_sqrt hterm
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity), abs_mul, abs_of_nonneg (Nat.cast_nonneg (w i))] at this
      exact this
    have hwi1 : (1 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw i
    have hlam_r : ((lam i).natAbs : ℝ) ≤ (R_int : ℝ) := by
      rw [show ((lam i).natAbs : ℝ) = |(lam i : ℝ)| by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hwi1) (le_trans habs hR_int_ge)
    exact_mod_cast hlam_r
  let E_max : ℕ := 2 * B * R_int
  have hE_max_pos : 1 ≤ E_max := Nat.mul_pos (by omega) hR_int_pos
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
    (∏ j : Fin d, (etaLat lam j) ^ (τ j)) * (∏ i : Fin n, (q i : ℤ) ^ (s * ((L_max i : ℤ) + lam i).toNat))
  obtain ⟨M_bd, hM_bd_def⟩ : ∃ x : ℕ, x = ⌈(E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)⌉₊ := ⟨_, rfl⟩
  have hM_bd_ge : (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) ≤ (M_bd : ℝ) := by rw [hM_bd_def]; exact Nat.le_ceil _
  have hM_bd_pos : 1 ≤ M_bd := by
    have ha : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ := one_le_pow₀ (by exact_mod_cast hE_max_pos)
    have hb : (1 : ℝ) ≤ Real.exp (2 * (H₀ : ℝ) * W_shift) := Real.one_le_exp (by
      have hWnn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hWnn)
    exact_mod_cast (by nlinarith only [ha, hb, hM_bd_ge] : (1 : ℝ) ≤ (M_bd : ℝ))
  have hM_mat_le : ∀ row col, |M_mat row col| ≤ (M_bd : ℤ) := fun row col => by
    have hreal : |(M_mat row col : ℝ)| ≤ (M_bd : ℝ) := by
      dsimp only [M_mat]; set s := (e_row row).1.val; set τ := (e_row row).2.val; set lam := (e_col col).val
      have hlam : lam ∈ S₀ := (e_col col).property; push_cast; rw [abs_mul]
      have h1 : |∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)| ≤ (E_max : ℝ) ^ T₀ := by
        rw [Finset.abs_prod]
        calc ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)|
            ≤ ∏ j : Fin d, (E_max : ℝ) ^ (τ j) := by
              gcongr with j _; rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hE_max_bd lam hlam j) _
          _ = (E_max : ℝ) ^ (∑ j : Fin d, τ j) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ (E_max : ℝ) ^ T₀ := pow_le_pow_right₀ (by exact_mod_cast hE_max_pos) (mem_simplexFinset.mp (e_row row).2.property)
      have h2 : |∏ i : Fin n, (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)| ≤ Real.exp (2 * (H₀ : ℝ) * W_shift) := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
        dsimp only [W_shift]; rw [Finset.mul_sum, Real.exp_sum]
        gcongr with i _
        have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
        have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith only [hqi1]
        have hli : (lam i).natAbs ≤ L_max i := hL_max_S₀ lam hlam i
        have hexp_le : s * ((L_max i : ℤ) + lam i).toNat ≤ 2 * H₀ * L_max i := by
          have hto : ((L_max i : ℤ) + lam i).toNat ≤ 2 * L_max i := Int.toNat_le.mpr (by
            have h1 := le_abs_self (lam i); rw [Int.abs_eq_natAbs] at h1; push_cast; omega)
          have := Nat.mul_le_mul (le_of_lt (e_row row).1.isLt) hto; linarith only [this]
        calc (q i : ℝ) ^ (s * ((L_max i : ℤ) + lam i).toNat)
            ≤ (q i : ℝ) ^ (2 * H₀ * L_max i) := pow_le_pow_right₀ hqi1 hexp_le
          _ = Real.exp (((2 * H₀ * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
          _ ≤ Real.exp (2 * (H₀ : ℝ) * ((w i : ℝ) * (L_max i : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_; push_cast
              have := mul_le_mul_of_nonneg_left (hw_log i) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg H₀)) (Nat.cast_nonneg (L_max i)))
              linarith only [this]
      exact le_trans (mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hM_bd_ge
    exact Int.cast_le (R := ℝ).mp (by simpa only [Int.cast_abs, Int.cast_natCast] using hreal)
  obtain ⟨p_sol, hp_nz, hp_bd, hp_zero⟩ := siegel_lemma_int M_mat hE₀_pos le_rfl hM_bd_pos hM_mat_le
  let c_sol : (Fin n → ℤ) → ℤ := fun m => if hm : m ∈ S₀ then p_sol (e_col.symm ⟨m, hm⟩) else 0
  let C_coef : ℕ := 2 * (2 * E₀) * M_bd
  have hC_coef_pos : 1 ≤ C_coef := Nat.mul_pos (by omega) hM_bd_pos
  have hc_sol_nz : ∃ lam ∈ S₀, c_sol lam ≠ 0 := by
    obtain ⟨col, hcol⟩ := hp_nz
    refine ⟨(e_col col).val, (e_col col).property, ?_⟩
    simp only [c_sol, dif_pos (e_col col).property, Subtype.coe_eta, Equiv.symm_apply_apply]; exact hcol
  have hC_coef_bd : ∀ lam ∈ S₀, |c_sol lam| ≤ (C_coef : ℤ) := fun lam hlam => by
    simp only [c_sol, dif_pos hlam]; exact hp_bd _
  have hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLat S₀ c_sol etaLat q τ s = 0 := by
    intro s hs τ hτ
    have hQ_ne : (Qshift q L_max s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by have := hq2 i; omega))
    have hmul0 : (Qshift q L_max s : ℚ) * PhiLat S₀ c_sol etaLat q τ s = 0 := by
      have hI_eq : (Qshift q L_max s : ℚ) * PhiLat S₀ c_sol etaLat q τ s =
          ((∑ lam ∈ S₀, c_sol lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
            (∏ i : Fin n, (q i : ℤ) ^ (s * ((L_max i : ℤ) + lam i).toNat)) : ℤ) : ℚ) := by
        dsimp only [Qshift, PhiLat]; rw [Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun lam hlam => ?_
        have hq_ne : ∀ i : Fin n, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
        have hprod_eq : (∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) * (∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) =
            ∏ i : Fin n, (q i : ℚ) ^ (s * ((L_max i : ℤ) + lam i).toNat) := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => ?_
          have hli : (lam i).natAbs ≤ L_max i := hL_max_S₀ lam hlam i
          have htoNat : (((L_max i : ℤ) + lam i).toNat : ℤ) = (L_max i : ℤ) + lam i := Int.toNat_of_nonneg (by omega)
          rw [← zpow_natCast (q i : ℚ) (s * L_max i), ← zpow_add₀ (hq_ne i),
              show ((s * L_max i : ℕ) : ℤ) + (s : ℤ) * lam i = ((s * ((L_max i : ℤ) + lam i).toNat : ℕ) : ℤ) by
                rw [Nat.cast_mul, Nat.cast_mul, htoNat]; ring, zpow_natCast]
        calc (∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) * ((c_sol lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ τ j) *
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
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, dif_pos x.property]; ring
      · exact Fintype.sum_equiv e_col.symm _ _ fun _ => rfl
    exact (mul_eq_zero.mp hmul0).resolve_left hQ_ne
  -- Step 5B: Verify `harch_lin` and `harch_const`!
  have hΔ_ge2 : 6400 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / K_p ≤ (Δ : ℝ) := by
    calc 6400 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / K_p
        = (α_ratio * U) / (4 * (R_tot : ℝ)) := by dsimp only [α_ratio]; field_simp [hRtot_pos_r.ne', hKp_pos.ne']; ring
      _ ≤ (T₀ : ℝ) / (4 * (R_tot : ℝ)) := div_le_div_of_nonneg_right hT₀_ge (by positivity)
      _ ≤ (Δ : ℝ) := hΔ_ge_real
  have harch_lin : 8 * W_shift < (k_eff * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
    have h1 : 8 * W_shift ≤ 128 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by linarith only [hW_shift_le]
    have h2 : 200 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤ (k_eff * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
      have hmul := mul_le_mul_of_nonneg_left hΔ_ge2 hKp_pos.le
      have hL : K_p * (6400 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / K_p) =
          6400 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by field_simp [hKp_pos.ne']
      have hR : K_p * (Δ : ℝ) = (k_eff * Δ : ℝ) * Real.log (p : ℝ) := by dsimp only [K_p]; push_cast; ring
      rw [hL, hR] at hmul; linarith only [hmul]
    have hpos : 0 < (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by positivity
    linarith only [h1, h2, hpos]
  have hlogH₀ : Real.log (H₀ : ℝ) ≤ 25 * W * L_n := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < H₀)) hH₀_le
    rw [Real.log_mul (by positivity) hW_pos.ne', Real.log_mul (by norm_num) (pow_pos hLn_pos 2).ne', Real.log_pow] at h1
    have h15 : Real.log 1500010 ≤ 21 := by
      have := Real.log_le_log (by norm_num) (by norm_num : (1500010 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ))
      rw [Real.log_pow] at this; push_cast at this; linarith only [this, hlog2_lt1]
    have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
    have hlogW : Real.log W ≤ W := by linarith only [Real.log_le_sub_one_of_pos hW_pos]
    push_cast at h1; nlinarith only [h1, h15, hlogLn, hlogW, hW_ge4, hLn_ge1]
  have hlogU_le : Real.log U ≤ 240 * W * L_n := by
    have h1 := Real.log_le_log hU_pos hU_le_all
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by exact_mod_cast (by omega : 0 < H₀) : (0 : ℝ) < (H₀ : ℝ)).ne',
        Real.log_mul (by norm_num) hsqrtC_pos.ne', Real.log_pow, Real.log_rpow hLn_pos] at h1
    have hlog5 : Real.log 5 ≤ 3 := by
      have := Real.log_le_log (by norm_num) (by norm_num : (5 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ))
      rw [Real.log_pow] at this; push_cast at this; linarith only [this, hlog2_lt1]
    have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
    push_cast at h1; nlinarith only [h1, hlog5, hlogC_star_le, hlogH₀, hlog2_lt1, hlogLn, hn_le_W, hW_ge4, hLn_ge1]
  have hlogE_le : Real.log ((2 * E_max : ℕ) : ℝ) ≤ 255 * W * L_n := by
    have hR_le : (R_int : ℝ) ≤ 5 * Real.sqrt ((r_star : ℝ) + 1) * U := by
      have hlt : (R_int : ℝ) < 4 * Real.sqrt ((r_star : ℝ) + 1) * U + 1 := by rw [hR_int_def]; exact Nat.ceil_lt_add_one (by positivity)
      have hsq : (1 : ℝ) ≤ Real.sqrt ((r_star : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt ((r_star : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) r_star])
      nlinarith only [hlt, hsq, hU_ge4]
    have h2E_le : ((2 * E_max : ℕ) : ℝ) ≤ 20 * (B : ℝ) * Real.sqrt ((r_star : ℝ) + 1) * U := by
      dsimp only [E_max]; push_cast
      have := mul_le_mul_of_nonneg_left hR_le (by positivity : 0 ≤ 4 * (B : ℝ)); linarith only [this]
    have hB_pos_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * E_max)) h2E_le
    rw [Real.log_mul (by positivity) hU_pos.ne',
        Real.log_mul (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.log_mul (by norm_num) hB_pos_r.ne', Real.log_sqrt (by positivity)] at h1
    have hlog20 : Real.log 20 ≤ 5 := by
      have := Real.log_le_log (by norm_num) (by norm_num : (20 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ))
      rw [Real.log_pow] at this; push_cast at this; linarith only [this, hlog2_lt1]
    have hlogr1 : Real.log ((r_star : ℝ) + 1) ≤ L_n :=
      Real.log_le_log (by positivity) (by
        have hrn_r : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
        linarith only [hrn_r])
    nlinarith only [h1, hlog20, hlogB_le_W, hlogr1, hlogU_le, hW_ge4, hLn_ge1]
  have hlogS₀_le : Real.log (S₀.card : ℝ) ≤ (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) / 4 := by
    have hS₀_le_E : (S₀.card : ℝ) ≤ 2 * (H₀ : ℝ) * (2 * (T₀ : ℝ)) ^ d := by
      rw [hS₀_card]
      have h1 : ((simplexFinset d T₀).card : ℝ) ≤ (2 * (T₀ : ℝ)) ^ d := by
        rw [card_simplexFinset]
        have hdesc : (T₀ + d).choose d ≤ (T₀ + d) ^ d := by
          have h := Nat.descFactorial_le_pow (T₀ + d) d
          rw [Nat.descFactorial_eq_factorial_mul_choose] at h
          exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)) h
        exact_mod_cast le_trans hdesc (Nat.pow_le_pow_left (by omega : T₀ + d ≤ 2 * T₀) d)
      dsimp only [E₀]; push_cast; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hH0_pos_r : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
    have hT0_pos_r : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast (by omega : 0 < T₀)
    have hlog1 := Real.log_le_log (by rw [hS₀_card]; exact_mod_cast (by omega : 0 < 2 * E₀)) hS₀_le_E
    rw [Real.log_mul (mul_pos (by norm_num) hH0_pos_r).ne' (pow_pos (mul_pos (by norm_num) hT0_pos_r) d).ne',
        Real.log_mul (by norm_num) hH0_pos_r.ne', Real.log_pow] at hlog1
    have hlogE_ge : (1 : ℝ) / 2 ≤ Real.log ((2 * E_max : ℕ) : ℝ) :=
      le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2 * E_max)))
    have hlog2H₀ : Real.log 2 + Real.log (H₀ : ℝ) ≤ (H₀ : ℝ) := by
      have h2 : Real.log (H₀ : ℝ) ≤ (H₀ : ℝ) / 2 := by
        have := Real.log_le_sub_one_of_pos (div_pos hH0_pos_r (by norm_num : (0 : ℝ) < 2))
        rw [Real.log_div hH0_pos_r.ne' (by norm_num)] at this; linarith only [this, hlog2_lt1]
      have hH16 : (16 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀_ge16
      linarith only [h2, hlog2_lt1, hH16]
    have hH₀_le_T₀ : (H₀ : ℝ) ≤ (T₀ : ℝ) / 100 := by
      have hR20 : (20 : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast hRtot_ge20
      nlinarith only [hαU_ge, hT₀_ge, hR20, Nat.cast_nonneg (α := ℝ) H₀]
    have hd_log2T₀ : (d : ℝ) * Real.log (2 * (T₀ : ℝ)) ≤ (T₀ : ℝ) / 20 := by
      have hlog2T : Real.log (2 * (T₀ : ℝ)) ≤ 2 * Real.sqrt (2 * (T₀ : ℝ)) := by
        have h2T_pos : (0 : ℝ) < 2 * (T₀ : ℝ) := mul_pos (by norm_num : (0 : ℝ) < 2) hT0_pos_r
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h2T_pos)
        rw [Real.log_sqrt h2T_pos.le] at h1; linarith only [h1]
      have hT_big : 3200 * (d : ℝ) ^ 2 ≤ (T₀ : ℝ) := by
        have h1 : (d : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast (by omega : d ≤ R_tot)
        have h2 : (d : ℝ) ≤ (H₀ : ℝ) := by
          have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
          linarith only [hH₀_ge_n, hdn_r]
        have h3 : (d : ℝ) ^ 2 ≤ (R_tot : ℝ) * (H₀ : ℝ) := by nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) d]
        linarith only [h3, hαU_ge, hT₀_ge]
      have hsqrt_le : 2 * (d : ℝ) * Real.sqrt (2 * (T₀ : ℝ)) ≤ (T₀ : ℝ) / 20 := by
        have hsq : (2 * (d : ℝ) * Real.sqrt (2 * (T₀ : ℝ))) ^ 2 ≤ ((T₀ : ℝ) / 20) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith only [hT_big, Nat.cast_nonneg (α := ℝ) T₀]
        exact le_of_sq_le_sq hsq (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hlog2T (Nat.cast_nonneg d), hsqrt_le]
    nlinarith only [hlog1, hlog2H₀, hH₀_le_T₀, hd_log2T₀, hlogE_ge, Nat.cast_nonneg (α := ℝ) T₀]
  have hlogC_le : Real.log (C_coef : ℝ) ≤ Real.log 4 + Real.log (S₀.card : ℝ) +
      (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) + 2 * (H₀ : ℝ) * W_shift := by
    have hM_le : (M_bd : ℝ) ≤ 2 * ((E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)) := by
      have hlt : (M_bd : ℝ) < (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) + 1 := by
        rw [hM_bd_def]; exact Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)
      have ha : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ := one_le_pow₀ (by exact_mod_cast hE_max_pos)
      have hb : (1 : ℝ) ≤ Real.exp (2 * (H₀ : ℝ) * W_shift) := Real.one_le_exp (by
        have hWnn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hWnn)
      nlinarith only [hlt, ha, hb]
    have hC_le_r : (C_coef : ℝ) ≤ 4 * (S₀.card : ℝ) * ((E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)) := by
      have h1 : (C_coef : ℝ) = (2 * (S₀.card : ℝ)) * (M_bd : ℝ) := by
        have hnat : C_coef = 2 * S₀.card * M_bd := by dsimp only [C_coef]; rw [hS₀_card]
        rw [hnat, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [h1]; have := mul_le_mul_of_nonneg_left hM_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg S₀.card))
      linarith only [this]
    have hS₀_pos_r : (0 : ℝ) < (S₀.card : ℝ) := by exact_mod_cast hS₀_pos
    have hE_pos_r : (0 : ℝ) < (E_max : ℝ) := by exact_mod_cast hE_max_pos
    have h1 := Real.log_le_log (by exact_mod_cast hC_coef_pos) hC_le_r
    rw [Real.log_mul (mul_pos (by norm_num) hS₀_pos_r).ne' (mul_ne_zero (pow_pos hE_pos_r T₀).ne' (Real.exp_pos _).ne'),
        Real.log_mul (by norm_num) hS₀_pos_r.ne',
        Real.log_mul (pow_pos hE_pos_r T₀).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1
    have hlogE_mono : Real.log (E_max : ℝ) ≤ Real.log ((2 * E_max : ℕ) : ℝ) :=
      Real.log_le_log hE_pos_r (by push_cast; linarith only [hE_pos_r])
    linarith only [h1, mul_le_mul_of_nonneg_left hlogE_mono (Nat.cast_nonneg T₀)]
  clear hH₀_def hU_def hT₀_def hR_int_def hM_bd_def hM_bd_ge hR_int_ge hp_nz hp_bd hp_zero
  have harch_const_2n : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) +
      (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) + 2 * (n : ℝ) <
      (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
    have h2HW : 2 * (H₀ : ℝ) * W_shift < (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 64 := by
      have hH_pos : (0 : ℝ) < (H₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hH₀_ge16)
      have h1 : 2 * W_shift < (k_eff * Δ : ℝ) * Real.log (p : ℝ) / 64 := by
        have hWnn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith only [harch_lin, hWnn]
      have h2 := mul_lt_mul_of_pos_left h1 hH_pos
      push_cast; linarith only [h2]
    have hlog4_2n : Real.log 4 + 2 * (n : ℝ) ≤ (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) := by
      have hlogE_ge : (1 : ℝ) / 2 ≤ Real.log ((2 * E_max : ℕ) : ℝ) :=
        le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2 * E_max)))
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hlog2_lt1]
      have hT_ge : 4 * (n : ℝ) + 4 ≤ (T₀ : ℝ) := by
        have hnat : 4 * n + 4 ≤ T₀ := by omega
        exact_mod_cast hnat
      nlinarith only [hlogE_ge, hlog4, hT_ge]
    have hLHS : 4 * (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) ≤ 1020 * (T₀ : ℝ) * W * L_n := by
      have := mul_le_mul_of_nonneg_left hlogE_le (Nat.cast_nonneg T₀); linarith only [this]
    have hRHS : 1020 * (T₀ : ℝ) * W * L_n < (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 64 := by
      have hKH_ge : 150000000 * (n : ℝ) * L_n ^ 2 * W ≤ K_p * (H₀ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hH₀_ge_sharp hKp_pos.le
        have hL : K_p * (150000000 * (n : ℝ) * L_n ^ 2 * W / K_p) = 150000000 * (n : ℝ) * L_n ^ 2 * W := by
          field_simp [hKp_pos.ne']
        linarith only [this, hL]
      have h1 : (150000000 * (n : ℝ) * L_n ^ 2 * W) * ((T₀ : ℝ) / (4 * (R_tot : ℝ))) ≤
          K_p * (H₀ : ℝ) * (Δ : ℝ) :=
        mul_le_mul hKH_ge hΔ_ge_real (div_nonneg (Nat.cast_nonneg T₀) (by positivity)) (by positivity)
      have h2 : 64 * (1020 * (T₀ : ℝ) * W * L_n) < (150000000 * (n : ℝ) * L_n ^ 2 * W) * ((T₀ : ℝ) / (4 * (R_tot : ℝ))) := by
        rw [mul_div_assoc', lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hRtot_pos_r)]
        have h3 : 64 * (1020 * (T₀ : ℝ) * W * L_n) * (4 * (R_tot : ℝ)) ≤
            261120 * (T₀ : ℝ) * W * L_n * (200 * (n : ℝ) * L_n) := by
          have hnn : (0 : ℝ) ≤ 261120 * (T₀ : ℝ) * W * L_n :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg T₀)) hW_pos.le) hLn_pos.le
          have := mul_le_mul_of_nonneg_left hRtot_le hnn; linarith only [this]
        have hT_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos_all : 0 < (n : ℝ) * L_n ^ 2 * W * (T₀ : ℝ) :=
          mul_pos (mul_pos (mul_pos hn_pos (pow_pos hLn_pos 2)) hW_pos) hT_pos
        linarith only [h3, hpos_all]
      have heq : (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) = K_p * (H₀ : ℝ) * (Δ : ℝ) := by dsimp only [K_p]; push_cast; ring
      rw [heq]; linarith only [h1, h2]
    have hTE_nn : 0 ≤ (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg T₀) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * E_max)))
    linarith only [hlogS₀_le, hlogC_le, h2HW, hlog4_2n, hTE_nn, hLHS, hRHS]
  have hsat : ∀ v : Fin n → ℤ, v ∈ congLattice p (congDepth n p) q hcop →
      (∃ c_q : Fin r_star → ℚ, ∀ i : Fin n, (v i : ℚ) = ∑ u : Fin r_star, c_q u * (A_star u i : ℚ)) →
      ∃ c : Fin r_star → ℤ, v = c ᵥ* A_star := fun v hv hqspan => by
    have hb_span_fun : ∃ c : Fin r_star → ℚ,
        (fun i => (b i : ℚ)) = ∑ u : Fin r_star, c u • (fun i => (A_star u i : ℚ)) := by
      obtain ⟨c, hc⟩ := hb_span_explicit
      exact ⟨c, funext fun i => by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc i⟩
    exact min_cong_sublattice_rat_span_mem (by omega) hrn hw hcop hsub.2.2.1 hsub.2.2.2.1
      hb_span_fun hC_eq.symm hC1
      (fun r' A' hr_ge hrn' hAi hAm ⟨c, hc⟩ =>
        hmin_ge2 r' A' (le_trans hr2 hr_ge) hrn' hAi hAm ⟨c, fun i => by
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc i⟩)
      hv hqspan
  -- Rank-1 fallback contradiction: if `sharp_c_exp_padic_torus_contradiction` yields a rank-1
  -- sublattice `A1` with `√(weightedCovolSq w A1) ≤ √C_* / log p`, LTE contradicts `hV_not`!
  have hrank1_contra : ∀ (A1 : Matrix (Fin 1) (Fin n) ℤ),
      A1 0 ∈ congLattice p (congDepth n p) q hcop →
      A1 0 ≠ 0 →
      (∃ c_q : ℚ, ∀ i : Fin n, (b i : ℚ) = c_q * (A1 0 i : ℚ)) →
      Real.sqrt (weightedCovolSq w A1 : ℝ) ≤ Real.sqrt (C_star : ℝ) / Real.log (p : ℝ) →
      False := fun A1 hA1_mem hA1_ne hb_rat hcov_A1 => by
    have hV_bd := rank_one_rat_span_padic_val_bound hp (congDepth_pos n p) hB1 hq2 hq_cop hq_p hcop
      hb_ne hb_B hb_mem hdvd hA1_mem hA1_ne hb_rat
    have hlogmax2B : Real.log ((max 2 B : ℕ) : ℝ) ≤ 1 + W := by
      have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < max 2 B))
        (by exact_mod_cast (by omega : max 2 B ≤ 2 * B) : ((max 2 B : ℕ) : ℝ) ≤ 2 * (B : ℝ))
      rw [Real.log_mul (by norm_num) (by linarith only [hB1_r])] at h1; linarith only [h1, hlog2_lt1, hlogB_le_W]
    have hsqrtn : Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hn2]
      exact le_trans h1 (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
    have hterm1 : 2 * Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A1 : ℝ) ≤
        ((2 ^ (251 * n + 95) : ℕ) : ℝ) * L_n ^ (4 * n) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by
      have h162 : (162 : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ (152 * n) ≤ ((2 ^ (251 * n + 95) : ℕ) : ℝ) := by
        have hnat : 162 * 2 ^ n * 2 ^ (152 * n) ≤ 2 ^ (251 * n + 95) := by
          calc 162 * 2 ^ n * 2 ^ (152 * n) ≤ 2 ^ 8 * 2 ^ n * 2 ^ (152 * n) := by gcongr; norm_num
            _ = 2 ^ (153 * n + 8) := by rw [← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ (251 * n + 95) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hcast : ((162 * 2 ^ n * 2 ^ (152 * n) : ℕ) : ℝ) ≤ ((2 ^ (251 * n + 95) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hLn1 : (1 : ℝ) ≤ L_n ^ (4 * n) := one_le_pow₀ hLn_ge1
      have hWterm : (1 : ℝ) ≤ 1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2 := by
        have : 0 ≤ W ^ 2 / (Real.log (p : ℝ)) ^ 2 := by positivity
        linarith only [this]
      calc 2 * Real.sqrt (n : ℝ) * Real.sqrt (weightedCovolSq w A1 : ℝ)
          ≤ 2 * (2 : ℝ) ^ n * (Real.sqrt (C_star : ℝ) / Real.log (p : ℝ)) := by gcongr
        _ ≤ 2 * (2 : ℝ) ^ n * ((81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) / Real.log (p : ℝ)) := by gcongr
        _ = (162 * (2 : ℝ) ^ n * (2 : ℝ) ^ (152 * n)) * 1 * ((p : ℝ) * Ω / Real.log (p : ℝ)) * 1 := by ring
        _ ≤ ((2 ^ (251 * n + 95) : ℕ) : ℝ) * L_n ^ (4 * n) *
              ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by gcongr
    linarith only [hV_bd, hlogmax2B, hterm1, hV_not, hW_ge4]
  -- Helper properties of `etaLat` and `S_K` for BOTH branches (`p = 2` and `p ≠ 2`)!
  have heta_zero : ∀ j, etaLat 0 j = 0 := fun j => by have := heta_smul 0 0 j; simpa using this
  have heta_neg : ∀ x j, etaLat (-x) j = -etaLat x j := fun x j => by have := heta_smul (-1) x j; simpa using this
  have hH_step_le_H₁ : 2 ^ (2 * n + 4) * H₀ ≤ H₁ := by
    dsimp only [H₁]; exact Nat.mul_le_mul_right H₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hH_odd_le_H₁ : 2 ^ (n + 4) * H₀ ≤ H₁ :=
    le_trans (Nat.mul_le_mul_right H₀ (Nat.pow_le_pow_right (by norm_num) (by omega))) hH_step_le_H₁
  -- Step 6–9: Branch on `p = 2` (`ℓ = 3` trisection) vs odd `p ≥ 3` (`ℓ = 2` signed halving)!
  by_cases hp2_eq : p = 2
  · -- Branch A: `p = 2, ℓ = 3` (`K = Nat.clog 3 (16 * (r_star + 1))`, `scale = 1`, `m_pow = 3^K`)!
    have hK_3 : 16 * (r_star + 1) ≤ 3 ^ K := by
      rw [hK_def, if_pos hp2_eq]; exact Nat.le_pow_clog (by norm_num) _
    have hKΔ_le : K * (2 * n + 5) * Δ ≤ T₀ := by
      have : K * (2 * n + 5) ≤ R_tot := Nat.le_add_right _ _
      exact le_trans (Nat.mul_le_mul_right Δ this) (by omega)
    have harch_const_p2 : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) +
        (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) + (n : ℝ) * Real.log 3 <
        (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
      have hlog3_le2 : Real.log 3 ≤ 2 := by
        have h1 := Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ))
        rw [Real.log_pow] at h1; push_cast at h1; linarith only [h1, hlog2_lt1]
      nlinarith only [harch_const_2n, hlog3_le2, Nat.cast_nonneg (α := ℝ) n]
    have hV_step : ((k_eff * (2 ^ (2 * n + 4) * H₀) * Δ : ℕ) : ℤ) ≤ (V : ℤ) - 2 - (multiplicity p g₀ : ℤ) := by
      have h1 : k_eff * (2 ^ (2 * n + 4) * H₀) * Δ ≤ k_eff * H₁ * Δ :=
        Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left k_eff hH_step_le_H₁)
      omega
    have hS_hd_p2 : 2 * (2 ^ (2 * n + 4) * H₀ * Δ) ≤ S_log := by
      have h1 : 2 ^ (2 * n + 4) * H₀ * Δ ≤ H₁ * Δ := Nat.mul_le_mul_right Δ hH_step_le_H₁
      dsimp only [S_log]; omega
    have hS_khd_p2 : 2 * (k_eff * (2 ^ (2 * n + 4) * H₀) * Δ) ≤ S_log := by
      have h1 : k_eff * (2 ^ (2 * n + 4) * H₀) * Δ ≤ k_eff * H₁ * Δ :=
        Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left k_eff hH_step_le_H₁)
      dsimp only [S_log]; omega
    obtain ⟨S_K, c_K, z_K, hSK_card, hSK_span, hcK_nz, hcK_bd, hzK, hSK_diff, hvan_K0⟩ :=
      padic_kummer_halving_iterate_p2 (by omega : 1 ≤ n) hp2_eq hH₀_ge16 hΔ_ge1
        hS_log8 hS_log_k hS_hd_p2 hS_khd_p2 hprime hinj hq_p hcop hw_log hsat hsub.2.2.2.1
        (fun lam hlam => hS_span lam (hS₀_sub hlam)) hL_max_S₀ hc_sol_nz hC_coef_bd
        heta_add heta_smul hE_max_bd hV_step htilde_lin htilde_diff_qspan
        hS₀_pos hC_coef_pos hE_max_pos harch_const_p2 harch_lin hvan₀ K hKΔ_le
    -- Step 7 (p = 2): Run `R_final` shifted Phase-1 doublings on `(S_K, c_K)` up to `H₁ = 2^R_final * H₀`!
    have hSK_pos : 1 ≤ S_K.card := by rcases hcK_nz with ⟨l0, hl0, _⟩; exact Finset.card_pos.mpr ⟨l0, hl0⟩
    have hzK_L : ∀ i, (z_K i).natAbs ≤ L_max i := fun i => by
      rcases hzK with rfl | hneg
      · simp
      · simpa using hL_max_S₀ (-z_K) hneg i
    have hzK_E : ∀ j, |etaLat z_K j| ≤ (E_max : ℤ) := fun j => by
      rcases hzK with rfl | hneg
      · simp [heta_zero]
      · have := hE_max_bd (-z_K) hneg j; rwa [heta_neg, abs_neg] at this
    have hSK_L : ∀ lam ∈ S_K, ∀ i, 3 ^ K * (lam i).natAbs ≤ 2 * L_max i := fun lam hlam i => by
      let u := ((3 ^ K : ℤ) • lam) - z_K
      have hu : u ∈ S₀ := hSK_diff lam hlam
      have heq : (3 ^ K : ℤ) * lam i = u i + z_K i := by dsimp only [u]; simp
      have hnat : 3 ^ K * (lam i).natAbs = ((3 ^ K : ℤ) * lam i).natAbs := by
        rw [Int.natAbs_mul, show ((3 ^ K : ℤ)).natAbs = 3 ^ K by exact_mod_cast Int.natAbs_natCast (3 ^ K)]
      rw [hnat, heq]; exact le_trans (Int.natAbs_add_le _ _) (by have := hL_max_S₀ u hu i; have := hzK_L i; omega)
    have hSK_E : ∀ lam ∈ S_K, ∀ j, |etaLat lam j| ≤ ((2 * E_max : ℕ) : ℤ) := fun lam hlam j => by
      let u := ((3 ^ K : ℤ) • lam) - z_K
      have hu : u ∈ S₀ := hSK_diff lam hlam
      have hdecomp : (3 ^ K : ℤ) • lam = u + z_K := by dsimp only [u]; abel
      have h1 : (3 ^ K : ℤ) * etaLat lam j = etaLat u j + etaLat z_K j := by rw [← heta_smul, hdecomp, heta_add]
      have habs : |(3 ^ K : ℤ) * etaLat lam j| ≤ (2 * E_max : ℤ) := by
        rw [h1]; exact le_trans (abs_add_le _ _) (by have := hE_max_bd u hu j; have := hzK_E j; omega)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 ^ K : ℤ))] at habs
      have h3K1 : (1 : ℤ) ≤ (3 ^ K : ℤ) := by exact_mod_cast Nat.one_le_pow K 3 (by norm_num)
      push_cast; nlinarith only [habs, h3K1, abs_nonneg (etaLat lam j)]
    have hSK_cong : ∀ lam ∈ S_K, lam ∈ congLattice p (congDepth n p) q hcop := fun lam hlam => by
      rcases hSK_span lam hlam with ⟨c, hc⟩
      have hvec : c ᵥ* A_star = ∑ u : Fin r_star, c u • A_star u := by ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
      rw [hc, hvec]; exact (congLattice p (congDepth n p) q hcop).sum_mem fun u _ =>
        (congLattice p (congDepth n p) q hcop).smul_mem (c u) (hsub.2.2.2.1 u)
    have hSK_α_val : ∀ lam ∈ S_K, ValGe p (k_eff : ℤ) (∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) :=
      fun lam hlam => unified_congLattice_alpha_valGe hS_log8 hS_log_k hq_p hcop (hSK_cong lam hlam)
    have hSK_qspan : ∀ lam ∈ S_K, ∃ c_q : Fin r_star → ℚ, ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c_q u * (A_star u i : ℚ) :=
      fun lam hlam => by
        rcases hSK_span lam hlam with ⟨c, hc⟩
        refine ⟨fun u => (c u : ℚ), fun i => ?_⟩
        have hcast := congrArg (Int.cast : ℤ → ℚ) (congrFun hc i)
        simpa only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul] using hcast
    have hSK_diff_val : ∀ lam ∈ S_K, ValGe p ((V : ℤ) - 2 - (multiplicity p g₀ : ℤ))
        (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) := fun lam hlam =>
      htilde_diff_qspan lam (hSK_qspan lam hlam)
    have hSK_tilde_val : ∀ lam ∈ S_K, ValGe p (k_eff : ℤ) (tildeAlpha lam) := fun lam hlam => by
      have hke_le : (k_eff : ℤ) ≤ (V : ℤ) - 2 - (multiplicity p g₀ : ℤ) := by
        have h1 : 1 ≤ H₁ * Δ := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (by omega)) hΔ_ge1
        have h2 : k_eff ≤ k_eff * H₁ * Δ := by
          have := Nat.mul_le_mul_left k_eff h1; linarith only [this, show k_eff * (H₁ * Δ) = k_eff * H₁ * Δ by ring]
        omega
      have hrew : tildeAlpha lam = (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) +
          ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i) := by ring
      rw [hrew]; exact valGe_add (valGe_mono hke_le (hSK_diff_val lam hlam)) (hSK_α_val lam hlam)
    have hSK_congr : ∀ lam ∈ S_K, ∀ m : ℕ, ValGe p ((S_log / 2 : ℕ) : ℤ)
        (truncExp S_log ((m : ℚ) * ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) -
          ((1 : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m) := fun lam hlam m => by
      have hprod_eq : ((1 : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m =
          ∏ i : Fin n, (q i : ℚ) ^ ((m : ℤ) * lam i) := by
        rw [one_mul, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_natCast ((q i : ℚ) ^ (lam i)) m, ← _root_.zpow_mul, mul_comm]
      rw [hprod_eq]
      exact unified_truncExp_congr_prod (by omega : 1 ≤ n) hS_log8 hS_log_k hq_p hcop (hSK_cong lam hlam) m
    let T_K : ℕ := T₀ - K * (2 * n + 5) * Δ
    have hTK_sub : T_K - R_final * Δ = T₁ := by dsimp only [T_K, T₁, R_tot]; rw [Nat.sub_sub, ← add_mul]
    have hlogSK_le : Real.log (S_K.card : ℝ) ≤ Real.log (S₀.card : ℝ) :=
      Real.log_le_log (by exact_mod_cast hSK_pos) (by exact_mod_cast hSK_card)
    have hTK_logE : (T_K : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) ≤ (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T₀ _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * E_max)))
    have hvan_final := padic_phase1_shift_iterate (T₀ := T_K) (by omega : 1 ≤ n) hH₀_ge16 hΔ_ge1 (by norm_num : 2 ≤ 3)
      hS_log8 hS_log_k hq2 hq_p hw_log (fun _ _ => Or.inl rfl) hSK_L hcK_bd hSK_E hSK_pos hC_coef_pos (by omega)
      (fun lam _ => htilde_lin lam) hSK_α_val hSK_tilde_val hSK_diff_val hSK_congr R_final
      (by have hadd : K * (2 * n + 5) * Δ + R_final * Δ = R_tot * Δ := by { dsimp only [R_tot]; ring }
          dsimp only [T_K]; omega)
      (by dsimp only [S_log, H₁]; omega)
      (by dsimp only [S_log, H₁, k_eff]; omega)
      hV_eff_ge_H₁
      (by have hnn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
          linarith only [harch_const_2n, hlogSK_le, hTK_logE, hnn])
      harch_lin hvan_K0
    rw [hTK_sub] at hvan_final
    -- Step 8–9 (p = 2): Build `P_K` (`scale = 1, m_pow = 3^K`), verify shrunk ball `R_final_ball`, and collide!
    let P_K : LaurPoly n :=
      ∑ m ∈ S_K, AddMonoidAlgebra.single ((1 : ℤ) • m)
        ((c_K m : ℂ) * ((1 : ℤ) : ℂ) ^ (aShift 3 K) * ∏ i : Fin n, (q i : ℂ) ^ (((aShift 3 K : ℕ) : ℤ) * m i))
    have hPK_coeff : ∀ m : Fin n → ℤ, P_K.coeff m =
        if m ∈ S_K then (c_K m : ℂ) * ((1 : ℤ) : ℂ) ^ (aShift 3 K) * ∏ i : Fin n, (q i : ℂ) ^ (((aShift 3 K : ℕ) : ℤ) * m i) else 0 := fun m => by
      have hcsum : ∀ (V : Finset (Fin n → ℤ)) (h : (Fin n → ℤ) → LaurPoly n), (∑ u ∈ V, h u).coeff m = ∑ u ∈ V, (h u).coeff m := by
        intro V h; induction V using Finset.induction_on with
        | empty => simp
        | insert a t ha ihT => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihT]
      dsimp only [P_K]; simp only [one_smul]; rw [hcsum]; simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hm : m ∈ S_K
      · rw [Finset.sum_eq_single m (fun u _ hne => ite_eq_right_iff.mpr fun h => absurd h hne) (fun h => absurd hm h)]; simp [hm]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
        exact Finset.sum_eq_zero fun u hu => ite_eq_right_iff.mpr fun (h : u = m) => absurd (h ▸ hu) hm
    have hPK_ne : P_K ≠ 0 := by
      rcases hcK_nz with ⟨m0, hm0, hcm0⟩; intro h0
      have hc0 := congrArg (fun f : LaurPoly n => f.coeff m0) h0
      rw [hPK_coeff m0, ite_eq_left_iff.mpr (fun h => absurd hm0 h), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
      have hprod_ne : (∏ i : Fin n, (q i : ℂ) ^ (((aShift 3 K : ℕ) : ℤ) * m0 i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))
      simp only [Int.cast_one, one_pow, mul_one] at hc0
      exact hcm0 (Int.cast_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right hprod_ne))
    have hSK_ball_shrunk : ∀ m ∈ S_K, ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤ (U / Real.sqrt ((r_star : ℝ) + 1)) ^ 2 := fun m hm => by
      let u := ((3 ^ K : ℤ) • m) - z_K
      have hu_ball := hS_ball u (hS₀_sub (hSK_diff m hm))
      have hz_ball : ∑ i : Fin n, ((w i : ℝ) * (z_K i : ℝ)) ^ 2 ≤ (4 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by
        rcases hzK with rfl | hneg
        · simp only [Pi.zero_apply, Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]; positivity
        · convert hS_ball (-z_K) (hS₀_sub hneg) using 1
          refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq]
      have hsum_3K : ((3 : ℝ) ^ K) ^ 2 * ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤ (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin n, ((3 : ℝ) ^ K) ^ 2 * ((w i : ℝ) * (m i : ℝ)) ^ 2
            = ∑ i : Fin n, ((w i : ℝ) * (u i : ℝ) + (w i : ℝ) * (z_K i : ℝ)) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hir : (3 : ℝ) ^ K * (m i : ℝ) = (u i : ℝ) + (z_K i : ℝ) := by exact_mod_cast (show (3 ^ K : ℤ) * m i = u i + z_K i by dsimp only [u]; simp)
              calc ((3 : ℝ) ^ K) ^ 2 * ((w i : ℝ) * (m i : ℝ)) ^ 2 = ((w i : ℝ) * ((3 : ℝ) ^ K * (m i : ℝ))) ^ 2 := by ring
                _ = ((w i : ℝ) * ((u i : ℝ) + (z_K i : ℝ))) ^ 2 := by rw [hir]
                _ = _ := by ring
          _ ≤ ∑ i : Fin n, (2 * ((w i : ℝ) * (u i : ℝ)) ^ 2 + 2 * ((w i : ℝ) * (z_K i : ℝ)) ^ 2) :=
              Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg ((w i : ℝ) * (u i : ℝ) - (w i : ℝ) * (z_K i : ℝ))]
          _ = 2 * (∑ i : Fin n, ((w i : ℝ) * (u i : ℝ)) ^ 2) + 2 * (∑ i : Fin n, ((w i : ℝ) * (z_K i : ℝ)) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 2 * (4 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 + 2 * (4 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by linarith only [hu_ball, hz_ball]
          _ = (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by ring
      have h3K_sq : (8 * ((r_star : ℝ) + 1)) ^ 2 ≤ ((3 : ℝ) ^ K) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have h1 : 16 * ((r_star : ℝ) + 1) ≤ (3 : ℝ) ^ K := by exact_mod_cast hK_3
        linarith only [h1, show (0 : ℝ) ≤ (r_star : ℝ) + 1 by positivity]
      have hmul := le_trans (mul_le_mul_of_nonneg_right h3K_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hsum_3K
      have hRHS_eq : (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 = (8 * ((r_star : ℝ) + 1)) ^ 2 * (U / Real.sqrt ((r_star : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [(by positivity : ((r_star : ℝ) + 1) ≠ 0)]
      rw [hRHS_eq] at hmul; exact le_of_mul_le_mul_left hmul (by positivity)
    have hPK_supp : ∀ m ∈ P_K.coeff.support, (∃ c : Fin r_star → ℤ, m = c ᵥ* A_star) ∧
        ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤ (U / Real.sqrt ((r_star : ℝ) + 1)) ^ 2 := fun m hm => by
      have hm_SK : m ∈ S_K := by by_contra hnot; exact (Finsupp.mem_support_iff.mp hm) (by rw [hPK_coeff, ite_eq_right_iff.mpr (fun h => absurd h hnot)])
      exact ⟨hSK_span m hm_SK, hSK_ball_shrunk m hm_SK⟩
    have hvan_laur := laurListDeriv_vanish_of_PhiLatPadicShift_zero (scale := 1) (m_pow := 3 ^ K) (ℓ := 3) (K := K)
      (by norm_num) (one_mul _) hq2 (fun _ _ => by simp)
      (fun v hv => by
        obtain ⟨α_v, hα_v⟩ := hcomplex_decomp v hv
        exact ⟨α_v, fun m hm => hα_v m (hSK_qspan m hm)⟩)
      hvan_final
    obtain ⟨A1, hA1_mem, hA1_ne, hb_rat, hcov_A1⟩ :=
      sharp_c_exp_padic_torus_contradiction (W := W) hn hr2 hrn hdn hdr
        (Nat.one_le_pow K 3 (by norm_num)) hH₀_ge16 hRtot_ge_n hRΔ_le hT₀_100
        hLn_ge1 hU_ge4 hα_pos hKp_pos hKp_α_ge hα_le hT₀_ge hU_le_5 hU_le_sharp
        (by simpa only [Γ₀, Nat.cast_pow, Nat.cast_ofNat] using h2R_ge)
        hp hq2 hq_cop hw hcop hsub.2.2.1 hsub.2.2.2.1 hb_ne hmin_ge2 hcovol_ge hPK_ne hPK_supp hvan_laur
    exact hrank1_contra A1 hA1_mem hA1_ne hb_rat hcov_A1
  · -- Branch B: Odd `p ≥ 3, ℓ = 2` (`K = Nat.clog 2 (32 * (r_star + 1)) + 1 ≥ 1`, `scale = 2`, `m_pow = 2^(K-1)`)!
    have hK_ge1 : 1 ≤ K := by rw [hK_def, if_neg hp2_eq]; omega
    have h2Km1 : 32 * (r_star + 1) ≤ 2 ^ (K - 1) := by
      have hK_sub : K - 1 = Nat.clog 2 (32 * (r_star + 1)) := by rw [hK_def, if_neg hp2_eq]; omega
      rw [hK_sub]; exact Nat.le_pow_clog (by norm_num) _
    have hKΔ_le : K * (n + 5) * Δ ≤ T₀ := by
      have : K * (n + 5) ≤ R_tot := le_trans (Nat.mul_le_mul_left K (by omega : n + 5 ≤ 2 * n + 5)) (Nat.le_add_right _ _)
      exact le_trans (Nat.mul_le_mul_right Δ this) (by omega)
    have harch_const_odd : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) +
        (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * Real.log 2 <
        (k_eff * H₀ * Δ : ℝ) * Real.log (p : ℝ) / 32 := by
      have hn1_2n : ((n + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * (n : ℝ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; nlinarith only [hlog2_lt1, hn2]
      linarith only [harch_const_2n, hn1_2n]
    have hV_step : ((k_eff * (2 ^ (n + 4) * H₀) * Δ : ℕ) : ℤ) ≤ (V : ℤ) - 2 - (multiplicity p g₀ : ℤ) := by
      have h1 : k_eff * (2 ^ (n + 4) * H₀) * Δ ≤ k_eff * H₁ * Δ :=
        Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left k_eff hH_odd_le_H₁)
      omega
    have hS_hd_odd : 2 * (2 ^ (n + 4) * H₀ * Δ) ≤ S_log := by
      have h1 : 2 ^ (n + 4) * H₀ * Δ ≤ H₁ * Δ := Nat.mul_le_mul_right Δ hH_odd_le_H₁
      dsimp only [S_log]; omega
    have hS_khd_odd : 2 * (k_eff * (2 ^ (n + 4) * H₀) * Δ) ≤ S_log := by
      have h1 : k_eff * (2 ^ (n + 4) * H₀) * Δ ≤ k_eff * H₁ * Δ :=
        Nat.mul_le_mul_right Δ (Nat.mul_le_mul_left k_eff hH_odd_le_H₁)
      dsimp only [S_log]; omega
    obtain ⟨S_K, c_K, σ_K, z_K, hSK_card, hSK_2span, hσK, hσK_cong, hcK_nz, hcK_bd, hzK, hSK_diff, hvan_K0⟩ :=
      padic_kummer_halving_iterate_odd (by omega : 1 ≤ n) hp2_eq hH₀_ge16 hΔ_ge1
        hS_log8 hS_log_k hS_hd_odd hS_khd_odd hprime hinj hq_p hcop hw_log hsat hsub.2.2.2.1
        (fun lam hlam => hS_span lam (hS₀_sub hlam)) hL_max_S₀ hc_sol_nz hC_coef_bd
        heta_add heta_smul hE_max_bd hV_step htilde_lin htilde_diff_qspan
        hS₀_pos hC_coef_pos hE_max_pos harch_const_odd harch_lin hvan₀ K hKΔ_le
    -- Step 7 (odd p): Run `R_final` shifted Phase-1 doublings on `(S_K, c_K, σ_K)` up to `H₁ = 2^R_final * H₀`!
    have hSK_pos : 1 ≤ S_K.card := by rcases hcK_nz with ⟨l0, hl0, _⟩; exact Finset.card_pos.mpr ⟨l0, hl0⟩
    have hzK_L : ∀ i, (z_K i).natAbs ≤ L_max i := fun i => by
      rcases hzK with rfl | hneg
      · simp
      · simpa using hL_max_S₀ (-z_K) hneg i
    have hzK_E : ∀ j, |etaLat z_K j| ≤ (E_max : ℤ) := fun j => by
      rcases hzK with rfl | hneg
      · simp [heta_zero]
      · have := hE_max_bd (-z_K) hneg j; rwa [heta_neg, abs_neg] at this
    have hSK_L : ∀ lam ∈ S_K, ∀ i, 2 ^ K * (lam i).natAbs ≤ 2 * L_max i := fun lam hlam i => by
      let u := ((2 ^ K : ℤ) • lam) - z_K
      have hu : u ∈ S₀ := hSK_diff lam hlam
      have heq : (2 ^ K : ℤ) * lam i = u i + z_K i := by dsimp only [u]; simp
      have hnat : 2 ^ K * (lam i).natAbs = ((2 ^ K : ℤ) * lam i).natAbs := by
        rw [Int.natAbs_mul, show ((2 ^ K : ℤ)).natAbs = 2 ^ K by exact_mod_cast Int.natAbs_natCast (2 ^ K)]
      rw [hnat, heq]; exact le_trans (Int.natAbs_add_le _ _) (by have := hL_max_S₀ u hu i; have := hzK_L i; omega)
    have hSK_E : ∀ lam ∈ S_K, ∀ j, |etaLat lam j| ≤ ((2 * E_max : ℕ) : ℤ) := fun lam hlam j => by
      let u := ((2 ^ K : ℤ) • lam) - z_K
      have hu : u ∈ S₀ := hSK_diff lam hlam
      have hdecomp : (2 ^ K : ℤ) • lam = u + z_K := by dsimp only [u]; abel
      have h1 : (2 ^ K : ℤ) * etaLat lam j = etaLat u j + etaLat z_K j := by rw [← heta_smul, hdecomp, heta_add]
      have habs : |(2 ^ K : ℤ) * etaLat lam j| ≤ (2 * E_max : ℤ) := by
        rw [h1]; exact le_trans (abs_add_le _ _) (by have := hE_max_bd u hu j; have := hzK_E j; omega)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 ^ K : ℤ))] at habs
      have h2K1 : (1 : ℤ) ≤ (2 ^ K : ℤ) := by exact_mod_cast Nat.one_le_pow K 2 (by norm_num)
      push_cast; nlinarith only [habs, h2K1, abs_nonneg (etaLat lam j)]
    have hSK_2cong : ∀ lam ∈ S_K, ((2 : ℤ) • lam) ∈ congLattice p (congDepth n p) q hcop := fun lam hlam => by
      rcases hSK_2span lam hlam with ⟨c, hc⟩
      have hvec : c ᵥ* A_star = ∑ u : Fin r_star, c u • A_star u := by ext i; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
      rw [hc, hvec]; exact (congLattice p (congDepth n p) q hcop).sum_mem fun u _ =>
        (congLattice p (congDepth n p) q hcop).smul_mem (c u) (hsub.2.2.2.1 u)
    have hSK_qspan : ∀ lam ∈ S_K, ∃ c_q : Fin r_star → ℚ, ∀ i : Fin n, (lam i : ℚ) = ∑ u : Fin r_star, c_q u * (A_star u i : ℚ) :=
      fun lam hlam => by
        rcases hSK_2span lam hlam with ⟨c, hc⟩
        refine ⟨fun u => (c u : ℚ) / 2, fun i => ?_⟩
        have hi := congrArg (Int.cast : ℤ → ℚ) (congrFun hc i)
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat, Matrix.vecMul, dotProduct, Int.cast_sum] at hi
        have hsum : ∑ u : Fin r_star, ((c u : ℚ) / 2) * (A_star u i : ℚ) = (∑ u : Fin r_star, (c u : ℚ) * (A_star u i : ℚ)) / 2 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun u _ => by ring
        rw [hsum, ← hi]; ring
    have hSK_α_val : ∀ lam ∈ S_K, ValGe p (k_eff : ℤ) (∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) :=
      fun lam hlam => signed_congLog_valGe hp2_eq hS_log8 hS_log_k hq_p hcop (hSK_2cong lam hlam)
    have hSK_diff_val : ∀ lam ∈ S_K, ValGe p ((V : ℤ) - 2 - (multiplicity p g₀ : ℤ))
        (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) := fun lam hlam =>
      htilde_diff_qspan lam (hSK_qspan lam hlam)
    have hSK_tilde_val : ∀ lam ∈ S_K, ValGe p (k_eff : ℤ) (tildeAlpha lam) := fun lam hlam => by
      have hke_le : (k_eff : ℤ) ≤ (V : ℤ) - 2 - (multiplicity p g₀ : ℤ) := by
        have h1 : 1 ≤ H₁ * Δ := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) (by omega)) hΔ_ge1
        have h2 : k_eff ≤ k_eff * H₁ * Δ := by
          have := Nat.mul_le_mul_left k_eff h1; linarith only [this, show k_eff * (H₁ * Δ) = k_eff * H₁ * Δ by ring]
        omega
      have hrew : tildeAlpha lam = (tildeAlpha lam - ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) +
          ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i) := by ring
      rw [hrew]; exact valGe_add (valGe_mono hke_le (hSK_diff_val lam hlam)) (hSK_α_val lam hlam)
    have hSK_congr : ∀ lam ∈ S_K, ∀ m : ℕ, ValGe p ((S_log / 2 : ℕ) : ℤ)
        (truncExp S_log ((m : ℚ) * ∑ i : Fin n, (lam i : ℚ) * congLog p S_log (q i)) -
          ((σ_K lam : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ (lam i)) ^ m) := fun lam hlam m =>
      signed_truncExp_congr_prod (by omega : 1 ≤ n) hp2_eq hS_log8 hS_log_k hq_p hcop (hSK_2cong lam hlam) (hσK lam hlam) (hσK_cong lam hlam) m
    let T_K : ℕ := T₀ - K * (n + 5) * Δ
    have hT₁_le_TK : T₁ ≤ T_K - R_final * Δ := by
      have h1 : K * (n + 5) + R_final ≤ R_tot := Nat.add_le_add_right (Nat.mul_le_mul_left K (by omega : n + 5 ≤ 2 * n + 5)) R_final
      have h2 := Nat.mul_le_mul_right Δ h1
      dsimp only [T_K, T₁]; rw [Nat.sub_sub, ← add_mul]; exact Nat.sub_le_sub_left h2 T₀
    have hlogSK_le : Real.log (S_K.card : ℝ) ≤ Real.log (S₀.card : ℝ) :=
      Real.log_le_log (by exact_mod_cast hSK_pos) (by exact_mod_cast hSK_card)
    have hTK_logE : (T_K : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) ≤ (T₀ : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T₀ _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * E_max)))
    have hvan_final_raw := padic_phase1_shift_iterate (T₀ := T_K) (by omega : 1 ≤ n) hH₀_ge16 hΔ_ge1 (by norm_num : 2 ≤ 2)
      hS_log8 hS_log_k hq2 hq_p hw_log hσK hSK_L hcK_bd hSK_E hSK_pos hC_coef_pos (by omega)
      (fun lam _ => htilde_lin lam) hSK_α_val hSK_tilde_val hSK_diff_val hSK_congr R_final
      (by have hle : K * (n + 5) * Δ + R_final * Δ ≤ R_tot * Δ := by
            have h1 := Nat.add_le_add_right (Nat.mul_le_mul_left K (by omega : n + 5 ≤ 2 * n + 5)) R_final
            have h2 := Nat.mul_le_mul_right Δ h1
            dsimp only [R_tot]; rw [← add_mul]; exact h2
          dsimp only [T_K]; omega)
      (by dsimp only [S_log, H₁]; omega)
      (by dsimp only [S_log, H₁, k_eff]; omega)
      hV_eff_ge_H₁
      (by have hnn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
          linarith only [harch_const_2n, hlogSK_le, hTK_logE, hnn])
      harch_lin hvan_K0
    have hvan_final : ∀ s < H₁, ∀ τ ∈ simplexFinset d T₁, PhiLatPadicShift S_K c_K σ_K etaLat q 2 K τ s = 0 :=
      fun s hs τ hτ => hvan_final_raw s hs τ (mem_simplexFinset.mpr (le_trans (mem_simplexFinset.mp hτ) hT₁_le_TK))
    -- Step 8–9 (odd p): Build `P_K` (`scale = 2, m_pow = 2^(K-1)`), verify shrunk ball `R_final_ball`, and collide!
    let P_K : LaurPoly n :=
      ∑ m ∈ S_K, AddMonoidAlgebra.single ((2 : ℤ) • m)
        ((c_K m : ℂ) * (σ_K m : ℂ) ^ (aShift 2 K) * ∏ i : Fin n, (q i : ℂ) ^ (((aShift 2 K : ℕ) : ℤ) * m i))
    have h2smul_inj : Function.Injective (fun m : Fin n → ℤ => (2 : ℤ) • m) := fun x y hxy => by
      funext i; have := congrFun hxy i; simp only [Pi.smul_apply, smul_eq_mul] at this; omega
    have hPK_coeff : ∀ v : Fin n → ℤ, P_K.coeff v =
        ∑ m ∈ S_K, if (2 : ℤ) • m = v then (c_K m : ℂ) * (σ_K m : ℂ) ^ (aShift 2 K) *
          ∏ i : Fin n, (q i : ℂ) ^ (((aShift 2 K : ℕ) : ℤ) * m i) else 0 := fun v => by
      have hcsum : ∀ (V : Finset (Fin n → ℤ)) (h : (Fin n → ℤ) → LaurPoly n), (∑ u ∈ V, h u).coeff v = ∑ u ∈ V, (h u).coeff v := by
        intro V h; induction V using Finset.induction_on with
        | empty => simp
        | insert a t ha ihT => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihT]
      dsimp only [P_K]; rw [hcsum]; simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hPK_ne : P_K ≠ 0 := by
      rcases hcK_nz with ⟨m0, hm0, hcm0⟩; intro h0
      have hc0 := congrArg (fun f : LaurPoly n => f.coeff ((2 : ℤ) • m0)) h0
      rw [hPK_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          Finset.sum_eq_single m0 (fun u _ hne => ite_eq_right_iff.mpr fun h => absurd (h2smul_inj h) hne) (fun h => absurd hm0 h),
          if_pos rfl] at hc0
      have hσ_ne : (σ_K m0 : ℂ) ^ (aShift 2 K) ≠ 0 :=
        pow_ne_zero _ (by rcases hσK m0 hm0 with h1 | h1 <;> simp [h1])
      have hprod_ne : (∏ i : Fin n, (q i : ℂ) ^ (((aShift 2 K : ℕ) : ℤ) * m0 i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))
      have hc_ne : (c_K m0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hcm0
      exact mul_ne_zero (mul_ne_zero hc_ne hσ_ne) hprod_ne hc0
    have hPK_supp : ∀ v ∈ P_K.coeff.support, (∃ c : Fin r_star → ℤ, v = c ᵥ* A_star) ∧
        ∑ i : Fin n, ((w i : ℝ) * (v i : ℝ)) ^ 2 ≤ (U / Real.sqrt ((r_star : ℝ) + 1)) ^ 2 := fun v hv => by
      have hv_ne : P_K.coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
      rw [hPK_coeff] at hv_ne
      obtain ⟨m, hm_SK, hm_eq⟩ : ∃ m ∈ S_K, (2 : ℤ) • m = v := by
        by_contra hnone; push Not at hnone
        exact hv_ne (Finset.sum_eq_zero fun m hm => if_neg (hnone m hm))
      subst hm_eq
      refine ⟨hSK_2span m hm_SK, ?_⟩
      let u := ((2 ^ K : ℤ) • m) - z_K
      have hu_ball := hS_ball u (hS₀_sub (hSK_diff m hm_SK))
      have hz_ball : ∑ i : Fin n, ((w i : ℝ) * (z_K i : ℝ)) ^ 2 ≤ (4 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by
        rcases hzK with rfl | hneg
        · simp only [Pi.zero_apply, Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]; positivity
        · convert hS_ball (-z_K) (hS₀_sub hneg) using 1
          refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq]
      have h2K_split : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        rw [← _root_.pow_succ', Nat.sub_add_cancel hK_ge1]
      have hsum_2Km1 : ((2 : ℝ) ^ (K - 1)) ^ 2 * ∑ i : Fin n, ((w i : ℝ) * (((2 : ℤ) • m) i : ℝ)) ^ 2 ≤
          (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin n, ((2 : ℝ) ^ (K - 1)) ^ 2 * ((w i : ℝ) * (((2 : ℤ) • m) i : ℝ)) ^ 2
            = ∑ i : Fin n, ((w i : ℝ) * (u i : ℝ) + (w i : ℝ) * (z_K i : ℝ)) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hir : (2 : ℝ) ^ K * (m i : ℝ) = (u i : ℝ) + (z_K i : ℝ) := by exact_mod_cast (show (2 ^ K : ℤ) * m i = u i + z_K i by dsimp only [u]; simp)
              simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
              calc ((2 : ℝ) ^ (K - 1)) ^ 2 * ((w i : ℝ) * (2 * (m i : ℝ))) ^ 2
                  = ((w i : ℝ) * ((2 * (2 : ℝ) ^ (K - 1)) * (m i : ℝ))) ^ 2 := by ring
                _ = ((w i : ℝ) * ((2 : ℝ) ^ K * (m i : ℝ))) ^ 2 := by rw [← h2K_split]
                _ = ((w i : ℝ) * ((u i : ℝ) + (z_K i : ℝ))) ^ 2 := by rw [hir]
                _ = _ := by ring
          _ ≤ ∑ i : Fin n, (2 * ((w i : ℝ) * (u i : ℝ)) ^ 2 + 2 * ((w i : ℝ) * (z_K i : ℝ)) ^ 2) :=
              Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg ((w i : ℝ) * (u i : ℝ) - (w i : ℝ) * (z_K i : ℝ))]
          _ = 2 * (∑ i : Fin n, ((w i : ℝ) * (u i : ℝ)) ^ 2) + 2 * (∑ i : Fin n, ((w i : ℝ) * (z_K i : ℝ)) ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 2 * (4 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 + 2 * (4 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by linarith only [hu_ball, hz_ball]
          _ = (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by ring
      have h2Km1_sq : (8 * ((r_star : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ (K - 1)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have h1 : 32 * ((r_star : ℝ) + 1) ≤ (2 : ℝ) ^ (K - 1) := by exact_mod_cast h2Km1
        linarith only [h1, show (0 : ℝ) ≤ (r_star : ℝ) + 1 by positivity]
      have hmul := le_trans (mul_le_mul_of_nonneg_right h2Km1_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hsum_2Km1
      have hRHS_eq : (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 = (8 * ((r_star : ℝ) + 1)) ^ 2 * (U / Real.sqrt ((r_star : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [(by positivity : ((r_star : ℝ) + 1) ≠ 0)]
      rw [hRHS_eq] at hmul; exact le_of_mul_le_mul_left hmul (by positivity)
    have hscale_pow : 2 * 2 ^ (K - 1) = 2 ^ K := by rw [← _root_.pow_succ', Nat.sub_add_cancel hK_ge1]
    have hσ_pow : ∀ m ∈ S_K, (σ_K m : ℚ) ^ (2 ^ K) = 1 := fun m hm => by
      rw [← hscale_pow, pow_mul]
      have hsq : (σ_K m : ℚ) ^ 2 = 1 := by rcases hσK m hm with h1 | h1 <;> simp [h1]
      rw [hsq, one_pow]
    have hvan_laur := laurListDeriv_vanish_of_PhiLatPadicShift_zero (scale := 2) (m_pow := 2 ^ (K - 1)) (ℓ := 2) (K := K)
      (by norm_num) hscale_pow hq2 hσ_pow
      (fun v hv => by
        obtain ⟨α_v, hα_v⟩ := hcomplex_decomp v hv
        exact ⟨α_v, fun m hm => hα_v m (hSK_qspan m hm)⟩)
      hvan_final
    obtain ⟨A1, hA1_mem, hA1_ne, hb_rat, hcov_A1⟩ :=
      sharp_c_exp_padic_torus_contradiction (W := W) hn hr2 hrn hdn hdr
        (Nat.one_le_pow (K - 1) 2 (by norm_num)) hH₀_ge16 hRtot_ge_n hRΔ_le hT₀_100
        hLn_ge1 hU_ge4 hα_pos hKp_pos hKp_α_ge hα_le hT₀_ge hU_le_5 hU_le_sharp
        (by simpa only [Γ₀, Nat.cast_pow, Nat.cast_ofNat] using h2R_ge)
        hp hq2 hq_cop hw hcop hsub.2.2.1 hsub.2.2.2.1 hb_ne hmin_ge2 hcovol_ge hPK_ne hPK_supp hvan_laur
    exact hrank1_contra A1 hA1_mem hA1_ne hb_rat hcov_A1

/-- **핵심 정리 48.14b (`sharp_c_exp_padic_n_log_baker` — $1/\log p$ 및 $W^2/(\log p)^3$ 절감 무-$n^n$ 전역 $p$-진 Baker 정리)**:
임의의 소수 $p \ge 2$, $n \ge 2$개의 서로 다른 소수 $q_0, \dots, q_{n-1}$ ($p \nmid q_i$),
그리고 $u \neq v \in \mathbb{N}^n$에 대해 $(p : \mathbb{Z})^V \mid \prod q_i^{u_i} - \prod q_i^{v_i}$이면:
$$V \log p \le 2^{251 n + 95} \cdot (\log(n + 2))^{4 n} \cdot \frac{p \cdot \Omega}{\log p} \cdot \left(1 + \frac{W^2}{(\log p)^2}\right) + 105 W.$$
(Stewart–Yu (2001)의 $R^{1/3}(\log R)^3$을 전역적으로 $R^{1/3} \log R$로 격파하는 핵심 엔진!) -/
theorem sharp_c_exp_padic_n_log_baker {n p V : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hq_p : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} (huv : u ≠ v)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i))) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
    let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (251 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) + 105 * W := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  intro Ω B W
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hprime i).two_le
  let b : Fin n → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  have hb_ne : b ≠ 0 := by
    intro h; apply huv; funext i
    have hi := congrFun h i; simp only [b, Pi.zero_apply] at hi
    exact_mod_cast (by omega : (u i : ℤ) = (v i : ℤ))
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hb_B : ∀ i, (b i).natAbs ≤ B := fun i =>
    le_trans (Finset.le_sup (f := fun j : Fin n => (b j).natAbs) (Finset.mem_univ i)) (le_max_right 1 _)
  have hdvd_disj : ((p : ℤ) ^ V) ∣
      (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat) := by
    let g : ℤ := ∏ i : Fin n, (q i : ℤ) ^ (min (u i) (v i))
    have hfac : (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) =
        g * (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat) := by
      rw [mul_sub]; dsimp only [g]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => by rw [← pow_add]; congr 1; dsimp only [b]; omega
      · refine Finset.prod_congr rfl fun i _ => by rw [← pow_add]; congr 1; dsimp only [b]; omega
    rw [hfac] at hdvd
    have hcop_g : IsCoprime ((p : ℤ) ^ V) g := by
      have hcop_nat : (p ^ V).Coprime (∏ i : Fin n, q i ^ min (u i) (v i)) :=
        Nat.Coprime.prod_right fun i _ => ((hp.coprime_iff_not_dvd.mpr (hq_p i)).pow_left V).pow_right _
      simpa only [g, Nat.cast_pow, Nat.cast_prod] using
        (Nat.isCoprime_iff_coprime (m := p ^ V) (n := ∏ i : Fin n, q i ^ min (u i) (v i))).mpr hcop_nat
    exact hcop_g.dvd_of_dvd_mul_left hdvd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hΩ_ge : (1 : ℝ) / (2 : ℝ) ^ n ≤ Ω := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ n = ∏ _i : Fin n, ((1 : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
    rw [h1]; dsimp only [Ω]; gcongr with i _; exact le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hq2 i))
  have hlog_arg_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
    linarith only [hnn]
  have hW_ge3 : 3 ≤ W := by
    dsimp only [W]; have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hlog_arg_nn, hn2]
  have h2nΩ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have := mul_le_mul_of_nonneg_left hΩ_ge h2p.le; rwa [mul_div_cancel₀ _ h2p.ne'] at this
  have hlogp_le_W : Real.log (p : ℝ) ≤ W := by
    dsimp only [W]
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
      have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
      have hBΩ : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω * (B : ℝ) := by nlinarith only [h2nΩ_ge1, hB1_r]
      nlinarith only [hp_pos, hBΩ, show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    have h1 := Real.log_le_log hp_pos hp_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    nlinarith only [h1, hlog2_lt1, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  by_cases hVk : V < congDepth n p
  · have hk0_le : (congDepth n p : ℝ) * Real.log (p : ℝ) ≤ 105 * W := by
      have hn_le_W : (n : ℝ) ≤ W := by dsimp only [W]; linarith only [hlog_arg_nn]
      unfold congDepth; split_ifs with hp5
      · by_cases hle1 : (100 * (n : ℝ)) / Real.log (p : ℝ) ≤ 1
        · have hceil1 : ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
          rw [show max 1 ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ = 1 by omega]; push_cast; linarith only [hlogp_le_W, hW_ge3]
        · push Not at hle1
          have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (100 * (n : ℝ)) / Real.log (p : ℝ))
          rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')]
          have hmul := mul_le_mul_of_nonneg_right hceil_lt.le hlogp_pos.le
          rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne', one_mul] at hmul; linarith only [hmul, hn_le_W, hlogp_le_W]
      · have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (100 * (n : ℝ)) / Real.log (p : ℝ))
        have hmul := mul_le_mul_of_nonneg_right (by push_cast; linarith only [hceil_lt] :
            ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ + 4 : ℕ) : ℝ) ≤ (100 * (n : ℝ)) / Real.log (p : ℝ) + 5) hlogp_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne'] at hmul; linarith only [hmul, hn_le_W, hlogp_le_W]
    have hV_le : (V : ℝ) * Real.log (p : ℝ) ≤ 105 * W :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hVk) hlogp_pos.le) hk0_le
    have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by have : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith)
    have hmain_nn : 0 ≤ (2 : ℝ) ^ (251 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by positivity
    linarith only [hV_le, hmain_nn]
  push Not at hVk
  have hcop : ∀ i, (q i).Coprime (p ^ congDepth n p) := fun i =>
    (hp.coprime_iff_not_dvd.mpr (hq_p i)).symm.pow_right _
  have hb_mem : b ∈ congLattice p (congDepth n p) q hcop := by
    have hmem := mem_congLattice_of_dvd hcop (dvd_trans (pow_dvd_pow (p : ℤ) hVk) hdvd_disj)
    convert hmem using 1; funext i; dsimp only [b]; omega
  let w : Fin n → ℕ := intWeight q
  have hw : ∀ i, 1 ≤ w i := fun i => intWeight_pos q i
  obtain ⟨r_star, A_star, C_star, hr2, hsub, hC_eq, hC1, hC_le, hmin_ge2⟩ :=
    exists_global_min_sublattice_ge2 hn hp hcop hw hb_mem
  exact sharp_c_exp_padic_baker_rank_ge2 hn hr2 hsub.2.1 hB1 hprime hinj hq_p hb_ne hb_B
    hdvd_disj hcop hb_mem hsub hC_eq.symm hC1 hC_le
    (fun r' A' hr2' hrn' hAi hAm ⟨c, hc⟩ =>
      hmin_ge2 r' A' hr2' hrn' hAi hAm ⟨c, funext fun i => by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc i⟩)

/-- **핵심 정리 48.14c (`sharp_c_exp_padic_n_log_baker_sum` — 합(`+`) 버전의 날카로운 전역 $p$-진 Baker 정리)**:
$n \ge 2$일 때 $(p : \mathbb{Z})^V \mid \prod q_i^{u_i} + \prod q_i^{v_i}$이면:
$$V \log p \le 2^{251 n + 97} \cdot (\log(n + 2))^{4 n} \cdot \frac{p \cdot \Omega}{\log p} \cdot \left(1 + \frac{W^2}{(\log p)^2}\right) + 210 W.$$ -/
theorem sharp_c_exp_padic_n_log_baker_sum {n p V : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hq_p : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ}
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i))) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
    let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (251 * n + 97) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) + 210 * W := by
  intro Ω B W
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hprime i).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hlog_arg_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
    linarith only [hnn]
  have hW_ge3 : 3 ≤ W := by
    dsimp only [W]; have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hlog_arg_nn, hn2]
  have hLn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by have : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith)
  by_cases huv : u = v
  · subst huv
    have hdvd2 : (p : ℤ) ^ V ∣ (2 : ℤ) := by
      rw [show (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (u i)) = 2 * ∏ i : Fin n, (q i : ℤ) ^ (u i) by ring] at hdvd
      have hcop_u : IsCoprime ((p : ℤ) ^ V) (∏ i : Fin n, (q i : ℤ) ^ (u i)) := by
        have hcop_nat : (p ^ V).Coprime (∏ i : Fin n, q i ^ u i) :=
          Nat.Coprime.prod_right fun i _ => ((hp.coprime_iff_not_dvd.mpr (hq_p i)).pow_left V).pow_right (u i)
        simpa only [Nat.cast_pow, Nat.cast_prod] using (Nat.isCoprime_iff_coprime (m := p ^ V) (n := ∏ i : Fin n, q i ^ u i)).mpr hcop_nat
      exact hcop_u.dvd_of_dvd_mul_right hdvd
    have hpV_le2 : p ^ V ≤ 2 := by
      have hdvd2_nat : p ^ V ∣ 2 := by
        simpa [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd2
      exact Nat.le_of_dvd (by norm_num) hdvd2_nat
    have hVlog_le : (V : ℝ) * Real.log (p : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_log (pow_pos hp_pos V) (by exact_mod_cast hpV_le2 : (p : ℝ) ^ V ≤ 2); rwa [Real.log_pow] at h
    have hmain_nn : 0 ≤ (2 : ℝ) ^ (251 * n + 97) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by positivity
    linarith only [hVlog_le, hlog2_lt1, hW_ge3, hmain_nn]
  · let u2 : Fin n → ℕ := fun i => 2 * u i
    let v2 : Fin n → ℕ := fun i => 2 * v i
    have hu2v2 : u2 ≠ v2 := fun h => huv (funext fun i => by have := congrFun h i; dsimp only [u2, v2] at this; omega)
    have hdvd2 : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u2 i) - ∏ i : Fin n, (q i : ℤ) ^ (v2 i)) := by
      have hrew : (∏ i : Fin n, (q i : ℤ) ^ (u2 i) - ∏ i : Fin n, (q i : ℤ) ^ (v2 i)) =
          (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) *
          (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        have hsq : ∀ w : Fin n → ℕ, (∏ i : Fin n, (q i : ℤ) ^ (2 * w i)) = (∏ i : Fin n, (q i : ℤ) ^ (w i)) ^ 2 := fun w => by
          rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
        dsimp only [u2, v2]; rw [hsq u, hsq v]; ring
      rw [hrew]; exact dvd_mul_of_dvd_left hdvd _
    have hmain := sharp_c_exp_padic_n_log_baker hn hp hprime hinj hq_p hu2v2 hdvd2
    dsimp only at hmain
    let B2 : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u2 i : ℤ) - (v2 i : ℤ)).natAbs)
    let W2 : ℝ := Real.log ((p : ℝ) * Ω * (B2 : ℝ) + 2) + (n : ℝ) + 2
    have hB2_le : B2 ≤ 2 * B := by
      dsimp only [B2, B]; refine max_le (by omega) (Finset.sup_le fun i _ => ?_)
      have h1 : ((u2 i : ℤ) - (v2 i : ℤ)).natAbs = 2 * ((u i : ℤ) - (v i : ℤ)).natAbs := by
        dsimp only [u2, v2]
        rw [show ((2 * u i : ℕ) : ℤ) - ((2 * v i : ℕ) : ℤ) = 2 * ((u i : ℤ) - (v i : ℤ)) by push_cast; ring, Int.natAbs_mul]; rfl
      rw [h1]; exact Nat.mul_le_mul_left 2 (le_trans (Finset.le_sup (f := fun j : Fin n => ((u j : ℤ) - (v j : ℤ)).natAbs) (Finset.mem_univ i)) (le_max_right 1 _))
    have hW2_le : W2 ≤ 2 * W := by
      have harg : (p : ℝ) * Ω * (B2 : ℝ) + 2 ≤ 2 * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
        have hB2r : (B2 : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hB2_le
        nlinarith only [hB2r, show 0 ≤ (p : ℝ) * Ω by positivity]
      have hlog := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog
      dsimp only [W2, W] at *; linarith only [hlog, hlog2_lt1, hW_ge3]
    have hW2_nn : 0 ≤ W2 := by
      dsimp only [W2]
      have h1 : 0 ≤ Real.log ((p : ℝ) * Ω * (B2 : ℝ) + 2) := Real.log_nonneg (by nlinarith only [show (0 : ℝ) ≤ (p : ℝ) * Ω * (B2 : ℝ) by positivity])
      linarith only [h1, Nat.cast_nonneg (α := ℝ) n]
    have hW2_sq : 1 + W2 ^ 2 / (Real.log (p : ℝ)) ^ 2 ≤ 4 * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by
      have hsq : W2 ^ 2 ≤ 4 * W ^ 2 := by
        calc W2 ^ 2 ≤ (2 * W) ^ 2 := pow_le_pow_left₀ hW2_nn hW2_le 2
          _ = 4 * W ^ 2 := by ring
      have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg (Real.log (p : ℝ)))
      have hdiv_rew : 4 * W ^ 2 / (Real.log (p : ℝ)) ^ 2 = 4 * (W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by ring
      linarith only [hdiv, hdiv_rew]
    have h4eq : (2 : ℝ) ^ (251 * n + 95) * 4 = (2 : ℝ) ^ (251 * n + 97) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
    have hterm1 : (2 : ℝ) ^ (251 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W2 ^ 2 / (Real.log (p : ℝ)) ^ 2) ≤
        (2 : ℝ) ^ (251 * n + 97) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by
      calc (2 : ℝ) ^ (251 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
            ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W2 ^ 2 / (Real.log (p : ℝ)) ^ 2)
          ≤ (2 : ℝ) ^ (251 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
            ((p : ℝ) * Ω / Real.log (p : ℝ)) * (4 * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2)) := by gcongr
        _ = ((2 : ℝ) ^ (251 * n + 95) * 4) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
            ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) := by ring
        _ = _ := by rw [h4eq]
    linarith only [hmain, hterm1, hW2_le]

/-- **주 정리 48.15 (`c_exp_padic_n_log_baker` — 무-$n^n$ 전역 $p$-진 $n$-로그 Baker 정리)**:
임의의 소수 $p \ge 2$, $n \ge 1$개의 서로 다른 소수 $q_0, \dots, q_{n-1}$ ($p \nmid q_i$),
그리고 $u \neq v \in \mathbb{N}^n$에 대해 $(p : \mathbb{Z})^V \mid \prod q_i^{u_i} - \prod q_i^{v_i}$이면:
$$V \log p \le 2^{255 n + 95} \cdot (\log(n + 2))^{4 n} \cdot p \cdot \Omega \cdot W^3.$$
($n^n$ 인자 완전 제거!) -/
theorem c_exp_padic_n_log_baker {n p V : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hq_p : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} (huv : u ≠ v)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i))) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
    let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  intro Ω B W
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hprime i).two_le
  have hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j) := fun i j hij =>
    (Nat.coprime_primes (hprime i) (hprime j)).mpr fun heq => hij (hinj heq)
  let b : Fin n → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  have hb_ne : b ≠ 0 := by
    intro h; apply huv; funext i
    have hi := congrFun h i; simp only [b, Pi.zero_apply] at hi
    exact_mod_cast (by omega : (u i : ℤ) = (v i : ℤ))
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hb_B : ∀ i, (b i).natAbs ≤ B := fun i =>
    le_trans (Finset.le_sup (f := fun j : Fin n => (b j).natAbs) (Finset.mem_univ i)) (le_max_right 1 _)
  -- Step 1: Cancel common prime factors `∏ q_i^(min (u i) (v i))`!
  have hdvd_disj : ((p : ℤ) ^ V) ∣
      (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat) := by
    let g : ℤ := ∏ i : Fin n, (q i : ℤ) ^ (min (u i) (v i))
    have hfac : (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) =
        g * (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat) := by
      rw [mul_sub]; dsimp only [g]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => by rw [← pow_add]; congr 1; dsimp only [b]; omega
      · refine Finset.prod_congr rfl fun i _ => by rw [← pow_add]; congr 1; dsimp only [b]; omega
    rw [hfac] at hdvd
    have hcop_g : IsCoprime ((p : ℤ) ^ V) g := by
      have hcop_nat : (p ^ V).Coprime (∏ i : Fin n, q i ^ min (u i) (v i)) :=
        Nat.Coprime.prod_right fun i _ => ((hp.coprime_iff_not_dvd.mpr (hq_p i)).pow_left V).pow_right _
      simpa only [g, Nat.cast_pow, Nat.cast_prod] using
        (Nat.isCoprime_iff_coprime (m := p ^ V) (n := ∏ i : Fin n, q i ^ min (u i) (v i))).mpr hcop_nat
    exact hcop_g.dvd_of_dvd_mul_left hdvd
  -- Basic inequalities
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hΩ_ge : (1 : ℝ) / (2 : ℝ) ^ n ≤ Ω := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ n = ∏ _i : Fin n, ((1 : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
    rw [h1]; dsimp only [Ω]; gcongr with i _; exact le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hq2 i))
  have hlog_arg_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
    linarith only [hnn]
  have hW_ge3 : 3 ≤ W := by
    dsimp only [W]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hlog_arg_nn, hn1]
  have hLn_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn1, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have h2nΩ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
    have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have := mul_le_mul_of_nonneg_left hΩ_ge h2p.le; rwa [mul_div_cancel₀ _ h2p.ne'] at this
  have hΩp_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    nlinarith only [h2nΩ_ge1, hp2]
  have hlogp_le_W : Real.log (p : ℝ) ≤ W := by
    dsimp only [W]
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
      have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
      have hBΩ : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω * (B : ℝ) := by nlinarith only [h2nΩ_ge1, hB1_r]
      nlinarith only [hp_pos, hBΩ, show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    have h1 := Real.log_le_log hp_pos hp_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    nlinarith only [h1, hlog2_lt1, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hlogB_le_W : Real.log (B : ℝ) ≤ W := by
    dsimp only [W]
    have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
    have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
      nlinarith only [hB1_r, hΩp_ge, show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    have h1 := Real.log_le_log (by linarith only [hB1_r]) hB_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    nlinarith only [h1, hlog2_lt1, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  -- Step 2: If `V < congDepth n p`, trivial!
  by_cases hVk : V < congDepth n p
  · have hk0_le : (congDepth n p : ℝ) * Real.log (p : ℝ) ≤ 105 * W := by
      have hn_le_W : (n : ℝ) ≤ W := by dsimp only [W]; linarith only [hlog_arg_nn]
      unfold congDepth; split_ifs with hp5
      · by_cases hle1 : (100 * (n : ℝ)) / Real.log (p : ℝ) ≤ 1
        · have hceil1 : ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
          rw [show max 1 ⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ = 1 by omega]; push_cast; linarith only [hlogp_le_W, hW_ge3]
        · push Not at hle1
          have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (100 * (n : ℝ)) / Real.log (p : ℝ))
          rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne')]
          have hmul := mul_le_mul_of_nonneg_right hceil_lt.le hlogp_pos.le
          rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne', one_mul] at hmul; linarith only [hmul, hn_le_W, hlogp_le_W]
      · have hceil_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (100 * (n : ℝ)) / Real.log (p : ℝ))
        have hmul := mul_le_mul_of_nonneg_right (by push_cast; linarith only [hceil_lt] :
            ((⌈(100 * (n : ℝ)) / Real.log (p : ℝ)⌉₊ + 4 : ℕ) : ℝ) ≤ (100 * (n : ℝ)) / Real.log (p : ℝ) + 5) hlogp_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlogp_pos.ne'] at hmul; linarith only [hmul, hn_le_W, hlogp_le_W]
    have hV_le : (V : ℝ) * Real.log (p : ℝ) ≤ 105 * W :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hVk) hlogp_pos.le) hk0_le
    have h1 : (105 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (255 * n + 95) := by
      calc (105 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 7 * (2 : ℝ) ^ n := by gcongr; norm_num
        _ = (2 : ℝ) ^ (n + 7) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (255 * n + 95) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (105 : ℝ) ≤ (2 : ℝ) ^ (255 * n + 95) * ((p : ℝ) * Ω) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (p : ℝ) * Ω); nlinarith only [this, hΩp_ge]
    have hW3 : W ≤ W ^ 3 := by
      have hW2 : 9 ≤ W ^ 2 := by nlinarith only [hW_ge3]
      nlinarith only [hW_ge3, hW2]
    have h3 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
    have h4 : 105 * W ≤ (2 : ℝ) ^ (255 * n + 95) * ((p : ℝ) * Ω) * W ^ 3 := by nlinarith only [h2, hW3, hW_ge3]
    have h5 : (2 : ℝ) ^ (255 * n + 95) * ((p : ℝ) * Ω) * W ^ 3 ≤
        (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (255 * n + 95) * (p : ℝ) * Ω * W ^ 3)
      linarith only [this]
    linarith only [hV_le, h4, h5]
  -- Step 3: `congDepth n p ≤ V`, find global minimal congruence sublattice!
  push Not at hVk
  have hcop : ∀ i, (q i).Coprime (p ^ congDepth n p) := fun i =>
    (hp.coprime_iff_not_dvd.mpr (hq_p i)).symm.pow_right _
  have hb_mem : b ∈ congLattice p (congDepth n p) q hcop := by
    have hmem := mem_congLattice_of_dvd hcop (dvd_trans (pow_dvd_pow (p : ℤ) hVk) hdvd_disj)
    convert hmem using 1; funext i; dsimp only [b]; omega
  let w : Fin n → ℕ := intWeight q
  have hw : ∀ i, 1 ≤ w i := fun i => intWeight_pos q i
  obtain ⟨r_star, A_star, C_star, hsub, hC_eq, hC1, hC_le, hmin⟩ :=
    exists_global_min_sublattice hn hp hcop hw hb_mem
  by_cases hr1 : r_star = 1
  · -- Rank 1: Direct LTE via `rank_one_padic_val_bound_ge2` (`√n ≤ 2^n`, ZERO `n^n`!)
    subst hr1
    have hdiff_ne_nat : ∏ i : Fin n, q i ^ (b i).toNat ≠ ∏ i : Fin n, q i ^ (-b i).toNat := by
      intro heq_n
      have h1 : ∏ i : Fin n, (q i : ℂ) ^ (b i) = 1 := by
        have hq_ne : ∀ i : Fin n, (q i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
        have hsplit : ∀ i : Fin n, (q i : ℂ) ^ (b i) = (q i : ℂ) ^ (b i).toNat / (q i : ℂ) ^ (-b i).toNat := fun i => by
          conv_lhs => rw [show b i = ((b i).toNat : ℤ) - ((-b i).toNat : ℤ) by omega]
          rw [zpow_sub₀ (hq_ne i), zpow_natCast, zpow_natCast]
        simp_rw [hsplit, Finset.prod_div_distrib]
        have hpos_c : (∏ i : Fin n, (q i : ℂ) ^ (b i).toNat) = ∏ i : Fin n, (q i : ℂ) ^ (-b i).toNat := by
          simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℂ) heq_n
        rw [hpos_c, div_self (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hq_ne i))]
      exact hb_ne (prod_zpow_eq_one_imp_zero hq2 hq_cop b h1)
    have hV_le_mult : V ≤ multiplicity p ((∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs) := by
      have hdvd_nat : p ^ V ∣ (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs := by
        simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd_disj
      have hdiff_ne : (∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs ≠ 0 := fun h0 =>
        hdiff_ne_nat (by exact_mod_cast sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
      exact (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.pos_of_ne_zero hdiff_ne⟩).le_multiplicity_of_pow_dvd hdvd_nat
    obtain ⟨c_int, hc_int⟩ := hsub.2.2.2.2
    have hb_eq_A : (fun i => ((b i).toNat : ℤ) - ((-b i).toNat : ℤ)) = c_int 0 • A_star 0 := by
      funext i; have h1 : ((b i).toNat : ℤ) - ((-b i).toNat : ℤ) = b i := by omega
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1] using congrFun hc_int i
    have hrank1 := rank_one_padic_val_bound_ge2 (B := max 2 B) hp (congDepth_pos n p) (le_max_left 2 B)
      hq2 (fun i => (hp.coprime_iff_not_dvd.mpr (hq_p i)).symm) hcop
      (u := fun i => (b i).toNat) (v := fun i => (-b i).toNat)
      (fun i => le_trans (by omega) (le_trans (hb_B i) (le_max_right 2 B)))
      (fun i => le_trans (by omega) (le_trans (hb_B i) (le_max_right 2 B)))
      (fun i => by omega) hdiff_ne_nat (A := A_star) (g := c_int 0) (hsub.2.2.2.1 0) hb_eq_A
    dsimp only at hrank1; rw [hC_eq] at hrank1
    have hV_bd : (V : ℝ) * Real.log (p : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) + Real.log ((max 2 B : ℕ) : ℝ) := by
      have hV_r : (V : ℝ) ≤ (multiplicity p ((∏ i : Fin n, (q i : ℤ) ^ (b i).toNat - ∏ i : Fin n, (q i : ℤ) ^ (-b i).toNat).natAbs) : ℝ) := by
        exact_mod_cast hV_le_mult
      have hle_r := mul_le_mul_of_nonneg_right hV_r hlogp_pos.le
      linarith only [hle_r, hrank1]
    have hlogmax2B : Real.log ((max 2 B : ℕ) : ℝ) ≤ 1 + W := by
      have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < max 2 B)) (by exact_mod_cast (by omega : max 2 B ≤ 2 * B) : ((max 2 B : ℕ) : ℝ) ≤ 2 * (B : ℝ))
      rw [Real.log_mul (by norm_num) (by linarith only [hB1_r])] at h1; linarith only [h1, hlog2_lt1, hlogB_le_W]
    have hsqrtC_le : Real.sqrt (C_star : ℝ) ≤ 81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω := by
      have h1 : Real.sqrt (C_star : ℝ) ≤ (p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow]; exact_mod_cast hC_le⟩
      have hexp : Real.exp (100 * (n : ℝ)) ≤ (2 : ℝ) ^ (150 * n) := by
        have he2 : Real.exp 2 ≤ 8 := by
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have he3 : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
          nlinarith only [hsq, he3, Real.exp_pos 1]
        calc Real.exp (100 * (n : ℝ)) = Real.exp ((50 * n : ℕ) * (2 : ℝ)) := by push_cast; ring_nf
          _ = (Real.exp 2) ^ (50 * n) := by rw [Real.exp_natCast_mul]
          _ ≤ (8 : ℝ) ^ (50 * n) := pow_le_pow_left₀ (Real.exp_pos 2).le he2 _
          _ = (2 : ℝ) ^ (150 * n) := by rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]; congr 1; ring
      calc Real.sqrt (C_star : ℝ) ≤ (p : ℝ) ^ congDepth n p * (∏ i : Fin n, (w i : ℝ)) := h1
        _ ≤ (81 * Real.exp (100 * (n : ℝ)) * (p : ℝ)) * ((4 : ℝ) ^ n * Ω) :=
            mul_le_mul (pow_congDepth_le hp) (prod_intWeight_le_ge2 hq2) (by positivity) (by positivity)
        _ ≤ (81 * (2 : ℝ) ^ (150 * n) * (p : ℝ)) * ((2 : ℝ) ^ (2 * n) * Ω) := by
            rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]]; gcongr
        _ = 81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω := by
            have : (2 : ℝ) ^ (150 * n) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (152 * n) := by rw [← pow_add]; congr 1; omega
            linear_combination (81 * (p : ℝ) * Ω) * this
    have hsqrtn : Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hn1]
      exact le_trans h1 (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
    have hterm1 : 2 * Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) ≤
        (2 : ℝ) ^ (255 * n + 94) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have h162 : (162 : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ (152 * n) ≤ (2 : ℝ) ^ (255 * n + 94) := by
        calc (162 : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ (152 * n) ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ n * (2 : ℝ) ^ (152 * n) := by gcongr; norm_num
          _ = (2 : ℝ) ^ (153 * n + 8) := by rw [← pow_add, ← pow_add]; congr 1; omega
          _ ≤ (2 : ℝ) ^ (255 * n + 94) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hLn1 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
      have hW1 : (1 : ℝ) ≤ W ^ 3 := one_le_pow₀ (by linarith only [hW_ge3])
      calc 2 * Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ)
          ≤ 2 * (2 : ℝ) ^ n * (81 * (2 : ℝ) ^ (152 * n) * (p : ℝ) * Ω) := by gcongr
        _ = (162 * (2 : ℝ) ^ n * (2 : ℝ) ^ (152 * n)) * 1 * (p : ℝ) * Ω * 1 := by ring
        _ ≤ (2 : ℝ) ^ (255 * n + 94) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by gcongr
    have hterm2 : 1 + W ≤ (2 : ℝ) ^ (255 * n + 94) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (255 * n + 94) * ((p : ℝ) * Ω) := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n ≤ 255 * n + 94))
          (by positivity : (0 : ℝ) ≤ (p : ℝ) * Ω)
        linarith only [this, hΩp_ge]
      have hW3 : 1 + W ≤ W ^ 3 := by
        have hW2 : 9 ≤ W ^ 2 := by nlinarith only [hW_ge3]
        nlinarith only [hW_ge3, hW2]
      have hLn1 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
      have h3 : 1 + W ≤ (2 : ℝ) ^ (255 * n + 94) * ((p : ℝ) * Ω) * W ^ 3 := by nlinarith only [h2, hW3, hW_ge3]
      have h4 := mul_le_mul_of_nonneg_left hLn1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (255 * n + 94) * (p : ℝ) * Ω * W ^ 3)
      linarith only [h3, h4]
    have h2eq : (2 : ℝ) ^ (255 * n + 94) + (2 : ℝ) ^ (255 * n + 94) = (2 : ℝ) ^ (255 * n + 95) := by
      rw [show (2 : ℝ) ^ (255 * n + 95) = (2 : ℝ) ^ (255 * n + 94) * 2 by rw [← pow_succ]]; ring
    have hsum_eq : (2 : ℝ) ^ (255 * n + 94) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 +
        (2 : ℝ) ^ (255 * n + 94) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 =
        (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      linear_combination ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3) * h2eq
    linarith only [hV_bd, hlogmax2B, hterm1, hterm2, hsum_eq]
  · -- Rank `2 ≤ r_star ≤ n`: direct corollary of `sharp_c_exp_padic_n_log_baker`!
    have hr2 : 2 ≤ r_star := by have := hsub.1; omega
    have hn2 : 2 ≤ n := le_trans hr2 hsub.2.1
    have hsharp := sharp_c_exp_padic_n_log_baker hn2 hp hprime hinj hq_p huv hdvd
    dsimp only at hsharp
    have hW_ge4 : 4 ≤ W := by
      dsimp only [W]; have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith only [hlog_arg_nn, hn2_r]
    have hlogp_ge_half : (1 : ℝ) / 2 ≤ Real.log (p : ℝ) :=
      le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le))
    have hinv_le2 : 1 / Real.log (p : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hlogp_pos]; linarith only [hlogp_ge_half]
    have hfactor : (1 / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) ≤ 4 * W ^ 3 := by
      have h1 : 1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2 ≤ 1 + 4 * W ^ 2 := by
        have hsq : 1 / (Real.log (p : ℝ)) ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (pow_pos hlogp_pos 2)]
          have : (1 : ℝ) / 4 ≤ (Real.log (p : ℝ)) ^ 2 := by nlinarith only [hlogp_ge_half]
          linarith only [this]
        have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg W)
        have hrew : W ^ 2 * (1 / (Real.log (p : ℝ)) ^ 2) = W ^ 2 / (Real.log (p : ℝ)) ^ 2 := by ring
        linarith only [hmul, hrew]
      have h2 : (1 / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) ≤ 2 * (1 + 4 * W ^ 2) :=
        mul_le_mul hinv_le2 h1 (by positivity) (by positivity)
      have hW2_16 : 16 ≤ W ^ 2 := by nlinarith only [hW_ge4]
      nlinarith only [h2, hW_ge4, hW2_16]
    have hterm1 : (2 : ℝ) ^ (251 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
          ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) ≤
        (2 : ℝ) ^ (255 * n + 94) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have hrew : ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2) =
          (p : ℝ) * Ω * ((1 / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2)) := by ring
      have hpow : (2 : ℝ) ^ (251 * n + 95) * 4 ≤ (2 : ℝ) ^ (255 * n + 94) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ (251 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
            ((p : ℝ) * Ω / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2)
          = (2 : ℝ) ^ (251 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              ((p : ℝ) * Ω * ((1 / Real.log (p : ℝ)) * (1 + W ^ 2 / (Real.log (p : ℝ)) ^ 2))) := by
                rw [mul_assoc, hrew]
        _ ≤ (2 : ℝ) ^ (251 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
              ((p : ℝ) * Ω * (4 * W ^ 3)) := by gcongr
        _ = ((2 : ℝ) ^ (251 * n + 95) * 4) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by ring
        _ ≤ (2 : ℝ) ^ (255 * n + 94) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by gcongr
    have hterm2 : 105 * W ≤ (2 : ℝ) ^ (255 * n + 94) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      have h1 : (105 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (255 * n + 94) := by
        calc (105 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 7 * (2 : ℝ) ^ n := by gcongr; norm_num
          _ = (2 : ℝ) ^ (n + 7) := by rw [← pow_add]; congr 1; omega
          _ ≤ (2 : ℝ) ^ (255 * n + 94) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (105 : ℝ) ≤ (2 : ℝ) ^ (255 * n + 94) * ((p : ℝ) * Ω) := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (p : ℝ) * Ω); nlinarith only [this, hΩp_ge]
      have hW3 : W ≤ W ^ 3 := by
        have hW2 : 16 ≤ W ^ 2 := by nlinarith only [hW_ge4]
        nlinarith only [hW_ge4, hW2]
      have hLn1 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
      have h3 : 105 * W ≤ (2 : ℝ) ^ (255 * n + 94) * ((p : ℝ) * Ω) * W ^ 3 := by nlinarith only [h2, hW3, hW_ge4]
      have h4 := mul_le_mul_of_nonneg_left hLn1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (255 * n + 94) * (p : ℝ) * Ω * W ^ 3)
      linarith only [h3, h4]
    have h2eq : (2 : ℝ) ^ (255 * n + 94) + (2 : ℝ) ^ (255 * n + 94) = (2 : ℝ) ^ (255 * n + 95) := by
      rw [show (2 : ℝ) ^ (255 * n + 95) = (2 : ℝ) ^ (255 * n + 94) * 2 by rw [← pow_succ]]; ring
    have hsum_eq : (2 : ℝ) ^ (255 * n + 94) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 +
        (2 : ℝ) ^ (255 * n + 94) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 =
        (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
      linear_combination ((Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3) * h2eq
    linarith only [hsharp, hterm1, hterm2, hsum_eq]

/-- **주 정리 48.16 (`c_exp_padic_n_log_baker_sum` — 합(`+`) 버전의 무-$n^n$ 전역 $p$-진 Baker 정리)**:
`(p : ℤ)^V ∣ ∏ q_i^{u_i} + ∏ q_i^{v_i}`에 대해 제곱차 트릭으로 동일한 무-$n^n$ 전역 상계를 증명한다! -/
theorem c_exp_padic_n_log_baker_sum {n p V : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hq_p : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ}
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i))) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u i : ℤ) - (v i : ℤ)).natAbs)
    let W : ℝ := Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    (V : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by
  intro Ω B W
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hprime i).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => Real.log_pos (by have := hq2 i; exact_mod_cast (by omega : 1 < q i))
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hΩ_ge : (1 : ℝ) / (2 : ℝ) ^ n ≤ Ω := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ n = ∏ _i : Fin n, ((1 : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
    rw [h1]; dsimp only [Ω]; gcongr with i _; exact le_trans hlog2_ge (Real.log_le_log (by norm_num) (by exact_mod_cast hq2 i))
  have hlog_arg_nn : 0 ≤ Real.log ((p : ℝ) * Ω * (B : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * (B : ℝ) := by positivity
    linarith only [hnn]
  have hW_ge3 : 3 ≤ W := by
    dsimp only [W]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [hlog_arg_nn, hn1]
  have hLn_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [hn1, Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  by_cases huv : u = v
  · subst huv
    have hdvd2 : (p : ℤ) ^ V ∣ (2 : ℤ) := by
      rw [show (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (u i)) = 2 * ∏ i : Fin n, (q i : ℤ) ^ (u i) by ring] at hdvd
      have hcop_u : IsCoprime ((p : ℤ) ^ V) (∏ i : Fin n, (q i : ℤ) ^ (u i)) := by
        have hcop_nat : (p ^ V).Coprime (∏ i : Fin n, q i ^ u i) :=
          Nat.Coprime.prod_right fun i _ => ((hp.coprime_iff_not_dvd.mpr (hq_p i)).pow_left V).pow_right (u i)
        simpa only [Nat.cast_pow, Nat.cast_prod] using (Nat.isCoprime_iff_coprime (m := p ^ V) (n := ∏ i : Fin n, q i ^ u i)).mpr hcop_nat
      exact hcop_u.dvd_of_dvd_mul_right hdvd
    have hpV_le2 : p ^ V ≤ 2 := by
      have hdvd2_nat : p ^ V ∣ 2 := by
        simpa [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd2
      exact Nat.le_of_dvd (by norm_num) hdvd2_nat
    have hVlog_le : (V : ℝ) * Real.log (p : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_log (pow_pos hp_pos V) (by exact_mod_cast hpV_le2 : (p : ℝ) ^ V ≤ 2); rwa [Real.log_pow] at h
    have hΩp : (1 : ℝ) ≤ (2 : ℝ) ^ n * ((p : ℝ) * Ω) := by
      have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hΩ1 : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
        have := mul_le_mul_of_nonneg_left hΩ_ge h2p.le
        rwa [mul_div_cancel₀ _ h2p.ne'] at this
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      nlinarith only [hΩ1, hp2]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (255 * n + 105) * ((p : ℝ) * Ω) := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : n ≤ 255 * n + 105))
        (by positivity : (0 : ℝ) ≤ (p : ℝ) * Ω)
      linarith only [this, hΩp]
    have h3 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * W ^ 3 := by
      have ha : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
      have hb : (1 : ℝ) ≤ W ^ 3 := one_le_pow₀ (by linarith only [hW_ge3])
      nlinarith only [ha, hb]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (255 * n + 105) * (p : ℝ) * Ω)
    linarith only [hVlog_le, hlog2_lt1, h2, h4]
  · let u2 : Fin n → ℕ := fun i => 2 * u i
    let v2 : Fin n → ℕ := fun i => 2 * v i
    have hu2v2 : u2 ≠ v2 := fun h => huv (funext fun i => by have := congrFun h i; dsimp only [u2, v2] at this; omega)
    have hdvd2 : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (q i : ℤ) ^ (u2 i) - ∏ i : Fin n, (q i : ℤ) ^ (v2 i)) := by
      have hrew : (∏ i : Fin n, (q i : ℤ) ^ (u2 i) - ∏ i : Fin n, (q i : ℤ) ^ (v2 i)) =
          (∏ i : Fin n, (q i : ℤ) ^ (u i) + ∏ i : Fin n, (q i : ℤ) ^ (v i)) *
          (∏ i : Fin n, (q i : ℤ) ^ (u i) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) := by
        have hsq : ∀ w : Fin n → ℕ, (∏ i : Fin n, (q i : ℤ) ^ (2 * w i)) = (∏ i : Fin n, (q i : ℤ) ^ (w i)) ^ 2 := fun w => by
          rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
        dsimp only [u2, v2]; rw [hsq u, hsq v]; ring
      rw [hrew]; exact dvd_mul_of_dvd_left hdvd _
    have hmain := c_exp_padic_n_log_baker hn hp hprime hinj hq_p hu2v2 hdvd2
    dsimp only at hmain
    let B2 : ℕ := max 1 (Finset.univ.sup fun i : Fin n => ((u2 i : ℤ) - (v2 i : ℤ)).natAbs)
    let W2 : ℝ := Real.log ((p : ℝ) * Ω * (B2 : ℝ) + 2) + (n : ℝ) + 2
    have hB2_le : B2 ≤ 2 * B := by
      dsimp only [B2, B]; refine max_le (by omega) (Finset.sup_le fun i _ => ?_)
      have h1 : ((u2 i : ℤ) - (v2 i : ℤ)).natAbs = 2 * ((u i : ℤ) - (v i : ℤ)).natAbs := by
        dsimp only [u2, v2]
        rw [show ((2 * u i : ℕ) : ℤ) - ((2 * v i : ℕ) : ℤ) = 2 * ((u i : ℤ) - (v i : ℤ)) by push_cast; ring, Int.natAbs_mul]; rfl
      rw [h1]; exact Nat.mul_le_mul_left 2 (le_trans (Finset.le_sup (f := fun j : Fin n => ((u j : ℤ) - (v j : ℤ)).natAbs) (Finset.mem_univ i)) (le_max_right 1 _))
    have hW2_le : W2 ≤ 2 * W := by
      have harg : (p : ℝ) * Ω * (B2 : ℝ) + 2 ≤ 2 * ((p : ℝ) * Ω * (B : ℝ) + 2) := by
        have hB2r : (B2 : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hB2_le
        nlinarith only [hB2r, show 0 ≤ (p : ℝ) * Ω by positivity]
      have hlog := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog
      dsimp only [W2, W] at *; linarith only [hlog, hlog2_lt1, hW_ge3]
    have hW2_pow : W2 ^ 3 ≤ 8 * W ^ 3 := by
      have hW2_nn : 0 ≤ W2 := by
        dsimp only [W2]
        have h1 : 0 ≤ Real.log ((p : ℝ) * Ω * (B2 : ℝ) + 2) := Real.log_nonneg (by nlinarith only [show (0 : ℝ) ≤ (p : ℝ) * Ω * (B2 : ℝ) by positivity])
        linarith only [h1, Nat.cast_nonneg (α := ℝ) n]
      calc W2 ^ 3 ≤ (2 * W) ^ 3 := pow_le_pow_left₀ hW2_nn hW2_le 3
        _ = 8 * W ^ 3 := by ring
    have h8 : (2 : ℝ) ^ (255 * n + 95) * 8 ≤ (2 : ℝ) ^ (255 * n + 105) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc (V : ℝ) * Real.log (p : ℝ)
        ≤ (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W2 ^ 3 := hmain
      _ ≤ (2 : ℝ) ^ (255 * n + 95) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * (8 * W ^ 3) := by gcongr
      _ = ((2 : ℝ) ^ (255 * n + 95) * 8) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ (255 * n + 105) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * (p : ℝ) * Ω * W ^ 3 := by gcongr

end CExpPadicMain

end AbcResearch





