import Mathlib
import AbcResearch.Baker.ZeroLogBNArchimedeanBaker
import AbcResearch.Core.BesicovitchAndHermite

/-!
# 모듈 45: 반복 Kummer–Besicovitch 반감(Halving)에 의한 무-$n^n$ 전역 아르키메데스 Baker 정리 (`CExpArchimedeanBaker`)

이 모듈은 모듈 43 (`ZeroLogBNArchimedeanBaker.lean`)의 $n^n$ 손실을 **반복 Kummer–Besicovitch 반감
(Iterated Kummer–Besicovitch Halving)** 엔진으로 완전히 소거하여,
임의의 $n \ge 1$개의 서로 다른 소수 $q_0, \dots, q_{n-1}$에 대해
$$\exp\!\left(-2^{450 n + 130} \cdot (\log(n + 2))^{4 n} \cdot \Omega \cdot W^3\right)
  \le \left|\sum_{i : \operatorname{Fin} n} b_i \log q_i\right|$$
($n^n$ 인자 완전 제거!)를 `sorry`, `admit`, 커스텀 `axiom` 없이 무조건부로 증명한다.

## 핵심 수학적 아이디어
1. **최소 부분격자의 2-포화성 (`min_sublattice_two_saturated`)**:
   전역 최소 부분격자 $\Lambda_* = \mathbb{Z}\text{-rowspan}(A_*)$가 $2 v \in \Lambda_* \Rightarrow v \in \Lambda_*$를
   만족함을 초등 행렬식 $\det M = 1/2$ ($\Rightarrow \text{covol}^2$가 $1/4$배)로 20줄 안에 증명한다.
2. **차분 불변량 ($2^k \nu - z_k \in S_0$, $z_k = 0 \lor -z_k \in S_0$)**:
   매 반감 단계 $\nu' = (\nu - \nu_k) / 2$마다 정수 중심 이동 $z_{k+1} = z_k - 2^k \nu_k$를 추적하면
   $-z_{k+1} = 2^k \nu_k - z_k \in S_0$ 및 $2^{k+1} \nu' - z_{k+1} = 2^k \nu - z_k \in S_0$가
   귀납적으로 보존된다! 따라서 모든 라운드 $k$에서:
   - 가중 유클리드 반지름이 정확히 절반으로 축소 (`‖ν‖_w ≤ 2 R_0 / 2^k`),
   - $2^k \nu = (2^k \nu - z_k) - (-z_k)$는 항상 $S_0 \cup \{0\}$ 두 원소의 차이이므로
     모든 해석 파라미터 ($W_{\text{shift}}, \varepsilon_{\text{slab}}, \delta_{\text{err}}, E_{\max}$)가
     $2^k$와 무관하게 상수배 `2`로 균일하게 유지된다!
3. **반복 Kummer–Besicovitch 반감 (`archimedean_kummer_halving_step`)**:
   라운드 $k$에서 $R_{\text{step}} = n + 2$회 Phase-1 배가($H_{\text{big}} = 2^{n+2} H_0$) 후
   반정수점 $t = 2 s + 2^{-k}$ ($0 \le s < H_0$)에서 Hermite 보간을 적용하고
   `besicovitch_norm_ge_one` ($\mathbb{Q}(\sqrt{q_0}, \dots, \sqrt{q_{n-1}})$ 노름 하계)과 충돌시키면,
   모든 홀짝성 클래스 $\nu \bmod 2$가 개별적으로 소멸한다. 비영 클래스를 택해 이동·반감하고
   이항 역전(binomial inversion)으로 다중도 조건을 복원한다.
4. **최종 토러스 충돌 (`c_exp_archimedean_n_log_baker`)**:
   $K = \lceil \log_2(16(r_* + 1)) \rceil = O(\log n)$회 반감 후 반지름이 $U / \sqrt{r_* + 1}$ 이하로
   축소되어 `weighted_torus_multiplicity_estimate`에서 $D_0 \le 2 U$가 성립하며,
   Case 1과 Case 2 모두에서 $n^n$ 인자가 **완벽히 소거**된다!
-/

namespace AbcResearch

open Finset Matrix

/-! ## Section 1: 전역 최소 부분격자의 2-포화성 (`min_sublattice_two_saturated`) -/

section LatticeSaturation

/-- **보조정리 45.1**: 단위행렬의 한 행 `u₀`를 임의 벡터 `f`로 교체한 행렬의 행렬식은 정확히 `f u₀`이다. -/
private lemma det_updateRow_one {r : ℕ} (u₀ : Fin r) (f : Fin r → ℚ) :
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
        have hi_ne : i ≠ u₀ := fun h => hne' (by rw [hsi, h])
        -- `σ⁻¹ i ≠ u₀` is not needed; since `σ j = j` for all `j` with `σ j ≠ u₀`,
        -- we have `σ (σ⁻¹ i) = i ≠ u₀`? No, consider `j` with `σ j = i`!
        let j : Fin r := σ.symm i
        have hσj : σ j = i := σ.apply_symm_apply i
        have hσj_ne : σ j ≠ u₀ := by rwa [hσj]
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

/-- **정리 45.2 (`min_sublattice_two_saturated` — 전역 최소 부분격자의 2-포화성)**:
`A_star`가 가중 공체적 제곱 `C_star = weightedCovolSq w A_star ≥ 1`을 최소화하면,
격자 $\Lambda_* = \mathbb{Z}\text{-rowspan}(A_*)$는 2-포화(2-saturated)되어 있다:
`2 • v ∈ Λ_* → v ∈ Λ_*`! -/
theorem min_sublattice_two_saturated {n r_star : ℕ}
    (hr1 : 1 ≤ r_star) (hrn : r_star ≤ n)
    {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {b : Fin n → ℤ}
    {A_star : Matrix (Fin r_star) (Fin n) ℤ} {C_star : ℕ}
    (hA_ind : LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)))
    (hb_span : ∃ c : Fin r_star → ℤ, b = ∑ u : Fin r_star, c u • A_star u)
    (hC_eq : C_star = weightedCovolSq w A_star)
    (hC1 : 1 ≤ C_star)
    (hmin : ∀ (j : ℕ) (A' : Matrix (Fin j) (Fin n) ℤ),
      1 ≤ j → j ≤ n →
      LinearIndependent ℚ (fun a : Fin j => fun i : Fin n => (A' a i : ℚ)) →
      (∃ q' : Fin j → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ a : Fin j, q' a * (A' a i : ℚ)) →
      C_star ≤ weightedCovolSq w A') :
    ∀ v : Fin n → ℤ, (∃ c : Fin r_star → ℤ, (2 : ℤ) • v = c ᵥ* A_star) →
      ∃ c' : Fin r_star → ℤ, v = c' ᵥ* A_star := by
  classical
  rintro v ⟨c, hc⟩
  let q_vec : Fin r_star → ℤ := fun u => c u / 2
  let r_vec : Fin r_star → ℤ := fun u => c u % 2
  have hcr : ∀ u, c u = 2 * q_vec u + r_vec u := fun u => by
    dsimp only [q_vec, r_vec]; omega
  by_cases hr0 : ∀ u : Fin r_star, r_vec u = 0
  · refine ⟨q_vec, ?_⟩
    funext i
    have hi := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct] at hi ⊢
    have hsum : ∑ u : Fin r_star, c u * A_star u i = 2 * ∑ u : Fin r_star, q_vec u * A_star u i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hcr u, hr0 u, add_zero]; ring
    linarith only [hi, hsum]
  · exfalso
    push_neg at hr0
    rcases hr0 with ⟨u₀, hu₀_ne⟩
    have hu₀_eq1 : r_vec u₀ = 1 := by
      dsimp only [r_vec] at hu₀_ne ⊢; omega
    let v' : Fin n → ℤ := fun i => v i - (q_vec ᵥ* A_star) i
    have hv'_2 : ∀ i : Fin n, 2 * v' i = (r_vec ᵥ* A_star) i := fun i => by
      have hi := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, v'] at hi ⊢
      have hsum : ∑ u : Fin r_star, c u * A_star u i =
          2 * (∑ u : Fin r_star, q_vec u * A_star u i) + ∑ u : Fin r_star, r_vec u * A_star u i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hcr u]; ring
      linarith only [hi, hsum]
    let A' : Matrix (Fin r_star) (Fin n) ℤ := A_star.updateRow u₀ v'
    let M : Matrix (Fin r_star) (Fin r_star) ℚ :=
      (1 : Matrix (Fin r_star) (Fin r_star) ℚ).updateRow u₀ (fun u => (r_vec u : ℚ) / 2)
    have hM_det : M.det = (1 : ℚ) / 2 := by
      dsimp only [M]
      rw [det_updateRow_one, hu₀_eq1, Int.cast_one]
    have hM_det_ne : M.det ≠ 0 := by rw [hM_det]; norm_num
    have hA'_eq : A'.map (Int.cast : ℤ → ℚ) = M * A_star.map (Int.cast : ℤ → ℚ) := by
      ext u i
      simp only [Matrix.map_apply, Matrix.mul_apply, A', M]
      by_cases hu : u = u₀
      · subst hu
        simp only [Matrix.updateRow_self]
        have h2 : (2 : ℚ) * (v' i : ℚ) = ∑ k : Fin r_star, (r_vec k : ℚ) * (A_star k i : ℚ) := by
          have := congrArg (Int.cast : ℤ → ℚ) (hv'_2 i)
          simpa [Matrix.vecMul, dotProduct] using this
        have hsum_div : ∑ k : Fin r_star, ((r_vec k : ℚ) / 2) * (A_star k i : ℚ) =
            (∑ k : Fin r_star, (r_vec k : ℚ) * (A_star k i : ℚ)) / 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_div, ← h2]; ring
      · simp only [Matrix.updateRow_ne hu, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    -- `M` is invertible over `ℚ`!
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det_ne
    let Minv : Matrix (Fin r_star) (Fin r_star) ℚ := M⁻¹
    have hMinv_mul : Minv * M = 1 := Matrix.nonsing_inv_mul M hM_unit
    have hmul_Minv : M * Minv = 1 := Matrix.mul_nonsing_inv M hM_unit
    -- 1) Linear independence of rows of `A'` over `ℚ`!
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
    -- 2) `b ∈ rowspan_ℚ(A')`!
    have hb_A' : ∃ q' : Fin r_star → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ a : Fin r_star, q' a * (A' a i : ℚ) := by
      rcases hb_span with ⟨cb, hcb⟩
      let cbQ : Fin r_star → ℚ := fun u => (cb u : ℚ)
      refine ⟨cbQ ᵥ* Minv, fun i => ?_⟩
      have hbi : (b i : ℚ) = (cbQ ᵥ* A_star.map (Int.cast : ℤ → ℚ)) i := by
        have hi := congrFun hcb i
        have hq := congrArg (Int.cast : ℤ → ℚ) hi
        simpa [Matrix.vecMul, dotProduct, cbQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hq
      have hrew : (cbQ ᵥ* Minv) ᵥ* A'.map (Int.cast : ℤ → ℚ) = cbQ ᵥ* A_star.map (Int.cast : ℤ → ℚ) := by
        rw [hA'_eq, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hMinv_mul, Matrix.one_mul]
      rw [hbi, ← hrew]
      simp [Matrix.vecMul, dotProduct]
    -- 3) Compute `(weightedGram w A').det = (1/4) * (weightedGram w A_star).det`!
    let W_mat : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun i => ((w i : ℚ) ^ 2))
    have hgram_eq : ∀ (B : Matrix (Fin r_star) (Fin n) ℤ),
        (weightedGram w B).map (Int.cast : ℤ → ℚ) =
          B.map (Int.cast : ℤ → ℚ) * W_mat * (B.map (Int.cast : ℤ → ℚ))ᵀ := fun B => by
      ext u₁ u₂
      simp only [weightedGram, weightedMat, Matrix.of_apply, Matrix.map_apply, Matrix.mul_apply,
        Matrix.transpose_apply, W_mat, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      push_cast
      refine Finset.sum_congr rfl fun i _ => by ring
    have hgram_A' : (weightedGram w A').map (Int.cast : ℤ → ℚ) =
        M * (weightedGram w A_star).map (Int.cast : ℤ → ℚ) * Mᵀ := by
      rw [hgram_eq A', hgram_eq A_star, hA'_eq, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have hdet_eq : ((weightedGram w A').det : ℚ) = (1 / 4 : ℚ) * ((weightedGram w A_star).det : ℚ) := by
      have h1 := congrArg Matrix.det hgram_A'
      have hmap1 : ((weightedGram w A').map (Int.cast : ℤ → ℚ)).det = ((weightedGram w A').det : ℚ) :=
        (RingHom.map_det (Int.castRingHom ℚ) (weightedGram w A')).symm
      have hmap2 : ((weightedGram w A_star).map (Int.cast : ℤ → ℚ)).det = ((weightedGram w A_star).det : ℚ) :=
        (RingHom.map_det (Int.castRingHom ℚ) (weightedGram w A_star)).symm
      rw [hmap1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hmap2, hM_det] at h1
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
    have hcovol_rel : 4 * weightedCovolSq w A' = C_star := by
      rw [hC_eq]
      dsimp only [weightedCovolSq]
      have hq : (4 : ℚ) * ((weightedGram w A').det : ℚ) = ((weightedGram w A_star).det : ℚ) := by
        linarith only [hdet_eq]
      have hz : 4 * (weightedGram w A').det = (weightedGram w A_star).det := by exact_mod_cast hq
      omega
    have hC_le' := hmin r_star A' hr1 hrn hA'_ind hb_A'
    omega

end LatticeSaturation

/-! ## Section 2: 선형 소행렬 좌표 (`exists_archimedean_minor_coords_linear`) -/

section LinearMinorCoords

/-- **정리 45.3 (`exists_archimedean_minor_coords_linear`)**:
`exists_archimedean_minor_coords`의 선형성 강화판: `etaLat`이 $\mathbb{Z}^n$ 전체에서 명시적 $\mathbb{Z}$-선형
(`etaLat (x + y) = etaLat x + etaLat y`, `etaLat (m • x) = m * etaLat x`)이며,
`tildeAlpha lam = ∑ j, β j * (etaLat lam j : ℝ)` 역시 $\mathbb{Z}$-선형이다! -/
theorem exists_archimedean_minor_coords_linear {n r_star B : ℕ}
    (hr2 : 2 ≤ r_star) (hrn : r_star ≤ n) (hB1 : 1 ≤ B)
    {q : Fin n → ℕ}
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hA_ind : LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)))
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) (hb_B : ∀ i : Fin n, (b i).natAbs ≤ B)
    (hb_span : ∃ c : Fin r_star → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ)) :
    ∃ (etaLat : (Fin n → ℤ) → Fin (r_star - 1) → ℤ)
      (tildeAlpha : (Fin n → ℤ) → ℝ)
      (β : Fin (r_star - 1) → ℝ),
      (∀ x y j, etaLat (x + y) j = etaLat x j + etaLat y j) ∧
      (∀ (m : ℤ) x j, etaLat (m • x) j = m * etaLat x j) ∧
      (∀ lam : Fin n → ℤ, tildeAlpha lam = ∑ j : Fin (r_star - 1), β j * (etaLat lam j : ℝ)) ∧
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
  let M_Q : Matrix (Fin r_star) (Fin n) ℚ := Matrix.of fun u i => (A_star u i : ℚ)
  have hcol_span : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i : Fin n => fun u : Fin r_star => M_Q u i))) =
      r_star := by
    have hrow_rank : M_Q.rank = r_star := by
      rw [← Matrix.rank_transpose, ← Matrix.finrank_span_range_col]
      have hcolT : M_Qᵀ.col = (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)) := rfl
      rw [hcolT, finrank_span_eq_card hA_ind, Fintype.card_fin]
    have hcolM : (fun i : Fin n => fun u : Fin r_star => M_Q u i) = M_Q.col := rfl
    rw [hcolM, Matrix.finrank_span_range_col, hrow_rank]
  obtain ⟨I_col, hI_sub, hI_span, hI_ind⟩ :=
    exists_linearIndependent ℚ (Set.range (fun i : Fin n => fun u : Fin r_star => M_Q u i))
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
  let B_adj : Matrix (Fin r_star) (Fin r_star) ℤ := A₀.adjugate
  have hA₀_Badj : A₀ * B_adj = D₀ • (1 : Matrix (Fin r_star) (Fin r_star) ℤ) :=
    Matrix.mul_adjugate A₀
  rcases hb_span with ⟨qb, hqb⟩
  have hex_a₀ : ∃ a₀ : Fin r_star, b (f₀ a₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hqb_zero : ∀ u : Fin r_star, qb u = 0 := by
      have hmul0 : ∀ a : Fin r_star, ∑ u : Fin r_star, qb u * (A₀ u a : ℚ) = 0 := fun a => by
        have h1 := hqb (f₀ a); rw [hall a, Int.cast_zero] at h1; exact h1.symm
      have hA₀_row_ind : LinearIndependent ℚ (fun u : Fin r_star => fun a : Fin r_star => (A₀ u a : ℚ)) := by
        have hdetQ : (A₀.map (Int.castRingHom ℚ)).det ≠ 0 := by
          have hcast : (A₀.map (Int.castRingHom ℚ)).det = (D₀ : ℚ) :=
            (RingHom.map_det (Int.castRingHom ℚ) A₀).symm
          rw [hcast]; exact Int.cast_ne_zero.mpr hD₀_ne
        exact Matrix.linearIndependent_row_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetQ))
      exact Fintype.linearIndependent_iff.mp hA₀_row_ind qb (by
        funext a; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hmul0 a)
    apply hb_ne; funext i
    have hi := hqb i
    simp_rw [hqb_zero, zero_mul, Finset.sum_const_zero] at hi
    exact Int.cast_eq_zero.mp hi
  rcases hex_a₀ with ⟨a₀, ha₀_ne⟩
  let d : ℕ := r_star - 1
  have hr_eq : d + 1 = r_star := by omega
  let e_r : Fin (d + 1) ≃ Fin r_star := finCongr hr_eq
  let a₀' : Fin (d + 1) := e_r.symm a₀
  let idx : Fin d → Fin r_star := fun j => e_r (a₀'.succAbove j)
  have hsum_avoid : ∀ {R : Type} [AddCommMonoid R] (g : Fin r_star → R), g a₀ = 0 →
      ∑ j : Fin d, g (idx j) = ∑ a : Fin r_star, g a := by
    intro R _ g hg0
    rw [← Equiv.sum_comp e_r g, Fin.sum_univ_succAbove _ a₀']
    have ha : e_r a₀' = a₀ := e_r.apply_symm_apply a₀
    rw [ha, hg0, zero_add]
  let etaLat : (Fin n → ℤ) → Fin d → ℤ := fun lam j =>
    b (f₀ a₀) * lam (f₀ (idx j)) - b (f₀ (idx j)) * lam (f₀ a₀)
  have hadj_id : ∀ {R : Type} [CommRing R] (v : Fin n → R) (y : Fin n → R) (c : Fin r_star → R),
      (∀ i : Fin n, y i = ∑ u : Fin r_star, c u * (A_star u i : R)) →
      ∑ a : Fin r_star, y (f₀ a) *
          (∑ u : Fin r_star, (B_adj a u : R) * ∑ i : Fin n, (A_star u i : R) * v i) =
        (D₀ : R) * ∑ i : Fin n, y i * v i := by
    intro R _ v y c hy
    have hRHS : (D₀ : R) * ∑ i : Fin n, y i * v i =
        ∑ u : Fin r_star, c u * (D₀ : R) * ∑ i : Fin n, (A_star u i : R) * v i := by
      simp_rw [hy, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    have hLHS : ∑ a : Fin r_star, y (f₀ a) *
          (∑ u : Fin r_star, (B_adj a u : R) * ∑ i : Fin n, (A_star u i : R) * v i) =
        ∑ u : Fin r_star, (∑ u' : Fin r_star, c u' * (∑ a : Fin r_star, (A₀ u' a : R) * (B_adj a u : R))) *
          ∑ i : Fin n, (A_star u i : R) * v i := by
      have h1 : ∀ a : Fin r_star, y (f₀ a) *
            (∑ u : Fin r_star, (B_adj a u : R) * ∑ i : Fin n, (A_star u i : R) * v i) =
          ∑ u : Fin r_star, ∑ u' : Fin r_star,
            (c u' * (A₀ u' a : R) * (B_adj a u : R)) * ∑ i : Fin n, (A_star u i : R) * v i := fun a => by
        rw [hy (f₀ a), Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u' _ => by dsimp only [A₀]; simp only [Matrix.submatrix_apply, id_eq]; ring
      simp_rw [h1, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hAB_entry : ∀ u' u : Fin r_star,
        ∑ a : Fin r_star, (A₀ u' a : R) * (B_adj a u : R) = if u' = u then (D₀ : R) else 0 := by
      intro u' u
      have h1 := congrFun (congrFun hA₀_Badj u') u
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
      have h2 := congrArg (Int.cast : ℤ → R) h1
      simpa only [Int.cast_sum, Int.cast_mul, mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_zero] using h2
    rw [hRHS, hLHS]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [hAB_entry, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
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
      (fun i => by simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul])
    have hb_id := hadj_id L (fun i => (b i : ℝ)) (fun u => (qb u : ℝ)) (fun i => by
      have hi := congrArg (Rat.cast : ℚ → ℝ) (hqb i); simpa using hi)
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
      rw [Finset.sum_congr rfl fun j _ => hrew_j j, hfull]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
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
  refine ⟨etaLat, tildeAlpha, β, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro x y j; dsimp only [etaLat]; simp only [Pi.add_apply]; ring
  · intro m x j; dsimp only [etaLat]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro lam R_int hspan hlam_R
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
  · intro lam R_int hlam_R j
    dsimp only [etaLat]
    have h1 : |b (f₀ a₀)| ≤ (B : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb_B (f₀ a₀)
    have h2 : |b (f₀ (idx j))| ≤ (B : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hb_B (f₀ (idx j))
    have h3 : |lam (f₀ (idx j))| ≤ (R_int : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hlam_R (f₀ (idx j))
    have h4 : |lam (f₀ a₀)| ≤ (R_int : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hlam_R (f₀ a₀)
    have htri := abs_sub (b (f₀ a₀) * lam (f₀ (idx j))) (b (f₀ (idx j)) * lam (f₀ a₀))
    rw [abs_mul, abs_mul] at htri
    have hm1 : |b (f₀ a₀)| * |lam (f₀ (idx j))| ≤ (B : ℤ) * (R_int : ℤ) :=
      mul_le_mul h1 h3 (abs_nonneg _) (Int.natCast_nonneg B)
    have hm2 : |b (f₀ (idx j))| * |lam (f₀ a₀)| ≤ (B : ℤ) * (R_int : ℤ) :=
      mul_le_mul h2 h4 (abs_nonneg _) (Int.natCast_nonneg B)
    push_cast; linarith only [htri, hm1, hm2]
  · intro v hv_orth
    let V_star : Fin r_star → ℂ := fun a =>
      ∑ u : Fin r_star, (B_adj a u : ℂ) * ∑ i : Fin n, (A_star u i : ℂ) * v i
    have hD₀c_ne : (D₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hD₀_ne
    have hba₀c_ne : (b (f₀ a₀) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha₀_ne
    refine ⟨fun j => V_star (idx j) / ((D₀ : ℂ) * (b (f₀ a₀) : ℂ)), ?_⟩
    rintro lam ⟨c, rfl⟩
    have hlam_id := hadj_id v (fun i => ((c ᵥ* A_star) i : ℂ)) (fun u => (c u : ℂ))
      (fun i => by simp only [Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul])
    have hb_id := hadj_id v (fun i => (b i : ℂ)) (fun u => (qb u : ℂ)) (fun i => by
      have hi := congrArg (Rat.cast : ℚ → ℂ) (hqb i); simpa using hi)
    rw [hv_orth, mul_zero] at hb_id
    have hcomb : ∑ j : Fin d, (etaLat (c ᵥ* A_star) j : ℂ) * V_star (idx j) =
        (b (f₀ a₀) : ℂ) * ((D₀ : ℂ) * ∑ i : Fin n, ((c ᵥ* A_star) i : ℂ) * v i) := by
      have hvan0 : ((b (f₀ a₀) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ) -
          (b (f₀ a₀) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ)) * V_star a₀ = 0 := by ring
      have hfull := hsum_avoid (fun a : Fin r_star =>
          ((b (f₀ a₀) : ℂ) * ((c ᵥ* A_star) (f₀ a) : ℂ) -
           (b (f₀ a) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ)) * V_star a) hvan0
      have hrew_j : ∀ j : Fin d,
          (etaLat (c ᵥ* A_star) j : ℂ) * V_star (idx j) =
          ((b (f₀ a₀) : ℂ) * ((c ᵥ* A_star) (f₀ (idx j)) : ℂ) -
           (b (f₀ (idx j)) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ)) * V_star (idx j) := fun j => by
        dsimp only [etaLat]; push_cast; ring
      rw [Finset.sum_congr rfl fun j _ => hrew_j j, hfull]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      have hA : ∑ a : Fin r_star, (b (f₀ a₀) : ℂ) * ((c ᵥ* A_star) (f₀ a) : ℂ) * V_star a =
          (b (f₀ a₀) : ℂ) * ∑ a : Fin r_star, ((c ᵥ* A_star) (f₀ a) : ℂ) * V_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hB : ∑ a : Fin r_star, (b (f₀ a) : ℂ) * ((c ᵥ* A_star) (f₀ a₀) : ℂ) * V_star a =
          ((c ᵥ* A_star) (f₀ a₀) : ℂ) * ∑ a : Fin r_star, (b (f₀ a) : ℂ) * V_star a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hA, hB, hlam_id, hb_id, mul_zero, sub_zero]
    have hRHS : ∑ j : Fin d, V_star (idx j) / ((D₀ : ℂ) * (b (f₀ a₀) : ℂ)) * (etaLat (c ᵥ* A_star) j : ℂ) =
        (∑ j : Fin d, (etaLat (c ᵥ* A_star) j : ℂ) * V_star (idx j)) / ((D₀ : ℂ) * (b (f₀ a₀) : ℂ)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hRHS, hcomb]
    field_simp [hD₀c_ne, hba₀c_ne]

end LinearMinorCoords

/-! ## Section 3: 이동 격자 함수 `PhiLatShift` · 배가 · Kummer–Besicovitch 반감 단계 -/

section ShiftedPhase1AndKummerHalving

/-- 라운드 `k` 이동 평가 함수:
`PhiLatShift S c etaLat q k τ s = ∑_{lam ∈ S} c(lam) (∏_j etaLat(lam, j)^{τ_j}) ∏_i q_i^{(2^k s + (2^k - 1)) lam_i}`. -/
def PhiLatShift {n d : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℤ)
    (etaLat : (Fin n → ℤ) → Fin d → ℤ) (q : Fin n → ℕ)
    (k : ℕ) (τ : Fin d → ℕ) (s : ℕ) : ℚ :=
  ∑ lam ∈ S, (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
    ∏ i : Fin n, (q i : ℚ) ^ ((((2 ^ k * s + (2 ^ k - 1) : ℕ) : ℤ)) * lam i)

/-- 라운드 `k = 0`에서 `PhiLatShift`는 `PhiLat`와 정확히 일치한다. -/
lemma PhiLatShift_zero {n d : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℤ)
    (etaLat : (Fin n → ℤ) → Fin d → ℤ) (q : Fin n → ℕ) (τ : Fin d → ℕ) (s : ℕ) :
    PhiLatShift S c etaLat q 0 τ s = PhiLat S c etaLat q τ s := by
  dsimp only [PhiLatShift, PhiLat]
  simp

/-- 2배 이동 분모 소거 인자: `Qshift2 q L_max s = ∏ i, q_i^{2 * (s + 1) * L_max i}`. -/
def Qshift2 {n : ℕ} (q L_max : Fin n → ℕ) (s : ℕ) : ℕ :=
  ∏ i : Fin n, (q i) ^ (2 * (s + 1) * L_max i)

/-- `Qshift2 * PhiLatShift`는 정수이다 (`∀ lam ∈ S, 2^k * |lam i| ≤ 2 * L_max i` 조건 하). -/
lemma Qshift2_mul_PhiLatShift_int {n d : ℕ} {q L_max : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    {S : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → ℤ} {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    {k : ℕ} (hL : ∀ lam ∈ S, ∀ i, 2 ^ k * (lam i).natAbs ≤ 2 * L_max i)
    (τ : Fin d → ℕ) (s : ℕ) :
    ∃ I : ℤ, (Qshift2 q L_max s : ℚ) * PhiLatShift S c etaLat q k τ s = (I : ℚ) := by
  let m_k : ℕ := 2 ^ k * s + (2 ^ k - 1)
  have hmk_le : m_k ≤ 2 ^ k * (s + 1) := by
    dsimp only [m_k]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have h2 : 2 ^ k * (s + 1) = 2 ^ k * s + 2 ^ k := by ring
    omega
  have hexp_nn : ∀ lam ∈ S, ∀ i : Fin n,
      0 ≤ (2 * (s + 1) * L_max i : ℤ) + (m_k : ℤ) * lam i := fun lam hlam i => by
    have h1 : (m_k : ℤ) * (lam i).natAbs ≤ (2 * (s + 1) * L_max i : ℤ) := by
      have hnat : m_k * (lam i).natAbs ≤ 2 * (s + 1) * L_max i := by
        calc m_k * (lam i).natAbs ≤ 2 ^ k * (s + 1) * (lam i).natAbs :=
              Nat.mul_le_mul_right _ hmk_le
          _ = (s + 1) * (2 ^ k * (lam i).natAbs) := by ring
          _ ≤ (s + 1) * (2 * L_max i) := Nat.mul_le_mul_left _ (hL lam hlam i)
          _ = 2 * (s + 1) * L_max i := by ring
      exact_mod_cast hnat
    have h2 : -((lam i).natAbs : ℤ) ≤ lam i := by
      have := neg_abs_le (lam i); rwa [Int.abs_eq_natAbs] at this
    have h3 : (m_k : ℤ) * (-((lam i).natAbs : ℤ)) ≤ (m_k : ℤ) * lam i :=
      mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg m_k)
    linarith only [h1, h3]
  refine ⟨∑ lam ∈ S, c lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
      ∏ i : Fin n, (q i : ℤ) ^ ((2 * (s + 1) * L_max i : ℤ) + (m_k : ℤ) * lam i).toNat, ?_⟩
  dsimp only [Qshift2, PhiLatShift]
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun lam hlam => ?_
  have hmk_cast : ((2 ^ k : ℤ) * (s : ℤ) + ((2 ^ k - 1 : ℕ) : ℤ)) = (m_k : ℤ) := by
    dsimp only [m_k]; push_cast; rfl
  simp_rw [hmk_cast]
  rw [show (∏ i : Fin n, (q i : ℚ) ^ (2 * (s + 1) * L_max i)) *
      ((c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
        ∏ i : Fin n, (q i : ℚ) ^ ((m_k : ℤ) * lam i)) =
      (c lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
        ((∏ i : Fin n, (q i : ℚ) ^ (2 * (s + 1) * L_max i)) *
          ∏ i : Fin n, (q i : ℚ) ^ ((m_k : ℤ) * lam i)) by ring]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
  rw [← zpow_natCast (q i : ℚ), ← zpow_add₀ hqi_ne, ← zpow_natCast (q i : ℚ)]
  congr 1
  have hnn := hexp_nn lam hlam i
  rw [Int.toNat_of_nonneg hnn]
  push_cast; ring

/-- 다항 선형결합 소멸 보조정리 (이동 버전):
`∀ σ, ∑ σ ≤ r → PhiLatShift ... (τ + σ) s = 0`이면 `(∑ β_j eta_j)^r` 가중합도 0! -/
private lemma sum_PhiLatShift_pow_linear_real_eq_zero {n d : ℕ}
    {S : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ} {q : Fin n → ℕ}
    {k s : ℕ} {β : Fin d → ℝ} :
    ∀ (r : ℕ) (τ : Fin d → ℕ),
      (∀ σ : Fin d → ℕ, (∑ j : Fin d, σ j) ≤ r →
        PhiLatShift S c etaLat q k (fun j => τ j + σ j) s = 0) →
      ∑ lam ∈ S, (c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
        (∑ j : Fin d, β j * (etaLat lam j : ℝ)) ^ r *
        (∏ i : Fin n, (q i : ℝ) ^ ((((2 ^ k * s + (2 ^ k - 1) : ℕ) : ℤ)) * lam i)) = 0 := by
  intro r
  induction r with
  | zero =>
    intro τ hvan
    have h0 := hvan 0 (by simp)
    have hcast := congrArg (Rat.cast : ℚ → ℝ) h0
    simpa [PhiLatShift] using hcast
  | succ r ih =>
    intro τ hvan
    have hexpand : ∀ lam ∈ S,
        (c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
          (∑ j : Fin d, β j * (etaLat lam j : ℝ)) ^ (r + 1) *
          (∏ i : Fin n, (q i : ℝ) ^ ((((2 ^ k * s + (2 ^ k - 1) : ℕ) : ℤ)) * lam i)) =
        ∑ j₀ : Fin d, β j₀ * ((c lam : ℝ) *
          (∏ j : Fin d, (etaLat lam j : ℝ) ^ (Function.update τ j₀ (τ j₀ + 1) j)) *
          (∑ j : Fin d, β j * (etaLat lam j : ℝ)) ^ r *
          (∏ i : Fin n, (q i : ℝ) ^ ((((2 ^ k * s + (2 ^ k - 1) : ℕ) : ℤ)) * lam i))) := fun lam _ => by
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
      have hsum' : ∑ j : Fin d, σ' j ≤ r + 1 := by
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

/-- 지수합 도함수 공식 (아핀 지수 포함). -/
private lemma iteratedDeriv_exp_sum_shift {ι : Type*} (S : Finset ι) (a α γ : ι → ℝ) :
    ∀ (r : ℕ) (t : ℝ),
      iteratedDeriv r (fun u : ℝ => ∑ x ∈ S, a x * Real.exp (u * α x + γ x)) t =
        ∑ x ∈ S, a x * (α x) ^ r * Real.exp (t * α x + γ x) := by
  intro r
  induction r generalizing a with
  | zero => intro t; simp [iteratedDeriv_zero]
  | succ r ih =>
    intro t
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun u : ℝ => ∑ x ∈ S, a x * Real.exp (u * α x + γ x)) =
        fun u : ℝ => ∑ x ∈ S, (a x * α x) * Real.exp (u * α x + γ x) := by
      funext u
      have hterm : ∀ x ∈ S, HasDerivAt (fun y : ℝ => a x * Real.exp (y * α x + γ x))
          ((a x * α x) * Real.exp (u * α x + γ x)) u := fun x _ => by
        have h1 : HasDerivAt (fun y : ℝ => y * α x + γ x) (α x) u := by
          simpa using ((hasDerivAt_id u).mul_const (α x)).add_const (γ x)
        have h2 := (h1.exp).const_mul (a x)
        convert h2 using 1; ring
      exact (HasDerivAt.fun_sum hterm).deriv
    rw [hderiv, ih (fun x => a x * α x) t]
    refine Finset.sum_congr rfl fun x _ => by rw [pow_succ']; ring

/-- 공통 Hermite 보간 핵심 상계:
`PhiLatShift S c etaLat q k`가 모든 `i < H`, `τ ∈ simplexFinset d T`에서 0이면,
임의의 `x ∈ [0, 4 * H]`와 `τ ∈ simplexFinset d (T - Δ)`에 대해
`f(t) = ∑ c(lam) (∏ eta^τ) exp(((t/2) * 2^k + (2^k - 1)) * tildeAlpha lam)`가
명시적 Hermite 상계를 만족한다! -/
private lemma shifted_hermite_eval_bound {n d H Δ T C_coef E_max k : ℕ}
    (hn : 1 ≤ n) (hH : 1 ≤ H) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    {S : Finset (Fin n → ℤ)}
    {c : (Fin n → ℤ) → ℤ} {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (hS_pos : 1 ≤ S.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    {tildeAlpha : (Fin n → ℤ) → ℝ} {β : Fin d → ℝ}
    (htilde_lin : ∀ lam ∈ S, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℝ))
    {ε_slab δ_err : ℝ} (hε_pos : 0 < ε_slab) (hδ_nn : 0 ≤ δ_err)
    (hslab_tilde : ∀ lam ∈ S, |(2 : ℝ) ^ k * tildeAlpha lam| ≤ 2 * ε_slab)
    (hslab_diff : ∀ lam ∈ S, |(2 : ℝ) ^ k * (tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))| ≤ 2 * δ_err)
    (hslab_ratio : 12 * ε_slab / (Δ : ℝ) ≤ Real.exp (-(100 * (n : ℝ))))
    (hδ_small1 : 4 * (H : ℝ) * δ_err ≤ 1)
    (hvan : ∀ s < H, ∀ τ ∈ simplexFinset d T, PhiLatShift S c etaLat q k τ s = 0)
    {τ : Fin d → ℕ} (hτ : τ ∈ simplexFinset d (T - Δ))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (4 * (H : ℝ))) :
    let A_tot : ℝ := (S.card : ℝ) * (C_coef : ℝ) * (E_max : ℝ) ^ T
    let f : ℝ → ℝ := fun t =>
      ∑ lam ∈ S, ((c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j))) *
        Real.exp (t * ((2 : ℝ) ^ k * tildeAlpha lam / 2) + (((2 ^ k - 1 : ℕ) : ℝ) * tildeAlpha lam))
    |f x| ≤ A_tot * Real.exp (6 * (H : ℝ) * ε_slab - 100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ)) +
      (8 * (H : ℝ)) ^ (H * Δ + 2) *
        (A_tot * (max 1 ε_slab) ^ Δ * Real.exp (6 * (H : ℝ) * ε_slab) * (8 * (H : ℝ) * δ_err)) := by
  intro A_tot f
  let a : (Fin n → ℤ) → ℝ := fun lam =>
    (c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j))
  let α_sh : (Fin n → ℤ) → ℝ := fun lam => (2 : ℝ) ^ k * tildeAlpha lam / 2
  let γ_sh : (Fin n → ℤ) → ℝ := fun lam => (((2 ^ k - 1 : ℕ) : ℝ) * tildeAlpha lam)
  have hf_cd : ContDiff ℝ ⊤ f :=
    ContDiff.sum fun lam _ =>
      contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_id.mul contDiff_const).add contDiff_const))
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
  have hα_bd : ∀ lam ∈ S, |α_sh lam| ≤ ε_slab := fun lam hlam => by
    dsimp only [α_sh]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hslab_tilde lam hlam]
  have hγ_bd : ∀ lam ∈ S, |γ_sh lam| ≤ 2 * ε_slab := fun lam hlam => by
    dsimp only [γ_sh]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h2k_le : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ^ k - 1 ≤ 2 ^ k := Nat.sub_le _ _
      exact_mod_cast this
    have htilde_bd := hslab_tilde lam hlam
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at htilde_bd
    have h1 := mul_le_mul_of_nonneg_right h2k_le (abs_nonneg (tildeAlpha lam))
    linarith only [h1, htilde_bd]
  have hexp_bd : ∀ lam ∈ S, ∀ ξ ∈ Set.Icc (0 : ℝ) (4 * (H : ℝ)),
      Real.exp (ξ * α_sh lam + γ_sh lam) ≤ Real.exp (6 * (H : ℝ) * ε_slab) := fun lam hlam ξ hξ => by
    refine Real.exp_le_exp.mpr ?_
    have h1 : ξ * α_sh lam ≤ 4 * (H : ℝ) * ε_slab := by
      have ha1 : α_sh lam ≤ ε_slab := (abs_le.mp (hα_bd lam hlam)).2
      calc ξ * α_sh lam ≤ ξ * ε_slab := mul_le_mul_of_nonneg_left ha1 hξ.1
        _ ≤ 4 * (H : ℝ) * ε_slab := mul_le_mul_of_nonneg_right hξ.2 hε_pos.le
    have h2 : γ_sh lam ≤ 2 * (H : ℝ) * ε_slab := by
      have hg1 : γ_sh lam ≤ 2 * ε_slab := (abs_le.mp (hγ_bd lam hlam)).2
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      nlinarith only [hg1, hH1, hε_pos]
    linarith only [h1, h2]
  let M_S : ℝ := A_tot * ε_slab ^ (H * Δ) * Real.exp (6 * (H : ℝ) * ε_slab)
  have hfS : ∀ ξ ∈ Set.Icc (0 : ℝ) (4 * (H : ℝ)), |iteratedDeriv (H * Δ) f ξ| ≤ M_S := fun ξ hξ => by
    rw [iteratedDeriv_exp_sum_shift S a α_sh γ_sh (H * Δ) ξ]
    calc |∑ lam ∈ S, a lam * (α_sh lam) ^ (H * Δ) * Real.exp (ξ * α_sh lam + γ_sh lam)|
        ≤ ∑ lam ∈ S, |a lam * (α_sh lam) ^ (H * Δ) * Real.exp (ξ * α_sh lam + γ_sh lam)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _lam ∈ S, ((C_coef : ℝ) * (E_max : ℝ) ^ T * ε_slab ^ (H * Δ) * Real.exp (6 * (H : ℝ) * ε_slab)) := by
          refine Finset.sum_le_sum fun lam hlam => ?_
          rw [abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul
            (mul_le_mul (ha_bd lam hlam) (pow_le_pow_left₀ (abs_nonneg _) (hα_bd lam hlam) _)
              (by positivity) (by positivity))
            (hexp_bd lam hlam ξ hξ) (by positivity) (by positivity)
      _ = M_S := by simp [Finset.sum_const, nsmul_eq_mul, M_S, A_tot]; ring
  let M_d : ℝ := A_tot * (max 1 ε_slab) ^ Δ * Real.exp (6 * (H : ℝ) * ε_slab) * (8 * (H : ℝ) * δ_err)
  have hprod_exp_eq : ∀ (m : ℕ) (lam : Fin n → ℤ),
      ∏ i : Fin n, (q i : ℝ) ^ ((m : ℤ) * lam i) =
        Real.exp ((m : ℝ) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)) := fun m lam => by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hqi_pos : (0 : ℝ) < (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 0 < q i)
    rw [← Real.rpow_intCast (q i : ℝ), Real.rpow_def_of_pos hqi_pos]
    congr 1; push_cast; ring
  have hfd : ∀ i : Fin H, ∀ r < Δ, |iteratedDeriv r f ((2 * i.val : ℕ) : ℝ)| ≤ M_d := fun i r hr => by
    rw [iteratedDeriv_exp_sum_shift S a α_sh γ_sh r ((2 * i.val : ℕ) : ℝ)]
    have hzero : ∑ lam ∈ S, a lam * (α_sh lam) ^ r *
        (∏ l : Fin n, (q l : ℝ) ^ ((((2 ^ k * i.val + (2 ^ k - 1) : ℕ) : ℤ)) * lam l)) = 0 := by
      have hvan_r : ∀ σ : Fin d → ℕ, (∑ j : Fin d, σ j) ≤ r →
          PhiLatShift S c etaLat q k (fun j => τ j + σ j) i.val = 0 := fun σ hσ => by
        refine hvan i.val i.isLt _ (mem_simplexFinset.mpr ?_)
        rw [Finset.sum_add_distrib]
        have := mem_simplexFinset.mp hτ; omega
      have hlin := sum_PhiLatShift_pow_linear_real_eq_zero (β := fun j => (2 : ℝ) ^ k * β j / 2) r τ hvan_r
      rw [← hlin]
      refine Finset.sum_congr rfl fun lam hlam => ?_
      have hα_lin : α_sh lam = ∑ j : Fin d, ((2 : ℝ) ^ k * β j / 2) * (etaLat lam j : ℝ) := by
        dsimp only [α_sh]
        rw [htilde_lin lam hlam, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      dsimp only [a]; rw [hα_lin]
    let m_i : ℕ := 2 ^ k * i.val + (2 ^ k - 1)
    have harg_eq : ∀ lam, ((2 * i.val : ℕ) : ℝ) * α_sh lam + γ_sh lam = (m_i : ℝ) * tildeAlpha lam := fun lam => by
      dsimp only [α_sh, γ_sh, m_i]; push_cast; ring
    have hsub_eq : ∑ lam ∈ S, a lam * (α_sh lam) ^ r * Real.exp (((2 * i.val : ℕ) : ℝ) * α_sh lam + γ_sh lam) =
        ∑ lam ∈ S, a lam * (α_sh lam) ^ r *
          (Real.exp ((m_i : ℝ) * tildeAlpha lam) - ∏ l : Fin n, (q l : ℝ) ^ ((m_i : ℤ) * lam l)) := by
      rw [← sub_zero (∑ lam ∈ S, a lam * (α_sh lam) ^ r * Real.exp (((2 * i.val : ℕ) : ℝ) * α_sh lam + γ_sh lam)),
          ← hzero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun lam _ => by rw [harg_eq lam, ← mul_sub]
    rw [hsub_eq]
    have hmi_le : (m_i : ℝ) ≤ (H : ℝ) * (2 : ℝ) ^ k := by
      have hnat : m_i ≤ 2 ^ k * H := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hi_le : i.val + 1 ≤ H := i.isLt
        have h2 : 2 ^ k * i.val + 2 ^ k = 2 ^ k * (i.val + 1) := by ring
        dsimp only [m_i]
        calc 2 ^ k * i.val + (2 ^ k - 1) ≤ 2 ^ k * i.val + 2 ^ k := by omega
          _ = 2 ^ k * (i.val + 1) := h2
          _ ≤ 2 ^ k * H := Nat.mul_le_mul_left _ hi_le
      have hcast : (m_i : ℝ) ≤ (2 : ℝ) ^ k * (H : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    calc |∑ lam ∈ S, a lam * (α_sh lam) ^ r *
            (Real.exp ((m_i : ℝ) * tildeAlpha lam) - ∏ l : Fin n, (q l : ℝ) ^ ((m_i : ℤ) * lam l))|
        ≤ ∑ lam ∈ S, |a lam * (α_sh lam) ^ r *
            (Real.exp ((m_i : ℝ) * tildeAlpha lam) - ∏ l : Fin n, (q l : ℝ) ^ ((m_i : ℤ) * lam l))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _lam ∈ S, ((C_coef : ℝ) * (E_max : ℝ) ^ T * (max 1 ε_slab) ^ Δ *
            (Real.exp (6 * (H : ℝ) * ε_slab) * (8 * (H : ℝ) * δ_err))) := by
          refine Finset.sum_le_sum fun lam hlam => ?_
          rw [abs_mul, abs_mul, abs_pow]
          have h1 := ha_bd lam hlam
          have h2 : |α_sh lam| ^ r ≤ (max 1 ε_slab) ^ Δ := by
            calc |α_sh lam| ^ r ≤ (max 1 ε_slab) ^ r :=
                  pow_le_pow_left₀ (abs_nonneg _) (le_trans (hα_bd lam hlam) (le_max_right 1 _)) r
              _ ≤ (max 1 ε_slab) ^ Δ := pow_le_pow_right₀ (le_max_left 1 _) (le_of_lt hr)
          have h3 : |Real.exp ((m_i : ℝ) * tildeAlpha lam) - ∏ l : Fin n, (q l : ℝ) ^ ((m_i : ℤ) * lam l)| ≤
              Real.exp (6 * (H : ℝ) * ε_slab) * (8 * (H : ℝ) * δ_err) := by
            rw [hprod_exp_eq m_i lam]
            set α_lam := ∑ l : Fin n, (lam l : ℝ) * Real.log (q l : ℝ)
            have hfac : Real.exp ((m_i : ℝ) * tildeAlpha lam) - Real.exp ((m_i : ℝ) * α_lam) =
                Real.exp ((m_i : ℝ) * tildeAlpha lam) * (1 - Real.exp ((m_i : ℝ) * (α_lam - tildeAlpha lam))) := by
              rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
            rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
            have harg_le : |(m_i : ℝ) * (α_lam - tildeAlpha lam)| ≤ 2 * (H : ℝ) * δ_err := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m_i), abs_sub_comm]
              have hd := hslab_diff lam hlam
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at hd
              calc (m_i : ℝ) * |tildeAlpha lam - α_lam|
                  ≤ ((H : ℝ) * (2 : ℝ) ^ k) * |tildeAlpha lam - α_lam| :=
                    mul_le_mul_of_nonneg_right hmi_le (abs_nonneg _)
                _ = (H : ℝ) * ((2 : ℝ) ^ k * |tildeAlpha lam - α_lam|) := by ring
                _ ≤ (H : ℝ) * (2 * δ_err) := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg H)
                _ = 2 * (H : ℝ) * δ_err := by ring
            have hexp_sub : |Real.exp ((m_i : ℝ) * (α_lam - tildeAlpha lam)) - 1| ≤ 8 * (H : ℝ) * δ_err := by
              have hnn : 0 ≤ (H : ℝ) * δ_err := by positivity
              have h1 := Real.abs_exp_sub_one_le (le_trans harg_le (by linarith only [hδ_small1, hnn]))
              linarith only [h1, harg_le, hnn]
            have hexp_m : Real.exp ((m_i : ℝ) * tildeAlpha lam) ≤ Real.exp (6 * (H : ℝ) * ε_slab) := by
              rw [← harg_eq lam]
              exact hexp_bd lam hlam ((2 * i.val : ℕ) : ℝ) ⟨by positivity, by exact_mod_cast (by have := i.isLt; omega : 2 * i.val ≤ 4 * H)⟩
            exact mul_le_mul hexp_m hexp_sub (abs_nonneg _) (Real.exp_pos _).le
          exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (abs_nonneg _) (by positivity)
      _ = M_d := by simp [Finset.sum_const, nsmul_eq_mul, M_d, A_tot]; ring
  have hfx := hermite_interp_bound_double hH hΔ hf_cd (by positivity) (by positivity) hfS hfd hx
  -- Simplify Stirling term: `(4 H)^{H Δ} / (H Δ)! * ε_slab^{H Δ} ≤ exp (-100 n H Δ)`!
  set S_hd : ℕ := H * Δ
  have hS_hd_pos : 1 ≤ S_hd := Nat.mul_pos hH hΔ
  have hstir : (4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ) * ε_slab ^ S_hd ≤
      Real.exp (-(100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ))) := by
    have hS_pos_r : (0 : ℝ) < (S_hd : ℝ) := by exact_mod_cast hS_hd_pos
    have hexp_ge : (S_hd : ℝ) ^ S_hd / (S_hd.factorial : ℝ) ≤ Real.exp (S_hd : ℝ) :=
      Real.pow_div_factorial_le_exp (S_hd : ℝ) hS_pos_r.le S_hd
    have he3 : Real.exp (1 : ℝ) ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    have hexp_le3 : Real.exp (S_hd : ℝ) ≤ (3 : ℝ) ^ S_hd := by
      rw [show Real.exp (S_hd : ℝ) = (Real.exp 1) ^ S_hd by rw [← Real.exp_nat_mul, mul_one]]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he3 S_hd
    have hfac : (S_hd : ℝ) ^ S_hd / (S_hd.factorial : ℝ) ≤ (3 : ℝ) ^ S_hd := le_trans hexp_ge hexp_le3
    have hmul := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ (4 * (H : ℝ) * ε_slab / (S_hd : ℝ)) ^ S_hd)
    have hL : (4 * (H : ℝ) * ε_slab / (S_hd : ℝ)) ^ S_hd * ((S_hd : ℝ) ^ S_hd / (S_hd.factorial : ℝ)) =
        (4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ) * ε_slab ^ S_hd := by
      rw [div_pow, mul_pow]
      have hSp : (S_hd : ℝ) ^ S_hd ≠ 0 := pow_ne_zero S_hd hS_pos_r.ne'
      have hfp : (S_hd.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hSp, hfp]
    have hR : (4 * (H : ℝ) * ε_slab / (S_hd : ℝ)) ^ S_hd * (3 : ℝ) ^ S_hd = (12 * ε_slab / (Δ : ℝ)) ^ S_hd := by
      rw [← mul_pow]; congr 1
      have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hΔ_ne : (Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [S_hd]; push_cast; field_simp [hH_ne, hΔ_ne]; ring
    rw [hL, hR] at hmul
    calc (4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ) * ε_slab ^ S_hd
        ≤ (12 * ε_slab / (Δ : ℝ)) ^ S_hd := hmul
      _ ≤ (Real.exp (-(100 * (n : ℝ)))) ^ S_hd := pow_le_pow_left₀ (by positivity) hslab_ratio S_hd
      _ = Real.exp (-(100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ))) := by
          rw [← Real.exp_nat_mul]; congr 1; dsimp only [S_hd]; push_cast; ring
  have hterm1 : (4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ) * M_S ≤
      A_tot * Real.exp (6 * (H : ℝ) * ε_slab - 100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ)) := by
    calc (4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ) * M_S
        = A_tot * Real.exp (6 * (H : ℝ) * ε_slab) *
            ((4 * (H : ℝ)) ^ S_hd / (S_hd.factorial : ℝ) * ε_slab ^ S_hd) := by dsimp only [M_S]; ring
      _ ≤ A_tot * Real.exp (6 * (H : ℝ) * ε_slab) * Real.exp (-(100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ))) :=
          mul_le_mul_of_nonneg_left hstir (by positivity)
      _ = A_tot * Real.exp (6 * (H : ℝ) * ε_slab - 100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  linarith only [hfx, hterm1]

set_option maxHeartbeats 600000 in
/-- **정리 45.4 (`archimedean_phase1_shift_double_step` — 이동 Phase-1 1단계 배가)**. -/
theorem archimedean_phase1_shift_double_step {n d H Δ T C_coef E_max k : ℕ}
    (hn : 1 ≤ n) (hH : 1 ≤ H) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {S : Finset (Fin n → ℤ)}
    (hL_max : ∀ lam ∈ S, ∀ i, 2 ^ k * (lam i).natAbs ≤ 2 * L_max i)
    {c : (Fin n → ℤ) → ℤ} {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (hS_pos : 1 ≤ S.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    {tildeAlpha : (Fin n → ℤ) → ℝ} {β : Fin d → ℝ}
    (htilde_lin : ∀ lam ∈ S, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℝ))
    {ε_slab δ_err η_floor : ℝ} (hε_pos : 0 < ε_slab) (hδ_nn : 0 ≤ δ_err) (hη_pos : 0 < η_floor)
    (hslab_tilde : ∀ lam ∈ S, |(2 : ℝ) ^ k * tildeAlpha lam| ≤ 2 * ε_slab)
    (hslab_diff : ∀ lam ∈ S, |(2 : ℝ) ^ k * (tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))| ≤ 2 * δ_err)
    (hslab_ratio : 12 * ε_slab / (Δ : ℝ) ≤ Real.exp (-(100 * (n : ℝ))))
    (hδ_small1 : 4 * (H : ℝ) * δ_err ≤ 1)
    (harch_main : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T : ℝ) * Real.log (E_max : ℝ) +
      4 * (H : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) + 6 * (H : ℝ) * ε_slab + 2 <
      100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ))
    (harch_err : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T : ℝ) * Real.log (E_max : ℝ) +
      4 * (H : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) + 6 * (H : ℝ) * ε_slab +
      ((H * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H : ℝ)) +
      (Δ : ℝ) * Real.log (max 1 ε_slab) + Real.log (8 * (H : ℝ) * δ_err + η_floor) < -2)
    (hvan : ∀ s < H, ∀ τ ∈ simplexFinset d T, PhiLatShift S c etaLat q k τ s = 0) :
    ∀ s < 2 * H, ∀ τ ∈ simplexFinset d (T - Δ), PhiLatShift S c etaLat q k τ s = 0 := by
  intro s hs τ hτ
  by_cases hsH : s < H
  · exact hvan s hsH τ (mem_simplexFinset.mpr (le_trans (mem_simplexFinset.mp hτ) (Nat.sub_le T Δ)))
  let W_shift : ℝ := ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
  have hW_nn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => by positivity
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
  have hx_mem : ((2 * s : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) (4 * (H : ℝ)) :=
    ⟨by positivity, by exact_mod_cast (show 2 * s ≤ 4 * H by omega)⟩
  have hfx := shifted_hermite_eval_bound hn hH hΔ hΔT hq2 hC hE hS_pos hC_pos hE_pos
    htilde_lin hε_pos hδ_nn hslab_tilde hslab_diff hslab_ratio hδ_small1 hvan hτ hx_mem
  dsimp only at hfx
  let f : ℝ → ℝ := fun t =>
    ∑ lam ∈ S, ((c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j))) *
      Real.exp (t * ((2 : ℝ) ^ k * tildeAlpha lam / 2) + (((2 ^ k - 1 : ℕ) : ℝ) * tildeAlpha lam))
  let M_d : ℝ := A_tot * (max 1 ε_slab) ^ Δ * Real.exp (6 * (H : ℝ) * ε_slab) * (8 * (H : ℝ) * δ_err)
  -- Bound `|f(2s) - PhiLatShift(τ, s)| ≤ M_d`!
  have hdiff_s : |f ((2 * s : ℕ) : ℝ) - (PhiLatShift S c etaLat q k τ s : ℝ)| ≤ M_d := by
    let m_s : ℕ := 2 ^ k * s + (2 ^ k - 1)
    have hms_le : (m_s : ℝ) ≤ 2 * (H : ℝ) * (2 : ℝ) ^ k := by
      have hnat : m_s ≤ 2 ^ k * (2 * H) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have h2 : 2 ^ k * s + 2 ^ k = 2 ^ k * (s + 1) := by ring
        dsimp only [m_s]
        calc 2 ^ k * s + (2 ^ k - 1) ≤ 2 ^ k * s + 2 ^ k := by omega
          _ = 2 ^ k * (s + 1) := h2
          _ ≤ 2 ^ k * (2 * H) := Nat.mul_le_mul_left _ hs
      have hcast : (m_s : ℝ) ≤ (2 : ℝ) ^ k * (2 * (H : ℝ)) := by exact_mod_cast hnat
      linarith only [hcast]
    have hPhi_real : (PhiLatShift S c etaLat q k τ s : ℝ) =
        ∑ lam ∈ S, ((c lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j))) *
          ∏ i : Fin n, (q i : ℝ) ^ ((m_s : ℤ) * lam i) := by
      dsimp only [PhiLatShift, m_s]; push_cast; rfl
    rw [hPhi_real]; dsimp only [f]; rw [← Finset.sum_sub_distrib]
    have hprod_exp : ∀ lam : Fin n → ℤ,
        ∏ i : Fin n, (q i : ℝ) ^ ((m_s : ℤ) * lam i) =
          Real.exp ((m_s : ℝ) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)) := fun lam => by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hqi_pos : (0 : ℝ) < (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 0 < q i)
      rw [← Real.rpow_intCast (q i : ℝ), Real.rpow_def_of_pos hqi_pos]; congr 1; push_cast; ring
    have harg_eq : ∀ lam, ((2 * s : ℕ) : ℝ) * ((2 : ℝ) ^ k * tildeAlpha lam / 2) +
        (((2 ^ k - 1 : ℕ) : ℝ) * tildeAlpha lam) = (m_s : ℝ) * tildeAlpha lam := fun lam => by
      dsimp only [m_s]; push_cast; ring
    calc |∑ lam ∈ S, (((c lam : ℝ) * ∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            Real.exp (((2 * s : ℕ) : ℝ) * ((2 : ℝ) ^ k * tildeAlpha lam / 2) +
              (((2 ^ k - 1 : ℕ) : ℝ) * tildeAlpha lam)) -
            ((c lam : ℝ) * ∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            ∏ i : Fin n, (q i : ℝ) ^ ((m_s : ℤ) * lam i))|
        ≤ ∑ lam ∈ S, |((c lam : ℝ) * ∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            (Real.exp ((m_s : ℝ) * tildeAlpha lam) -
              Real.exp ((m_s : ℝ) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)))| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun lam _ => ?_)
          rw [harg_eq lam, hprod_exp lam, ← mul_sub]
      _ ≤ ∑ _lam ∈ S, ((C_coef : ℝ) * (E_max : ℝ) ^ T *
            (Real.exp (6 * (H : ℝ) * ε_slab) * (8 * (H : ℝ) * δ_err))) := by
          refine Finset.sum_le_sum fun lam hlam => ?_
          rw [abs_mul]
          have ha_le : |(c lam : ℝ) * ∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)| ≤ (C_coef : ℝ) * (E_max : ℝ) ^ T := by
            rw [abs_mul, Finset.abs_prod]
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
          have hdiff_lam : |Real.exp ((m_s : ℝ) * tildeAlpha lam) -
              Real.exp ((m_s : ℝ) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))| ≤
              Real.exp (6 * (H : ℝ) * ε_slab) * (8 * (H : ℝ) * δ_err) := by
            set α_lam := ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)
            have hfac : Real.exp ((m_s : ℝ) * tildeAlpha lam) - Real.exp ((m_s : ℝ) * α_lam) =
                Real.exp ((m_s : ℝ) * tildeAlpha lam) * (1 - Real.exp ((m_s : ℝ) * (α_lam - tildeAlpha lam))) := by
              rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
            rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
            have harg_le : |(m_s : ℝ) * (α_lam - tildeAlpha lam)| ≤ 4 * (H : ℝ) * δ_err := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m_s), abs_sub_comm]
              have hd := hslab_diff lam hlam
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at hd
              calc (m_s : ℝ) * |tildeAlpha lam - α_lam|
                  ≤ (2 * (H : ℝ) * (2 : ℝ) ^ k) * |tildeAlpha lam - α_lam| :=
                    mul_le_mul_of_nonneg_right hms_le (abs_nonneg _)
                _ = 2 * (H : ℝ) * ((2 : ℝ) ^ k * |tildeAlpha lam - α_lam|) := by ring
                _ ≤ 2 * (H : ℝ) * (2 * δ_err) := mul_le_mul_of_nonneg_left hd (by positivity)
                _ = 4 * (H : ℝ) * δ_err := by ring
            have hexp_sub : |Real.exp ((m_s : ℝ) * (α_lam - tildeAlpha lam)) - 1| ≤ 8 * (H : ℝ) * δ_err := by
              have h1 := Real.abs_exp_sub_one_le (le_trans harg_le hδ_small1)
              linarith only [h1, harg_le]
            have hexp_m : Real.exp ((m_s : ℝ) * tildeAlpha lam) ≤ Real.exp (6 * (H : ℝ) * ε_slab) := by
              refine Real.exp_le_exp.mpr ?_
              have ht := hslab_tilde lam hlam
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at ht
              have hle : (m_s : ℝ) * tildeAlpha lam ≤ (m_s : ℝ) * |tildeAlpha lam| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg m_s)
              calc (m_s : ℝ) * tildeAlpha lam ≤ (m_s : ℝ) * |tildeAlpha lam| := hle
                _ ≤ (2 * (H : ℝ) * (2 : ℝ) ^ k) * |tildeAlpha lam| :=
                    mul_le_mul_of_nonneg_right hms_le (abs_nonneg _)
                _ = 2 * (H : ℝ) * ((2 : ℝ) ^ k * |tildeAlpha lam|) := by ring
                _ ≤ 2 * (H : ℝ) * (2 * ε_slab) := mul_le_mul_of_nonneg_left ht (by positivity)
                _ ≤ 6 * (H : ℝ) * ε_slab := by nlinarith only [hε_pos, show (0 : ℝ) ≤ (H : ℝ) from Nat.cast_nonneg H]
            exact mul_le_mul hexp_m hexp_sub (abs_nonneg _) (Real.exp_pos _).le
          exact mul_le_mul ha_le hdiff_lam (abs_nonneg _) (by positivity)
      _ = A_tot * Real.exp (6 * (H : ℝ) * ε_slab) * (8 * (H : ℝ) * δ_err) := by
          simp [Finset.sum_const, nsmul_eq_mul, A_tot]; ring
      _ ≤ M_d := by
          dsimp only [M_d]
          have h1 : (1 : ℝ) ≤ (max 1 ε_slab) ^ Δ := one_le_pow₀ (le_max_left 1 _)
          have hnn : 0 ≤ A_tot * Real.exp (6 * (H : ℝ) * ε_slab) * (8 * (H : ℝ) * δ_err) := by positivity
          have := mul_le_mul_of_nonneg_left h1 hnn
          linarith only [this]
  obtain ⟨I_int, hI_eq⟩ := Qshift2_mul_PhiLatShift_int hq2 hL_max τ s
  have hQ_pos : (0 : ℝ) < (Qshift2 q L_max s : ℝ) := by
    dsimp only [Qshift2]
    exact Nat.cast_pos.mpr (Finset.prod_pos fun i _ => pow_pos (by have := hq2 i; omega) _)
  have hQ_le : (Qshift2 q L_max s : ℝ) ≤ Real.exp (4 * (H : ℝ) * W_shift) := by
    dsimp only [Qshift2, W_shift]; push_cast
    rw [Finset.mul_sum, Real.exp_sum]
    gcongr with i _
    have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
    have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith only [hqi1]
    calc (q i : ℝ) ^ (2 * (s + 1) * L_max i)
        ≤ (q i : ℝ) ^ (4 * H * L_max i) := pow_le_pow_right₀ hqi1 (Nat.mul_le_mul_right _ (by omega))
      _ = Real.exp (((4 * H * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by
          rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
      _ ≤ Real.exp (4 * (H : ℝ) * ((w i : ℝ) * (L_max i : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_; push_cast
          have hnn : 0 ≤ 4 * (H : ℝ) * (L_max i : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_left (hw_log i) hnn
          linarith only [this]
  have hexp_m2 : Real.exp (-2 : ℝ) < 1 / 3 := by
    have he2 : (3 : ℝ) < Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he2
  have hterm1 : (Qshift2 q L_max s : ℝ) *
      (A_tot * Real.exp (6 * (H : ℝ) * ε_slab - 100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ))) < 1 / 3 := by
    have hRHS_nn : 0 ≤ A_tot * Real.exp (6 * (H : ℝ) * ε_slab - 100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ)) :=
      mul_nonneg hA_pos.le (Real.exp_pos _).le
    calc (Qshift2 q L_max s : ℝ) *
          (A_tot * Real.exp (6 * (H : ℝ) * ε_slab - 100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ)))
        ≤ Real.exp (4 * (H : ℝ) * W_shift) *
            (A_tot * Real.exp (6 * (H : ℝ) * ε_slab - 100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ))) :=
          mul_le_mul_of_nonneg_right hQ_le hRHS_nn
      _ = Real.exp (4 * (H : ℝ) * W_shift) * Real.exp (Real.log A_tot) *
            Real.exp (6 * (H : ℝ) * ε_slab - 100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ)) := by
          rw [Real.exp_log hA_pos]; ring
      _ = Real.exp (4 * (H : ℝ) * W_shift + Real.log A_tot +
            6 * (H : ℝ) * ε_slab - 100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by rw [hlogA]; linarith only [harch_main])
      _ < 1 / 3 := hexp_m2
  have hterm2 : (Qshift2 q L_max s : ℝ) * (((8 * (H : ℝ)) ^ (H * Δ + 2) + 1) * M_d) < 2 / 3 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h8H_ge1 : (1 : ℝ) ≤ 8 * (H : ℝ) := by linarith only [hH1]
    have hadd_le : (8 * (H : ℝ)) ^ (H * Δ + 2) + 1 ≤ 2 * (8 * (H : ℝ)) ^ (H * Δ + 2) := by
      linarith only [one_le_pow₀ h8H_ge1 (n := H * Δ + 2)]
    have hδ_lt_arg : 8 * (H : ℝ) * δ_err ≤ 8 * (H : ℝ) * δ_err + η_floor := by linarith only [hη_pos]
    have harg_pos : 0 < 8 * (H : ℝ) * δ_err + η_floor := add_pos_of_nonneg_of_pos (by positivity) hη_pos
    have h8H_pos : 0 < 8 * (H : ℝ) := by linarith only [h8H_ge1]
    have hmax_pos : 0 < max 1 ε_slab := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hMd_nn : 0 ≤ M_d := by
      dsimp only [M_d]
      exact mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le (pow_nonneg hmax_pos.le _)) (Real.exp_pos _).le) (by positivity)
    have hprod_le : (Qshift2 q L_max s : ℝ) * (((8 * (H : ℝ)) ^ (H * Δ + 2) + 1) * M_d) ≤ 2 * Real.exp (-2) := by
      calc (Qshift2 q L_max s : ℝ) * (((8 * (H : ℝ)) ^ (H * Δ + 2) + 1) * M_d)
          ≤ Real.exp (4 * (H : ℝ) * W_shift) * (2 * (8 * (H : ℝ)) ^ (H * Δ + 2) *
              (A_tot * (max 1 ε_slab) ^ Δ * Real.exp (6 * (H : ℝ) * ε_slab) *
                (8 * (H : ℝ) * δ_err + η_floor))) := by
              have hM_le : M_d ≤ A_tot * (max 1 ε_slab) ^ Δ * Real.exp (6 * (H : ℝ) * ε_slab) *
                  (8 * (H : ℝ) * δ_err + η_floor) :=
                mul_le_mul_of_nonneg_left hδ_lt_arg (mul_nonneg (mul_nonneg hA_pos.le (pow_nonneg hmax_pos.le _)) (Real.exp_pos _).le)
              have h1 := mul_le_mul hadd_le hM_le hMd_nn (mul_nonneg (by norm_num) (pow_nonneg h8H_pos.le _))
              exact mul_le_mul hQ_le h1 (mul_nonneg (add_nonneg (pow_nonneg h8H_pos.le _) zero_le_one) hMd_nn) (Real.exp_pos _).le
        _ = 2 * (Real.exp (4 * (H : ℝ) * W_shift) * Real.exp (Real.log A_tot) *
              Real.exp (6 * (H : ℝ) * ε_slab) *
              Real.exp (((H * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H : ℝ))) *
              Real.exp ((Δ : ℝ) * Real.log (max 1 ε_slab)) *
              Real.exp (Real.log (8 * (H : ℝ) * δ_err + η_floor))) := by
              rw [Real.exp_log hA_pos, Real.exp_log harg_pos,
                  ← Real.log_pow, Real.exp_log (pow_pos h8H_pos _),
                  ← Real.log_pow, Real.exp_log (pow_pos hmax_pos _)]
              ring
        _ = 2 * Real.exp (4 * (H : ℝ) * W_shift + Real.log A_tot + 6 * (H : ℝ) * ε_slab +
              ((H * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H : ℝ)) +
              (Δ : ℝ) * Real.log (max 1 ε_slab) +
              Real.log (8 * (H : ℝ) * δ_err + η_floor)) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        _ ≤ 2 * Real.exp (-2) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              rw [hlogA]; linarith only [harch_err]
    linarith only [hprod_le, hexp_m2]
  have hI_lt1 : |(I_int : ℝ)| < 1 := by
    have hI_real : (I_int : ℝ) = (Qshift2 q L_max s : ℝ) * (PhiLatShift S c etaLat q k τ s : ℝ) := by
      have := congrArg (Rat.cast : ℚ → ℝ) hI_eq; simpa using this.symm
    rw [hI_real, abs_mul, abs_of_pos hQ_pos]
    have htri : |(PhiLatShift S c etaLat q k τ s : ℝ)| ≤ |f ((2 * s : ℕ) : ℝ)| +
        |f ((2 * s : ℕ) : ℝ) - (PhiLatShift S c etaLat q k τ s : ℝ)| := by
      have h1 : (PhiLatShift S c etaLat q k τ s : ℝ) =
          f ((2 * s : ℕ) : ℝ) - (f ((2 * s : ℕ) : ℝ) - (PhiLatShift S c etaLat q k τ s : ℝ)) := by ring
      conv_lhs => rw [h1]
      exact abs_sub _ _
    have htot : |(PhiLatShift S c etaLat q k τ s : ℝ)| ≤
        A_tot * Real.exp (6 * (H : ℝ) * ε_slab - 100 * (n : ℝ) * (H : ℝ) * (Δ : ℝ)) +
          ((8 * (H : ℝ)) ^ (H * Δ + 2) + 1) * M_d := by
      linarith only [htri, hfx, hdiff_s]
    have hmul := mul_le_mul_of_nonneg_left htot hQ_pos.le
    rw [mul_add] at hmul
    linarith only [hmul, hterm1, hterm2]
  have hI_zero : I_int = 0 := by
    have hlt_z : |I_int| < 1 := by exact_mod_cast hI_lt1
    rw [abs_lt] at hlt_z; omega
  rw [hI_zero, Int.cast_zero] at hI_eq
  have hQ_ne : (Qshift2 q L_max s : ℚ) ≠ 0 := by
    dsimp only [Qshift2]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by have := hq2 i; omega))
  exact (mul_eq_zero.mp hI_eq).resolve_left hQ_ne

/-- **정리 45.5 (`archimedean_phase1_shift_iterate` — `R`회 반복 이동 Phase-1 배가)**. -/
theorem archimedean_phase1_shift_iterate {n d H₀ Δ T₀ C_coef E_max k : ℕ}
    (hn : 1 ≤ n) (hH₀ : 1 ≤ H₀) (hΔ : 1 ≤ Δ)
    {q L_max w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {S : Finset (Fin n → ℤ)}
    (hL_max : ∀ lam ∈ S, ∀ i, 2 ^ k * (lam i).natAbs ≤ 2 * L_max i)
    {c : (Fin n → ℤ) → ℤ} {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (hC : ∀ lam ∈ S, |c lam| ≤ (C_coef : ℤ))
    (hE : ∀ lam ∈ S, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    (hS_pos : 1 ≤ S.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    {tildeAlpha : (Fin n → ℤ) → ℝ} {β : Fin d → ℝ}
    (htilde_lin : ∀ lam ∈ S, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℝ))
    {ε_slab δ_err η_floor : ℝ} (hε_pos : 0 < ε_slab) (hδ_nn : 0 ≤ δ_err) (hη_pos : 0 < η_floor)
    (hslab_tilde : ∀ lam ∈ S, |(2 : ℝ) ^ k * tildeAlpha lam| ≤ 2 * ε_slab)
    (hslab_diff : ∀ lam ∈ S, |(2 : ℝ) ^ k * (tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))| ≤ 2 * δ_err)
    (hslab_ratio : 12 * ε_slab / (Δ : ℝ) ≤ Real.exp (-(100 * (n : ℝ))))
    (R : ℕ) (hRΔ : R * Δ ≤ T₀)
    (hδ_small1 : 4 * ((2 ^ R * H₀ : ℕ) : ℝ) * δ_err ≤ 1)
    (harch_const : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) + 2 <
      50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))
    (harch_lin : 4 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) + 6 * ε_slab <
      50 * (n : ℝ) * (Δ : ℝ))
    (harch_err : Real.log (S.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (E_max : ℝ) +
      4 * ((2 ^ R * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) +
      6 * ((2 ^ R * H₀ : ℕ) : ℝ) * ε_slab +
      (((2 ^ R * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ R * H₀ : ℕ) : ℝ)) +
      (Δ : ℝ) * Real.log (max 1 ε_slab) +
      Real.log (8 * ((2 ^ R * H₀ : ℕ) : ℝ) * δ_err + η_floor) < -2)
    (hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLatShift S c etaLat q k τ s = 0) :
    ∀ s < 2 ^ R * H₀, ∀ τ ∈ simplexFinset d (T₀ - R * Δ), PhiLatShift S c etaLat q k τ s = 0 := by
  induction R with
  | zero => simpa using hvan₀
  | succ m ih =>
    have hm_le : 2 ^ m * H₀ ≤ 2 ^ (m + 1) * H₀ :=
      Nat.mul_le_mul_right H₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
    have hm_r : ((2 ^ m * H₀ : ℕ) : ℝ) ≤ ((2 ^ (m + 1) * H₀ : ℕ) : ℝ) := by exact_mod_cast hm_le
    have hH0_le_hm : (H₀ : ℝ) ≤ ((2 ^ m * H₀ : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow m 2 (by norm_num)))
    have hm_pos : 1 ≤ 2 ^ m * H₀ := Nat.mul_pos (Nat.one_le_pow m 2 (by norm_num)) hH₀
    have hm_pos_r : (0 : ℝ) < ((2 ^ m * H₀ : ℕ) : ℝ) := by exact_mod_cast hm_pos
    have hW_nn : 0 ≤ ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    have hlog8_le : (((2 ^ m * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ m * H₀ : ℕ) : ℝ)) ≤
        (((2 ^ (m + 1) * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ (m + 1) * H₀ : ℕ) : ℝ)) := by
      have hm1_r : (1 : ℝ) ≤ ((2 ^ m * H₀ : ℕ) : ℝ) := by exact_mod_cast hm_pos
      have hlog_nn : 0 ≤ Real.log (8 * ((2 ^ m * H₀ : ℕ) : ℝ)) :=
        Real.log_nonneg (by linarith only [hm1_r])
      exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right Δ hm_le) 2)
        (Real.log_le_log (by positivity) (by linarith only [hm_r])) hlog_nn (by positivity)
    have hvan_m := ih (le_trans (Nat.mul_le_mul_right Δ (Nat.le_succ m)) hRΔ)
      (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_r (by norm_num)) hδ_nn) hδ_small1)
      (by
        have h1 : 4 * ((2 ^ m * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) ≤
            4 * ((2 ^ (m + 1) * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by gcongr
        have h2 : 6 * ((2 ^ m * H₀ : ℕ) : ℝ) * ε_slab ≤ 6 * ((2 ^ (m + 1) * H₀ : ℕ) : ℝ) * ε_slab := by gcongr
        have h4 : Real.log (8 * ((2 ^ m * H₀ : ℕ) : ℝ) * δ_err + η_floor) ≤
            Real.log (8 * ((2 ^ (m + 1) * H₀ : ℕ) : ℝ) * δ_err + η_floor) :=
          Real.log_le_log (by positivity) (by gcongr)
        linarith only [harch_err, h1, h2, hlog8_le, h4])
    have hΔ_le_sub : Δ ≤ T₀ - m * Δ := by
      have hm1 : (m + 1) * Δ = m * Δ + Δ := by ring
      omega
    have hstep := archimedean_phase1_shift_double_step (H := 2 ^ m * H₀) (T := T₀ - m * Δ) (k := k)
      hn hm_pos hΔ hΔ_le_sub
      hq2 hw_log hL_max hC hE hS_pos hC_pos hE_pos htilde_lin
      hε_pos hδ_nn hη_pos hslab_tilde hslab_diff hslab_ratio
      (le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_r (by norm_num)) hδ_nn) hδ_small1)
      (by
        have hT_le : ((T₀ - m * Δ : ℕ) : ℝ) * Real.log (E_max : ℝ) ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T₀ (m * Δ))
            (Real.log_nonneg (by exact_mod_cast hE_pos))
        have h1 : 50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) ≤ 50 * (n : ℝ) * ((2 ^ m * H₀ : ℕ) : ℝ) * (Δ : ℝ) := by gcongr
        have h2 := mul_lt_mul_of_pos_left harch_lin hm_pos_r
        linarith only [hT_le, harch_const, h1, h2])
      (by
        have hT_le : ((T₀ - m * Δ : ℕ) : ℝ) * Real.log (E_max : ℝ) ≤ (T₀ : ℝ) * Real.log (E_max : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T₀ (m * Δ))
            (Real.log_nonneg (by exact_mod_cast hE_pos))
        have h1 : 4 * ((2 ^ m * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) ≤
            4 * ((2 ^ (m + 1) * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) := by gcongr
        have h2 : 6 * ((2 ^ m * H₀ : ℕ) : ℝ) * ε_slab ≤ 6 * ((2 ^ (m + 1) * H₀ : ℕ) : ℝ) * ε_slab := by gcongr
        have h4 : Real.log (8 * ((2 ^ m * H₀ : ℕ) : ℝ) * δ_err + η_floor) ≤
            Real.log (8 * ((2 ^ (m + 1) * H₀ : ℕ) : ℝ) * δ_err + η_floor) :=
          Real.log_le_log (by positivity) (by gcongr)
        linarith only [harch_err, hT_le, h1, h2, hlog8_le, h4])
      hvan_m
    have hH_eq : 2 * (2 ^ m * H₀) = 2 ^ (m + 1) * H₀ := by rw [pow_succ]; ring
    have hT_eq : T₀ - m * Δ - Δ = T₀ - (m + 1) * Δ := by
      rw [Nat.sub_sub, show m * Δ + Δ = (m + 1) * Δ by ring]
    rw [hH_eq, hT_eq] at hstep
    exact hstep

/-- 다변수 이항 역전 보조정리:
`∑_{x ∈ T} g(x) * ∏_j (u_j + 2 * v_j(x))^{τ_j} = 0`이 모든 `|τ| ≤ M`에서 성립하면,
`∑_{x ∈ T} g(x) * ∏_j v_j(x)^{σ_j} = 0`도 모든 `|σ| ≤ M`에서 성립한다! -/
private lemma multivar_binomial_shift_cancel {ι : Type*} {d M : ℕ}
    (T : Finset ι) (g : ι → ℚ) (u : Fin d → ℚ) (v : ι → Fin d → ℚ)
    (hvan : ∀ τ ∈ simplexFinset d M,
      ∑ x ∈ T, g x * (∏ j : Fin d, (u j + 2 * v x j) ^ (τ j)) = 0) :
    ∀ σ ∈ simplexFinset d M,
      ∑ x ∈ T, g x * (∏ j : Fin d, (v x j) ^ (σ j)) = 0 := by
  -- Strong induction on `∑ j, σ j`!
  suffices h : ∀ N ≤ M, ∀ σ : Fin d → ℕ, (∑ j : Fin d, σ j) = N →
      ∑ x ∈ T, g x * (∏ j : Fin d, (v x j) ^ (σ j)) = 0 by
    intro σ hσ
    exact h (∑ j : Fin d, σ j) (mem_simplexFinset.mp hσ) σ rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hNM σ hσ_sum
    -- Expand `∏_j (u_j + 2 v_j(x))^{σ_j}` by subtracting the top `2^N ∏ v_j^{σ_j}` term!
    have hexpand : ∀ x : ι,
        ∏ j : Fin d, (u j + 2 * v x j) ^ (σ j) =
          (2 : ℚ) ^ N * (∏ j : Fin d, (v x j) ^ (σ j)) +
          ∑ τ ∈ (Fintype.piFinset fun j : Fin d => Finset.range (σ j + 1)).erase σ,
            (∏ j : Fin d, ((σ j).choose (τ j) : ℚ) * (u j) ^ (σ j - τ j) * (2 : ℚ) ^ (τ j)) *
              (∏ j : Fin d, (v x j) ^ (τ j)) := fun x => by
      have hbin : ∀ j : Fin d, (u j + 2 * v x j) ^ (σ j) =
          ∑ t ∈ Finset.range (σ j + 1),
            ((σ j).choose t : ℚ) * (u j) ^ (σ j - t) * (2 : ℚ) ^ t * (v x j) ^ t := fun j => by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun t _ => by rw [mul_pow]; ring
      have hfull : ∏ j : Fin d, (u j + 2 * v x j) ^ (σ j) =
          ∑ τ ∈ Fintype.piFinset (fun j : Fin d => Finset.range (σ j + 1)),
            (∏ j : Fin d, ((σ j).choose (τ j) : ℚ) * (u j) ^ (σ j - τ j) * (2 : ℚ) ^ (τ j)) *
              (∏ j : Fin d, (v x j) ^ (τ j)) := by
        simp_rw [hbin]
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.prod_mul_distrib]
      rw [hfull]
      have hσ_mem : σ ∈ Fintype.piFinset (fun j : Fin d => Finset.range (σ j + 1)) :=
        Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (Nat.lt_succ_self _)
      rw [← Finset.add_sum_erase _ _ hσ_mem]
      congr 1
      have htop : ∏ j : Fin d, ((σ j).choose (σ j) : ℚ) * (u j) ^ (σ j - σ j) * (2 : ℚ) ^ (σ j) =
          (2 : ℚ) ^ N := by
        have h1 : ∀ j : Fin d, ((σ j).choose (σ j) : ℚ) * (u j) ^ (σ j - σ j) * (2 : ℚ) ^ (σ j) =
            (2 : ℚ) ^ (σ j) := fun j => by simp
        simp_rw [h1, Finset.prod_pow_eq_pow_sum, hσ_sum]
      rw [htop]
    have h0 := hvan σ (mem_simplexFinset.mpr (by omega))
    have hsplit : ∑ x ∈ T, g x * (∏ j : Fin d, (u j + 2 * v x j) ^ (σ j)) =
        (2 : ℚ) ^ N * (∑ x ∈ T, g x * (∏ j : Fin d, (v x j) ^ (σ j))) +
        ∑ τ ∈ (Fintype.piFinset fun j : Fin d => Finset.range (σ j + 1)).erase σ,
          (∏ j : Fin d, ((σ j).choose (τ j) : ℚ) * (u j) ^ (σ j - τ j) * (2 : ℚ) ^ (τ j)) *
            (∑ x ∈ T, g x * (∏ j : Fin d, (v x j) ^ (τ j))) := by
      simp_rw [hexpand, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        refine Finset.sum_congr rfl fun x _ => by ring
    have hlower : ∑ τ ∈ (Fintype.piFinset fun j : Fin d => Finset.range (σ j + 1)).erase σ,
          (∏ j : Fin d, ((σ j).choose (τ j) : ℚ) * (u j) ^ (σ j - τ j) * (2 : ℚ) ^ (τ j)) *
            (∑ x ∈ T, g x * (∏ j : Fin d, (v x j) ^ (τ j))) = 0 := by
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have hτ_ne : τ ≠ σ := Finset.ne_of_mem_erase hτ
      have hτ_le : ∀ j, τ j ≤ σ j := fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_of_mem_erase hτ) j))
      have hτ_lt : ∑ j : Fin d, τ j < N := by
        rw [← hσ_sum]
        refine Finset.sum_lt_sum (fun j _ => hτ_le j) ?_
        by_contra hall
        push_neg at hall
        apply hτ_ne; funext j
        have h1 := hτ_le j; have h2 := hall j (Finset.mem_univ j); omega
      rw [ih (∑ j : Fin d, τ j) hτ_lt (by omega) τ rfl, mul_zero]
    rw [hsplit, hlower, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero N (by norm_num))

set_option maxHeartbeats 800000 in
/-- **핵심 정리 45.6 (`archimedean_kummer_halving_step` — 1회 아르키메데스 Kummer–Besicovitch 반감)**:
라운드 `k` 데이터 `(S_k, c_k, z_k)` (`2^k • ν - z_k ∈ S_0`, `z_k = 0 ∨ -z_k ∈ S_0`)가
모든 `s < H_0`, `τ ∈ simplexFinset d T_curr`에서 `PhiLatShift = 0`을 만족하면,
`R_step = n + 2`회 배가 + 반정수점 `2 s + 2^{-k}` Hermite 평가 + `besicovitch_norm_ge_one` 충돌을 통해
다음 라운드 `k + 1` 데이터 `(S_{k+1}, c_{k+1}, z_{k+1})`을 구성한다:
- `S_{k+1} ⊆ Λ_*`, `S_{k+1}.card ≤ S_k.card`,
- `∃ ν ∈ S_{k+1}, c_{k+1} ν ≠ 0`, `∀ ν ∈ S_{k+1}, |c_{k+1} ν| ≤ C_coef`,
- `-z_{k+1} ∈ S_0` 및 `∀ ν ∈ S_{k+1}, 2^{k+1} • ν - z_{k+1} ∈ S_0` (반지름 정확히 절반 축소!),
- 모든 `s < H_0`, `τ ∈ simplexFinset d (T_curr - (n + 3) * Δ)`에서 `PhiLatShift ... (k + 1) τ s = 0`! -/
theorem archimedean_kummer_halving_step {n r_star d H₀ Δ T₀ T_curr C_coef E_max k : ℕ}
    (hn : 1 ≤ n) (hH₀ : 1 ≤ H₀) (hΔ : 1 ≤ Δ)
    (hT_curr : (n + 3) * Δ ≤ T_curr) (hT_le : T_curr ≤ T₀)
    {q L_max w : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hsat : ∀ v : Fin n → ℤ, (∃ c : Fin r_star → ℤ, (2 : ℤ) • v = c ᵥ* A_star) →
      ∃ c' : Fin r_star → ℤ, v = c' ᵥ* A_star)
    {S₀ : Finset (Fin n → ℤ)}
    (hS₀_L : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ L_max i)
    {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (heta_add : ∀ x y j, etaLat (x + y) j = etaLat x j + etaLat y j)
    (heta_smul : ∀ (m : ℤ) x j, etaLat (m • x) j = m * etaLat x j)
    (hS₀_E : ∀ lam ∈ S₀, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    {tildeAlpha : (Fin n → ℤ) → ℝ} {β : Fin d → ℝ}
    (htilde_lin : ∀ lam : Fin n → ℤ, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℝ))
    {ε_slab δ_err η_floor : ℝ} (hε_pos : 0 < ε_slab) (hδ_nn : 0 ≤ δ_err) (hη_pos : 0 < η_floor)
    (hS₀_tilde : ∀ lam ∈ S₀, |tildeAlpha lam| ≤ ε_slab)
    (hS₀_diff : ∀ lam ∈ S₀, |tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| ≤ δ_err)
    (hS₀_pos : 1 ≤ S₀.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    (hslab_ratio : 12 * ε_slab / (Δ : ℝ) ≤ Real.exp (-(100 * (n : ℝ))))
    (hδ_small1 : 4 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * δ_err ≤ 1)
    (harch_const : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) + 2 <
      50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))
    (harch_lin : 4 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) + 6 * ε_slab <
      50 * (n : ℝ) * (Δ : ℝ))
    (harch_err_big : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) +
      4 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) +
      6 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * ε_slab +
      (((2 ^ (n + 2) * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ)) +
      (Δ : ℝ) * Real.log (max 1 ε_slab) +
      Real.log (8 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * δ_err + η_floor) +
      (2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) < -2)
    -- Round `k` state!
    {S_k : Finset (Fin n → ℤ)} {c_k : (Fin n → ℤ) → ℤ} {z_k : Fin n → ℤ}
    (hSk_card : S_k.card ≤ S₀.card)
    (hSk_span : ∀ lam ∈ S_k, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star)
    (hck_nz : ∃ lam ∈ S_k, c_k lam ≠ 0)
    (hck_bd : ∀ lam ∈ S_k, |c_k lam| ≤ (C_coef : ℤ))
    (hzk : z_k = 0 ∨ -z_k ∈ S₀)
    (hSk_diff : ∀ lam ∈ S_k, ((2 ^ k : ℤ) • lam) - z_k ∈ S₀)
    (hvan_k : ∀ s < H₀, ∀ τ ∈ simplexFinset d T_curr, PhiLatShift S_k c_k etaLat q k τ s = 0) :
    ∃ (S_next : Finset (Fin n → ℤ)) (c_next : (Fin n → ℤ) → ℤ) (z_next : Fin n → ℤ),
      S_next.card ≤ S₀.card ∧
      (∀ lam ∈ S_next, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) ∧
      (∃ lam ∈ S_next, c_next lam ≠ 0) ∧
      (∀ lam ∈ S_next, |c_next lam| ≤ (C_coef : ℤ)) ∧
      (z_next = 0 ∨ -z_next ∈ S₀) ∧
      (∀ lam ∈ S_next, ((2 ^ (k + 1) : ℤ) • lam) - z_next ∈ S₀) ∧
      (∀ s < H₀, ∀ τ ∈ simplexFinset d (T_curr - (n + 3) * Δ),
        PhiLatShift S_next c_next etaLat q (k + 1) τ s = 0) := by
  classical
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hprime i).two_le
  have hSk_pos : 1 ≤ S_k.card := by
    rcases hck_nz with ⟨lam0, hlam0, _⟩
    exact Finset.card_pos.mpr ⟨lam0, hlam0⟩
  -- Linearity helpers for `etaLat`, `tildeAlpha`, and `α`!
  have heta_zero : ∀ j, etaLat 0 j = 0 := fun j => by
    have := heta_smul 0 0 j; simpa using this
  have heta_neg : ∀ x j, etaLat (-x) j = -etaLat x j := fun x j => by
    have := heta_smul (-1) x j; simpa using this
  have htilde_add : ∀ x y, tildeAlpha (x + y) = tildeAlpha x + tildeAlpha y := fun x y => by
    rw [htilde_lin, htilde_lin, htilde_lin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [heta_add]; push_cast; ring
  have htilde_smul : ∀ (m : ℤ) x, tildeAlpha (m • x) = (m : ℝ) * tildeAlpha x := fun m x => by
    rw [htilde_lin, htilde_lin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [heta_smul]; push_cast; ring
  have htilde_zero : tildeAlpha 0 = 0 := by
    rw [htilde_lin]; simp [heta_zero]
  have htilde_neg : ∀ x, tildeAlpha (-x) = -tildeAlpha x := fun x => by
    have := htilde_smul (-1) x; simpa using this
  -- Derive uniform bounds on `S_k` from `2^k • lam = (2^k • lam - z_k) + z_k`!
  have hzk_L : ∀ i, (z_k i).natAbs ≤ L_max i := fun i => by
    rcases hzk with rfl | hneg
    · simp
    · have := hS₀_L (-z_k) hneg i; simpa using this
  have hzk_E : ∀ j, |etaLat z_k j| ≤ (E_max : ℤ) := fun j => by
    rcases hzk with rfl | hneg
    · simp [heta_zero]
    · have := hS₀_E (-z_k) hneg j; rwa [heta_neg, abs_neg] at this
  have hzk_tilde : |tildeAlpha z_k| ≤ ε_slab := by
    rcases hzk with rfl | hneg
    · rw [htilde_zero, abs_zero]; exact hε_pos.le
    · have := hS₀_tilde (-z_k) hneg; rwa [htilde_neg, abs_neg] at this
  have hzk_diff : |tildeAlpha z_k - ∑ i : Fin n, (z_k i : ℝ) * Real.log (q i : ℝ)| ≤ δ_err := by
    rcases hzk with rfl | hneg
    · simp [htilde_zero, hδ_nn]
    · have := hS₀_diff (-z_k) hneg
      rw [htilde_neg] at this
      have hrew : -tildeAlpha z_k - ∑ i : Fin n, (((-z_k) i : ℤ) : ℝ) * Real.log (q i : ℝ) =
          -(tildeAlpha z_k - ∑ i : Fin n, (z_k i : ℝ) * Real.log (q i : ℝ)) := by
        simp [Finset.sum_neg_distrib]; ring
      rwa [hrew, abs_neg] at this
  have hSk_L : ∀ lam ∈ S_k, ∀ i, 2 ^ k * (lam i).natAbs ≤ 2 * L_max i := fun lam hlam i => by
    let u := ((2 ^ k : ℤ) • lam) - z_k
    have hu_mem : u ∈ S₀ := hSk_diff lam hlam
    have heq : (2 ^ k : ℤ) * lam i = u i + z_k i := by dsimp only [u]; simp
    have hnat : 2 ^ k * (lam i).natAbs = ((2 ^ k : ℤ) * lam i).natAbs := by
      rw [Int.natAbs_mul, show ((2 ^ k : ℤ)).natAbs = 2 ^ k by exact_mod_cast Int.natAbs_natCast (2 ^ k)]
    rw [hnat, heq]
    exact le_trans (Int.natAbs_add_le _ _) (by have h1 := hS₀_L u hu_mem i; have h2 := hzk_L i; omega)
  have hSk_E : ∀ lam ∈ S_k, ∀ j, |etaLat lam j| ≤ ((2 * E_max : ℕ) : ℤ) := fun lam hlam j => by
    let u := ((2 ^ k : ℤ) • lam) - z_k
    have hu_mem : u ∈ S₀ := hSk_diff lam hlam
    have hdecomp : (2 ^ k : ℤ) • lam = u + z_k := by dsimp only [u]; abel
    have h1 : (2 ^ k : ℤ) * etaLat lam j = etaLat u j + etaLat z_k j := by
      rw [← heta_smul, hdecomp, heta_add]
    have habs : |(2 ^ k : ℤ) * etaLat lam j| ≤ (2 * E_max : ℤ) := by
      rw [h1]
      exact le_trans (abs_add_le _ _) (by have := hS₀_E u hu_mem j; have := hzk_E j; omega)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 ^ k : ℤ))] at habs
    have h2k1 : (1 : ℤ) ≤ (2 ^ k : ℤ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
    push_cast
    nlinarith only [habs, h2k1, abs_nonneg (etaLat lam j)]
  have hSk_tilde : ∀ lam ∈ S_k, |(2 : ℝ) ^ k * tildeAlpha lam| ≤ 2 * ε_slab := fun lam hlam => by
    let u := ((2 ^ k : ℤ) • lam) - z_k
    have hu_mem : u ∈ S₀ := hSk_diff lam hlam
    have hdecomp : (2 ^ k : ℤ) • lam = u + z_k := by dsimp only [u]; abel
    have h1 : (2 : ℝ) ^ k * tildeAlpha lam = tildeAlpha u + tildeAlpha z_k := by
      have h2 := htilde_smul (2 ^ k : ℤ) lam
      rw [hdecomp, htilde_add] at h2
      simpa using h2.symm
    rw [h1]
    exact le_trans (abs_add_le _ _) (by linarith only [hS₀_tilde u hu_mem, hzk_tilde])
  have hSk_diff_err : ∀ lam ∈ S_k,
      |(2 : ℝ) ^ k * (tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))| ≤ 2 * δ_err := fun lam hlam => by
    let u := ((2 ^ k : ℤ) • lam) - z_k
    have hu_mem : u ∈ S₀ := hSk_diff lam hlam
    have hdecomp : (2 ^ k : ℤ) • lam = u + z_k := by dsimp only [u]; abel
    have h1 : (2 : ℝ) ^ k * (tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)) =
        (tildeAlpha u - ∑ i : Fin n, (u i : ℝ) * Real.log (q i : ℝ)) +
        (tildeAlpha z_k - ∑ i : Fin n, (z_k i : ℝ) * Real.log (q i : ℝ)) := by
      have ht : (2 : ℝ) ^ k * tildeAlpha lam = tildeAlpha u + tildeAlpha z_k := by
        have h2 := htilde_smul (2 ^ k : ℤ) lam
        rw [hdecomp, htilde_add] at h2; simpa using h2.symm
      have ha : (2 : ℝ) ^ k * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ) =
          (∑ i : Fin n, (u i : ℝ) * Real.log (q i : ℝ)) + ∑ i : Fin n, (z_k i : ℝ) * Real.log (q i : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (2 ^ k : ℤ) * lam i = u i + z_k i := by
          have := congrFun hdecomp i; simpa using this
        have hir : (2 : ℝ) ^ k * (lam i : ℝ) = (u i : ℝ) + (z_k i : ℝ) := by exact_mod_cast hi
        calc (2 : ℝ) ^ k * ((lam i : ℝ) * Real.log (q i : ℝ))
            = ((2 : ℝ) ^ k * (lam i : ℝ)) * Real.log (q i : ℝ) := by ring
          _ = ((u i : ℝ) + (z_k i : ℝ)) * Real.log (q i : ℝ) := by rw [hir]
          _ = (u i : ℝ) * Real.log (q i : ℝ) + (z_k i : ℝ) * Real.log (q i : ℝ) := by ring
      linarith only [ht, ha]
    rw [h1]
    exact le_trans (abs_add_le _ _) (by linarith only [hS₀_diff u hu_mem, hzk_diff])
  -- Step 1: Run `n + 2` doublings via `archimedean_phase1_shift_iterate`!
  have hlogSk_le : Real.log (S_k.card : ℝ) ≤ Real.log (S₀.card : ℝ) :=
    Real.log_le_log (by exact_mod_cast hSk_pos) (by exact_mod_cast hSk_card)
  have hTcurr_logE : (T_curr : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) ≤ (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hE1_r : (1 : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hE_pos
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast hT_le) (Real.log_nonneg (by linarith only [hE1_r]))
  have hvan_big := archimedean_phase1_shift_iterate (T₀ := T_curr) (E_max := 2 * E_max) (k := k)
    hn hH₀ hΔ hq2 hw_log hSk_L hck_bd hSk_E hSk_pos hC_pos (by omega)
    (fun lam _ => htilde_lin lam) hε_pos hδ_nn hη_pos hSk_tilde hSk_diff_err hslab_ratio
    (n + 2) (by
      have : (n + 2) * Δ + Δ = (n + 3) * Δ := by ring
      omega)
    hδ_small1
    (by linarith only [hlogSk_le, hTcurr_logE, harch_const])
    harch_lin
    (by
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) := by positivity
      linarith only [hlogSk_le, hTcurr_logE, harch_err_big, hnn])
    hvan_k
  -- Step 2: Evaluate at half-integer `x = 2 * s + 1 / 2^k` for `s < H₀`, `τ ∈ simplexFinset d (T_curr - (n + 3) * Δ)`!
  let H_big : ℕ := 2 ^ (n + 2) * H₀
  have hH_big_pos : 1 ≤ H_big := Nat.mul_pos (Nat.one_le_pow (n + 2) 2 (by norm_num)) hH₀
  let T_big : ℕ := T_curr - (n + 2) * Δ
  have hT_big_sub : T_big - Δ = T_curr - (n + 3) * Δ := by
    dsimp only [T_big]; rw [Nat.sub_sub, show (n + 2) * Δ + Δ = (n + 3) * Δ by ring]
  let parity : (Fin n → ℤ) → (Fin n → Bool) := fun lam i => decide (lam i % 2 ≠ 0)
  let W_shift : ℝ := ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
  have hW_nn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => by positivity
  -- Prove that for every `s < H₀`, `τ ∈ simplexFinset d (T_curr - (n + 3) * Δ)`, EVERY parity class vanishes!
  have hparity_zero : ∀ s < H₀, ∀ τ ∈ simplexFinset d (T_curr - (n + 3) * Δ), ∀ ε : Fin n → Bool,
      ∑ lam ∈ S_k.filter (fun lam => parity lam = ε),
        (c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
          ∏ i : Fin n, (q i : ℝ) ^ (((((2 ^ k * s + (2 ^ k - 1) : ℕ) : ℤ)) * lam i) + lam i / 2) = 0 := by
    intro s hs τ hτ
    have hτ_big : τ ∈ simplexFinset d (T_big - Δ) := by rwa [hT_big_sub]
    let m_s : ℕ := 2 ^ k * s + (2 ^ k - 1)
    -- Construct exact integer coefficient vector `coeff : (Fin n → Bool) → ℤ` for `Qshift2(s) * PhiLatHalf`!
    have hexp_half_nn : ∀ lam ∈ S_k, ∀ i : Fin n,
        0 ≤ (2 * (s + 1) * L_max i : ℤ) + (m_s : ℤ) * lam i + lam i / 2 := fun lam hlam i => by
      have h1 : ((2 ^ k * (s + 1) : ℕ) : ℤ) * (lam i).natAbs ≤ (2 * (s + 1) * L_max i : ℤ) := by
        have hnat : 2 ^ k * (s + 1) * (lam i).natAbs ≤ 2 * (s + 1) * L_max i := by
          calc 2 ^ k * (s + 1) * (lam i).natAbs = (s + 1) * (2 ^ k * (lam i).natAbs) := by ring
            _ ≤ (s + 1) * (2 * L_max i) := Nat.mul_le_mul_left _ (hSk_L lam hlam i)
            _ = 2 * (s + 1) * L_max i := by ring
        exact_mod_cast hnat
      have hmk_eq : (m_s : ℤ) + 1 = ((2 ^ k * (s + 1) : ℕ) : ℤ) := by
        have h1' : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have hdist : 2 ^ k * (s + 1) = 2 ^ k * s + 2 ^ k := by ring
        dsimp only [m_s]; omega
      have hdiv_ge : -((lam i).natAbs : ℤ) ≤ lam i / 2 := by
        have := neg_abs_le (lam i); rw [Int.abs_eq_natAbs] at this; omega
      have hlam_ge : -((lam i).natAbs : ℤ) ≤ lam i := by
        have := neg_abs_le (lam i); rwa [Int.abs_eq_natAbs] at this
      have hmul_ge : (m_s : ℤ) * (-((lam i).natAbs : ℤ)) ≤ (m_s : ℤ) * lam i :=
        mul_le_mul_of_nonneg_left hlam_ge (Int.natCast_nonneg m_s)
      nlinarith only [h1, hmk_eq, hdiv_ge, hmul_ge]
    let coeff : (Fin n → Bool) → ℤ := fun ε =>
      ∑ lam ∈ S_k.filter (fun lam => parity lam = ε),
        c_k lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
          ∏ i : Fin n, (q i : ℤ) ^ ((2 * (s + 1) * L_max i : ℤ) + (m_s : ℤ) * lam i + lam i / 2).toNat
    -- Identity for `sqEvalConj q coeff σ`!
    have hconj_eq : ∀ σ : Fin n → Bool,
        sqEvalConj q coeff σ = (Qshift2 q L_max s : ℝ) *
          ∑ lam ∈ S_k, (c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            (∏ i : Fin n, if (parity lam i && σ i) then (-1 : ℝ) else 1) *
            Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)) := fun σ => by
      have hterm_eq : ∀ (ε : Fin n → Bool) (lam : Fin n → ℤ),
          lam ∈ S_k.filter (fun x => parity x = ε) →
          ((c_k lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
              ∏ i : Fin n, (q i : ℤ) ^ ((2 * (s + 1) * L_max i : ℤ) + (m_s : ℤ) * lam i + lam i / 2).toNat : ℤ) : ℝ) *
            (∏ i : Fin n, if ε i then (if σ i then -Real.sqrt (q i : ℝ) else Real.sqrt (q i : ℝ)) else 1) =
          (Qshift2 q L_max s : ℝ) *
            ((c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
              (∏ i : Fin n, if (parity lam i && σ i) then (-1 : ℝ) else 1) *
              Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))) := fun ε lam hlam_f => by
        have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
        have hpar : parity lam = ε := (Finset.mem_filter.mp hlam_f).2
        rw [Finset.mul_sum, Real.exp_sum]
        dsimp only [Qshift2]; push_cast
        rw [show ((c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
              ∏ i : Fin n, (q i : ℝ) ^ ((2 * (s + 1) * L_max i : ℤ) + (m_s : ℤ) * lam i + lam i / 2).toNat) *
              (∏ i : Fin n, if ε i then (if σ i then -Real.sqrt (q i : ℝ) else Real.sqrt (q i : ℝ)) else 1) =
            (c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
              ((∏ i : Fin n, (q i : ℝ) ^ ((2 * (s + 1) * L_max i : ℤ) + (m_s : ℤ) * lam i + lam i / 2).toNat) *
               (∏ i : Fin n, if ε i then (if σ i then -Real.sqrt (q i : ℝ) else Real.sqrt (q i : ℝ)) else 1)) by ring]
        rw [show (∏ i : Fin n, (q i : ℝ) ^ (2 * (s + 1) * L_max i)) *
              ((c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
               (∏ i : Fin n, if (parity lam i && σ i) then (-1 : ℝ) else 1) *
               ∏ i : Fin n, Real.exp (((m_s : ℝ) + 1 / 2) * ((lam i : ℝ) * Real.log (q i : ℝ)))) =
            (c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
              ((∏ i : Fin n, (q i : ℝ) ^ (2 * (s + 1) * L_max i)) *
               (∏ i : Fin n, if (parity lam i && σ i) then (-1 : ℝ) else 1) *
               ∏ i : Fin n, Real.exp (((m_s : ℝ) + 1 / 2) * ((lam i : ℝ) * Real.log (q i : ℝ)))) by ring]
        congr 1
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hqi_pos : (0 : ℝ) < (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 0 < q i)
        have hnn := hexp_half_nn lam hlam i
        have hnat_cast : (((2 * (s + 1) * L_max i : ℤ) + (m_s : ℤ) * lam i + lam i / 2).toNat : ℝ) =
            (2 * (s + 1) * L_max i : ℝ) + (m_s : ℝ) * (lam i : ℝ) + ((lam i / 2 : ℤ) : ℝ) := by
          have hz : (((2 * (s + 1) * L_max i : ℤ) + (m_s : ℤ) * lam i + lam i / 2).toNat : ℤ) =
              (2 * (s + 1) * L_max i : ℤ) + (m_s : ℤ) * lam i + lam i / 2 := Int.toNat_of_nonneg hnn
          have := congrArg (Int.cast : ℤ → ℝ) hz; push_cast at this; exact this
        have hpow_exp : (q i : ℝ) ^ ((2 * (s + 1) * L_max i : ℤ) + (m_s : ℤ) * lam i + lam i / 2).toNat =
            Real.exp (((2 * (s + 1) * L_max i : ℝ) + (m_s : ℝ) * (lam i : ℝ) + ((lam i / 2 : ℤ) : ℝ)) *
              Real.log (q i : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqi_pos, hnat_cast, mul_comm]
        have hQ_exp : (q i : ℝ) ^ (2 * (s + 1) * L_max i) =
            Real.exp ((2 * (s + 1) * L_max i : ℝ) * Real.log (q i : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqi_pos, mul_comm]; push_cast; rfl
        have hsqrt_exp : Real.sqrt (q i : ℝ) = Real.exp ((1 / 2 : ℝ) * Real.log (q i : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hqi_pos, mul_comm]
        have hpar_i : parity lam i = ε i := congrFun hpar i
        rw [← hpar_i]
        cases hpi : parity lam i
        · -- Even: `lam i = 2 * (lam i / 2)`!
          have heven : lam i = 2 * (lam i / 2) := by
            have : ¬ (lam i % 2 ≠ 0) := by simpa [parity] using hpi
            omega
          have hdiv_r : ((lam i / 2 : ℤ) : ℝ) = (lam i : ℝ) / 2 := by
            have := congrArg (Int.cast : ℤ → ℝ) heven; push_cast at this; linarith only [this]
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one]
          rw [hpow_exp, hQ_exp, ← Real.exp_add, hdiv_r]
          congr 1; ring
        · -- Odd: `lam i = 2 * (lam i / 2) + 1`!
          have hodd : lam i = 2 * (lam i / 2) + 1 := by
            have : lam i % 2 ≠ 0 := by simpa [parity] using hpi
            omega
          have hdiv_r : ((lam i / 2 : ℤ) : ℝ) + 1 / 2 = (lam i : ℝ) / 2 := by
            have := congrArg (Int.cast : ℤ → ℝ) hodd; push_cast at this; linarith only [this]
          cases σ i
          · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_one]
            rw [hpow_exp, hsqrt_exp, hQ_exp, ← Real.exp_add, ← Real.exp_add]
            congr 1; linear_combination Real.log (q i : ℝ) * hdiv_r
          · simp only [Bool.true_and, ↓reduceIte, mul_neg, mul_one, neg_mul]
            rw [hpow_exp, hsqrt_exp, hQ_exp, ← Real.exp_add, ← Real.exp_add]
            congr 2; linear_combination Real.log (q i : ℝ) * hdiv_r
      dsimp only [sqEvalConj, coeff]
      simp_rw [Int.cast_sum, Finset.sum_mul]
      have h1 : ∑ ε : Fin n → Bool,
            ∑ lam ∈ S_k.filter (fun x => parity x = ε),
              ((c_k lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
                ∏ i : Fin n, (q i : ℤ) ^ ((2 * (s + 1) * L_max i : ℤ) + (m_s : ℤ) * lam i + lam i / 2).toNat : ℤ) : ℝ) *
              (∏ i : Fin n, if ε i then (if σ i then -Real.sqrt (q i : ℝ) else Real.sqrt (q i : ℝ)) else 1) =
          ∑ ε : Fin n → Bool, ∑ lam ∈ S_k.filter (fun x => parity x = ε),
            (Qshift2 q L_max s : ℝ) *
              ((c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
                (∏ i : Fin n, if (parity lam i && σ i) then (-1 : ℝ) else 1) *
                Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))) :=
        Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun lam hlam => hterm_eq ε lam hlam
      rw [h1, Finset.mul_sum,
          ← Finset.sum_fiberwise_of_maps_to (g := parity) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    -- Show `coeff = 0` via `besicovitch_norm_ge_one`!
    have hcoeff_zero : ∀ ε : Fin n → Bool, coeff ε = 0 := by
      by_contra hnz
      push_neg at hnz
      have hnorm := besicovitch_norm_ge_one hinj hprime hnz
      -- Bound `Qshift2(s) ≤ exp (4 * H₀ * W_shift)`!
      have hQ_le : (Qshift2 q L_max s : ℝ) ≤ Real.exp (4 * (H₀ : ℝ) * W_shift) := by
        dsimp only [Qshift2, W_shift]; push_cast
        rw [Finset.mul_sum, Real.exp_sum]
        gcongr with i _
        have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
        have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith only [hqi1]
        calc (q i : ℝ) ^ (2 * (s + 1) * L_max i)
            ≤ (q i : ℝ) ^ (4 * H₀ * L_max i) := pow_le_pow_right₀ hqi1 (Nat.mul_le_mul_right _ (by omega))
          _ = Real.exp (((4 * H₀ * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by
              rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
          _ ≤ Real.exp (4 * (H₀ : ℝ) * ((w i : ℝ) * (L_max i : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_; push_cast
              have hnn : 0 ≤ 4 * (H₀ : ℝ) * (L_max i : ℝ) := by positivity
              have := mul_le_mul_of_nonneg_left (hw_log i) hnn; linarith only [this]
      let A_tot : ℝ := (S_k.card : ℝ) * (C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T_big
      have hA_pos : 0 < A_tot := by
        have h1 : (0 : ℝ) < (S_k.card : ℝ) := by exact_mod_cast hSk_pos
        have h2 : (0 : ℝ) < (C_coef : ℝ) := by exact_mod_cast hC_pos
        have h3 : (0 : ℝ) < ((2 * E_max : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * E_max)
        positivity
      have hlogA_le : Real.log A_tot < 50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) - 2 := by
        have h1 : (0 : ℝ) < (S_k.card : ℝ) := by exact_mod_cast hSk_pos
        have h2 : (0 : ℝ) < (C_coef : ℝ) := by exact_mod_cast hC_pos
        have h3 : (0 : ℝ) < ((2 * E_max : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * E_max)
        have hlogA : Real.log A_tot = Real.log (S_k.card : ℝ) + Real.log (C_coef : ℝ) +
            (T_big : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) := by
          dsimp only [A_tot]
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h1.ne' h2.ne', Real.log_pow]
        have hTb_le : (T_big : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) ≤ (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          have hE1_r : (1 : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hE_pos
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast (show T_big ≤ T₀ by dsimp only [T_big]; omega))
            (Real.log_nonneg (by linarith only [hE1_r]))
        linarith only [hlogA, hlogSk_le, hTb_le, harch_const]
      -- Bound EVERY conjugate `|sqEvalConj q coeff σ| ≤ exp (102 * n * H₀ * Δ)`!
      have hms_half_le : (m_s : ℝ) + 1 / 2 ≤ (H₀ : ℝ) * (2 : ℝ) ^ k := by
        have hnat : m_s + 1 = 2 ^ k * (s + 1) := by
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have hdist : 2 ^ k * (s + 1) = 2 ^ k * s + 2 ^ k := by ring
          dsimp only [m_s]; omega
        have hnat_le : m_s + 1 ≤ 2 ^ k * H₀ := by rw [hnat]; exact Nat.mul_le_mul_left _ hs
        have hcast : (m_s : ℝ) + 1 ≤ (2 : ℝ) ^ k * (H₀ : ℝ) := by exact_mod_cast hnat_le
        linarith only [hcast]
      have hconj_bd : ∀ σ : Fin n → Bool, |sqEvalConj q coeff σ| ≤ Real.exp (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) := fun σ => by
        rw [hconj_eq σ, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hsum_bd : |∑ lam ∈ S_k, (c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            (∏ i : Fin n, if (parity lam i && σ i) then (-1 : ℝ) else 1) *
            Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))| ≤
            A_tot * Real.exp (6 * (H₀ : ℝ) * ε_slab + 1) := by
          calc _ ≤ ∑ lam ∈ S_k, |(c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
                (∏ i : Fin n, if (parity lam i && σ i) then (-1 : ℝ) else 1) *
                Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _lam ∈ S_k, ((C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T_big * Real.exp (6 * (H₀ : ℝ) * ε_slab + 1)) := by
              refine Finset.sum_le_sum fun lam hlam => ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
              have hsgn1 : |∏ i : Fin n, if (parity lam i && σ i) then (-1 : ℝ) else 1| = 1 := by
                rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => by split_ifs <;> norm_num
              rw [hsgn1, mul_one]
              have hc1 : |(c_k lam : ℝ)| ≤ (C_coef : ℝ) := by exact_mod_cast hck_bd lam hlam
              have he1 : |∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)| ≤ ((2 * E_max : ℕ) : ℝ) ^ T_big := by
                rw [Finset.abs_prod]
                have hτ_le : ∑ j : Fin d, τ j ≤ T_big := le_trans (mem_simplexFinset.mp hτ_big) (Nat.sub_le T_big Δ)
                calc ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)|
                    ≤ ∏ j : Fin d, ((2 * E_max : ℕ) : ℝ) ^ (τ j) := by
                      gcongr with j _; rw [abs_pow]
                      exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hSk_E lam hlam j) _
                  _ = ((2 * E_max : ℕ) : ℝ) ^ (∑ j : Fin d, τ j) := Finset.prod_pow_eq_pow_sum _ _ _
                  _ ≤ ((2 * E_max : ℕ) : ℝ) ^ T_big := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 2 * E_max)) hτ_le
              have hexp1 : Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)) ≤
                  Real.exp (6 * (H₀ : ℝ) * ε_slab + 1) := by
                refine Real.exp_le_exp.mpr ?_
                set α_lam := ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)
                have h2kα : (2 : ℝ) ^ k * |α_lam| ≤ 2 * ε_slab + 2 * δ_err := by
                  have htri : (2 : ℝ) ^ k * α_lam = (2 : ℝ) ^ k * tildeAlpha lam - (2 : ℝ) ^ k * (tildeAlpha lam - α_lam) := by ring
                  have h1 : |(2 : ℝ) ^ k * α_lam| ≤ |(2 : ℝ) ^ k * tildeAlpha lam| + |(2 : ℝ) ^ k * (tildeAlpha lam - α_lam)| := by
                    rw [htri]; exact abs_sub _ _
                  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at h1
                  linarith only [h1, hSk_tilde lam hlam, hSk_diff_err lam hlam]
                have hδH0 : 2 * (H₀ : ℝ) * δ_err ≤ 1 := by
                  have hH0_le : (H₀ : ℝ) ≤ ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) := by
                    exact_mod_cast Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow (n + 2) 2 (by norm_num))
                  nlinarith only [hH0_le, hδ_small1, hδ_nn]
                calc ((m_s : ℝ) + 1 / 2) * α_lam
                    ≤ ((m_s : ℝ) + 1 / 2) * |α_lam| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
                  _ ≤ ((H₀ : ℝ) * (2 : ℝ) ^ k) * |α_lam| := mul_le_mul_of_nonneg_right hms_half_le (abs_nonneg _)
                  _ = (H₀ : ℝ) * ((2 : ℝ) ^ k * |α_lam|) := by ring
                  _ ≤ (H₀ : ℝ) * (2 * ε_slab + 2 * δ_err) := mul_le_mul_of_nonneg_left h2kα (Nat.cast_nonneg H₀)
                  _ ≤ 6 * (H₀ : ℝ) * ε_slab + 1 := by nlinarith only [hδH0, hε_pos, show (0 : ℝ) ≤ (H₀ : ℝ) from Nat.cast_nonneg H₀]
              exact mul_le_mul (mul_le_mul hc1 he1 (by positivity) (by positivity)) hexp1 (Real.exp_pos _).le (by positivity)
            _ = A_tot * Real.exp (6 * (H₀ : ℝ) * ε_slab + 1) := by
              simp [Finset.sum_const, nsmul_eq_mul, A_tot]; ring
        calc (Qshift2 q L_max s : ℝ) * _
            ≤ Real.exp (4 * (H₀ : ℝ) * W_shift) * (A_tot * Real.exp (6 * (H₀ : ℝ) * ε_slab + 1)) :=
              mul_le_mul hQ_le hsum_bd (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (4 * (H₀ : ℝ) * W_shift + Real.log A_tot + 6 * (H₀ : ℝ) * ε_slab + 1) := by
              conv_lhs => rw [← Real.exp_log hA_pos]
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hlin := mul_lt_mul_of_pos_left harch_lin (by exact_mod_cast hH₀ : (0 : ℝ) < (H₀ : ℝ))
              have h1 : (1 : ℝ) ≤ (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) := by
                have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                have hh1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀
                have hd1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
                have hnh : (1 : ℝ) ≤ (n : ℝ) * (H₀ : ℝ) := by nlinarith only [hn1, hh1]
                nlinarith only [hnh, hd1]
              dsimp only [W_shift]
              linarith only [hlogA_le, hlin, h1]
      -- Bound `|sqEvalConj q coeff false|` using `shifted_hermite_eval_bound` at `x = 2 * s + 1 / 2^k`!
      let x_half : ℝ := (2 * (s : ℝ)) + 1 / (2 : ℝ) ^ k
      have hx_half_mem : x_half ∈ Set.Icc (0 : ℝ) (4 * (H_big : ℝ)) := by
        constructor
        · dsimp only [x_half]; positivity
        · have h1 : 1 / (2 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
          have h2 : (H₀ : ℝ) ≤ (H_big : ℝ) := by
            dsimp only [H_big]; exact_mod_cast Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow (n + 2) 2 (by norm_num))
          have h3 : (s : ℝ) + 1 ≤ (H₀ : ℝ) := by exact_mod_cast hs
          dsimp only [x_half]; linarith only [h1, h2, h3]
      have hΔ_le_Tbig : Δ ≤ T_big := by
        have hsum : (n + 2) * Δ + Δ = (n + 3) * Δ := by ring
        dsimp only [T_big]; omega
      have hfx := shifted_hermite_eval_bound (H := H_big) (T := T_big) (E_max := 2 * E_max) (k := k)
        hn hH_big_pos hΔ hΔ_le_Tbig
        hq2 hck_bd hSk_E hSk_pos hC_pos (by omega)
        (fun lam _ => htilde_lin lam) hε_pos hδ_nn hSk_tilde hSk_diff_err hslab_ratio hδ_small1
        hvan_big hτ_big hx_half_mem
      dsimp only at hfx
      let f_half : ℝ → ℝ := fun t =>
        ∑ lam ∈ S_k, ((c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j))) *
          Real.exp (t * ((2 : ℝ) ^ k * tildeAlpha lam / 2) + (((2 ^ k - 1 : ℕ) : ℝ) * tildeAlpha lam))
      let M_d : ℝ := A_tot * (max 1 ε_slab) ^ Δ * Real.exp (6 * (H_big : ℝ) * ε_slab) * (8 * (H_big : ℝ) * δ_err)
      have hfalse_eq : sqEvalConj q coeff (fun _ => false) = (Qshift2 q L_max s : ℝ) *
          ∑ lam ∈ S_k, (c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)) := by
        rw [hconj_eq (fun _ => false)]
        congr 1; refine Finset.sum_congr rfl fun lam _ => by simp
      have hdiff_half : |f_half x_half - ∑ lam ∈ S_k, (c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
          Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))| ≤ M_d := by
        dsimp only [f_half]; rw [← Finset.sum_sub_distrib]
        have hx_arg : ∀ lam, x_half * ((2 : ℝ) ^ k * tildeAlpha lam / 2) +
            (((2 ^ k - 1 : ℕ) : ℝ) * tildeAlpha lam) = ((m_s : ℝ) + 1 / 2) * tildeAlpha lam := fun lam => by
          dsimp only [x_half, m_s]
          have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := by positivity
          push_cast; field_simp [h2k_ne]; ring
        have hH0_le_big : (H₀ : ℝ) ≤ (H_big : ℝ) := by
          dsimp only [H_big]; exact_mod_cast Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow (n + 2) 2 (by norm_num))
        calc |∑ lam ∈ S_k, (((c_k lam : ℝ) * ∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
                Real.exp (x_half * ((2 : ℝ) ^ k * tildeAlpha lam / 2) + (((2 ^ k - 1 : ℕ) : ℝ) * tildeAlpha lam)) -
                ((c_k lam : ℝ) * ∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
                Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)))|
            ≤ ∑ lam ∈ S_k, |((c_k lam : ℝ) * ∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
                (Real.exp (((m_s : ℝ) + 1 / 2) * tildeAlpha lam) -
                  Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)))| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun lam _ => ?_)
              rw [hx_arg lam, ← mul_sub]
          _ ≤ ∑ _lam ∈ S_k, ((C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T_big *
                (Real.exp (6 * (H_big : ℝ) * ε_slab) * (8 * (H_big : ℝ) * δ_err))) := by
              refine Finset.sum_le_sum fun lam hlam => ?_
              rw [abs_mul]
              have ha_le : |(c_k lam : ℝ) * ∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)| ≤
                  (C_coef : ℝ) * ((2 * E_max : ℕ) : ℝ) ^ T_big := by
                rw [abs_mul, Finset.abs_prod]
                have h1 : |(c_k lam : ℝ)| ≤ (C_coef : ℝ) := by exact_mod_cast hck_bd lam hlam
                have h2 : ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)| ≤ ((2 * E_max : ℕ) : ℝ) ^ T_big := by
                  have hτ_le : ∑ j : Fin d, τ j ≤ T_big := le_trans (mem_simplexFinset.mp hτ_big) (Nat.sub_le T_big Δ)
                  calc ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)|
                      ≤ ∏ j : Fin d, ((2 * E_max : ℕ) : ℝ) ^ (τ j) := by
                        gcongr with j _; rw [abs_pow]
                        exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hSk_E lam hlam j) _
                    _ = ((2 * E_max : ℕ) : ℝ) ^ (∑ j : Fin d, τ j) := Finset.prod_pow_eq_pow_sum _ _ _
                    _ ≤ ((2 * E_max : ℕ) : ℝ) ^ T_big := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 2 * E_max)) hτ_le
                exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
              have hdiff_lam : |Real.exp (((m_s : ℝ) + 1 / 2) * tildeAlpha lam) -
                  Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))| ≤
                  Real.exp (6 * (H_big : ℝ) * ε_slab) * (8 * (H_big : ℝ) * δ_err) := by
                set α_lam := ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)
                have hfac : Real.exp (((m_s : ℝ) + 1 / 2) * tildeAlpha lam) - Real.exp (((m_s : ℝ) + 1 / 2) * α_lam) =
                    Real.exp (((m_s : ℝ) + 1 / 2) * tildeAlpha lam) *
                      (1 - Real.exp (((m_s : ℝ) + 1 / 2) * (α_lam - tildeAlpha lam))) := by
                  rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
                rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
                have harg_le : |((m_s : ℝ) + 1 / 2) * (α_lam - tildeAlpha lam)| ≤ 2 * (H_big : ℝ) * δ_err := by
                  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m_s : ℝ) + 1 / 2), abs_sub_comm]
                  have hd := hSk_diff_err lam hlam
                  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at hd
                  calc ((m_s : ℝ) + 1 / 2) * |tildeAlpha lam - α_lam|
                      ≤ ((H₀ : ℝ) * (2 : ℝ) ^ k) * |tildeAlpha lam - α_lam| :=
                        mul_le_mul_of_nonneg_right hms_half_le (abs_nonneg _)
                    _ = (H₀ : ℝ) * ((2 : ℝ) ^ k * |tildeAlpha lam - α_lam|) := by ring
                    _ ≤ (H₀ : ℝ) * (2 * δ_err) := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg H₀)
                    _ ≤ (H_big : ℝ) * (2 * δ_err) := mul_le_mul_of_nonneg_right hH0_le_big (by positivity)
                    _ = 2 * (H_big : ℝ) * δ_err := by ring
                have hexp_sub : |Real.exp (((m_s : ℝ) + 1 / 2) * (α_lam - tildeAlpha lam)) - 1| ≤ 8 * (H_big : ℝ) * δ_err := by
                  have hnn : 0 ≤ (H_big : ℝ) * δ_err := by positivity
                  have h1 := Real.abs_exp_sub_one_le (le_trans harg_le (by linarith only [hδ_small1, hnn]))
                  linarith only [h1, harg_le, hnn]
                have hexp_m : Real.exp (((m_s : ℝ) + 1 / 2) * tildeAlpha lam) ≤ Real.exp (6 * (H_big : ℝ) * ε_slab) := by
                  refine Real.exp_le_exp.mpr ?_
                  have ht := hSk_tilde lam hlam
                  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at ht
                  calc ((m_s : ℝ) + 1 / 2) * tildeAlpha lam
                      ≤ ((m_s : ℝ) + 1 / 2) * |tildeAlpha lam| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
                    _ ≤ ((H₀ : ℝ) * (2 : ℝ) ^ k) * |tildeAlpha lam| := mul_le_mul_of_nonneg_right hms_half_le (abs_nonneg _)
                    _ = (H₀ : ℝ) * ((2 : ℝ) ^ k * |tildeAlpha lam|) := by ring
                    _ ≤ (H₀ : ℝ) * (2 * ε_slab) := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg H₀)
                    _ ≤ 6 * (H_big : ℝ) * ε_slab := by nlinarith only [hH0_le_big, hε_pos, show (0 : ℝ) ≤ (H₀ : ℝ) from Nat.cast_nonneg H₀]
                exact mul_le_mul hexp_m hexp_sub (abs_nonneg _) (Real.exp_pos _).le
              exact mul_le_mul ha_le hdiff_lam (abs_nonneg _) (by positivity)
          _ = A_tot * Real.exp (6 * (H_big : ℝ) * ε_slab) * (8 * (H_big : ℝ) * δ_err) := by
              simp [Finset.sum_const, nsmul_eq_mul, A_tot]; ring
          _ ≤ M_d := by
              dsimp only [M_d]
              have h1 : (1 : ℝ) ≤ (max 1 ε_slab) ^ Δ := one_le_pow₀ (le_max_left 1 _)
              have hnn : 0 ≤ A_tot * Real.exp (6 * (H_big : ℝ) * ε_slab) * (8 * (H_big : ℝ) * δ_err) := by positivity
              have := mul_le_mul_of_nonneg_left h1 hnn; linarith only [this]
      -- Now multiply `|sqEvalConj q coeff false|` by `∏_{σ ≠ false} |sqEvalConj q coeff σ|` and show `< 1`!
      have hprod_other : ∏ σ ∈ Finset.univ.erase (fun _ : Fin n => false), |sqEvalConj q coeff σ| ≤
          Real.exp ((2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) := by
        calc ∏ σ ∈ Finset.univ.erase (fun _ : Fin n => false), |sqEvalConj q coeff σ|
            ≤ ∏ _σ ∈ Finset.univ.erase (fun _ : Fin n => false), Real.exp (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) := by
              gcongr with σ _
              exact hconj_bd σ
          _ = (Real.exp (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) ^ ((Finset.univ.erase (fun _ : Fin n => false)).card) :=
              Finset.prod_const _
          _ = Real.exp (((Finset.univ.erase (fun _ : Fin n => false)).card : ℝ) * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) := by
              rw [← Real.exp_natCast_mul]
          _ ≤ Real.exp ((2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) := by
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity))
              have hcard_le : (Finset.univ.erase (fun _ : Fin n => false)).card ≤ 2 ^ n := by
                calc (Finset.univ.erase (fun _ : Fin n => false)).card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
                      Finset.card_erase_le
                  _ = 2 ^ n := by simp
              exact_mod_cast hcard_le
      have hHbig_eq : (H_big : ℝ) = 4 * (2 : ℝ) ^ n * (H₀ : ℝ) := by
        dsimp only [H_big]; push_cast; rw [pow_add]; ring
      have hH0_le_big : (H₀ : ℝ) ≤ (H_big : ℝ) := by
        dsimp only [H_big]; exact_mod_cast Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow (n + 2) 2 (by norm_num))
      have hexp_m2 : Real.exp (-2 : ℝ) < 1 / 3 := by
        have he2 : (3 : ℝ) < Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) he2
      have hterm1 : (Qshift2 q L_max s : ℝ) *
          (A_tot * Real.exp (6 * (H_big : ℝ) * ε_slab - 100 * (n : ℝ) * (H_big : ℝ) * (Δ : ℝ))) *
          Real.exp ((2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) < 1 / 3 := by
        have hlin_big := mul_lt_mul_of_pos_left harch_lin (by exact_mod_cast hH_big_pos : (0 : ℝ) < (H_big : ℝ))
        have hW_big : 4 * (H₀ : ℝ) * W_shift ≤ 4 * (H_big : ℝ) * W_shift := by gcongr
        have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have hnn_nHΔ : 0 ≤ (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) := by positivity
        have hRHS_nn : 0 ≤ A_tot * Real.exp (6 * (H_big : ℝ) * ε_slab - 100 * (n : ℝ) * (H_big : ℝ) * (Δ : ℝ)) :=
          mul_nonneg hA_pos.le (Real.exp_pos _).le
        calc _ ≤ Real.exp (4 * (H₀ : ℝ) * W_shift) *
              (A_tot * Real.exp (6 * (H_big : ℝ) * ε_slab - 100 * (n : ℝ) * (H_big : ℝ) * (Δ : ℝ))) *
              Real.exp ((2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_le hRHS_nn) (Real.exp_pos _).le
          _ = Real.exp (4 * (H₀ : ℝ) * W_shift) * Real.exp (Real.log A_tot) *
              Real.exp (6 * (H_big : ℝ) * ε_slab - 100 * (n : ℝ) * (H_big : ℝ) * (Δ : ℝ)) *
              Real.exp ((2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) := by
              rw [Real.exp_log hA_pos]; ring
          _ = Real.exp (4 * (H₀ : ℝ) * W_shift + Real.log A_tot + 6 * (H_big : ℝ) * ε_slab -
                100 * (n : ℝ) * (H_big : ℝ) * (Δ : ℝ) +
                (2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-2) := by
              refine Real.exp_le_exp.mpr ?_
              dsimp only [W_shift] at hW_big ⊢
              rw [hHbig_eq] at hlin_big hW_big ⊢
              nlinarith only [hlogA_le, hW_big, hlin_big, h2n_ge1, hnn_nHΔ]
          _ < 1 / 3 := hexp_m2
      have hterm2 : (Qshift2 q L_max s : ℝ) * (((8 * (H_big : ℝ)) ^ (H_big * Δ + 2) + 1) * M_d) *
          Real.exp ((2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) < 2 / 3 := by
        have hHb1 : (1 : ℝ) ≤ (H_big : ℝ) := by exact_mod_cast hH_big_pos
        have h8H_ge1 : (1 : ℝ) ≤ 8 * (H_big : ℝ) := by linarith only [hHb1]
        have hadd_le : (8 * (H_big : ℝ)) ^ (H_big * Δ + 2) + 1 ≤ 2 * (8 * (H_big : ℝ)) ^ (H_big * Δ + 2) := by
          linarith only [one_le_pow₀ h8H_ge1 (n := H_big * Δ + 2)]
        have hδ_lt_arg : 8 * (H_big : ℝ) * δ_err ≤ 8 * (H_big : ℝ) * δ_err + η_floor := by linarith only [hη_pos]
        have harg_pos : 0 < 8 * (H_big : ℝ) * δ_err + η_floor := add_pos_of_nonneg_of_pos (by positivity) hη_pos
        have h8H_pos : 0 < 8 * (H_big : ℝ) := by linarith only [h8H_ge1]
        have hmax_pos : 0 < max 1 ε_slab := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
        have hMd_nn : 0 ≤ M_d := by
          dsimp only [M_d]
          exact mul_nonneg (mul_nonneg (mul_nonneg hA_pos.le (pow_nonneg hmax_pos.le _)) (Real.exp_pos _).le) (by positivity)
        have hW_big : 4 * (H₀ : ℝ) * W_shift ≤ 4 * (H_big : ℝ) * W_shift := by gcongr
        have hlogA_eq : Real.log A_tot = Real.log (S_k.card : ℝ) + Real.log (C_coef : ℝ) +
            (T_big : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) := by
          have h1 : (0 : ℝ) < (S_k.card : ℝ) := by exact_mod_cast hSk_pos
          have h2 : (0 : ℝ) < (C_coef : ℝ) := by exact_mod_cast hC_pos
          have h3 : (0 : ℝ) < ((2 * E_max : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * E_max)
          dsimp only [A_tot]
          rw [Real.log_mul (mul_pos h1 h2).ne' (pow_pos h3 T_big).ne', Real.log_mul h1.ne' h2.ne', Real.log_pow]
        have hTb_le : (T_big : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) ≤ (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          have hE1_r : (1 : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hE_pos
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast (show T_big ≤ T₀ by dsimp only [T_big]; omega))
            (Real.log_nonneg (by linarith only [hE1_r]))
        have hprod_le : (Qshift2 q L_max s : ℝ) * (((8 * (H_big : ℝ)) ^ (H_big * Δ + 2) + 1) * M_d) *
            Real.exp ((2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) ≤ 2 * Real.exp (-2) := by
          calc _ ≤ Real.exp (4 * (H₀ : ℝ) * W_shift) * (2 * (8 * (H_big : ℝ)) ^ (H_big * Δ + 2) *
                (A_tot * (max 1 ε_slab) ^ Δ * Real.exp (6 * (H_big : ℝ) * ε_slab) *
                  (8 * (H_big : ℝ) * δ_err + η_floor))) *
                Real.exp ((2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) := by
                have hM_le : M_d ≤ A_tot * (max 1 ε_slab) ^ Δ * Real.exp (6 * (H_big : ℝ) * ε_slab) *
                    (8 * (H_big : ℝ) * δ_err + η_floor) :=
                  mul_le_mul_of_nonneg_left hδ_lt_arg (mul_nonneg (mul_nonneg hA_pos.le (pow_nonneg hmax_pos.le _)) (Real.exp_pos _).le)
                have h1 := mul_le_mul hadd_le hM_le hMd_nn (mul_nonneg (by norm_num) (pow_nonneg h8H_pos.le _))
                have h2 := mul_le_mul hQ_le h1 (mul_nonneg (add_nonneg (pow_nonneg h8H_pos.le _) zero_le_one) hMd_nn) (Real.exp_pos _).le
                exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ = 2 * Real.exp (4 * (H₀ : ℝ) * W_shift + Real.log A_tot + 6 * (H_big : ℝ) * ε_slab +
                  ((H_big * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H_big : ℝ)) +
                  (Δ : ℝ) * Real.log (max 1 ε_slab) +
                  Real.log (8 * (H_big : ℝ) * δ_err + η_floor) +
                  (2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))) := by
                have hA_exp : A_tot = Real.exp (Real.log A_tot) := (Real.exp_log hA_pos).symm
                have harg_exp : 8 * (H_big : ℝ) * δ_err + η_floor = Real.exp (Real.log (8 * (H_big : ℝ) * δ_err + η_floor)) :=
                  (Real.exp_log harg_pos).symm
                have h8_exp : (8 * (H_big : ℝ)) ^ (H_big * Δ + 2) =
                    Real.exp (((H_big * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H_big : ℝ))) := by
                  rw [← Real.log_pow, Real.exp_log (pow_pos h8H_pos _)]
                have hm_exp : (max 1 ε_slab) ^ Δ = Real.exp ((Δ : ℝ) * Real.log (max 1 ε_slab)) := by
                  rw [← Real.log_pow, Real.exp_log (pow_pos hmax_pos _)]
                conv_lhs => rw [hA_exp, harg_exp, h8_exp, hm_exp]
                rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
                ring
            _ ≤ 2 * Real.exp (-2) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
                dsimp only [W_shift] at hW_big ⊢
                linarith only [hlogA_eq, hlogSk_le, hTb_le, hW_big, harch_err_big]
        linarith only [hprod_le, hexp_m2]
      -- Combine!
      have hfalse_le : |sqEvalConj q coeff (fun _ => false)| ≤
          (Qshift2 q L_max s : ℝ) * (A_tot * Real.exp (6 * (H_big : ℝ) * ε_slab - 100 * (n : ℝ) * (H_big : ℝ) * (Δ : ℝ)) +
            ((8 * (H_big : ℝ)) ^ (H_big * Δ + 2) + 1) * M_d) := by
        rw [hfalse_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        set val := ∑ lam ∈ S_k, (c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            Real.exp (((m_s : ℝ) + 1 / 2) * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))
        have htri : |val| ≤ |f_half x_half| + |f_half x_half - val| := by
          have : val = f_half x_half - (f_half x_half - val) := by ring
          conv_lhs => rw [this]
          exact abs_sub _ _
        linarith only [htri, hfx, hdiff_half]
      have hnorm_lt1 : ∏ σ : Fin n → Bool, |sqEvalConj q coeff σ| < 1 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (fun _ : Fin n => false))]
        have hmul := mul_le_mul hfalse_le hprod_other (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        rw [mul_add, add_mul] at hmul
        linarith only [hmul, hterm1, hterm2]
      linarith only [hnorm, hnorm_lt1]
    -- Translate `coeff ε = 0` to vanishing of the parity subsum!
    intro ε
    have h0 := congrArg (Int.cast : ℤ → ℝ) (hcoeff_zero ε)
    have hQ_pos : (0 : ℝ) < (Qshift2 q L_max s : ℝ) := by
      dsimp only [Qshift2]
      exact Nat.cast_pos.mpr (Finset.prod_pos fun i _ => pow_pos (by have := hq2 i; omega) _)
    have hmul_eq : (coeff ε : ℝ) = (Qshift2 q L_max s : ℝ) *
        ∑ lam ∈ S_k.filter (fun lam => parity lam = ε),
          (c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            ∏ i : Fin n, (q i : ℝ) ^ (((m_s : ℤ) * lam i) + lam i / 2) := by
      dsimp only [coeff, Qshift2]
      rw [Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun lam hlam_f => ?_
      have hlam : lam ∈ S_k := (Finset.mem_filter.mp hlam_f).1
      rw [show (∏ i : Fin n, (q i : ℝ) ^ (2 * (s + 1) * L_max i)) *
            ((c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
              ∏ i : Fin n, (q i : ℝ) ^ ((m_s : ℤ) * lam i + lam i / 2)) =
          (c_k lam : ℝ) * (∏ j : Fin d, (etaLat lam j : ℝ) ^ (τ j)) *
            ((∏ i : Fin n, (q i : ℝ) ^ (2 * (s + 1) * L_max i)) *
              ∏ i : Fin n, (q i : ℝ) ^ ((m_s : ℤ) * lam i + lam i / 2)) by ring]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hqi_ne : (q i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
      rw [← zpow_natCast (q i : ℝ) (2 * (s + 1) * L_max i), ← zpow_add₀ hqi_ne, ← zpow_natCast (q i : ℝ)]
      congr 1
      have hnn := hexp_half_nn lam hlam i
      rw [Int.toNat_of_nonneg hnn]
      push_cast; ring
    rw [hmul_eq, Int.cast_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hQ_pos.ne'
  -- Step 3: Pick nonzero anchor `ν₀ ∈ S_k`, shift & halve `ν' = (lam - ν₀) / 2`, and invert binomials!
  rcases hck_nz with ⟨ν₀, hν₀_mem, hν₀_nz⟩
  let ε₀ : Fin n → Bool := parity ν₀
  let S_par : Finset (Fin n → ℤ) := S_k.filter (fun lam => parity lam = ε₀)
  have hν₀_par : ν₀ ∈ S_par := Finset.mem_filter.mpr ⟨hν₀_mem, rfl⟩
  let halve : (Fin n → ℤ) → (Fin n → ℤ) := fun lam i => (lam i - ν₀ i) / 2
  have hhalve_even : ∀ lam ∈ S_par, ∀ i : Fin n, lam i = ν₀ i + 2 * halve lam i := fun lam hlam i => by
    have hpar : parity lam i = parity ν₀ i := congrFun (Finset.mem_filter.mp hlam).2 i
    dsimp only [parity, halve] at hpar ⊢
    by_cases h1 : lam i % 2 = 0 <;> by_cases h2 : ν₀ i % 2 = 0 <;> simp_all <;> omega
  let S_next : Finset (Fin n → ℤ) := S_par.image halve
  let c_next : (Fin n → ℤ) → ℤ := fun ν' => c_k (fun i => ν₀ i + 2 * ν' i)
  let z_next : Fin n → ℤ := z_k - ((2 ^ k : ℤ) • ν₀)
  refine ⟨S_next, c_next, z_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) hSk_card)
  · intro ν' hν'
    rcases Finset.mem_image.mp hν' with ⟨lam, hlam, rfl⟩
    have hlam_k : lam ∈ S_k := (Finset.mem_filter.mp hlam).1
    rcases hSk_span lam hlam_k with ⟨cl, hcl⟩
    rcases hSk_span ν₀ hν₀_mem with ⟨c0, hc0⟩
    refine hsat (halve lam) ⟨cl - c0, ?_⟩
    funext i
    have h2 := hhalve_even lam hlam i
    have hl := congrFun hcl i; have h0 := congrFun hc0 i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib] at hl h0 ⊢
    linarith only [h2, hl, h0]
  · refine ⟨0, ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨ν₀, hν₀_par, ?_⟩
      funext i; simp [halve]
    · dsimp only [c_next]
      have : (fun i => ν₀ i + 2 * (0 : Fin n → ℤ) i) = ν₀ := by funext i; simp
      rwa [this]
  · intro ν' hν'
    rcases Finset.mem_image.mp hν' with ⟨lam, hlam, rfl⟩
    have heq : (fun i => ν₀ i + 2 * halve lam i) = lam := funext fun i => (hhalve_even lam hlam i).symm
    dsimp only [c_next]; rw [heq]
    exact hck_bd lam (Finset.mem_filter.mp hlam).1
  · right
    have hneg_eq : -z_next = ((2 ^ k : ℤ) • ν₀) - z_k := by dsimp only [z_next]; abel
    rw [hneg_eq]
    exact hSk_diff ν₀ hν₀_mem
  · intro ν' hν'
    rcases Finset.mem_image.mp hν' with ⟨lam, hlam, rfl⟩
    have hrew : ((2 ^ (k + 1) : ℤ) • halve lam) - z_next = ((2 ^ k : ℤ) • lam) - z_k := by
      funext i
      have h2 := hhalve_even lam hlam i
      dsimp only [z_next]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      linear_combination -(2 ^ k : ℤ) * h2
    rw [hrew]
    exact hSk_diff lam (Finset.mem_filter.mp hlam).1
  · -- Vanishing of `PhiLatShift S_next c_next etaLat q (k + 1) σ s` via binomial inversion!
    intro s hs σ hσ
    let m_s : ℕ := 2 ^ k * s + (2 ^ k - 1)
    let m_next : ℕ := 2 ^ (k + 1) * s + (2 ^ (k + 1) - 1)
    have hm_next_eq : (m_next : ℤ) = 2 * (m_s : ℤ) + 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      have h2s : 2 ^ (k + 1) * s = 2 * (2 ^ k * s) := by rw [h2]; ring
      dsimp only [m_s, m_next]; omega
    have hhalve_inj : Set.InjOn halve (S_par : Set (Fin n → ℤ)) := fun x hx y hy hxy => by
      funext i
      have hx' := hhalve_even x hx i
      have hy' := hhalve_even y hy i
      have hxyi := congrFun hxy i
      linarith only [hx', hy', hxyi]
    let g : (Fin n → ℤ) → ℚ := fun ν' =>
      (c_next ν' : ℚ) * ∏ i : Fin n, (q i : ℚ) ^ ((m_next : ℤ) * ν' i)
    have hvan_shift : ∀ τ ∈ simplexFinset d (T_curr - (n + 3) * Δ),
        ∑ ν' ∈ S_next, g ν' * (∏ j : Fin d, ((etaLat ν₀ j : ℚ) + 2 * (etaLat ν' j : ℚ)) ^ (τ j)) = 0 := by
      intro τ hτ
      have h0_real := hparity_zero s hs τ hτ ε₀
      have h0_rat : ∑ lam ∈ S_par, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
          ∏ i : Fin n, (q i : ℚ) ^ ((m_s : ℤ) * lam i + lam i / 2) = 0 := by
        apply Rat.cast_injective (α := ℝ)
        simpa [Rat.cast_sum, Rat.cast_mul, Rat.cast_prod, Rat.cast_zpow, Rat.cast_pow,
          Rat.cast_intCast, Rat.cast_natCast, S_par, m_s] using h0_real
      have hfac_ne : (∏ i : Fin n, (q i : ℚ) ^ ((m_s : ℤ) * ν₀ i + ν₀ i / 2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))
      have hrewrite : ∑ lam ∈ S_par, (c_k lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
            ∏ i : Fin n, (q i : ℚ) ^ ((m_s : ℤ) * lam i + lam i / 2) =
          (∏ i : Fin n, (q i : ℚ) ^ ((m_s : ℤ) * ν₀ i + ν₀ i / 2)) *
            ∑ ν' ∈ S_next, g ν' * (∏ j : Fin d, ((etaLat ν₀ j : ℚ) + 2 * (etaLat ν' j : ℚ)) ^ (τ j)) := by
        rw [Finset.mul_sum, Finset.sum_image hhalve_inj]
        refine Finset.sum_congr rfl fun lam hlam => ?_
        have hlam_eq : lam = ν₀ + (2 : ℤ) • halve lam := by
          funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact hhalve_even lam hlam i
        have hc_eq : c_next (halve lam) = c_k lam := by
          dsimp only [c_next]
          have : (fun i => ν₀ i + 2 * halve lam i) = lam := funext fun i => (hhalve_even lam hlam i).symm
          rw [this]
        have heta_eq : ∀ j : Fin d, (etaLat lam j : ℚ) = (etaLat ν₀ j : ℚ) + 2 * (etaLat (halve lam) j : ℚ) := fun j => by
          conv_lhs => rw [hlam_eq]
          rw [heta_add, heta_smul]; push_cast; ring
        have hq_eq : ∏ i : Fin n, (q i : ℚ) ^ ((m_s : ℤ) * lam i + lam i / 2) =
            (∏ i : Fin n, (q i : ℚ) ^ ((m_s : ℤ) * ν₀ i + ν₀ i / 2)) *
              (∏ i : Fin n, (q i : ℚ) ^ ((m_next : ℤ) * halve lam i)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
          rw [← zpow_add₀ hqi_ne]
          congr 1
          have h2 := hhalve_even lam hlam i
          have hdiv : lam i / 2 = ν₀ i / 2 + halve lam i := by
            rw [h2]; omega
          linear_combination (m_s : ℤ) * h2 + hdiv - halve lam i * hm_next_eq
        dsimp only [g]
        rw [hc_eq, hq_eq]
        simp_rw [heta_eq]; ring
      rw [hrewrite] at h0_rat
      exact (mul_eq_zero.mp h0_rat).resolve_left hfac_ne
    have hfin := multivar_binomial_shift_cancel S_next g (fun j => (etaLat ν₀ j : ℚ))
      (fun ν' j => (etaLat ν' j : ℚ)) hvan_shift σ hσ
    dsimp only [PhiLatShift]
    rw [← hfin]
    refine Finset.sum_congr rfl fun ν' _ => by dsimp only [g, m_next]; ring

/-- **정리 45.7 (`archimedean_kummer_halving_iterate` — `K`회 반복 Kummer–Besicovitch 반감)**. -/
theorem archimedean_kummer_halving_iterate {n r_star d H₀ Δ T₀ C_coef E_max : ℕ}
    (hn : 1 ≤ n) (hH₀ : 1 ≤ H₀) (hΔ : 1 ≤ Δ)
    {q L_max w : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    (hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ))
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hsat : ∀ v : Fin n → ℤ, (∃ c : Fin r_star → ℤ, (2 : ℤ) • v = c ᵥ* A_star) →
      ∃ c' : Fin r_star → ℤ, v = c' ᵥ* A_star)
    {S₀ : Finset (Fin n → ℤ)}
    (hS₀_span : ∀ lam ∈ S₀, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star)
    (hS₀_L : ∀ lam ∈ S₀, ∀ i, (lam i).natAbs ≤ L_max i)
    {c₀ : (Fin n → ℤ) → ℤ}
    (hc₀_nz : ∃ lam ∈ S₀, c₀ lam ≠ 0)
    (hc₀_bd : ∀ lam ∈ S₀, |c₀ lam| ≤ (C_coef : ℤ))
    {etaLat : (Fin n → ℤ) → Fin d → ℤ}
    (heta_add : ∀ x y j, etaLat (x + y) j = etaLat x j + etaLat y j)
    (heta_smul : ∀ (m : ℤ) x j, etaLat (m • x) j = m * etaLat x j)
    (hS₀_E : ∀ lam ∈ S₀, ∀ j, |etaLat lam j| ≤ (E_max : ℤ))
    {tildeAlpha : (Fin n → ℤ) → ℝ} {β : Fin d → ℝ}
    (htilde_lin : ∀ lam : Fin n → ℤ, tildeAlpha lam = ∑ j : Fin d, β j * (etaLat lam j : ℝ))
    {ε_slab δ_err η_floor : ℝ} (hε_pos : 0 < ε_slab) (hδ_nn : 0 ≤ δ_err) (hη_pos : 0 < η_floor)
    (hS₀_tilde : ∀ lam ∈ S₀, |tildeAlpha lam| ≤ ε_slab)
    (hS₀_diff : ∀ lam ∈ S₀, |tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| ≤ δ_err)
    (hS₀_pos : 1 ≤ S₀.card) (hC_pos : 1 ≤ C_coef) (hE_pos : 1 ≤ E_max)
    (hslab_ratio : 12 * ε_slab / (Δ : ℝ) ≤ Real.exp (-(100 * (n : ℝ))))
    (hδ_small1 : 4 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * δ_err ≤ 1)
    (harch_const : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) + 2 <
      50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ))
    (harch_lin : 4 * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) + 6 * ε_slab <
      50 * (n : ℝ) * (Δ : ℝ))
    (harch_err_big : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) +
      4 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * (∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)) +
      6 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * ε_slab +
      (((2 ^ (n + 2) * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ)) +
      (Δ : ℝ) * Real.log (max 1 ε_slab) +
      Real.log (8 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * δ_err + η_floor) +
      (2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) < -2)
    (hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLat S₀ c₀ etaLat q τ s = 0)
    (K : ℕ) (hKΔ : K * (n + 3) * Δ ≤ T₀) :
    ∃ (S_K : Finset (Fin n → ℤ)) (c_K : (Fin n → ℤ) → ℤ) (z_K : Fin n → ℤ),
      S_K.card ≤ S₀.card ∧
      (∀ lam ∈ S_K, ∃ c : Fin r_star → ℤ, lam = c ᵥ* A_star) ∧
      (∃ lam ∈ S_K, c_K lam ≠ 0) ∧
      (∀ lam ∈ S_K, |c_K lam| ≤ (C_coef : ℤ)) ∧
      (z_K = 0 ∨ -z_K ∈ S₀) ∧
      (∀ lam ∈ S_K, ((2 ^ K : ℤ) • lam) - z_K ∈ S₀) ∧
      (∀ s < H₀, ∀ τ ∈ simplexFinset d (T₀ - K * (n + 3) * Δ),
        PhiLatShift S_K c_K etaLat q K τ s = 0) := by
  induction K with
  | zero =>
    refine ⟨S₀, c₀, 0, le_rfl, hS₀_span, hc₀_nz, hc₀_bd, Or.inl rfl, ?_, ?_⟩
    · intro lam hlam; simpa using hlam
    · intro s hs τ hτ
      rw [PhiLatShift_zero]
      exact hvan₀ s hs τ (by simpa using hτ)
  | succ k ih =>
    have hkΔ : k * (n + 3) * Δ ≤ T₀ :=
      le_trans (Nat.mul_le_mul_right Δ (Nat.mul_le_mul_right (n + 3) (Nat.le_succ k))) hKΔ
    obtain ⟨S_k, c_k, z_k, hcard, hspan, hnz, hbd, hzk, hdiff, hvan_k⟩ := ih hkΔ
    have hstep := archimedean_kummer_halving_step (T_curr := T₀ - k * (n + 3) * Δ) (k := k)
      hn hH₀ hΔ (by
        have heq : (k + 1) * (n + 3) * Δ = k * (n + 3) * Δ + (n + 3) * Δ := by ring
        omega)
      (Nat.sub_le _ _) hprime hinj hw_log hsat hS₀_L heta_add heta_smul hS₀_E htilde_lin
      hε_pos hδ_nn hη_pos hS₀_tilde hS₀_diff hS₀_pos hC_pos hE_pos hslab_ratio hδ_small1
      harch_const harch_lin harch_err_big hcard hspan hnz hbd hzk hdiff hvan_k
    rcases hstep with ⟨S_next, c_next, z_next, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨S_next, c_next, z_next, h1, h2, h3, h4, h5, h6, ?_⟩
    have hsub : T₀ - k * (n + 3) * Δ - (n + 3) * Δ = T₀ - (k + 1) * (n + 3) * Δ := by
      rw [Nat.sub_sub, show k * (n + 3) * Δ + (n + 3) * Δ = (k + 1) * (n + 3) * Δ by ring]
    rwa [← hsub]

/-- 이동 라운드 `K`의 `PhiLatShift = 0`에서 복소 로랑 다항식 `P_K`의 `laurListDeriv` 소멸을 도출! -/
theorem laurListDeriv_vanish_of_PhiLatShift_zero {n d H T K : ℕ}
    {S : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → ℤ}
    {etaLat : (Fin n → ℤ) → Fin d → ℤ} {q : Fin n → ℕ}
    {b : Fin n → ℤ}
    (hq2 : ∀ i, 2 ≤ q i)
    (hdecomp : ∀ v : Fin n → ℂ, (∑ i : Fin n, (b i : ℂ) * v i = 0) →
      ∃ α_v : Fin d → ℂ, ∀ m ∈ S, ∑ i : Fin n, (m i : ℂ) * v i = ∑ j : Fin d, α_v j * (etaLat m j : ℂ))
    (hvan : ∀ s < H, ∀ τ ∈ simplexFinset d T, PhiLatShift S c etaLat q K τ s = 0) :
    let P : LaurPoly n :=
      ∑ m ∈ S, AddMonoidAlgebra.single m
        ((c m : ℂ) * ∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K - 1 : ℕ) : ℤ)) * m i))
    let γ_K : Fin n → ℂ := fun i => (q i : ℂ) ^ (2 ^ K)
    ∀ s < H, ∀ vs : List (Fin n → ℂ), vs.length ≤ T →
      (∀ v ∈ vs, ∑ i : Fin n, (b i : ℂ) * v i = 0) →
      laurEval (fun i => (γ_K i) ^ (s : ℤ))
        (fun i => zpow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))))
        (laurListDeriv vs P) = 0 := by
  intro P γ_K s hs vs hlen horth
  have hγ_ne : ∀ i : Fin n, (γ_K i) ^ (s : ℤ) ≠ 0 := fun i =>
    zpow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega)))
  have hP_eval : laurEval (fun i => (γ_K i) ^ (s : ℤ)) hγ_ne (laurListDeriv vs P) =
      ∑ m ∈ S, (c m : ℂ) * (vs.map fun v => ∑ i : Fin n, (m i : ℂ) * v i).prod *
        ∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K * s + (2 ^ K - 1) : ℕ) : ℤ)) * m i) := by
    have hlin : ∀ (U : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → LaurPoly n),
        laurListDeriv vs (∑ m ∈ U, f m) = ∑ m ∈ U, laurListDeriv vs (f m) := by
      intro U f
      induction U using Finset.induction_on with
      | empty => simp [laurListDeriv_zero]
      | insert a t ha ihT =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, laurListDeriv_add, ihT]
    dsimp only [P]
    rw [hlin, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [laurEval_laurListDeriv_single]
    have hprod_eq : (∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K - 1 : ℕ) : ℤ)) * m i)) *
        (∏ i : Fin n, ((γ_K i) ^ (s : ℤ)) ^ (m i)) =
        ∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K * s + (2 ^ K - 1) : ℕ) : ℤ)) * m i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hqi_ne : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
      dsimp only [γ_K]
      rw [zpow_natCast, ← pow_mul, ← zpow_natCast (q i : ℂ), ← _root_.zpow_mul, ← zpow_add₀ hqi_ne]
      congr 1; push_cast; ring
    calc ((c m : ℂ) * ∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K - 1 : ℕ) : ℤ)) * m i)) *
          (vs.map fun v => ∑ i : Fin n, (m i : ℂ) * v i).prod *
          ∏ i : Fin n, ((γ_K i) ^ (s : ℤ)) ^ (m i)
        = (c m : ℂ) * (vs.map fun v => ∑ i : Fin n, (m i : ℂ) * v i).prod *
          ((∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K - 1 : ℕ) : ℤ)) * m i)) *
           ∏ i : Fin n, ((γ_K i) ^ (s : ℤ)) ^ (m i)) := by ring
      _ = _ := by rw [hprod_eq]
  rw [hP_eval]
  -- Induct on `vs` to expand `∏_{v ∈ vs} (∑_j α_v j * etaLat m j)` into `PhiLatShift = 0`!
  suffices hgen : ∀ (ws : List (Fin n → ℂ)) (τ : Fin d → ℕ),
      ws.length + ∑ j : Fin d, τ j ≤ T →
      (∀ v ∈ ws, ∑ i : Fin n, (b i : ℂ) * v i = 0) →
      ∑ m ∈ S, (c m : ℂ) * (∏ j : Fin d, (etaLat m j : ℂ) ^ (τ j)) *
        (ws.map fun v => ∑ i : Fin n, (m i : ℂ) * v i).prod *
        ∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K * s + (2 ^ K - 1) : ℕ) : ℤ)) * m i) = 0 by
    simpa using hgen vs 0 (by simpa using hlen) horth
  intro ws
  induction ws with
  | nil =>
    intro τ hτ _
    have h0 := hvan s hs τ (mem_simplexFinset.mpr (by simpa using hτ))
    have hc := congrArg (Rat.cast : ℚ → ℂ) h0
    simpa [PhiLatShift] using hc
  | cons v ws ih =>
    intro τ hτ hvs
    obtain ⟨α_v, hα_v⟩ := hdecomp v (hvs v (List.mem_cons_self ..))
    have hrew : ∀ m ∈ S,
        (c m : ℂ) * (∏ j : Fin d, (etaLat m j : ℂ) ^ (τ j)) *
          ((v :: ws).map fun u => ∑ i : Fin n, (m i : ℂ) * u i).prod *
          ∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K * s + (2 ^ K - 1) : ℕ) : ℤ)) * m i) =
        ∑ j₀ : Fin d, α_v j₀ * ((c m : ℂ) *
          (∏ j : Fin d, (etaLat m j : ℂ) ^ (Function.update τ j₀ (τ j₀ + 1) j)) *
          (ws.map fun u => ∑ i : Fin n, (m i : ℂ) * u i).prod *
          ∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K * s + (2 ^ K - 1) : ℕ) : ℤ)) * m i)) := fun m hm => by
      simp only [List.map_cons, List.prod_cons, hα_v m hm]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      have hprod : ∏ j : Fin d, (etaLat m j : ℂ) ^ (Function.update τ j₀ (τ j₀ + 1) j) =
          (etaLat m j₀ : ℂ) * ∏ j : Fin d, (etaLat m j : ℂ) ^ (τ j) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
            Function.update_self, pow_succ']
        have heq_er : ∏ j ∈ Finset.univ.erase j₀, (etaLat m j : ℂ) ^ (Function.update τ j₀ (τ j₀ + 1) j) =
            ∏ j ∈ Finset.univ.erase j₀, (etaLat m j : ℂ) ^ (τ j) :=
          Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [heq_er]; ring
      rw [hprod]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j₀ _ => ?_
    rw [← Finset.mul_sum]
    have hsum_upd : ∑ j : Fin d, Function.update τ j₀ (τ j₀ + 1) j = (∑ j : Fin d, τ j) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self]
      have heq_er : ∑ j ∈ Finset.univ.erase j₀, Function.update τ j₀ (τ j₀ + 1) j =
          ∑ j ∈ Finset.univ.erase j₀, τ j :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [heq_er]; ring
    have hih := ih (Function.update τ j₀ (τ j₀ + 1)) (by simp only [List.length_cons] at hτ; omega)
      (fun u hu => hvs u (List.mem_cons_of_mem v hu))
    rw [hih, mul_zero]

end ShiftedPhase1AndKummerHalving

/-! ## Section 4: 무-$n^n$ 전역 아르키메데스 $n$-로그 Baker 주 정리 (`c_exp_archimedean_n_log_baker`) -/

section CExpArchimedeanNLogBaker

/-- 보조: `γ_K i = (q i : ℂ) ^ (2 ^ K)`는 `q`가 서로 다른 소수일 때 곱셈적으로 독립이다. -/
private lemma prod_zpow_pow2_eq_one_imp_zero {n K : ℕ} {q : Fin n → ℕ}
    (hq2 : ∀ i, 2 ≤ q i) (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (m : Fin n → ℤ) (h : ∏ i : Fin n, ((q i : ℂ) ^ (2 ^ K)) ^ (m i) = 1) : m = 0 := by
  have h1 : ∏ i : Fin n, (q i : ℂ) ^ (((2 ^ K : ℕ) : ℤ) * m i) = 1 := by
    rw [← h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast (q i : ℂ) (2 ^ K), ← _root_.zpow_mul]
  have h2 := prod_zpow_eq_one_imp_zero hq2 hq_cop (fun i => ((2 ^ K : ℕ) : ℤ) * m i) h1
  funext i
  have hi := congrFun h2 i
  have h2K_ne : ((2 ^ K : ℕ) : ℤ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hi).resolve_left h2K_ne

/-- 보조 (Step 5 스칼라 마스터 상계): `c_exp_arch_baker_rank_ge2`의 스칼라 대수 부등식을 독립 보조정리로 분리. -/
private lemma c_exp_arch_master_bounds
    {n H₀ Δ T₀ R_tot R_final S₀_card C_coef E_max R_int C_star K_slab : ℕ}
    {L_n Ω W U W_shift ε_slab Λ : ℝ}
    (hn : 2 ≤ n) (hH₀_ge16 : 16 ≤ H₀) (hΔ_ge1 : 1 ≤ Δ)
    (hRtot_ge20 : 20 ≤ R_tot) (hT₀_big : 4 * R_tot ≤ T₀)
    (hRfin_ge : 210 * n + 40 ≤ R_final)
    (hS₀_pos : 1 ≤ S₀_card) (hC_coef_pos : 1 ≤ C_coef) (hE_max_pos : 1 ≤ E_max)
    (hR_int_pos : 1 ≤ R_int) (hR_le_E : R_int ≤ E_max)
    (hLn_ge1 : 1 ≤ L_n) (hLn_le_n1 : L_n ≤ (n : ℝ) + 1)
    (hΩ_pos : 0 < Ω) (hW_ge4 : 4 ≤ W) (hn_le_W : (n : ℝ) ≤ W)
    (hU_ge4 : 4 ≤ U) (hW_shift_nn : 0 ≤ W_shift) (hε_pos : 0 < ε_slab) (hε_le_U : ε_slab ≤ U)
    (hΛ_nn : 0 ≤ Λ)
    (hH₀_ge : 250000 * L_n ^ 2 * W ≤ (H₀ : ℝ))
    (hH₀_le : (H₀ : ℝ) ≤ 250001 * L_n ^ 2 * W)
    (hlogH₀ : Real.log (H₀ : ℝ) ≤ 25 * W * L_n)
    (hCK_le : Real.sqrt (C_star : ℝ) * (K_slab : ℝ) ≤ (2 : ℝ) ^ (154 * n + 4) * Ω)
    (hU_le_all : U ≤ 5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) *
      (2 : ℝ) ^ (24 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)))
    (hlogU_le : Real.log U ≤ 255 * W * L_n)
    (hΔ_ge_real : (T₀ : ℝ) / (4 * (R_tot : ℝ)) ≤ (Δ : ℝ))
    (hΔ_ge2 : 64 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤ (Δ : ℝ))
    (hΔ_le_real : (Δ : ℝ) ≤ 512 * Real.sqrt L_n * U)
    (hRtot_le : (R_tot : ℝ) ≤ 550 * (n : ℝ) * L_n)
    (h2R_le : (2 : ℝ) ^ R_final ≤ 4 * ((2 : ℝ) ^ (210 * n + 40) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))))
    (hlogΓ_le : Real.log ((2 : ℝ) ^ (210 * n + 40) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) ≤ 235 * (n : ℝ) * L_n)
    (hW_shift_le : W_shift ≤ 32 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U)
    (hlogE_le : Real.log (2 * (E_max : ℝ)) ≤ 255 * W * L_n)
    (hlogS₀_le : Real.log (S₀_card : ℝ) ≤ (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) / 4)
    (hlogC_le : Real.log (C_coef : ℝ) ≤ Real.log 4 + Real.log (S₀_card : ℝ) +
      (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) + 2 * (H₀ : ℝ) * W_shift)
    (harch_lin : 4 * W_shift + 6 * ε_slab < 50 * (n : ℝ) * (Δ : ℝ))
    (hΛ_not : Λ < Real.exp (-((2 : ℝ) ^ (450 * n + 130) * L_n ^ (4 * n) * Ω * W ^ 3))) :
    let H₁ : ℕ := 2 ^ R_final * H₀
    let B_tot : ℝ := (2 : ℝ) ^ (450 * n + 130) * L_n ^ (4 * n) * Ω * W ^ 3
    let δ_err : ℝ := (R_int : ℝ) * Λ
    (Real.log (S₀_card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) + 2 <
      50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) ∧
    (δ_err ≤ Real.exp (-(100 * (n : ℝ))) * U) ∧
    (4 * (H₁ : ℝ) * δ_err ≤ 1) ∧
    (Real.log (S₀_card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) +
      4 * (H₁ : ℝ) * W_shift + 6 * (H₁ : ℝ) * ε_slab +
      ((H₁ * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H₁ : ℝ)) +
      (Δ : ℝ) * Real.log (max 1 ε_slab) +
      Real.log (8 * (H₁ : ℝ) * δ_err + Real.exp (-B_tot)) +
      (2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) < -2) := by
  intro H₁ B_tot δ_err
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_lt1 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
  have hLn_pos : 0 < L_n := by linarith only [hLn_ge1]
  have hW_pos : 0 < W := by linarith only [hW_ge4]
  have hU_pos : 0 < U := by linarith only [hU_ge4]
  have hT₀_ge8_nat : 8 ≤ T₀ :=
    le_trans (by norm_num : 8 ≤ 4 * 20) (le_trans (Nat.mul_le_mul_left 4 hRtot_ge20) hT₀_big)
  have hH₀_pos_nat : 0 < H₀ := lt_of_lt_of_le (by norm_num) hH₀_ge16
  have hRtot_pos_r : (0 : ℝ) < (R_tot : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hRtot_ge20)
  have harch_const : Real.log (S₀_card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) + 2 <
      50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) := by
    have h2HW : 2 * (H₀ : ℝ) * W_shift < 25 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) := by
      have hpos : (0 : ℝ) < (H₀ : ℝ) := Nat.cast_pos.mpr hH₀_pos_nat
      have h1 : 2 * W_shift < 25 * (n : ℝ) * (Δ : ℝ) := by
        have h3 : 3200 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤ 50 * (n : ℝ) * (Δ : ℝ) := by
          have := mul_le_mul_of_nonneg_left hΔ_ge2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 50) (Nat.cast_nonneg n))
          linarith only [this]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hn)
        have hlog4n_pos : 0 < Real.log (4 * (n : ℝ) + 4) := Real.log_pos (by linarith only [hn_pos])
        have hpos2 : 0 < (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U :=
          mul_pos (mul_pos hn_pos (Real.sqrt_pos.mpr hlog4n_pos)) hU_pos
        linarith only [hW_shift_le, h3, hpos2]
      have := mul_lt_mul_of_pos_left h1 hpos; linarith only [this]
    have hlog4_2 : Real.log 4 + 2 ≤ (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) := by
      have h2E2 : (2 : ℝ) ≤ 2 * (E_max : ℝ) := by
        have hE1 : (1 : ℝ) ≤ (E_max : ℝ) := Nat.one_le_cast.mpr hE_max_pos
        linarith only [hE1]
      have hlogE : (1 : ℝ) / 2 ≤ Real.log (2 * (E_max : ℝ)) := le_trans hlog2_ge (Real.log_le_log (by norm_num) h2E2)
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hlog2_lt1]
      have hT8 : (8 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀_ge8_nat
      nlinarith only [hlogE, hlog4, hT8]
    have hTE_nn : 0 ≤ (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) := by
      have hE1 : (1 : ℝ) ≤ (E_max : ℝ) := Nat.one_le_cast.mpr hE_max_pos
      exact mul_nonneg (Nat.cast_nonneg T₀) (Real.log_nonneg (by linarith only [hE1]))
    have hLHS : 4 * (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) ≤ 1020 * (T₀ : ℝ) * W * L_n := by
      have h1 := mul_le_mul_of_nonneg_left hlogE_le (Nat.cast_nonneg T₀)
      linarith only [h1]
    have hRHS : 1020 * (T₀ : ℝ) * W * L_n < 25 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) := by
      have h1 : 25 * (n : ℝ) * (250000 * L_n ^ 2 * W) * ((T₀ : ℝ) / (4 * (R_tot : ℝ))) ≤
          25 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) := by
        have hmul1 := mul_le_mul_of_nonneg_left hH₀_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25) (Nat.cast_nonneg n))
        exact mul_le_mul hmul1 hΔ_ge_real
          (div_nonneg (Nat.cast_nonneg T₀) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg R_tot)))
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25) (Nat.cast_nonneg n)) (Nat.cast_nonneg H₀))
      have h2 : 1020 * (T₀ : ℝ) * W * L_n < 25 * (n : ℝ) * (250000 * L_n ^ 2 * W) * ((T₀ : ℝ) / (4 * (R_tot : ℝ))) := by
        rw [mul_div_assoc', lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hRtot_pos_r)]
        have h3 : 1020 * (T₀ : ℝ) * W * L_n * (4 * (R_tot : ℝ)) ≤
            4080 * (T₀ : ℝ) * W * L_n * (550 * (n : ℝ) * L_n) := by
          have hnn : (0 : ℝ) ≤ 4080 * (T₀ : ℝ) * W * L_n :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg T₀)) hW_pos.le) hLn_pos.le
          have := mul_le_mul_of_nonneg_left hRtot_le hnn
          linarith only [this]
        have hT_pos : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hT₀_ge8_nat)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hn)
        have hpos_all : 0 < (n : ℝ) * L_n ^ 2 * W * (T₀ : ℝ) :=
          mul_pos (mul_pos (mul_pos hn_pos (pow_pos hLn_pos 2)) hW_pos) hT_pos
        linarith only [h3, hpos_all]
      linarith only [h1, h2]
    linarith only [hlogS₀_le, hlogC_le, h2HW, hlog4_2, hTE_nn, hLHS, hRHS]
  let Γ₀ : ℝ := (2 : ℝ) ^ (210 * n + 40) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))
  have hΓ₀_pos : 0 < Γ₀ := mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos hLn_pos _)
  have hmaster_bd : ((H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 310 * (n : ℝ) + 4) +
      4 * (H₁ : ℝ) * W_shift + 6 * (H₁ : ℝ) * ε_slab +
      Real.log (S₀_card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) +
      2 * Real.log (8 * (H₁ : ℝ)) + (Δ : ℝ) * Real.log (max 1 ε_slab) +
      Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) + 10) ≤
      (2 : ℝ) ^ (450 * n + 125) * L_n ^ (4 * n) * Ω * W ^ 3 := by
    have hLn_le_2n : L_n ≤ (2 : ℝ) ^ n := by
      have h2 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast (by have := Nat.lt_two_pow_self (n := n); omega : n + 1 ≤ 2 ^ n)
      linarith only [hLn_le_n1, h2]
    have hLn5 : L_n ^ ((3 : ℝ) * (n : ℝ) + 5) ≤ (2 : ℝ) ^ (5 * n) * L_n ^ (4 * n) := by
      have h5 : L_n ^ (5 : ℝ) ≤ (2 : ℝ) ^ (5 * n) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show (2 : ℝ) ^ (5 * n) = ((2 : ℝ) ^ n) ^ 5 by rw [← pow_mul]; congr 1; ring]
        exact pow_le_pow_left₀ hLn_pos.le hLn_le_2n 5
      have h34 : L_n ^ ((3 : ℝ) * (n : ℝ)) ≤ L_n ^ (4 * n) := by
        rw [← Real.rpow_natCast L_n (4 * n)]
        exact Real.rpow_le_rpow_of_exponent_le hLn_ge1 (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n])
      rw [Real.rpow_add hLn_pos, mul_comm]
      exact mul_le_mul h5 h34 (Real.rpow_nonneg hLn_pos.le _) (pow_nonneg (by norm_num) _)
    have hH₁Δ_le : (H₁ : ℝ) * (Δ : ℝ) ≤ (2 : ℝ) ^ (420 * n + 100) * L_n ^ (4 * n) * Ω * W ^ 2 := by
      have hH₁_le : (H₁ : ℝ) ≤ 4 * Γ₀ * (250001 * L_n ^ 2 * W) := by
        dsimp only [H₁]; push_cast; exact mul_le_mul h2R_le hH₀_le (Nat.cast_nonneg _) (by linarith only [hΓ₀_pos])
      have hU2 : U ≤ 5 * ((2 : ℝ) ^ (154 * n + 4) * Ω) * (250001 * L_n ^ 2 * W) *
          (2 : ℝ) ^ (24 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
        calc U ≤ 5 * (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) * (H₀ : ℝ) *
              (2 : ℝ) ^ (24 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by linarith only [hU_le_all]
          _ ≤ _ := by gcongr
      have hΔ_le : (Δ : ℝ) ≤ 512 * Real.sqrt L_n *
          (5 * ((2 : ℝ) ^ (154 * n + 4) * Ω) * (250001 * L_n ^ 2 * W) *
            (2 : ℝ) ^ (24 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := le_trans hΔ_le_real (by gcongr)
      have hmain1 := mul_le_mul hH₁_le hΔ_le (Nat.cast_nonneg _) (by positivity)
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
      have hconst_num : (4 : ℝ) * 250001 * 512 * 5 * 250001 ≤ (2 : ℝ) ^ 52 := by norm_num
      have h2pow_le : (2 : ℝ) ^ (210 * n + 40) * (2 : ℝ) ^ (154 * n + 4) * (2 : ℝ) ^ (24 * n) *
          (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ 52 ≤ (2 : ℝ) ^ (420 * n + 100) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (H₁ : ℝ) * (Δ : ℝ)
          ≤ (4 * 250001 * 512 * 5 * 250001) *
            ((2 : ℝ) ^ (210 * n + 40) * (2 : ℝ) ^ (154 * n + 4) * (2 : ℝ) ^ (24 * n)) *
            (L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * L_n ^ 2 * Real.sqrt L_n * L_n ^ 2 * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) *
            Ω * W ^ 2 := by dsimp only [Γ₀] at hmain1; linarith only [hmain1]
        _ ≤ (2 : ℝ) ^ 52 * ((2 : ℝ) ^ (210 * n + 40) * (2 : ℝ) ^ (154 * n + 4) * (2 : ℝ) ^ (24 * n)) *
            ((2 : ℝ) ^ (5 * n) * L_n ^ (4 * n)) * Ω * W ^ 2 := by
            have hA := mul_le_mul_of_nonneg_right hconst_num (by positivity : 0 ≤ (2 : ℝ) ^ (210 * n + 40) * (2 : ℝ) ^ (154 * n + 4) * (2 : ℝ) ^ (24 * n))
            have hB := mul_le_mul hA (le_trans hLn_comb hLn5) (by positivity) (by positivity)
            have hC := mul_le_mul_of_nonneg_right hB (mul_nonneg hΩ_pos.le (sq_nonneg W))
            linarith only [hC]
        _ = ((2 : ℝ) ^ (210 * n + 40) * (2 : ℝ) ^ (154 * n + 4) * (2 : ℝ) ^ (24 * n) * (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ 52) *
            L_n ^ (4 * n) * Ω * W ^ 2 := by ring
        _ ≤ _ := by
            have hC := mul_le_mul_of_nonneg_right h2pow_le (by positivity : 0 ≤ L_n ^ (4 * n) * Ω * W ^ 2)
            linarith only [hC]
    have hH₁_ge_H₀ : (H₀ : ℝ) ≤ (H₁ : ℝ) := by
      dsimp only [H₁]; exact_mod_cast Nat.le_mul_of_pos_left H₀ (Nat.one_le_pow R_final 2 (by norm_num))
    have hH₁_ge1 : (1 : ℝ) ≤ (H₁ : ℝ) := le_trans (Nat.one_le_cast.mpr hH₀_pos_nat) hH₁_ge_H₀
    have hlog8H₁ : Real.log (8 * (H₁ : ℝ)) ≤ 300 * W * L_n := by
      have hH₁_pos : (0 : ℝ) < (H₁ : ℝ) := by linarith only [hH₁_ge1]
      have h1 : 8 * (H₁ : ℝ) ≤ 32 * Γ₀ * (H₀ : ℝ) := by
        dsimp only [H₁]; push_cast
        have := mul_le_mul_of_nonneg_right h2R_le (Nat.cast_nonneg H₀); linarith only [this]
      have h2 := Real.log_le_log (mul_pos (by norm_num) hH₁_pos) h1
      have hH0_pos : (0 : ℝ) < (H₀ : ℝ) := Nat.cast_pos.mpr hH₀_pos_nat
      rw [Real.log_mul (mul_pos (by norm_num) hΓ₀_pos).ne' hH0_pos.ne',
          Real.log_mul (by norm_num) hΓ₀_pos.ne'] at h2
      have hlog32 : Real.log 32 ≤ 5 := by
        rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hlog2_lt1]
      nlinarith only [h2, hlog32, hlogΓ_le, hlogH₀, hn_le_W, hW_ge4, hLn_ge1]
    have hΔ_ge1_r : (1 : ℝ) ≤ (Δ : ℝ) := Nat.one_le_cast.mpr hΔ_ge1
    have h1 : 4 * (H₁ : ℝ) * W_shift + 6 * (H₁ : ℝ) * ε_slab ≤ 50 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) := by
      have := mul_le_mul_of_nonneg_left harch_lin.le (Nat.cast_nonneg H₁); linarith only [this]
    have h2 : Real.log (S₀_card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) + 2 ≤
        50 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) := by
      have hstep : 50 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ) ≤ 50 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) := by gcongr
      linarith only [harch_const, hstep]
    have h3 : (Δ : ℝ) * Real.log (max 1 ε_slab) ≤ 255 * W * L_n * (H₁ : ℝ) * (Δ : ℝ) := by
      have hmax_le : Real.log (max 1 ε_slab) ≤ 255 * W * L_n :=
        le_trans (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (max_le (by linarith only [hU_ge4]) hε_le_U)) hlogU_le
      have ha := mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg Δ)
      have hb : (Δ : ℝ) * (255 * W * L_n) ≤ (H₁ : ℝ) * ((Δ : ℝ) * (255 * W * L_n)) :=
        le_mul_of_one_le_left (by positivity) hH₁_ge1
      linarith only [ha, hb]
    have h4 : Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) ≤ 600 * W * L_n := by
      have hR_pos_r : (0 : ℝ) < (R_int : ℝ) := Nat.cast_pos.mpr hR_int_pos
      have h8H1_pos : (0 : ℝ) < 8 * (H₁ : ℝ) := by linarith only [hH₁_ge1]
      have hrew : 16 * (H₁ : ℝ) * (R_int : ℝ) = 2 * (8 * (H₁ : ℝ)) * (R_int : ℝ) := by ring
      rw [hrew, Real.log_mul (mul_pos (by norm_num) h8H1_pos).ne' hR_pos_r.ne',
          Real.log_mul (by norm_num) h8H1_pos.ne']
      have hR_le_2E : (R_int : ℝ) ≤ 2 * (E_max : ℝ) := by
        have hRE : (R_int : ℝ) ≤ (E_max : ℝ) := Nat.cast_le.mpr hR_le_E
        linarith only [hRE, hR_pos_r]
      have hlogR : Real.log (R_int : ℝ) ≤ 255 * W * L_n := le_trans (Real.log_le_log hR_pos_r hR_le_2E) hlogE_le
      have hWL_ge4 : 4 ≤ W * L_n := by nlinarith only [hW_ge4, hLn_ge1]
      linarith only [hlog2_lt1, hlog8H₁, hlogR, hWL_ge4]
    have hsum_all : ((H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 310 * (n : ℝ) + 4) +
        4 * (H₁ : ℝ) * W_shift + 6 * (H₁ : ℝ) * ε_slab +
        Real.log (S₀_card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) +
        2 * Real.log (8 * (H₁ : ℝ)) + (Δ : ℝ) * Real.log (max 1 ε_slab) +
        Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) + 10) ≤ 3000 * W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := by
      have hHΔ_ge1 : (1 : ℝ) ≤ (H₁ : ℝ) * (Δ : ℝ) := by nlinarith only [hH₁_ge1, hΔ_ge1_r]
      have hWL_ge4 : 4 ≤ W * L_n := by nlinarith only [hW_ge4, hLn_ge1]
      have ha : (H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 310 * (n : ℝ) + 4) ≤
          620 * W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := by
        have hcoef : Real.log (8 * (H₁ : ℝ)) + 310 * (n : ℝ) + 4 ≤ 620 * W * L_n := by
          nlinarith only [hlog8H₁, hn_le_W, hLn_ge1, hW_ge4]
        have := mul_le_mul_of_nonneg_left hcoef (mul_nonneg (Nat.cast_nonneg H₁) (Nat.cast_nonneg Δ))
        linarith only [this]
      have hb : 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) ≤ 100 * W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := by
        have hcoef : (n : ℝ) ≤ W * L_n := by nlinarith only [hn_le_W, hLn_ge1]
        have := mul_le_mul_of_nonneg_left hcoef (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) (mul_nonneg (Nat.cast_nonneg H₁) (Nat.cast_nonneg Δ)))
        linarith only [this]
      have hc : 2 * Real.log (8 * (H₁ : ℝ)) + Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) + 8 ≤
          1300 * W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := by
        have hbase : 2 * Real.log (8 * (H₁ : ℝ)) + Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) + 8 ≤ 1300 * W * L_n := by
          linarith only [hlog8H₁, h4, hWL_ge4]
        nlinarith only [hbase, hHΔ_ge1, hWL_ge4]
      have hWLHΔ_nn : 0 ≤ W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := by positivity
      linarith only [ha, hb, hc, h1, h2, h3, hWLHΔ_nn]
    have h3000_Ln : 3000 * L_n ≤ (2 : ℝ) ^ (30 * n + 25) := by
      calc 3000 * L_n ≤ (2 : ℝ) ^ 12 * (2 : ℝ) ^ n := mul_le_mul (by norm_num) hLn_le_2n hLn_pos.le (by norm_num)
        _ = (2 : ℝ) ^ (n + 12) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (30 * n + 25) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ 3000 * W * L_n * ((H₁ : ℝ) * (Δ : ℝ)) := hsum_all
      _ ≤ (2 : ℝ) ^ (30 * n + 25) * W * ((2 : ℝ) ^ (420 * n + 100) * L_n ^ (4 * n) * Ω * W ^ 2) := by
          have ha := mul_le_mul_of_nonneg_right h3000_Ln hW_pos.le
          have hb := mul_le_mul ha hH₁Δ_le (by positivity) (by positivity)
          linarith only [hb]
      _ = (2 : ℝ) ^ (450 * n + 125) * L_n ^ (4 * n) * Ω * W ^ 3 := by
          have h2eq : (2 : ℝ) ^ (30 * n + 25) * (2 : ℝ) ^ (420 * n + 100) = (2 : ℝ) ^ (450 * n + 125) := by
            rw [← pow_add]; congr 1; omega
          calc _ = ((2 : ℝ) ^ (30 * n + 25) * (2 : ℝ) ^ (420 * n + 100)) * L_n ^ (4 * n) * Ω * W ^ 3 := by ring
            _ = _ := by rw [h2eq]
  have hH1_r : (1 : ℝ) ≤ (H₁ : ℝ) := by
    dsimp only [H₁]; exact Nat.one_le_cast.mpr (Nat.mul_pos (Nat.one_le_pow R_final 2 (by norm_num)) hH₀_pos_nat)
  have hR1_r : (1 : ℝ) ≤ (R_int : ℝ) := Nat.one_le_cast.mpr hR_int_pos
  have hnn_common : 0 ≤ 4 * (H₁ : ℝ) * W_shift + 6 * (H₁ : ℝ) * ε_slab +
      Real.log (S₀_card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) +
      2 * Real.log (8 * (H₁ : ℝ)) + (Δ : ℝ) * Real.log (max 1 ε_slab) := by
    have h1a : 0 ≤ Real.log (S₀_card : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hS₀_pos)
    have h1b : 0 ≤ Real.log (C_coef : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hC_coef_pos)
    have hE1 : (1 : ℝ) ≤ (E_max : ℝ) := Nat.one_le_cast.mpr hE_max_pos
    have h1c : 0 ≤ (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith only [hE1]))
    have h1d : 0 ≤ Real.log (8 * (H₁ : ℝ)) := Real.log_nonneg (by linarith only [hH1_r])
    have h1e : 0 ≤ (Δ : ℝ) * Real.log (max 1 ε_slab) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left 1 _))
    have h1g : 0 ≤ 4 * (H₁ : ℝ) * W_shift + 6 * (H₁ : ℝ) * ε_slab := by positivity
    linarith only [h1a, h1b, h1c, h1d, h1e, h1g]
  have hB_ge : (2 : ℝ) ^ (450 * n + 125) * L_n ^ (4 * n) * Ω * W ^ 3 +
      100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) + 10 ≤ B_tot := by
    have h1 : (2 : ℝ) ^ (450 * n + 125) * L_n ^ (4 * n) * Ω * W ^ 3 ≤ B_tot / 32 := by
      have h32 : (2 : ℝ) ^ (450 * n + 130) = 32 * (2 : ℝ) ^ (450 * n + 125) := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_add]; congr 1; omega
      have hBeq : B_tot / 32 = (2 : ℝ) ^ (450 * n + 125) * L_n ^ (4 * n) * Ω * W ^ 3 := by
        dsimp only [B_tot]; rw [h32]; ring
      exact le_of_eq hBeq.symm
    have h2 : 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) + 10 ≤
        (2 : ℝ) ^ (450 * n + 125) * L_n ^ (4 * n) * Ω * W ^ 3 := by
      have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := Nat.one_le_cast.mpr hΔ_ge1
      have hHΔ1 : (1 : ℝ) ≤ (H₁ : ℝ) * (Δ : ℝ) := by nlinarith only [hH1_r, hΔ1]
      have h100 : 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) + 10 ≤
          (H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 310 * (n : ℝ) + 4) + 10 := by
        have hlog_nn : 0 ≤ Real.log (8 * (H₁ : ℝ)) := Real.log_nonneg (by linarith only [hH1_r])
        nlinarith only [hHΔ1, hlog_nn, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
      have h1f : 0 ≤ Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) := Real.log_nonneg (by nlinarith only [hH1_r, hR1_r])
      linarith only [h100, hnn_common, h1f, hmaster_bd]
    have hnn_term : (0 : ℝ) ≤ 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) := by positivity
    linarith only [h1, h2, hnn_term]
  have hlog16HR_100 : Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) + 100 * (n : ℝ) ≤ B_tot := by
    have h1f : 0 ≤ (H₁ : ℝ) * (Δ : ℝ) * (Real.log (8 * (H₁ : ℝ)) + 310 * (n : ℝ) + 4) := by
      have hlog_nn : 0 ≤ Real.log (8 * (H₁ : ℝ)) := Real.log_nonneg (by linarith only [hH1_r])
      positivity
    have hHΔ_nn : 0 ≤ 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) := by positivity
    linarith only [hmaster_bd, hB_ge, hnn_common, h1f, hHΔ_nn]
  have hδ_le_slab : δ_err ≤ Real.exp (-(100 * (n : ℝ))) * U := by
    have hR_le : (R_int : ℝ) ≤ 16 * (H₁ : ℝ) * (R_int : ℝ) := by nlinarith only [hH1_r, hR1_r]
    calc δ_err = (R_int : ℝ) * Λ := rfl
      _ ≤ (16 * (H₁ : ℝ) * (R_int : ℝ)) * Real.exp (-B_tot) :=
          mul_le_mul hR_le hΛ_not.le hΛ_nn (by positivity)
      _ = Real.exp (Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) - B_tot) := by
          rw [Real.exp_sub, Real.exp_log (by nlinarith only [hH1_r, hR1_r]), Real.exp_neg, ← div_eq_mul_inv]
      _ ≤ Real.exp (-(100 * (n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hlog16HR_100])
      _ ≤ Real.exp (-(100 * (n : ℝ))) * U := le_mul_of_one_le_right (Real.exp_pos _).le (by linarith only [hU_ge4])
  have hδ_small1 : 4 * (H₁ : ℝ) * δ_err ≤ 1 := by
    have h1 : Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) ≤ B_tot := by
      linarith only [hlog16HR_100, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    calc 4 * (H₁ : ℝ) * δ_err = (4 * (H₁ : ℝ) * (R_int : ℝ)) * Λ := by dsimp only [δ_err]; ring
      _ ≤ (16 * (H₁ : ℝ) * (R_int : ℝ)) * Real.exp (-B_tot) :=
          mul_le_mul (by nlinarith only [hH1_r, hR1_r]) hΛ_not.le hΛ_nn (by positivity)
      _ = Real.exp (Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) - B_tot) := by
          rw [Real.exp_sub, Real.exp_log (by nlinarith only [hH1_r, hR1_r]), Real.exp_neg, ← div_eq_mul_inv]
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [h1])
      _ = 1 := Real.exp_zero
  have harch_err_H₁ : Real.log (S₀_card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) +
      4 * (H₁ : ℝ) * W_shift + 6 * (H₁ : ℝ) * ε_slab +
      ((H₁ * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H₁ : ℝ)) +
      (Δ : ℝ) * Real.log (max 1 ε_slab) +
      Real.log (8 * (H₁ : ℝ) * δ_err + Real.exp (-B_tot)) +
      (2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) < -2 := by
    have harg_le : 8 * (H₁ : ℝ) * δ_err + Real.exp (-B_tot) ≤ (16 * (H₁ : ℝ) * (R_int : ℝ)) * Real.exp (-B_tot) := by
      have h1 : 8 * (H₁ : ℝ) * δ_err ≤ (8 * (H₁ : ℝ) * (R_int : ℝ)) * Real.exp (-B_tot) := by
        dsimp only [δ_err]
        have := mul_le_mul_of_nonneg_left hΛ_not.le (by positivity : 0 ≤ 8 * (H₁ : ℝ) * (R_int : ℝ))
        linarith only [this]
      have h2 : Real.exp (-B_tot) ≤ (8 * (H₁ : ℝ) * (R_int : ℝ)) * Real.exp (-B_tot) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith only [hH1_r, hR1_r])
      linarith only [h1, h2]
    have hlog_arg : Real.log (8 * (H₁ : ℝ) * δ_err + Real.exp (-B_tot)) ≤
        Real.log (16 * (H₁ : ℝ) * (R_int : ℝ)) - B_tot := by
      have h16HR_pos : (0 : ℝ) < 16 * (H₁ : ℝ) * (R_int : ℝ) := by nlinarith only [hH1_r, hR1_r]
      have h1 := Real.log_le_log (add_pos_of_nonneg_of_pos (by positivity) (Real.exp_pos _)) harg_le
      rw [Real.log_mul h16HR_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith only [h1]
    have h2nH0_le_H1 : (2 : ℝ) ^ n * (H₀ : ℝ) ≤ (H₁ : ℝ) := by
      have hnat : 2 ^ n * H₀ ≤ 2 ^ R_final * H₀ :=
        Nat.mul_le_mul_right H₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast hnat
    have h2n_term : (2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) ≤ 102 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) := by
      have := mul_le_mul_of_nonneg_right h2nH0_le_H1 (by positivity : 0 ≤ 102 * (n : ℝ) * (Δ : ℝ))
      linarith only [this]
    have hcast_eq : ((H₁ * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H₁ : ℝ)) =
        (H₁ : ℝ) * (Δ : ℝ) * Real.log (8 * (H₁ : ℝ)) + 2 * Real.log (8 * (H₁ : ℝ)) := by push_cast; ring
    have hnn_rest : 0 ≤ (H₁ : ℝ) * (Δ : ℝ) * (208 * (n : ℝ) + 4) + 100 * (n : ℝ) * (H₁ : ℝ) * (Δ : ℝ) + 100 * (n : ℝ) := by positivity
    rw [hcast_eq]
    linarith only [hlog_arg, h2n_term, hmaster_bd, hB_ge, hnn_rest]
  exact ⟨harch_const, hδ_le_slab, hδ_small1, harch_err_H₁⟩

/-- 보조 (Step 9 무-$n^n$ 토러스 다중도 충돌): `P_K`의 축소 가중 반경 `U / √(r_star + 1)`에서 `False` 도출! -/
private lemma c_exp_arch_torus_contradiction
    {n r_star d K R_final R_tot H₀ T₀ Δ C_star K_slab : ℕ}
    {L_n W α_ratio U : ℝ}
    (hn : 2 ≤ n) (hr2 : 2 ≤ r_star) (hrn : r_star ≤ n) (hdn : d ≤ n) (hdr : d + 1 = r_star)
    (hH₀_ge16 : 16 ≤ H₀) (hRtot_ge_n : n ≤ R_tot) (hRΔ_le : 2 * (R_tot * Δ) ≤ T₀)
    (hLn_ge1 : 1 ≤ L_n) (hW_ge4 : 4 ≤ W) (hn_le_W : (n : ℝ) ≤ W)
    (hU_ge4 : 4 ≤ U) (hα_ge : 256 * (R_tot : ℝ) ≤ α_ratio)
    (hα_le : α_ratio ≤ 281600 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2))
    (hH₀_ge : 250000 * L_n ^ 2 * W ≤ (H₀ : ℝ))
    (hT₀_ge : α_ratio * U ≤ (T₀ : ℝ))
    (hK_slab_le : (K_slab : ℝ) ≤ (2 : ℝ) ^ (151 * n + 4))
    (hU_le_5 : U ≤ 5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d)
    (h2R_ge : (2 : ℝ) ^ (210 * n + 40) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) ≤ (2 : ℝ) ^ R_final)
    {q w : Fin n → ℕ} (hq2 : ∀ i, 2 ≤ q i) (hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hw : ∀ i, 1 ≤ w i)
    {A_star : Matrix (Fin r_star) (Fin n) ℤ}
    (hA_ind : LinearIndependent ℚ (fun u : Fin r_star => fun i : Fin n => (A_star u i : ℚ)))
    {b : Fin n → ℤ} (hb_ne : b ≠ 0)
    (hmin : ∀ (r' : ℕ) (A' : Matrix (Fin r') (Fin n) ℤ),
      1 ≤ r' → r' ≤ n →
      LinearIndependent ℚ (fun u : Fin r' => fun i : Fin n => (A' u i : ℚ)) →
      (∃ c : Fin r' → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r', c u * (A' u i : ℚ)) →
      C_star ≤ weightedCovolSq w A')
    {P_K : LaurPoly n} (hPK_ne : P_K ≠ 0)
    (hPK_supp : ∀ m ∈ P_K.coeff.support,
      (∃ c : Fin r_star → ℤ, m = c ᵥ* A_star) ∧
      ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤ (U / Real.sqrt ((r_star : ℝ) + 1)) ^ 2)
    (hvan_laur : ∀ s < 2 ^ R_final * H₀, ∀ vs : List (Fin n → ℂ), vs.length ≤ T₀ - R_tot * Δ →
      (∀ v ∈ vs, ∑ i : Fin n, (b i : ℂ) * v i = 0) →
      laurEval (fun i => ((q i : ℂ) ^ (2 ^ K)) ^ (s : ℤ))
        (fun i => zpow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))))
        (laurListDeriv vs P_K) = 0) :
    False := by
  let H₁ : ℕ := 2 ^ R_final * H₀
  let T₁ : ℕ := T₀ - R_tot * Δ
  let Γ₀ : ℝ := (2 : ℝ) ^ (210 * n + 40) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))
  let R_final_ball : ℝ := U / Real.sqrt ((r_star : ℝ) + 1)
  have hLn_pos : 0 < L_n := by linarith only [hLn_ge1]
  have hU_pos : 0 < U := by linarith only [hU_ge4]
  have hα_pos : 0 < α_ratio := by
    have hR_pos : (0 : ℝ) < (R_tot : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (le_trans hn hRtot_ge_n))
    linarith only [hα_ge, hR_pos]
  have hΓ₀_ge : (2 : ℝ) ^ (210 * n + 40) ≤ Γ₀ :=
    le_mul_of_one_le_right (pow_nonneg (by norm_num) _) (Real.one_le_rpow hLn_ge1 (by positivity))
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
    have hT₀_100 : 100 * R_tot ≤ T₀ := by
      have hR_nn : (0 : ℝ) ≤ (R_tot : ℝ) := Nat.cast_nonneg R_tot
      exact_mod_cast (by nlinarith only [hα_ge, hU_ge4, hT₀_ge, hR_nn] : 100 * (R_tot : ℝ) ≤ (T₀ : ℝ))
    dsimp only [T₁]; omega
  have hh_step_pos : 1 ≤ h_step := Nat.div_pos (by omega) (by omega)
  have hM_step_pos : 1 ≤ M_step := Nat.div_pos (by omega) (by omega)
  have hH₁_cond : r_star * h_step + 1 ≤ H₁ := by dsimp only [h_step]; have := Nat.mul_div_le (H₁ - 1) r_star; omega
  have hT₁_cond : r_star * M_step + 1 ≤ T₁ := by dsimp only [M_step]; have := Nat.mul_div_le (T₁ - 1) r_star; omega
  let γ_K : Fin n → ℂ := fun i => (q i : ℂ) ^ (2 ^ K)
  have hγ_ne_c : ∀ i : Fin n, γ_K i ≠ 0 := fun i =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))
  obtain ⟨j, A', hj1, hjr, hA'_span, hA'_ind, hcases⟩ :=
    weighted_torus_multiplicity_estimate (by omega : 1 ≤ n) (by omega : 1 ≤ r_star) hrn
      hh_step_pos hM_step_pos hH₁_cond hT₁_cond w hw A_star hA_ind b hb_ne
      γ_K hγ_ne_c (prod_zpow_pow2_eq_one_imp_zero hq2 hq_cop)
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
    push_cast; linarith only [hjn, show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  rcases hcases with hcase1 | ⟨hb_A', hcase2⟩
  · have hLHS_ge : ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j ≤
        Real.sqrt (weightedCovolSq w A' : ℝ) * (h_step : ℝ) * (M_step : ℝ) ^ j := by
      calc ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j
          ≤ 1 * (h_step : ℝ) * (M_step : ℝ) ^ j := by
            rw [one_mul]; exact mul_le_mul hh_step_ge (pow_le_pow_left₀ (by positivity) hM_step_ge j) (by positivity) (by positivity)
        _ ≤ _ := by gcongr
    have hRHS_le : (2 : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)) * (D₀ : ℝ) ^ j ≤ (2 : ℝ) ^ (2 * n) * (2 * U) ^ j := by gcongr
    have hcomb := le_trans (le_trans hLHS_ge hcase1) hRHS_le
    have hmul : (H₁ : ℝ) * α_ratio ^ j * U ^ j ≤
        (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ j * U ^ j := by
      have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
      have h1 := mul_le_mul_of_nonneg_right hcomb (by positivity : 0 ≤ 2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j)
      have hL : ((H₁ : ℝ) / (2 * (r_star : ℝ))) * (α_ratio * U / (4 * (r_star : ℝ))) ^ j *
          (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j) = (H₁ : ℝ) * α_ratio ^ j * U ^ j := by
        rw [div_pow, mul_pow]; field_simp [hr_pos.ne']
      have hR : (2 : ℝ) ^ (2 * n) * (2 * U) ^ j * (2 * (r_star : ℝ) * (4 * (r_star : ℝ)) ^ j) =
          (2 : ℝ) ^ (2 * n + 1) * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ j * U ^ j := by
        rw [pow_succ, mul_pow, mul_pow, mul_pow,
            show (8 : ℝ) ^ j = (2 : ℝ) ^ j * (4 : ℝ) ^ j by rw [← mul_pow]; norm_num]
        ring
      linarith only [h1, hL, hR]
    have hcancel := le_of_mul_le_mul_right hmul (pow_pos hU_pos j)
    have h8r_le_α : 8 * (r_star : ℝ) ≤ α_ratio := by
      have hrn_r : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
      have hRn_r : (n : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast hRtot_ge_n
      linarith only [hrn_r, hRn_r, hα_ge]
    have hH₁_small : (H₁ : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hrn : (r_star : ℝ) ≤ (n : ℝ)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1)))
        (pow_le_pow_left₀ (by positivity) h8r_le_α j) (by positivity) (by positivity)
      exact le_of_mul_le_mul_right (by linarith only [hcancel, h1]) (pow_pos hα_pos j)
    have hH₁_big_r : (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) < (H₁ : ℝ) := by
      have hn_le_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h2pow : (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) < (2 : ℝ) ^ (210 * n + 40) := by
        calc (2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ≤ (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hn_le_2n (by positivity)
          _ = (2 : ℝ) ^ (3 * n + 1) := by rw [← pow_add]; congr 1; omega
          _ < (2 : ℝ) ^ (210 * n + 40) := pow_lt_pow_right₀ (by norm_num) (by omega)
      have hH₀1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ H₀)
      dsimp only [H₁]; push_cast
      have h2R_le_H : (2 : ℝ) ^ R_final ≤ (2 : ℝ) ^ R_final * (H₀ : ℝ) := le_mul_of_one_le_right (by positivity) hH₀1
      linarith only [h2pow, hΓ₀_ge, h2R_ge, h2R_le_H]
    linarith only [hH₁_small, hH₁_big_r]
  · have hC_star_le : C_star ≤ weightedCovolSq w A' := hmin j A' hj1 (le_trans hjr hrn) hA'_ind hb_A'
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
        (2 : ℝ) ^ (2 * n + 1) * 10 * (K_slab : ℝ) * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) *
          (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j) := by
      have hsub_U := le_trans hcancel1 (mul_le_mul_of_nonneg_left hU_le_5 (by positivity))
      have hR_rew : (2 : ℝ) ^ (2 * n + 1) * 2 * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) *
          (5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) =
          ((2 : ℝ) ^ (2 * n + 1) * 10 * (K_slab : ℝ) * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) *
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
          (281600 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
        have h28 : (281600 : ℝ) ^ (r_star - j) ≤ (281600 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
        have hLn_rj : (L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
          rw [← Real.rpow_natCast (L_n ^ ((3 : ℝ) / 2)) (r_star - j), ← Real.rpow_mul hLn_pos.le]
          refine Real.rpow_le_rpow_of_exponent_le hLn_ge1 ?_
          have hsub_n : ((r_star - j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r_star - j ≤ n)
          linarith only [hsub_n]
        calc α_ratio ^ (r_star - j)
            ≤ (281600 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) := pow_le_pow_left₀ hα_pos.le hα_le (r_star - j)
          _ = (281600 : ℝ) ^ (r_star - j) * (n : ℝ) ^ (r_star - j) * (L_n ^ ((3 : ℝ) / 2)) ^ (r_star - j) := by rw [mul_pow, mul_pow]
          _ ≤ (281600 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
      have h8_n : (8 : ℝ) ^ (j - 1) ≤ (8 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      have h16_n : (16 : ℝ) ^ d ≤ (16 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hdn
      have hconst_lt : (2 : ℝ) ^ (2 * n + 1) * 10 * (2 : ℝ) ^ (151 * n + 4) * (8 : ℝ) ^ n * (16 : ℝ) ^ n *
          (281600 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) < (2 : ℝ) ^ (210 * n + 40) := by
        have h8_16_28 : (8 : ℝ) ^ n * (16 : ℝ) ^ n * (281600 : ℝ) ^ n ≤ (2 : ℝ) ^ (26 * n) := by
          rw [← mul_pow, ← mul_pow, show (2 : ℝ) ^ (26 * n) = ((2 : ℝ) ^ 26) ^ n by rw [← pow_mul]]
          exact pow_le_pow_left₀ (by positivity) (by norm_num) n
        calc (2 : ℝ) ^ (2 * n + 1) * 10 * (2 : ℝ) ^ (151 * n + 4) * (8 : ℝ) ^ n * (16 : ℝ) ^ n * (281600 : ℝ) ^ n * (2 : ℝ) ^ (2 * n)
            ≤ (2 : ℝ) ^ (2 * n + 1) * 16 * (2 : ℝ) ^ (151 * n + 4) * (2 : ℝ) ^ (26 * n) * (2 : ℝ) ^ (2 * n) := by
              have h1 : (2 : ℝ) ^ (2 * n + 1) * 10 * (2 : ℝ) ^ (151 * n + 4) * ((8 : ℝ) ^ n * (16 : ℝ) ^ n * (281600 : ℝ) ^ n) * (2 : ℝ) ^ (2 * n) ≤
                  (2 : ℝ) ^ (2 * n + 1) * 16 * (2 : ℝ) ^ (151 * n + 4) * (2 : ℝ) ^ (26 * n) * (2 : ℝ) ^ (2 * n) := by gcongr; norm_num
              linarith only [h1]
          _ = (2 : ℝ) ^ (181 * n + 9) := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          _ < (2 : ℝ) ^ (210 * n + 40) := pow_lt_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ R_final
          ≤ (2 : ℝ) ^ (2 * n + 1) * 10 * (K_slab : ℝ) * (r_star : ℝ) * (8 * (r_star : ℝ)) ^ (j - 1) *
              (16 / (r_star : ℝ)) ^ d * α_ratio ^ (r_star - j) := hcancel2
        _ = (2 : ℝ) ^ (2 * n + 1) * 10 * (K_slab : ℝ) * (8 : ℝ) ^ (j - 1) * (16 : ℝ) ^ d *
              ((r_star : ℝ) * (r_star : ℝ) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d) * α_ratio ^ (r_star - j) := by
              rw [mul_pow, show 16 / (r_star : ℝ) = 16 * (1 / (r_star : ℝ)) by ring, mul_pow]; ring
        _ ≤ (2 : ℝ) ^ (2 * n + 1) * 10 * (2 : ℝ) ^ (151 * n + 4) * (8 : ℝ) ^ n * (16 : ℝ) ^ n *
              ((r_star : ℝ) * (r_star : ℝ) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d) *
              ((281600 : ℝ) ^ n * (n : ℝ) ^ (r_star - j) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by gcongr
        _ = ((2 : ℝ) ^ (2 * n + 1) * 10 * (2 : ℝ) ^ (151 * n + 4) * (8 : ℝ) ^ n * (16 : ℝ) ^ n * (281600 : ℝ) ^ n) *
              ((r_star : ℝ) * (r_star : ℝ) ^ (j - 1) * (1 / (r_star : ℝ)) ^ d * (n : ℝ) ^ (r_star - j)) *
              L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ (2 * n + 1) * 10 * (2 : ℝ) ^ (151 * n + 4) * (8 : ℝ) ^ n * (16 : ℝ) ^ n * (281600 : ℝ) ^ n) *
              (2 : ℝ) ^ (2 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by gcongr
        _ < (2 : ℝ) ^ (210 * n + 40) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) :=
              mul_lt_mul_of_pos_right hconst_lt (by positivity)
        _ = Γ₀ := rfl
    linarith only [h2R_ge, h2R_lt_Γ₀]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1500000 in
/-- **핵심 정리 45.8 (`c_exp_arch_baker_rank_ge2` — 계수 `r_star ≥ 2` 무-$n^n$ 아르키메데스 Baker 엔진)**:
반복 Kummer–Besicovitch 반감(`K = ⌈log₂(16(r_*+1))⌉`)으로 로랑 다항식의 가중 반지름을
$U / \sqrt{r_* + 1}$ 이하로 축소시킨 뒤 전역 토러스 다중도 추정(`weighted_torus_multiplicity_estimate`)과
충돌시켜 $n^n$ 인자 없이
$$\exp\!\left(-2^{450 n + 130} \cdot (\log(n + 2))^{4 n} \cdot \Omega \cdot W^3\right)
  \le \left|\sum_{i : \operatorname{Fin} n} (b_i : \mathbb{R}) \log(q_i : \mathbb{R})\right|$$
를 증명한다! -/
private theorem c_exp_arch_baker_rank_ge2 {n r_star B : ℕ}
    (hn : 2 ≤ n) (hr2 : 2 ≤ r_star) (hrn : r_star ≤ n) (hB1 : 1 ≤ B)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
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
    Real.exp (-((2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        Ω * W ^ 3)) ≤ |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)| := by
  classical
  intro Ω W
  by_contra hΛ_not
  push Not at hΛ_not
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hprime i).two_le
  have hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j) := fun i j hij =>
    (Nat.coprime_primes (hprime i) (hprime j)).mpr fun heq => hij (hinj heq)
  set Λ : ℝ := |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)|
  have hΛ_nn : 0 ≤ Λ := abs_nonneg _
  set L_n : ℝ := Real.log ((n : ℝ) + 2)
  let w : Fin n → ℕ := intWeight q
  have hw : ∀ i, 1 ≤ w i := fun i => intWeight_pos q i
  have hw_log : ∀ i, Real.log (q i : ℝ) ≤ (w i : ℝ) := fun i => by
    have hlt := two_mul_log_lt_intWeight q i
    have hnn : 0 ≤ Real.log (q i : ℝ) := Real.log_nonneg (by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i))
    linarith only [hlt, hnn]
  have hsat := min_sublattice_two_saturated (by omega) hrn hw hsub.2.2.1 hsub.2.2.2 hC_eq hC1 hmin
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
  obtain ⟨K_slab, hK_slab_def⟩ : ∃ x : ℕ, x = ⌈8 * ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ))⌉₊ := ⟨_, rfl⟩
  have hK_slab_ge : 8 * ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ)) ≤ (K_slab : ℝ) := by
    rw [hK_slab_def]; exact Nat.le_ceil _
  have hK_slab_pos : 1 ≤ K_slab := by
    have h1 : (1 : ℝ) ≤ 8 * ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ)) := by
      have he1 : (1 : ℝ) ≤ Real.exp (100 * (n : ℝ)) := Real.one_le_exp (by positivity)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
      nlinarith only [he1, hn1]
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_one]; linarith only [h1, hK_slab_ge])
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
    have hlt : (K_slab : ℝ) < 8 * ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ)) + 1 := by
      rw [hK_slab_def]; exact Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) * Real.exp (100 * (n : ℝ)) := by
      have he1 : (1 : ℝ) ≤ Real.exp (100 * (n : ℝ)) := Real.one_le_exp (by positivity)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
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
        _ = ∏ i : Fin n, (w i : ℝ) := Real.sqrt_sq (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    have h2 : ∏ i : Fin n, (w i : ℝ) ≤ (4 : ℝ) ^ n * Ω := prod_intWeight_le_ge2 hq2
    have h48 : (4 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 * n) := by
      rw [show (2 : ℝ) ^ (3 * n) = (8 : ℝ) ^ n by rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h48 hΩ_pos.le))
  have hCK_le : Real.sqrt (C_star : ℝ) * (K_slab : ℝ) ≤ (2 : ℝ) ^ (154 * n + 4) * Ω := by
    calc Real.sqrt (C_star : ℝ) * (K_slab : ℝ)
        ≤ ((2 : ℝ) ^ (3 * n) * Ω) * (2 : ℝ) ^ (151 * n + 4) :=
          mul_le_mul hsqrtC_le hK_slab_le (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (154 * n + 4) * Ω := by rw [mul_right_comm, ← pow_add]; congr 2; omega
  have hlog_CK_le : Real.log (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) ≤ 160 * W := by
    have h1 := Real.log_le_log (mul_pos hsqrtC_pos (by exact_mod_cast hK_slab_pos)) hCK_le
    rw [Real.log_mul (by positivity) hΩ_pos.ne', Real.log_pow] at h1
    push_cast at h1
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [h1, hlog2_lt1, hn_le_W, hlogΩ_le_W, hW_ge4, hn_nn]
  -- Step 1: Set ZERO-`n^n` parameters `d, Γ₀, R_final, K, R_tot, α_ratio, H₀, U, T₀, Δ, H₁, T₁`!
  let d : ℕ := r_star - 1
  have hd1 : 1 ≤ d := by omega
  have hdn : d ≤ n := by omega
  have hdr : d + 1 = r_star := by omega
  let Γ₀ : ℝ := (2 : ℝ) ^ (210 * n + 40) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))
  have hΓ₀_pos : 0 < Γ₀ := by positivity
  have hΓ₀_ge : (2 : ℝ) ^ (210 * n + 40) ≤ Γ₀ := by
    dsimp only [Γ₀]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hLn_ge1 (by positivity))
  obtain ⟨R_final, hRfin_def⟩ : ∃ x : ℕ, x = ⌈Real.log Γ₀ / Real.log 2⌉₊ + 1 := ⟨_, rfl⟩
  have hRfin_ge : 210 * n + 40 ≤ R_final := by
    have h1 : ((210 * n + 40 : ℕ) : ℝ) ≤ Real.log Γ₀ / Real.log 2 := by
      rw [le_div_iff₀ (by linarith only [hlog2_ge])]
      have hlog := Real.log_le_log (by positivity) hΓ₀_ge
      rwa [Real.log_pow] at hlog
    have h2 : 210 * n + 40 ≤ ⌈Real.log Γ₀ / Real.log 2⌉₊ := by exact_mod_cast le_trans h1 (Nat.le_ceil _)
    rw [hRfin_def]; omega
  have h2R_ge : Γ₀ ≤ (2 : ℝ) ^ R_final := by
    have h1 : Real.log Γ₀ / Real.log 2 ≤ (R_final : ℝ) :=
      le_trans (Nat.le_ceil _) (by rw [hRfin_def]; push_cast; linarith)
    have h2 := (div_le_iff₀ (by linarith only [hlog2_ge])).mp h1
    rw [← Real.log_pow] at h2
    exact (Real.log_le_log_iff hΓ₀_pos (by positivity)).mp h2
  have h2R_le : (2 : ℝ) ^ R_final ≤ 4 * Γ₀ := by
    have hlogΓ_nn : 0 ≤ Real.log Γ₀ := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hΓ₀_ge)
    have hlt : (⌈Real.log Γ₀ / Real.log 2⌉₊ : ℝ) < Real.log Γ₀ / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlogΓ_nn (by linarith only [hlog2_ge]))
    have hR_lt : (R_final : ℝ) < Real.log Γ₀ / Real.log 2 + 2 := by rw [hRfin_def]; push_cast; linarith only [hlt]
    have hmul := mul_lt_mul_of_pos_right hR_lt (by linarith only [hlog2_ge] : 0 < Real.log 2)
    rw [add_mul, div_mul_cancel₀ _ (by linarith only [hlog2_ge] : Real.log 2 ≠ 0)] at hmul
    have hlog4 : Real.log (4 * Γ₀) = Real.log Γ₀ + 2 * Real.log 2 := by
      rw [Real.log_mul (by norm_num) hΓ₀_pos.ne', show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    rw [← Real.log_pow, ← hlog4] at hmul
    exact le_of_lt ((Real.log_lt_log_iff (by positivity) (by positivity)).mp hmul)
  have hlogΓ_le : Real.log Γ₀ ≤ 235 * (n : ℝ) * L_n := by
    dsimp only [Γ₀]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hLn_pos]
    have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; nlinarith only [hlog2_lt1, hlogLn, hLn_ge1, hn2]
  have hRfin_le : (R_final : ℝ) ≤ 475 * (n : ℝ) * L_n := by
    have hdiv : Real.log Γ₀ / Real.log 2 ≤ 470 * (n : ℝ) * L_n := by
      rw [div_le_iff₀ (by linarith only [hlog2_ge])]
      nlinarith only [hlogΓ_le, hlog2_ge, show 0 ≤ (n : ℝ) * L_n by positivity]
    have hlogΓ_nn : 0 ≤ Real.log Γ₀ := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hΓ₀_ge)
    have hlt : (⌈Real.log Γ₀ / Real.log 2⌉₊ : ℝ) < Real.log Γ₀ / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlogΓ_nn (by linarith only [hlog2_ge]))
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hRfin_def]; push_cast; nlinarith only [hlt, hdiv, hn2, hLn_ge1]
  clear hRfin_def
  -- Halving rounds `K = Nat.clog 2 (16 * (r_star + 1))`!
  obtain ⟨K, hK_def⟩ : ∃ x : ℕ, x = Nat.clog 2 (16 * (r_star + 1)) := ⟨_, rfl⟩
  have h2K_ge : 16 * (r_star + 1) ≤ 2 ^ K := by rw [hK_def]; exact Nat.le_pow_clog (by norm_num) _
  have hK_le : (K : ℝ) ≤ 14 * L_n := by
    by_cases hK0 : K = 0
    · rw [hK0, Nat.cast_zero]; positivity
    · have hlt_nat : 2 ^ (K - 1) < 16 * (r_star + 1) := by
        have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (show K - 1 < Nat.clog 2 (16 * (r_star + 1)) by omega)
        exact this
      have hle_32n : (2 : ℝ) ^ (K - 1) ≤ 32 * (n : ℝ) := by
        have hnat : 2 ^ (K - 1) ≤ 32 * n := by omega
        exact_mod_cast hnat
      have hlog := Real.log_le_log (by positivity) hle_32n
      rw [Real.log_pow, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega))] at hlog
      have hlog32 : Real.log 32 ≤ 5 := by
        rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [hlog2_lt1]
      have hlogn : Real.log (n : ℝ) ≤ L_n := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith only [])
      have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        have : 1 ≤ K := by omega
        exact Nat.cast_sub this
      rw [hK_cast] at hlog
      have hK1_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
        linarith only [this]
      nlinarith only [hlog, hlog32, hlogn, hlog2_ge, hLn_ge1, hK1_nn]
  clear hK_def
  let R_tot : ℕ := K * (n + 3) + R_final
  have hRtot_ge_Rfin : R_final ≤ R_tot := Nat.le_add_left _ _
  have hRtot_ge20 : 20 ≤ R_tot := by omega
  have hRtot_ge_n : n ≤ R_tot := by omega
  have hRtot_pos_r : (0 : ℝ) < (R_tot : ℝ) := by exact_mod_cast (by omega : 0 < R_tot)
  have hRtot_le : (R_tot : ℝ) ≤ 550 * (n : ℝ) * L_n := by
    have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn3 : (n : ℝ) + 3 ≤ 3 * (n : ℝ) := by linarith only [hn2_r]
    have hKn : (K : ℝ) * ((n : ℝ) + 3) ≤ 42 * (n : ℝ) * L_n := by
      have h1 := mul_le_mul hK_le hn3 (by positivity) (by positivity)
      linarith only [h1]
    dsimp only [R_tot]; push_cast; linarith only [hKn, hRfin_le]
  let α_ratio : ℝ := 256 * (R_tot : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4))
  have hα_ge : 256 * (R_tot : ℝ) ≤ α_ratio := by
    dsimp only [α_ratio]
    have hnn : 0 ≤ 256 * (R_tot : ℝ) := by positivity
    nlinarith only [hsqrt4n_ge1, hnn]
  have hα_pos : 0 < α_ratio := by
    have hR_pos : (0 : ℝ) < (R_tot : ℝ) := by exact_mod_cast (by omega : 0 < R_tot)
    linarith only [hα_ge, hR_pos]
  have hα_le : α_ratio ≤ 281600 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2) := by
    dsimp only [α_ratio]
    have h1 := mul_le_mul hRtot_le hsqrt4n (Real.sqrt_nonneg _) (by positivity)
    have hLn32 : L_n * Real.sqrt L_n = L_n ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one L_n]
      rw [← Real.rpow_add hLn_pos]; congr 1; norm_num
    nlinarith only [h1, hLn32]
  have hratio_ge1 : (1 : ℝ) ≤ 16 * α_ratio / (r_star : ℝ) := by
    have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
    rw [one_le_div hr_pos]
    have hrn_r : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    have hRn : (n : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast hRtot_ge_n
    linarith only [hrn_r, hRn, hα_ge]
  obtain ⟨H₀, hH₀_def⟩ : ∃ x : ℕ, x = ⌈250000 * L_n ^ 2 * W⌉₊ := ⟨_, rfl⟩
  have hH₀_ge : 250000 * L_n ^ 2 * W ≤ (H₀ : ℝ) := by rw [hH₀_def]; exact Nat.le_ceil _
  have hH₀_le : (H₀ : ℝ) ≤ 250001 * L_n ^ 2 * W := by
    have hlt : (H₀ : ℝ) < 250000 * L_n ^ 2 * W + 1 := by rw [hH₀_def]; exact Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ L_n ^ 2 * W := by nlinarith only [hLn_ge1, hW_ge4]
    linarith only [hlt, h1]
  have hH₀_ge16 : 16 ≤ H₀ := by
    have h1 : (16 : ℝ) ≤ (H₀ : ℝ) := by nlinarith only [hH₀_ge, hLn_ge1, hW_ge4]
    exact_mod_cast h1
  obtain ⟨U, hU_def⟩ : ∃ x : ℝ, x = 4 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d + 4 := ⟨_, rfl⟩
  have hU_ge4 : 4 ≤ U := by
    rw [hU_def]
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
    rw [hU_def]; linarith only [h1]
  have hU_le_all : U ≤ 5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) *
      (2 : ℝ) ^ (24 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
    have hbase : 16 * α_ratio / (r_star : ℝ) ≤ (2 : ℝ) ^ 23 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ)) := by
      have hr_pos : (0 : ℝ) < (r_star : ℝ) := by exact_mod_cast (by omega : 0 < r_star)
      rw [div_le_iff₀ hr_pos]
      have hnum : 16 * (281600 : ℝ) ≤ (2 : ℝ) ^ 23 := by norm_num
      have h1 := mul_le_mul_of_nonneg_left hα_le (by norm_num : (0 : ℝ) ≤ 16)
      have h2 : 16 * (281600 * (n : ℝ) * L_n ^ ((3 : ℝ) / 2)) ≤ (2 : ℝ) ^ 23 * L_n ^ ((3 : ℝ) / 2) * (n : ℝ) := by
        have hnn : 0 ≤ (n : ℝ) * L_n ^ ((3 : ℝ) / 2) := by positivity
        nlinarith only [hnum, hnn]
      have h3 : (2 : ℝ) ^ 23 * L_n ^ ((3 : ℝ) / 2) * ((n : ℝ) / (r_star : ℝ)) * (r_star : ℝ) =
          (2 : ℝ) ^ 23 * L_n ^ ((3 : ℝ) / 2) * (n : ℝ) := by field_simp [hr_pos.ne']
      linarith only [h1, h2, h3]
    have hpow_le : (16 * α_ratio / (r_star : ℝ)) ^ d ≤ (2 : ℝ) ^ (24 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity) hbase d
      rw [mul_pow, mul_pow] at h1
      have h23 : ((2 : ℝ) ^ 23) ^ d ≤ (2 : ℝ) ^ (23 * n) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hLn_d : (L_n ^ ((3 : ℝ) / 2)) ^ d ≤ L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
        rw [← Real.rpow_natCast (L_n ^ ((3 : ℝ) / 2)) d, ← Real.rpow_mul hLn_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hLn_ge1 ?_
        have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
        linarith only [hdn_r]
      have hnr_d : ((n : ℝ) / (r_star : ℝ)) ^ d ≤ (2 : ℝ) ^ n := by
        have hnr1 : (1 : ℝ) ≤ (n : ℝ) / (r_star : ℝ) :=
          (one_le_div (by exact_mod_cast (by omega : 0 < r_star))).mpr (by exact_mod_cast hrn)
        calc ((n : ℝ) / (r_star : ℝ)) ^ d ≤ ((n : ℝ) / (r_star : ℝ)) ^ r_star :=
              pow_le_pow_right₀ hnr1 (by omega)
          _ ≤ (2 : ℝ) ^ n := n_div_d_pow_d_le_two_pow_n (by omega) hrn
      calc (16 * α_ratio / (r_star : ℝ)) ^ d
          ≤ ((2 : ℝ) ^ 23) ^ d * (L_n ^ ((3 : ℝ) / 2)) ^ d * ((n : ℝ) / (r_star : ℝ)) ^ d := h1
        _ ≤ (2 : ℝ) ^ (23 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) * (2 : ℝ) ^ n := by gcongr
        _ = (2 : ℝ) ^ (24 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := by
            rw [mul_right_comm, ← pow_add]; congr 2; omega
    calc U ≤ 5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d := hU_le_5
      _ ≤ 5 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) *
            ((2 : ℝ) ^ (24 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := by ring
  obtain ⟨T₀, hT₀_def⟩ : ∃ x : ℕ, x = ⌈α_ratio * U⌉₊ := ⟨_, rfl⟩
  have hT₀_ge : α_ratio * U ≤ (T₀ : ℝ) := by rw [hT₀_def]; exact Nat.le_ceil _
  have hT₀_le : (T₀ : ℝ) ≤ α_ratio * U + 1 := by rw [hT₀_def]; exact le_of_lt (Nat.ceil_lt_add_one (mul_nonneg hα_pos.le hU_pos.le))
  have hT₀_big : 4 * R_tot ≤ T₀ := by
    have h1 : 4 * (R_tot : ℝ) ≤ (T₀ : ℝ) := by
      have h2 : 4 * (R_tot : ℝ) ≤ α_ratio * U := by
        nlinarith only [hα_ge, hU_ge4, show (0 : ℝ) ≤ (R_tot : ℝ) from Nat.cast_nonneg R_tot]
      linarith only [h2, hT₀_ge]
    exact_mod_cast h1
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
  have hΔ_le_real : (Δ : ℝ) ≤ 512 * Real.sqrt L_n * U := by
    have h1r : 2 * (R_tot : ℝ) * (Δ : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast (Nat.mul_div_le T₀ (2 * R_tot))
    have hR_pos : (0 : ℝ) < (R_tot : ℝ) := by exact_mod_cast (by omega : 0 < R_tot)
    have hR20 : (20 : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast hRtot_ge20
    have h2 : (T₀ : ℝ) ≤ 512 * (R_tot : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
      have h1a : (1 : ℝ) ≤ 256 * (R_tot : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := by nlinarith only [hR20, hsqrt4n_ge1]
      have h1_le : (1 : ℝ) ≤ 256 * (R_tot : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by nlinarith only [h1a, hU_ge4]
      dsimp only [α_ratio] at hT₀_le; linarith only [hT₀_le, h1_le]
    have h3 : 2 * (R_tot : ℝ) * (Δ : ℝ) ≤ 1024 * (R_tot : ℝ) * Real.sqrt L_n * U := by
      have hmul : 512 * (R_tot : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤
          512 * (R_tot : ℝ) * (2 * Real.sqrt L_n) * U :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt4n (by positivity)) hU_pos.le
      linarith only [h1r, h2, hmul]
    nlinarith only [h3, hR_pos]
  let H₁ : ℕ := 2 ^ R_final * H₀
  let T₁ : ℕ := T₀ - R_tot * Δ
  -- Step 2: Obtain slab lattice set `S` and shrink to `S₀` of exact size `2 * E₀`!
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
            have hd2 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
              have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
              linarith only [hd1_r]
            calc Real.exp ((d : ℝ) + 1) ≤ Real.exp (2 * (d : ℝ)) := Real.exp_le_exp.mpr hd2
              _ = (Real.exp 2) ^ d := by rw [← Real.exp_natCast_mul]; congr 1; ring
              _ ≤ (8 : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le he2 d
          rw [div_pow, div_le_iff₀ (by positivity)]
          have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < (d.factorial : ℝ))).mp hexp
          have h4 := mul_le_mul_of_nonneg_right he_le (by positivity : (0 : ℝ) ≤ (d.factorial : ℝ))
          linarith only [h3, h4]
        calc ((T₀ + d).choose d : ℝ) ≤ (((T₀ + d : ℕ) : ℝ) ^ d) / (d.factorial : ℝ) := h1
          _ ≤ (((T₀ + d : ℕ) : ℝ) ^ d) / ((((d : ℝ) + 1) / 8) ^ d) := by gcongr
          _ = (8 * ((T₀ : ℝ) + (d : ℝ)) / ((d : ℝ) + 1)) ^ d := by
              rw [← div_pow]; congr 1; push_cast; field_simp
      have hTd : (T₀ : ℝ) + (d : ℝ) ≤ 2 * α_ratio * U := by
        have hdn_r : (d : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast (by omega : d ≤ R_tot)
        have hR20 : (20 : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast hRtot_ge20
        have h1 : (d : ℝ) + 1 ≤ α_ratio * U := by nlinarith only [hdn_r, hR20, hα_ge, hU_ge4]
        linarith only [hT₀_le, h1]
      have hbase_le : 8 * ((T₀ : ℝ) + (d : ℝ)) / ((d : ℝ) + 1) ≤ 16 * α_ratio * U / (r_star : ℝ) := by
        have hdr_r : (d : ℝ) + 1 = (r_star : ℝ) := by exact_mod_cast hdr
        rw [hdr_r]
        exact div_le_div_of_nonneg_right (by linarith only [hTd]) (Nat.cast_nonneg r_star)
      have hE₀_bound : ((2 * E₀ : ℕ) : ℝ) ≤ 2 * (H₀ : ℝ) * (16 * α_ratio * U / (r_star : ℝ)) ^ d := by
        dsimp only [E₀]; push_cast
        have hpow := pow_le_pow_left₀ (by positivity) hbase_le d
        have hstep := mul_le_mul_of_nonneg_left (le_trans hsimp hpow) (by positivity : 0 ≤ 2 * (H₀ : ℝ))
        linarith only [hstep]
      have hRHS_eq : 2 * (H₀ : ℝ) * (16 * α_ratio * U / (r_star : ℝ)) ^ d =
          (2 * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d) * U ^ d := by
        rw [show 16 * α_ratio * U / (r_star : ℝ) = (16 * α_ratio / (r_star : ℝ)) * U by ring, mul_pow]; ring
      have hU_ge_fac : 4 * Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d ≤ U := by
        rw [hU_def]; linarith only []
      have hcard_ge : 2 * (H₀ : ℝ) * (16 * α_ratio * U / (r_star : ℝ)) ^ d ≤ (S.card : ℝ) := by
        rw [hRHS_eq]
        have hCK_pos : 0 < Real.sqrt (C_star : ℝ) * (K_slab : ℝ) :=
          mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hC1)) (by exact_mod_cast hK_slab_pos)
        have hfac : 2 * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d ≤ U / (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) := by
          rw [le_div_iff₀ hCK_pos]
          have hnn : 0 ≤ Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d :=
            mul_nonneg (mul_nonneg hCK_pos.le (Nat.cast_nonneg H₀)) (pow_nonneg (div_nonneg (mul_nonneg (by norm_num) hα_pos.le) (Nat.cast_nonneg r_star)) d)
          linarith only [hU_ge_fac, hnn]
        have hmul := mul_le_mul_of_nonneg_right hfac (pow_nonneg hU_pos.le d)
        have hUr : U / (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) * U ^ d =
            U ^ r_star / (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) := by
          rw [div_mul_eq_mul_div, ← pow_succ', hdr]
        rw [hUr] at hmul
        exact le_trans hmul hS_card
      exact le_trans hE₀_bound hcard_ge
    exact_mod_cast h2E₀_r
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq h2E₀_le_S
  have hS₀_pos : 1 ≤ S₀.card := by rw [hS₀_card]; omega
  -- Step 3: Build linear minor coordinates `etaLat, tildeAlpha, β`!
  have hb_span_q : ∃ c : Fin r_star → ℚ, ∀ i : Fin n, (b i : ℚ) = ∑ u : Fin r_star, c u * (A_star u i : ℚ) := by
    obtain ⟨c, hc⟩ := hsub.2.2.2
    refine ⟨fun u => (c u : ℚ), fun i => ?_⟩
    have hi := congrFun hc i
    have hq := congrArg (Int.cast : ℤ → ℚ) hi
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hq
  obtain ⟨etaLat, tildeAlpha, β, heta_add, heta_smul, htilde_lin, htilde_diff, heta_bd, hcomplex_decomp⟩ :=
    exists_archimedean_minor_coords_linear hr2 hrn hB1 (q := q) hsub.2.2.1 hb_ne hb_B hb_span_q
  -- Step 4: Set `L_max` (floor!), `R_int`, `E_max`, `W_shift`, and construct Siegel auxiliary solution `c_sol`!
  let L_max : Fin n → ℕ := fun i => ⌊32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ)⌋₊
  have hL_max_S₀ : ∀ lam ∈ S₀, ∀ i : Fin n, (lam i).natAbs ≤ L_max i := fun lam hlam i => by
    have h1 := hS_coord lam (hS₀_sub hlam) i
    have hw_pos : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
    have h2 : ((lam i).natAbs : ℝ) ≤ 32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ) := by
      rw [le_div_iff₀ hw_pos]
      have hcast : ((lam i).natAbs : ℝ) = |(lam i : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcast, mul_comm]; exact h1
    exact Nat.le_floor h2
  let W_shift : ℝ := ∑ i : Fin n, (w i : ℝ) * (L_max i : ℝ)
  have hW_shift_le : W_shift ≤ 32 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
    have hterm : ∀ i : Fin n, (w i : ℝ) * (L_max i : ℝ) ≤ 32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := fun i => by
      have hw_pos : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
      have hfl : (L_max i : ℝ) ≤ 32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U / (w i : ℝ) :=
        Nat.floor_le (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hU_pos.le) hw_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hfl hw_pos.le
      rwa [mul_div_cancel₀ _ hw_pos.ne'] at hmul
    calc W_shift ≤ ∑ _i : Fin n, (32 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = 32 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  obtain ⟨R_int, hR_int_def⟩ : ∃ x : ℕ, x = ⌈8 * Real.sqrt ((r_star : ℝ) + 1) * U⌉₊ := ⟨_, rfl⟩
  have hR_int_ge : 8 * Real.sqrt ((r_star : ℝ) + 1) * U ≤ (R_int : ℝ) := by rw [hR_int_def]; exact Nat.le_ceil _
  have hR_int_pos : 1 ≤ R_int := by
    have h1 : (1 : ℝ) ≤ 8 * Real.sqrt ((r_star : ℝ) + 1) * U := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt ((r_star : ℝ) + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt ((r_star : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) r_star])
      nlinarith only [hsq1, hU_ge4]
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_one]; linarith only [h1, hR_int_ge])
  have hS₀_Rint : ∀ lam ∈ S₀, ∀ i : Fin n, (lam i).natAbs ≤ R_int := fun lam hlam i => by
    have hball := hS_ball lam (hS₀_sub hlam)
    have hterm : ((w i : ℝ) * (lam i : ℝ)) ^ 2 ≤ (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun k : Fin n => ((w k : ℝ) * (lam k : ℝ)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hball
    have habs : |(w i : ℝ) * (lam i : ℝ)| ≤ 8 * Real.sqrt ((r_star : ℝ) + 1) * U := by
      have hsq : |(w i : ℝ) * (lam i : ℝ)| ^ 2 ≤ (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by
        rwa [sq_abs]
      exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hU_pos.le)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at habs
    have hwi1 : (1 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast hw i
    have hlam_le : |(lam i : ℝ)| ≤ 8 * Real.sqrt ((r_star : ℝ) + 1) * U := by
      have h1 : |(lam i : ℝ)| ≤ (w i : ℝ) * |(lam i : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hwi1
      linarith only [h1, habs]
    have hcast : ((lam i).natAbs : ℝ) = |(lam i : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact Nat.cast_le (α := ℝ).mp (by rw [hcast]; linarith only [hlam_le, hR_int_ge])
  let E_max : ℕ := 2 * B * R_int
  have hE_max_pos : 1 ≤ E_max := by dsimp only [E_max]; nlinarith only [hB1, hR_int_pos]
  have hE_max_bd : ∀ lam ∈ S₀, ∀ j : Fin d, |etaLat lam j| ≤ (E_max : ℤ) := fun lam hlam j => by
    have h := heta_bd lam R_int (hS₀_Rint lam hlam) j
    dsimp only [E_max]; push_cast; exact h
  -- Siegel linear system over `S₀` (`E₀` equations, `2 * E₀` unknowns)!
  let e_row : Fin E₀ ≃ Fin H₀ × (simplexFinset d T₀) :=
    (Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, E₀])).symm
  let e_col : Fin (2 * E₀) ≃ S₀ :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS₀_card])).symm
  let A_sys : Fin E₀ → Fin (2 * E₀) → ℤ := fun row col =>
    let s := (e_row row).1.val
    let τ := (e_row row).2.val
    let lam := (e_col col).val
    (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
      ∏ i : Fin n, (q i : ℤ) ^ ((s * L_max i : ℤ) + (s : ℤ) * lam i).toNat
  obtain ⟨M_bd, hM_bd_def⟩ : ∃ x : ℕ, x = ⌈(E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)⌉₊ := ⟨_, rfl⟩
  have hM_bd_ge : (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) ≤ (M_bd : ℝ) := by rw [hM_bd_def]; exact Nat.le_ceil _
  have hM_bd_pos : 1 ≤ M_bd := by
    have h1 : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ := one_le_pow₀ (by exact_mod_cast hE_max_pos)
    have hW_nn : 0 ≤ W_shift := Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : (1 : ℝ) ≤ Real.exp (2 * (H₀ : ℝ) * W_shift) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hW_nn)
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_one]; nlinarith only [h1, h2, hM_bd_ge])
  have hA_sys_bd : ∀ row col, |A_sys row col| ≤ (M_bd : ℤ) := fun row col => by
    let s := (e_row row).1.val
    let hs := (e_row row).1.isLt
    let τ := (e_row row).2.val
    let hτ := (e_row row).2.property
    let lam := (e_col col).val
    let hlam := (e_col col).property
    have hreal : (|A_sys row col| : ℝ) ≤ (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) := by
      dsimp only [A_sys]; push_cast
      rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
      have h1 : ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)| ≤ (E_max : ℝ) ^ T₀ := by
        calc ∏ j : Fin d, |(etaLat lam j : ℝ) ^ (τ j)|
            ≤ ∏ j : Fin d, (E_max : ℝ) ^ (τ j) := by
              gcongr with j _; rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hE_max_bd lam hlam j) _
          _ = (E_max : ℝ) ^ (∑ j : Fin d, τ j) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ (E_max : ℝ) ^ T₀ := pow_le_pow_right₀ (by exact_mod_cast hE_max_pos) (mem_simplexFinset.mp hτ)
      have h2 : ∏ i : Fin n, |(q i : ℝ) ^ ((s * L_max i : ℤ) + (s : ℤ) * lam i).toNat| ≤
          Real.exp (2 * (H₀ : ℝ) * W_shift) := by
        dsimp only [W_shift]; rw [Finset.mul_sum, Real.exp_sum]
        gcongr with i _
        rw [abs_of_pos (pow_pos (by have := hq2 i; exact_mod_cast (by omega : 0 < q i)) _)]
        have hqi1 : (1 : ℝ) ≤ (q i : ℝ) := by have := hq2 i; exact_mod_cast (by omega : 1 ≤ q i)
        have hqi_pos : (0 : ℝ) < (q i : ℝ) := by linarith only [hqi1]
        have hexp_le : ((s * L_max i : ℤ) + (s : ℤ) * lam i).toNat ≤ 2 * H₀ * L_max i := by
          have hl : lam i ≤ (L_max i : ℤ) := by
            have := le_abs_self (lam i); rw [Int.abs_eq_natAbs] at this
            have := hL_max_S₀ lam hlam i; omega
          have h1' : (s : ℤ) * lam i ≤ (s : ℤ) * (L_max i : ℤ) := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg s)
          have h2' : (s : ℤ) * (L_max i : ℤ) ≤ (H₀ : ℤ) * (L_max i : ℤ) :=
            mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (le_of_lt hs)) (Int.natCast_nonneg _)
          have hsum_z : (s * L_max i : ℤ) + (s : ℤ) * lam i ≤ ((2 * H₀ * L_max i : ℕ) : ℤ) := by
            push_cast; linarith only [h1', h2']
          exact Int.toNat_le.mpr hsum_z
        calc (q i : ℝ) ^ ((s * L_max i : ℤ) + (s : ℤ) * lam i).toNat
            ≤ (q i : ℝ) ^ (2 * H₀ * L_max i) := pow_le_pow_right₀ hqi1 hexp_le
          _ = Real.exp (((2 * H₀ * L_max i : ℕ) : ℝ) * Real.log (q i : ℝ)) := by
              rw [← Real.exp_log (pow_pos hqi_pos _), Real.log_pow]
          _ ≤ Real.exp (2 * (H₀ : ℝ) * ((w i : ℝ) * (L_max i : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_; push_cast
              have hnn : 0 ≤ 2 * (H₀ : ℝ) * (L_max i : ℝ) := by positivity
              have := mul_le_mul_of_nonneg_left (hw_log i) hnn; linarith only [this]
      exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have hreal_abs : ((|A_sys row col| : ℤ) : ℝ) ≤ (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) := by
      simpa only [Int.cast_abs] using hreal
    exact Int.cast_le (R := ℝ).mp (by rw [Int.cast_natCast]; linarith only [hreal_abs, hM_bd_ge])
  obtain ⟨p_sol, hp_nz, hp_bd, hp_zero⟩ := siegel_lemma_int A_sys hE₀_pos le_rfl hM_bd_pos hA_sys_bd
  let c_sol : (Fin n → ℤ) → ℤ := fun lam => if h : lam ∈ S₀ then p_sol (e_col.symm ⟨lam, h⟩) else 0
  let C_coef : ℕ := 2 * (2 * E₀) * M_bd
  have hC_coef_pos : 1 ≤ C_coef := by dsimp only [C_coef]; nlinarith only [hE₀_pos, hM_bd_pos]
  have hC_coef_bd : ∀ lam ∈ S₀, |c_sol lam| ≤ (C_coef : ℤ) := fun lam hlam => by
    dsimp only [c_sol]; rw [dif_pos hlam]
    have := hp_bd (e_col.symm ⟨lam, hlam⟩); dsimp only [C_coef]; push_cast; exact this
  have hc_sol_nz : ∃ lam ∈ S₀, c_sol lam ≠ 0 := by
    rcases hp_nz with ⟨col0, hcol0⟩
    refine ⟨(e_col col0).val, (e_col col0).property, ?_⟩
    dsimp only [c_sol]; rw [dif_pos (e_col col0).property, Subtype.eta, Equiv.symm_apply_apply]
    exact hcol0
  have hvan₀ : ∀ s < H₀, ∀ τ ∈ simplexFinset d T₀, PhiLat S₀ c_sol etaLat q τ s = 0 := fun s hs τ hτ => by
    let row : Fin E₀ := e_row.symm (⟨s, hs⟩, ⟨τ, hτ⟩)
    have hrow_eq : e_row row = (⟨s, hs⟩, ⟨τ, hτ⟩) := e_row.apply_symm_apply _
    have h0 := hp_zero row
    have hQ_pos : (Qshift q L_max s : ℚ) ≠ 0 := by
      dsimp only [Qshift]
      exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by have := hq2 i; omega))
    have hprod_eq : (Qshift q L_max s : ℚ) * PhiLat S₀ c_sol etaLat q τ s =
        ((∑ lam ∈ S₀, c_sol lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
          (∏ i : Fin n, (q i : ℤ) ^ ((s * L_max i : ℤ) + (s : ℤ) * lam i).toNat) : ℤ) : ℚ) := by
      dsimp only [Qshift, PhiLat]; rw [Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun lam hlam => ?_
      have hexp_nn : ∀ i : Fin n, 0 ≤ (s * L_max i : ℤ) + (s : ℤ) * lam i := fun i => by
        have hl : -((L_max i : ℤ)) ≤ lam i := by
          have := neg_abs_le (lam i); rw [Int.abs_eq_natAbs] at this
          have := hL_max_S₀ lam hlam i; omega
        have := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg s); linarith only [this]
      rw [show (∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) *
            ((c_sol lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              ∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) =
            (c_sol lam : ℚ) * (∏ j : Fin d, (etaLat lam j : ℚ) ^ (τ j)) *
              ((∏ i : Fin n, (q i : ℚ) ^ (s * L_max i)) *
                ∏ i : Fin n, (q i : ℚ) ^ ((s : ℤ) * lam i)) by ring]
      congr 1; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hqi_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq2 i; omega)
      rw [← zpow_natCast (q i : ℚ), ← zpow_add₀ hqi_ne, ← zpow_natCast (q i : ℚ)]
      congr 1; rw [Int.toNat_of_nonneg (hexp_nn i)]; push_cast; ring
    have hsum_z0 : ∑ lam ∈ S₀, c_sol lam * (∏ j : Fin d, (etaLat lam j) ^ (τ j)) *
        (∏ i : Fin n, (q i : ℤ) ^ ((s * L_max i : ℤ) + (s : ℤ) * lam i).toNat) = 0 := by
      rw [← h0]
      trans ∑ x : {m // m ∈ S₀}, A_sys row (e_col.symm x) * p_sol (e_col.symm x)
      · rw [← Finset.sum_attach S₀]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [A_sys, c_sol]
        rw [Equiv.apply_symm_apply, hrow_eq, dif_pos x.property]
        ring
      · exact Fintype.sum_equiv e_col.symm _ _ fun _ => rfl
    rw [hsum_z0, Int.cast_zero] at hprod_eq
    exact (mul_eq_zero.mp hprod_eq).resolve_left hQ_pos
  -- Step 5: Verify analytic hypotheses for BOTH `K` Kummer halvings AND `R_final` final doublings!
  let ε_slab : ℝ := 2 * Real.exp (-(100 * (n : ℝ))) * U
  let δ_err : ℝ := (R_int : ℝ) * Λ
  have hε_pos : 0 < ε_slab := by positivity
  have hδ_nn : 0 ≤ δ_err := by positivity
  have hε_le_U : ε_slab ≤ U := by
    have h1 : 2 * Real.exp (-(100 * (n : ℝ))) ≤ 1 := by
      have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
      have h100 : (2 : ℝ) ≤ 100 * (n : ℝ) := by
        have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith only [h2n]
      have h2le : (2 : ℝ) ≤ Real.exp (100 * (n : ℝ)) := le_trans he2 (Real.exp_le_exp.mpr h100)
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith only [h2le]
    dsimp only [ε_slab]; nlinarith only [h1, hU_pos]
  have hRint_le : (R_int : ℝ) ≤ 9 * (n : ℝ) * U := by
    have hlt : (R_int : ℝ) < 8 * Real.sqrt ((r_star : ℝ) + 1) * U + 1 := by
      rw [hR_int_def]; exact Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hU_pos.le)
    have hsq_le : Real.sqrt ((r_star : ℝ) + 1) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
      have hrn_r : (r_star : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hrn_r, hn2]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 8 * Real.sqrt ((r_star : ℝ) + 1) * U ≤ 8 * (n : ℝ) * U := by nlinarith only [hsq_le, hU_pos]
    nlinarith only [hlt, h1, hn2, hU_ge4]
  have hlogH₀ : Real.log (H₀ : ℝ) ≤ 25 * W * L_n := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < H₀)) hH₀_le
    rw [Real.log_mul (by positivity) hW_pos.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hlog250k : Real.log (250001 : ℝ) ≤ 13 := by
      have : (250001 : ℝ) ≤ Real.exp 13 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h13 : (2.7 : ℝ) ^ 13 ≤ Real.exp 13 := by
          rw [show Real.exp (13 : ℝ) = (Real.exp 1) ^ 13 by rw [← Real.exp_natCast_mul]; norm_num]
          exact pow_le_pow_left₀ (by norm_num) he27 13
        have hnum : (250001 : ℝ) ≤ (2.7 : ℝ) ^ 13 := by norm_num
        linarith only [hnum, h13]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
    have hlogW : Real.log W ≤ W := by linarith only [Real.log_le_sub_one_of_pos hW_pos]
    push_cast at h1
    nlinarith only [h1, hlog250k, hlogLn, hlogW, hW_ge4, hLn_ge1]
  have hlogE_le : Real.log (2 * (E_max : ℝ)) ≤ 255 * W * L_n := by
    have hE_le : 2 * (E_max : ℝ) ≤ 36 * (B : ℝ) * (n : ℝ) *
        (5 * (Real.sqrt (C_star : ℝ) * (K_slab : ℝ)) * (H₀ : ℝ) * (2 : ℝ) ^ (24 * n) * L_n ^ ((3 : ℝ) / 2 * (n : ℝ))) := by
      have h1 : 2 * (E_max : ℝ) = 4 * (B : ℝ) * (R_int : ℝ) := by dsimp only [E_max]; push_cast; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hRint_le (by positivity : (0 : ℝ) ≤ 4 * (B : ℝ))
      have h3 := mul_le_mul_of_nonneg_left hU_le_all (by positivity : (0 : ℝ) ≤ 36 * (B : ℝ) * (n : ℝ))
      linarith only [h2, h3]
    have hCK_pos : 0 < Real.sqrt (C_star : ℝ) * (K_slab : ℝ) := mul_pos hsqrtC_pos (by exact_mod_cast hK_slab_pos)
    have hB_pos_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hH0_pos_r : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
    have h224_pos : (0 : ℝ) < (2 : ℝ) ^ (24 * n) := pow_pos (by norm_num) _
    have hLpow_pos : (0 : ℝ) < L_n ^ ((3 : ℝ) / 2 * (n : ℝ)) := Real.rpow_pos_of_pos hLn_pos _
    have hE2_pos : (0 : ℝ) < 2 * (E_max : ℝ) := by
      have hE_p : (0 : ℝ) < (E_max : ℝ) := by exact_mod_cast hE_max_pos
      linarith only [hE_p]
    have hlog1 := Real.log_le_log hE2_pos hE_le
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) hB_pos_r) hn_pos_r).ne'
          (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hCK_pos) hH0_pos_r) h224_pos) hLpow_pos).ne',
        Real.log_mul (mul_pos (by norm_num) hB_pos_r).ne' hn_pos_r.ne',
        Real.log_mul (by norm_num) hB_pos_r.ne',
        Real.log_mul (mul_pos (mul_pos (mul_pos (by norm_num) hCK_pos) hH0_pos_r) h224_pos).ne' hLpow_pos.ne',
        Real.log_mul (mul_pos (mul_pos (by norm_num) hCK_pos) hH0_pos_r).ne' h224_pos.ne',
        Real.log_mul (mul_pos (by norm_num) hCK_pos).ne' hH0_pos_r.ne',
        Real.log_mul (by norm_num) hCK_pos.ne',
        Real.log_pow, Real.log_rpow hLn_pos] at hlog1
    have hlog180 : Real.log 36 + Real.log 5 ≤ 6 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      have : (36 * 5 : ℝ) ≤ Real.exp 6 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 7
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    have hlogn : Real.log (n : ℝ) ≤ L_n := Real.log_le_log hn_pos_r (by linarith only [])
    have hlogLn : Real.log L_n ≤ L_n := by linarith only [Real.log_le_sub_one_of_pos hLn_pos]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h24n : ((24 * n : ℕ) : ℝ) * Real.log 2 ≤ 24 * W := by push_cast; nlinarith only [hlog2_lt1, hn_le_W, hn_nn]
    have h32n : ((3 : ℝ) / 2 * (n : ℝ)) * Real.log L_n ≤ 2 * W * L_n := by nlinarith only [hlogLn, hn_le_W, hLn_ge1, hn_nn]
    nlinarith only [hlog1, hlog180, hlogB_le_W, hlogn, hlog_CK_le, hlogH₀, h24n, h32n, hW_ge4, hLn_ge1]
  have hlogU_le : Real.log U ≤ 255 * W * L_n := by
    have hU_le_2E : U ≤ 2 * (E_max : ℝ) := by
      have h1 : U ≤ (R_int : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt ((r_star : ℝ) + 1) := by
          calc (1 : ℝ) = Real.sqrt 1 := by simp
            _ ≤ Real.sqrt ((r_star : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) r_star])
        nlinarith only [hsq1, hU_pos, hR_int_ge]
      have h2 : (R_int : ℝ) ≤ 2 * (E_max : ℝ) := by
        dsimp only [E_max]; push_cast
        have hB1_r : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
        nlinarith only [hB1_r, show (0 : ℝ) ≤ (R_int : ℝ) from Nat.cast_nonneg R_int]
      exact le_trans h1 h2
    exact le_trans (Real.log_le_log hU_pos hU_le_2E) hlogE_le
  have hΔ_ge2 : 64 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤ (Δ : ℝ) := by
    have hR_pos : (0 : ℝ) < (R_tot : ℝ) := by exact_mod_cast (by omega : 0 < R_tot)
    calc 64 * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U
        = (α_ratio * U) / (4 * (R_tot : ℝ)) := by dsimp only [α_ratio]; field_simp [hR_pos.ne']; ring
      _ ≤ (T₀ : ℝ) / (4 * (R_tot : ℝ)) := by gcongr
      _ ≤ (Δ : ℝ) := hΔ_ge_real
  have harch_lin : 4 * W_shift + 6 * ε_slab < 50 * (n : ℝ) * (Δ : ℝ) := by
    have h1 : 4 * W_shift ≤ 128 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by linarith only [hW_shift_le]
    have h2 : 6 * ε_slab ≤ 6 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnsq : (1 : ℝ) ≤ (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) := by nlinarith only [hn2, hsqrt4n_ge1]
      have h1U : U ≤ (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by nlinarith only [hnsq, hU_pos]
      linarith only [hε_le_U, h1U]
    have h3 : 3200 * (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U ≤ 50 * (n : ℝ) * (Δ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hΔ_ge2 (by positivity : (0 : ℝ) ≤ 50 * (n : ℝ))
      linarith only [this]
    have hpos : 0 < (n : ℝ) * Real.sqrt (Real.log (4 * (n : ℝ) + 4)) * U := by positivity
    linarith only [h1, h2, h3, hpos]
  have hslab_ratio : 12 * ε_slab / (Δ : ℝ) ≤ Real.exp (-(100 * (n : ℝ))) := by
    have hΔ_ge_64U : 64 * U ≤ (Δ : ℝ) := by nlinarith only [hΔ_ge2, hsqrt4n_ge1, hU_pos]
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith only [hΔ_ge_64U, hU_pos]
    rw [div_le_iff₀ hΔ_pos]; dsimp only [ε_slab]
    have hmul := mul_le_mul_of_nonneg_left hΔ_ge_64U (Real.exp_pos (-(100 * (n : ℝ)))).le
    have hnn : 0 ≤ Real.exp (-(100 * (n : ℝ))) * U := by positivity
    linarith only [hmul, hnn]
  -- Bound `log S₀.card + log C_coef + T₀ * log (2 * E_max) + 2 < 50 * n * H₀ * Δ`!
  have hlogS₀_le : Real.log (S₀.card : ℝ) ≤ (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) / 4 := by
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
    have hH0_pos_r : (0 : ℝ) < (H₀ : ℝ) := by exact_mod_cast (by omega : 0 < H₀)
    have hT0_pos_r : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast (by omega : 0 < T₀)
    have hlog1 := Real.log_le_log (by rw [hS₀_card]; exact_mod_cast (by omega : 0 < 2 * E₀)) hS₀_le_E
    rw [Real.log_mul (mul_pos (by norm_num) hH0_pos_r).ne' (pow_pos (mul_pos (by norm_num) hT0_pos_r) d).ne',
        Real.log_mul (by norm_num) hH0_pos_r.ne', Real.log_pow] at hlog1
    have h2E_ge2 : (2 : ℝ) ≤ 2 * (E_max : ℝ) := by
      have hE1 : (1 : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hE_max_pos
      linarith only [hE1]
    have hlogE_ge : (1 : ℝ) / 2 ≤ Real.log (2 * (E_max : ℝ)) := le_trans hlog2_ge (Real.log_le_log (by norm_num) h2E_ge2)
    have hlog2H₀ : Real.log 2 + Real.log (H₀ : ℝ) ≤ (H₀ : ℝ) := by
      have h2 : Real.log (H₀ : ℝ) ≤ (H₀ : ℝ) / 2 := by
        have := Real.log_le_sub_one_of_pos (div_pos hH0_pos_r (by norm_num : (0 : ℝ) < 2))
        rw [Real.log_div hH0_pos_r.ne' (by norm_num)] at this; linarith only [this, hlog2_lt1]
      have hH16 : (16 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast hH₀_ge16
      linarith only [h2, hlog2_lt1, hH16]
    have hH₀_le_U : (H₀ : ℝ) ≤ U := by
      have hpow1 : (1 : ℝ) ≤ (16 * α_ratio / (r_star : ℝ)) ^ d := one_le_pow₀ hratio_ge1
      have hK1 : (1 : ℝ) ≤ (K_slab : ℝ) := by exact_mod_cast hK_slab_pos
      have hH0_nn : (0 : ℝ) ≤ (H₀ : ℝ) := Nat.cast_nonneg H₀
      have ha : (1 : ℝ) ≤ Real.sqrt (C_star : ℝ) * (K_slab : ℝ) := by nlinarith only [hsqrtC_ge1, hK1]
      have hb : (H₀ : ℝ) ≤ Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) := by nlinarith only [ha, hH0_nn]
      have hc : Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) ≤
          Real.sqrt (C_star : ℝ) * (K_slab : ℝ) * (H₀ : ℝ) * (16 * α_ratio / (r_star : ℝ)) ^ d :=
        le_mul_of_one_le_right (by linarith only [hb, hH0_nn]) hpow1
      rw [hU_def]; linarith only [hb, hc, hH0_nn]
    have hH₀_le_T₀ : (H₀ : ℝ) ≤ (T₀ : ℝ) / 100 := by
      have hR20 : (20 : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast hRtot_ge20
      nlinarith only [hH₀_le_U, hR20, hα_ge, hT₀_ge, hU_ge4]
    have hd_log2T₀ : (d : ℝ) * Real.log (2 * (T₀ : ℝ)) ≤ (T₀ : ℝ) / 20 := by
      have hlog2T : Real.log (2 * (T₀ : ℝ)) ≤ 2 * Real.sqrt (2 * (T₀ : ℝ)) := by
        have h2T_pos : (0 : ℝ) < 2 * (T₀ : ℝ) := mul_pos (by norm_num : (0 : ℝ) < 2) hT0_pos_r
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h2T_pos)
        rw [Real.log_sqrt h2T_pos.le] at h1; linarith only [h1]
      have hT_big : 3200 * (d : ℝ) ^ 2 ≤ (T₀ : ℝ) := by
        have h1 : (d : ℝ) ≤ (R_tot : ℝ) := by exact_mod_cast (by omega : d ≤ R_tot)
        have hLn2 : (1 : ℝ) ≤ L_n ^ 2 := by nlinarith only [hLn_ge1]
        have hH_n : 100 * (n : ℝ) ≤ (H₀ : ℝ) := by nlinarith only [hH₀_ge, hLn2, hn_le_W, hW_ge4]
        have hdn_r : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
        have hU_ge_100d : 100 * (d : ℝ) ≤ U := by linarith only [hH₀_le_U, hH_n, hdn_r]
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
      (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) + 2 * (H₀ : ℝ) * W_shift := by
    have hM_le : (M_bd : ℝ) ≤ 2 * ((E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)) := by
      have hlt : (M_bd : ℝ) < (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) + 1 := by
        rw [hM_bd_def]; exact Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le)
      have ha : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ := one_le_pow₀ (by exact_mod_cast hE_max_pos)
      have hb : (1 : ℝ) ≤ Real.exp (2 * (H₀ : ℝ) * W_shift) := Real.one_le_exp (by
        have hWnn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hWnn)
      have h1 : (1 : ℝ) ≤ (E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift) := by nlinarith only [ha, hb]
      linarith only [hlt, h1]
    have hC_le : (C_coef : ℝ) ≤ 4 * (S₀.card : ℝ) * ((E_max : ℝ) ^ T₀ * Real.exp (2 * (H₀ : ℝ) * W_shift)) := by
      have hC_nat : C_coef = 2 * S₀.card * M_bd := by dsimp only [C_coef]; rw [hS₀_card]
      have h1 : (C_coef : ℝ) = (2 * (S₀.card : ℝ)) * (M_bd : ℝ) := by
        rw [hC_nat, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hM_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg S₀.card))
      linarith only [h2]
    have hS₀_pos_r : (0 : ℝ) < (S₀.card : ℝ) := by rw [hS₀_card]; exact_mod_cast (by omega : 0 < 2 * E₀)
    have hE_pos_r : (0 : ℝ) < (E_max : ℝ) := by exact_mod_cast hE_max_pos
    have h1 := Real.log_le_log (by exact_mod_cast hC_coef_pos) hC_le
    have h4S : (4 * (S₀.card : ℝ)) ≠ 0 := (mul_pos (by norm_num) hS₀_pos_r).ne'
    have hET : ((E_max : ℝ) ^ T₀) ≠ 0 := (pow_pos hE_pos_r T₀).ne'
    have hExp : Real.exp (2 * (H₀ : ℝ) * W_shift) ≠ 0 := (Real.exp_pos _).ne'
    rw [Real.log_mul h4S (mul_ne_zero hET hExp), Real.log_mul (by norm_num) hS₀_pos_r.ne',
        Real.log_mul hET hExp, Real.log_pow, Real.log_exp] at h1
    have hlogE_mono : Real.log (E_max : ℝ) ≤ Real.log (2 * (E_max : ℝ)) :=
      Real.log_le_log hE_pos_r (by linarith only [hE_pos_r])
    have hTmono := mul_le_mul_of_nonneg_left hlogE_mono (Nat.cast_nonneg T₀)
    linarith only [h1, hTmono]
  clear hK_slab_def hH₀_def hU_def hT₀_def hR_int_def hM_bd_def hM_bd_ge hR_int_ge hA_sys_bd hp_nz hp_bd hp_zero
  have hW_shift_nn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hLn_le_n1 : L_n ≤ (n : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)
    dsimp only [L_n]; linarith only [h]
  have hR_le_E : R_int ≤ E_max := by
    dsimp only [E_max]
    exact Nat.le_mul_of_pos_left R_int (by omega : 0 < 2 * B)
  set B_tot : ℝ := (2 : ℝ) ^ (450 * n + 130) * L_n ^ (4 * n) * Ω * W ^ 3
  obtain ⟨harch_const, hδ_le_slab, hδ_small1, harch_err_H₁⟩ :=
    c_exp_arch_master_bounds hn hH₀_ge16 hΔ_ge1 hRtot_ge20 hT₀_big hRfin_ge
      hS₀_pos hC_coef_pos hE_max_pos hR_int_pos hR_le_E hLn_ge1 hLn_le_n1
      hΩ_pos hW_ge4 hn_le_W hU_ge4 hW_shift_nn hε_pos hε_le_U hΛ_nn
      hH₀_ge hH₀_le hlogH₀ hCK_le hU_le_all hlogU_le hΔ_ge_real hΔ_ge2 hΔ_le_real
      hRtot_le h2R_le hlogΓ_le hW_shift_le hlogE_le hlogS₀_le hlogC_le harch_lin hΛ_not
  have hslab_tilde : ∀ lam ∈ S₀, |tildeAlpha lam| ≤ ε_slab := fun lam hlam => by
    have hα_bd := hS_slab lam (hS₀_sub hlam)
    have hα_le : |∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| ≤ Real.exp (-(100 * (n : ℝ))) * U := by
      have hK_pos : (0 : ℝ) < (K_slab : ℝ) := by exact_mod_cast hK_slab_pos
      refine le_trans hα_bd ?_
      rw [div_le_iff₀ hK_pos, Real.exp_neg, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _)]
      have := mul_le_mul_of_nonneg_left hK_slab_ge hU_pos.le; linarith only [this]
    have hdiff := htilde_diff lam R_int (hS_span lam (hS₀_sub hlam)) (hS₀_Rint lam hlam)
    have htri : |tildeAlpha lam| ≤ |tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| +
        |∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)| := by
      have hdecomp : tildeAlpha lam = (tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)) +
          ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ) := by ring
      conv_lhs => rw [hdecomp]
      exact abs_add_le _ _
    dsimp only [ε_slab]; linarith only [htri, hdiff, hδ_le_slab, hα_le]
  -- Step 6: Run `K` rounds of Iterated Kummer–Besicovitch Halving!
  have hHbig_le_H1 : 2 ^ (n + 2) * H₀ ≤ H₁ := by
    dsimp only [H₁]; exact Nat.mul_le_mul_right H₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hHbig_le_H1_r : ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hHbig_le_H1
  have hδ_small_big : 4 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * δ_err ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHbig_le_H1_r (by norm_num : (0 : ℝ) ≤ 4)) hδ_nn
    linarith only [this, hδ_small1]
  have harch_err_big : Real.log (S₀.card : ℝ) + Real.log (C_coef : ℝ) + (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) +
      4 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * W_shift + 6 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * ε_slab +
      (((2 ^ (n + 2) * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ)) +
      (Δ : ℝ) * Real.log (max 1 ε_slab) +
      Real.log (8 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * δ_err + Real.exp (-B_tot)) +
      (2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) < -2 := by
    have hW_nn : 0 ≤ W_shift := Finset.sum_nonneg fun _ _ => by positivity
    have hHbig_pos : 1 ≤ 2 ^ (n + 2) * H₀ := Nat.mul_pos (Nat.one_le_pow (n + 2) 2 (by norm_num)) (by omega)
    have hHb1 : (1 : ℝ) ≤ ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) := by exact_mod_cast hHbig_pos
    have h1 : 4 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * W_shift ≤ 4 * (H₁ : ℝ) * W_shift := by gcongr
    have h2 : 6 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * ε_slab ≤ 6 * (H₁ : ℝ) * ε_slab := by gcongr
    have h3 : (((2 ^ (n + 2) * H₀) * Δ + 2 : ℕ) : ℝ) * Real.log (8 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ)) ≤
        ((H₁ * Δ + 2 : ℕ) : ℝ) * Real.log (8 * (H₁ : ℝ)) :=
      mul_le_mul (by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right Δ hHbig_le_H1) 2)
        (Real.log_le_log (by linarith only [hHb1]) (by linarith only [hHbig_le_H1_r]))
        (Real.log_nonneg (by linarith only [hHb1])) (by positivity)
    have h4 : Real.log (8 * ((2 ^ (n + 2) * H₀ : ℕ) : ℝ) * δ_err + Real.exp (-B_tot)) ≤
        Real.log (8 * (H₁ : ℝ) * δ_err + Real.exp (-B_tot)) :=
      Real.log_le_log (add_pos_of_nonneg_of_pos (by positivity) (Real.exp_pos _)) (by gcongr)
    linarith only [harch_err_H₁, h1, h2, h3, h4]
  have hKΔ_le : K * (n + 3) * Δ ≤ T₀ := by
    have h1 : K * (n + 3) ≤ R_tot := Nat.le_add_right _ _
    have h2 := Nat.mul_le_mul_right Δ h1
    omega
  obtain ⟨S_K, c_K, z_K, hSK_card, hSK_span, hcK_nz, hcK_bd, hzK, hSK_diff, hvan_K0⟩ :=
    archimedean_kummer_halving_iterate (by omega : 1 ≤ n) (by omega : 1 ≤ H₀) hΔ_ge1
      hprime hinj hw_log hsat (fun lam hlam => hS_span lam (hS₀_sub hlam)) hL_max_S₀
      hc_sol_nz hC_coef_bd heta_add heta_smul hE_max_bd htilde_lin
      hε_pos hδ_nn (Real.exp_pos (-B_tot)) hslab_tilde
      (fun lam hlam => htilde_diff lam R_int (hS_span lam (hS₀_sub hlam)) (hS₀_Rint lam hlam))
      hS₀_pos hC_coef_pos hE_max_pos hslab_ratio hδ_small_big harch_const harch_lin harch_err_big
      hvan₀ K hKΔ_le
  -- Step 7: Run `R_final` shifted Phase-1 doublings on `(S_K, c_K)` up to `H₁ = 2^{R_final} * H₀`!
  have hSK_pos : 1 ≤ S_K.card := by
    rcases hcK_nz with ⟨lam0, hlam0, _⟩; exact Finset.card_pos.mpr ⟨lam0, hlam0⟩
  have heta_zero : ∀ j, etaLat 0 j = 0 := fun j => by have := heta_smul 0 0 j; simpa using this
  have heta_neg : ∀ x j, etaLat (-x) j = -etaLat x j := fun x j => by have := heta_smul (-1) x j; simpa using this
  have htilde_add : ∀ x y, tildeAlpha (x + y) = tildeAlpha x + tildeAlpha y := fun x y => by
    rw [htilde_lin, htilde_lin, htilde_lin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [heta_add]; push_cast; ring
  have htilde_smul : ∀ (m : ℤ) x, tildeAlpha (m • x) = (m : ℝ) * tildeAlpha x := fun m x => by
    rw [htilde_lin, htilde_lin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [heta_smul]; push_cast; ring
  have htilde_zero : tildeAlpha 0 = 0 := by rw [htilde_lin]; simp [heta_zero]
  have htilde_neg : ∀ x, tildeAlpha (-x) = -tildeAlpha x := fun x => by have := htilde_smul (-1) x; simpa using this
  have hzK_L : ∀ i, (z_K i).natAbs ≤ L_max i := fun i => by
    rcases hzK with rfl | hneg
    · simp
    · have := hL_max_S₀ (-z_K) hneg i; simpa using this
  have hzK_E : ∀ j, |etaLat z_K j| ≤ (E_max : ℤ) := fun j => by
    rcases hzK with rfl | hneg
    · simp [heta_zero]
    · have := hE_max_bd (-z_K) hneg j; rwa [heta_neg, abs_neg] at this
  have hzK_tilde : |tildeAlpha z_K| ≤ ε_slab := by
    rcases hzK with rfl | hneg
    · rw [htilde_zero, abs_zero]; exact hε_pos.le
    · have := hslab_tilde (-z_K) hneg; rwa [htilde_neg, abs_neg] at this
  have hzK_diff : |tildeAlpha z_K - ∑ i : Fin n, (z_K i : ℝ) * Real.log (q i : ℝ)| ≤ δ_err := by
    rcases hzK with rfl | hneg
    · simp [htilde_zero, hδ_nn]
    · have := htilde_diff (-z_K) R_int (hS_span (-z_K) (hS₀_sub hneg)) (hS₀_Rint (-z_K) hneg)
      rw [htilde_neg] at this
      have hrew : -tildeAlpha z_K - ∑ i : Fin n, (((-z_K) i : ℤ) : ℝ) * Real.log (q i : ℝ) =
          -(tildeAlpha z_K - ∑ i : Fin n, (z_K i : ℝ) * Real.log (q i : ℝ)) := by
        simp [Finset.sum_neg_distrib]; ring
      rwa [hrew, abs_neg] at this
  have hSK_L : ∀ lam ∈ S_K, ∀ i, 2 ^ K * (lam i).natAbs ≤ 2 * L_max i := fun lam hlam i => by
    let u := ((2 ^ K : ℤ) • lam) - z_K
    have hu_mem : u ∈ S₀ := hSK_diff lam hlam
    have heq : (2 ^ K : ℤ) * lam i = u i + z_K i := by dsimp only [u]; simp
    have hnat : 2 ^ K * (lam i).natAbs = ((2 ^ K : ℤ) * lam i).natAbs := by
      rw [Int.natAbs_mul, show ((2 ^ K : ℤ)).natAbs = 2 ^ K by exact_mod_cast Int.natAbs_natCast (2 ^ K)]
    rw [hnat, heq]
    exact le_trans (Int.natAbs_add_le _ _) (by have := hL_max_S₀ u hu_mem i; have := hzK_L i; omega)
  have hSK_E : ∀ lam ∈ S_K, ∀ j, |etaLat lam j| ≤ ((2 * E_max : ℕ) : ℤ) := fun lam hlam j => by
    let u := ((2 ^ K : ℤ) • lam) - z_K
    have hu_mem : u ∈ S₀ := hSK_diff lam hlam
    have hdecomp : (2 ^ K : ℤ) • lam = u + z_K := by dsimp only [u]; abel
    have h1 : (2 ^ K : ℤ) * etaLat lam j = etaLat u j + etaLat z_K j := by rw [← heta_smul, hdecomp, heta_add]
    have habs : |(2 ^ K : ℤ) * etaLat lam j| ≤ (2 * E_max : ℤ) := by
      rw [h1]; exact le_trans (abs_add_le _ _) (by have := hE_max_bd u hu_mem j; have := hzK_E j; omega)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 ^ K : ℤ))] at habs
    have h2K1 : (1 : ℤ) ≤ (2 ^ K : ℤ) := by exact_mod_cast Nat.one_le_pow K 2 (by norm_num)
    push_cast; nlinarith only [habs, h2K1, abs_nonneg (etaLat lam j)]
  have hSK_tilde : ∀ lam ∈ S_K, |(2 : ℝ) ^ K * tildeAlpha lam| ≤ 2 * ε_slab := fun lam hlam => by
    let u := ((2 ^ K : ℤ) • lam) - z_K
    have hu_mem : u ∈ S₀ := hSK_diff lam hlam
    have hdecomp : (2 ^ K : ℤ) • lam = u + z_K := by dsimp only [u]; abel
    have h1 : (2 : ℝ) ^ K * tildeAlpha lam = tildeAlpha u + tildeAlpha z_K := by
      have h2 := htilde_smul (2 ^ K : ℤ) lam; rw [hdecomp, htilde_add] at h2; simpa using h2.symm
    rw [h1]; exact le_trans (abs_add_le _ _) (by linarith only [hslab_tilde u hu_mem, hzK_tilde])
  have hSK_diff_err : ∀ lam ∈ S_K,
      |(2 : ℝ) ^ K * (tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ))| ≤ 2 * δ_err := fun lam hlam => by
    let u := ((2 ^ K : ℤ) • lam) - z_K
    have hu_mem : u ∈ S₀ := hSK_diff lam hlam
    have hdecomp : (2 ^ K : ℤ) • lam = u + z_K := by dsimp only [u]; abel
    have h1 : (2 : ℝ) ^ K * (tildeAlpha lam - ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ)) =
        (tildeAlpha u - ∑ i : Fin n, (u i : ℝ) * Real.log (q i : ℝ)) +
        (tildeAlpha z_K - ∑ i : Fin n, (z_K i : ℝ) * Real.log (q i : ℝ)) := by
      have ht : (2 : ℝ) ^ K * tildeAlpha lam = tildeAlpha u + tildeAlpha z_K := by
        have h2 := htilde_smul (2 ^ K : ℤ) lam; rw [hdecomp, htilde_add] at h2; simpa using h2.symm
      have ha : (2 : ℝ) ^ K * ∑ i : Fin n, (lam i : ℝ) * Real.log (q i : ℝ) =
          (∑ i : Fin n, (u i : ℝ) * Real.log (q i : ℝ)) + ∑ i : Fin n, (z_K i : ℝ) * Real.log (q i : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (2 ^ K : ℤ) * lam i = u i + z_K i := by have := congrFun hdecomp i; simpa using this
        have hir : (2 : ℝ) ^ K * (lam i : ℝ) = (u i : ℝ) + (z_K i : ℝ) := by exact_mod_cast hi
        calc (2 : ℝ) ^ K * ((lam i : ℝ) * Real.log (q i : ℝ))
            = ((2 : ℝ) ^ K * (lam i : ℝ)) * Real.log (q i : ℝ) := by ring
          _ = ((u i : ℝ) + (z_K i : ℝ)) * Real.log (q i : ℝ) := by rw [hir]
          _ = (u i : ℝ) * Real.log (q i : ℝ) + (z_K i : ℝ) * Real.log (q i : ℝ) := by ring
      linarith only [ht, ha]
    rw [h1]
    exact le_trans (abs_add_le _ _)
      (by linarith only [htilde_diff u R_int (hS_span u (hS₀_sub hu_mem)) (hS₀_Rint u hu_mem), hzK_diff])
  have hlogSK_le : Real.log (S_K.card : ℝ) ≤ Real.log (S₀.card : ℝ) :=
    Real.log_le_log (by exact_mod_cast hSK_pos) (by exact_mod_cast hSK_card)
  let T_K : ℕ := T₀ - K * (n + 3) * Δ
  have hTK_logE : (T_K : ℝ) * Real.log ((2 * E_max : ℕ) : ℝ) ≤ (T₀ : ℝ) * Real.log (2 * (E_max : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have hE1 : (1 : ℝ) ≤ (E_max : ℝ) := by exact_mod_cast hE_max_pos
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T₀ (K * (n + 3) * Δ))
      (Real.log_nonneg (by linarith only [hE1]))
  have hRfin_le_TK : R_final * Δ ≤ T_K := by
    have h1 : K * (n + 3) * Δ + R_final * Δ = R_tot * Δ := by dsimp only [R_tot]; ring
    dsimp only [T_K]; omega
  have hvan_final := archimedean_phase1_shift_iterate (T₀ := T_K) (E_max := 2 * E_max) (k := K)
    (by omega : 1 ≤ n) (by omega : 1 ≤ H₀) hΔ_ge1 hq2 hw_log hSK_L hcK_bd hSK_E
    hSK_pos hC_coef_pos (by omega) (fun lam _ => htilde_lin lam) hε_pos hδ_nn (Real.exp_pos (-B_tot))
    hSK_tilde hSK_diff_err hslab_ratio R_final hRfin_le_TK hδ_small1
    (by linarith only [hlogSK_le, hTK_logE, harch_const])
    harch_lin
    (by
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ n * (102 * (n : ℝ) * (H₀ : ℝ) * (Δ : ℝ)) := by positivity
      linarith only [hlogSK_le, hTK_logE, harch_err_H₁, hnn])
    hvan_K0
  have hTK_sub : T_K - R_final * Δ = T₁ := by
    dsimp only [T_K, T₁, R_tot]
    rw [Nat.sub_sub, ← add_mul]
  rw [hTK_sub] at hvan_final
  -- Step 8: Build nonzero shrunk Laurent polynomial `P_K` (`R_final_ball = U / √(r_star + 1)`) and collide!
  let P_K : LaurPoly n :=
    ∑ m ∈ S_K, AddMonoidAlgebra.single m
      ((c_K m : ℂ) * ∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K - 1 : ℕ) : ℤ)) * m i))
  have hPK_coeff : ∀ m : Fin n → ℤ, P_K.coeff m =
      if m ∈ S_K then (c_K m : ℂ) * ∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K - 1 : ℕ) : ℤ)) * m i) else 0 := fun m => by
    have hcsum : ∀ (V : Finset (Fin n → ℤ)) (h : (Fin n → ℤ) → LaurPoly n),
        (∑ u ∈ V, h u).coeff m = ∑ u ∈ V, (h u).coeff m := by
      intro V h; induction V using Finset.induction_on with
      | empty => simp
      | insert a t ha ihT => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihT]
    dsimp only [P_K]; rw [hcsum]; simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hm : m ∈ S_K
    · rw [Finset.sum_eq_single m (fun u _ hne => ite_eq_right_iff.mpr fun h => absurd h hne) (fun h => absurd hm h)]
      simp [hm]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
      exact Finset.sum_eq_zero fun u hu => ite_eq_right_iff.mpr fun (h : u = m) => absurd (h ▸ hu) hm
  have hPK_ne : P_K ≠ 0 := by
    rcases hcK_nz with ⟨m0, hm0, hcm0⟩
    intro h0
    have hc0 := congrArg (fun f : LaurPoly n => f.coeff m0) h0
    rw [hPK_coeff m0, ite_eq_left_iff.mpr (fun h => absurd hm0 h),
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
    have hprod_ne : (∏ i : Fin n, (q i : ℂ) ^ ((((2 ^ K - 1 : ℕ) : ℤ)) * m0 i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by have := hq2 i; omega))
    exact hcm0 (Int.cast_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right hprod_ne))
  -- Shrunk weighted radius: `R_final_ball := U / √(r_star + 1)`!
  let R_final_ball : ℝ := U / Real.sqrt ((r_star : ℝ) + 1)
  have hSK_ball_shrunk : ∀ m ∈ S_K, ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤ R_final_ball ^ 2 := fun m hm => by
    let u := ((2 ^ K : ℤ) • m) - z_K
    have hu_mem : u ∈ S₀ := hSK_diff m hm
    have hu_ball := hS_ball u (hS₀_sub hu_mem)
    have hz_ball : ∑ i : Fin n, ((w i : ℝ) * (z_K i : ℝ)) ^ 2 ≤ (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by
      rcases hzK with rfl | hneg
      · simp only [Pi.zero_apply, Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero]; positivity
      · have := hS_ball (-z_K) (hS₀_sub hneg)
        convert this using 1
        refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_sq]
    have hsum_2K : ((2 : ℝ) ^ K) ^ 2 * ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤
        (16 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin n, ((2 : ℝ) ^ K) ^ 2 * ((w i : ℝ) * (m i : ℝ)) ^ 2
          = ∑ i : Fin n, ((w i : ℝ) * (u i : ℝ) + (w i : ℝ) * (z_K i : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi : (2 ^ K : ℤ) * m i = u i + z_K i := by dsimp only [u]; simp
            have hir : (2 : ℝ) ^ K * (m i : ℝ) = (u i : ℝ) + (z_K i : ℝ) := by exact_mod_cast hi
            calc ((2 : ℝ) ^ K) ^ 2 * ((w i : ℝ) * (m i : ℝ)) ^ 2
                = ((w i : ℝ) * ((2 : ℝ) ^ K * (m i : ℝ))) ^ 2 := by ring
              _ = ((w i : ℝ) * ((u i : ℝ) + (z_K i : ℝ))) ^ 2 := by rw [hir]
              _ = ((w i : ℝ) * (u i : ℝ) + (w i : ℝ) * (z_K i : ℝ)) ^ 2 := by ring
        _ ≤ ∑ i : Fin n, (2 * ((w i : ℝ) * (u i : ℝ)) ^ 2 + 2 * ((w i : ℝ) * (z_K i : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            nlinarith only [sq_nonneg ((w i : ℝ) * (u i : ℝ) - (w i : ℝ) * (z_K i : ℝ))]
        _ = 2 * (∑ i : Fin n, ((w i : ℝ) * (u i : ℝ)) ^ 2) + 2 * (∑ i : Fin n, ((w i : ℝ) * (z_K i : ℝ)) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 + 2 * (8 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by
            linarith only [hu_ball, hz_ball]
        _ = (16 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 := by ring
    have h2K_r : 16 * ((r_star : ℝ) + 1) ≤ (2 : ℝ) ^ K := by exact_mod_cast h2K_ge
    have h2K_sq : (16 * ((r_star : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ K) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2K_r 2
    have hmul : (16 * ((r_star : ℝ) + 1)) ^ 2 * ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤
        (16 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right h2K_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hsum_2K
    have hRHS_eq : (16 * Real.sqrt ((r_star : ℝ) + 1) * U) ^ 2 =
        (16 * ((r_star : ℝ) + 1)) ^ 2 * R_final_ball ^ 2 := by
      dsimp only [R_final_ball]
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      have hr1_ne : ((r_star : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hr1_ne]
    rw [hRHS_eq] at hmul
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hPK_supp : ∀ m ∈ P_K.coeff.support,
      (∃ c : Fin r_star → ℤ, m = c ᵥ* A_star) ∧
      ∑ i : Fin n, ((w i : ℝ) * (m i : ℝ)) ^ 2 ≤ R_final_ball ^ 2 := fun m hm => by
    have hm_SK : m ∈ S_K := by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hm) (by rw [hPK_coeff, ite_eq_right_iff.mpr (fun h => absurd h hnot)])
    exact ⟨hSK_span m hm_SK, hSK_ball_shrunk m hm_SK⟩
  have hvan_laur := laurListDeriv_vanish_of_PhiLatShift_zero hq2
    (fun v hv => by
      obtain ⟨α_v, hα_v⟩ := hcomplex_decomp v hv
      exact ⟨α_v, fun m hm => hα_v m (hSK_span m hm)⟩)
    hvan_final
  exact c_exp_arch_torus_contradiction hn hr2 hrn hdn hdr hH₀_ge16 hRtot_ge_n hRΔ_le
    hLn_ge1 hW_ge4 hn_le_W hU_ge4 hα_ge hα_le hH₀_ge hT₀_ge hK_slab_le hU_le_5 h2R_ge
    hq2 hq_cop hw hsub.2.2.1 hb_ne hmin hPK_ne hPK_supp hvan_laur

/-- **주 정리 45.9 (`c_exp_archimedean_n_log_baker` — 무-$n^n$ 전역 아르키메데스 $n$-로그 Baker 정리)**:
임의의 $n \ge 1$개의 서로 다른 소수 $q_0, \dots, q_{n-1}$과 비영 정수 벡터 $b \in \mathbb{Z}^n \setminus \{0\}$
($B := \max(1, \max_i |b_i|)$, $\Omega := \prod_i \log q_i$, $W := \log(\Omega B + 2) + n + 2$)에 대해:
$$\exp\!\left(-2^{450 n + 130} \cdot (\log(n + 2))^{4 n} \cdot \Omega \cdot W^3\right)
  \le \left|\sum_{i : \operatorname{Fin} n} (b_i : \mathbb{R}) \log(q_i : \mathbb{R})\right|.$$
($n^n$ 인자 완전 제거!) -/
theorem c_exp_archimedean_n_log_baker {n : ℕ} (hn : 1 ≤ n)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (hinj : Function.Injective q)
    {b : Fin n → ℤ} (hb_ne : b ≠ 0) :
    let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
    let B : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (b i).natAbs)
    let W : ℝ := Real.log (Ω * (B : ℝ) + 2) + (n : ℝ) + 2
    Real.exp (-((2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) *
        Ω * W ^ 3)) ≤ |∑ i : Fin n, (b i : ℝ) * Real.log (q i : ℝ)| := by
  classical
  intro Ω B W
  have hq2 : ∀ i, 2 ≤ q i := fun i => (hprime i).two_le
  have hq_cop : ∀ i j, i ≠ j → (q i).Coprime (q j) := fun i j hij =>
    (Nat.coprime_primes (hprime i) (hprime j)).mpr fun heq => hij (hinj heq)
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
    have hc0_ne : c_int 0 ≠ 0 := fun h0 => hb_ne (by rw [h0, zero_smul] at hb_eq; exact hb_eq)
    have hA0_ne : A_star 0 ≠ 0 := fun h0 => hb_ne (by rw [h0, smul_zero] at hb_eq; exact hb_eq)
    have hrank1 := rank_one_archimedean_bound hn hq2 hq_cop hw_log hA0_ne hc0_ne hb_eq
    rw [← hC_eq] at hrank1
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hexp05 : Real.exp (0.5 : ℝ) ≤ 2 := by
        have hsq : Real.exp (0.5 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (0.5 : ℝ)]
      have := Real.log_le_log (Real.exp_pos 0.5) hexp05; rw [Real.log_exp] at this; linarith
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
    have hsqrtC_le : Real.sqrt (C_star : ℝ) ≤ (2 : ℝ) ^ (3 * n) * Ω := by
      have h1 : Real.sqrt (C_star : ℝ) ≤ ∏ i : Fin n, (w i : ℝ) := by
        have hsq : (C_star : ℝ) ≤ (∏ i : Fin n, (w i : ℝ)) ^ 2 := by exact_mod_cast hC_le
        calc Real.sqrt (C_star : ℝ) ≤ Real.sqrt ((∏ i : Fin n, (w i : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = ∏ i : Fin n, (w i : ℝ) := Real.sqrt_sq (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      have h2 : ∏ i : Fin n, (w i : ℝ) ≤ (4 : ℝ) ^ n * Ω := prod_intWeight_le_ge2 hq2
      have h48 : (4 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 * n) := by
        rw [show (2 : ℝ) ^ (3 * n) = (8 : ℝ) ^ n by rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
      exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right h48 hΩ_pos.le))
    have hW_ge3 : 3 ≤ W := by
      dsimp only [W]
      have h0 : 0 ≤ Ω * (B : ℝ) := by positivity
      have h1 : 0 ≤ Real.log (Ω * (B : ℝ) + 2) := Real.log_nonneg (by linarith only [h0])
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [h1, hn1]
    have hLn_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by linarith only [hn1, Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
    have hexp_le : Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) + Real.log 2 ≤
        (2 : ℝ) ^ (450 * n + 130) * (Real.log ((n : ℝ) + 2)) ^ (4 * n) * Ω * W ^ 3 := by
      have hsqrtn : Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ n := by
        have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
          rw [Real.sqrt_le_left (Nat.cast_nonneg n)]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [hn1]
        exact le_trans h1 (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
      have hlog2_le : Real.log 2 ≤ (2 : ℝ) ^ n * Ω := by
        have hlog2_1 : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
        linarith only [hlog2_1, h2nΩ_ge1]
      have hLn1 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) := one_le_pow₀ hLn_ge1
      have hW3 : (1 : ℝ) ≤ W ^ 3 := one_le_pow₀ (by linarith only [hW_ge3])
      have hA : Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) ≤ (2 : ℝ) ^ (4 * n) * Ω := by
        have h1 := mul_le_mul hsqrtn hsqrtC_le (Real.sqrt_nonneg _) (by positivity)
        have h2 : (2 : ℝ) ^ n * ((2 : ℝ) ^ (3 * n) * Ω) = (2 : ℝ) ^ (4 * n) * Ω := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega
        linarith only [h1, h2]
      have h2sum : (2 : ℝ) ^ (4 * n) + (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (450 * n + 130) := by
        have ha : (2 : ℝ) ^ (4 * n) ≤ (2 : ℝ) ^ (450 * n + 129) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hb : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (450 * n + 129) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hc : 2 * (2 : ℝ) ^ (450 * n + 129) = (2 : ℝ) ^ (450 * n + 130) := by rw [pow_succ]; ring
        linarith only [ha, hb, hc]
      have hstep1 : Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) + Real.log 2 ≤ (2 : ℝ) ^ (450 * n + 130) * Ω := by
        have := mul_le_mul_of_nonneg_right h2sum hΩ_pos.le; linarith only [hA, hlog2_le, this]
      have hstep2 : (1 : ℝ) ≤ (Real.log ((n : ℝ) + 2)) ^ (4 * n) * W ^ 3 := by nlinarith only [hLn1, hW3]
      have hstep3 := mul_le_mul_of_nonneg_left hstep2 (by positivity : 0 ≤ (2 : ℝ) ^ (450 * n + 130) * Ω)
      linarith only [hstep1, hstep3]
    have hhalf_eq : (1 : ℝ) / 2 * Real.exp (-(Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ))) =
        Real.exp (-(Real.sqrt (n : ℝ) * Real.sqrt (C_star : ℝ) + Real.log 2)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num), inv_eq_one_div, mul_comm]
    rw [hhalf_eq] at hrank1
    exact le_trans (Real.exp_le_exp.mpr (by linarith only [hexp_le])) hrank1
  · have hr2 : 2 ≤ r_star := by have := hsub.1; omega
    have hn2 : 2 ≤ n := by have := hsub.2.1; omega
    exact c_exp_arch_baker_rank_ge2 hn2 hr2 hsub.2.1 hB1 hprime hinj hb_ne hb_B
      A_star C_star hsub hC_eq hC1 hC_le hmin

end CExpArchimedeanNLogBaker

end AbcResearch
