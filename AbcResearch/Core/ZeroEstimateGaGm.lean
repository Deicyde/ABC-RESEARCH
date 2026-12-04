import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# 모듈 18: 초등 `𝔾_a × 𝔾_m` 영점 추정 정리 (`ZeroEstimateGaGm.lean`)

정면 경로 A(전역 가변코어 상계, Baker–Bugeaud–Laurent–Schneider 노선)의 핵심 대수 엔진.
대수기하학이나 힐베르트-사무엘 다항식 없이, 오직 `ℚ[X][Y]`의 종결식(`Polynomial.resultant`)과
유리함수체 `RatFunc ℚ` 위의 일변수 인수분해만으로 **`𝔾_a × 𝔾_m` 격자 영점 추정 정리** 및
**비영 정방 보간 행렬식(`det ≠ 0`) 존재 정리**를 100% 자체 완결로 증명한다.

## 주요 정리 (모두 `sorry` 없이 증명)
1. `resultant_natDegree_le` :
   `f, g : ℚ[X][Y]`의 모든 `Y`-계수가 `X`-차수 `≤ D`이면
   `(f.resultant g m n).natDegree ≤ (m + n) * D`.
2. `ratFunc_shift_eq_smul_imp_eq_one` :
   비영 유리함수 `q ∈ RatFunc ℚ`가 `q(X + a) = λ * q(X)` (`a, λ ∈ ℚ`)를 만족하면 `λ = 1`!
3. `ga_gm_zero_estimate` :
   `1 < α₁`, `0 < α₂`, 서로소 `b₁, b₂ ≥ 1`, `K, L ≥ 1`, `R, S ≥ 1`이
   `(R ≤ b₁ ∨ S ≤ b₂)`, `L^2 < R`, `2 * K * L < (R - L^2) * S`를 만족하면,
   차수 `deg_X P < K`, `deg_Y P < L`인 어떤 비영 다항식 `P ∈ ℚ[X][Y]`도
   격자 `{(r * b₂ + s * b₁, α₁^r * α₂^s) | r < R, s < S}` 전부에서 동시에 0이 될 수 없다!
4. `exists_nonzero_det_submatrix_ga_gm` :
   위 조건 아래에서 `K * L`개의 격자점 `pts : Fin K × Fin L → Fin R × Fin S`가 존재하여
   정방 보간 행렬 `M_{(k, l), j} = ((pts j).1 * b₂ + (pts j).2 * b₁)^k * α₁^(l * (pts j).1) * α₂^(l * (pts j).2)`
   의 행렬식이 **반드시 0이 아니다 (`M.det ≠ 0`)**!
-/

open Polynomial Finset

namespace AbcResearch

/-! ## 1. `ℚ[X]` 평행이동 자기동형사상 및 유리함수체 리프트 -/

/-- `ℚ[X]`의 평행이동 환 준동형사상 `X ↦ X + C a`. -/
noncomputable def polyShift (a : ℚ) : ℚ[X] →+* ℚ[X] :=
  Polynomial.aeval (Polynomial.X + Polynomial.C a) |>.toRingHom

lemma polyShift_apply (a : ℚ) (p : ℚ[X]) :
    polyShift a p = p.comp (Polynomial.X + Polynomial.C a) := by
  unfold polyShift
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def, Polynomial.comp_eq_aeval]
  rfl

lemma polyShift_C (a c : ℚ) : polyShift a (Polynomial.C c) = Polynomial.C c := by
  rw [polyShift_apply, Polynomial.C_comp]

lemma polyShift_X (a : ℚ) : polyShift a Polynomial.X = Polynomial.X + Polynomial.C a := by
  rw [polyShift_apply, Polynomial.X_comp]

lemma polyShift_eval (a x : ℚ) (p : ℚ[X]) :
    (polyShift a p).eval x = p.eval (x + a) := by
  rw [polyShift_apply, Polynomial.eval_comp]
  simp

lemma polyShift_comp (a b : ℚ) (p : ℚ[X]) :
    polyShift a (polyShift b p) = polyShift (a + b) p := by
  rw [polyShift_apply, polyShift_apply, polyShift_apply, Polynomial.comp_assoc]
  congr 1
  simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc]

lemma polyShift_zero (p : ℚ[X]) : polyShift 0 p = p := by
  rw [polyShift_apply]
  simp

lemma polyShift_injective (a : ℚ) : Function.Injective (polyShift a) := by
  intro p q h
  have h1 := congrArg (polyShift (-a)) h
  rw [polyShift_comp, polyShift_comp, neg_add_cancel, polyShift_zero, polyShift_zero] at h1
  exact h1

lemma polyShift_natDegree (a : ℚ) (p : ℚ[X]) : (polyShift a p).natDegree = p.natDegree := by
  rw [polyShift_apply]
  have h1 : (Polynomial.X + Polynomial.C a : ℚ[X]).natDegree = 1 := by
    simpa [add_comm] using Polynomial.natDegree_X_add_C a
  rw [Polynomial.natDegree_comp, h1, mul_one]

lemma polyShift_leadingCoeff (a : ℚ) (p : ℚ[X]) :
    (polyShift a p).leadingCoeff = p.leadingCoeff := by
  rw [polyShift_apply]
  have hmon : (Polynomial.X + Polynomial.C a : ℚ[X]).Monic := Polynomial.monic_X_add_C a
  have hdeg : (Polynomial.X + Polynomial.C a : ℚ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C a
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Polynomial.leadingCoeff_comp (by rw [hdeg]; norm_num), hmon.leadingCoeff, one_pow, mul_one]

/-- `RatFunc ℚ` 위의 평행이동 체 자기동형사상 `X ↦ X + a`. -/
noncomputable def ratFuncShift (a : ℚ) : RatFunc ℚ →+* RatFunc ℚ :=
  IsFractionRing.lift (g := (algebraMap ℚ[X] (RatFunc ℚ)).comp (polyShift a))
    ((RatFunc.algebraMap_injective ℚ).comp (polyShift_injective a))

lemma ratFuncShift_algebraMap (a : ℚ) (p : ℚ[X]) :
    ratFuncShift a (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap ℚ[X] (RatFunc ℚ) (polyShift a p) := by
  unfold ratFuncShift
  exact IsFractionRing.lift_algebraMap _ p

lemma ratFuncShift_comp (a b : ℚ) (q : RatFunc ℚ) :
    ratFuncShift a (ratFuncShift b q) = ratFuncShift (a + b) q := by
  rw [← RatFunc.num_div_denom q]
  simp only [map_div₀, ratFuncShift_algebraMap, polyShift_comp]

lemma ratFuncShift_zero (q : RatFunc ℚ) : ratFuncShift 0 q = q := by
  rw [← RatFunc.num_div_denom q]
  simp only [map_div₀, ratFuncShift_algebraMap, polyShift_zero]

/-- **정리 18.1 (유리함수 평행이동 고유값 강성)**:
비영 유리함수 `q ∈ RatFunc ℚ`가 `q(X + a) = λ * q(X)` (`a, λ ∈ ℚ`)를 만족하면 반드시 `λ = 1`! -/
theorem ratFunc_shift_eq_smul_imp_eq_one {a lam : ℚ} {q : RatFunc ℚ} (hq : q ≠ 0)
    (heq : ratFuncShift a q = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C lam) * q) :
    lam = 1 := by
  set A := RatFunc.num q
  set B := RatFunc.denom q
  have hB : B ≠ 0 := RatFunc.denom_ne_zero q
  have hA : A ≠ 0 := by
    intro h0
    apply hq
    rw [← RatFunc.num_div_denom q]
    change algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) B = 0
    rw [h0, map_zero, zero_div]
  have hBs : polyShift a B ≠ 0 := fun h => hB (polyShift_injective a (by rwa [map_zero]))
  have hq_eq : q = algebraMap ℚ[X] (RatFunc ℚ) A / algebraMap ℚ[X] (RatFunc ℚ) B :=
    (RatFunc.num_div_denom q).symm
  rw [hq_eq, map_div₀, ratFuncShift_algebraMap, ratFuncShift_algebraMap] at heq
  have hB_ne : algebraMap ℚ[X] (RatFunc ℚ) B ≠ 0 :=
    fun h => hB (RatFunc.algebraMap_injective ℚ (by rwa [map_zero]))
  have hBs_ne : algebraMap ℚ[X] (RatFunc ℚ) (polyShift a B) ≠ 0 :=
    fun h => hBs (RatFunc.algebraMap_injective ℚ (by rwa [map_zero]))
  have hmul : algebraMap ℚ[X] (RatFunc ℚ) (polyShift a A * B) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C lam * (A * polyShift a B)) := by
    simp only [map_mul]
    have h1 := (div_eq_iff hBs_ne).mp heq
    have h2 := congrArg (· * algebraMap ℚ[X] (RatFunc ℚ) B) h1
    field_simp [hB_ne] at h2
    rw [h2]; ring
  have hpoly : polyShift a A * B = Polynomial.C lam * (A * polyShift a B) :=
    RatFunc.algebraMap_injective ℚ hmul
  have hlc := congrArg Polynomial.leadingCoeff hpoly
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, polyShift_leadingCoeff, polyShift_leadingCoeff] at hlc
  have hAB_ne : A.leadingCoeff * B.leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hA) (Polynomial.leadingCoeff_ne_zero.mpr hB)
  have h1 : 1 * (A.leadingCoeff * B.leadingCoeff) = lam * (A.leadingCoeff * B.leadingCoeff) := by
    linarith
  exact (mul_right_cancel₀ hAB_ne h1).symm

/-! ## 2. 종결식 `X`-차수 상계 (`resultant_natDegree_le`) -/

private lemma natDegree_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℚ[X]) (D : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : ι, M (σ i) i).natDegree ≤
      (∏ i : ι, M (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
    ∑ i : ι, (M (σ i) i).natDegree ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => hM (σ i) i
    _ = Fintype.card ι * D := by simp

/-- **정리 18.2 (종결식의 `X`-차수 상계)**:
`f, g : ℚ[X][Y]`의 모든 계수가 `X`-차수 `≤ D`이면 `(f.resultant g m n).natDegree ≤ (m + n) * D`. -/
theorem resultant_natDegree_le (f g : (ℚ[X])[X]) (m n D : ℕ)
    (hf : ∀ j, (f.coeff j).natDegree ≤ D) (hg : ∀ j, (g.coeff j).natDegree ≤ D) :
    (f.resultant g m n).natDegree ≤ (m + n) * D := by
  unfold Polynomial.resultant
  have h := natDegree_det_le (f.sylvester g m n) D fun i j => by
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · simp
    | right j₂ =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · simp
  simpa [Fintype.card_fin] using h

/-! ## 3. `(ℚ[X])[Y]`와 `(RatFunc ℚ)[Y]` 위의 `𝔾_a × 𝔾_m` 이동 작용 -/

/-- `(ℚ[X])[Y]` 위의 이동 환 준동형사상: `X ↦ X + a`, `Y ↦ lam * Y`. -/
noncomputable def bivariateShift (a lam : ℚ) : (ℚ[X])[X] →+* (ℚ[X])[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (polyShift a)) (Polynomial.C (Polynomial.C lam) * Polynomial.X)

lemma bivariateShift_coeff (a lam : ℚ) (P : (ℚ[X])[X]) (j : ℕ) :
    (bivariateShift a lam P).coeff j = Polynomial.C (lam ^ j) * polyShift a (P.coeff j) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, map_add, mul_add, ihp, ihq]
  | monomial n c =>
    unfold bivariateShift
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp only [RingHom.coe_comp, Function.comp_apply, mul_pow, ← map_pow]
    have hrew : Polynomial.C (polyShift a c) * (Polynomial.C (Polynomial.C (lam ^ n)) * Polynomial.X ^ n) =
        Polynomial.C (Polynomial.C (lam ^ n) * polyShift a c) * Polynomial.X ^ n := by
      rw [Polynomial.C_mul]; ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]

lemma bivariateShift_natDegree {a lam : ℚ} (hlam : lam ≠ 0) (P : (ℚ[X])[X]) :
    (bivariateShift a lam P).natDegree = P.natDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [bivariateShift_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero, mul_zero]
  · rcases eq_or_ne P 0 with rfl | hP
    · simp
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [bivariateShift_coeff]
      have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
      have h1 : polyShift a (P.coeff P.natDegree) ≠ 0 :=
        fun h => hlc (polyShift_injective a (by rwa [map_zero]))
      have h2 : Polynomial.C (lam ^ P.natDegree) ≠ (0 : ℚ[X]) :=
        Polynomial.C_ne_zero.mpr (pow_ne_zero _ hlam)
      exact mul_ne_zero h2 h1

/-- 이변수 다항식 `P ∈ (ℚ[X])[Y]`의 점 `(x, y) ∈ ℚ × ℚ`에서의 평가. -/
noncomputable def evalBivar (x y : ℚ) (P : (ℚ[X])[X]) : ℚ :=
  Polynomial.eval₂ (Polynomial.evalRingHom x) y P

lemma evalBivar_bivariateShift (a lam x y : ℚ) (P : (ℚ[X])[X]) :
    evalBivar x y (bivariateShift a lam P) = evalBivar (x + a) (lam * y) P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [evalBivar, map_add, Polynomial.eval₂_add] at ihp ihq ⊢
    linarith
  | monomial n c =>
    unfold evalBivar bivariateShift
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_monomial,
      Polynomial.coe_evalRingHom, polyShift_eval, Polynomial.eval_C]

/-- `(RatFunc ℚ)[Y]` 위의 이동 환 자기동형사상: 계수에 `ratFuncShift a`, `Y ↦ lam * Y`. -/
noncomputable def rfPolyShift (a lam : ℚ) : (RatFunc ℚ)[X] →+* (RatFunc ℚ)[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (ratFuncShift a))
    (Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C lam)) * Polynomial.X)

lemma rfPolyShift_coeff (a lam : ℚ) (F : (RatFunc ℚ)[X]) (j : ℕ) :
    (rfPolyShift a lam F).coeff j =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (lam ^ j)) * ratFuncShift a (F.coeff j) := by
  induction F using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, map_add, mul_add, ihp, ihq]
  | monomial n c =>
    unfold rfPolyShift
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp only [RingHom.coe_comp, Function.comp_apply, mul_pow, ← map_pow]
    have hrew : Polynomial.C (ratFuncShift a c) *
          (Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (lam ^ n))) * Polynomial.X ^ n) =
        Polynomial.C (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (lam ^ n)) * ratFuncShift a c) *
          Polynomial.X ^ n := by
      rw [Polynomial.C_mul]; ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : j = n
    · subst h; simp
    · simp [h, Ne.symm h]

lemma rfPolyShift_comp (a₁ a₂ lam₁ lam₂ : ℚ) (F : (RatFunc ℚ)[X]) :
    rfPolyShift a₁ lam₁ (rfPolyShift a₂ lam₂ F) = rfPolyShift (a₁ + a₂) (lam₁ * lam₂) F := by
  ext j
  rw [rfPolyShift_coeff, rfPolyShift_coeff, rfPolyShift_coeff]
  rw [map_mul, ratFuncShift_algebraMap, polyShift_C, ratFuncShift_comp, mul_pow, map_mul, map_mul]
  ring

lemma rfPolyShift_zero_one (F : (RatFunc ℚ)[X]) : rfPolyShift 0 1 F = F := by
  ext j
  rw [rfPolyShift_coeff, one_pow, map_one, map_one, one_mul, ratFuncShift_zero]

lemma rfPolyShift_map_bivariateShift (a lam : ℚ) (P : (ℚ[X])[X]) :
    rfPolyShift a lam (P.map (algebraMap ℚ[X] (RatFunc ℚ))) =
      (bivariateShift a lam P).map (algebraMap ℚ[X] (RatFunc ℚ)) := by
  ext j
  rw [rfPolyShift_coeff, Polynomial.coeff_map, Polynomial.coeff_map, bivariateShift_coeff,
      map_mul, ratFuncShift_algebraMap]

lemma rfPolyShift_natDegree {a lam : ℚ} (hlam : lam ≠ 0) (F : (RatFunc ℚ)[X]) :
    (rfPolyShift a lam F).natDegree = F.natDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [rfPolyShift_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero, mul_zero]
  · rcases eq_or_ne F 0 with rfl | hF
    · simp
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [rfPolyShift_coeff]
      have hlc : F.coeff F.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
      have h1 : ratFuncShift a (F.coeff F.natDegree) ≠ 0 := by
        intro h
        have h' := congrArg (ratFuncShift (-a)) h
        rw [ratFuncShift_comp, neg_add_cancel, ratFuncShift_zero, map_zero] at h'
        exact hlc h'
      have h2 : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (lam ^ F.natDegree)) ≠ 0 := by
        intro h
        have h' := RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm)
        exact (pow_ne_zero _ hlam) (Polynomial.C_eq_zero.mp h')
      exact mul_ne_zero h2 h1

/-- `rfPolyShift a lam` (`lam ≠ 0`)는 환 자기동형사상이므로 기약성을 보존한다! -/
lemma rfPolyShift_irreducible {a lam : ℚ} (hlam : lam ≠ 0) {F : (RatFunc ℚ)[X]}
    (hF : Irreducible F) : Irreducible (rfPolyShift a lam F) := by
  let e : (RatFunc ℚ)[X] ≃+* (RatFunc ℚ)[X] :=
    { toFun := rfPolyShift a lam
      invFun := rfPolyShift (-a) lam⁻¹
      left_inv := fun p => by
        rw [rfPolyShift_comp, neg_add_cancel, inv_mul_cancel₀ hlam, rfPolyShift_zero_one]
      right_inv := fun p => by
        rw [rfPolyShift_comp, add_neg_cancel, mul_inv_cancel₀ hlam, rfPolyShift_zero_one]
      map_mul' := map_mul _
      map_add' := map_add _ }
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF

/-! ## 4. `𝔾_a × 𝔾_m` 영점 추정 정리 (`ga_gm_zero_estimate`) -/

/-- 격자점 `(r, s) ↦ r * b₂ + s * b₁` 의 단사성 (`R ≤ b₁ ∨ S ≤ b₂`일 때). -/
lemma grid_x_injective {b₁ b₂ R S : ℕ} (hcop : b₁.Coprime b₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hRS : R ≤ b₁ ∨ S ≤ b₂) :
    ∀ r₁ < R, ∀ s₁ < S, ∀ r₂ < R, ∀ s₂ < S,
      r₁ * b₂ + s₁ * b₁ = r₂ * b₂ + s₂ * b₁ → r₁ = r₂ ∧ s₁ = s₂ := by
  intro r₁ hr₁ s₁ hs₁ r₂ hr₂ s₂ hs₂ heq
  have hZ : ((r₁ : ℤ) - (r₂ : ℤ)) * (b₂ : ℤ) = ((s₂ : ℤ) - (s₁ : ℤ)) * (b₁ : ℤ) := by
    have h : (r₁ : ℤ) * (b₂ : ℤ) + (s₁ : ℤ) * (b₁ : ℤ) =
        (r₂ : ℤ) * (b₂ : ℤ) + (s₂ : ℤ) * (b₁ : ℤ) := by exact_mod_cast heq
    linarith
  have hcopZ : IsCoprime (b₁ : ℤ) (b₂ : ℤ) := hcop.isCoprime
  have hb₁_dvd : (b₁ : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := by
    have hmul : (b₁ : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * (b₂ : ℤ) :=
      ⟨(s₂ : ℤ) - (s₁ : ℤ), by linarith⟩
    exact hcopZ.dvd_of_dvd_mul_right hmul
  have hb₂_dvd : (b₂ : ℤ) ∣ (s₂ : ℤ) - (s₁ : ℤ) := by
    have hmul : (b₂ : ℤ) ∣ ((s₂ : ℤ) - (s₁ : ℤ)) * (b₁ : ℤ) :=
      ⟨(r₁ : ℤ) - (r₂ : ℤ), by linarith⟩
    exact hcopZ.symm.dvd_of_dvd_mul_right hmul
  rcases hRS with hRb | hSb
  · have hr_eq : r₁ = r₂ := by
      rcases hb₁_dvd with ⟨k, hk⟩
      have hlt : |(r₁ : ℤ) - (r₂ : ℤ)| < (b₁ : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hb₁ : (0 : ℤ) < b₁)] at hlt
      have hk0 : k = 0 := by nlinarith [abs_nonneg k]
      rw [hk0, mul_zero] at hk
      omega
    subst hr_eq
    have hs_eq : s₁ = s₂ := by nlinarith
    exact ⟨rfl, hs_eq⟩
  · have hs_eq : s₁ = s₂ := by
      rcases hb₂_dvd with ⟨k, hk⟩
      have hlt : |(s₂ : ℤ) - (s₁ : ℤ)| < (b₂ : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      rw [hk, abs_mul, abs_of_pos (by exact_mod_cast hb₂ : (0 : ℤ) < b₂)] at hlt
      have hk0 : k = 0 := by nlinarith [abs_nonneg k]
      rw [hk0, mul_zero] at hk
      omega
    subst hs_eq
    have hr_eq : r₁ = r₂ := by nlinarith
    exact ⟨hr_eq, rfl⟩

/-- 다항식 `P ≠ 0`에서 `Y`의 최대 거듭제곱을 벗겨 `P = Y^m * P₁` (`P₁.coeff 0 ≠ 0`) 로 분해. -/
private lemma strip_Y_pow (P : (ℚ[X])[X]) (hP : P ≠ 0) :
    ∃ (m : ℕ) (P₁ : (ℚ[X])[X]),
      P = Polynomial.X ^ m * P₁ ∧ P₁ ≠ 0 ∧ P₁.coeff 0 ≠ 0 ∧
      P₁.natDegree ≤ P.natDegree ∧ ∀ j, (P₁.coeff j).natDegree ≤ (P.coeff (j + m)).natDegree := by
  induction hn : P.natDegree generalizing P with
  | zero =>
    refine ⟨0, P, by simp, hP, ?_, by omega, fun j => by simp⟩
    intro h0
    apply hP
    apply Polynomial.ext
    intro j
    rcases j with _ | j
    · simpa using h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  | succ d ih =>
    by_cases h0 : P.coeff 0 = 0
    · -- X ∣ P: P = X * Q
      have hdvd : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr h0
      rcases hdvd with ⟨Q, hQ⟩
      have hQ_ne : Q ≠ 0 := fun h => hP (by rw [hQ, h, mul_zero])
      have hdegQ : Q.natDegree = d := by
        have h1 : P.natDegree = (Polynomial.X * Q).natDegree := congrArg Polynomial.natDegree hQ
        rw [Polynomial.natDegree_X_mul hQ_ne] at h1
        omega
      rcases ih Q hQ_ne hdegQ with ⟨m, P₁, hQP₁, hP₁_ne, hP₁_c0, hP₁_deg, hP₁_cdeg⟩
      refine ⟨m + 1, P₁, ?_, hP₁_ne, hP₁_c0, by omega, ?_⟩
      · rw [hQ, hQP₁, pow_succ']; ring
      · intro j
        have hcq : Q.coeff (j + m) = P.coeff (j + (m + 1)) := by
          rw [hQ, show j + (m + 1) = (j + m) + 1 by omega, Polynomial.coeff_X_mul]
        rw [← hcq]
        exact hP₁_cdeg j
    · exact ⟨0, P, by simp, hP, h0, by omega, fun j => by simp⟩

private lemma irreducible_natDegree_pos {K : Type*} [Field K] {g : K[X]} (hg : Irreducible g) :
    0 < g.natDegree := by
  by_contra h0
  have hd : g.natDegree = 0 := by omega
  have hC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : g.coeff 0 ≠ 0 := fun h => hg.ne_zero (by rw [hC, h, map_zero])
  exact hg.not_isUnit (hC ▸ Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))

/-- 비영 다항식 `F : K[X]` (체 `K` 위)의 정규 기약인수 집합 크기는 `F.natDegree` 이하이다. -/
private lemma card_normalized_irreducible_factors_le {K : Type*} [Field K]
    (F : K[X]) (hF : F ≠ 0) :
    ∃ S : Finset K[X], S.card ≤ F.natDegree ∧
      ∀ g : K[X], Irreducible g → g ∣ F → ∃ q ∈ S, Associated g q := by
  classical
  set nf := UniqueFactorizationMonoid.normalizedFactors F
  set S : Finset K[X] := nf.toFinset
  refine ⟨S, ?_, ?_⟩
  · have h1 : S.card ≤ nf.card := Multiset.toFinset_card_le nf
    have hprod_assoc : Associated nf.prod F :=
      UniqueFactorizationMonoid.prod_normalizedFactors hF
    have hdeg_eq : nf.prod.natDegree = F.natDegree := by
      rcases hprod_assoc with ⟨u, hu⟩
      rw [← hu]
      have hu_ne : (u : K[X]) ≠ 0 := u.ne_zero
      have hp_ne : nf.prod ≠ 0 := fun h => hF (by rw [← hu, h, zero_mul])
      rw [Polynomial.natDegree_mul hp_ne hu_ne, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    have hdeg_prod : nf.card ≤ nf.prod.natDegree := by
      have hgen : ∀ m : Multiset K[X], (∀ q ∈ m, Irreducible q) → m.card ≤ m.prod.natDegree := by
        intro m hm
        induction m using Multiset.induction_on with
        | empty => simp
        | @cons a t ih =>
          rw [Multiset.card_cons, Multiset.prod_cons]
          have ha : Irreducible a := hm a (Multiset.mem_cons_self a t)
          have ht : ∀ q ∈ t, Irreducible q := fun q hq => hm q (Multiset.mem_cons_of_mem hq)
          have ha_deg : 1 ≤ a.natDegree := irreducible_natDegree_pos ha
          have ht_ne : t.prod ≠ 0 := by
            intro h0
            rw [Multiset.prod_eq_zero_iff] at h0
            exact (ht 0 h0).ne_zero rfl
          rw [Polynomial.natDegree_mul ha.ne_zero ht_ne]
          have := ih ht
          omega
      exact hgen nf fun q hq => UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
    omega
  · intro g hg_irr hg_dvd
    rcases UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hF hg_irr hg_dvd with
      ⟨q, hq_mem, hq_assoc⟩
    exact ⟨q, Multiset.mem_toFinset.mpr hq_mem, hq_assoc⟩

/-- **정리 18.3 (초등 `𝔾_a × 𝔾_m` 영점 추정 정리)**:
`1 < α₁`, `0 < α₂`, 서로소 `b₁, b₂ ≥ 1`, `K, L ≥ 1`, `R, S ≥ 1`이
  `(R ≤ b₁ ∨ S ≤ b₂)`, `L^2 < R`, `2 * K * L < (R - L^2) * S`
를 만족할 때, `deg_X P < K`이고 `deg_Y P < L`인 어떤 비영 다항식 `P ∈ (ℚ[X])[Y]`도
격자 `{(r * b₂ + s * b₁, α₁^r * α₂^s) | r < R, s < S}` 전부에서 0이 될 수 없다! -/
theorem ga_gm_zero_estimate
    {α₁ α₂ : ℚ} (hα₁ : 1 < α₁) (hα₂ : 0 < α₂)
    {b₁ b₂ K L R S : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcop : b₁.Coprime b₂)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hRS : R ≤ b₁ ∨ S ≤ b₂)
    (hR_gt : L ^ 2 < R) (hgrid : 2 * K * L < (R - L ^ 2) * S)
    {P : (ℚ[X])[X]} (hP : P ≠ 0)
    (hdegX : ∀ j, (P.coeff j).natDegree < K)
    (hdegY : P.natDegree < L)
    (hvanish : ∀ r < R, ∀ s < S,
      evalBivar ((r * b₂ + s * b₁ : ℕ) : ℚ) (α₁ ^ r * α₂ ^ s) P = 0) :
    False := by
  have hα₁_ne : α₁ ≠ 0 := by linarith
  have hα₂_ne : α₂ ≠ 0 := hα₂.ne'
  -- Step 1: Y^m 을 벗겨 P₁ (coeff 0 ≠ 0) 추출
  rcases strip_Y_pow P hP with ⟨m, P₁, hPP₁, hP₁_ne, hP₁_c0, hP₁_degY_le, hP₁_degX_le⟩
  have hP₁_degY : P₁.natDegree < L := lt_of_le_of_lt hP₁_degY_le hdegY
  have hP₁_degX : ∀ j, (P₁.coeff j).natDegree < K := fun j =>
    lt_of_le_of_lt (hP₁_degX_le j) (hdegX (j + m))
  have hP₁_vanish : ∀ r < R, ∀ s < S,
      evalBivar ((r * b₂ + s * b₁ : ℕ) : ℚ) (α₁ ^ r * α₂ ^ s) P₁ = 0 := by
    intro r hr s hs
    have hv := hvanish r hr s hs
    rw [hPP₁] at hv
    unfold evalBivar at hv ⊢
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hv
    have hy_ne : (α₁ ^ r * α₂ ^ s) ^ m ≠ 0 := pow_ne_zero m (mul_ne_zero (pow_ne_zero r hα₁_ne) (pow_ne_zero s hα₂_ne))
    exact (mul_eq_zero.mp hv).resolve_left hy_ne
  -- 격자점 x 좌표 집합의 크기 유틸리티: R' ≤ R 이면 R' * S 개의 서로 다른 ℚ 점 존재!
  have hcard_x : ∀ R' ≤ R, ∃ T : Finset ℚ, T.card = R' * S ∧
      ∀ x ∈ T, ∃ r < R', ∃ s < S, x = ((r * b₂ + s * b₁ : ℕ) : ℚ) := by
    intro R' hR'
    let f : Fin R' × Fin S → ℚ := fun p => ((p.1.val * b₂ + p.2.val * b₁ : ℕ) : ℚ)
    have hfinj : Function.Injective f := by
      intro p₁ p₂ h
      dsimp [f] at h
      have hnat : p₁.1.val * b₂ + p₁.2.val * b₁ = p₂.1.val * b₂ + p₂.2.val * b₁ := by
        exact_mod_cast h
      have hpair := grid_x_injective hcop hb₁ hb₂ hRS
        p₁.1.val (lt_of_lt_of_le p₁.1.isLt hR') p₁.2.val p₁.2.isLt
        p₂.1.val (lt_of_lt_of_le p₂.1.isLt hR') p₂.2.val p₂.2.isLt hnat
      ext
      · exact hpair.1
      · exact hpair.2
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨⟨r, hr⟩, ⟨s, hs⟩⟩, _, rfl⟩
      exact ⟨r, hr, s, hs, rfl⟩
  -- Step 2: P₁.natDegree = 0 인 경우
  rcases Nat.eq_zero_or_pos P₁.natDegree with hdeg0 | hdeg_pos
  · set c : ℚ[X] := P₁.coeff 0
    have hc_ne : c ≠ 0 := hP₁_c0
    have hc_deg : c.natDegree < K := hP₁_degX 0
    have hP₁_eq : P₁ = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    rcases hcard_x R le_rfl with ⟨T, hT_card, hT_mem⟩
    have hT_sub : T ⊆ c.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hc_ne]
      rcases hT_mem x hx with ⟨r, hr, s, hs, rfl⟩
      have hv := hP₁_vanish r hr s hs
      rw [hP₁_eq] at hv
      simpa [evalBivar] using hv
    have hle1 : T.card ≤ c.roots.toFinset.card := Finset.card_le_card hT_sub
    have hle2 : c.roots.toFinset.card ≤ c.roots.card := Multiset.toFinset_card_le _
    have hle3 : c.roots.card ≤ c.natDegree := Polynomial.card_roots' c
    have hS_pos : 0 < S := by
      rcases Nat.eq_zero_or_pos S with rfl | hS
      · simp at hgrid
      · exact hS
    have hRS_gt : K ≤ R * S := by
      have h1 : (R - L ^ 2) * S ≤ R * S := Nat.mul_le_mul_right S (Nat.sub_le R _)
      have h2 : K ≤ 2 * K * L := by nlinarith
      omega
    omega
  -- Step 3: 이제 1 ≤ P₁.natDegree < L (따라서 2 ≤ L!)
  have hL_ge2 : 2 ≤ L := by omega
  set φ : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  set F₁ : (RatFunc ℚ)[X] := P₁.map φ
  have hF₁_ne : F₁ ≠ 0 := fun h =>
    hP₁_ne (Polynomial.map_injective φ (RatFunc.algebraMap_injective ℚ) (h.trans (Polynomial.map_zero φ).symm))
  have hF₁_deg : F₁.natDegree = P₁.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℚ) P₁
  -- u ∈ {1, ..., L^2} 에 대해 IsCoprime F₁ (rfPolyShift (u * b₂) (α₁ ^ u) F₁) 여부로 분기!
  by_cases hcop_ex : ∃ u ∈ Finset.Icc 1 (L ^ 2),
      IsCoprime F₁ ((bivariateShift ((u * b₂ : ℕ) : ℚ) (α₁ ^ u) P₁).map φ)
  · -- Case A: 서로소인 이동 u 가 존재 ⇒ 종결식 Res ≠ 0, deg Res ≤ 2 * K * L < (R - L^2) * S 모순!
    rcases hcop_ex with ⟨u, hu_mem, hcop_u⟩
    have hu_le : u ≤ L ^ 2 := (Finset.mem_Icc.mp hu_mem).2
    set Q := bivariateShift ((u * b₂ : ℕ) : ℚ) (α₁ ^ u) P₁
    have hQ_degY : Q.natDegree = P₁.natDegree :=
      bivariateShift_natDegree (pow_ne_zero u hα₁_ne) P₁
    have hQ_degX : ∀ j, (Q.coeff j).natDegree < K := by
      intro j
      dsimp [Q]
      rw [bivariateShift_coeff]
      have h1 : (Polynomial.C ((α₁ ^ u) ^ j) * polyShift ((u * b₂ : ℕ) : ℚ) (P₁.coeff j)).natDegree ≤
          (polyShift ((u * b₂ : ℕ) : ℚ) (P₁.coeff j)).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      rw [polyShift_natDegree] at h1
      exact lt_of_le_of_lt h1 (hP₁_degX j)
    set Res : ℚ[X] := P₁.resultant Q P₁.natDegree Q.natDegree
    have hRes_ne : Res ≠ 0 := by
      intro h0
      have hmap0 : φ Res = 0 := by rw [h0, map_zero]
      have hres_map : (P₁.map φ).resultant (Q.map φ) P₁.natDegree Q.natDegree = φ Res :=
        Polynomial.resultant_map_map P₁ Q P₁.natDegree Q.natDegree φ
      have hdeg_mapP : (P₁.map φ).natDegree = P₁.natDegree := hF₁_deg
      have hdeg_mapQ : (Q.map φ).natDegree = Q.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℚ) Q
      have hres_zero : (P₁.map φ).resultant (Q.map φ) = 0 := by
        rw [hdeg_mapP, hdeg_mapQ, hres_map, hmap0]
      have hiff := (Polynomial.resultant_eq_zero_iff (f := P₁.map φ) (g := Q.map φ)).mp hres_zero
      exact hiff.2 hcop_u
    have hRes_deg : Res.natDegree ≤ 2 * K * L := by
      have h1 := resultant_natDegree_le P₁ Q P₁.natDegree Q.natDegree (K - 1)
        (fun j => by have := hP₁_degX j; omega) (fun j => by have := hQ_degX j; omega)
      have h2 : P₁.natDegree + Q.natDegree ≤ 2 * L := by omega
      calc
        Res.natDegree ≤ (P₁.natDegree + Q.natDegree) * (K - 1) := h1
        _ ≤ (2 * L) * K := Nat.mul_le_mul h2 (Nat.sub_le K 1)
        _ = 2 * K * L := by ring
    -- 베주 항등식: P₁ * A + Q * B = C Res
    rcases Polynomial.exists_mul_add_mul_eq_C_resultant P₁ Q le_rfl le_rfl (Or.inl hdeg_pos.ne') with
      ⟨A, B, _, _, hbez⟩
    -- 모든 r < R - L^2, s < S 에서 Res(r * b₂ + s * b₁) = 0!
    rcases hcard_x (R - L ^ 2) (Nat.sub_le R _) with ⟨T, hT_card, hT_mem⟩
    have hT_sub : T ⊆ Res.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hRes_ne]
      rcases hT_mem x hx with ⟨r, hr, s, hs, rfl⟩
      have hv1 : evalBivar ((r * b₂ + s * b₁ : ℕ) : ℚ) (α₁ ^ r * α₂ ^ s) P₁ = 0 :=
        hP₁_vanish r (by omega) s hs
      have hv2 : evalBivar ((r * b₂ + s * b₁ : ℕ) : ℚ) (α₁ ^ r * α₂ ^ s) Q = 0 := by
        dsimp [Q]
        rw [evalBivar_bivariateShift]
        have hx_eq : ((r * b₂ + s * b₁ : ℕ) : ℚ) + ((u * b₂ : ℕ) : ℚ) =
            (((r + u) * b₂ + s * b₁ : ℕ) : ℚ) := by push_cast; ring
        have hy_eq : α₁ ^ u * (α₁ ^ r * α₂ ^ s) = α₁ ^ (r + u) * α₂ ^ s := by
          rw [pow_add]; ring
        rw [hx_eq, hy_eq]
        exact hP₁_vanish (r + u) (by omega) s hs
      have hev := congrArg (evalBivar ((r * b₂ + s * b₁ : ℕ) : ℚ) (α₁ ^ r * α₂ ^ s)) hbez
      unfold evalBivar at hev hv1 hv2
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.coe_evalRingHom] at hev
      rw [hv1, hv2] at hev
      simpa using hev.symm
    have hle1 : T.card ≤ Res.roots.toFinset.card := Finset.card_le_card hT_sub
    have hle2 : Res.roots.toFinset.card ≤ Res.roots.card := Multiset.toFinset_card_le _
    have hle3 : Res.roots.card ≤ Res.natDegree := Polynomial.card_roots' Res
    omega
  · -- Case B: 모든 u ∈ Icc 1 (L^2) 에서 비서로소 ⇒ 비둘기집으로 자기유사 기약인수 f 발견 ⇒ α₁^(d*Δu) = 1 모순!
    push Not at hcop_ex
    classical
    rcases card_normalized_irreducible_factors_le F₁ hF₁_ne with ⟨Iset, hI_card, hI_mem⟩
    have hI_lt : Iset.card < L := lt_of_le_of_lt hI_card (by omega)
    -- 각 u ∈ Icc 1 (L^2) 에 대해 (f_u, g_u) ∈ Iset ×ˢ Iset 구성:
    have hex_pair : ∀ u ∈ Finset.Icc 1 (L ^ 2),
        ∃ p : (RatFunc ℚ)[X] × (RatFunc ℚ)[X], p ∈ Iset ×ˢ Iset ∧
          Irreducible p.1 ∧ p.1 ∣ F₁ ∧
          Associated (rfPolyShift ((u * b₂ : ℕ) : ℚ) (α₁ ^ u) p.1) p.2 := by
      intro u hu
      have hnc := hcop_ex u hu
      set τF := (bivariateShift ((u * b₂ : ℕ) : ℚ) (α₁ ^ u) P₁).map φ
      have hτF_eq : τF = rfPolyShift ((u * b₂ : ℕ) : ℚ) (α₁ ^ u) F₁ :=
        (rfPolyShift_map_bivariateShift _ _ P₁).symm
      set d := EuclideanDomain.gcd F₁ τF
      have hd_nu : ¬ IsUnit d := by
        rintro ⟨ud, hud⟩
        apply hnc
        refine ⟨(↑ud⁻¹ : (RatFunc ℚ)[X]) * EuclideanDomain.gcdA F₁ τF,
          (↑ud⁻¹ : (RatFunc ℚ)[X]) * EuclideanDomain.gcdB F₁ τF, ?_⟩
        have hbez := (EuclideanDomain.gcd_eq_gcd_ab F₁ τF).symm
        calc
          (↑ud⁻¹ : (RatFunc ℚ)[X]) * EuclideanDomain.gcdA F₁ τF * F₁ +
              (↑ud⁻¹ : (RatFunc ℚ)[X]) * EuclideanDomain.gcdB F₁ τF * τF
              = (↑ud⁻¹ : (RatFunc ℚ)[X]) * (F₁ * EuclideanDomain.gcdA F₁ τF +
                  τF * EuclideanDomain.gcdB F₁ τF) := by ring
          _ = (↑ud⁻¹ : (RatFunc ℚ)[X]) * d := by rw [hbez]
          _ = (↑ud⁻¹ : (RatFunc ℚ)[X]) * (ud : (RatFunc ℚ)[X]) := by rw [hud]
          _ = 1 := ud.inv_mul
      have hd_ne : d ≠ 0 := fun h0 => hF₁_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left F₁ τF))
      rcases WfDvdMonoid.exists_irreducible_factor hd_nu hd_ne with ⟨g₀, hg₀_irr, hg₀_dvd⟩
      have hg₀_dvd_F : g₀ ∣ F₁ := hg₀_dvd.trans (EuclideanDomain.gcd_dvd_left F₁ τF)
      have hg₀_dvd_τF : g₀ ∣ rfPolyShift ((u * b₂ : ℕ) : ℚ) (α₁ ^ u) F₁ :=
        hτF_eq ▸ hg₀_dvd.trans (EuclideanDomain.gcd_dvd_right F₁ τF)
      rcases hI_mem g₀ hg₀_irr hg₀_dvd_F with ⟨g, hg_mem, hg_assoc⟩
      -- 역이동 적용: f₀ := rfPolyShift (-(u * b₂)) ((α₁ ^ u)⁻¹) g₀ ∣ F₁
      set f₀ := rfPolyShift (-((u * b₂ : ℕ) : ℚ)) (α₁ ^ u)⁻¹ g₀
      have hαu_ne : α₁ ^ u ≠ 0 := pow_ne_zero u hα₁_ne
      have hf₀_irr : Irreducible f₀ := rfPolyShift_irreducible (inv_ne_zero hαu_ne) hg₀_irr
      have hf₀_dvd_F : f₀ ∣ F₁ := by
        rcases hg₀_dvd_τF with ⟨q, hq⟩
        refine ⟨rfPolyShift (-((u * b₂ : ℕ) : ℚ)) (α₁ ^ u)⁻¹ q, ?_⟩
        have h := congrArg (rfPolyShift (-((u * b₂ : ℕ) : ℚ)) (α₁ ^ u)⁻¹) hq
        rw [map_mul, rfPolyShift_comp, neg_add_cancel, inv_mul_cancel₀ hαu_ne, rfPolyShift_zero_one] at h
        exact h
      rcases hI_mem f₀ hf₀_irr hf₀_dvd_F with ⟨f, hf_mem, hf_assoc⟩
      have hf_irr : Irreducible f := (hf_assoc.irreducible_iff).mp hf₀_irr
      have hf_dvd_F : f ∣ F₁ := hf_assoc.dvd_iff_dvd_left.mp hf₀_dvd_F
      have hτf_assoc : Associated (rfPolyShift ((u * b₂ : ℕ) : ℚ) (α₁ ^ u) f) g := by
        have hτf₀ : rfPolyShift ((u * b₂ : ℕ) : ℚ) (α₁ ^ u) f₀ = g₀ := by
          dsimp [f₀]
          rw [rfPolyShift_comp, add_neg_cancel, mul_inv_cancel₀ hαu_ne, rfPolyShift_zero_one]
        have h1 : Associated (rfPolyShift ((u * b₂ : ℕ) : ℚ) (α₁ ^ u) f) g₀ := by
          rw [← hτf₀]
          exact (hf_assoc.symm).map (rfPolyShift ((u * b₂ : ℕ) : ℚ) (α₁ ^ u))
        exact h1.trans hg_assoc
      exact ⟨(f, g), Finset.mem_product.mpr ⟨hf_mem, hg_mem⟩, hf_irr, hf_dvd_F, hτf_assoc⟩
    -- 비둘기집 원리: |Icc 1 (L^2)| = L^2 > (L - 1)^2 ≥ |Iset ×ˢ Iset|!
    choose pairFn hpairFn using hex_pair
    let mapU : ℕ → (RatFunc ℚ)[X] × (RatFunc ℚ)[X] := fun u =>
      if h : u ∈ Finset.Icc 1 (L ^ 2) then pairFn u h else (0, 0)
    have hcard_lt : (Iset ×ˢ Iset).card < (Finset.Icc 1 (L ^ 2)).card := by
      rw [Finset.card_product, Nat.card_Icc]
      have h1 : Iset.card ≤ L - 1 := by omega
      have h2 : Iset.card * Iset.card ≤ (L - 1) * (L - 1) := Nat.mul_le_mul h1 h1
      have h3 : (L - 1) * (L - 1) < L * L := by
        have hsub : L = (L - 1) + 1 := by omega
        nlinarith
      have h4 : L ^ 2 + 1 - 1 = L * L := by rw [sq]; omega
      omega
    have hmaps : ∀ u ∈ Finset.Icc 1 (L ^ 2), mapU u ∈ Iset ×ˢ Iset := by
      intro u hu
      dsimp [mapU]; rw [dif_pos hu]; exact (hpairFn u hu).1
    rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps with
      ⟨u₁, hu₁, u₂, hu₂, hne, heq_map⟩
    wlog hlt : u₁ < u₂ generalizing u₁ u₂
    · exact this u₂ hu₂ u₁ hu₁ hne.symm heq_map.symm (by omega)
    dsimp [mapU] at heq_map
    rw [dif_pos hu₁, dif_pos hu₂] at heq_map
    rcases hpairFn u₁ hu₁ with ⟨_, hf_irr, hf_dvd, hassoc1⟩
    rcases hpairFn u₂ hu₂ with ⟨_, _, _, hassoc2⟩
    rw [← heq_map] at hassoc2
    set f := (pairFn u₁ hu₁).1
    set Δu : ℕ := u₂ - u₁
    have hΔu_pos : 0 < Δu := by omega
    have hself_assoc : Associated (rfPolyShift ((Δu * b₂ : ℕ) : ℚ) (α₁ ^ Δu) f) f := by
      have h1 : Associated (rfPolyShift ((u₂ * b₂ : ℕ) : ℚ) (α₁ ^ u₂) f)
          (rfPolyShift ((u₁ * b₂ : ℕ) : ℚ) (α₁ ^ u₁) f) := hassoc2.trans hassoc1.symm
      have h2 := h1.map (rfPolyShift (-((u₁ * b₂ : ℕ) : ℚ)) (α₁ ^ u₁)⁻¹)
      have hα₁u₁ : α₁ ^ u₁ ≠ 0 := pow_ne_zero u₁ hα₁_ne
      rw [rfPolyShift_comp, rfPolyShift_comp, neg_add_cancel, inv_mul_cancel₀ hα₁u₁,
          rfPolyShift_zero_one] at h2
      have ha_eq : -((u₁ * b₂ : ℕ) : ℚ) + ((u₂ * b₂ : ℕ) : ℚ) = ((Δu * b₂ : ℕ) : ℚ) := by
        have hsub : u₂ = u₁ + Δu := by omega
        rw [hsub]; push_cast; ring
      have hlam_eq : (α₁ ^ u₁)⁻¹ * α₁ ^ u₂ = α₁ ^ Δu := by
        have hsub : u₂ = u₁ + Δu := by omega
        rw [hsub, pow_add, ← mul_assoc, inv_mul_cancel₀ hα₁u₁, one_mul]
      rwa [ha_eq, hlam_eq] at h2
    -- f는 기약이고 f ∣ F₁, F₁.coeff 0 ≠ 0 이므로 f.natDegree ≥ 1 및 f.coeff 0 ≠ 0!
    set d := f.natDegree
    have hd_pos : 0 < d := irreducible_natDegree_pos hf_irr
    have hf_c0 : f.coeff 0 ≠ 0 := by
      intro h0
      have hX_dvd : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr h0
      have hX_dvd_F₁ : Polynomial.X ∣ F₁ := hX_dvd.trans hf_dvd
      have hF₁_c0 : F₁.coeff 0 = 0 := Polynomial.X_dvd_iff.mp hX_dvd_F₁
      rw [Polynomial.coeff_map] at hF₁_c0
      exact hP₁_c0 (RatFunc.algebraMap_injective ℚ (hF₁_c0.trans (map_zero φ).symm))
    -- Associated ⇒ rfPolyShift (Δu * b₂) (α₁ ^ Δu) f * C c = f,
    -- 선행계수 비교 + 상수항 비교로 ratFuncShift (Δu * b₂) (f.coeff 0 / f.coeff d) = α₁^(Δu * d) * (f.coeff 0 / f.coeff d)!
    rcases hself_assoc with ⟨u_unit, hu_eq⟩
    have hu_deg0 : (u_unit : (RatFunc ℚ)[X]).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit u_unit.isUnit
    set c : RatFunc ℚ := (u_unit : (RatFunc ℚ)[X]).coeff 0
    have hu_C : (u_unit : (RatFunc ℚ)[X]) = Polynomial.C c :=
      Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
    have heq_f : rfPolyShift ((Δu * b₂ : ℕ) : ℚ) (α₁ ^ Δu) f * Polynomial.C c = f := by
      rwa [hu_C] at hu_eq
    have hcd := congrArg (fun p => p.coeff d) heq_f
    rw [Polynomial.coeff_mul_C, rfPolyShift_coeff] at hcd
    have hc0 := congrArg (fun p => p.coeff 0) heq_f
    rw [Polynomial.coeff_mul_C, rfPolyShift_coeff, pow_zero, map_one, map_one, one_mul] at hc0
    have hfd_ne : f.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_irr.ne_zero
    have hshift_fd_ne : ratFuncShift ((Δu * b₂ : ℕ) : ℚ) (f.coeff d) ≠ 0 := by
      intro h0
      have h' := congrArg (ratFuncShift (-((Δu * b₂ : ℕ) : ℚ))) h0
      rw [ratFuncShift_comp, neg_add_cancel, ratFuncShift_zero, map_zero] at h'
      exact hfd_ne h'
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc0
      exact hf_c0 hc0.symm
    -- q := f.coeff 0 / f.coeff d ≠ 0 에 대해 ratFuncShift (Δu * b₂) q = α₁ ^ (Δu * d) * q!
    set q : RatFunc ℚ := f.coeff 0 / f.coeff d
    have hq_ne : q ≠ 0 := div_ne_zero hf_c0 hfd_ne
    have hshift_eq : ratFuncShift ((Δu * b₂ : ℕ) : ℚ) q =
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C ((α₁ ^ Δu) ^ d)) * q := by
      dsimp [q]
      rw [map_div₀]
      have h1 : ratFuncShift ((Δu * b₂ : ℕ) : ℚ) (f.coeff 0) * f.coeff d * c =
          algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C ((α₁ ^ Δu) ^ d)) * f.coeff 0 *
            ratFuncShift ((Δu * b₂ : ℕ) : ℚ) (f.coeff d) * c := by
        calc
          ratFuncShift ((Δu * b₂ : ℕ) : ℚ) (f.coeff 0) * f.coeff d * c
              = (ratFuncShift ((Δu * b₂ : ℕ) : ℚ) (f.coeff 0) * c) * f.coeff d := by ring
          _ = f.coeff 0 * f.coeff d := by rw [hc0]
          _ = f.coeff 0 * (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C ((α₁ ^ Δu) ^ d)) *
                ratFuncShift ((Δu * b₂ : ℕ) : ℚ) (f.coeff d) * c) := by rw [hcd]
          _ = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C ((α₁ ^ Δu) ^ d)) * f.coeff 0 *
                ratFuncShift ((Δu * b₂ : ℕ) : ℚ) (f.coeff d) * c := by ring
      have h2 := mul_right_cancel₀ hc_ne h1
      rw [div_eq_iff hshift_fd_ne]
      field_simp [hfd_ne]
      exact h2
    have hlam_eq1 : (α₁ ^ Δu) ^ d = 1 :=
      ratFunc_shift_eq_smul_imp_eq_one hq_ne hshift_eq
    have hlam_gt1 : 1 < (α₁ ^ Δu) ^ d :=
      one_lt_pow₀ (one_lt_pow₀ hα₁ hΔu_pos.ne') hd_pos.ne'
    linarith

/-! ## 5. 비영 정방 보간 행렬식 (`det ≠ 0`) 존재 정리 -/

/-- **정리 18.4 (비영 정방 `𝔾_a × 𝔾_m` 보간 행렬식 존재 정리)**:
`ga_gm_zero_estimate`의 조건 아래에서, `K * L`개의 격자점 `pts : Fin K × Fin L → Fin R × Fin S`가 존재하여
정방 보간 행렬
  `M_{(k, l), j} = ((pts j).1 * b₂ + (pts j).2 * b₁)^k * α₁^(l * (pts j).1) * α₂^(l * (pts j).2)`
의 행렬식이 0이 아니다 (`M.det ≠ 0`)! -/
theorem exists_nonzero_det_submatrix_ga_gm
    {α₁ α₂ : ℚ} (hα₁ : 1 < α₁) (hα₂ : 0 < α₂)
    {b₁ b₂ K L R S : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcop : b₁.Coprime b₂)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hRS : R ≤ b₁ ∨ S ≤ b₂)
    (hR_gt : L ^ 2 < R) (hgrid : 2 * K * L < (R - L ^ 2) * S) :
    ∃ pts : Fin K × Fin L → Fin R × Fin S,
      (Matrix.of fun (kl : Fin K × Fin L) (j : Fin K × Fin L) =>
        ((((pts j).1.val * b₂ + (pts j).2.val * b₁ : ℕ) : ℚ) ^ kl.1.val) *
          (α₁ ^ (kl.2.val * (pts j).1.val)) * (α₂ ^ (kl.2.val * (pts j).2.val))).det ≠ 0 := by
  -- 열벡터 가족 v : Fin R × Fin S → (Fin K × Fin L → ℚ) 를 정의!
  let v : Fin R × Fin S → (Fin K × Fin L → ℚ) := fun rs kl =>
    (((rs.1.val * b₂ + rs.2.val * b₁ : ℕ) : ℚ) ^ kl.1.val) *
      (α₁ ^ (kl.2.val * rs.1.val)) * (α₂ ^ (kl.2.val * rs.2.val))
  -- Step 1: v 의 생성공간(span)이 전체 공간 ⊤ 임을 증명!
  -- 그렇지 않으면 비영 선형범함수 c : Fin K × Fin L → ℚ 가 모든 rs 에 대해 ∑ c kl * v rs kl = 0!
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    by_contra hne
    rcases Submodule.exists_le_ker_of_lt_top (Submodule.span ℚ (Set.range v))
      (lt_top_iff_ne_top.mpr hne) with ⟨φ, hφ_ne, hφ_ker⟩
    -- c kl := φ (Pi.single kl 1)
    let c : Fin K × Fin L → ℚ := fun kl => φ (Pi.single kl 1)
    have hc_ne : ∃ kl, c kl ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hφ_ne
      apply LinearMap.ext
      intro x
      have hx : x = ∑ kl : Fin K × Fin L, x kl • Pi.single kl (1 : ℚ) := by
        ext kl; simp [Pi.single_apply]
      rw [hx, map_sum]
      exact Finset.sum_eq_zero fun kl _ => by
        rw [map_smul]
        have hkl : φ (Pi.single kl 1) = 0 := h0 kl
        rw [hkl, smul_zero]
    -- 이변수 다항식 P = ∑_{l < L} (∑_{k < K} C (c (k, l)) * X^k) * Y^l ∈ (ℚ[X])[Y] 구성!
    let P : (ℚ[X])[X] :=
      ∑ l : Fin L, Polynomial.C (∑ k : Fin K, Polynomial.C (c (k, l)) * Polynomial.X ^ k.val) *
        Polynomial.X ^ l.val
    have hP_coeff : ∀ j, P.coeff j =
        if hj : j < L then ∑ k : Fin K, Polynomial.C (c (k, ⟨j, hj⟩)) * Polynomial.X ^ k.val else 0 := by
      intro j
      dsimp [P]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
        · intro l _ hl
          have hne' : j ≠ l.val := fun h => hl (Fin.ext h.symm)
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne', ite_false, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun l _ => ?_
        have hne' : j ≠ l.val := fun h => hj (h ▸ l.isLt)
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne', ite_false, mul_zero]
    have hP_ne : P ≠ 0 := by
      rcases hc_ne with ⟨⟨k₀, l₀⟩, hc₀⟩
      intro hP0
      have h1 := congrArg (fun p => (p.coeff l₀.val).coeff k₀.val) hP0
      rw [hP_coeff l₀.val, dif_pos l₀.isLt] at h1
      rw [← Polynomial.lcoeff_apply, map_sum] at h1
      simp only [Polynomial.lcoeff_apply] at h1
      rw [Finset.sum_eq_single k₀] at h1
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one,
          Polynomial.coeff_zero] at h1
        exact hc₀ h1
      · intro k _ hk
        have hne' : k₀.val ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne', ite_false, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdegY : P.natDegree < L := by
      have hle : P.natDegree ≤ L - 1 := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [hP_coeff j, dif_neg (by omega)]
      omega
    have hdegX : ∀ j, (P.coeff j).natDegree < K := by
      intro j
      rw [hP_coeff j]
      split_ifs with hj
      · have hle : (∑ k : Fin K, Polynomial.C (c (k, ⟨j, hj⟩)) * Polynomial.X ^ k.val).natDegree ≤ K - 1 := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun k _ => ?_⟩
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [Polynomial.natDegree_X_pow]
          omega
        omega
      · simp; omega
    have hvanish : ∀ r < R, ∀ s < S,
        evalBivar ((r * b₂ + s * b₁ : ℕ) : ℚ) (α₁ ^ r * α₂ ^ s) P = 0 := by
      intro r hr s hs
      set rs : Fin R × Fin S := (⟨r, hr⟩, ⟨s, hs⟩)
      have hφ_v : φ (v rs) = 0 := hφ_ker (Submodule.subset_span ⟨rs, rfl⟩)
      have hsum_eq : evalBivar ((r * b₂ + s * b₁ : ℕ) : ℚ) (α₁ ^ r * α₂ ^ s) P = φ (v rs) := by
        have hv_exp : v rs = ∑ kl : Fin K × Fin L, v rs kl • Pi.single kl (1 : ℚ) := by
          ext kl; simp [Pi.single_apply]
        rw [hv_exp, map_sum]
        simp only [map_smul, smul_eq_mul]
        dsimp [P, evalBivar]
        rw [← Polynomial.coe_eval₂RingHom, map_sum]
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.coe_evalRingHom]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_mul]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [v, c, rs]
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm r l.val, mul_comm s l.val]
        ring
      rw [hsum_eq, hφ_v]
    exact ga_gm_zero_estimate hα₁ hα₂ hb₁ hb₂ hcop hK hL hRS hR_gt hgrid hP_ne hdegX hdegY hvanish
  -- Step 2: Set.range v 가 ⊤ 를 생성하므로 기저 크기 = K * L 인 부분족이 존재 ⇒ 정방행렬 det ≠ 0!
  have hex_basis := exists_linearIndependent ℚ (Set.range v)
  rcases hex_basis with ⟨B, hB_sub, hB_span, hB_li⟩
  rw [hspan] at hB_span
  have hB_span' : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : B → (Fin K × Fin L → ℚ))) := by
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hB_span]
  let b := Module.Basis.mk hB_li hB_span'
  have hB_fin : B.Finite := Set.Finite.subset (Set.finite_range v) hB_sub
  haveI : Fintype B := hB_fin.fintype
  have hcard_B : Fintype.card B = Fintype.card (Fin K × Fin L) := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℚ (Fin K × Fin L → ℚ) = Fintype.card (Fin K × Fin L) :=
      Module.finrank_pi ℚ
    exact h1.symm.trans h2
  let e : Fin K × Fin L ≃ B := (Fintype.equivOfCardEq hcard_B).symm
  -- 각 j : Fin K × Fin L 에 대해 (e j).val ∈ Set.range v 이므로 pts j 선택!
  have hmem : ∀ j : Fin K × Fin L, ∃ rs : Fin R × Fin S, v rs = (e j).val := fun j =>
    hB_sub (e j).property
  choose pts hpts using hmem
  refine ⟨pts, ?_⟩
  -- 열벡터들이 기저(e 를 통한 전단사)이므로 행렬식 ≠ 0!
  set M : Matrix (Fin K × Fin L) (Fin K × Fin L) ℚ :=
    Matrix.of fun kl j => v (pts j) kl
  have hcols_li : LinearIndependent ℚ (fun j => fun kl => M kl j) := by
    have heq : (fun j => fun kl => M kl j) = (fun j => (e j).val) := by
      ext j kl; exact congrFun (hpts j) kl
    rw [heq]
    exact hB_li.comp e e.injective
  -- 행렬식 = 0 이면 비영 벡터 w 가 M.mulVec w = 0 ⇒ 열벡터 선형종속 모순!
  intro hdet0
  have hker := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  rcases hker with ⟨w, hw_ne, hMw⟩
  have hcomb : ∑ j : Fin K × Fin L, w j • (fun kl => M kl j) = 0 := by
    ext kl
    have hkl := congrFun hMw kl
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hkl
  have hw0 : ∀ j, w j = 0 := fun j => (Fintype.linearIndependent_iff.mp hcols_li) w hcomb j
  exact hw_ne (funext hw0)

end AbcResearch
