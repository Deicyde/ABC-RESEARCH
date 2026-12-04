import Mathlib

/-!
# 모듈 39A: 사영 Bézout 정리 및 힐베르트-세르 다항식 엔진 (`ProjectiveBezout`)

이 모듈은 `MvPolynomial (Fin m) K` (체 `K` 위의 `m`변수 다항식환, 표준 총차수 등급)에서
**순수 선형대수 + 뇌터 귀납법 + 동차 준소분해**만으로 다음 핵심 대수기하 도구를 완전 형식화한다
(`sorry` / `admit` / 커스텀 `axiom` 0개):

1. **힐베르트 함수 `hilbertFn I d`**:
   `H_I(d) = finrank K (S_d ⧸ (I ∩ S_d))`
2. **곱셈 완전열 항등식 (`hilbertFn_exact_mul`)**:
   임의의 동차 아이디얼 `I`와 차수 `D` 동차 다항식 `f`에 대해 `d ≥ D`이면
   $$H_I(d) = H_{I + (f)}(d) + H_{I : (f)}(d - D).$$
3. **힐베르트-세르 다항식 정리 (`exists_hilbert_poly_of_homogeneous`)**:
   임의의 동차 아이디얼 `I ⊆ K[X_0, ..., X_{m-1}]`에 대해 유리수 다항식 `P ∈ ℚ[T]`와 `d₀ : ℕ`이
   존재하여 `∀ d ≥ d₀, (H_I(d) : ℚ) = P.eval (d : ℚ)`.
4. **동차 준소분해 및 비영인자 격상 (`exists_homogeneous_sup_nonZeroDivisor`)**:
   동차 아이디얼 `I`와 동차 다항식 `f`에 대해, 국소화 대상 극대아이디얼 집합 `M`에 포함되는
   어떤 준소성분도 `f`를 포함하지 않으면, `I ≤ I'`이면서 `f`가 `S / I'`의 비영인자이고
   모든 `m ∈ M`에서 `I'`와 `I`가 동일한 국소화를 갖는 동차 아이디얼 `I'`가 존재한다!
5. **토러스 사영폐포 `torusIdeal r ⊆ K[Y_0, X_0, ..., X_{r-1}, Z_0, ..., Z_{r-1}]`의 차수 `2^r`
   및 귀납적 Bézout 상계 (`bezout_hilbert_bound_torus`)**:
   `r`개의 동차 다항식 `P_1, ..., P_r` (각 차수 `≤ D`)이 각 단계에서 국소화 점 집합 `M` 위의
   최소소아이디얼을 피하면, `J_r ≥ torusIdeal r + (P_1, ..., P_r)`이 존재하여
   모든 `m ∈ M`에서 동일한 국소화를 갖고, 충분히 큰 모든 `d`에 대해
   $$H_{J_r}(d) \le 2^r \cdot D^r!$$
-/

namespace AbcResearch

open Finset BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

section HilbertFunction

variable {m : ℕ} {K : Type*} [Field K]

/-- `m`변수 다항식환 `MvPolynomial (Fin m) K`의 표준 총차수 등급. -/
abbrev StdPoly (m : ℕ) (K : Type*) [CommSemiring K] := MvPolynomial (Fin m) K

/-- 차수 `d` 동차 성분 `S_d = homogeneousSubmodule (Fin m) K d`. -/
abbrev homPiece (m : ℕ) (K : Type*) [CommSemiring K] (d : ℕ) :
    Submodule K (StdPoly m K) :=
  MvPolynomial.homogeneousSubmodule (Fin m) K d

/-- 아이디얼 `I`가 동차 아이디얼임을 나타내는 술어. -/
def IsHomIdeal (I : Ideal (StdPoly m K)) : Prop :=
  I.IsHomogeneous (homPiece m K)

/-- `homPiece m K d`는 유한차원 `K`-벡터공간이다. -/
instance homPiece_finiteDimensional (m : ℕ) (K : Type*) [Field K] (d : ℕ) :
    Module.Finite K (homPiece m K d) := by
  have hfg : (homPiece m K d).FG := MvPolynomial.homogeneousSubmodule_fg (σ := Fin m) (R := K) d
  exact Module.Finite.iff_fg.mpr hfg

/-- 아이디얼 `I`의 차수 `d` 동차 부분공간 `I_d = I ∩ S_d` (as a submodule of `S_d`). -/
noncomputable def idealPiece (I : Ideal (StdPoly m K)) (d : ℕ) : Submodule K (homPiece m K d) :=
  (I.restrictScalars K).comap (homPiece m K d).subtype

lemma mem_idealPiece {I : Ideal (StdPoly m K)} {d : ℕ} {x : homPiece m K d} :
    x ∈ idealPiece I d ↔ x.1 ∈ I := Iff.rfl

lemma mem_colon_span_singleton {R : Type*} [CommRing R] {I : Ideal R} {f x : R} :
    x ∈ I.colon (Ideal.span {f}) ↔ x * f ∈ I := by
  rw [Submodule.mem_colon]
  constructor
  · intro h; simpa [smul_eq_mul] using h f (Ideal.subset_span (Set.mem_singleton f))
  · intro h p hp
    rcases Ideal.mem_span_singleton.mp hp with ⟨r, rfl⟩
    have : x • (f * r) = (x * f) * r := by simp [smul_eq_mul, mul_assoc]
    rw [this]; exact I.mul_mem_right r h

lemma poly_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simpa using map_sum (Polynomial.lcoeff ℚ k) f s

lemma degree_eq_of_isHomogeneous {p : StdPoly m K} {d : ℕ}
    (hp : p.IsHomogeneous d) {s : Fin m →₀ ℕ} (hs : s ∈ p.support) :
    s.degree = d := by
  have h := hp (MvPolynomial.mem_support_iff.mp hs)
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  change (∑ a ∈ s.support, s a) = d
  simpa [Pi.one_apply, smul_eq_mul, mul_one] using h

lemma decompose_of_mem_apply {x : StdPoly m K} {d e : ℕ} (hx : x.IsHomogeneous d) :
    (DirectSum.decompose (homPiece m K) x e : StdPoly m K) = if d = e then x else 0 := by
  rw [DirectSum.decompose_of_mem (homPiece m K) hx]
  by_cases h : d = e
  · subst h; simp
  · rw [if_neg h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), ZeroMemClass.coe_zero]

lemma decompose_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → StdPoly m K) (d : ℕ) :
    (DirectSum.decompose (homPiece m K) (∑ i ∈ s, f i) d : StdPoly m K) =
      ∑ i ∈ s, (DirectSum.decompose (homPiece m K) (f i) d : StdPoly m K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add,
      DirectSum.add_apply, Submodule.coe_add, ih]

/-- 힐베르트 함수 `H_I(d) = finrank K (S_d ⧸ I_d)`. -/
noncomputable def hilbertFn (I : Ideal (StdPoly m K)) (d : ℕ) : ℕ :=
  Module.finrank K (homPiece m K d ⧸ idealPiece I d)

lemma hilbertFn_add_finrank_idealPiece (I : Ideal (StdPoly m K)) (d : ℕ) :
    hilbertFn I d + Module.finrank K (idealPiece I d) = Module.finrank K (homPiece m K d) :=
  Submodule.finrank_quotient_add_finrank (idealPiece I d)

lemma hilbertFn_antitone {I J : Ideal (StdPoly m K)} (hIJ : I ≤ J) (d : ℕ) :
    hilbertFn J d ≤ hilbertFn I d := by
  have hle : idealPiece I d ≤ idealPiece J d := fun x hx => hIJ hx
  have h1 := hilbertFn_add_finrank_idealPiece I d
  have h2 := hilbertFn_add_finrank_idealPiece J d
  have hfin : Module.finrank K (idealPiece I d) ≤ Module.finrank K (idealPiece J d) :=
    Submodule.finrank_mono hle
  omega

lemma hilbertFn_top (d : ℕ) : hilbertFn (⊤ : Ideal (StdPoly m K)) d = 0 := by
  have h1 := hilbertFn_add_finrank_idealPiece (⊤ : Ideal (StdPoly m K)) d
  have htop : idealPiece (⊤ : Ideal (StdPoly m K)) d = ⊤ := by
    ext x; simp [idealPiece]
  rw [htop, finrank_top] at h1
  omega

/-- 동차 아이디얼 `I`에 대해 차수 `D` 동차 다항식 `f`로 생성된 `I + (f)`는 동차 아이디얼이다. -/
lemma isHomIdeal_sup_span_singleton {I : Ideal (StdPoly m K)} (hI : IsHomIdeal I)
    {f : StdPoly m K} {D : ℕ} (hf : f.IsHomogeneous D) :
    IsHomIdeal (I ⊔ Ideal.span {f}) := by
  have hspan : IsHomIdeal (Ideal.span {f}) :=
    Ideal.homogeneous_span (homPiece m K) {f} (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨D, hf⟩)
  exact hI.sup hspan

/-- 동차 아이디얼 `I`와 차수 `D` 동차 다항식 `f`에 대한 콜론 아이디얼 `I : (f)`는 동차 아이디얼이다. -/
lemma isHomIdeal_colon_span_singleton {I : Ideal (StdPoly m K)} (hI : IsHomIdeal I)
    {f : StdPoly m K} {D : ℕ} (hf : f.IsHomogeneous D) :
    IsHomIdeal (I.colon (Ideal.span {f})) := by
  classical
  intro d x hx
  -- `x ∈ I : (f)` means `x * f ∈ I`.
  have hxf : x * f ∈ I := mem_colon_span_singleton.mp hx
  -- We need `homogeneousComponent d x ∈ I : (f)`, i.e., `homogeneousComponent d x * f ∈ I`.
  rw [mem_colon_span_singleton]
  have hcomp_eq : (DirectSum.decompose (homPiece m K) (x * f) (d + D) : StdPoly m K) =
      (DirectSum.decompose (homPiece m K) x d : StdPoly m K) * f := by
    -- Express `x` as sum of its homogeneous components `∑ i, x_i`.
    have hx_sum : x = ∑ i ∈ (DirectSum.decompose (homPiece m K) x).support,
        (DirectSum.decompose (homPiece m K) x i : StdPoly m K) :=
      (DirectSum.sum_support_decompose (homPiece m K) x).symm
    have hmul : x * f = ∑ i ∈ (DirectSum.decompose (homPiece m K) x).support,
        (DirectSum.decompose (homPiece m K) x i : StdPoly m K) * f := by
      conv_lhs => rw [hx_sum]
      rw [Finset.sum_mul]
    rw [hmul, decompose_finset_sum_apply]
    have hterm : ∀ i, (DirectSum.decompose (homPiece m K)
        ((DirectSum.decompose (homPiece m K) x i : StdPoly m K) * f) (d + D) : StdPoly m K) =
        if i = d then (DirectSum.decompose (homPiece m K) x d : StdPoly m K) * f else 0 := fun i => by
      have hhom : ((DirectSum.decompose (homPiece m K) x i : StdPoly m K) * f).IsHomogeneous (i + D) :=
        (DirectSum.decompose (homPiece m K) x i).2.mul hf
      rw [decompose_of_mem_apply hhom]
      by_cases hid : i = d
      · subst hid; simp
      · rw [if_neg (by omega), if_neg hid]
    simp_rw [hterm]
    by_cases hd : d ∈ (DirectSum.decompose (homPiece m K) x).support
    · simp [hd]
    · simp only [Finset.sum_ite_eq', hd, ↓reduceIte]
      have h0 : DirectSum.decompose (homPiece m K) x d = 0 := by
        rwa [DFinsupp.mem_support_iff, not_not] at hd
      simp [h0]
  have hmem : (DirectSum.decompose (homPiece m K) (x * f) (d + D) : StdPoly m K) ∈ I :=
    hI (d + D) hxf
  rwa [hcomp_eq] at hmem

/-- **핵심 보조정리 39A.1 (곱셈 완전열 힐베르트 항등식)**:
임의의 동차 아이디얼 `I`와 차수 `D` 동차 다항식 `f`에 대해 `d ≥ D`이면:
$$H_I(d) = H_{I + (f)}(d) + H_{I : (f)}(d - D).$$ -/
theorem hilbertFn_exact_mul {I : Ideal (StdPoly m K)} (hI : IsHomIdeal I)
    {f : StdPoly m K} {D : ℕ} (hf : f.IsHomogeneous D) {d : ℕ} (hd : D ≤ d) :
    hilbertFn I d = hilbertFn (I ⊔ Ideal.span {f}) d + hilbertFn (I.colon (Ideal.span {f})) (d - D) := by
  classical
  -- Define `K`-linear map `μ : S_{d - D} →ₗ[K] S_d ⧸ I_d` given by `g ↦ [g * f]`.
  let μ : homPiece m K (d - D) →ₗ[K] (homPiece m K d ⧸ idealPiece I d) :=
    { toFun := fun g =>
        Submodule.Quotient.mk ⟨g.1 * f, by
          have h := g.2.mul hf
          rwa [Nat.sub_add_cancel hd] at h⟩
      map_add' := fun g₁ g₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; simp [add_mul]
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; simp [smul_mul_assoc] }
  -- Step 1: `LinearMap.ker μ = idealPiece (I.colon (Ideal.span {f})) (d - D)`!
  have hker : LinearMap.ker μ = idealPiece (I.colon (Ideal.span {f})) (d - D) := by
    ext g
    simp only [LinearMap.mem_ker, μ, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.mk_eq_zero, mem_idealPiece, mem_colon_span_singleton]
  -- Step 2: `LinearMap.range μ` corresponds to `(I + (f))_d ⧸ I_d` inside `S_d ⧸ I_d`!
  -- More directly: define quotient map `π : (S_d ⧸ I_d) →ₗ[K] (S_d ⧸ (I + (f))_d)`!
  let π : (homPiece m K d ⧸ idealPiece I d) →ₗ[K]
      (homPiece m K d ⧸ idealPiece (I ⊔ Ideal.span {f}) d) :=
    Submodule.mapQ (idealPiece I d) (idealPiece (I ⊔ Ideal.span {f}) d) LinearMap.id
      (fun x hx => (le_sup_left : I ≤ I ⊔ Ideal.span {f}) hx)
  have hπ_surj : Function.Surjective π := by
    intro y
    rcases Submodule.Quotient.mk_surjective _ y with ⟨x, rfl⟩
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hπ_mk : ∀ y : homPiece m K d, π (Submodule.Quotient.mk y) = Submodule.Quotient.mk y := fun _ => rfl
  have hker_π : LinearMap.ker π = LinearMap.range μ := by
    ext q
    rcases Submodule.Quotient.mk_surjective _ q with ⟨x, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, hπ_mk,
      Submodule.Quotient.mk_eq_zero, mem_idealPiece]
    constructor
    · intro hx
      -- `x.1 ∈ I ⊔ Ideal.span {f}`, so `x.1 = a + b * f` with `a ∈ I`.
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨a, ha, r, hr, har⟩
      rw [Ideal.mem_span_singleton] at hr
      rcases hr with ⟨b, rfl⟩
      -- Take homogeneous component of degree `d` of `a + f * b = x.1`!
      let b_comp : homPiece m K (d - D) := DirectSum.decompose (homPiece m K) b (d - D)
      refine ⟨b_comp, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      -- Need `b_comp.1 * f - x.1 ∈ I`, i.e., `x.1 - b_comp.1 * f ∈ I`.
      -- Compute the degree `d` component of `x.1 = a + f * b`:
      have hx_comp : (DirectSum.decompose (homPiece m K) x.1 d : StdPoly m K) = x.1 := by
        rw [DirectSum.decompose_of_mem_same (homPiece m K) x.2]
      have hfb_comp : (DirectSum.decompose (homPiece m K) (f * b) d : StdPoly m K) = b_comp.1 * f := by
        have hb_sum : b = ∑ i ∈ (DirectSum.decompose (homPiece m K) b).support,
            (DirectSum.decompose (homPiece m K) b i : StdPoly m K) :=
          (DirectSum.sum_support_decompose (homPiece m K) b).symm
        have hmul : f * b = ∑ i ∈ (DirectSum.decompose (homPiece m K) b).support,
            (DirectSum.decompose (homPiece m K) b i : StdPoly m K) * f := by
          conv_lhs => rw [hb_sum, mul_comm, Finset.sum_mul]
        rw [hmul, decompose_finset_sum_apply]
        have hterm : ∀ i, (DirectSum.decompose (homPiece m K)
            ((DirectSum.decompose (homPiece m K) b i : StdPoly m K) * f) d : StdPoly m K) =
            if i = d - D then (DirectSum.decompose (homPiece m K) b (d - D) : StdPoly m K) * f else 0 := fun i => by
          have hhom : ((DirectSum.decompose (homPiece m K) b i : StdPoly m K) * f).IsHomogeneous (i + D) :=
            (DirectSum.decompose (homPiece m K) b i).2.mul hf
          rw [decompose_of_mem_apply hhom]
          by_cases hid : i = d - D
          · subst hid; simp [Nat.sub_add_cancel hd]
          · rw [if_neg (by omega), if_neg hid]
        simp_rw [hterm]
        by_cases hmem_sup : d - D ∈ (DirectSum.decompose (homPiece m K) b).support
        · simp [hmem_sup, b_comp]
        · simp only [Finset.sum_ite_eq', hmem_sup, ↓reduceIte]
          have h0 : b_comp = 0 := by
            dsimp only [b_comp]; rwa [DFinsupp.mem_support_iff, not_not] at hmem_sup
          simp [h0]
      have ha_comp : (DirectSum.decompose (homPiece m K) a d : StdPoly m K) ∈ I := hI d ha
      have hdecomp : x.1 = (DirectSum.decompose (homPiece m K) a d : StdPoly m K) + b_comp.1 * f := by
        rw [← hx_comp, ← har, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hfb_comp]
      change b_comp.1 * f - x.1 ∈ I
      have hneg : b_comp.1 * f - x.1 = -(DirectSum.decompose (homPiece m K) a d : StdPoly m K) := by
        rw [hdecomp]; ring
      rw [hneg]
      exact I.neg_mem ha_comp
    · rintro ⟨g, hg⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk x at hg
      rw [Submodule.Quotient.eq] at hg
      have hmemI : g.1 * f - x.1 ∈ I := hg
      have hx_eq : x.1 = -(g.1 * f - x.1) + f * g.1 := by ring
      rw [hx_eq]
      exact Ideal.add_mem _ ((le_sup_left : I ≤ I ⊔ Ideal.span {f}) (I.neg_mem hmemI))
        ((le_sup_right : Ideal.span {f} ≤ I ⊔ Ideal.span {f}) (Ideal.mem_span_singleton.mpr ⟨g.1, rfl⟩))
  -- Step 3: Rank-nullity on `μ` and `π`!
  have h1 := LinearMap.finrank_range_add_finrank_ker μ
  have h2 := LinearMap.finrank_range_add_finrank_ker π
  have hrange_π : LinearMap.range π = ⊤ := LinearMap.range_eq_top.mpr hπ_surj
  rw [hrange_π, finrank_top, hker_π] at h2
  rw [hker] at h1
  have h3 := hilbertFn_add_finrank_idealPiece (I.colon (Ideal.span {f})) (d - D)
  dsimp only [hilbertFn] at h2 h3 ⊢
  omega

/-- 특수 경우: `f`가 `S / I`의 비영인자이면 `H_{I + (f)}(d) + H_I(d - D) = H_I(d)`. -/
theorem hilbertFn_sup_nonZeroDivisor {I : Ideal (StdPoly m K)} (hI : IsHomIdeal I)
    {f : StdPoly m K} {D : ℕ} (hf : f.IsHomogeneous D)
    (hnzd : ∀ g, g * f ∈ I → g ∈ I) {d : ℕ} (hd : D ≤ d) :
    hilbertFn (I ⊔ Ideal.span {f}) d + hilbertFn I (d - D) = hilbertFn I d := by
  have hcol : I.colon (Ideal.span {f}) = I := by
    ext g
    rw [mem_colon_span_singleton]
    exact ⟨fun h => hnzd g h, fun h => I.mul_mem_right f h⟩
  have h := hilbertFn_exact_mul hI hf hd
  rw [hcol] at h
  omega

end HilbertFunction

/-! ## 2. 유리수 다항식 이산 역도함수 및 힐베르트-세르 다항식 정리 -/

section HilbertSerre

/-- 다항식 `P ∈ ℚ[X]`에 대해, `Q(n + 1) - Q(n) = P(n)` (`∀ n : ℕ`)을 만족하는 다항식 `Q ∈ ℚ[X]`가 존재한다!
(기저 `X^k`에 대한 귀납법 — 파스칼 이항전개 삼각행렬 역행렬!) -/
lemma exists_poly_diff_eq (P : Polynomial ℚ) :
    ∃ Q : Polynomial ℚ, ∀ n : ℕ, Q.eval ((n + 1 : ℕ) : ℚ) - Q.eval (n : ℚ) = P.eval (n : ℚ) := by
  -- Prove for all `d` by strong induction on `P.natDegree`:
  suffices h : ∀ d : ℕ, ∀ P : Polynomial ℚ, P.natDegree ≤ d →
      ∃ Q : Polynomial ℚ, ∀ n : ℕ, Q.eval ((n + 1 : ℕ) : ℚ) - Q.eval (n : ℚ) = P.eval (n : ℚ) from
    h P.natDegree P le_rfl
  intro d
  induction d with
  | zero =>
    intro P hP
    refine ⟨Polynomial.C (P.coeff 0) * Polynomial.X, fun n => ?_⟩
    have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)
    rw [hPeq]
    simp [Nat.cast_add]; ring
  | succ d ih =>
    intro P hP
    by_cases hdeg : P.natDegree ≤ d
    · exact ih P hdeg
    · have hdeq : P.natDegree = d + 1 := by omega
      let c : ℚ := P.coeff (d + 1)
      let Q_lead : Polynomial ℚ := Polynomial.C (c / ((d + 2 : ℕ) : ℚ)) * Polynomial.X ^ (d + 2)
      -- Let `R := P - (Q_lead(X + 1) - Q_lead(X))`. Then `R.natDegree ≤ d`!
      let diff_Q : Polynomial ℚ := Q_lead.comp (Polynomial.X + 1) - Q_lead
      have hdiff_eval : ∀ n : ℕ, diff_Q.eval (n : ℚ) =
          Q_lead.eval ((n + 1 : ℕ) : ℚ) - Q_lead.eval (n : ℚ) := fun n => by
        simp [diff_Q, Polynomial.eval_comp, Nat.cast_add]
      -- Compute coefficients of `diff_Q` of degree `≥ d + 1`:
      have hR_deg : (P - diff_Q).natDegree ≤ d := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [Polynomial.coeff_sub]
        have hQ_comp : diff_Q = Polynomial.C (c / ((d + 2 : ℕ) : ℚ)) *
            ((Polynomial.X + 1) ^ (d + 2) - Polynomial.X ^ (d + 2)) := by
          dsimp only [diff_Q, Q_lead]
          rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
          ring
        have hbinom : (Polynomial.X + (1 : Polynomial ℚ)) ^ (d + 2) - Polynomial.X ^ (d + 2) =
            ∑ j ∈ Finset.range (d + 2), Polynomial.C ((Nat.choose (d + 2) j : ℚ)) * Polynomial.X ^ j := by
          rw [add_pow, Finset.sum_range_succ]
          simp [mul_comm]
        rw [hQ_comp, hbinom, Finset.mul_sum]
        have hcoeff_sum : (∑ j ∈ Finset.range (d + 2),
            Polynomial.C (c / ((d + 2 : ℕ) : ℚ)) *
              (Polynomial.C ((Nat.choose (d + 2) j : ℚ)) * Polynomial.X ^ j)).coeff k =
            if k < d + 2 then c / ((d + 2 : ℕ) : ℚ) * (Nat.choose (d + 2) k : ℚ) else 0 := by
          rw [poly_finset_sum_coeff]
          have hterm : ∀ j, (Polynomial.C (c / ((d + 2 : ℕ) : ℚ)) *
              (Polynomial.C ((Nat.choose (d + 2) j : ℚ)) * Polynomial.X ^ j)).coeff k =
              if j = k then c / ((d + 2 : ℕ) : ℚ) * (Nat.choose (d + 2) j : ℚ) else 0 := fun j => by
            rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
            by_cases hjk : j = k
            · subst hjk; simp
            · rw [if_neg (Ne.symm hjk), if_neg hjk]
          simp_rw [hterm]
          by_cases hklt : k < d + 2
          · simp [hklt, Finset.mem_range.mpr hklt]
          · simp [hklt, Finset.mem_range]
        rw [hcoeff_sum]
        by_cases hk1 : k = d + 1
        · subst hk1
          have hlt : d + 1 < d + 2 := by omega
          rw [if_pos hlt]
          have hch : Nat.choose (d + 2) (d + 1) = d + 2 := Nat.choose_succ_self_right (d + 1)
          rw [hch]
          have hne : ((d + 2 : ℕ) : ℚ) ≠ 0 := by positivity
          dsimp only [c]; field_simp [hne]; ring
        · have hkgt : d + 1 < k := by omega
          have hP0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hnotlt : ¬ k < d + 2 := by omega
          rw [hP0, if_neg hnotlt, sub_zero]
      obtain ⟨Q_rem, hQ_rem⟩ := ih (P - diff_Q) hR_deg
      refine ⟨Q_lead + Q_rem, fun n => ?_⟩
      have h1 := hQ_rem n
      rw [Polynomial.eval_sub, hdiff_eval n] at h1
      simp only [Polynomial.eval_add]
      linarith

/-- 다항식 `P`가 `∀ d ≥ d₀, f(d + 1) - f(d) = P(d)`를 만족하면, `f(d)`도 `d ≥ d₀`에서 다항식이다! -/
lemma exists_poly_of_diff_eq {f : ℕ → ℚ} {P : Polynomial ℚ} {d₀ : ℕ}
    (hdiff : ∀ d ≥ d₀, f (d + 1) - f d = P.eval (d : ℚ)) :
    ∃ Q : Polynomial ℚ, ∀ d ≥ d₀, f d = Q.eval (d : ℚ) := by
  obtain ⟨Q₀, hQ₀⟩ := exists_poly_diff_eq P
  let C₀ : ℚ := f d₀ - Q₀.eval (d₀ : ℚ)
  refine ⟨Q₀ + Polynomial.C C₀, fun d hd => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => simp [C₀]
  | succ k ih =>
    have hstep := hdiff (d₀ + k) (by omega)
    have hq := hQ₀ (d₀ + k)
    have hih := ih (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_C] at hih ⊢
    rw [show d₀ + (k + 1) = (d₀ + k) + 1 by omega]
    linarith

/-- 동차 아이디얼 `I ≠ ⊤`가 소아이디얼이 아니면, `I`에 속하지 않는 두 동차 다항식 `f, g`가 존재하여 `f * g ∈ I`! -/
lemma exists_hom_mul_mem_of_not_isPrime {m : ℕ} {K : Type*} [Field K]
    {I : Ideal (StdPoly m K)} (hI : IsHomIdeal I) (hne : I ≠ ⊤) (hnp : ¬ I.IsPrime) :
    ∃ (df dg : ℕ) (f g : StdPoly m K),
      f.IsHomogeneous df ∧ g.IsHomogeneous dg ∧ f ∉ I ∧ g ∉ I ∧ f * g ∈ I := by
  classical
  by_contra hnone
  push Not at hnone
  apply hnp
  refine ⟨hne, fun {a b} hab => ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨ha, hb⟩
  -- Find the largest degree `da` (resp. `db`) whose homogeneous component of `a` (resp. `b`) is NOT in `I`!
  let sa := (DirectSum.decompose (homPiece m K) a).support.filter
    (fun i => (DirectSum.decompose (homPiece m K) a i : StdPoly m K) ∉ I)
  let sb := (DirectSum.decompose (homPiece m K) b).support.filter
    (fun j => (DirectSum.decompose (homPiece m K) b j : StdPoly m K) ∉ I)
  have hsa_ne : sa.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply ha
    rw [← DirectSum.sum_support_decompose (homPiece m K) a]
    refine Ideal.sum_mem I fun i hi => ?_
    by_contra hni
    have : i ∈ sa := Finset.mem_filter.mpr ⟨hi, hni⟩
    rw [hempty] at this; exact Finset.notMem_empty i this
  have hsb_ne : sb.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hb
    rw [← DirectSum.sum_support_decompose (homPiece m K) b]
    refine Ideal.sum_mem I fun j hj => ?_
    by_contra hnj
    have : j ∈ sb := Finset.mem_filter.mpr ⟨hj, hnj⟩
    rw [hempty] at this; exact Finset.notMem_empty j this
  let da := sa.max' hsa_ne
  let db := sb.max' hsb_ne
  have hda_mem : da ∈ sa := Finset.max'_mem sa hsa_ne
  have hdb_mem : db ∈ sb := Finset.max'_mem sb hsb_ne
  let fa : StdPoly m K := DirectSum.decompose (homPiece m K) a da
  let fb : StdPoly m K := DirectSum.decompose (homPiece m K) b db
  have hfa_nmem : fa ∉ I := (Finset.mem_filter.mp hda_mem).2
  have hfb_nmem : fb ∉ I := (Finset.mem_filter.mp hdb_mem).2
  -- Look at the degree `da + db` homogeneous component of `a * b ∈ I`!
  have hab_comp : (DirectSum.decompose (homPiece m K) (a * b) (da + db) : StdPoly m K) ∈ I :=
    hI (da + db) hab
  -- Expand `a * b` as double sum of homogeneous components:
  have hcomp_expand : (DirectSum.decompose (homPiece m K) (a * b) (da + db) : StdPoly m K) =
      ∑ i ∈ (DirectSum.decompose (homPiece m K) a).support,
        ∑ j ∈ (DirectSum.decompose (homPiece m K) b).support,
          if i + j = da + db then
            (DirectSum.decompose (homPiece m K) a i : StdPoly m K) *
              (DirectSum.decompose (homPiece m K) b j : StdPoly m K)
          else 0 := by
    have hmul : a * b = ∑ i ∈ (DirectSum.decompose (homPiece m K) a).support,
        ∑ j ∈ (DirectSum.decompose (homPiece m K) b).support,
          (DirectSum.decompose (homPiece m K) a i : StdPoly m K) *
            (DirectSum.decompose (homPiece m K) b j : StdPoly m K) := by
      conv_lhs =>
        rw [← DirectSum.sum_support_decompose (homPiece m K) a,
            ← DirectSum.sum_support_decompose (homPiece m K) b]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hmul, decompose_finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [decompose_finset_sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hhom : ((DirectSum.decompose (homPiece m K) a i : StdPoly m K) *
        (DirectSum.decompose (homPiece m K) b j : StdPoly m K)).IsHomogeneous (i + j) :=
      (DirectSum.decompose (homPiece m K) a i).2.mul (DirectSum.decompose (homPiece m K) b j).2
    exact decompose_of_mem_apply hhom
  -- Every term with `(i, j) ≠ (da, db)` and `i + j = da + db` lies in `I`!
  have hother : ∀ i ∈ (DirectSum.decompose (homPiece m K) a).support,
      ∀ j ∈ (DirectSum.decompose (homPiece m K) b).support,
        (i, j) ≠ (da, db) →
        (if i + j = da + db then
          (DirectSum.decompose (homPiece m K) a i : StdPoly m K) *
            (DirectSum.decompose (homPiece m K) b j : StdPoly m K)
        else 0) ∈ I := fun i hi j hj hne_pair => by
    split_ifs with hij
    · by_cases higt : da < i
      · have hni : i ∉ sa := fun h => not_lt_of_ge (Finset.le_max' sa i h) higt
        have hmem : (DirectSum.decompose (homPiece m K) a i : StdPoly m K) ∈ I := by
          by_contra h; exact hni (Finset.mem_filter.mpr ⟨hi, h⟩)
        exact I.mul_mem_right _ hmem
      · have hjgt : db < j := by
          by_contra hle
          have hi_eq : i = da := by omega
          have hj_eq : j = db := by omega
          exact hne_pair (Prod.ext hi_eq hj_eq)
        have hnj : j ∉ sb := fun h => not_lt_of_ge (Finset.le_max' sb j h) hjgt
        have hmem : (DirectSum.decompose (homPiece m K) b j : StdPoly m K) ∈ I := by
          by_contra h; exact hnj (Finset.mem_filter.mpr ⟨hj, h⟩)
        exact I.mul_mem_left _ hmem
    · exact I.zero_mem
  -- Subtract all other terms to get `fa * fb ∈ I`!
  have hfafb : fa * fb ∈ I := by
    let term := fun p : ℕ × ℕ =>
      if p.1 + p.2 = da + db then
        (DirectSum.decompose (homPiece m K) a p.1 : StdPoly m K) *
          (DirectSum.decompose (homPiece m K) b p.2 : StdPoly m K)
      else 0
    have hsum_prod : (DirectSum.decompose (homPiece m K) (a * b) (da + db) : StdPoly m K) =
        ∑ p ∈ (DirectSum.decompose (homPiece m K) a).support ×ˢ
            (DirectSum.decompose (homPiece m K) b).support, term p := by
      rw [hcomp_expand, Finset.sum_product]
    have hpair_mem : (da, db) ∈ (DirectSum.decompose (homPiece m K) a).support ×ˢ
        (DirectSum.decompose (homPiece m K) b).support :=
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hda_mem).1, (Finset.mem_filter.mp hdb_mem).1⟩
    rw [hsum_prod, ← Finset.add_sum_erase _ _ hpair_mem] at hab_comp
    have herase_mem : ∑ p ∈ ((DirectSum.decompose (homPiece m K) a).support ×ˢ
        (DirectSum.decompose (homPiece m K) b).support).erase (da, db), term p ∈ I := by
      refine Ideal.sum_mem I fun p hp => ?_
      rcases Finset.mem_erase.mp hp with ⟨hne_p, hmem_p⟩
      rcases Finset.mem_product.mp hmem_p with ⟨hp1, hp2⟩
      exact hother p.1 hp1 p.2 hp2 hne_p
    have hterm_eq : term (da, db) = fa * fb := by simp [term, fa, fb]
    have hsub := I.sub_mem hab_comp herase_mem
    simpa [hterm_eq] using hsub
  exact hnone da db fa fb (DirectSum.decompose (homPiece m K) a da).2
    (DirectSum.decompose (homPiece m K) b db).2 hfa_nmem hfb_nmem hfafb

/-- **핵심 정리 39A.2 (힐베르트-세르 다항식 존재 정리 — 순수 뇌터 귀납법!)**:
임의의 체 `K` 위의 `m`변수 다항식환의 임의의 동차 아이디얼 `I`에 대해,
유리수 다항식 `P : Polynomial ℚ`와 자연수 `d₀ : ℕ`이 존재하여
`∀ d ≥ d₀, (hilbertFn I d : ℚ) = P.eval (d : ℚ)`! -/
theorem exists_hilbert_poly_of_homogeneous {m : ℕ} {K : Type*} [Field K]
    (I : Ideal (StdPoly m K)) (hI : IsHomIdeal I) :
    ∃ (P : Polynomial ℚ) (d₀ : ℕ), ∀ d ≥ d₀, (hilbertFn I d : ℚ) = P.eval (d : ℚ) := by
  -- Noetherian well-founded induction on `I` with relation `>`!
  have hwf : WellFounded (fun a b : Ideal (StdPoly m K) => b < a) :=
    IsNoetherian.wf (R := StdPoly m K) (M := StdPoly m K) inferInstance
  induction I using WellFounded.induction hwf with
  | h I ih =>
    by_cases htop : I = ⊤
    · subst htop
      refine ⟨0, 0, fun d _ => by simp [hilbertFn_top]⟩
    · by_cases hprime : I.IsPrime
      · by_cases hallX : ∀ i : Fin m, MvPolynomial.X i ∈ I
        · -- Every monomial of degree `d ≥ 1` lies in `I`, so `hilbertFn I d = 0` for `d ≥ 1`!
          refine ⟨0, 1, fun d hd => ?_⟩
          have hpiece_top : idealPiece I d = ⊤ := by
            ext ⟨p, hp⟩
            simp only [mem_idealPiece, Submodule.mem_top, iff_true]
            rw [MvPolynomial.as_sum p]
            refine Ideal.sum_mem I fun s hs => ?_
            have hdeg : s.degree = d := degree_eq_of_isHomogeneous hp hs
            have hne0 : s ≠ 0 := by
              intro h0
              have : s.degree = 0 := by simp [h0, Finsupp.degree]
              omega
            obtain ⟨i, hi⟩ : ∃ i : Fin m, 0 < s i := by
              by_contra h0; push Not at h0
              apply hne0; ext j; exact Nat.eq_zero_of_le_zero (h0 j)
            have hs_eq : s = Finsupp.single i 1 + (s - Finsupp.single i 1) := by
              ext j
              simp only [Finsupp.add_apply, Finsupp.tsub_apply]
              by_cases hj : j = i
              · subst hj; simp [Nat.add_sub_cancel' hi]
              · simp [Finsupp.single_apply, hj, Ne.symm hj]
            have hmon : MvPolynomial.monomial s (p.coeff s) =
                MvPolynomial.X i * MvPolynomial.monomial (s - Finsupp.single i 1) (p.coeff s) := by
              rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← hs_eq]
            rw [hmon]
            exact I.mul_mem_right _ (hallX i)
          have h1 := hilbertFn_add_finrank_idealPiece I d
          rw [hpiece_top, finrank_top] at h1
          have h0 : hilbertFn I d = 0 := by omega
          simp [h0]
        · -- Pick `i : Fin m` with `X i ∉ I`! Since `I` is prime, `X i` is a non-zerodivisor mod `I`!
          push Not at hallX
          rcases hallX with ⟨i, hi⟩
          have hXi_hom : (MvPolynomial.X i : StdPoly m K).IsHomogeneous 1 :=
            MvPolynomial.isHomogeneous_X K i
          have hnzd : ∀ g, g * MvPolynomial.X i ∈ I → g ∈ I := fun g hg =>
            (hprime.mem_or_mem hg).resolve_right hi
          let J := I ⊔ Ideal.span {MvPolynomial.X i}
          have hIJ_lt : I < J := lt_of_le_of_ne le_sup_left fun heq =>
            hi (heq ▸ (le_sup_right : Ideal.span {MvPolynomial.X i} ≤ J)
              (Ideal.subset_span (Set.mem_singleton _)))
          have hJ_hom : IsHomIdeal J := isHomIdeal_sup_span_singleton hI hXi_hom
          obtain ⟨P_J, d₀, hPJ⟩ := ih J hIJ_lt hJ_hom
          have hdiff : ∀ d ≥ d₀, (hilbertFn I (d + 1) : ℚ) - (hilbertFn I d : ℚ) =
              (P_J.comp (Polynomial.X + 1)).eval (d : ℚ) := fun d hd => by
            have hex := hilbertFn_sup_nonZeroDivisor hI hXi_hom hnzd (d := d + 1) (by omega)
            have hex_q : (hilbertFn J (d + 1) : ℚ) + (hilbertFn I d : ℚ) = (hilbertFn I (d + 1) : ℚ) := by
              exact_mod_cast hex
            have hp := hPJ (d + 1) (by omega)
            simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
            rw [show ((d : ℚ) + 1) = ((d + 1 : ℕ) : ℚ) by push_cast; ring, ← hp]
            linarith
          obtain ⟨Q, hQ⟩ := exists_poly_of_diff_eq (f := fun d => (hilbertFn I d : ℚ)) hdiff
          exact ⟨Q, d₀, hQ⟩
      · -- `I` is NOT prime and `I ≠ ⊤`: pick homogeneous `f, g ∉ I` with `f * g ∈ I`!
        obtain ⟨df, dg, f, g, hf, _, hf_nmem, hg_nmem, hfg⟩ :=
          exists_hom_mul_mem_of_not_isPrime hI htop hprime
        let J₁ := I ⊔ Ideal.span {f}
        let J₂ := I.colon (Ideal.span {f})
        have hIJ₁ : I < J₁ := lt_of_le_of_ne le_sup_left fun heq =>
          hf_nmem (heq ▸ (le_sup_right : Ideal.span {f} ≤ J₁)
            (Ideal.subset_span (Set.mem_singleton _)))
        have hIJ₂ : I < J₂ := lt_of_le_of_ne (fun x hx => mem_colon_span_singleton.mpr (I.mul_mem_right f hx))
          fun heq => hg_nmem (heq ▸ mem_colon_span_singleton.mpr (by rwa [mul_comm]))
        obtain ⟨P₁, d₁, hP₁⟩ := ih J₁ hIJ₁ (isHomIdeal_sup_span_singleton hI hf)
        obtain ⟨P₂, d₂, hP₂⟩ := ih J₂ hIJ₂ (isHomIdeal_colon_span_singleton hI hf)
        let P_sum : Polynomial ℚ := P₁ + P₂.comp (Polynomial.X - Polynomial.C (df : ℚ))
        refine ⟨P_sum, max d₁ (d₂ + df), fun d hd => ?_⟩
        have hd_ge_df : df ≤ d := by omega
        have hex := hilbertFn_exact_mul hI hf hd_ge_df
        have hex_q : (hilbertFn I d : ℚ) = (hilbertFn J₁ d : ℚ) + (hilbertFn J₂ (d - df) : ℚ) := by
          exact_mod_cast hex
        rw [hex_q, hP₁ d (by omega), hP₂ (d - df) (by omega)]
        simp only [P_sum, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        congr 2
        rw [Nat.cast_sub hd_ge_df]

/-- 유리수 다항식 `P`의 차수 `≤ k`이고 `d^k` 계수 `≤ C`임을 뜻하는 보조 술어. -/
def PolyLeadingBound (P : Polynomial ℚ) (k : ℕ) (C : ℚ) : Prop :=
  P.natDegree ≤ k ∧ P.coeff k ≤ C

/-- `P(d) ≤ Q(d)`가 충분히 큰 모든 `d : ℕ`에 대해 성립하고 `Q`가 `(k, C)` 상계를 가지면,
`P`도 `(k, C)` 상계를 갖는다! (단, `P(d) ≥ 0`인 경우!) -/
lemma polyLeadingBound_of_eventually_le {P Q : Polynomial ℚ} {k : ℕ} {C : ℚ}
    (hQ : PolyLeadingBound Q k C)
    (hnn : ∃ d₀ : ℕ, ∀ d ≥ d₀, 0 ≤ P.eval (d : ℚ))
    (hle : ∃ d₁ : ℕ, ∀ d ≥ d₁, P.eval (d : ℚ) ≤ Q.eval (d : ℚ)) :
    PolyLeadingBound P k C := by
  rcases hnn with ⟨d₀, hd₀⟩
  rcases hle with ⟨d₁, hd₁⟩
  -- Key helper: any nonzero polynomial `R : Polynomial ℚ` with `R.leadingCoeff > 0` is eventually `> 0`!
  have hev_pos : ∀ R : Polynomial ℚ, 0 < R.leadingCoeff →
      ∃ N : ℕ, ∀ d ≥ N, 0 < R.eval (d : ℚ) := fun R hR => by
    have hR0 : R ≠ 0 := by intro h; simp [h] at hR
    let deg := R.natDegree
    let lc := R.leadingCoeff
    let S : ℚ := ∑ i ∈ Finset.range deg, |R.coeff i|
    let N : ℕ := ⌈S / lc⌉₊ + 2
    refine ⟨N, fun d hd => ?_⟩
    have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hS_lt : S < lc * (d : ℚ) := by
      have h1 : S / lc < (d : ℚ) := by
        have := Nat.le_ceil (S / lc)
        have hN : (⌈S / lc⌉₊ : ℚ) + 2 ≤ (d : ℚ) := by exact_mod_cast hd
        linarith
      linarith [(div_lt_iff₀ hR).mp h1]
    have hlow : ∑ i ∈ Finset.range deg, R.coeff i * (d : ℚ) ^ i ≥ -S * (d : ℚ) ^ (deg - 1) := by
      have h1 : ∀ i ∈ Finset.range deg,
          -(|R.coeff i| * (d : ℚ) ^ (deg - 1)) ≤ R.coeff i * (d : ℚ) ^ i := fun i hi => by
        have hilt : i < deg := Finset.mem_range.mp hi
        have hpow : (d : ℚ) ^ i ≤ (d : ℚ) ^ (deg - 1) := pow_le_pow_right₀ hd1 (by omega)
        have habs : -|R.coeff i| ≤ R.coeff i := neg_abs_le _
        have hmul : -(|R.coeff i| * (d : ℚ) ^ (deg - 1)) ≤ -(|R.coeff i| * (d : ℚ) ^ i) := by
          nlinarith [abs_nonneg (R.coeff i)]
        have hmul2 : -(|R.coeff i| * (d : ℚ) ^ i) ≤ R.coeff i * (d : ℚ) ^ i := by
          have hpow_nn : (0 : ℚ) ≤ (d : ℚ) ^ i := pow_nonneg (by linarith) i
          have := mul_le_mul_of_nonneg_right habs hpow_nn
          linarith
        linarith
      calc ∑ i ∈ Finset.range deg, R.coeff i * (d : ℚ) ^ i
          ≥ ∑ i ∈ Finset.range deg, -(|R.coeff i| * (d : ℚ) ^ (deg - 1)) :=
            Finset.sum_le_sum h1
        _ = -S * (d : ℚ) ^ (deg - 1) := by
            rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
    have heval : R.eval (d : ℚ) =
        lc * (d : ℚ) ^ deg + ∑ i ∈ Finset.range deg, R.coeff i * (d : ℚ) ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    rw [heval]
    by_cases hdeg0 : deg = 0
    · rw [hdeg0, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
      exact hR
    · have hpow_split : (d : ℚ) ^ deg = (d : ℚ) * (d : ℚ) ^ (deg - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow_split]
      have hpos_pow : (0 : ℚ) < (d : ℚ) ^ (deg - 1) := pow_pos (by linarith) _
      nlinarith
  -- Step 1: Prove `P.natDegree ≤ k`.
  have hP_deg : P.natDegree ≤ k := by
    by_contra hgt
    push Not at hgt
    have hP0 : P ≠ 0 := by intro h; simp [h] at hgt
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlc_pos : 0 < P.leadingCoeff := by
      rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
      · obtain ⟨N, hN⟩ := hev_pos (-P) (by simp [hneg])
        have h1 := hN (max N d₀) (le_max_left _ _)
        have h2 := hd₀ (max N d₀) (le_max_right _ _)
        rw [Polynomial.eval_neg] at h1; linarith
      · exact hpos
    -- Then `P - Q` has leadingCoeff `= P.leadingCoeff > 0` since `Q.natDegree ≤ k < P.natDegree`!
    have hPQ_deg : (P - Q).natDegree = P.natDegree :=
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (lt_of_le_of_lt hQ.1 hgt)
    have hPQ_lc : (P - Q).leadingCoeff = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hPQ_deg, Polynomial.coeff_sub,
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ.1 hgt), sub_zero]
      rfl
    obtain ⟨N, hN⟩ := hev_pos (P - Q) (by rw [hPQ_lc]; exact hlc_pos)
    have h1 := hN (max N d₁) (le_max_left _ _)
    have h2 := hd₁ (max N d₁) (le_max_right _ _)
    rw [Polynomial.eval_sub] at h1; linarith
  -- Step 2: Prove `P.coeff k ≤ C` (actually `P.coeff k ≤ Q.coeff k ≤ C`).
  have hP_coeff : P.coeff k ≤ Q.coeff k := by
    by_contra hgt
    push Not at hgt
    have hR_deg : (P - Q).natDegree = k := by
      apply le_antisymm
      · exact le_trans (Polynomial.natDegree_sub_le P Q) (max_le hP_deg hQ.1)
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_sub]; linarith)
    have hR_lc : 0 < (P - Q).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hR_deg, Polynomial.coeff_sub]; linarith
    obtain ⟨N, hN⟩ := hev_pos (P - Q) hR_lc
    have h1 := hN (max N d₁) (le_max_left _ _)
    have h2 := hd₁ (max N d₁) (le_max_right _ _)
    rw [Polynomial.eval_sub] at h1; linarith
  exact ⟨hP_deg, le_trans hP_coeff hQ.2⟩

/-- 차수 `≤ k + 1`, `X^{k+1}` 계수 `≤ C`인 다항식 `P`의 `D`-차분 `P(X) - P(X - D)`는
차수 `≤ k`, `X^k` 계수 `≤ (k + 1) * D * C`이다! -/
lemma polyLeadingBound_diff_step {P : Polynomial ℚ} {k D : ℕ} {C : ℚ}
    (hP : PolyLeadingBound P (k + 1) C) :
    PolyLeadingBound (P - P.comp (Polynomial.X - Polynomial.C (D : ℚ))) k
      (((k + 1 : ℕ) : ℚ) * (D : ℚ) * C) := by
  let Q := P - P.comp (Polynomial.X - Polynomial.C (D : ℚ))
  -- Expand `P = ∑ j ∈ range (k + 2), P.coeff j * X^j`:
  have hP_sum : P = ∑ j ∈ Finset.range (k + 2), Polynomial.C (P.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' (p := P) (n := k + 2) (Nat.lt_succ_of_le hP.1)
  have hQ_eq : Q = ∑ j ∈ Finset.range (k + 2),
      Polynomial.C (P.coeff j) * (Polynomial.X ^ j - (Polynomial.X - Polynomial.C (D : ℚ)) ^ j) := by
    dsimp only [Q]
    conv_lhs => rw [hP_sum]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    ring
  -- Helper for coefficient of `(X - C D)^j`:
  have hsub_pow_coeff : ∀ (j r : ℕ),
      ((Polynomial.X - Polynomial.C (D : ℚ)) ^ j).coeff r =
        if r ≤ j then (-(D : ℚ)) ^ (j - r) * (j.choose r : ℚ) else 0 := fun j r => by
    rw [show (Polynomial.X - Polynomial.C (D : ℚ)) = Polynomial.X + Polynomial.C (-(D : ℚ)) by
      rw [Polynomial.C_neg]; ring, add_pow, poly_finset_sum_coeff]
    have ht : ∀ i, (Polynomial.X ^ i * (Polynomial.C (-(D : ℚ))) ^ (j - i) *
        (j.choose i : Polynomial ℚ)).coeff r =
        if i = r then (-(D : ℚ)) ^ (j - i) * (j.choose i : ℚ) else 0 := fun i => by
      have hrew : Polynomial.X ^ i * (Polynomial.C (-(D : ℚ))) ^ (j - i) * (j.choose i : Polynomial ℚ) =
          Polynomial.C ((-(D : ℚ)) ^ (j - i) * (j.choose i : ℚ)) * Polynomial.X ^ i := by
        rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul]; ring
      rw [hrew, Polynomial.coeff_C_mul_X_pow]
      by_cases hir : i = r
      · subst hir; simp
      · rw [if_neg (Ne.symm hir), if_neg hir]
    simp_rw [ht]
    by_cases hrle : r ≤ j
    · simp [hrle, Finset.mem_range.mpr (Nat.lt_succ_of_le hrle)]
    · simp [hrle, Finset.mem_range, Nat.lt_succ_iff]
  -- For each `j ≤ k + 1`, compute `X^j - (X - D)^j`:
  have hterm_deg : ∀ j ∈ Finset.range (k + 2),
      (Polynomial.X ^ j - (Polynomial.X - Polynomial.C (D : ℚ)) ^ j).natDegree ≤ k := fun j hj => by
    have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro r hr
    rw [Polynomial.coeff_sub, hsub_pow_coeff j r]
    have h1 : (Polynomial.X ^ j : Polynomial ℚ).coeff r = if r = j then 1 else 0 :=
      Polynomial.coeff_X_pow j r
    rw [h1]
    by_cases hrj : r = j
    · subst hrj; simp
    · have hnotle : ¬ r ≤ j := by omega
      rw [if_neg hrj, if_neg hnotle, sub_zero]
  have hQ_deg : Q.natDegree ≤ k := by
    rw [hQ_eq]
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le k, fun j hj => ?_⟩
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hterm_deg j hj)
  have hQ_coeff : Q.coeff k = P.coeff (k + 1) * (((k + 1 : ℕ) : ℚ) * (D : ℚ)) := by
    rw [hQ_eq, poly_finset_sum_coeff, Finset.sum_range_succ]
    have hlow0 : ∑ j ∈ Finset.range (k + 1),
        (Polynomial.C (P.coeff j) *
          (Polynomial.X ^ j - (Polynomial.X - Polynomial.C (D : ℚ)) ^ j)).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, hsub_pow_coeff j k]
      have h1 : (Polynomial.X ^ j : Polynomial ℚ).coeff k = if k = j then 1 else 0 :=
        Polynomial.coeff_X_pow j k
      rw [h1]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hnot : ¬ k ≤ j := by omega
        rw [if_neg hkj, if_neg hnot, sub_zero, mul_zero]
    rw [hlow0, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub, hsub_pow_coeff (k + 1) k]
    have hX0 : (Polynomial.X ^ (k + 1) : Polynomial ℚ).coeff k = 0 := by
      rw [Polynomial.coeff_X_pow]; simp [Nat.ne_of_lt (Nat.lt_succ_self k)]
    have hch : (k + 1).choose k = k + 1 := Nat.choose_succ_self_right k
    rw [hX0, if_pos (Nat.le_succ k), Nat.add_sub_cancel_left, pow_one, hch]
    ring
  refine ⟨hQ_deg, ?_⟩
  rw [hQ_coeff]
  have hfac_nn : (0 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) * (D : ℚ) := by positivity
  nlinarith [hP.2]

end HilbertSerre

/-! ## 3. 동차 준소분해 및 비영인자 격상 보조정리 -/

section HomPrimaryDecomp

variable {m : ℕ} {K : Type*} [Field K]

/-- 준소 아이디얼 `q`의 동차 핵 `q.homogeneousCore` 역시 동차 준소 아이디얼이다! -/
lemma homogeneousCore_isPrimary {q : Ideal (StdPoly m K)} (hq : q.IsPrimary) :
    (q.homogeneousCore (homPiece m K)).toIdeal.IsPrimary := by
  classical
  let q_star : Ideal (StdPoly m K) := (q.homogeneousCore (homPiece m K)).toIdeal
  have hq_star_hom : IsHomIdeal q_star := (q.homogeneousCore (homPiece m K)).isHomogeneous
  have hne : q_star ≠ ⊤ := by
    intro htop
    have h1_star : (1 : StdPoly m K) ∈ q_star := by rw [htop]; exact Submodule.mem_top
    have h1 : (1 : StdPoly m K) ∈ q :=
      Ideal.toIdeal_homogeneousCore_le (homPiece m K) q h1_star
    exact hq.1 (Ideal.eq_top_of_isUnit_mem q h1 isUnit_one)
  rw [Ideal.isPrimary_iff]
  refine ⟨hne, fun {a b} hab => ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨ha, hb_rad⟩
  -- Pick the largest degree `da` of a homogeneous component of `a` NOT in `q_star`,
  -- and the largest degree `db` of a homogeneous component of `b` NOT in `q_star.radical`!
  let sa := (DirectSum.decompose (homPiece m K) a).support.filter
    (fun i => (DirectSum.decompose (homPiece m K) a i : StdPoly m K) ∉ q_star)
  let sb := (DirectSum.decompose (homPiece m K) b).support.filter
    (fun j => (DirectSum.decompose (homPiece m K) b j : StdPoly m K) ∉ q_star.radical)
  have hsa_ne : sa.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply ha; rw [← DirectSum.sum_support_decompose (homPiece m K) a]
    refine Ideal.sum_mem q_star fun i hi => ?_
    by_contra h; exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨hi, h⟩)
  have hsb_ne : sb.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hb_rad; rw [← DirectSum.sum_support_decompose (homPiece m K) b]
    refine Ideal.sum_mem q_star.radical fun j hj => ?_
    by_contra h; exact Finset.notMem_empty j (hemp ▸ Finset.mem_filter.mpr ⟨hj, h⟩)
  let da := sa.max' hsa_ne
  let db := sb.max' hsb_ne
  let fa : StdPoly m K := DirectSum.decompose (homPiece m K) a da
  let fb : StdPoly m K := DirectSum.decompose (homPiece m K) b db
  have hfa_nmem : fa ∉ q_star := (Finset.mem_filter.mp (Finset.max'_mem sa hsa_ne)).2
  have hfb_nrad : fb ∉ q_star.radical := (Finset.mem_filter.mp (Finset.max'_mem sb hsb_ne)).2
  -- Key observation: for homogeneous `x`, `x ∈ q_star ↔ x ∈ q` and `x ∈ q_star.radical ↔ x ∈ q.radical`!
  have hfa_nq : fa ∉ q := fun h =>
    hfa_nmem (Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨da, (DirectSum.decompose (homPiece m K) a da).2⟩ h)
  have hfb_nqrad : fb ∉ q.radical := fun h => by
    rcases h with ⟨e, he⟩
    have hpow_hom : (fb ^ e).IsHomogeneous (e * db) := by
      simpa [mul_comm] using (DirectSum.decompose (homPiece m K) b db).2.pow e
    exact hfb_nrad ⟨e, Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨e * db, hpow_hom⟩ he⟩
  -- Truncate `a` and `b` by subtracting components already in `q_star` / `q_star.radical`:
  -- Take `b_hi = ∑_{j > db} b_j ∈ q_star.radical`, so `b_hi^E ∈ q_star` for some `E ≥ 1`!
  -- Actually simpler: multiply `a` by `(∑_{j ≤ db} b_j)` and take the top degree `da + db` component!
  let a_lo : StdPoly m K := ∑ i ∈ (DirectSum.decompose (homPiece m K) a).support.filter (· ≤ da),
    (DirectSum.decompose (homPiece m K) a i : StdPoly m K)
  let a_hi : StdPoly m K := ∑ i ∈ (DirectSum.decompose (homPiece m K) a).support.filter (da < ·),
    (DirectSum.decompose (homPiece m K) a i : StdPoly m K)
  let b_lo : StdPoly m K := ∑ j ∈ (DirectSum.decompose (homPiece m K) b).support.filter (· ≤ db),
    (DirectSum.decompose (homPiece m K) b j : StdPoly m K)
  let b_hi : StdPoly m K := ∑ j ∈ (DirectSum.decompose (homPiece m K) b).support.filter (db < ·),
    (DirectSum.decompose (homPiece m K) b j : StdPoly m K)
  have ha_split : a = a_lo + a_hi := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (homPiece m K) a]
    rw [← Finset.sum_filter_add_sum_filter_not _ (· ≤ da)]
    congr 1; refine Finset.sum_congr (by ext i; simp [not_le]) fun _ _ => rfl
  have hb_split : b = b_lo + b_hi := by
    conv_lhs => rw [← DirectSum.sum_support_decompose (homPiece m K) b]
    rw [← Finset.sum_filter_add_sum_filter_not _ (· ≤ db)]
    congr 1; refine Finset.sum_congr (by ext j; simp [not_le]) fun _ _ => rfl
  have ha_hi_mem : a_hi ∈ q_star := by
    refine Ideal.sum_mem q_star fun i hi => ?_
    rcases Finset.mem_filter.mp hi with ⟨hisup, higt⟩
    by_contra hni
    exact not_lt_of_ge (Finset.le_max' sa i (Finset.mem_filter.mpr ⟨hisup, hni⟩)) higt
  have hb_hi_rad : b_hi ∈ q_star.radical := by
    refine Ideal.sum_mem q_star.radical fun j hj => ?_
    rcases Finset.mem_filter.mp hj with ⟨hjsup, hjgt⟩
    by_contra hnj
    exact not_lt_of_ge (Finset.le_max' sb j (Finset.mem_filter.mpr ⟨hjsup, hnj⟩)) hjgt
  rcases hb_hi_rad with ⟨E, hE⟩
  -- Since `a * b ∈ q_star` and `a_hi ∈ q_star`, `a_lo * b ∈ q_star`!
  have halob : a_lo * b ∈ q_star := by
    have h1 : a_lo * b = a * b - a_hi * b := by rw [ha_split]; ring
    rw [h1]; exact q_star.sub_mem hab (q_star.mul_mem_right b ha_hi_mem)
  -- Raise `b_lo = b - b_hi` to power `E` (Wait: `a_lo * b_lo^E ∈ q_star`! Because `b_lo^E ≡ (-b_hi)^E (mod b)`!)
  -- Even cleaner: `b_lo^E = (b - b_hi)^E ∈ (b) + (b_hi^E)` so `a_lo * b_lo^E ∈ q_star`!
  have halobE : a_lo * b_lo ^ E ∈ q_star := by
    have hrew : b_lo ^ E = (b + (-b_hi)) ^ E := by rw [hb_split]; ring
    rw [hrew, add_pow, Finset.mul_sum]
    refine Ideal.sum_mem q_star fun k hk => ?_
    by_cases hk0 : k = 0
    · subst hk0
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hneg : (-b_hi) ^ E = (-1 : StdPoly m K) ^ E * b_hi ^ E := by rw [← mul_pow]; simp
      rw [hneg]
      exact q_star.mul_mem_left _ (q_star.mul_mem_left _ hE)
    · have hpow : b ^ k = b * b ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow]
      have heq : a_lo * (b * b ^ (k - 1) * (-b_hi) ^ (E - k) * (E.choose k : StdPoly m K)) =
          (a_lo * b) * (b ^ (k - 1) * (-b_hi) ^ (E - k) * (E.choose k : StdPoly m K)) := by ring
      rw [heq]
      exact q_star.mul_mem_right _ halob
  -- Now look at the TOP homogeneous component of degree `da + E * db` of `a_lo * b_lo ^ E ∈ q_star`!
  -- Every component of `a_lo` has degree `≤ da` (with degree `da` component = `fa`),
  -- and every component of `b_lo` has degree `≤ db` (with degree `db` component = `fb`).
  -- Hence the degree `da + E * db` component of `a_lo * b_lo ^ E` is EXACTLY `fa * fb ^ E`!
  have htop_comp : ∀ (p q₁ : StdPoly m K) (dp dq : ℕ),
      (∀ i ∈ (DirectSum.decompose (homPiece m K) p).support, i ≤ dp) →
      (∀ j ∈ (DirectSum.decompose (homPiece m K) q₁).support, j ≤ dq) →
      (DirectSum.decompose (homPiece m K) (p * q₁) (dp + dq) : StdPoly m K) =
        (DirectSum.decompose (homPiece m K) p dp : StdPoly m K) *
          (DirectSum.decompose (homPiece m K) q₁ dq : StdPoly m K) := fun p q₁ dp dq hp hq₁ => by
    have hmul : p * q₁ = ∑ i ∈ (DirectSum.decompose (homPiece m K) p).support,
        ∑ j ∈ (DirectSum.decompose (homPiece m K) q₁).support,
          (DirectSum.decompose (homPiece m K) p i : StdPoly m K) *
            (DirectSum.decompose (homPiece m K) q₁ j : StdPoly m K) := by
      conv_lhs =>
        rw [← DirectSum.sum_support_decompose (homPiece m K) p,
            ← DirectSum.sum_support_decompose (homPiece m K) q₁]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hmul, decompose_finset_sum_apply]
    have hstep : ∀ i ∈ (DirectSum.decompose (homPiece m K) p).support,
        (DirectSum.decompose (homPiece m K)
          (∑ j ∈ (DirectSum.decompose (homPiece m K) q₁).support,
            (DirectSum.decompose (homPiece m K) p i : StdPoly m K) *
              (DirectSum.decompose (homPiece m K) q₁ j : StdPoly m K)) (dp + dq) : StdPoly m K) =
        if i = dp then
          (DirectSum.decompose (homPiece m K) p dp : StdPoly m K) *
            (DirectSum.decompose (homPiece m K) q₁ dq : StdPoly m K)
        else 0 := fun i hi => by
      rw [decompose_finset_sum_apply]
      have hinner : ∀ j ∈ (DirectSum.decompose (homPiece m K) q₁).support,
          (DirectSum.decompose (homPiece m K)
            ((DirectSum.decompose (homPiece m K) p i : StdPoly m K) *
              (DirectSum.decompose (homPiece m K) q₁ j : StdPoly m K)) (dp + dq) : StdPoly m K) =
          if i = dp ∧ j = dq then
            (DirectSum.decompose (homPiece m K) p dp : StdPoly m K) *
              (DirectSum.decompose (homPiece m K) q₁ dq : StdPoly m K)
          else 0 := fun j hj => by
        have hhom := (DirectSum.decompose (homPiece m K) p i).2.mul
          (DirectSum.decompose (homPiece m K) q₁ j).2
        rw [decompose_of_mem_apply hhom]
        have hile := hp i hi
        have hjle := hq₁ j hj
        by_cases h1 : i = dp ∧ j = dq
        · rcases h1 with ⟨rfl, rfl⟩; simp
        · rw [if_neg (by omega), if_neg h1]
      rw [Finset.sum_congr rfl hinner]
      split_ifs with hid
      · subst hid
        simp only [true_and]
        by_cases hdq : dq ∈ (DirectSum.decompose (homPiece m K) q₁).support
        · simp [hdq]
        · simp only [Finset.sum_ite_eq', hdq, ↓reduceIte]
          have h0 : DirectSum.decompose (homPiece m K) q₁ dq = 0 := by
            rwa [DFinsupp.mem_support_iff, not_not] at hdq
          simp [h0]
      · simp [hid]
    rw [Finset.sum_congr rfl hstep]
    by_cases hdp : dp ∈ (DirectSum.decompose (homPiece m K) p).support
    · simp [hdp]
    · simp only [Finset.sum_ite_eq', hdp, ↓reduceIte]
      have h0 : DirectSum.decompose (homPiece m K) p dp = 0 := by
        rwa [DFinsupp.mem_support_iff, not_not] at hdp
      simp [h0]
  have hsup_mul : ∀ (p q₁ : StdPoly m K) (dp dq : ℕ),
      (∀ i ∈ (DirectSum.decompose (homPiece m K) p).support, i ≤ dp) →
      (∀ j ∈ (DirectSum.decompose (homPiece m K) q₁).support, j ≤ dq) →
      ∀ k ∈ (DirectSum.decompose (homPiece m K) (p * q₁)).support, k ≤ dp + dq := fun p q₁ dp dq hp hq₁ k hk => by
    by_contra hgt
    push Not at hgt
    have h0 : (DirectSum.decompose (homPiece m K) (p * q₁) k : StdPoly m K) = 0 := by
      have hmul : p * q₁ = ∑ i ∈ (DirectSum.decompose (homPiece m K) p).support,
          ∑ j ∈ (DirectSum.decompose (homPiece m K) q₁).support,
            (DirectSum.decompose (homPiece m K) p i : StdPoly m K) *
              (DirectSum.decompose (homPiece m K) q₁ j : StdPoly m K) := by
        conv_lhs =>
          rw [← DirectSum.sum_support_decompose (homPiece m K) p,
              ← DirectSum.sum_support_decompose (homPiece m K) q₁]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hmul, decompose_finset_sum_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [decompose_finset_sum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hhom := (DirectSum.decompose (homPiece m K) p i).2.mul
        (DirectSum.decompose (homPiece m K) q₁ j).2
      rw [decompose_of_mem_apply hhom, if_neg (by have := hp i hi; have := hq₁ j hj; omega)]
    exact (DFinsupp.mem_support_iff.mp hk) (Subtype.ext h0)
  have ha_lo_deg : ∀ i ∈ (DirectSum.decompose (homPiece m K) a_lo).support, i ≤ da := fun i hi => by
    by_contra hgt; push Not at hgt
    have h0 : (DirectSum.decompose (homPiece m K) a_lo i : StdPoly m K) = 0 := by
      dsimp only [a_lo]; rw [decompose_finset_sum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjle := (Finset.mem_filter.mp hj).2
      rw [decompose_of_mem_apply (DirectSum.decompose (homPiece m K) a j).2, if_neg (by omega)]
    exact (DFinsupp.mem_support_iff.mp hi) (Subtype.ext h0)
  have hb_lo_deg : ∀ j ∈ (DirectSum.decompose (homPiece m K) b_lo).support, j ≤ db := fun j hj => by
    by_contra hgt; push Not at hgt
    have h0 : (DirectSum.decompose (homPiece m K) b_lo j : StdPoly m K) = 0 := by
      dsimp only [b_lo]; rw [decompose_finset_sum_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hile := (Finset.mem_filter.mp hi).2
      rw [decompose_of_mem_apply (DirectSum.decompose (homPiece m K) b i).2, if_neg (by omega)]
    exact (DFinsupp.mem_support_iff.mp hj) (Subtype.ext h0)
  have ha_lo_top : (DirectSum.decompose (homPiece m K) a_lo da : StdPoly m K) = fa := by
    dsimp only [a_lo, fa]
    rw [decompose_finset_sum_apply]
    have ht : ∀ i ∈ (DirectSum.decompose (homPiece m K) a).support.filter (· ≤ da),
        (DirectSum.decompose (homPiece m K) (DirectSum.decompose (homPiece m K) a i : StdPoly m K) da : StdPoly m K) =
        if i = da then (DirectSum.decompose (homPiece m K) a da : StdPoly m K) else 0 := fun i _ => by
      rw [decompose_of_mem_apply (DirectSum.decompose (homPiece m K) a i).2]
      by_cases h : i = da
      · subst h; rfl
      · rw [if_neg h, if_neg h]
    rw [Finset.sum_congr rfl ht]
    have hda_sup : da ∈ (DirectSum.decompose (homPiece m K) a).support :=
      (Finset.mem_filter.mp (Finset.max'_mem sa hsa_ne)).1
    have hda_mem : da ∈ (DirectSum.decompose (homPiece m K) a).support.filter (· ≤ da) :=
      Finset.mem_filter.mpr ⟨hda_sup, le_rfl⟩
    rw [Finset.sum_ite_eq', if_pos hda_mem]
  have hb_lo_top : (DirectSum.decompose (homPiece m K) b_lo db : StdPoly m K) = fb := by
    dsimp only [b_lo, fb]
    rw [decompose_finset_sum_apply]
    have ht : ∀ j ∈ (DirectSum.decompose (homPiece m K) b).support.filter (· ≤ db),
        (DirectSum.decompose (homPiece m K) (DirectSum.decompose (homPiece m K) b j : StdPoly m K) db : StdPoly m K) =
        if j = db then (DirectSum.decompose (homPiece m K) b db : StdPoly m K) else 0 := fun j _ => by
      rw [decompose_of_mem_apply (DirectSum.decompose (homPiece m K) b j).2]
      by_cases h : j = db
      · subst h; rfl
      · rw [if_neg h, if_neg h]
    rw [Finset.sum_congr rfl ht]
    have hdb_sup : db ∈ (DirectSum.decompose (homPiece m K) b).support :=
      (Finset.mem_filter.mp (Finset.max'_mem sb hsb_ne)).1
    have hdb_mem : db ∈ (DirectSum.decompose (homPiece m K) b).support.filter (· ≤ db) :=
      Finset.mem_filter.mpr ⟨hdb_sup, le_rfl⟩
    rw [Finset.sum_ite_eq', if_pos hdb_mem]
  -- By induction on `t`, `b_lo^t` has support `≤ t * db` and degree `t * db` component `= fb^t`!
  have hb_pow : ∀ t : ℕ,
      (∀ k ∈ (DirectSum.decompose (homPiece m K) (b_lo ^ t)).support, k ≤ t * db) ∧
      (DirectSum.decompose (homPiece m K) (b_lo ^ t) (t * db) : StdPoly m K) = fb ^ t := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun k hk => ?_, ?_⟩
      · have h1 : (1 : StdPoly m K).IsHomogeneous 0 := MvPolynomial.isHomogeneous_one (Fin m) K
        have hdec := DirectSum.decompose_of_mem (homPiece m K) h1
        by_contra hgt; push Not at hgt
        have h0 : DirectSum.decompose (homPiece m K) (1 : StdPoly m K) k = 0 := by
          rw [hdec]; exact DirectSum.of_eq_of_ne _ _ _ (by omega)
        exact (DFinsupp.mem_support_iff.mp hk) h0
      · have h1 : (1 : StdPoly m K).IsHomogeneous 0 := MvPolynomial.isHomogeneous_one (Fin m) K
        rw [pow_zero, zero_mul, pow_zero, decompose_of_mem_apply h1, if_pos rfl]
    | succ t ih =>
      rw [pow_succ, Nat.succ_mul]
      refine ⟨hsup_mul _ _ _ _ ih.1 hb_lo_deg, ?_⟩
      rw [htop_comp _ _ _ _ ih.1 hb_lo_deg, ih.2, hb_lo_top, pow_succ]
  have hcomp_prod : (DirectSum.decompose (homPiece m K) (a_lo * b_lo ^ E) (da + E * db) : StdPoly m K) =
      fa * fb ^ E := by
    rw [htop_comp _ _ _ _ ha_lo_deg (hb_pow E).1, ha_lo_top, (hb_pow E).2]
  have hfafbE : fa * fb ^ E ∈ q_star := by
    rw [← hcomp_prod]; exact hq_star_hom (da + E * db) halobE
  have hfafbE_q : fa * fb ^ E ∈ q := Ideal.toIdeal_homogeneousCore_le (homPiece m K) q hfafbE
  rcases (Ideal.isPrimary_iff.mp hq).2 hfafbE_q with h1 | h2
  · exact hfa_nq h1
  · rcases h2 with ⟨e, he⟩
    rw [← pow_mul] at he
    exact hfb_nqrad ⟨E * e, he⟩

/-- **동차 준소분해 정리**: 임의의 동차 아이디얼 `I`는 유한 개의 동차 준소 아이디얼의 교집합이다! -/
theorem exists_homogeneous_primary_decomposition {I : Ideal (StdPoly m K)} (hI : IsHomIdeal I) :
    ∃ t : Finset (Ideal (StdPoly m K)),
      t.inf id = I ∧ ∀ q ∈ t, IsHomIdeal q ∧ q.IsPrimary := by
  classical
  obtain ⟨s, hs_inf, hs_prim⟩ := Submodule.isLasker (R := StdPoly m K) (M := StdPoly m K) I
  let toCore : Ideal (StdPoly m K) → Ideal (StdPoly m K) :=
    fun q => (q.homogeneousCore (homPiece m K)).toIdeal
  refine ⟨s.image toCore, ?_, ?_⟩
  · apply le_antisymm
    · -- `⋂ q* ≤ ⋂ q = I`
      calc (s.image toCore).inf id
          ≤ s.inf id := by
            rw [Finset.le_inf_iff]
            intro q hq
            exact le_trans (Finset.inf_le (Finset.mem_image_of_mem toCore hq))
              (Ideal.toIdeal_homogeneousCore_le (homPiece m K) q)
        _ = I := hs_inf
    · -- `I ≤ q*` for each `q ∈ s` since `I` is homogeneous and `I ≤ q`!
      rw [Finset.le_inf_iff]
      intro q' hq'
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      have hIq : I ≤ q := hs_inf ▸ Finset.inf_le hq
      have hmono := Ideal.homogeneousCore_mono (homPiece m K) hIq
      have heq := hI.toIdeal_homogeneousCore_eq_self
      exact heq ▸ hmono
  · intro q' hq'
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    exact ⟨(q.homogeneousCore (homPiece m K)).isHomogeneous, homogeneousCore_isPrimary (hs_prim hq)⟩

/-- **핵심 정리 39A.3 (비영인자 격상 보조정리 — `exists_homogeneous_sup_nonZeroDivisor`)**:
동차 아이디얼 `I`, 동차 다항식 `f`, 그리고 소아이디얼 유한집합 `M`에 대해,
**모든 `𝔪 ∈ M`에서 `f`가 국소환 `(S / I)_𝔪`의 비영인자**라면
(즉 `∀ 𝔪 ∈ M, ∀ x, (∃ t ∉ 𝔪, t * (x * f) ∈ I) → ∃ s ∉ 𝔪, s * x ∈ I`),
동차 아이디얼 `I'`가 존재하여:
1. `I ≤ I'`,
2. `f`는 `S / I'`의 전역 비영인자 (`∀ g, g * f ∈ I' → g ∈ I'`),
3. 모든 `𝔪 ∈ M`에 대해 `∃ s ∉ 𝔪, ∀ x ∈ I', s * x ∈ I` (국소화 불변!). -/
theorem exists_homogeneous_sup_nonZeroDivisor {I : Ideal (StdPoly m K)} (hI : IsHomIdeal I)
    {f : StdPoly m K} {M : Finset (Ideal (StdPoly m K))}
    (hM_prime : ∀ 𝔪 ∈ M, 𝔪.IsPrime)
    (hnzd_loc : ∀ 𝔪 ∈ M, ∀ x : StdPoly m K,
      (∃ t ∉ 𝔪, t * (x * f) ∈ I) → ∃ s ∉ 𝔪, s * x ∈ I) :
    ∃ I' : Ideal (StdPoly m K),
      IsHomIdeal I' ∧ I ≤ I' ∧
      (∀ g, g * f ∈ I' → g ∈ I') ∧
      (∀ 𝔪 ∈ M, ∃ s ∉ 𝔪, ∀ x ∈ I', s * x ∈ I) := by
  classical
  obtain ⟨t0, ht0_inf, ht0_prop⟩ := exists_homogeneous_primary_decomposition hI
  -- Shrink `t0` to an irredundant finite primary decomposition `t ⊆ t0` by induction on `t0.card`!
  have hex_irred : ∀ n : ℕ, ∀ u : Finset (Ideal (StdPoly m K)), u.card ≤ n →
      u.inf id = I → (∀ q ∈ u, IsHomIdeal q ∧ q.IsPrimary) →
      ∃ t : Finset (Ideal (StdPoly m K)), t.inf id = I ∧
        (∀ q ∈ t, IsHomIdeal q ∧ q.IsPrimary) ∧
        (∀ q ∈ t, ¬ (t.erase q).inf id ≤ q) := by
    intro n
    induction n with
    | zero =>
      intro u hu hinf hprop
      have hu0 : u = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hu)
      exact ⟨u, hinf, hprop, fun q hq => by simp [hu0] at hq⟩
    | succ n' ihn =>
      intro u hu hinf hprop
      by_cases hirr : ∀ q ∈ u, ¬ (u.erase q).inf id ≤ q
      · exact ⟨u, hinf, hprop, hirr⟩
      · push Not at hirr
        rcases hirr with ⟨q, hq, hle⟩
        have hinf' : (u.erase q).inf id = I := by
          rw [← hinf]
          apply le_antisymm
          · rw [Finset.le_inf_iff]
            intro r hr
            by_cases hrq : r = q
            · subst hrq; exact hle
            · exact Finset.inf_le (Finset.mem_erase.mpr ⟨hrq, hr⟩)
          · exact Finset.inf_mono (Finset.erase_subset q u)
        have hcard' : (u.erase q).card ≤ n' := by
          have := Finset.card_erase_lt_of_mem hq; omega
        exact ihn (u.erase q) hcard' hinf' (fun r hr => hprop r (Finset.mem_of_mem_erase hr))
  obtain ⟨t, ht_inf, ht_prop, ht_irred⟩ := hex_irred t0.card t0 le_rfl ht0_inf ht0_prop
  let t_good := t.filter fun q => f ∉ q.radical
  let t_bad := t.filter fun q => f ∈ q.radical
  let I' : Ideal (StdPoly m K) := t_good.inf id
  have hI'_hom : IsHomIdeal I' := by
    intro d x hx
    rw [show I' = t_good.inf id from rfl, Submodule.mem_finsetInf] at hx ⊢
    intro q hq
    exact (ht_prop q (Finset.mem_filter.mp hq).1).1 d (hx q hq)
  have hI_le : I ≤ I' := by
    rw [← ht_inf]
    exact Finset.inf_mono (Finset.filter_subset _ t)
  have hnzd : ∀ g, g * f ∈ I' → g ∈ I' := fun g hgf => by
    rw [show I' = t_good.inf id from rfl, Submodule.mem_finsetInf] at hgf ⊢
    intro q hq
    have hq_mem : q ∈ t := (Finset.mem_filter.mp hq).1
    have hf_nrad : f ∉ q.radical := (Finset.mem_filter.mp hq).2
    have hq_prim := (ht_prop q hq_mem).2
    exact ((Ideal.isPrimary_iff.mp hq_prim).2 (hgf q hq)).resolve_right hf_nrad
  have hloc : ∀ 𝔪 ∈ M, ∃ s ∉ 𝔪, ∀ x ∈ I', s * x ∈ I := fun 𝔪 h𝔪 => by
    -- For every `q ∈ t_bad`, `¬ (q.radical ≤ 𝔪)` because `t` is irredundant and `f` is locally nzd at `𝔪`!
    have hex_s : ∀ q ∈ t_bad, ∃ s : StdPoly m K, s ∈ q ∧ s ∉ 𝔪 := fun q hq => by
      have hq_t : q ∈ t := (Finset.mem_filter.mp hq).1
      have hf_rad : f ∈ q.radical := (Finset.mem_filter.mp hq).2
      have hq_prim := (ht_prop q hq_t).2
      have hnotle : ¬ q.radical ≤ 𝔪 := by
        intro hle
        -- By irredundancy, pick `x ∈ (t.erase q).inf id \ q`!
        have hex_x : ∃ x : StdPoly m K, x ∈ (t.erase q).inf id ∧ x ∉ q :=
          SetLike.not_le_iff_exists.mp (ht_irred q hq_t)
        rcases hex_x with ⟨x, hx_other, hx_nq⟩
        -- Since `f ∈ q.radical`, `∃ e, f^e ∈ q`, so `∃ e, x * f^e ∈ q`; pick minimal such `e₀ ≥ 1`!
        rcases hf_rad with ⟨e_f, hef⟩
        have hex_e : ∃ e : ℕ, x * f ^ e ∈ q := ⟨e_f, q.mul_mem_left x hef⟩
        let e₀ : ℕ := Nat.find hex_e
        have he₀_mem : x * f ^ e₀ ∈ q := Nat.find_spec hex_e
        have he₀_pos : 1 ≤ e₀ := by
          by_contra h0
          have he0 : e₀ = 0 := by omega
          rw [he0, pow_zero, mul_one] at he₀_mem
          exact hx_nq he₀_mem
        let x' : StdPoly m K := x * f ^ (e₀ - 1)
        have hx'_nq : x' ∉ q := Nat.find_min hex_e (by omega : e₀ - 1 < e₀)
        have hx'f_I : x' * f ∈ I := by
          rw [← ht_inf, Submodule.mem_finsetInf]
          intro r hr
          by_cases hrq : r = q
          · subst hrq
            have hpow : x' * f = x * f ^ e₀ := by
              dsimp only [x']; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he₀_pos]
            rw [hpow]; exact he₀_mem
          · have hxr : x ∈ r := (Submodule.mem_finsetInf.mp hx_other) r (Finset.mem_erase.mpr ⟨hrq, hr⟩)
            dsimp only [x']; rw [mul_assoc]
            exact r.mul_mem_right _ hxr
        have h1_nm : (1 : StdPoly m K) ∉ 𝔪 := fun h1 =>
          (hM_prime 𝔪 h𝔪).ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1 isUnit_one)
        obtain ⟨s, hs_nm, hsx'⟩ := hnzd_loc 𝔪 h𝔪 x' ⟨1, h1_nm, by simpa using hx'f_I⟩
        have hsx'_q : x' * s ∈ q := by
          rw [mul_comm]; exact (ht_inf ▸ Finset.inf_le hq_t) hsx'
        rcases (Ideal.isPrimary_iff.mp hq_prim).2 hsx'_q with hx'_q | hs_rad
        · exact hx'_nq hx'_q
        · exact hs_nm (hle hs_rad)
      rw [SetLike.not_le_iff_exists] at hnotle
      rcases hnotle with ⟨r, hr_rad, hr_nm⟩
      rcases hr_rad with ⟨e, he⟩
      exact ⟨r ^ e, he, fun hmem => hr_nm ((hM_prime 𝔪 h𝔪).mem_of_pow_mem e hmem)⟩
    choose s_fn hs_fn using hex_s
    let s : StdPoly m K := ∏ q ∈ t_bad.attach, s_fn q.1 q.2
    have hs_nm : s ∉ 𝔪 := by
      have hprod_nm : ∀ u : Finset {q // q ∈ t_bad}, (∏ q ∈ u, s_fn q.1 q.2) ∉ 𝔪 := by
        intro u
        induction u using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty]
          exact fun h1 => (hM_prime 𝔪 h𝔪).ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1 isUnit_one)
        | insert a u ha ih =>
          rw [Finset.prod_insert ha]
          intro hmul
          rcases (hM_prime 𝔪 h𝔪).mem_or_mem hmul with h1 | h2
          · exact (hs_fn a.1 a.2).2 h1
          · exact ih h2
      exact hprod_nm t_bad.attach
    refine ⟨s, hs_nm, fun x hx => ?_⟩
    rw [← ht_inf, Submodule.mem_finsetInf]
    intro q hq
    by_cases hfg : f ∈ q.radical
    · have hqb : q ∈ t_bad := Finset.mem_filter.mpr ⟨hq, hfg⟩
      have hdvd : s_fn q hqb ∣ s :=
        Finset.dvd_prod_of_mem (fun a : {q // q ∈ t_bad} => s_fn a.1 a.2) (Finset.mem_attach t_bad ⟨q, hqb⟩)
      rcases hdvd with ⟨u, hu⟩
      rw [hu, mul_assoc]
      exact q.mul_mem_right _ (hs_fn q hqb).1
    · have hqg : q ∈ t_good := Finset.mem_filter.mpr ⟨hq, hfg⟩
      rw [show I' = t_good.inf id from rfl, Submodule.mem_finsetInf] at hx
      exact q.mul_mem_left s (hx q hqg)
  exact ⟨I', hI'_hom, hI_le, hnzd, hloc⟩

end HomPrimaryDecomp

/-! ## 4. 토러스 사영폐포 `torusIdeal r ⊆ K[Y_0, X_0, ..., X_{r-1}, Z_0, ..., Z_{r-1}]`와 Bézout 상계 -/

section TorusBezout

variable {K : Type*} [Field K]

/-- `2*r + 1`개 변수 중 `Y_0 = 0`, `X_i = i + 1`, `Z_i = r + 1 + i` (`0 ≤ i < r`). -/
def varY0 (r : ℕ) : Fin (2 * r + 1) := ⟨0, by omega⟩
def varX (r : ℕ) (i : Fin r) : Fin (2 * r + 1) := ⟨i.val + 1, by omega⟩
def varZ (r : ℕ) (i : Fin r) : Fin (2 * r + 1) := ⟨r + 1 + i.val, by omega⟩

/-- 토러스 사영폐포의 `i`번째 이차 방정식 `X_i * Z_i - Y_0^2`. -/
noncomputable def torusQuad (r : ℕ) (K : Type*) [CommRing K] (i : Fin r) :
    StdPoly (2 * r + 1) K :=
  MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i) - MvPolynomial.X (varY0 r) ^ 2

lemma torusQuad_isHomogeneous (r : ℕ) (i : Fin r) :
    (torusQuad r K i).IsHomogeneous 2 := by
  dsimp only [torusQuad]
  have h1 : (MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i) : StdPoly (2 * r + 1) K).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X K _).mul (MvPolynomial.isHomogeneous_X K _)
  have h2 : (MvPolynomial.X (varY0 r) ^ 2 : StdPoly (2 * r + 1) K).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X K (varY0 r)).pow 2
  exact h1.sub h2

/-- 처음 `k`개의 이차 방정식으로 생성된 부분 아이디얼 `I_k = (X_0 Z_0 - Y_0^2, ..., X_{k-1} Z_{k-1} - Y_0^2)`. -/
noncomputable def torusPartialIdeal (r : ℕ) (K : Type*) [CommRing K] (k : ℕ) :
    Ideal (StdPoly (2 * r + 1) K) :=
  Ideal.span { p | ∃ i : Fin r, i.val < k ∧ p = torusQuad r K i }

/-- 전체 토러스 사영폐포 아이디얼 `torusIdeal r = (X_0 Z_0 - Y_0^2, ..., X_{r-1} Z_{r-1} - Y_0^2)`. -/
noncomputable def torusIdeal (r : ℕ) (K : Type*) [CommRing K] :
    Ideal (StdPoly (2 * r + 1) K) :=
  torusPartialIdeal r K r

lemma torusPartialIdeal_zero (r : ℕ) : torusPartialIdeal r K 0 = ⊥ := by
  simp [torusPartialIdeal]

lemma torusPartialIdeal_succ {r k : ℕ} (hk : k < r) :
    torusPartialIdeal r K (k + 1) =
      torusPartialIdeal r K k ⊔ Ideal.span {torusQuad r K ⟨k, hk⟩} := by
  rw [torusPartialIdeal, torusPartialIdeal, ← Ideal.span_union]
  congr 1; ext p
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hik : i.val < k
    · exact Or.inl ⟨i, hik, rfl⟩
    · have heq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
      exact Or.inr (by rw [heq])
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨⟨k, hk⟩, show k < k + 1 by omega, rfl⟩

lemma torusPartialIdeal_isHomIdeal (r k : ℕ) : IsHomIdeal (torusPartialIdeal r K k) := by
  refine Ideal.homogeneous_span (homPiece (2 * r + 1) K) _ ?_
  rintro p ⟨i, _, rfl⟩
  exact ⟨2, torusQuad_isHomogeneous r i⟩

lemma torusIdeal_isHomIdeal (r : ℕ) : IsHomIdeal (torusIdeal r K) :=
  torusPartialIdeal_isHomIdeal r r

/-- 핵심 정규열 보조정리: `X_k Z_k - Y_0^2`는 `S / torusPartialIdeal r K k`의 비영인자이다!
(증명: 변수 `X_k`에 대한 일변수 다항식 표현 `MvPolynomial.optionEquivLeft` — 이전 생성원들은
`X_k`와 `Z_k`를 전혀 포함하지 않으므로, `X_k` 최고차항 계수 비교만으로 즉시 귀결!) -/
lemma torusQuad_nonZeroDivisor {r k : ℕ} (hk : k < r) :
    ∀ g : StdPoly (2 * r + 1) K,
      g * torusQuad r K ⟨k, hk⟩ ∈ torusPartialIdeal r K k →
      g ∈ torusPartialIdeal r K k := by
  -- Use `e : Fin (2 * r + 1) ≃ Option {j : Fin (2 * r + 1) // j ≠ varX r ⟨k, hk⟩}`!
  -- Actually even simpler: evaluate `Z_k ↦ 1`? No, work with degree in `X_k` directly using
  -- `MvPolynomial.finSuccEquiv` or `Polynomial` coefficients in `varX r ⟨k, hk⟩`!
  -- Cleanest 15-line proof: use `MvPolynomial.equiv` splitting off `v := varX r ⟨k, hk⟩`
  -- AND `w := varZ r ⟨k, hk⟩`! Better yet, ONLY split off `v := varX r ⟨k, hk⟩`!
  -- In `R[X_v]` where `R = K[other variables]`:
  -- `torusQuad = Z_k * X_v - Y_0^2` (linear in `X_v`, leading coeff `Z_k`!).
  -- And `I_k` is extended from an ideal `I_k^0 ⊆ R` (does NOT involve `X_v` OR `Z_k`!),
  -- AND `Z_k` is a variable of `R` NOT appearing in `I_k^0`, so `Z_k` is a non-zerodivisor on `R / I_k^0`!
  -- Therefore `Z_k * X_v - Y_0^2` has leading coefficient `Z_k` (nzd in `R / I_k^0`), so it is nzd in `(R / I_k^0)[X_v]`!
  let vx := varX r ⟨k, hk⟩
  let vz := varZ r ⟨k, hk⟩
  have hvxz : vx ≠ vz := by
    intro h; have := congrArg Fin.val h; dsimp only [vx, vz, varX, varZ] at this; omega
  -- Helper: any single variable `u` not appearing in any generator of an ideal `J` is a nzd mod `J`!
  -- Even simpler: prove directly by strong induction on `g.degreeOf vx`!
  -- Wait: if `g = ∑_t c_t X_v^t`, `c_t` free of `X_v`, and `g * (Z_k X_v - Y_0^2) ∈ I_k`:
  -- Since `I_k` is generated by polynomials free of `X_v`, a polynomial `h ∈ I_k` iff EVERY `X_v`-coefficient of `h` lies in `I_k`!
  -- Let's prove THAT 5-line lemma for ANY variable `u` not appearing in `I_k`'s generators!
  -- Let's define the 1-variable extraction map `splitVar u : StdPoly (2 * r + 1) K ≃ₐ[K] Polynomial (MvPolynomial {j // j ≠ u} K)`!
  let splitVar (u : Fin (2 * r + 1)) :
      StdPoly (2 * r + 1) K ≃ₐ[K] Polynomial (MvPolynomial {j : Fin (2 * r + 1) // j ≠ u} K) :=
    (MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe u).symm).trans (MvPolynomial.optionEquivLeft K _)
  -- Step A: For `u ∈ {vx, vz}`, `I_k` is generated by `Polynomial.C '' G_u`!
  have hgen_free : ∀ (u : Fin (2 * r + 1)),
      (∀ i : Fin r, i.val < k → varX r i ≠ u ∧ varZ r i ≠ u ∧ varY0 r ≠ u) →
      ∀ p ∈ torusPartialIdeal r K k, ∀ t : ℕ,
        (splitVar u).symm (Polynomial.C ((splitVar u p).coeff t)) ∈ torusPartialIdeal r K k := by
    intro u hu
    -- Define the sub-ideal `J_u` in `MvPolynomial {j // j ≠ u} K` of the same generators!
    let mkGen : {i : Fin r // i.val < k} → MvPolynomial {j : Fin (2 * r + 1) // j ≠ u} K :=
      fun ⟨i, hi⟩ =>
        MvPolynomial.X ⟨varX r i, (hu i hi).1⟩ * MvPolynomial.X ⟨varZ r i, (hu i hi).2.1⟩ -
        MvPolynomial.X ⟨varY0 r, (hu i hi).2.2⟩ ^ 2
    let J_u : Ideal (MvPolynomial {j : Fin (2 * r + 1) // j ≠ u} K) :=
      Ideal.span (Set.range mkGen)
    have hsplit_gen : ∀ i : Fin r, ∀ hi : i.val < k,
        splitVar u (torusQuad r K i) = Polynomial.C (mkGen ⟨i, hi⟩) := fun i hi => by
      have hX : ∀ (j : Fin (2 * r + 1)) (hj : j ≠ u),
          splitVar u (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X ⟨j, hj⟩) := fun j hj => by
        dsimp only [splitVar]
        rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        have hopt : (Equiv.optionSubtypeNe u).symm j = some ⟨j, hj⟩ := by
          apply (Equiv.optionSubtypeNe u).injective
          simp [Equiv.optionSubtypeNe]
        rw [hopt, MvPolynomial.optionEquivLeft_X_some]
      dsimp only [torusQuad, mkGen]
      rw [map_sub, map_mul, map_pow, hX _ (hu i hi).1, hX _ (hu i hi).2.1, hX _ (hu i hi).2.2]
      simp
    -- Show `p ∈ torusPartialIdeal r K k → ∀ t, (splitVar u p).coeff t ∈ J_u`!
    have hmem_Ju : ∀ p ∈ torusPartialIdeal r K k, ∀ t : ℕ, (splitVar u p).coeff t ∈ J_u := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro q ⟨i, hi, rfl⟩ t
        rw [hsplit_gen i hi, Polynomial.coeff_C]
        split_ifs
        · exact Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩
        · exact J_u.zero_mem
      · intro t; simp [J_u.zero_mem]
      · intro x y _ _ hx hy t; rw [map_add, Polynomial.coeff_add]; exact J_u.add_mem (hx t) (hy t)
      · intro a x _ hx t
        rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
        refine Ideal.sum_mem J_u fun ij _ => J_u.mul_mem_left _ (hx ij.2)
    -- And `c ∈ J_u → (splitVar u).symm (Polynomial.C c) ∈ torusPartialIdeal r K k`!
    have hback : ∀ c ∈ J_u, (splitVar u).symm (Polynomial.C c) ∈ torusPartialIdeal r K k := by
      intro c hc
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
      · rintro _ ⟨⟨i, hi⟩, rfl⟩
        rw [← hsplit_gen i hi, AlgEquiv.symm_apply_apply]
        exact Ideal.subset_span ⟨i, hi, rfl⟩
      · simp [(torusPartialIdeal r K k).zero_mem]
      · intro x y _ _ hx hy; rw [map_add, map_add]; exact (torusPartialIdeal r K k).add_mem hx hy
      · intro a x _ hx
        rw [smul_eq_mul, map_mul, map_mul]
        exact (torusPartialIdeal r K k).mul_mem_left _ hx
    intro p hp t
    exact hback _ (hmem_Ju p hp t)
  -- Check `vx` and `vz` are both free of all earlier generators:
  have hvx_free : ∀ i : Fin r, i.val < k → varX r i ≠ vx ∧ varZ r i ≠ vx ∧ varY0 r ≠ vx := fun i hi => by
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only [vx, varX, varZ, varY0] at this; omega)
  have hvz_free : ∀ i : Fin r, i.val < k → varX r i ≠ vz ∧ varZ r i ≠ vz ∧ varY0 r ≠ vz := fun i hi => by
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg Fin.val h; dsimp only [vz, varX, varZ, varY0] at this; omega)
  -- Step B: `MvPolynomial.X vz` is a non-zerodivisor mod `torusPartialIdeal r K k`!
  have hvz_nzd : ∀ h : StdPoly (2 * r + 1) K,
      h * MvPolynomial.X vz ∈ torusPartialIdeal r K k → h ∈ torusPartialIdeal r K k := fun h hh => by
    have hXz : splitVar vz (MvPolynomial.X vz) = Polynomial.X := by
      dsimp only [splitVar]
      rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      have hopt : (Equiv.optionSubtypeNe vz).symm vz = none := by
        apply (Equiv.optionSubtypeNe vz).injective; simp [Equiv.optionSubtypeNe]
      rw [hopt, MvPolynomial.optionEquivLeft_X_none]
    have hcoeff_h : ∀ t : ℕ, (splitVar vz).symm (Polynomial.C ((splitVar vz h).coeff t)) ∈
        torusPartialIdeal r K k := fun t => by
      have h1 := hgen_free vz hvz_free (h * MvPolynomial.X vz) hh (t + 1)
      rw [map_mul, hXz, Polynomial.coeff_mul_X] at h1
      exact h1
    -- Reconstruct `h = ∑ t, (splitVar vz).symm (C (coeff t)) * (X vz)^t ∈ I_k`!
    have hrecon : h = ∑ t ∈ (splitVar vz h).support,
        (splitVar vz).symm (Polynomial.C ((splitVar vz h).coeff t)) * (MvPolynomial.X vz) ^ t := by
      apply (splitVar vz).injective
      rw [map_sum]
      conv_lhs => rw [(splitVar vz h).as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, AlgEquiv.apply_symm_apply, map_pow, hXz]
    rw [hrecon]
    exact Ideal.sum_mem _ fun t _ => (torusPartialIdeal r K k).mul_mem_right _ (hcoeff_h t)
  -- Step C: Now prove `g * (X vx * X vz - X y0^2) ∈ I_k → g ∈ I_k` by strong induction on `(splitVar vx g).natDegree`!
  intro g hg
  have hXx : splitVar vx (MvPolynomial.X vx) = Polynomial.X := by
    dsimp only [splitVar]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have hopt : (Equiv.optionSubtypeNe vx).symm vx = none := by
      apply (Equiv.optionSubtypeNe vx).injective; simp [Equiv.optionSubtypeNe]
    rw [hopt, MvPolynomial.optionEquivLeft_X_none]
  have hX_other : ∀ (j : Fin (2 * r + 1)) (hj : j ≠ vx),
      splitVar vx (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X ⟨j, hj⟩) := fun j hj => by
    dsimp only [splitVar]
    rw [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have hopt : (Equiv.optionSubtypeNe vx).symm j = some ⟨j, hj⟩ := by
      apply (Equiv.optionSubtypeNe vx).injective; simp [Equiv.optionSubtypeNe]
    rw [hopt, MvPolynomial.optionEquivLeft_X_some]
  have hy0_ne : varY0 r ≠ vx := by
    intro h; have := congrArg Fin.val h; dsimp only [vx, varY0, varX] at this; omega
  have hquad_split : splitVar vx (torusQuad r K ⟨k, hk⟩) =
      Polynomial.X * Polynomial.C (MvPolynomial.X ⟨vz, hvxz.symm⟩) -
      Polynomial.C (MvPolynomial.X ⟨varY0 r, hy0_ne⟩ ^ 2) := by
    dsimp only [torusQuad]
    rw [map_sub, map_mul, map_pow, hXx, hX_other vz hvxz.symm, hX_other (varY0 r) hy0_ne, ← map_pow]
  -- Prove by strong induction on `N = (splitVar vx g).natDegree` that ALL coefficients of `splitVar vx g` map back into `I_k`!
  suffices hall : ∀ N : ℕ, ∀ g : StdPoly (2 * r + 1) K, (splitVar vx g).natDegree ≤ N →
      g * torusQuad r K ⟨k, hk⟩ ∈ torusPartialIdeal r K k → g ∈ torusPartialIdeal r K k from
    hall (splitVar vx g).natDegree g le_rfl hg
  intro N
  induction N with
  | zero =>
    intro g hdeg hg
    -- `splitVar vx g = C c`, so `(splitVar vx (g * quad)).coeff 1 = c * X vz`!
    have hgC : splitVar vx g = Polynomial.C ((splitVar vx g).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have h1 := hgen_free vx hvx_free (g * torusQuad r K ⟨k, hk⟩) hg 1
    have hcoeff1 : (splitVar vx (g * torusQuad r K ⟨k, hk⟩)).coeff 1 =
        (splitVar vx g).coeff 0 * MvPolynomial.X ⟨vz, hvxz.symm⟩ := by
      rw [map_mul, hgC, hquad_split, mul_sub, Polynomial.coeff_sub, ← Polynomial.C_mul]
      simp only [Polynomial.coeff_C, Nat.one_ne_zero, ↓reduceIte, sub_zero]
      have hrew : Polynomial.C ((splitVar vx g).coeff 0) *
          (Polynomial.X * Polynomial.C (MvPolynomial.X ⟨vz, hvxz.symm⟩)) =
          Polynomial.C ((splitVar vx g).coeff 0 * MvPolynomial.X ⟨vz, hvxz.symm⟩) * Polynomial.X := by
        rw [Polynomial.C_mul]; ring
      rw [hrew, Polynomial.coeff_mul_X, Polynomial.coeff_C_zero]
    rw [hcoeff1, Polynomial.C_mul, map_mul] at h1
    have hback_z : (splitVar vx).symm (Polynomial.C (MvPolynomial.X ⟨vz, hvxz.symm⟩)) = MvPolynomial.X vz := by
      rw [← hX_other vz hvxz.symm, AlgEquiv.symm_apply_apply]
    rw [hback_z] at h1
    have hg_eq : (splitVar vx).symm (Polynomial.C ((splitVar vx g).coeff 0)) = g := by
      rw [← hgC, AlgEquiv.symm_apply_apply]
    rw [hg_eq] at h1
    exact hvz_nzd g h1
  | succ N ih =>
    intro g hdeg hg
    -- Look at coefficient `N + 2` of `splitVar vx (g * quad)`:
    -- Since `(splitVar vx g).natDegree ≤ N + 1`, its coeff at `N + 2` is `0`,
    -- so `(splitVar vx (g * quad)).coeff (N + 2) = (splitVar vx g).coeff (N + 1) * X vz`!
    have htop := hgen_free vx hvx_free (g * torusQuad r K ⟨k, hk⟩) hg (N + 2)
    have hcoeff_top : (splitVar vx (g * torusQuad r K ⟨k, hk⟩)).coeff (N + 2) =
        (splitVar vx g).coeff (N + 1) * MvPolynomial.X ⟨vz, hvxz.symm⟩ := by
      rw [map_mul, hquad_split, mul_sub, Polynomial.coeff_sub]
      have h2 : (splitVar vx g *
          Polynomial.C ((MvPolynomial.X (R := K) (⟨varY0 r, hy0_ne⟩ : {j // j ≠ vx})) ^ 2)).coeff (N + 2) = 0 := by
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      rw [h2, sub_zero, ← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X]
    rw [hcoeff_top, Polynomial.C_mul, map_mul] at htop
    have hback_z : (splitVar vx).symm (Polynomial.C (MvPolynomial.X ⟨vz, hvxz.symm⟩)) = MvPolynomial.X vz := by
      rw [← hX_other vz hvxz.symm, AlgEquiv.symm_apply_apply]
    rw [hback_z] at htop
    have hlead_mem : (splitVar vx).symm (Polynomial.C ((splitVar vx g).coeff (N + 1))) ∈
        torusPartialIdeal r K k := hvz_nzd _ htop
    -- Subtract the leading term `lead_term = c_{N+1} * X_vx^{N+1} ∈ I_k` from `g`!
    let lead_term : StdPoly (2 * r + 1) K :=
      (splitVar vx).symm (Polynomial.C ((splitVar vx g).coeff (N + 1))) * (MvPolynomial.X vx) ^ (N + 1)
    have hlead_full : lead_term ∈ torusPartialIdeal r K k :=
      (torusPartialIdeal r K k).mul_mem_right _ hlead_mem
    let g' := g - lead_term
    have hg'_mul : g' * torusQuad r K ⟨k, hk⟩ ∈ torusPartialIdeal r K k := by
      dsimp only [g']
      rw [sub_mul]
      exact (torusPartialIdeal r K k).sub_mem hg ((torusPartialIdeal r K k).mul_mem_right _ hlead_full)
    have hg'_deg : (splitVar vx g').natDegree ≤ N := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro t ht
      dsimp only [g', lead_term]
      rw [map_sub, map_mul, AlgEquiv.apply_symm_apply, map_pow, hXx, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul_X_pow]
      by_cases ht1 : t = N + 1
      · subst ht1; simp
      · rw [if_neg ht1, sub_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hg'_mem : g' ∈ torusPartialIdeal r K k := ih g' hg'_deg hg'_mul
    have hreq : g = g' + lead_term := by dsimp only [g']; ring
    rw [hreq]
    exact (torusPartialIdeal r K k).add_mem hg'_mem hlead_full

/-- `homPiece m K d`의 차원은 `Nat.choose (d + m - 1) (m - 1)` (`m ≥ 1`)이다! -/
lemma finrank_homPiece_eq_choose {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    Module.finrank K (homPiece m K d) = Nat.choose (d + m - 1) (m - 1) := by
  -- Monomials of degree `d` form a `K`-basis of `homPiece m K d`, in bijection with `Sym (Fin m) d`!
  let S_deg : Finset (Fin m →₀ ℕ) := (Finset.univ : Finset (Sym (Fin m) d)).image
    (fun s => Multiset.toFinsupp s.val)
  -- Actually prove directly using `MvPolynomial.basisMonomials` restricted to `{s | s.degree = d}`,
  -- or by induction on `m`! Induction on `m` takes 15 lines and avoids `Sym`!
  have hcard : ∀ (m' d : ℕ),
      Module.finrank K (homPiece (m' + 1) K d) = Nat.choose (d + m') m' := by
    intro m'
    induction m' with
    | zero =>
      intro d
      simp only [add_zero, Nat.choose_zero_right]
      -- `homPiece 1 K d` is 1-dimensional spanned by `X 0 ^ d`!
      have heq : homPiece 1 K d = Submodule.span K {(MvPolynomial.X 0 : StdPoly 1 K) ^ d} := by
        apply le_antisymm
        · intro p hp
          rw [MvPolynomial.as_sum p]
          refine Submodule.sum_mem _ fun s hs => ?_
          have hs_deg : s.degree = d := degree_eq_of_isHomogeneous hp hs
          have hs_eq : s = Finsupp.single 0 d := by
            refine Finsupp.ext fun i => ?_
            fin_cases i
            have h1 : s.degree = s 0 := by
              change s.sum (fun _ n => n) = s 0
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]
            change s 0 = Finsupp.single (0 : Fin 1) d 0
            simp [← h1, hs_deg]
          rw [hs_eq, show MvPolynomial.monomial (Finsupp.single 0 d) (p.coeff (Finsupp.single 0 d)) =
              (p.coeff (Finsupp.single 0 d)) • (MvPolynomial.X 0 : StdPoly 1 K) ^ d by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · rw [Submodule.span_singleton_le_iff_mem]
          simpa using (MvPolynomial.isHomogeneous_X K (0 : Fin 1)).pow d
      rw [heq, finrank_span_singleton]
      exact pow_ne_zero d (MvPolynomial.X_ne_zero (R := K) (0 : Fin 1))
    | succ m' ih =>
      -- Use `X 0` on `StdPoly (m' + 2) K`!
      intro d
      induction d with
      | zero =>
        simp only [zero_add, Nat.choose_self]
        have heq : homPiece (m' + 1 + 1) K 0 = Submodule.span K {(1 : StdPoly (m' + 1 + 1) K)} := by
          apply le_antisymm
          · intro p hp
            rw [MvPolynomial.as_sum p]
            refine Submodule.sum_mem _ fun s hs => ?_
            have hs0 : s = 0 := by
              have hdeg : s.degree = 0 := degree_eq_of_isHomogeneous hp hs
              ext i
              by_cases hsi : s i = 0
              · exact hsi
              · have hle : s i ≤ s.degree := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr hsi)
                omega
            rw [hs0, show MvPolynomial.monomial 0 (p.coeff 0) =
                (p.coeff 0) • (1 : StdPoly (m' + 1 + 1) K) by
              rw [← MvPolynomial.C_apply, MvPolynomial.smul_eq_C_mul, mul_one]]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
          · rw [Submodule.span_singleton_le_iff_mem]
            exact MvPolynomial.isHomogeneous_one _ K
        rw [heq, finrank_span_singleton]
        exact one_ne_zero
      | succ d ihd =>
        let f_mul : homPiece (m' + 1 + 1) K d →ₗ[K] homPiece (m' + 1 + 1) K (d + 1) :=
          { toFun := fun p => ⟨p.1 * MvPolynomial.X 0, p.2.mul (MvPolynomial.isHomogeneous_X K 0)⟩
            map_add' := fun a b => Subtype.ext (add_mul a.1 b.1 _)
            map_smul' := fun c a => Subtype.ext (smul_mul_assoc c a.1 _) }
        have hf_inj : Function.Injective f_mul := fun a b h => by
          have h1 : a.1 * MvPolynomial.X 0 = b.1 * MvPolynomial.X 0 := congrArg Subtype.val h
          exact Subtype.ext (mul_right_cancel₀ (MvPolynomial.X_ne_zero 0) h1)
        let eval0 : StdPoly (m' + 1 + 1) K →ₐ[K] StdPoly (m' + 1) K :=
          MvPolynomial.aeval (Fin.cons (α := fun _ => StdPoly (m' + 1) K) 0 (fun i => MvPolynomial.X i))
        have heval_hom : ∀ p : homPiece (m' + 1 + 1) K (d + 1), (eval0 p.1).IsHomogeneous (d + 1) := by
          rintro ⟨p, hp⟩
          change (eval0 p).IsHomogeneous (d + 1)
          rw [MvPolynomial.as_sum p, map_sum]
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
          have hdeg : s.degree = d + 1 := degree_eq_of_isHomogeneous hp hs
          rw [MvPolynomial.aeval_monomial]
          by_cases hs0 : s 0 = 0
          · have hprod : (s.prod fun i e =>
                (Fin.cons (α := fun _ => StdPoly (m' + 1) K) 0 (fun j => MvPolynomial.X j) i) ^ e) =
                MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin (m' + 1) => s j.succ) 1 := by
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
              simp only [Fin.cons_zero, hs0, pow_zero, one_mul, Fin.cons_succ]
              rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
              rfl
            rw [hprod, MvPolynomial.algebraMap_eq, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
            apply MvPolynomial.isHomogeneous_monomial
            have hsum_eq : (Finsupp.equivFunOnFinite.symm fun j : Fin (m' + 1) => s j.succ).degree =
                s.degree := by
              change (Finsupp.equivFunOnFinite.symm fun j : Fin (m' + 1) => s j.succ).sum (fun _ n => n) =
                s.sum (fun _ n => n)
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
              conv_rhs => rw [Fin.sum_univ_succ, hs0, zero_add]
              rfl
            rw [hsum_eq, hdeg]
          · have hzero : (s.prod fun i e =>
                (Fin.cons (α := fun _ => StdPoly (m' + 1) K) 0 (fun j => MvPolynomial.X j) i) ^ e) = 0 := by
              rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
              simp [zero_pow hs0]
            rw [hzero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        let g_ev : homPiece (m' + 1 + 1) K (d + 1) →ₗ[K] homPiece (m' + 1) K (d + 1) :=
          { toFun := fun p => ⟨eval0 p.1, heval_hom p⟩
            map_add' := fun a b => Subtype.ext (map_add eval0 a.1 b.1)
            map_smul' := fun c a => Subtype.ext (map_smul eval0 c a.1) }
        have hg_surj : Function.Surjective g_ev := by
          intro ⟨q, hq⟩
          let q' : StdPoly (m' + 1 + 1) K := MvPolynomial.rename Fin.succ q
          have hq'_hom : q'.IsHomogeneous (d + 1) := by
            dsimp only [q']
            rw [MvPolynomial.as_sum q, map_sum]
            refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
            rw [MvPolynomial.rename_monomial]
            apply MvPolynomial.isHomogeneous_monomial
            have hdeg : s.degree = d + 1 := degree_eq_of_isHomogeneous hq hs
            have hmap_deg : (Finsupp.mapDomain Fin.succ s).degree = s.degree := by
              change (Finsupp.mapDomain Fin.succ s).sum (fun _ n => n) = s.sum (fun _ n => n)
              rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
            rw [hmap_deg, hdeg]
          refine ⟨⟨q', hq'_hom⟩, Subtype.ext ?_⟩
          dsimp only [g_ev, LinearMap.coe_mk, AddHom.coe_mk, eval0, q']
          rw [MvPolynomial.aeval_rename]
          have hcomp : Fin.cons (α := fun _ => StdPoly (m' + 1) K) 0 (fun i => MvPolynomial.X i) ∘ Fin.succ =
              MvPolynomial.X := funext fun i => by simp
          rw [hcomp]
          exact congrArg (fun f => f q) (MvPolynomial.aeval_X_left (R := K))
        have hker_g : LinearMap.ker g_ev = LinearMap.range f_mul := by
          ext ⟨p, hp⟩
          simp only [LinearMap.mem_ker, LinearMap.mem_range, g_ev, f_mul, LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · intro h0
            have h0val : eval0 p = 0 := congrArg Subtype.val h0
            have hs_pos : ∀ s ∈ p.support, 1 ≤ s 0 := by
              intro s hs
              by_contra hnot
              have hs0 : s 0 = 0 := by omega
              let t : Fin (m' + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin (m' + 1) => s j.succ
              have hcoeff_t : (eval0 p).coeff t = p.coeff s := by
                conv_lhs => rw [MvPolynomial.as_sum p]
                rw [map_sum, MvPolynomial.coeff_sum]
                have hterm : ∀ u ∈ p.support,
                    (eval0 (MvPolynomial.monomial u (p.coeff u))).coeff t =
                    if u = s then p.coeff s else 0 := fun u _ => by
                  rw [MvPolynomial.aeval_monomial]
                  by_cases hu0 : u 0 = 0
                  · have hprod : (u.prod fun i e =>
                        (Fin.cons (α := fun _ => StdPoly (m' + 1) K) 0 (fun j => MvPolynomial.X j) i) ^ e) =
                        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin (m' + 1) => u j.succ) 1 := by
                      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
                      simp only [Fin.cons_zero, hu0, pow_zero, one_mul, Fin.cons_succ]
                      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
                      rfl
                    rw [hprod, MvPolynomial.algebraMap_eq, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
                      MvPolynomial.coeff_monomial]
                    have heq_iff : (Finsupp.equivFunOnFinite.symm fun j : Fin (m' + 1) => u j.succ) = t ↔ u = s := by
                      constructor
                      · intro h
                        ext i
                        cases i using Fin.cases with
                        | zero => omega
                        | succ j => exact congrFun (congrArg DFunLike.coe h) j
                      · rintro rfl; rfl
                    by_cases h1 : (Finsupp.equivFunOnFinite.symm fun j : Fin (m' + 1) => u j.succ) = t
                    · rw [if_pos h1, if_pos (heq_iff.mp h1), heq_iff.mp h1]
                    · rw [if_neg h1, if_neg (mt heq_iff.mpr h1)]
                  · have hzero : (u.prod fun i e =>
                        (Fin.cons (α := fun _ => StdPoly (m' + 1) K) 0 (fun j => MvPolynomial.X j) i) ^ e) = 0 := by
                      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
                      simp [zero_pow hu0]
                    rw [hzero, mul_zero,
                      if_neg (show u ≠ s from fun h => hu0 (by rw [h]; exact hs0))]
                    simp
                rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hs]
              rw [h0val, MvPolynomial.coeff_zero] at hcoeff_t
              exact (MvPolynomial.mem_support_iff.mp hs) hcoeff_t.symm
            let q : StdPoly (m' + 1 + 1) K :=
              ∑ s ∈ p.support, MvPolynomial.monomial (s - Finsupp.single 0 1) (p.coeff s)
            have hq_hom : q.IsHomogeneous d := by
              refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
              apply MvPolynomial.isHomogeneous_monomial
              have hdeg : s.degree = d + 1 := degree_eq_of_isHomogeneous hp hs
              have hs1 := hs_pos s hs
              have hsub_deg : (s - Finsupp.single 0 1).degree + 1 = s.degree := by
                change (s - Finsupp.single 0 1).sum (fun _ n => n) + 1 = s.sum (fun _ n => n)
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
                conv_lhs => rw [Fin.sum_univ_succ]
                conv_rhs => rw [Fin.sum_univ_succ]
                have htail : ∑ i : Fin (m' + 1), (s - Finsupp.single (0 : Fin (m' + 1 + 1)) (1 : ℕ) : Fin (m' + 1 + 1) →₀ ℕ) i.succ =
                    ∑ i : Fin (m' + 1), s i.succ :=
                  Finset.sum_congr rfl fun i _ => by
                    simp [Finsupp.tsub_apply, Finsupp.single_apply, (Fin.succ_ne_zero i).symm]
                rw [htail, Finsupp.tsub_apply, Finsupp.single_eq_same]
                omega
              omega
            refine ⟨⟨q, hq_hom⟩, Subtype.ext ?_⟩
            dsimp only [q]
            rw [Finset.sum_mul]
            conv_rhs => rw [MvPolynomial.as_sum p]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hs_eq : (s - Finsupp.single (0 : Fin (m' + 1 + 1)) 1) + Finsupp.single 0 1 = s := by
              ext i
              cases i using Fin.cases with
              | zero => simp [Nat.sub_add_cancel (hs_pos s hs)]
              | succ j => simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hs_eq]
          · rintro ⟨⟨q, _⟩, hq⟩
            apply Subtype.ext
            change eval0 p = 0
            have h1 : q * MvPolynomial.X 0 = p := congrArg Subtype.val hq
            rw [← h1, map_mul]
            simp [eval0]
        have hrank := LinearMap.finrank_range_add_finrank_ker g_ev
        rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, hker_g,
            LinearMap.finrank_range_of_inj hf_inj, ih (d + 1), ihd] at hrank
        have hch : Nat.choose (d + 1 + (m' + 1)) (m' + 1) =
            Nat.choose (d + 1 + m') m' + Nat.choose (d + (m' + 1)) (m' + 1) := by
          have h1 : d + 1 + (m' + 1) = (d + m' + 1) + 1 := by omega
          have h2 : d + 1 + m' = d + m' + 1 := by omega
          have h3 : d + (m' + 1) = d + m' + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 : d + (m' + 1) - 1 = d + m' := by omega
  have h2 : m' + 1 - 1 = m' := by omega
  rw [h1, h2]
  exact hcard m' d

/-- `torusIdeal r K`의 힐베르트 다항식은 차수 `≤ r`, `d^r` 계수 `≤ 2^r / r!`이다! -/
theorem hilbertPoly_torusIdeal_bound (r : ℕ) :
    ∃ (P : Polynomial ℚ) (d₀ : ℕ),
      (∀ d ≥ d₀, (hilbertFn (torusIdeal r K) d : ℚ) = P.eval (d : ℚ)) ∧
      PolyLeadingBound P r ((2 : ℚ) ^ r / (r.factorial : ℚ)) := by
  -- Prove by induction on `k ≤ r` that `torusPartialIdeal r K k` has Hilbert poly bounded by
  -- degree `≤ 2 * r - k` and leading coeff `≤ 2^k / (2 * r - k)!`!
  suffices h : ∀ k ≤ r, ∃ (P : Polynomial ℚ) (d₀ : ℕ),
      (∀ d ≥ d₀, (hilbertFn (torusPartialIdeal r K k) d : ℚ) = P.eval (d : ℚ)) ∧
      PolyLeadingBound P (2 * r - k) ((2 : ℚ) ^ k / ((2 * r - k).factorial : ℚ)) by
    obtain ⟨P, d₀, hP, hbd⟩ := h r le_rfl
    have hsub : 2 * r - r = r := by omega
    rw [hsub] at hbd
    exact ⟨P, d₀, hP, hbd⟩
  intro k
  induction k with
  | zero =>
    intro _
    -- `torusPartialIdeal r K 0 = ⊥`, so `hilbertFn ⊥ d = choose (d + 2*r) (2*r)`!
    let P₀ : Polynomial ℚ :=
      Polynomial.C (1 / ((2 * r).factorial : ℚ)) *
        ∏ j ∈ Finset.range (2 * r), (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ))
    refine ⟨P₀, 0, fun d _ => ?_, ?_⟩
    · have hbot : hilbertFn (torusPartialIdeal r K 0) d = Module.finrank K (homPiece (2 * r + 1) K d) := by
        have h1 := hilbertFn_add_finrank_idealPiece (torusPartialIdeal r K 0) d
        have h0 : idealPiece (torusPartialIdeal r K 0) d = ⊥ := by
          ext x; simp [idealPiece, torusPartialIdeal_zero]
        rw [h0, finrank_bot, add_zero] at h1
        exact h1
      rw [hbot, finrank_homPiece_eq_choose (by omega) d]
      have hsub1 : d + (2 * r + 1) - 1 = d + 2 * r := by omega
      have hsub2 : 2 * r + 1 - 1 = 2 * r := by omega
      rw [hsub1, hsub2]
      -- `choose (d + 2r) (2r) = (∏_{j < 2r} (d + j + 1)) / (2r)!`
      have hch_eq : ((Nat.choose (d + 2 * r) (2 * r) : ℕ) : ℚ) =
          (∏ j ∈ Finset.range (2 * r), ((d : ℚ) + ((j + 1 : ℕ) : ℚ))) / ((2 * r).factorial : ℚ) := by
        have hfac : (2 * r).factorial * Nat.choose (d + 2 * r) (2 * r) =
            ∏ j ∈ Finset.range (2 * r), (d + (j + 1)) := by
          clear P₀
          generalize 2 * r = M
          induction M with
          | zero => simp
          | succ M ih =>
            rw [Finset.prod_range_succ, ← ih]
            have h2 := Nat.add_one_mul_choose_eq (d + M) M
            rw [Nat.factorial_succ]
            have h3 : d + (M + 1) = d + M + 1 := by omega
            rw [h3]
            nlinarith
        have hfac_q : ((2 * r).factorial : ℚ) * ((Nat.choose (d + 2 * r) (2 * r) : ℕ) : ℚ) =
            ∏ j ∈ Finset.range (2 * r), ((d : ℚ) + ((j + 1 : ℕ) : ℚ)) := by
          exact_mod_cast hfac
        have hne : ((2 * r).factorial : ℚ) ≠ 0 := by positivity
        rw [eq_div_iff hne, mul_comm]; exact hfac_q
      rw [hch_eq]
      simp only [P₀, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_add, Polynomial.eval_X]
      ring
    · -- Leading term of `P₀` is `(1 / (2r)!) * X^{2r}`!
      let prodP : Polynomial ℚ := ∏ j ∈ Finset.range (2 * r),
        (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℚ))
      have hmonic : prodP.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _
      have hdeg_prod : prodP.natDegree = 2 * r := by
        dsimp only [prodP]
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _]
        simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hsub : 2 * r - 0 = 2 * r := Nat.sub_zero _
      rw [hsub]
      refine ⟨?_, ?_⟩
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_of_eq hdeg_prod)
      · change (Polynomial.C (1 / ((2 * r).factorial : ℚ)) * prodP).coeff (2 * r) ≤
            (2 : ℚ) ^ 0 / ((2 * r).factorial : ℚ)
        rw [Polynomial.coeff_C_mul, ← hdeg_prod, Polynomial.coeff_natDegree, hmonic.leadingCoeff,
          mul_one, pow_zero]
  | succ k ih =>
    intro hkr
    have hk_lt : k < r := by omega
    obtain ⟨P_k, d₀, hPk, hbd_k⟩ := ih (by omega)
    let P_next : Polynomial ℚ := P_k - P_k.comp (Polynomial.X - Polynomial.C (2 : ℚ))
    refine ⟨P_next, d₀ + 2, fun d hd => ?_, ?_⟩
    · have hex := hilbertFn_sup_nonZeroDivisor (torusPartialIdeal_isHomIdeal (K := K) r k)
        (torusQuad_isHomogeneous (K := K) r ⟨k, hk_lt⟩) (torusQuad_nonZeroDivisor (K := K) hk_lt) (d := d) (by omega)
      rw [← torusPartialIdeal_succ hk_lt] at hex
      have hex_q : (hilbertFn (torusPartialIdeal r K (k + 1)) d : ℚ) =
          (hilbertFn (torusPartialIdeal r K k) d : ℚ) - (hilbertFn (torusPartialIdeal r K k) (d - 2) : ℚ) := by
        have : (hilbertFn (torusPartialIdeal r K (k + 1)) d : ℚ) +
            (hilbertFn (torusPartialIdeal r K k) (d - 2) : ℚ) =
            (hilbertFn (torusPartialIdeal r K k) d : ℚ) := by exact_mod_cast hex
        linarith
      rw [hex_q, hPk d (by omega), hPk (d - 2) (by omega)]
      simp only [P_next, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
      congr 2
      rw [Nat.cast_sub (by omega)]
      norm_num
    · have hidx : 2 * r - k = (2 * r - (k + 1)) + 1 := by omega
      rw [hidx] at hbd_k
      have hstep := polyLeadingBound_diff_step (D := 2) hbd_k
      refine ⟨hstep.1, le_trans hstep.2 (le_of_eq ?_)⟩
      have hfac : (((2 * r - (k + 1)) + 1).factorial : ℚ) =
          (((2 * r - (k + 1)) + 1 : ℕ) : ℚ) * ((2 * r - (k + 1)).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ (2 * r - (k + 1))
      rw [hfac, pow_succ]
      have hne1 : (((2 * r - (k + 1)) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : ((2 * r - (k + 1)).factorial : ℚ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
      ring

/-- **핵심 정리 39A.4 (토러스 사영폐포 `ℙ^{2r}` 위의 귀납적 Bézout 정리 — `bezout_hilbert_bound_torus`)**:
`r`개의 동차 다항식 `P : Fin r → StdPoly (2 * r + 1) K` (각 차수 `degP a ≤ D`)과
유한 소아이디얼 집합 `M`이 주어져 있고, 각 단계 `a : Fin r`에서 `I_0 + (P_0, ..., P_{a-1})`을
포함하며 어떤 `𝔪 ∈ M`에 포함되는 소아이디얼 중 `P a`를 포함하는 것이 없다면,
동차 아이디얼 `J_r`과 `d₀ : ℕ`이 존재하여:
1. `torusIdeal r K ≤ J_r` 및 `∀ a, P a ∈ J_r`,
2. 모든 `𝔪 ∈ M`에 대해 `∃ s ∉ 𝔪, ∀ x ∈ J_r, s * x ∈ torusIdeal r K ⊔ Ideal.span (Set.range P)`
   (즉 `M`의 모든 점에서의 국소화가 `torusIdeal r K + (P_0, ..., P_{r-1})`과 완전히 일치!),
3. 모든 `d ≥ d₀`에 대해
   $$H_{J_r}(d) \le 2^r \cdot D^r!$$ -/
theorem bezout_hilbert_bound_torus {r D : ℕ}
    (P : Fin r → StdPoly (2 * r + 1) K) (degP : Fin r → ℕ)
    (hP_hom : ∀ a, (P a).IsHomogeneous (degP a))
    (hP_deg : ∀ a, degP a ≤ D)
    (M : Finset (Ideal (StdPoly (2 * r + 1) K)))
    (hM_prime : ∀ 𝔪 ∈ M, 𝔪.IsPrime)
    (hreg_loc : ∀ a : Fin r, ∀ 𝔪 ∈ M, ∀ x : StdPoly (2 * r + 1) K,
      (∃ t ∉ 𝔪, t * (x * P a) ∈
        torusIdeal r K ⊔ Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = P b }) →
      ∃ s ∉ 𝔪, s * x ∈
        torusIdeal r K ⊔ Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = P b }) :
    ∃ (J_r : Ideal (StdPoly (2 * r + 1) K)) (d₀ : ℕ),
      IsHomIdeal J_r ∧
      (torusIdeal r K ⊔ Ideal.span (Set.range P)) ≤ J_r ∧
      (∀ 𝔪 ∈ M, ∃ s ∉ 𝔪, ∀ x ∈ J_r, s * x ∈ torusIdeal r K ⊔ Ideal.span (Set.range P)) ∧
      (∀ d ≥ d₀, hilbertFn J_r d ≤ 2 ^ r * D ^ r) := by
  -- Define partial ideals `I_orig k = torusIdeal r K ⊔ span {P b | b < k}`.
  let I_orig (k : ℕ) : Ideal (StdPoly (2 * r + 1) K) :=
    torusIdeal r K ⊔ Ideal.span { q | ∃ b : Fin r, b.val < k ∧ q = P b }
  -- Prove by induction on `k ≤ r` that there exists a homogeneous ideal `J_k` with:
  -- 1. `I_orig k ≤ J_k`,
  -- 2. Same localization at every `𝔪 ∈ M`,
  -- 3. Hilbert polynomial `PolyLeadingBound Q_k (r - k) ((2^r * D^k) / (r - k)!)`!
  suffices h : ∀ k ≤ r, ∃ (J : Ideal (StdPoly (2 * r + 1) K)) (Q : Polynomial ℚ) (d₀ : ℕ),
      IsHomIdeal J ∧ I_orig k ≤ J ∧
      (∀ 𝔪 ∈ M, ∃ s ∉ 𝔪, ∀ x ∈ J, s * x ∈ I_orig k) ∧
      (∀ d ≥ d₀, (hilbertFn J d : ℚ) = Q.eval (d : ℚ)) ∧
      PolyLeadingBound Q (r - k) ((2 : ℚ) ^ r * (D : ℚ) ^ k / ((r - k).factorial : ℚ)) by
    obtain ⟨J_r, Q_r, d₀, hJ_hom, hI_le, hloc, hQ_eval, hQ_bd⟩ := h r le_rfl
    have hI_eq : I_orig r = torusIdeal r K ⊔ Ideal.span (Set.range P) := by
      dsimp only [I_orig]; congr 2; ext q
      simp only [Set.mem_setOf_eq, Set.mem_range]
      exact ⟨fun ⟨b, _, hq⟩ => ⟨b, hq.symm⟩, fun ⟨b, hq⟩ => ⟨b, b.isLt, hq.symm⟩⟩
    rw [hI_eq] at hI_le hloc
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at hQ_bd
    have hQ_const : Q_r = Polynomial.C (Q_r.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ_bd.1)
    refine ⟨J_r, d₀, hJ_hom, hI_le, hloc, fun d hd => ?_⟩
    have hval : (hilbertFn J_r d : ℚ) ≤ (2 : ℚ) ^ r * (D : ℚ) ^ r := by
      rw [hQ_eval d hd, hQ_const, Polynomial.eval_C]
      exact hQ_bd.2
    exact_mod_cast hval
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨P₀, d₀, hP₀, hbd₀⟩ := hilbertPoly_torusIdeal_bound (K := K) r
    have hI0 : I_orig 0 = torusIdeal r K := by simp [I_orig]
    refine ⟨torusIdeal r K, P₀, d₀, torusIdeal_isHomIdeal r, by rw [hI0],
      fun 𝔪 h𝔪 => ⟨1, fun h1 => (hM_prime 𝔪 h𝔪).ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1 isUnit_one),
        fun x hx => by rw [one_mul, hI0]; exact hx⟩,
      hP₀, ?_⟩
    simpa [pow_zero, mul_one] using hbd₀
  | succ k ih =>
    intro hkr
    have hk_lt : k < r := by omega
    obtain ⟨J_k, Q_k, d_k, hJk_hom, hIk_le, hloc_k, hQk_eval, hQk_bd⟩ := ih (by omega)
    let a : Fin r := ⟨k, hk_lt⟩
    -- Check local non-zerodivisor hypothesis for `J_k` (since `J_k` has same localization as `I_orig k` at every `𝔪 ∈ M`!):
    have hnzd_Jk : ∀ 𝔪 ∈ M, ∀ x : StdPoly (2 * r + 1) K,
        (∃ t ∉ 𝔪, t * (x * P a) ∈ J_k) → ∃ s ∉ 𝔪, s * x ∈ J_k := fun 𝔪 h𝔪 x ⟨t, ht_nm, htx⟩ => by
      obtain ⟨s₀, hs₀_nm, hs₀⟩ := hloc_k 𝔪 h𝔪
      have hst_nm : s₀ * t ∉ 𝔪 := fun h => ((hM_prime 𝔪 h𝔪).mem_or_mem h).elim hs₀_nm ht_nm
      have hstx : (s₀ * t) * (x * P a) ∈ I_orig k := by
        rw [mul_assoc]; exact hs₀ _ htx
      obtain ⟨s, hs_nm, hsx⟩ := hreg_loc a 𝔪 h𝔪 x ⟨s₀ * t, hst_nm, hstx⟩
      exact ⟨s, hs_nm, hIk_le hsx⟩
    -- Drop bad primary components of `J_k` so `P a` becomes a global non-zerodivisor on `S / J'_k`!
    obtain ⟨J'_k, hJ'k_hom, hJk_le_J'k, hnzd_Pa, hloc_drop⟩ :=
      exists_homogeneous_sup_nonZeroDivisor hJk_hom hM_prime hnzd_Jk
    let J_next := J'_k ⊔ Ideal.span {P a}
    have hJnext_hom : IsHomIdeal J_next := isHomIdeal_sup_span_singleton hJ'k_hom (hP_hom a)
    have hInext_eq : I_orig (k + 1) = I_orig k ⊔ Ideal.span {P a} := by
      dsimp only [I_orig]
      rw [sup_assoc, ← Ideal.span_union]
      congr 2; ext q
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
      have ha_val : a.val = k := rfl
      constructor
      · rintro ⟨b, hb, rfl⟩
        by_cases hbk : b.val < k
        · exact Or.inl ⟨b, hbk, rfl⟩
        · exact Or.inr (congrArg P (Fin.ext (by omega)))
      · rintro (⟨b, hb, rfl⟩ | rfl)
        · exact ⟨b, by omega, rfl⟩
        · exact ⟨a, by omega, rfl⟩
    have hInext_le : I_orig (k + 1) ≤ J_next := by
      rw [hInext_eq]
      exact sup_le_sup (le_trans hIk_le hJk_le_J'k) le_rfl
    have hloc_next : ∀ 𝔪 ∈ M, ∃ s ∉ 𝔪, ∀ x ∈ J_next, s * x ∈ I_orig (k + 1) := fun 𝔪 h𝔪 => by
      obtain ⟨s₁, hs₁_nm, hs₁⟩ := hloc_k 𝔪 h𝔪
      obtain ⟨s₂, hs₂_nm, hs₂⟩ := hloc_drop 𝔪 h𝔪
      refine ⟨s₁ * s₂, fun hmul => ((hM_prime 𝔪 h𝔪).mem_or_mem hmul).elim hs₁_nm hs₂_nm, fun x hx => ?_⟩
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨y, hy, z, hz, rfl⟩
      rw [mul_add, hInext_eq]
      refine Ideal.add_mem _ ?_ ((le_sup_right : Ideal.span {P a} ≤ I_orig k ⊔ Ideal.span {P a}) (Ideal.mul_mem_left _ _ hz))
      rw [mul_assoc]
      exact (le_sup_left : I_orig k ≤ I_orig k ⊔ Ideal.span {P a}) (hs₁ (s₂ * y) (hs₂ y hy))
    -- Hilbert polynomial of `J'_k` is bounded by `Q_k` (since `J_k ≤ J'_k` implies `H_{J'_k} ≤ H_{J_k}`)!
    obtain ⟨Q'_k, d'_k, hQ'k_eval⟩ := exists_hilbert_poly_of_homogeneous J'_k hJ'k_hom
    have hQ'k_bd : PolyLeadingBound Q'_k (r - k)
        ((2 : ℚ) ^ r * (D : ℚ) ^ k / ((r - k).factorial : ℚ)) := by
      refine polyLeadingBound_of_eventually_le hQk_bd
        ⟨d'_k, fun d hd => by rw [← hQ'k_eval d hd]; positivity⟩
        ⟨max d_k d'_k, fun d hd => ?_⟩
      rw [← hQ'k_eval d (le_trans (le_max_right _ _) hd), ← hQk_eval d (le_trans (le_max_left _ _) hd)]
      exact_mod_cast hilbertFn_antitone hJk_le_J'k d
    -- Now `H_{J_next}(d) = H_{J'_k}(d) - H_{J'_k}(d - degP a)` for `d ≥ degP a`!
    let Q_next : Polynomial ℚ := Q'_k - Q'_k.comp (Polynomial.X - Polynomial.C (degP a : ℚ))
    refine ⟨J_next, Q_next, d'_k + degP a, hJnext_hom, hInext_le, hloc_next, fun d hd => ?_, ?_⟩
    · have hex := hilbertFn_sup_nonZeroDivisor hJ'k_hom (hP_hom a) hnzd_Pa (d := d) (by omega)
      have hex_q : (hilbertFn J_next d : ℚ) =
          (hilbertFn J'_k d : ℚ) - (hilbertFn J'_k (d - degP a) : ℚ) := by
        have : (hilbertFn J_next d : ℚ) + (hilbertFn J'_k (d - degP a) : ℚ) =
            (hilbertFn J'_k d : ℚ) := by exact_mod_cast hex
        linarith
      rw [hex_q, hQ'k_eval d (by omega), hQ'k_eval (d - degP a) (by omega)]
      simp only [Q_next, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
      congr 2
      rw [Nat.cast_sub (by omega)]
    · have hidx : r - k = (r - (k + 1)) + 1 := by omega
      rw [hidx] at hQ'k_bd
      have hstep := polyLeadingBound_diff_step (D := degP a) hQ'k_bd
      refine ⟨hstep.1, le_trans hstep.2 ?_⟩
      have hfac : (((r - (k + 1)) + 1).factorial : ℚ) =
          (((r - (k + 1)) + 1 : ℕ) : ℚ) * ((r - (k + 1)).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ (r - (k + 1))
      rw [hfac, pow_succ]
      have hne1 : (((r - (k + 1)) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hne2 : ((r - (k + 1)).factorial : ℚ) ≠ 0 := by positivity
      have hdeg_q : (degP a : ℚ) ≤ (D : ℚ) := by exact_mod_cast hP_deg a
      have hsimp : (((r - (k + 1)) + 1 : ℕ) : ℚ) * (degP a : ℚ) *
          ((2 : ℚ) ^ r * (D : ℚ) ^ k / ((((r - (k + 1)) + 1 : ℕ) : ℚ) * ((r - (k + 1)).factorial : ℚ))) =
          (2 : ℚ) ^ r * (D : ℚ) ^ k * (degP a : ℚ) / ((r - (k + 1)).factorial : ℚ) := by
        field_simp [hne1, hne2]
      rw [hsimp, ← mul_assoc]
      gcongr

end TorusBezout

end AbcResearch
