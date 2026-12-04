import Mathlib
import AbcResearch.Core.LocalWeightedMultiplicity

/-!
# Module 39C1: Local Regularity via Depth/Rees & Weighted Laurent Zero-Dim Bézout

`LocalWeightedMultiplicity.lean`의 영차원 토러스 Bézout 정리(`zero_dim_bezout_torus_weighted_mult`)를
고립영점(isolated zero) 조건만으로 바로 호출할 수 있도록 업그레이드하고,
변수 거듭제곱 치환 `y_a = t_a^{w_a}`를 통해 **가중 차수 로랑 다항식 영차원 Bézout 정리**까지 완성하는 모듈
(`sorry` / `admit` / 커스텀 `axiom` 0개):

1. **무한체 `ℂ` 위의 선형결합 소아이디얼 회피 (`exists_linear_comb_not_mem_primes`)**:
   - 유한개의 소아이디얼 `S`에 대해, 각 `𝔭 ∈ S`가 생성원 `f 0, ..., f (r-1)`을 모두 포함하지 않으면,
     어떤 `c : Fin r → ℂ`에 대해 `∑ a, c a • f a ∉ 𝔭` (`∀ 𝔭 ∈ S`).
2. **좌표환 국소화 `A_0 = Localization.AtPrime (originIdeal r ℂ)`의 깊이 `≥ r`와 정칙열 추출**:
   - `[X 0, ..., X (r-1)]`이 `originIdeal r ℂ`에서의 국소 정칙열임을 증명 (`origin_coord_isRegular`).
   - Mathlib의 Rees 정리(`IsLocalRing.ideal_depth_eq_sSup_length_isRegular`,
     `ModuleCat.depth_eq_depth_of_support_eq`, `ModuleCat.depth_min_snd_fst_sub_one_le_trd_right`)로
     고립영점 아이디얼 `I = (f_0, ..., f_{r-1})`이 깊이 `≥ r`임을 증명하고,
     `r`단계 선형결합으로 모든 점 `pts β`에서 동시에 국소 정칙열이 되는 동차 다항식 `G_0, ..., G_{r-1}` 추출!
3. **고립영점 토러스 Bézout 정리 (`zero_dim_bezout_torus_of_isolated_zeros`)**:
   - 국소 정칙열 조건 대신 단순히 "각 `pts β`가 고립영점" 조건만으로 $L \cdot M^t \le 2^r \cdot D^r$ 증명!
4. **로랑 다항식 환 `LaurPoly r = AddMonoidAlgebra ℂ (Fin r → ℤ)`과 가중 Bézout 정리 (`weighted_zero_dim_bezout_laurent`)**:
   - 거듭제곱 치환 $y_a = t_a^{w_a}$와 사영 동차화 `homogLaurent` (차수 $D_0$)로:
     $$\left(L \cdot \prod_{a=0}^{r-1} w_a\right) \cdot M^t \le 2^r \cdot D_0^r!$$
-/

namespace AbcResearch

open scoped BigOperators Matrix Pointwise

/-! ## 1. 무한체 `ℂ` 위의 선형결합 소아이디얼 회피 -/

section LinearPrimeAvoidance

/-- `ℂ` 위 벡터공간에서 유한개의 진부분공간들의 합집합은 전체 공간이 될 수 없다. -/
lemma exists_not_mem_finset_subspaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset (Submodule ℂ V)) (hproper : ∀ W ∈ S, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ S, v ∉ W := by
  classical
  -- Induction on `S.card`: if `v` avoids `S`, done; otherwise pick `w ∉ W₀` and look at `v + t • w` (`t : ℕ`)!
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => by simp at h⟩
  | insert W₀ S hW₀ ih =>
    obtain ⟨v, hv⟩ := ih (fun W hW => hproper W (Finset.mem_insert_of_mem hW))
    by_cases hv0 : v ∉ W₀
    · exact ⟨v, fun W hW => by
        rcases Finset.mem_insert.mp hW with rfl | hWS
        · exact hv0
        · exact hv W hWS⟩
    · push Not at hv0
      have hne : W₀ ≠ ⊤ := hproper W₀ (Finset.mem_insert_self W₀ S)
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ W₀ := by
        by_contra hall; push Not at hall
        exact hne (eq_top_iff.mpr fun x _ => hall x)
      -- For each `W ∈ S`, there is AT MOST ONE `t : ℂ` with `v + t • w ∈ W`!
      -- (If `v + t₁ • w ∈ W` and `v + t₂ • w ∈ W` with `t₁ ≠ t₂`, then `w ∈ W` and hence `v ∈ W`, contradicting `hv`!)
      have huniq : ∀ W ∈ S, ∀ t₁ t₂ : ℕ,
          v + (t₁ : ℂ) • w ∈ W → v + (t₂ : ℂ) • w ∈ W → t₁ = t₂ := by
        intro W hWS t₁ t₂ h1 h2
        by_contra hne_t
        have hsub : ((t₁ : ℂ) - (t₂ : ℂ)) • w ∈ W := by
          have : (v + (t₁ : ℂ) • w) - (v + (t₂ : ℂ) • w) = ((t₁ : ℂ) - (t₂ : ℂ)) • w := by
            rw [sub_smul]; abel
          rw [← this]; exact W.sub_mem h1 h2
        have hne_c : ((t₁ : ℂ) - (t₂ : ℂ)) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne_t)
        have hwW : w ∈ W := by
          have := W.smul_mem (((t₁ : ℂ) - (t₂ : ℂ))⁻¹) hsub
          rwa [smul_smul, inv_mul_cancel₀ hne_c, one_smul] at this
        have hvW : v ∈ W := by
          have := W.sub_mem h1 (W.smul_mem (t₁ : ℂ) hwW)
          simpa using this
        exact hv W hWS hvW
      -- Pigeonhole over `t ∈ Finset.range (S.card + 1)` using `t + 1` (so `(t + 1 : ℂ) ≠ 0`, hence `v + (t + 1) • w ∉ W₀`)!
      let Bad : Finset ℕ := (Finset.range (S.card + 1)).filter fun t => ∃ W ∈ S, v + ((t + 1 : ℕ) : ℂ) • w ∈ W
      have hBad_le : Bad.card ≤ S.card := by
        -- Map each `t ∈ Bad` to a witness `W ∈ S` containing `v + (t + 1) • w`; this map is injective!
        let f : { t : ℕ // t ∈ Bad } → Submodule ℂ V :=
          fun t => (Finset.mem_filter.mp t.property).2.choose
        have hf_mem : ∀ t : { t : ℕ // t ∈ Bad }, f t ∈ S :=
          fun t => (Finset.mem_filter.mp t.property).2.choose_spec.1
        have hf_in : ∀ t : { t : ℕ // t ∈ Bad }, v + ((t.val + 1 : ℕ) : ℂ) • w ∈ f t :=
          fun t => (Finset.mem_filter.mp t.property).2.choose_spec.2
        have hf_inj : Function.Injective f := fun t₁ t₂ heq => by
          have h1 := hf_in t₁
          have h2 := hf_in t₂
          rw [heq] at h1
          have hsucc := huniq (f t₂) (hf_mem t₂) (t₁.val + 1) (t₂.val + 1) h1 h2
          exact Subtype.ext (by omega)
        have hsub : (Finset.univ : Finset { t : ℕ // t ∈ Bad }).image f ⊆ S := by
          intro W hW
          rcases Finset.mem_image.mp hW with ⟨t, _, rfl⟩
          exact hf_mem t
        calc Bad.card = (Finset.univ : Finset { t : ℕ // t ∈ Bad }).card := by simp
          _ = ((Finset.univ : Finset { t : ℕ // t ∈ Bad }).image f).card :=
              (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ S.card := Finset.card_le_card hsub
      have hlt : Bad.card < (Finset.range (S.card + 1)).card := by
        rw [Finset.card_range]; omega
      obtain ⟨t, ht_range, ht_nbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨v + ((t + 1 : ℕ) : ℂ) • w, fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with hWW0 | hWS
      · subst hWW0
        intro hmem
        have hw0 : ((t + 1 : ℕ) : ℂ) • w ∈ W := by
          have := W.sub_mem hmem hv0
          simpa using this
        have hne_c : ((t + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
        have hw_mem : w ∈ W := by
          have := W.smul_mem (((t + 1 : ℕ) : ℂ)⁻¹) hw0
          rwa [smul_smul, inv_mul_cancel₀ hne_c, one_smul] at this
        exact hw hw_mem
      · intro hmem
        exact ht_nbad (Finset.mem_filter.mpr ⟨ht_range, W, hWS, hmem⟩)

/-- `ℂ`-대수 `R`의 유한개 아이디얼 `S`에 대해, 각 `I ∈ S`마다 `∃ a, f a ∉ I`이면,
`∑ a, c a • f a ∉ I` (`∀ I ∈ S`)가 되는 `c : Fin r → ℂ`가 존재한다! -/
lemma exists_linear_comb_not_mem_ideals {R : Type*} [CommRing R] [Algebra ℂ R] {r : ℕ}
    (f : Fin r → R) (S : Finset (Ideal R))
    (havoid : ∀ I ∈ S, ∃ a : Fin r, f a ∉ I) :
    ∃ c : Fin r → ℂ, ∀ I ∈ S, (∑ a : Fin r, c a • f a) ∉ I := by
  classical
  let φ : (Fin r → ℂ) →ₗ[ℂ] R :=
    { toFun := fun c => ∑ a : Fin r, c a • f a
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun t c => by simp [Finset.smul_sum, smul_smul] }
  let Sub : Finset (Submodule ℂ (Fin r → ℂ)) := S.image fun I => (I.restrictScalars ℂ).comap φ
  have hproper : ∀ W ∈ Sub, W ≠ ⊤ := by
    intro W hW htop
    rcases Finset.mem_image.mp hW with ⟨I, hI, rfl⟩
    obtain ⟨a, ha⟩ := havoid I hI
    have hmem : Pi.single a (1 : ℂ) ∈ (I.restrictScalars ℂ).comap φ := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_comap] at hmem
    have hval : φ (Pi.single a (1 : ℂ)) = f a := by
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      have hterm : ∀ b : Fin r, (Pi.single (M := fun _ : Fin r => ℂ) a (1 : ℂ) b) • f b =
          if b = a then f a else 0 := fun b => by
        by_cases hba : b = a
        · subst hba; simp
        · simp [Pi.single_eq_of_ne hba, hba]
      simp [hterm]
    rw [hval] at hmem
    exact ha hmem
  obtain ⟨c, hc⟩ := exists_not_mem_finset_subspaces Sub hproper
  refine ⟨c, fun I hI hmem => hc ((I.restrictScalars ℂ).comap φ) (Finset.mem_image_of_mem _ hI) hmem⟩

end LinearPrimeAvoidance

/-! ## 2. 다항식 환 국소화 `Localization.AtPrime (originIdeal r ℂ)`의 깊이와 동시 국소 정칙열 추출 -/

section DepthRegularExtraction

lemma originIdeal_eq_ker_eval_zero (r : ℕ) :
    originIdeal r ℂ = RingHom.ker (MvPolynomial.eval (0 : Fin r → ℂ)) := by
  apply le_antisymm
  · rw [originIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  · intro p hp
    rw [RingHom.mem_ker] at hp
    rw [MvPolynomial.as_sum p]
    refine Ideal.sum_mem _ fun s hs => ?_
    by_cases hs0 : s = 0
    · subst hs0
      have hcoeff : p.coeff 0 = 0 := by
        have hev : MvPolynomial.eval (0 : Fin r → ℂ) p = p.coeff 0 := by
          rw [MvPolynomial.eval_eq']
          rw [Finset.sum_eq_single (0 : Fin r →₀ ℕ)]
          · simp
          · intro t _ ht0
            obtain ⟨i, hi⟩ : ∃ i : Fin r, t i ≠ 0 := by
              by_contra hall; push Not at hall
              exact ht0 (Finsupp.ext hall)
            have hprod : (∏ j : Fin r, (0 : ℂ) ^ t j) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
            simp [hprod]
          · intro h0
            rw [MvPolynomial.notMem_support_iff.mp h0, zero_mul]
        rw [← hev]; exact hp
      rw [hcoeff, map_zero]
      exact (originIdeal r ℂ).zero_mem
    · obtain ⟨i, hi⟩ : ∃ i : Fin r, 1 ≤ s i := by
        by_contra hall
        push Not at hall
        refine hs0 (Finsupp.ext fun i => ?_)
        have hlt : s i < 1 := hall i
        exact Nat.lt_one_iff.mp hlt
      have hs_eq : (s - Finsupp.single i 1) + Finsupp.single i 1 = s := by
        ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp; omega
        · simp [hij]
      have hmon : MvPolynomial.monomial s (p.coeff s) =
          MvPolynomial.monomial (s - Finsupp.single i 1) (p.coeff s) * MvPolynomial.X i := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hs_eq]
      rw [hmon]
      exact (originIdeal r ℂ).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))

instance originIdeal_isMaximal (r : ℕ) : (originIdeal r ℂ).IsMaximal := by
  rw [originIdeal_eq_ker_eval_zero]
  have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin r → ℂ)) :=
    fun c => ⟨MvPolynomial.C c, by simp⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

instance originIdeal_isPrime (r : ℕ) : (originIdeal r ℂ).IsPrime :=
  (originIdeal_isMaximal r).isPrime

/-- `StdPoly r ℂ`에서 좌표변수 `[X 0, ..., X (r-1)]`은 정칙열을 이룬다 (`X_k`는 `StdPoly r ℂ / (X_0, ..., X_{k-1})`의 비영인자). -/
lemma stdPoly_coord_nzd {r : ℕ} (k : Fin r) :
    ∀ g : StdPoly r ℂ,
      g * MvPolynomial.X k ∈ Ideal.span { p : StdPoly r ℂ | ∃ j : Fin r, j.val < k.val ∧ p = MvPolynomial.X j } →
      g ∈ Ideal.span { p : StdPoly r ℂ | ∃ j : Fin r, j.val < k.val ∧ p = MvPolynomial.X j } := by
  intro g hg
  let I : Ideal (StdPoly r ℂ) :=
    Ideal.span { p : StdPoly r ℂ | ∃ j : Fin r, j.val < k.val ∧ p = MvPolynomial.X j }
  have hmem_I : ∀ p : StdPoly r ℂ, p ∈ I ↔ ∀ s ∈ p.support, ∃ j : Fin r, j.val < k.val ∧ 1 ≤ s j := by
    intro p
    constructor
    · intro hp
      let J : Ideal (StdPoly r ℂ) :=
        { carrier := { q | ∀ s ∈ q.support, ∃ j : Fin r, j.val < k.val ∧ 1 ≤ s j }
          add_mem' := fun {a b} ha hb s hs => by
            rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
            · exact ha s h
            · exact hb s h
          zero_mem' := fun s hs => by simp at hs
          smul_mem' := fun c {a} ha s hs => by
            rw [smul_eq_mul] at hs
            rcases Finset.mem_add.mp (MvPolynomial.support_mul c a hs) with ⟨u, _, v, hv, rfl⟩
            obtain ⟨j, hjk, hjv⟩ := ha v hv
            exact ⟨j, hjk, by simp; omega⟩ }
      have hIJ : I ≤ J := by
        rw [Ideal.span_le]
        rintro _ ⟨j, hjk, rfl⟩ s hs
        rw [MvPolynomial.X, MvPolynomial.support_monomial] at hs
        split_ifs at hs with h0
        · exact absurd h0 one_ne_zero
        · rw [Finset.mem_singleton.mp hs]
          exact ⟨j, hjk, by simp⟩
      exact hIJ hp
    · intro hp
      rw [MvPolynomial.as_sum p]
      refine Ideal.sum_mem _ fun s hs => ?_
      obtain ⟨j, hjk, hjs⟩ := hp s hs
      have hs_eq : (s - Finsupp.single j 1) + Finsupp.single j 1 = s := by
        ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hij : j = i
        · subst hij; simp; omega
        · simp [hij]
      have hmon : MvPolynomial.monomial s (p.coeff s) =
          MvPolynomial.monomial (s - Finsupp.single j 1) (p.coeff s) * MvPolynomial.X j := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hs_eq]
      rw [hmon]
      exact I.mul_mem_left _ (Ideal.subset_span ⟨j, hjk, rfl⟩)
  rw [hmem_I] at hg ⊢
  intro s hs
  have hs'_supp : s + Finsupp.single k 1 ∈ (g * MvPolynomial.X k).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_mul_monomial]
    simpa [mul_one] using MvPolynomial.mem_support_iff.mp hs
  obtain ⟨j, hjk, hj⟩ := hg (s + Finsupp.single k 1) hs'_supp
  have hne : k ≠ j := fun h => by subst h; omega
  have hj' : 1 ≤ s j := by
    have h0 : (Finsupp.single k (1 : ℕ)) j = 0 := Finsupp.single_eq_of_ne hne.symm
    rw [Finsupp.add_apply, h0, add_zero] at hj
    exact hj
  exact ⟨j, hjk, hj'⟩

/-- `StdPoly r ℂ`의 원점 국소화 `R₀ = Localization.AtPrime (originIdeal r ℂ)`에서
`[algebraMap (X 0), ..., algebraMap (X (r-1))]`은 `maximalIdeal R₀` 안의 길이 `r` 정칙열이다! -/
lemma origin_local_coords_isRegular (r : ℕ) :
    let R₀ := Localization.AtPrime (originIdeal r ℂ)
    let rs : List R₀ := List.ofFn fun i : Fin r => algebraMap (StdPoly r ℂ) R₀ (MvPolynomial.X i)
    RingTheory.Sequence.IsRegular R₀ rs ∧ ∀ x ∈ rs, x ∈ IsLocalRing.maximalIdeal R₀ := by
  intro R₀ rs
  have hmem : ∀ x ∈ rs, x ∈ IsLocalRing.maximalIdeal R₀ := by
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R₀ (originIdeal r ℂ)]
    exact Ideal.subset_span (Set.mem_range_self i)
  refine ⟨⟨?_, ?_⟩, hmem⟩
  · -- `IsWeaklyRegular R₀ rs`: for each `k : Fin r`, `X k` is a non-zerodivisor mod `(X 0, ..., X (k-1))` in `R₀`!
    rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
    intro idx
    have hlen : rs.length = r := List.length_ofFn
    let k : Fin r := ⟨idx.val, hlen ▸ idx.isLt⟩
    have hget : rs[idx] = algebraMap (StdPoly r ℂ) R₀ (MvPolynomial.X k) := by
      simp [rs, k]
    rw [hget]
    intro q₁ q₂ hmul
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    rw [Submodule.Quotient.eq]
    have hdiff : algebraMap (StdPoly r ℂ) R₀ (MvPolynomial.X k) • (x₁ - x₂) ∈
        Ideal.ofList (rs.take idx.val) • (⊤ : Submodule R₀ R₀) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_sub, smul_sub, sub_eq_zero]
      exact hmul
    rw [smul_eq_mul, Ideal.mul_top] at hdiff ⊢
    let I_k : Ideal (StdPoly r ℂ) :=
      Ideal.span { p : StdPoly r ℂ | ∃ j : Fin r, j.val < k.val ∧ p = MvPolynomial.X j }
    have htake_eq : Ideal.ofList (rs.take idx.val) = Ideal.map (algebraMap (StdPoly r ℂ) R₀) I_k := by
      rw [Ideal.ofList, Ideal.map_span]
      congr 1; ext y
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · intro hy
        rw [List.mem_iff_getElem] at hy
        rcases hy with ⟨j, hj, rfl⟩
        have hj_lt : j < k.val := lt_of_lt_of_le hj (List.length_take_le idx.val rs)
        refine ⟨MvPolynomial.X ⟨j, lt_trans hj_lt k.isLt⟩, ⟨⟨j, lt_trans hj_lt k.isLt⟩, hj_lt, rfl⟩, ?_⟩
        simp [rs]
      · rintro ⟨_, ⟨j, hjk, rfl⟩, rfl⟩
        rw [List.mem_iff_getElem]
        refine ⟨j.val, ?_, ?_⟩
        · rw [List.length_take]
          exact lt_min hjk (hlen.symm ▸ j.isLt)
        · simp [rs]
    rw [htake_eq] at hdiff ⊢
    obtain ⟨⟨a, s⟩, hfrac⟩ := IsLocalization.surj (originIdeal r ℂ).primeCompl (x₁ - x₂)
    have hprod_mem : algebraMap (StdPoly r ℂ) R₀ (a * MvPolynomial.X k) ∈
        Ideal.map (algebraMap (StdPoly r ℂ) R₀) I_k := by
      have h1 : algebraMap (StdPoly r ℂ) R₀ (a * MvPolynomial.X k) =
          algebraMap (StdPoly r ℂ) R₀ s * (algebraMap (StdPoly r ℂ) R₀ (MvPolynomial.X k) • (x₁ - x₂)) := by
        rw [map_mul, smul_eq_mul, ← hfrac]; ring
      rw [h1]
      exact Ideal.mul_mem_left _ _ hdiff
    rw [IsLocalization.mem_map_algebraMap_iff (originIdeal r ℂ).primeCompl R₀] at hprod_mem
    rcases hprod_mem with ⟨⟨b, t⟩, hbt⟩
    have heq_loc : algebraMap (StdPoly r ℂ) R₀ (t.val * (a * MvPolynomial.X k)) =
        algebraMap (StdPoly r ℂ) R₀ b.val := by
      rw [map_mul, ← hbt, mul_comm]
    rw [IsLocalization.eq_iff_exists (originIdeal r ℂ).primeCompl R₀] at heq_loc
    rcases heq_loc with ⟨u, hu⟩
    have hu_mem : (u.val * t.val * a) * MvPolynomial.X k ∈ I_k := by
      have h1 : (u.val * t.val * a) * MvPolynomial.X k = u.val * b.val := by
        calc (u.val * t.val * a) * MvPolynomial.X k
            = u.val * (t.val * (a * MvPolynomial.X k)) := by ring
          _ = u.val * b.val := hu
      rw [h1]; exact I_k.mul_mem_left u.val b.property
    have huta_mem : u.val * t.val * a ∈ I_k := stdPoly_coord_nzd k _ hu_mem
    have hunit : IsUnit (algebraMap (StdPoly r ℂ) R₀ (u.val * t.val * s.val)) := by
      have hmem_pc : u.val * t.val * s.val ∈ (originIdeal r ℂ).primeCompl :=
        Submonoid.mul_mem _ (Submonoid.mul_mem _ u.property t.property) s.property
      exact IsLocalization.map_units R₀ ⟨_, hmem_pc⟩
    obtain ⟨v, hv⟩ := hunit
    have hback : x₁ - x₂ = ((v⁻¹ : R₀ˣ) : R₀) * algebraMap (StdPoly r ℂ) R₀ (u.val * t.val * a) := by
      apply (Units.mul_left_inj v).mp
      rw [mul_right_comm, Units.inv_mul, one_mul, hv, map_mul, map_mul]
      have hfrac' : (x₁ - x₂) * algebraMap (StdPoly r ℂ) R₀ s.val = algebraMap (StdPoly r ℂ) R₀ a := hfrac
      calc (x₁ - x₂) * (algebraMap (StdPoly r ℂ) R₀ u.val * algebraMap (StdPoly r ℂ) R₀ t.val *
              algebraMap (StdPoly r ℂ) R₀ s.val)
          = algebraMap (StdPoly r ℂ) R₀ u.val * algebraMap (StdPoly r ℂ) R₀ t.val *
              ((x₁ - x₂) * algebraMap (StdPoly r ℂ) R₀ s.val) := by ring
        _ = algebraMap (StdPoly r ℂ) R₀ (u.val * t.val * a) := by rw [hfrac', map_mul, map_mul]
    rw [hback]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ huta_mem)
  · rw [smul_eq_mul, Ideal.mul_top]
    intro htop
    have hle : Ideal.ofList rs ≤ IsLocalRing.maximalIdeal R₀ := by
      rw [Ideal.ofList, Ideal.span_le]
      intro x hx; exact hmem x hx
    exact (IsLocalRing.maximalIdeal.isMaximal R₀).ne_top (top_le_iff.mp (htop ▸ hle))

/-- `x`가 `M` 위의 비영인자이면 `I.depth M - 1 ≤ I.depth (QuotSMulTop x M)`이다! -/
lemma ideal_depth_quotSMulTop_ge {R : Type u} [CommRing R] (I : Ideal R)
    {M : Type u} [AddCommGroup M] [Module R M] {x : R} (hx : IsSMulRegular M x) :
    I.depth (ModuleCat.of R M) - 1 ≤ I.depth (ModuleCat.of R (QuotSMulTop x M)) := by
  let f : M →ₗ[R] M := LinearMap.lsmul R M x
  let g : M →ₗ[R] QuotSMulTop x M := Submodule.mkQ (x • (⊤ : Submodule R M))
  have hgf : g.comp f = 0 := by
    ext m
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, g, f, LinearMap.lsmul_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul m x ⊤ Submodule.mem_top
  let S : CategoryTheory.ShortComplex (ModuleCat.{u} R) :=
    CategoryTheory.ShortComplex.mk
      (ModuleCat.ofHom f)
      (ModuleCat.ofHom g)
      (by ext m; exact LinearMap.congr_fun hgf m)
  have hmono : CategoryTheory.Mono S.f :=
    (ModuleCat.mono_iff_injective S.f).mpr hx
  have hepi : CategoryTheory.Epi S.g :=
    (ModuleCat.epi_iff_surjective S.g).mpr (Submodule.mkQ_surjective _)
  have hexact : S.Exact := by
    rw [CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro m
    simp only [S, g, f, ModuleCat.hom_ofHom, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hm
      rcases (Submodule.mem_smul_pointwise_iff_exists m x ⊤).mp hm with ⟨n, -, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact Submodule.smul_mem_pointwise_smul n x ⊤ Submodule.mem_top
  have hSE : S.ShortExact := ⟨hexact⟩
  have hbound := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
    (ModuleCat.of R (Shrink.{u} (R ⧸ I))) S hSE
  have hmin : I.depth (ModuleCat.of R M) - 1 ≤
      I.depth (ModuleCat.of R M) ⊓ (I.depth (ModuleCat.of R M) - 1) :=
    le_inf tsub_le_self le_rfl
  exact le_trans hmin hbound

/-- 길이 `rs.length`의 정칙열 `rs`로 나눈 몫 모듈의 깊이는 최대 `rs.length`만큼만 감소한다! -/
lemma ideal_depth_quot_ofList_ge {R : Type u} [CommRing R] (I : Ideal R)
    (rs : List R) {M : Type u} [AddCommGroup M] [Module R M]
    (hreg : RingTheory.Sequence.IsRegular M rs) :
    I.depth (ModuleCat.of R M) - (rs.length : ℕ∞) ≤
      I.depth (ModuleCat.of R (M ⧸ (Ideal.ofList rs • (⊤ : Submodule R M)))) := by
  induction rs generalizing M with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, tsub_zero]
    have e : (M ⧸ (Ideal.ofList ([] : List R) • (⊤ : Submodule R M))) ≃ₗ[R] M :=
      Submodule.quotEquivOfEqBot _ (by rw [Ideal.ofList_nil, Submodule.bot_smul])
    rw [Ideal.depth_eq_of_linearEquiv I e]
  | cons x rs' ih =>
    obtain ⟨hx, hreg'⟩ := (RingTheory.Sequence.isRegular_cons_iff M x rs').mp hreg
    let e := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs'
    rw [Ideal.depth_eq_of_linearEquiv I e]
    have hstep1 : I.depth (ModuleCat.of R M) - 1 ≤ I.depth (ModuleCat.of R (QuotSMulTop x M)) :=
      ideal_depth_quotSMulTop_ge I hx
    have hstep2 := ih hreg'
    calc I.depth (ModuleCat.of R M) - ((x :: rs').length : ℕ∞)
        = (I.depth (ModuleCat.of R M) - 1) - (rs'.length : ℕ∞) := by
            rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm, tsub_tsub]
      _ ≤ I.depth (ModuleCat.of R (QuotSMulTop x M)) - (rs'.length : ℕ∞) :=
            tsub_le_tsub_right hstep1 _
      _ ≤ I.depth (ModuleCat.of R (QuotSMulTop x M ⧸ (Ideal.ofList rs' • (⊤ : Submodule R (QuotSMulTop x M))))) :=
            hstep2

/-- **핵심 정리 39C1.1 (고립영점 아이디얼의 동시 국소 정칙열 추출)**:
`r ≥ 1`, `L`개의 점에 대응하는 `r`-튜플 `f : Fin L → Fin r → StdPoly r ℂ`에 대해,
각 `β : Fin L`에서 `f β 0, ..., f β (r-1)`이 원점을 고립영점으로 자른다면
(즉 `∀ 𝔭 : Ideal (StdPoly r ℂ), 𝔭.IsPrime → Ideal.span (Set.range (f β)) ≤ 𝔭 → 𝔭 ≤ originIdeal r ℂ → 𝔭 = originIdeal r ℂ`),
`r × r` 복소수 행렬 `C : Matrix (Fin r) (Fin r) ℂ`이 존재하여,
선형결합 `g β a := ∑ b : Fin r, C a b • f β b`들이 **모든 `β : Fin L`에서 동시에**
원점 국소 정칙열을 이룬다!
(증명: `R₀ = Localization.AtPrime (originIdeal r ℂ)`의 깊이가 `≥ r`이고,
Rees 정리 + 유한개 연관소아이디얼 회피로 `a = 0, ..., r-1`을 귀납적으로 선택!) -/
theorem exists_simultaneous_regular_linear_comb {r L : ℕ}
    (f : Fin L → Fin r → StdPoly r ℂ)
    (hvan0 : ∀ β a, f β a ∈ originIdeal r ℂ)
    (hisol : ∀ β : Fin L, ∀ 𝔭 : Ideal (StdPoly r ℂ),
      𝔭.IsPrime → Ideal.span (Set.range (f β)) ≤ 𝔭 → 𝔭 ≤ originIdeal r ℂ → 𝔭 = originIdeal r ℂ) :
    ∃ C : Matrix (Fin r) (Fin r) ℂ,
      ∀ β : Fin L, ∀ a : Fin r, ∀ x : StdPoly r ℂ,
        let g (b : Fin r) : StdPoly r ℂ := ∑ c : Fin r, C b c • f β c
        let I_a : Ideal (StdPoly r ℂ) := Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = g b }
        (∃ t ∉ originIdeal r ℂ, t * (x * g a) ∈ I_a) →
        ∃ s ∉ originIdeal r ℂ, s * x ∈ I_a := by
  classical
  let R₀ := Localization.AtPrime (originIdeal r ℂ)
  let φ : StdPoly r ℂ →+* R₀ := algebraMap (StdPoly r ℂ) R₀
  let 𝔪₀ : Ideal R₀ := IsLocalRing.maximalIdeal R₀
  have hQ_le_m : ∀ β : Fin L, Ideal.map φ (Ideal.span (Set.range (f β))) ≤ 𝔪₀ := fun β => by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    change φ (f β a) ∈ 𝔪₀
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R₀ (originIdeal r ℂ)]
    exact hvan0 β a
  have hQ_ne_top : ∀ β : Fin L, Ideal.map φ (Ideal.span (Set.range (f β))) ≠ ⊤ := fun β htop =>
    (IsLocalRing.maximalIdeal.isMaximal R₀).ne_top (top_le_iff.mp (htop ▸ hQ_le_m β))
  -- Step 1: For each `β`, `Q_β := Ideal.map φ (span (range (f β)))` has `Q_β.depth R₀ ≥ r`!
  have hdepth_R₀ : ∀ β : Fin L,
      let Q_β : Ideal R₀ := Ideal.map φ (Ideal.span (Set.range (f β)))
      (r : ℕ∞) ≤ Q_β.depth (ModuleCat.of R₀ R₀) := fun β => by
    intro Q_β
    have hsupp : PrimeSpectrum.zeroLocus (Q_β : Set R₀) = PrimeSpectrum.zeroLocus (𝔪₀ : Set R₀) := by
      ext 𝔭
      simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      constructor
      · intro hQ𝔭
        have hle_orig : 𝔭.asIdeal.comap φ ≤ originIdeal r ℂ := by
          have h1 : 𝔭.asIdeal ≤ 𝔪₀ := IsLocalRing.le_maximalIdeal 𝔭.isPrime.ne_top
          intro x hx
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R₀ (originIdeal r ℂ) x).mp (h1 hx)
        have hf_le : Ideal.span (Set.range (f β)) ≤ 𝔭.asIdeal.comap φ :=
          Ideal.map_le_iff_le_comap.mp hQ𝔭
        have heq_orig : 𝔭.asIdeal.comap φ = originIdeal r ℂ :=
          hisol β (𝔭.asIdeal.comap φ) (Ideal.comap_isPrime φ 𝔭.asIdeal) hf_le hle_orig
        have hmap_eq : Ideal.map φ (𝔭.asIdeal.comap φ) = 𝔭.asIdeal :=
          IsLocalization.map_under (originIdeal r ℂ).primeCompl R₀ 𝔭.asIdeal
        have hmap_m : Ideal.map φ (originIdeal r ℂ) = 𝔪₀ :=
          Localization.AtPrime.map_eq_maximalIdeal
        have h𝔭_eq : 𝔭.asIdeal = 𝔪₀ := by rw [← hmap_eq, heq_orig, hmap_m]
        rw [h𝔭_eq]
      · exact le_trans (hQ_le_m β)
    haveI : Nontrivial (R₀ ⧸ Q_β) := Submodule.Quotient.nontrivial_iff.mpr (hQ_ne_top β)
    have hsmul_Q : Q_β • (⊤ : Submodule R₀ R₀) < ⊤ := by
      rw [smul_eq_mul, Ideal.mul_top]
      exact (hQ_ne_top β).lt_top
    have hsmul_m : 𝔪₀ • (⊤ : Submodule R₀ R₀) < ⊤ := by
      rw [smul_eq_mul, Ideal.mul_top]
      exact (IsLocalRing.maximalIdeal.isMaximal R₀).ne_top.lt_top
    have hsupp_N : Module.support R₀ (ModuleCat.of R₀ (R₀ ⧸ Q_β)) =
        PrimeSpectrum.zeroLocus (Q_β : Set R₀) := by
      rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
    have hdepth_eq : Q_β.depth (ModuleCat.of R₀ R₀) = IsLocalRing.depth (ModuleCat.of R₀ R₀) := by
      have h1 := ModuleCat.depth_eq_depth_of_support_eq Q_β
        (ModuleCat.of R₀ (R₀ ⧸ Q_β)) (ModuleCat.of R₀ R₀) hsmul_Q hsupp_N
      have h2 := ModuleCat.depth_eq_depth_of_support_eq 𝔪₀
        (ModuleCat.of R₀ (R₀ ⧸ Q_β)) (ModuleCat.of R₀ R₀) hsmul_m (hsupp_N.trans hsupp)
      exact h1.symm.trans h2
    rw [hdepth_eq, IsLocalRing.depth_eq_sSup_length_isRegular]
    obtain ⟨hreg, hmem⟩ := origin_local_coords_isRegular r
    refine le_sSup ⟨List.ofFn fun i : Fin r => φ (MvPolynomial.X i), hreg, hmem, by simp⟩
  -- Step 2: By induction on `k ≤ r`, construct rows `0, ..., k - 1` of `C` so that at every `β`,
  -- `g β 0, ..., g β (k - 1)` is a regular sequence in `R₀`!
  suffices hind : ∀ k ≤ r, ∃ (rows : Fin k → Fin r → ℂ),
      ∀ β : Fin L,
        let g (b : Fin k) : StdPoly r ℂ := ∑ c : Fin r, rows b c • f β c
        RingTheory.Sequence.IsRegular R₀ (List.ofFn fun b : Fin k => φ (g b)) by
    obtain ⟨rows, hrows⟩ := hind r le_rfl
    refine ⟨Matrix.of rows, fun β a x ⟨t, ht_nm, htx⟩ => ?_⟩
    let g (b : Fin r) : StdPoly r ℂ := ∑ c : Fin r, rows b c • f β c
    let I_a : Ideal (StdPoly r ℂ) := Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = g b }
    have hreg := (RingTheory.Sequence.isWeaklyRegular_iff_Fin R₀ _).mp (hrows β).1 ⟨a.val, by simp⟩
    have hget : (List.ofFn fun b : Fin r => φ (g b))[a.val]'(by simp) = φ (g a) := by simp
    change IsSMulRegular _ ((List.ofFn fun b : Fin r => φ (g b))[a.val]'(by simp)) at hreg
    rw [hget] at hreg
    have htake : Ideal.ofList ((List.ofFn fun b : Fin r => φ (g b)).take a.val) = Ideal.map φ I_a := by
      rw [Ideal.ofList, Ideal.map_span]
      congr 1; ext y
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · intro hy
        rw [List.mem_iff_getElem] at hy
        rcases hy with ⟨j, hj, rfl⟩
        have hj_lt : j < a.val := lt_of_lt_of_le hj (List.length_take_le a.val _)
        refine ⟨g ⟨j, lt_trans hj_lt a.isLt⟩, ⟨⟨j, lt_trans hj_lt a.isLt⟩, hj_lt, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨b, hba, rfl⟩, rfl⟩
        rw [List.mem_iff_getElem]
        refine ⟨b.val, ?_, by rw [List.getElem_take, List.getElem_ofFn]⟩
        rw [List.length_take, List.length_ofFn]
        exact lt_min hba b.isLt
    have hmul0 : φ (g a) • (Submodule.Quotient.mk (φ x) :
        R₀ ⧸ (Ideal.ofList ((List.ofFn fun b : Fin r => φ (g b)).take a.val) • (⊤ : Submodule R₀ R₀))) =
        φ (g a) • (0 : R₀ ⧸ _) := by
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        smul_eq_mul, Ideal.mul_top, htake]
      have hunit : IsUnit (φ t) := IsLocalization.map_units R₀ (⟨t, ht_nm⟩ : (originIdeal r ℂ).primeCompl)
      obtain ⟨u, hu⟩ := hunit
      have h1 : φ (g a) • φ x = ((u⁻¹ : R₀ˣ) : R₀) * φ (t * (x * g a)) := by
        rw [smul_eq_mul, map_mul, map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul, mul_comm]
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ htx)
    have hx_mem : φ x ∈ Ideal.map φ I_a := by
      have h0 := hreg hmul0
      rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top, htake] at h0
      exact h0
    rw [IsLocalization.mem_map_algebraMap_iff (originIdeal r ℂ).primeCompl R₀] at hx_mem
    rcases hx_mem with ⟨⟨b, s₁⟩, hb⟩
    have heq_loc : φ (s₁.val * x) = φ b.val := by rw [map_mul, ← hb, mul_comm]
    rw [IsLocalization.eq_iff_exists (originIdeal r ℂ).primeCompl R₀] at heq_loc
    rcases heq_loc with ⟨u, hu⟩
    refine ⟨u.val * s₁.val, Submonoid.mul_mem _ u.property s₁.property, ?_⟩
    rw [mul_assoc, hu]
    exact I_a.mul_mem_left u.val b.property
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun b => Fin.elim0 b, fun β => ?_⟩
    dsimp only
    have hnil : (List.ofFn fun b : Fin 0 => φ (∑ c : Fin r, (Fin.elim0 b : Fin r → ℂ) c • f β c)) = [] := rfl
    rw [hnil]
    exact RingTheory.Sequence.IsRegular.nil R₀ R₀
  | succ k' ih =>
    intro hkr
    obtain ⟨rows, hrows⟩ := ih (by omega)
    let g_prev (β : Fin L) (b : Fin k') : StdPoly r ℂ := ∑ c : Fin r, rows b c • f β c
    let rs_prev (β : Fin L) : List R₀ := List.ofFn fun b : Fin k' => φ (g_prev β b)
    let J_prev (β : Fin L) : Ideal R₀ := Ideal.ofList (rs_prev β)
    -- Step 2a: For each `β`, `∃ z ∈ Q_β, IsSMulRegular (R₀ ⧸ (J_prev β • ⊤)) z`!
    have hex_reg_R₀ : ∀ β : Fin L,
        ∃ z ∈ Ideal.map φ (Ideal.span (Set.range (f β))),
          IsSMulRegular (R₀ ⧸ (J_prev β • (⊤ : Submodule R₀ R₀))) z := fun β => by
      let Q_β : Ideal R₀ := Ideal.map φ (Ideal.span (Set.range (f β)))
      let M_β := R₀ ⧸ (J_prev β • (⊤ : Submodule R₀ R₀))
      have hdepth_ge : (1 : ℕ∞) ≤ Q_β.depth (ModuleCat.of R₀ M_β) := by
        have h1 := ideal_depth_quot_ofList_ge Q_β (rs_prev β) (hrows β)
        have hlen : (rs_prev β).length = k' := List.length_ofFn
        rw [hlen] at h1
        have h2 : (1 : ℕ∞) ≤ (r : ℕ∞) - (k' : ℕ∞) := by
          rw [← ENat.natCast_sub]
          exact_mod_cast (by omega : 1 ≤ r - k')
        exact le_trans h2 (le_trans (tsub_le_tsub_right (hdepth_R₀ β) _) h1)
      haveI hnt_M : Nontrivial M_β := Submodule.Quotient.nontrivial_iff.mpr (hrows β).2.symm
      rw [IsLocalRing.ideal_depth_eq_sSup_length_isRegular Q_β (hQ_ne_top β) (ModuleCat.of R₀ M_β)] at hdepth_ge
      by_contra hno
      push Not at hno
      have hsSup_zero : sSup {(List.length rs : ℕ∞) | (rs : List R₀)
          (_ : RingTheory.Sequence.IsRegular M_β rs) (_ : ∀ x ∈ rs, x ∈ Q_β)} ≤ 0 := by
        refine sSup_le ?_
        rintro _ ⟨rs, hreg_rs, hmem_rs, rfl⟩
        cases rs with
        | nil => simp
        | cons z rs' =>
          exfalso
          have hz_reg : IsSMulRegular M_β z :=
            ((RingTheory.Sequence.isRegular_cons_iff M_β z rs').mp hreg_rs).1
          exact hno z (hmem_rs z List.mem_cons_self) hz_reg
      have h10 : (1 : ℕ∞) ≤ 0 := le_trans hdepth_ge hsSup_zero
      exact absurd h10 (by decide)
    -- Step 2b: Avoid ALL associated primes of `M_β` across ALL `β : Fin L` simultaneously via `exists_not_mem_finset_subspaces`!
    let φ_β (β : Fin L) : (Fin r → ℂ) →ₗ[ℂ] R₀ :=
      { toFun := fun c => ∑ a : Fin r, (c a : ℂ) • φ (f β a)
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun t c => by simp [Finset.smul_sum, smul_smul] }
    have hfin_ass : ∀ β : Fin L,
        (associatedPrimes R₀ (R₀ ⧸ (J_prev β • (⊤ : Submodule R₀ R₀)))).Finite :=
      fun β => associatedPrimes.finite R₀ _
    let Sub : Finset (Submodule ℂ (Fin r → ℂ)) :=
      Finset.univ.biUnion fun β : Fin L =>
        (hfin_ass β).toFinset.image fun 𝔭 => (𝔭.restrictScalars ℂ).comap (φ_β β)
    have hproper : ∀ W ∈ Sub, W ≠ ⊤ := by
      intro W hW htop
      rcases Finset.mem_biUnion.mp hW with ⟨β, _, hWβ⟩
      rcases Finset.mem_image.mp hWβ with ⟨𝔭, h𝔭_fin, rfl⟩
      have h𝔭_ass : 𝔭 ∈ associatedPrimes R₀ (R₀ ⧸ (J_prev β • (⊤ : Submodule R₀ R₀))) :=
        (hfin_ass β).mem_toFinset.mp h𝔭_fin
      have hQ_le_p : Ideal.map φ (Ideal.span (Set.range (f β))) ≤ 𝔭 := by
        rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
        rintro _ ⟨a, rfl⟩
        have hmem : Pi.single (M := fun _ : Fin r => ℂ) a (1 : ℂ) ∈ (𝔭.restrictScalars ℂ).comap (φ_β β) :=
          htop.symm ▸ Submodule.mem_top
        rw [Submodule.mem_comap] at hmem
        have hval : φ_β β (Pi.single (M := fun _ : Fin r => ℂ) a (1 : ℂ)) = φ (f β a) := by
          dsimp only [φ_β, LinearMap.coe_mk, AddHom.coe_mk]
          have hterm : ∀ b : Fin r, (Pi.single (M := fun _ : Fin r => ℂ) a (1 : ℂ) b) • φ (f β b) =
              if b = a then φ (f β a) else 0 := fun b => by
            by_cases hba : b = a
            · subst hba; simp
            · simp [Pi.single_eq_of_ne hba, hba]
          simp [hterm]
        rw [hval] at hmem
        exact hmem
      obtain ⟨z, hzQ, hz_reg⟩ := hex_reg_R₀ β
      have hz_p : z ∈ 𝔭 := hQ_le_p hzQ
      have hz_zd : z ∈ { x : R₀ | ∃ y : R₀ ⧸ (J_prev β • (⊤ : Submodule R₀ R₀)), y ≠ 0 ∧ x • y = 0 } := by
        rw [← biUnion_associatedPrimes_eq_zero_divisors]
        exact Set.mem_biUnion h𝔭_ass hz_p
      rcases hz_zd with ⟨y, hy0, hzy⟩
      exact hy0 (hz_reg (show z • y = z • 0 by rw [hzy, smul_zero]))
    obtain ⟨c_new, hc_new⟩ := exists_not_mem_finset_subspaces Sub hproper
    let rows' : Fin (k' + 1) → Fin r → ℂ := Fin.snoc rows c_new
    refine ⟨rows', fun β => ?_⟩
    dsimp only
    have hlist : (List.ofFn fun b : Fin (k' + 1) => φ (∑ c : Fin r, rows' b c • f β c)) =
        rs_prev β ++ [φ (∑ c : Fin r, c_new c • f β c)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      have h1 : (List.ofFn fun b : Fin k' => φ (∑ c : Fin r, rows' b.castSucc c • f β c)) = rs_prev β := by
        dsimp only [rs_prev, g_prev, rows']
        refine congrArg List.ofFn (funext fun b => congrArg φ ?_)
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fin.snoc_castSucc]
      have h2 : φ (∑ c : Fin r, rows' (Fin.last k') c • f β c) = φ (∑ c : Fin r, c_new c • f β c) := by
        refine congrArg φ (Finset.sum_congr rfl fun c _ => ?_)
        dsimp only [rows']; rw [Fin.snoc_last]
      rw [h1, h2]
    rw [hlist]
    have hnew_reg : IsSMulRegular (R₀ ⧸ (J_prev β • (⊤ : Submodule R₀ R₀)))
        (φ (∑ c : Fin r, c_new c • f β c)) := by
      have hφ_eq : φ (∑ c : Fin r, c_new c • f β c) = φ_β β c_new := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        rfl
      rw [hφ_eq]
      intro y₁ y₂ hmul
      by_contra hne
      have hdiff0 : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hne
      have hmul' : (φ_β β c_new) • y₁ = (φ_β β c_new) • y₂ := hmul
      have hmul0 : (φ_β β c_new) • (y₁ - y₂) = 0 := by rw [smul_sub, hmul', sub_self]
      have hmem_zd : φ_β β c_new ∈ ⋃ 𝔭 ∈ associatedPrimes R₀ (R₀ ⧸ (J_prev β • (⊤ : Submodule R₀ R₀))), (𝔭 : Set R₀) := by
        rw [biUnion_associatedPrimes_eq_zero_divisors]
        exact ⟨y₁ - y₂, hdiff0, hmul0⟩
      rcases Set.mem_iUnion₂.mp hmem_zd with ⟨𝔭, h𝔭_ass, hmem_p⟩
      have hW_mem : (𝔭.restrictScalars ℂ).comap (φ_β β) ∈ Sub :=
        Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ β,
          Finset.mem_image.mpr ⟨𝔭, (hfin_ass β).mem_toFinset.mpr h𝔭_ass, rfl⟩⟩
      exact hc_new _ hW_mem hmem_p
    have hweak : RingTheory.Sequence.IsWeaklyRegular R₀ (rs_prev β ++ [φ (∑ c : Fin r, c_new c • f β c)]) :=
      (RingTheory.Sequence.isWeaklyRegular_append_iff R₀ (rs_prev β) _).mpr
        ⟨(hrows β).1, (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr hnew_reg⟩
    refine ⟨hweak, ?_⟩
    rw [smul_eq_mul, Ideal.mul_top]
    intro htop
    have hle_m : Ideal.ofList (rs_prev β ++ [φ (∑ c : Fin r, c_new c • f β c)]) ≤ 𝔪₀ := by
      rw [Ideal.ofList, Ideal.span_le]
      intro y hy
      rcases List.mem_append.mp hy with h1 | h2
      · rw [List.mem_ofFn] at h1
        rcases h1 with ⟨b, rfl⟩
        change φ (g_prev β b) ∈ IsLocalRing.maximalIdeal R₀
        rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R₀ (originIdeal r ℂ)]
        refine Ideal.sum_mem _ fun c _ => ?_
        rw [MvPolynomial.smul_eq_C_mul]
        exact (originIdeal r ℂ).mul_mem_left _ (hvan0 β c)
      · rw [List.mem_singleton.mp h2]
        change φ (∑ c : Fin r, c_new c • f β c) ∈ IsLocalRing.maximalIdeal R₀
        rw [IsLocalization.AtPrime.to_map_mem_maximal_iff R₀ (originIdeal r ℂ)]
        refine Ideal.sum_mem _ fun c _ => ?_
        rw [MvPolynomial.smul_eq_C_mul]
        exact (originIdeal r ℂ).mul_mem_left _ (hvan0 β c)
    exact (IsLocalRing.maximalIdeal.isMaximal R₀).ne_top (top_le_iff.mp (htop ▸ hle_m))

end DepthRegularExtraction

/-! ## 3. 원뿔 국소화 가교 (`elimZ`, `thetaHom`, `backSubst`) 및 고립영점 토러스 Bézout 정리 -/

section ConeBridge

/-- 변수 매장 `embed : StdPoly r ℂ →ₐ[ℂ] StdPoly (r + 1) ℂ` (`X i ↦ X i.succ`). -/
noncomputable def embedSucc (r : ℕ) : StdPoly r ℂ →ₐ[ℂ] StdPoly (r + 1) ℂ :=
  MvPolynomial.aeval fun i : Fin r => (MvPolynomial.X i.succ : StdPoly (r + 1) ℂ)

lemma finSuccEquiv_C_apply {r : ℕ} (a : ℂ) :
    MvPolynomial.finSuccEquiv ℂ r (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
  simp only [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]

lemma finSuccEquiv_embedSucc (r : ℕ) (h : StdPoly r ℂ) :
    MvPolynomial.finSuccEquiv ℂ r (embedSucc r h) = Polynomial.C h := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    have hc : embedSucc r (MvPolynomial.C a) = MvPolynomial.C a := by
      simp [embedSucc]
    rw [hc, finSuccEquiv_C_apply]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, embedSucc, MvPolynomial.aeval_X,
      MvPolynomial.finSuccEquiv_X_succ, ← map_mul]

lemma coeff_zero_finSuccEquiv_mem_originIdeal {r : ℕ} (t : StdPoly (r + 1) ℂ) :
    (MvPolynomial.finSuccEquiv ℂ r t).coeff 0 ∈ originIdeal r ℂ ↔ t ∈ originIdeal (r + 1) ℂ := by
  rw [originIdeal_eq_ker_eval_zero, originIdeal_eq_ker_eval_zero, RingHom.mem_ker, RingHom.mem_ker]
  have hev : MvPolynomial.eval (0 : Fin r → ℂ) ((MvPolynomial.finSuccEquiv ℂ r t).coeff 0) =
      MvPolynomial.eval (0 : Fin (r + 1) → ℂ) t := by
    induction t using MvPolynomial.induction_on with
    | C a =>
      rw [finSuccEquiv_C_apply, Polynomial.coeff_C_zero, MvPolynomial.eval_C, MvPolynomial.eval_C]
    | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      refine Fin.cases ?_ ?_ j
      · rw [map_mul, MvPolynomial.finSuccEquiv_X_zero, Polynomial.coeff_mul_X_zero, map_zero,
          map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero]
      · intro i
        rw [map_mul, MvPolynomial.finSuccEquiv_X_succ, Polynomial.coeff_mul_C, map_mul,
          MvPolynomial.eval_X, Pi.zero_apply, mul_zero, map_mul, MvPolynomial.eval_X,
          Pi.zero_apply, mul_zero]
  rw [hev]

lemma mem_map_embedSucc_iff {r : ℕ} (I : Ideal (StdPoly r ℂ)) (p : StdPoly (r + 1) ℂ) :
    p ∈ Ideal.map (embedSucc r).toRingHom I ↔
      ∀ k : ℕ, (MvPolynomial.finSuccEquiv ℂ r p).coeff k ∈ I := by
  let e := MvPolynomial.finSuccEquiv ℂ r
  constructor
  · intro hp
    let J : Ideal (StdPoly (r + 1) ℂ) :=
      { carrier := { q | ∀ k : ℕ, (e q).coeff k ∈ I }
        add_mem' := fun {a b} ha hb k => by
          rw [map_add, Polynomial.coeff_add]; exact I.add_mem (ha k) (hb k)
        zero_mem' := fun k => by simp [I.zero_mem]
        smul_mem' := fun c {a} ha k => by
          rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
          refine Ideal.sum_mem _ fun x _ => I.mul_mem_left _ (ha x.2) }
    have hle : Ideal.map (embedSucc r).toRingHom I ≤ J := by
      rw [Ideal.map_le_iff_le_comap]
      intro h hh k
      change (e (embedSucc r h)).coeff k ∈ I
      rw [finSuccEquiv_embedSucc, Polynomial.coeff_C]
      split_ifs
      · exact hh
      · exact I.zero_mem
    exact hle hp
  · intro hk
    have hsum : e p = ∑ k ∈ (e p).support, Polynomial.C ((e p).coeff k) * Polynomial.X ^ k :=
      Polynomial.as_sum_support_C_mul_X_pow (e p)
    have hp_eq : p = ∑ k ∈ (e p).support, embedSucc r ((e p).coeff k) * (MvPolynomial.X 0) ^ k := by
      apply e.injective
      rw [map_sum]
      conv_lhs => rw [hsum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, finSuccEquiv_embedSucc]
      simp [e, MvPolynomial.finSuccEquiv_X_zero]
    rw [hp_eq]
    refine Ideal.sum_mem _ fun k _ => ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hk k))

/-- 소아이디얼 밖의 원소들의 유한곱은 소아이디얼에 속하지 않는다. -/
lemma prod_not_mem_prime {R ι : Type*} [CommRing R] {P : Ideal R} (hP : P.IsPrime)
    (S : Finset ι) (f : ι → R) (hf : ∀ i ∈ S, f i ∉ P) :
    (∏ i ∈ S, f i) ∉ P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    intro h1
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hmem
    rcases hP.mem_or_mem hmem with h1 | h2
    · exact hf a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) h2

/-- **원점 국소 비영인자 다항식 1변수 확장 (`nzd_lift_embedSucc`)**:
`StdPoly r ℂ`의 `originIdeal r ℂ`에서 `g`가 `I`의 국소 비영인자이면,
`StdPoly (r + 1) ℂ`의 `originIdeal (r + 1) ℂ`에서도 `embedSucc r g`가 `Ideal.map (embedSucc r) I`의 국소 비영인자이다! -/
lemma nzd_lift_embedSucc {r : ℕ} (I : Ideal (StdPoly r ℂ)) (g : StdPoly r ℂ)
    (hnzd : ∀ x : StdPoly r ℂ, (∃ t ∉ originIdeal r ℂ, t * (x * g) ∈ I) →
      ∃ s ∉ originIdeal r ℂ, s * x ∈ I)
    (x : StdPoly (r + 1) ℂ)
    (ht : ∃ t ∉ originIdeal (r + 1) ℂ,
      t * (x * embedSucc r g) ∈ Ideal.map (embedSucc r).toRingHom I) :
    ∃ s ∉ originIdeal (r + 1) ℂ, s * x ∈ Ideal.map (embedSucc r).toRingHom I := by
  classical
  rcases ht with ⟨t, ht_nm, htxg⟩
  let e := MvPolynomial.finSuccEquiv ℂ r
  have ht0 : (e t).coeff 0 ∉ originIdeal r ℂ :=
    fun h => ht_nm ((coeff_zero_finSuccEquiv_mem_originIdeal t).mp h)
  have htxg_coeff : ∀ k : ℕ, (e (t * (x * embedSucc r g))).coeff k ∈ I :=
    (mem_map_embedSucc_iff I _).mp htxg
  have hcoeff : ∀ k : ℕ, ∃ s ∉ originIdeal r ℂ, s * (e x).coeff k ∈ I := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      choose sf hsf_nm hsf_mem using fun j : Fin k => ih j.val j.isLt
      let S : StdPoly r ℂ := ∏ j : Fin k, sf j
      have hS_nm : S ∉ originIdeal r ℂ :=
        prod_not_mem_prime (originIdeal_isPrime r) Finset.univ sf (fun j _ => hsf_nm j)
      have hS_kills : ∀ j < k, S * (e x).coeff j ∈ I := fun j hjk => by
        let jf : Fin k := ⟨j, hjk⟩
        have hfac : S = (∏ i ∈ Finset.univ.erase jf, sf i) * sf jf := by
          rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ sf (Finset.mem_univ jf)).symm
        rw [hfac, mul_assoc]
        exact I.mul_mem_left _ (hsf_mem jf)
      have hcoeff_k : (e (t * (x * embedSucc r g))).coeff k =
          (∑ j ∈ Finset.range (k + 1), (e t).coeff (k - j) * (e x).coeff j) * g := by
        rw [map_mul, map_mul, finSuccEquiv_embedSucc, ← mul_assoc, Polynomial.coeff_mul_C,
          Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (e t).coeff a * (e x).coeff b)]
        congr 1
        rw [← Finset.sum_range_reflect (fun j => (e t).coeff (k - j) * (e x).coeff j) (k + 1)]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : k - (k - j) = j := Nat.sub_sub_self hj'
        have h1 : k + 1 - 1 - j = k - j := by omega
        rw [h1, hsub]
      have hmem_k : S * ((∑ j ∈ Finset.range (k + 1), (e t).coeff (k - j) * (e x).coeff j) * g) ∈ I := by
        rw [← hcoeff_k]; exact I.mul_mem_left S (htxg_coeff k)
      rw [Finset.sum_range_succ, Nat.sub_self, add_mul, mul_add] at hmem_k
      have hprev_mem : S * ((∑ j ∈ Finset.range k, (e t).coeff (k - j) * (e x).coeff j) * g) ∈ I := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Ideal.sum_mem _ fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hrw : S * ((e t).coeff (k - j) * (e x).coeff j * g) =
            ((e t).coeff (k - j) * g) * (S * (e x).coeff j) := by ring
        rw [hrw]
        exact I.mul_mem_left _ (hS_kills j hjk)
      have hlast_mem : (S * (e t).coeff 0) * ((e x).coeff k * g) ∈ I := by
        have hsub := I.sub_mem hmem_k hprev_mem
        have heq : S * ((∑ j ∈ Finset.range k, (e t).coeff (k - j) * (e x).coeff j) * g) +
            S * ((e t).coeff 0 * (e x).coeff k * g) -
            S * ((∑ j ∈ Finset.range k, (e t).coeff (k - j) * (e x).coeff j) * g) =
            (S * (e t).coeff 0) * ((e x).coeff k * g) := by ring
        rwa [heq] at hsub
      have hSt0_nm : S * (e t).coeff 0 ∉ originIdeal r ℂ := fun h =>
        ((originIdeal_isPrime r).mem_or_mem h).elim hS_nm ht0
      exact hnzd ((e x).coeff k) ⟨S * (e t).coeff 0, hSt0_nm, hlast_mem⟩
  choose sc hsc_nm hsc_mem using hcoeff
  let d := (e x).natDegree
  let S_all : StdPoly r ℂ := ∏ k ∈ Finset.range (d + 1), sc k
  have hS_all_nm : S_all ∉ originIdeal r ℂ :=
    prod_not_mem_prime (originIdeal_isPrime r) (Finset.range (d + 1)) sc (fun k _ => hsc_nm k)
  refine ⟨embedSucc r S_all, ?_, ?_⟩
  · intro hmem
    have h0 := (coeff_zero_finSuccEquiv_mem_originIdeal (embedSucc r S_all)).mpr hmem
    rw [finSuccEquiv_embedSucc, Polynomial.coeff_C_zero] at h0
    exact hS_all_nm h0
  · rw [mem_map_embedSucc_iff]
    intro k
    rw [map_mul, finSuccEquiv_embedSucc, Polynomial.coeff_C_mul]
    by_cases hk : k ≤ d
    · have hk_mem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hfac : S_all = (∏ j ∈ (Finset.range (d + 1)).erase k, sc j) * sc k := by
        rw [mul_comm]; exact (Finset.mul_prod_erase _ sc hk_mem).symm
      rw [hfac, mul_assoc]
      exact I.mul_mem_left _ (hsc_mem k)
    · have h0 : (e x).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, mul_zero]; exact I.zero_mem

/-- `Y_0, X_0, ..., X_{r-1}`만을 포함하는 부분환 매장 `inclYX : StdPoly (r + 1) ℂ →ₐ[ℂ] StdPoly (2 * r + 1) ℂ`. -/
noncomputable def inclYX (r : ℕ) : StdPoly (r + 1) ℂ →ₐ[ℂ] StdPoly (2 * r + 1) ℂ :=
  MvPolynomial.aeval fun j : Fin (r + 1) =>
    Fin.cases (MvPolynomial.X (varY0 r)) (fun i => MvPolynomial.X (varX r i)) j

lemma inclYX_X_zero (r : ℕ) : inclYX r (MvPolynomial.X 0) = MvPolynomial.X (varY0 r) := by
  simp [inclYX]

lemma inclYX_X_succ (r : ℕ) (i : Fin r) : inclYX r (MvPolynomial.X i.succ) = MvPolynomial.X (varX r i) := by
  simp [inclYX]

/-- 토러스 좌표 곱 `prodX r = ∏ i : Fin r, X_i ∈ StdPoly (2 * r + 1) ℂ`. -/
noncomputable def prodX (r : ℕ) : StdPoly (2 * r + 1) ℂ :=
  ∏ i : Fin r, MvPolynomial.X (varX r i)

lemma pointEval_prodX {r : ℕ} (p : Fin r → ℂ) (hp : ∀ i, p i ≠ 0) :
    pointEval p (prodX r) = ∏ i : Fin r, p i := by
  dsimp only [prodX]
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only [pointEval, varX]
  rw [MvPolynomial.aeval_X]
  have h0 : ¬ (i.val + 1 = 0) := by omega
  have hx : i.val + 1 ≤ r := by omega
  rw [dif_neg h0, dif_pos hx]
  have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin r) = i := Fin.ext (by simp)
  rw [hfin]

lemma prodX_not_mem_pointIdeal {r : ℕ} (p : Fin r → ℂ) (hp : ∀ i, p i ≠ 0) :
    prodX r ∉ pointIdeal p := by
  intro hmem
  have h0 : pointEval p (prodX r) = 0 := hmem
  rw [pointEval_prodX p hp] at h0
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hp i) h0

/-- 단항식 지수 `s : Fin (2 * r + 1) →₀ ℕ`에서 `Z_i` 변수를 `X_i * Z_i = Y_0^2`로 소거한 `Fin (r + 1) →₀ ℕ` 지수. -/
noncomputable def elimZExp {r : ℕ} (N : ℕ) (s : Fin (2 * r + 1) →₀ ℕ) : Fin (r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin (r + 1) =>
    Fin.cases
      (s (varY0 r) + 2 * ∑ i : Fin r, s (varZ r i))
      (fun i => s (varX r i) + (N - s (varZ r i)))
      j

lemma elimZExp_zero {r : ℕ} (N : ℕ) (s : Fin (2 * r + 1) →₀ ℕ) :
    elimZExp N s 0 = s (varY0 r) + 2 * ∑ i : Fin r, s (varZ r i) := by
  simp [elimZExp]

lemma elimZExp_succ {r : ℕ} (N : ℕ) (s : Fin (2 * r + 1) →₀ ℕ) (i : Fin r) :
    elimZExp N s i.succ = s (varX r i) + (N - s (varZ r i)) := by
  simp [elimZExp]

lemma elimZExp_add {r : ℕ} {N₁ N₂ : ℕ} {s₁ s₂ : Fin (2 * r + 1) →₀ ℕ}
    (h1 : ∀ i : Fin r, s₁ (varZ r i) ≤ N₁) (h2 : ∀ i : Fin r, s₂ (varZ r i) ≤ N₂) :
    elimZExp (N₁ + N₂) (s₁ + s₂) = elimZExp N₁ s₁ + elimZExp N₂ s₂ := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp only [Finsupp.add_apply, elimZExp_zero, Finset.sum_add_distrib]; ring
  · intro i
    have hi1 := h1 i
    have hi2 := h2 i
    simp only [Finsupp.add_apply, elimZExp_succ]
    omega

def torusVarEquiv (r : ℕ) : Fin (2 * r + 1) ≃ Option (Fin r ⊕ Fin r) where
  toFun j :=
    if h0 : j.val = 0 then none
    else if hx : j.val ≤ r then some (Sum.inl ⟨j.val - 1, by omega⟩)
    else some (Sum.inr ⟨j.val - r - 1, by omega⟩)
  invFun o := match o with
    | none => varY0 r
    | some (Sum.inl i) => varX r i
    | some (Sum.inr i) => varZ r i
  left_inv j := by
    by_cases h0 : j.val = 0
    · simp only [dif_pos h0, varY0]; exact Fin.ext h0.symm
    · by_cases hx : j.val ≤ r
      · simp only [dif_neg h0, dif_pos hx, varX]; exact Fin.ext (show j.val - 1 + 1 = j.val by omega)
      · have hlt := j.isLt
        simp only [dif_neg h0, dif_neg hx, varZ]; exact Fin.ext (show r + 1 + (j.val - r - 1) = j.val by omega)
  right_inv o := by
    rcases o with _ | (i | i)
    · simp [varY0]
    · have hi := i.isLt
      have h0 : ¬ ((varX r i).val = 0) := by dsimp [varX]; omega
      have hx : (varX r i).val ≤ r := by dsimp [varX]; omega
      simp only [dif_neg h0, dif_pos hx]
      exact congrArg (some ∘ Sum.inl) (Fin.ext (show i.val + 1 - 1 = i.val by omega))
    · have hi := i.isLt
      have h0 : ¬ ((varZ r i).val = 0) := by dsimp [varZ]; omega
      have hx : ¬ ((varZ r i).val ≤ r) := by dsimp [varZ]; omega
      simp only [dif_neg h0, dif_neg hx]
      exact congrArg (some ∘ Sum.inr) (Fin.ext (show r + 1 + i.val - r - 1 = i.val by omega))

lemma finsupp_sum_single_succ_apply {r : ℕ} (j : Fin (r + 1)) :
    (∑ i : Fin r, Finsupp.single i.succ (1 : ℕ)) j = Fin.cases 0 (fun _ => 1) j := by
  have hgen : ∀ (S : Finset (Fin r)),
      (∑ i ∈ S, Finsupp.single i.succ (1 : ℕ)) j = ∑ i ∈ S, (Finsupp.single i.succ (1 : ℕ)) j := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  rw [hgen]
  refine Fin.cases ?_ ?_ j
  · simp [Finsupp.single_apply, Fin.succ_ne_zero]
  · intro i
    have hterm : ∀ k : Fin r, (Finsupp.single k.succ (1 : ℕ)) i.succ = if k = i then 1 else 0 := fun k => by
      simp [Finsupp.single_apply, Fin.succ_inj]
    simp [hterm]

lemma elimZExp_succ_N {r : ℕ} {N : ℕ} {s : Fin (2 * r + 1) →₀ ℕ}
    (hs : ∀ i : Fin r, s (varZ r i) ≤ N) :
    elimZExp (N + 1) s = elimZExp N s + ∑ i : Fin r, Finsupp.single i.succ 1 := by
  ext j
  rw [Finsupp.add_apply, finsupp_sum_single_succ_apply]
  refine Fin.cases ?_ ?_ j
  · simp [elimZExp_zero]
  · intro i
    have hi := hs i
    simp only [elimZExp_succ, Fin.cases_succ]
    omega

lemma elimZExp_degree {r : ℕ} {N : ℕ} {s : Fin (2 * r + 1) →₀ ℕ}
    (hs : ∀ i : Fin r, s (varZ r i) ≤ N) :
    (elimZExp N s).degree = s.degree + r * N := by
  change (elimZExp N s).sum (fun _ n => n) = s.sum (fun _ n => n) + r * N
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [Fin.sum_univ_succ]
  simp only [elimZExp_zero, elimZExp_succ]
  have hsplit : ∑ j : Fin (2 * r + 1), s j =
      s (varY0 r) + (∑ i : Fin r, s (varX r i)) + ∑ i : Fin r, s (varZ r i) := by
    rw [← Equiv.sum_comp (torusVarEquiv r).symm]
    simp [Fintype.sum_option, Fintype.sum_sum_type, torusVarEquiv, add_assoc]
  rw [hsplit, Finset.sum_add_distrib]
  have hsub : ∑ i : Fin r, (N - s (varZ r i)) + ∑ i : Fin r, s (varZ r i) = r * N := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin r, (N - s (varZ r i) + s (varZ r i))
        = ∑ _i : Fin r, N := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hs i)
      _ = r * N := by simp
  omega

/-- `StdPoly (2 * r + 1) ℂ`의 `Z`-변수 소거 사상 `elimZ N F : StdPoly (r + 1) ℂ`. -/
noncomputable def elimZ {r : ℕ} (N : ℕ) (F : StdPoly (2 * r + 1) ℂ) : StdPoly (r + 1) ℂ :=
  ∑ s ∈ F.support, MvPolynomial.monomial (elimZExp N s) (F.coeff s)

lemma elimZ_monomial {r : ℕ} (N : ℕ) (s : Fin (2 * r + 1) →₀ ℕ) (c : ℂ) :
    elimZ N (MvPolynomial.monomial s c) = MvPolynomial.monomial (elimZExp N s) c := by
  by_cases hc : c = 0
  · subst hc; simp [elimZ]
  · simp [elimZ, MvPolynomial.support_monomial, hc]

lemma elimZ_add {r : ℕ} (N : ℕ) (F₁ F₂ : StdPoly (2 * r + 1) ℂ) :
    elimZ N (F₁ + F₂) = elimZ N F₁ + elimZ N F₂ := by
  dsimp only [elimZ]
  let S := F₁.support ∪ F₂.support
  have h1 : ∀ F : StdPoly (2 * r + 1) ℂ, F.support ⊆ S →
      ∑ s ∈ F.support, MvPolynomial.monomial (elimZExp N s) (F.coeff s) =
      ∑ s ∈ S, MvPolynomial.monomial (elimZExp N s) (F.coeff s) := fun F hF =>
    Finset.sum_subset hF fun s _ hs => by simp [MvPolynomial.notMem_support_iff.mp hs]
  rw [h1 (F₁ + F₂) (MvPolynomial.support_add), h1 F₁ Finset.subset_union_left,
    h1 F₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by rw [MvPolynomial.coeff_add, map_add]

lemma elimZ_smul {r : ℕ} (N : ℕ) (c : ℂ) (F : StdPoly (2 * r + 1) ℂ) :
    elimZ N (c • F) = c • elimZ N F := by
  by_cases hc : c = 0
  · subst hc; simp [elimZ]
  · dsimp only [elimZ]
    rw [Finset.smul_sum]
    have hsupp : (c • F).support = F.support := by
      ext s; simp [MvPolynomial.mem_support_iff, hc]
    rw [hsupp]
    refine Finset.sum_congr rfl fun s _ => by rw [MvPolynomial.coeff_smul, MvPolynomial.smul_monomial]

lemma elimZ_sum {r : ℕ} {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → StdPoly (2 * r + 1) ℂ) :
    elimZ N (∑ i ∈ s, f i) = ∑ i ∈ s, elimZ N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [elimZ]
  | insert a t ha ih => rw [Finset.sum_insert ha, elimZ_add, ih, Finset.sum_insert ha]

lemma elimZ_mul {r : ℕ} {N₁ N₂ : ℕ} {F₁ F₂ : StdPoly (2 * r + 1) ℂ}
    (h1 : ∀ s ∈ F₁.support, ∀ i : Fin r, s (varZ r i) ≤ N₁)
    (h2 : ∀ s ∈ F₂.support, ∀ i : Fin r, s (varZ r i) ≤ N₂) :
    elimZ (N₁ + N₂) (F₁ * F₂) = elimZ N₁ F₁ * elimZ N₂ F₂ := by
  have hmul : F₁ * F₂ = ∑ s₁ ∈ F₁.support, ∑ s₂ ∈ F₂.support,
      MvPolynomial.monomial s₁ (F₁.coeff s₁) * MvPolynomial.monomial s₂ (F₂.coeff s₂) := by
    conv_lhs => rw [MvPolynomial.as_sum F₁, MvPolynomial.as_sum F₂]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hmul, elimZ_sum]
  simp_rw [elimZ_sum]
  conv_rhs => dsimp only [elimZ]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
  rw [MvPolynomial.monomial_mul_monomial, elimZ_monomial, elimZExp_add (h1 s₁ hs₁) (h2 s₂ hs₂),
    MvPolynomial.monomial_mul_monomial]

lemma elimZ_succ {r : ℕ} {N : ℕ} {F : StdPoly (2 * r + 1) ℂ}
    (hF : ∀ s ∈ F.support, ∀ i : Fin r, s (varZ r i) ≤ N) :
    elimZ (N + 1) F = (∏ i : Fin r, MvPolynomial.X i.succ) * elimZ N F := by
  dsimp only [elimZ]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hprod : (∏ i : Fin r, (MvPolynomial.X i.succ : StdPoly (r + 1) ℂ)) =
      MvPolynomial.monomial (∑ i : Fin r, Finsupp.single i.succ 1) 1 := by
    have : ∀ (S : Finset (Fin r)), (∏ i ∈ S, (MvPolynomial.X i.succ : StdPoly (r + 1) ℂ)) =
        MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i.succ 1) 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, mul_one]
    exact this Finset.univ
  rw [hprod, MvPolynomial.monomial_mul_monomial, one_mul, elimZExp_succ_N (hF s hs),
    add_comm (elimZExp N s)]

lemma elimZ_add_N {r : ℕ} {N k : ℕ} {F : StdPoly (2 * r + 1) ℂ}
    (hF : ∀ s ∈ F.support, ∀ i : Fin r, s (varZ r i) ≤ N) :
    elimZ (N + k) F = (∏ i : Fin r, MvPolynomial.X i.succ) ^ k * elimZ N F := by
  induction k with
  | zero => simp
  | succ k' ih =>
    have hFk : ∀ s ∈ F.support, ∀ i : Fin r, s (varZ r i) ≤ N + k' :=
      fun s hs i => le_trans (hF s hs i) (Nat.le_add_right N k')
    rw [← Nat.add_assoc, elimZ_succ hFk, ih, pow_succ', mul_assoc]

lemma elimZ_torusQuad_mul {r : ℕ} {N : ℕ} (q : StdPoly (2 * r + 1) ℂ) (i : Fin r)
    (hq : ∀ s ∈ q.support, ∀ j : Fin r, s (varZ r j) + 1 ≤ N) :
    elimZ N (q * torusQuad r ℂ i) = 0 := by
  have hmul : q * torusQuad r ℂ i = ∑ s ∈ q.support, MvPolynomial.monomial s (q.coeff s) * torusQuad r ℂ i := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [Finset.sum_mul]
  rw [hmul, elimZ_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  dsimp only [torusQuad]
  have hsub : MvPolynomial.monomial s (q.coeff s) *
      (MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i) - MvPolynomial.X (varY0 r) ^ 2) =
      MvPolynomial.monomial (s + Finsupp.single (varX r i) 1 + Finsupp.single (varZ r i) 1) (q.coeff s) +
      MvPolynomial.monomial (s + Finsupp.single (varY0 r) 2) (-(q.coeff s)) := by
    rw [mul_sub, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
      ← map_neg]
    simp [add_assoc]
  rw [hsub, elimZ_add, elimZ_monomial, elimZ_monomial]
  have hexp : elimZExp N (s + Finsupp.single (varX r i) 1 + Finsupp.single (varZ r i) 1) =
      elimZExp N (s + Finsupp.single (varY0 r) 2) := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [elimZExp_zero, Finsupp.add_apply, Finsupp.single_apply]
      have hne1 : varX r i ≠ varY0 r := by
        intro h; have := congrArg Fin.val h; simp [varX, varY0] at this
      have hne2 : varZ r i ≠ varY0 r := by
        intro h; have := congrArg Fin.val h; simp [varZ, varY0] at this
      have hsum1 : ∑ k : Fin r, (s (varZ r k) +
          (if varX r i = varZ r k then 1 else 0) + (if varZ r i = varZ r k then 1 else 0)) =
          (∑ k : Fin r, s (varZ r k)) + 1 := by
        have h1 : ∀ k : Fin r, varX r i ≠ varZ r k := fun k h => by
          have := congrArg Fin.val h; simp [varX, varZ] at this; omega
        have h2 : ∀ k : Fin r, (if varZ r i = varZ r k then (1 : ℕ) else 0) = if k = i then 1 else 0 := fun k => by
          by_cases hki : k = i
          · subst hki; simp
          · have hne : varZ r i ≠ varZ r k := fun h => hki (Fin.ext (by
              have := congrArg Fin.val h; simp [varZ] at this; omega))
            simp [hne, hki]
        have hstep : ∀ k : Fin r, s (varZ r k) + (if varX r i = varZ r k then 1 else 0) +
            (if varZ r i = varZ r k then 1 else 0) = s (varZ r k) + if k = i then 1 else 0 := fun k => by
          rw [if_neg (h1 k), add_zero, h2 k]
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
      have hsum2 : ∑ k : Fin r, (s (varZ r k) + if varY0 r = varZ r k then 2 else 0) =
          ∑ k : Fin r, s (varZ r k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : varY0 r ≠ varZ r k := fun h => by
          have := congrArg Fin.val h; simp [varY0, varZ] at this; omega
        simp [hne]
      rw [if_neg hne1, if_neg hne2, hsum1, hsum2]
      simp only [ite_true]
      ring
    · intro k
      simp only [elimZExp_succ, Finsupp.add_apply, Finsupp.single_apply]
      have hne_xz : varZ r i ≠ varX r k := fun h => by
        have := congrArg Fin.val h; simp [varX, varZ] at this; omega
      have hne_zx : varX r i ≠ varZ r k := fun h => by
        have := congrArg Fin.val h; simp [varX, varZ] at this; omega
      have hne_y0x : varY0 r ≠ varX r k := fun h => by
        have := congrArg Fin.val h; simp [varY0, varX] at this
      have hne_y0z : varY0 r ≠ varZ r k := fun h => by
        have := congrArg Fin.val h; simp [varY0, varZ] at this; omega
      rw [if_neg hne_xz, if_neg hne_zx, if_neg hne_y0x, if_neg hne_y0z]
      by_cases hki : k = i
      · subst hki
        have hle := hq s hs k
        simp only [ite_true, add_zero]
        omega
      · have hneX : varX r i ≠ varX r k := fun h => hki (Fin.ext (by
          have := congrArg Fin.val h; simp [varX] at this; omega))
        have hneZ : varZ r i ≠ varZ r k := fun h => hki (Fin.ext (by
          have := congrArg Fin.val h; simp [varZ] at this; omega))
        simp [hneX, hneZ]
  rw [hexp, ← map_add, add_neg_cancel, map_zero]

lemma elimZ_isHomogeneous {r D N : ℕ} {F : StdPoly (2 * r + 1) ℂ}
    (hF : F.IsHomogeneous D) (hDN : D ≤ N) :
    (elimZ N F).IsHomogeneous (D + r * N) := by
  dsimp only [elimZ]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hs_deg : s.degree = D := degree_eq_of_isHomogeneous hF hs
  have hs_le : ∀ i : Fin r, s (varZ r i) ≤ N := fun i => by
    have h1 : s (varZ r i) ≤ s.degree := by
      change s (varZ r i) ≤ s.sum (fun _ n => n)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  apply MvPolynomial.isHomogeneous_monomial
  rw [elimZExp_degree hs_le, hs_deg]

lemma inclYX_elimZ_sub_mem_torusIdeal {r N : ℕ} (F : StdPoly (2 * r + 1) ℂ)
    (hF : ∀ s ∈ F.support, ∀ i : Fin r, s (varZ r i) ≤ N) :
    (prodX r) ^ N * F - inclYX r (elimZ N F) ∈ torusIdeal r ℂ := by
  have hsub_eq : (prodX r) ^ N * F - inclYX r (elimZ N F) =
      ∑ s ∈ F.support, ((prodX r) ^ N * MvPolynomial.monomial s (F.coeff s) -
        inclYX r (MvPolynomial.monomial (elimZExp N s) (F.coeff s))) := by
    have h1 : (prodX r) ^ N * F = ∑ s ∈ F.support, (prodX r) ^ N * MvPolynomial.monomial s (F.coeff s) := by
      conv_lhs => rw [MvPolynomial.as_sum F]
      rw [Finset.mul_sum]
    have h2 : inclYX r (elimZ N F) = ∑ s ∈ F.support, inclYX r (MvPolynomial.monomial (elimZExp N s) (F.coeff s)) := by
      dsimp only [elimZ]; rw [map_sum]
    rw [h1, h2, Finset.sum_sub_distrib]
  rw [hsub_eq]
  refine Ideal.sum_mem _ fun s hs => ?_
  have hcoeff_pull : ∀ (A B : StdPoly (2 * r + 1) ℂ),
      A - B ∈ torusIdeal r ℂ → MvPolynomial.C (F.coeff s) * A - MvPolynomial.C (F.coeff s) * B ∈ torusIdeal r ℂ :=
    fun A B h => by rw [← mul_sub]; exact (torusIdeal r ℂ).mul_mem_left _ h
  have h1 : (prodX r) ^ N * MvPolynomial.monomial s (F.coeff s) =
      MvPolynomial.C (F.coeff s) *
        (MvPolynomial.X (varY0 r) ^ s (varY0 r) *
          ∏ i : Fin r, MvPolynomial.X (varX r i) ^ (s (varX r i) + (N - s (varZ r i))) *
            (MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i)) ^ s (varZ r i)) := by
    have hmon : MvPolynomial.monomial s (F.coeff s) =
        MvPolynomial.C (F.coeff s) *
          (MvPolynomial.X (varY0 r) ^ s (varY0 r) *
            (∏ i : Fin r, MvPolynomial.X (varX r i) ^ s (varX r i)) *
            (∏ i : Fin r, MvPolynomial.X (varZ r i) ^ s (varZ r i))) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      congr 1
      rw [← Equiv.prod_comp (torusVarEquiv r).symm]
      simp [Fintype.prod_option, Fintype.prod_sum_type, torusVarEquiv, mul_assoc]
    rw [hmon, prodX, ← Finset.prod_pow]
    have hprod_eq : (∏ i : Fin r, (MvPolynomial.X (varX r i) : StdPoly (2 * r + 1) ℂ) ^ N) *
        (∏ i : Fin r, MvPolynomial.X (varX r i) ^ s (varX r i)) *
        (∏ i : Fin r, MvPolynomial.X (varZ r i) ^ s (varZ r i)) =
        ∏ i : Fin r, MvPolynomial.X (varX r i) ^ (s (varX r i) + (N - s (varZ r i))) *
          (MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i)) ^ s (varZ r i) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi := hF s hs i
      rw [mul_pow, ← mul_assoc, ← pow_add, ← pow_add]
      have hexp : N + s (varX r i) = s (varX r i) + (N - s (varZ r i)) + s (varZ r i) := by omega
      rw [hexp]
    calc (∏ i : Fin r, MvPolynomial.X (varX r i) ^ N) *
            (MvPolynomial.C (F.coeff s) *
              (MvPolynomial.X (varY0 r) ^ s (varY0 r) *
                (∏ i : Fin r, MvPolynomial.X (varX r i) ^ s (varX r i)) *
                (∏ i : Fin r, MvPolynomial.X (varZ r i) ^ s (varZ r i))))
        = MvPolynomial.C (F.coeff s) *
            (MvPolynomial.X (varY0 r) ^ s (varY0 r) *
              ((∏ i : Fin r, MvPolynomial.X (varX r i) ^ N) *
                (∏ i : Fin r, MvPolynomial.X (varX r i) ^ s (varX r i)) *
                (∏ i : Fin r, MvPolynomial.X (varZ r i) ^ s (varZ r i)))) := by ring
      _ = _ := by rw [hprod_eq]
  have h2 : inclYX r (MvPolynomial.monomial (elimZExp N s) (F.coeff s)) =
      MvPolynomial.C (F.coeff s) *
        (MvPolynomial.X (varY0 r) ^ s (varY0 r) *
          ∏ i : Fin r, MvPolynomial.X (varX r i) ^ (s (varX r i) + (N - s (varZ r i))) *
            (MvPolynomial.X (varY0 r) ^ 2) ^ s (varZ r i)) := by
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
      Fin.prod_univ_succ]
    simp only [map_pow, inclYX_X_zero, inclYX_X_succ, elimZExp_zero, elimZExp_succ]
    rw [pow_add, Finset.prod_mul_distrib]
    have hpow2 : (MvPolynomial.X (varY0 r) : StdPoly (2 * r + 1) ℂ) ^ (2 * ∑ i : Fin r, s (varZ r i)) =
        ∏ i : Fin r, ((MvPolynomial.X (varY0 r) : StdPoly (2 * r + 1) ℂ) ^ 2) ^ s (varZ r i) := by
      rw [pow_mul, ← Finset.prod_pow_eq_pow_sum]
    rw [hpow2]; ring
  rw [h1, h2]
  refine hcoeff_pull _ _ ?_
  rw [← mul_sub]
  refine (torusIdeal r ℂ).mul_mem_left _ ?_
  have hprod_sub : ∀ (S : Finset (Fin r)),
      (∏ i ∈ S, MvPolynomial.X (varX r i) ^ (s (varX r i) + (N - s (varZ r i))) *
          (MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i)) ^ s (varZ r i)) -
      (∏ i ∈ S, MvPolynomial.X (varX r i) ^ (s (varX r i) + (N - s (varZ r i))) *
          (MvPolynomial.X (varY0 r) ^ 2) ^ s (varZ r i)) ∈ torusIdeal r ℂ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [(torusIdeal r ℂ).zero_mem]
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      set A₁ : StdPoly (2 * r + 1) ℂ := MvPolynomial.X (varX r i) ^ (s (varX r i) + (N - s (varZ r i))) *
          (MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i)) ^ s (varZ r i)
      set A₂ : StdPoly (2 * r + 1) ℂ := MvPolynomial.X (varX r i) ^ (s (varX r i) + (N - s (varZ r i))) *
          (MvPolynomial.X (varY0 r) ^ 2) ^ s (varZ r i)
      set B₁ : StdPoly (2 * r + 1) ℂ := ∏ j ∈ t, MvPolynomial.X (varX r j) ^ (s (varX r j) + (N - s (varZ r j))) *
          (MvPolynomial.X (varX r j) * MvPolynomial.X (varZ r j)) ^ s (varZ r j)
      set B₂ : StdPoly (2 * r + 1) ℂ := ∏ j ∈ t, MvPolynomial.X (varX r j) ^ (s (varX r j) + (N - s (varZ r j))) *
          (MvPolynomial.X (varY0 r) ^ 2) ^ s (varZ r j)
      have hdecomp : A₁ * B₁ - A₂ * B₂ = (A₁ - A₂) * B₁ + A₂ * (B₁ - B₂) := by ring
      rw [hdecomp]
      refine (torusIdeal r ℂ).add_mem ?_ ((torusIdeal r ℂ).mul_mem_left A₂ ih)
      refine (torusIdeal r ℂ).mul_mem_right B₁ ?_
      dsimp only [A₁, A₂]
      rw [← mul_sub]
      refine (torusIdeal r ℂ).mul_mem_left _ ?_
      have hsub_mem : MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i) -
          MvPolynomial.X (varY0 r) ^ 2 ∈ torusIdeal r ℂ :=
        Ideal.subset_span ⟨i, i.isLt, rfl⟩
      have hpow_div : (MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i) -
          MvPolynomial.X (varY0 r) ^ 2 : StdPoly (2 * r + 1) ℂ) ∣
          ((MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i)) ^ s (varZ r i) -
            (MvPolynomial.X (varY0 r) ^ 2) ^ s (varZ r i)) :=
        sub_dvd_pow_sub_pow (MvPolynomial.X (varX r i) * MvPolynomial.X (varZ r i))
          (MvPolynomial.X (varY0 r) ^ 2) (s (varZ r i))
      rcases hpow_div with ⟨w, hw⟩
      rw [hw]
      exact (torusIdeal r ℂ).mul_mem_right w hsub_mem
  exact hprod_sub Finset.univ

/-- 원뿔 아핀 좌표변환 `thetaHom p : StdPoly (r + 1) ℂ →ₐ[ℂ] StdPoly (r + 1) ℂ`:
`Y_0 ↦ 1 + T`, `X_i ↦ p_i * (1 + T) * (1 + U_i)`. -/
noncomputable def thetaHom {r : ℕ} (p : Fin r → ℂ) : StdPoly (r + 1) ℂ →ₐ[ℂ] StdPoly (r + 1) ℂ :=
  MvPolynomial.aeval fun j : Fin (r + 1) =>
    Fin.cases
      (1 + MvPolynomial.X 0)
      (fun i => MvPolynomial.C (p i) * (1 + MvPolynomial.X 0) * (1 + MvPolynomial.X i.succ))
      j

/-- `Y_0 = 1` 비동차화 `dehomHom p : StdPoly (r + 1) ℂ →ₐ[ℂ] StdPoly r ℂ`:
`Y_0 ↦ 1`, `X_i ↦ p_i * (1 + U_i)`. -/
noncomputable def dehomHom {r : ℕ} (p : Fin r → ℂ) : StdPoly (r + 1) ℂ →ₐ[ℂ] StdPoly r ℂ :=
  MvPolynomial.aeval fun j : Fin (r + 1) =>
    Fin.cases
      (1 : StdPoly r ℂ)
      (fun i => MvPolynomial.C (p i) * (1 + MvPolynomial.X i))
      j

lemma thetaHom_of_isHomogeneous {r E : ℕ} (p : Fin r → ℂ) {F : StdPoly (r + 1) ℂ}
    (hF : F.IsHomogeneous E) :
    thetaHom p F = (1 + MvPolynomial.X 0) ^ E * embedSucc r (dehomHom p F) := by
  conv_lhs => rw [MvPolynomial.as_sum F]
  conv_rhs => rw [MvPolynomial.as_sum F]
  rw [map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_deg : s.degree = E := degree_eq_of_isHomogeneous hF hs
  have hdeg_split : s 0 + ∑ i : Fin r, s i.succ = E := by
    rw [← Fin.sum_univ_succ]
    change (s.sum fun _ n => n) = E at hs_deg
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hs_deg
  rw [MvPolynomial.monomial_eq]
  have hC1 : thetaHom p (MvPolynomial.C (F.coeff s)) = MvPolynomial.C (F.coeff s) := by simp [thetaHom]
  have hC2 : dehomHom p (MvPolynomial.C (F.coeff s)) = MvPolynomial.C (F.coeff s) := by simp [dehomHom]
  have hC3 : embedSucc r (MvPolynomial.C (F.coeff s)) = MvPolynomial.C (F.coeff s) := by simp [embedSucc]
  simp only [map_mul, hC1, hC2, hC3]
  simp_rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [map_prod, map_prod, map_prod, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [map_pow, thetaHom, dehomHom, embedSucc, MvPolynomial.aeval_X, Fin.cases_zero,
    Fin.cases_succ, map_mul, map_add, map_one, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    one_pow, one_mul]
  have hprod_split : (∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X 0) * (1 + MvPolynomial.X i.succ)) ^ s i.succ) =
      (1 + MvPolynomial.X 0) ^ (∑ i : Fin r, s i.succ) *
      ∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ)) ^ s i.succ := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [mul_pow, mul_pow, mul_pow]; ac_rfl
  rw [hprod_split, ← hdeg_split, pow_add]
  set A := (1 + MvPolynomial.X 0 : StdPoly (r + 1) ℂ) ^ s 0
  set B := (1 + MvPolynomial.X 0 : StdPoly (r + 1) ℂ) ^ ∑ i : Fin r, s i.succ
  set c := MvPolynomial.C (F.coeff s)
  set P := ∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ) : StdPoly (r + 1) ℂ) ^ s i.succ
  ac_rfl

lemma eval_zero_thetaHom {r : ℕ} (p : Fin r → ℂ) (F : StdPoly (r + 1) ℂ) :
    MvPolynomial.eval (0 : Fin (r + 1) → ℂ) (thetaHom p F) = pointEval p (inclYX r F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [thetaHom, inclYX, pointEval]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul_X a j ha =>
    rw [map_mul, map_mul, map_mul, map_mul, ha]
    congr 1
    refine Fin.cases ?_ ?_ j
    · simp [thetaHom, inclYX, pointEval, varY0]
    · intro i
      simp only [thetaHom, inclYX, MvPolynomial.aeval_X, Fin.cases_succ, map_mul, map_add,
        map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply, add_zero, mul_one]
      dsimp only [pointEval, varX]
      rw [MvPolynomial.aeval_X]
      have h0 : ¬ (i.val + 1 = 0) := by omega
      have hx : i.val + 1 ≤ r := by omega
      rw [dif_neg h0, dif_pos hx]
      have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin r) = i := Fin.ext (by simp)
      rw [hfin]

/-- `U`-변수 차수 `uDeg s = ∑ i : Fin r, s i.succ`. -/
def uDeg {r : ℕ} (s : Fin (r + 1) →₀ ℕ) : ℕ := ∑ i : Fin r, s i.succ

lemma uDeg_add {r : ℕ} (s₁ s₂ : Fin (r + 1) →₀ ℕ) :
    uDeg (s₁ + s₂) = uDeg s₁ + uDeg s₂ := by
  simp only [uDeg, Finsupp.add_apply, Finset.sum_add_distrib]

lemma uDeg_le_of_mul {r d₁ d₂ : ℕ} {q₁ q₂ : StdPoly (r + 1) ℂ}
    (h1 : ∀ s ∈ q₁.support, uDeg s ≤ d₁) (h2 : ∀ s ∈ q₂.support, uDeg s ≤ d₂) :
    ∀ s ∈ (q₁ * q₂).support, uDeg s ≤ d₁ + d₂ := fun s hs => by
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨a, ha, b, hb, rfl⟩
  rw [uDeg_add]; exact Nat.add_le_add (h1 a ha) (h2 b hb)

lemma one_eq_monomial_zero_std {m : ℕ} : (1 : StdPoly m ℂ) = MvPolynomial.monomial 0 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply]

lemma uDeg_le_of_pow {r d m : ℕ} {q : StdPoly (r + 1) ℂ}
    (hq : ∀ s ∈ q.support, uDeg s ≤ d) :
    ∀ s ∈ (q ^ m).support, uDeg s ≤ m * d := by
  induction m with
  | zero =>
    intro s hs
    rw [pow_zero, one_eq_monomial_zero_std] at hs
    have : s = 0 := Finset.mem_singleton.mp (by simpa [MvPolynomial.support_monomial] using hs)
    subst this; simp [uDeg]
  | succ m' ih =>
    intro s hs
    rw [pow_succ] at hs
    have := uDeg_le_of_mul ih hq s hs
    have : m' * d + d = (m' + 1) * d := by ring
    omega

lemma uDeg_le_zero_C {r : ℕ} (c : ℂ) :
    ∀ s ∈ (MvPolynomial.C c : StdPoly (r + 1) ℂ).support, uDeg s ≤ 0 := by
  intro s hs
  rw [MvPolynomial.C_apply] at hs
  by_cases hc : c = 0
  · simp [hc] at hs
  · have : s = 0 := (by simpa [MvPolynomial.support_monomial, hc] using hs : 0 = s).symm
    subst this; simp [uDeg]

lemma uDeg_le_zero_one_add_X0 {r : ℕ} :
    ∀ s ∈ (1 + MvPolynomial.X 0 : StdPoly (r + 1) ℂ).support, uDeg s ≤ 0 := by
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
  · rw [one_eq_monomial_zero_std] at h
    have : s = 0 := by simpa [MvPolynomial.support_monomial] using h
    subst this; simp [uDeg]
  · rw [MvPolynomial.X] at h
    have : s = Finsupp.single 0 1 := by simpa [MvPolynomial.support_monomial] using h
    subst this; simp [uDeg]

lemma uDeg_le_one_linU {r : ℕ} (c : ℂ) (i : Fin r) :
    ∀ s ∈ (MvPolynomial.C c * (1 + MvPolynomial.X i.succ : StdPoly (r + 1) ℂ)).support, uDeg s ≤ 1 := by
  intro s hs
  have hlin : MvPolynomial.C c * (1 + MvPolynomial.X i.succ : StdPoly (r + 1) ℂ) =
      MvPolynomial.monomial 0 c + MvPolynomial.monomial (Finsupp.single i.succ 1) c := by
    rw [mul_add, mul_one, MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      zero_add, mul_one]
  rw [hlin] at hs
  by_cases hc : c = 0
  · simp [hc] at hs
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
    · have : s = 0 := (by simpa [MvPolynomial.support_monomial, hc] using h : 0 = s).symm
      subst this; simp [uDeg]
    · have : s = Finsupp.single i.succ 1 := by simpa [MvPolynomial.support_monomial, hc] using h
      subst this; dsimp only [uDeg]
      have : ∀ j : Fin r, (Finsupp.single i.succ 1) j.succ = if j = i then 1 else 0 := fun j => by
        simp [Finsupp.single_apply, Fin.succ_inj, eq_comm]
      simp [this]

lemma uDeg_le_of_thetaHom {r m : ℕ} (p : Fin r → ℂ) {F : StdPoly (r + 1) ℂ}
    (hF : ∀ s ∈ F.support, uDeg s ≤ m) :
    ∀ t ∈ (thetaHom p F).support, uDeg t ≤ m := by
  intro t ht
  rw [MvPolynomial.as_sum F, map_sum] at ht
  have hex : ∃ s ∈ F.support, t ∈ (thetaHom p (MvPolynomial.monomial s (F.coeff s))).support := by
    generalize hS : F.support = S at ht ⊢
    clear hF hS
    induction S using Finset.induction_on with
    | empty => simp at ht
    | insert a T ha ih =>
      rw [Finset.sum_insert ha] at ht
      rcases Finset.mem_union.mp (MvPolynomial.support_add ht) with h | h
      · exact ⟨a, Finset.mem_insert_self _ _, h⟩
      · obtain ⟨b, hbT, hb⟩ := ih h
        exact ⟨b, Finset.mem_insert_of_mem hbT, hb⟩
  rcases hex with ⟨s, hs, ht_s⟩
  have hrew : thetaHom p (MvPolynomial.monomial s (F.coeff s)) =
      MvPolynomial.C (F.coeff s) * (1 + MvPolynomial.X 0) ^ (s 0 + uDeg s) *
        ∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ)) ^ s i.succ := by
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
      Fin.prod_univ_succ]
    simp only [map_pow, thetaHom, MvPolynomial.aeval_X, Fin.cases_zero, Fin.cases_succ]
    have hps : (∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X 0) * (1 + MvPolynomial.X i.succ)) ^ s i.succ) =
        (1 + MvPolynomial.X 0) ^ uDeg s *
        ∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ)) ^ s i.succ := by
      dsimp only [uDeg]; rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by rw [mul_pow, mul_pow, mul_pow]; ring
    rw [hps, pow_add]; ring
  rw [hrew] at ht_s
  have hT0 : ∀ w ∈ ((1 + MvPolynomial.X 0 : StdPoly (r + 1) ℂ) ^ (s 0 + uDeg s)).support, uDeg w ≤ 0 := by
    simpa using uDeg_le_of_pow (r := r) (m := s 0 + uDeg s) uDeg_le_zero_one_add_X0
  have hT : ∀ w ∈ (MvPolynomial.C (F.coeff s) * (1 + MvPolynomial.X 0 : StdPoly (r + 1) ℂ) ^ (s 0 + uDeg s)).support,
      uDeg w ≤ 0 := by
    simpa using uDeg_le_of_mul (uDeg_le_zero_C (r := r) (F.coeff s)) hT0
  have hU : ∀ (S : Finset (Fin r)),
      ∀ w ∈ (∏ i ∈ S, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ) : StdPoly (r + 1) ℂ) ^ s i.succ).support,
        uDeg w ≤ ∑ i ∈ S, s i.succ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro w hw
      rw [Finset.prod_empty, one_eq_monomial_zero_std] at hw
      have : w = 0 := Finset.mem_singleton.mp (by simpa [MvPolynomial.support_monomial] using hw)
      subst this; simp [uDeg]
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h1 : ∀ w ∈ ((MvPolynomial.C (p a) * (1 + MvPolynomial.X a.succ) : StdPoly (r + 1) ℂ) ^ s a.succ).support,
          uDeg w ≤ s a.succ := by
        simpa using uDeg_le_of_pow (m := s a.succ) (uDeg_le_one_linU (p a) a)
      exact uDeg_le_of_mul h1 ih
  have := uDeg_le_of_mul hT (hU Finset.univ) t ht_s
  exact le_trans (by simpa [uDeg] using this) (hF s hs)

/-- `thetaHom p`의 분모제거 역사상 `backSubst p d q`:
`T ↦ Y_0 - 1`, `U_i ↦ p_i⁻¹ * X_i - Y_0` 대입 후 `Y_0^(d - uDeg s)` 곱하기. -/
noncomputable def backSubst {r : ℕ} (p : Fin r → ℂ) (d : ℕ) (q : StdPoly (r + 1) ℂ) :
    StdPoly (r + 1) ℂ :=
  ∑ s ∈ q.support,
    MvPolynomial.C (q.coeff s) *
      (MvPolynomial.X 0 - 1) ^ s 0 *
      (∏ i : Fin r, (MvPolynomial.C (p i)⁻¹ * MvPolynomial.X i.succ - MvPolynomial.X 0) ^ s i.succ) *
      (MvPolynomial.X 0) ^ (d - uDeg s)

lemma backSubst_monomial {r : ℕ} (p : Fin r → ℂ) (d : ℕ) (s : Fin (r + 1) →₀ ℕ) (c : ℂ) :
    backSubst p d (MvPolynomial.monomial s c) =
      MvPolynomial.C c *
        (MvPolynomial.X 0 - 1) ^ s 0 *
        (∏ i : Fin r, (MvPolynomial.C (p i)⁻¹ * MvPolynomial.X i.succ - MvPolynomial.X 0) ^ s i.succ) *
        (MvPolynomial.X 0) ^ (d - uDeg s) := by
  by_cases hc : c = 0
  · subst hc; simp [backSubst]
  · simp [backSubst, MvPolynomial.support_monomial, hc]

lemma backSubst_add {r : ℕ} (p : Fin r → ℂ) (d : ℕ) (q₁ q₂ : StdPoly (r + 1) ℂ) :
    backSubst p d (q₁ + q₂) = backSubst p d q₁ + backSubst p d q₂ := by
  dsimp only [backSubst]
  let S := q₁.support ∪ q₂.support
  have h1 : ∀ q : StdPoly (r + 1) ℂ, q.support ⊆ S →
      ∑ s ∈ q.support, MvPolynomial.C (q.coeff s) * (MvPolynomial.X 0 - 1) ^ s 0 *
        (∏ i : Fin r, (MvPolynomial.C (p i)⁻¹ * MvPolynomial.X i.succ - MvPolynomial.X 0) ^ s i.succ) *
        MvPolynomial.X 0 ^ (d - uDeg s) =
      ∑ s ∈ S, MvPolynomial.C (q.coeff s) * (MvPolynomial.X 0 - 1) ^ s 0 *
        (∏ i : Fin r, (MvPolynomial.C (p i)⁻¹ * MvPolynomial.X i.succ - MvPolynomial.X 0) ^ s i.succ) *
        MvPolynomial.X 0 ^ (d - uDeg s) := fun q hq =>
    Finset.sum_subset hq fun s _ hs => by simp [MvPolynomial.notMem_support_iff.mp hs]
  rw [h1 (q₁ + q₂) (MvPolynomial.support_add), h1 q₁ Finset.subset_union_left,
    h1 q₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => by rw [MvPolynomial.coeff_add, map_add]; ring

lemma backSubst_sum {r : ℕ} {ι : Type*} (p : Fin r → ℂ) (d : ℕ) (S : Finset ι)
    (f : ι → StdPoly (r + 1) ℂ) :
    backSubst p d (∑ i ∈ S, f i) = ∑ i ∈ S, backSubst p d (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [backSubst]
  | insert a t ha ih => rw [Finset.sum_insert ha, backSubst_add, ih, Finset.sum_insert ha]

lemma backSubst_mul {r : ℕ} (p : Fin r → ℂ) {d₁ d₂ : ℕ} {q₁ q₂ : StdPoly (r + 1) ℂ}
    (h1 : ∀ s ∈ q₁.support, uDeg s ≤ d₁) (h2 : ∀ s ∈ q₂.support, uDeg s ≤ d₂) :
    backSubst p (d₁ + d₂) (q₁ * q₂) = backSubst p d₁ q₁ * backSubst p d₂ q₂ := by
  have hmul : q₁ * q₂ = ∑ s₁ ∈ q₁.support, ∑ s₂ ∈ q₂.support,
      MvPolynomial.monomial s₁ (q₁.coeff s₁) * MvPolynomial.monomial s₂ (q₂.coeff s₂) := by
    conv_lhs => rw [MvPolynomial.as_sum q₁, MvPolynomial.as_sum q₂]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hmul, backSubst_sum]
  simp_rw [backSubst_sum]
  conv_rhs => dsimp only [backSubst]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
  rw [MvPolynomial.monomial_mul_monomial, backSubst_monomial, map_mul, Finsupp.add_apply,
    pow_add, uDeg_add]
  have hu1 := h1 s₁ hs₁
  have hu2 := h2 s₂ hs₂
  have hexp : d₁ + d₂ - (uDeg s₁ + uDeg s₂) = (d₁ - uDeg s₁) + (d₂ - uDeg s₂) := by omega
  rw [hexp, pow_add]
  have hprod : (∏ i : Fin r, (MvPolynomial.C (p i)⁻¹ * MvPolynomial.X i.succ - MvPolynomial.X 0) ^ (s₁ + s₂) i.succ) =
      (∏ i : Fin r, (MvPolynomial.C (p i)⁻¹ * MvPolynomial.X i.succ - MvPolynomial.X 0) ^ s₁ i.succ) *
      (∏ i : Fin r, (MvPolynomial.C (p i)⁻¹ * MvPolynomial.X i.succ - MvPolynomial.X 0) ^ s₂ i.succ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [Finsupp.add_apply, pow_add]
  rw [hprod]; ring

lemma backSubst_add_d {r : ℕ} (p : Fin r → ℂ) {d k : ℕ} {q : StdPoly (r + 1) ℂ}
    (hq : ∀ s ∈ q.support, uDeg s ≤ d) :
    backSubst p (d + k) q = (MvPolynomial.X 0) ^ k * backSubst p d q := by
  dsimp only [backSubst]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_le := hq s hs
  have hexp : d + k - uDeg s = k + (d - uDeg s) := by omega
  rw [hexp, pow_add]; ring

/-- **정확한 대수적 항등식**: `backSubst p d (thetaHom p F) = X_0^d * F` (`∀ s ∈ F.support, uDeg s ≤ d`)! -/
lemma backSubst_thetaHom {r : ℕ} (p : Fin r → ℂ) (hp : ∀ i, p i ≠ 0)
    {d : ℕ} {F : StdPoly (r + 1) ℂ} (hF : ∀ s ∈ F.support, uDeg s ≤ d) :
    backSubst p d (thetaHom p F) = (MvPolynomial.X 0) ^ d * F := by
  conv_lhs => rw [MvPolynomial.as_sum F]
  conv_rhs => rw [MvPolynomial.as_sum F]
  rw [map_sum, backSubst_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_le := hF s hs
  have h1 : thetaHom p (MvPolynomial.monomial s (F.coeff s)) =
      MvPolynomial.C (F.coeff s) * (1 + MvPolynomial.X 0) ^ (s 0 + uDeg s) *
        ∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ)) ^ s i.succ := by
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
      Fin.prod_univ_succ]
    simp only [map_pow, thetaHom, MvPolynomial.aeval_X, Fin.cases_zero, Fin.cases_succ]
    have hps : (∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X 0) * (1 + MvPolynomial.X i.succ)) ^ s i.succ) =
        (1 + MvPolynomial.X 0) ^ uDeg s *
        ∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ)) ^ s i.succ := by
      dsimp only [uDeg]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by rw [mul_pow, mul_pow, mul_pow]; ring
    rw [hps, pow_add]; ring
  rw [h1]
  have hback_T : ∀ m : ℕ, backSubst p 0 ((1 + MvPolynomial.X 0) ^ m) = (MvPolynomial.X 0) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, one_eq_monomial_zero_std, backSubst_monomial]
      have hu0 : uDeg (0 : Fin (r + 1) →₀ ℕ) = 0 := by simp [uDeg]
      rw [hu0]
      simp [map_one]
    | succ m' ihm =>
      have hbase_b : backSubst p 0 (1 + MvPolynomial.X 0) = MvPolynomial.X 0 := by
        conv_lhs =>
          rw [backSubst_add, one_eq_monomial_zero_std, MvPolynomial.X,
            backSubst_monomial, backSubst_monomial]
        have hu0 : uDeg (0 : Fin (r + 1) →₀ ℕ) = 0 := by simp [uDeg]
        have hu1 : uDeg (Finsupp.single (0 : Fin (r + 1)) 1) = 0 := by
          dsimp only [uDeg]
          refine Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)
        have hprod1 : (∏ i : Fin r, (MvPolynomial.C (p i)⁻¹ * MvPolynomial.X i.succ - MvPolynomial.X 0) ^
            (Finsupp.single (0 : Fin (r + 1)) 1) i.succ) = 1 :=
          Finset.prod_eq_one fun i _ => by rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), pow_zero]
        have hprod0 : (∏ i : Fin r, (MvPolynomial.C (p i)⁻¹ * MvPolynomial.X i.succ - MvPolynomial.X 0) ^
            (0 : Fin (r + 1) →₀ ℕ) i.succ) = 1 :=
          Finset.prod_eq_one fun i _ => by simp
        rw [hu0, hu1, hprod1, hprod0]
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same,
          map_one, pow_zero, pow_one, mul_one, one_mul, Nat.sub_zero]
        ring
      have hm'_u : ∀ t ∈ ((1 + MvPolynomial.X 0 : StdPoly (r + 1) ℂ) ^ m').support, uDeg t ≤ 0 := by
        simpa using uDeg_le_of_pow (m := m') uDeg_le_zero_one_add_X0
      have hmul := backSubst_mul p (d₁ := 0) (d₂ := 0) hm'_u uDeg_le_zero_one_add_X0
      rw [ihm, hbase_b] at hmul
      rw [pow_succ, pow_succ]
      exact hmul
  have hback_U : ∀ (i : Fin r) (m : ℕ),
      backSubst p m ((MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ)) ^ m) = (MvPolynomial.X i.succ) ^ m := by
    intro i m
    induction m with
    | zero =>
      rw [pow_zero, one_eq_monomial_zero_std, backSubst_monomial]; simp [uDeg]
    | succ m' ihm =>
      have hlin : MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ : StdPoly (r + 1) ℂ) =
          MvPolynomial.monomial 0 (p i) + MvPolynomial.monomial (Finsupp.single i.succ 1) (p i) := by
        rw [mul_add, mul_one, MvPolynomial.C_apply, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
      have hbase_b : backSubst p 1 (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ)) = MvPolynomial.X i.succ := by
        rw [hlin, backSubst_add, backSubst_monomial, backSubst_monomial]
        have hu0 : uDeg (0 : Fin (r + 1) →₀ ℕ) = 0 := by simp [uDeg]
        have hu1 : uDeg (Finsupp.single i.succ 1) = 1 := by
          dsimp only [uDeg]
          have : ∀ k : Fin r, (Finsupp.single i.succ 1) k.succ = if k = i then 1 else 0 := fun k => by
            simp [Finsupp.single_apply, Fin.succ_inj, eq_comm]
          simp [this]
        have hprod1 : (∏ k : Fin r, (MvPolynomial.C (p k)⁻¹ * MvPolynomial.X k.succ - MvPolynomial.X 0) ^
            (Finsupp.single i.succ 1) k.succ) = MvPolynomial.C (p i)⁻¹ * MvPolynomial.X i.succ - MvPolynomial.X 0 := by
          rw [Finset.prod_eq_single i]
          · simp
          · intro k _ hki
            have hne : i.succ ≠ k.succ := fun h => hki (Fin.succ_inj.mp h).symm
            simp [Finsupp.single_eq_of_ne hne.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hu0, hu1, hprod1]
        simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
          Nat.sub_zero, pow_one, Nat.sub_self, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm]
        rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hp i), map_one, one_mul]
        ring
      have hm'_u : ∀ t ∈ ((MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ) : StdPoly (r + 1) ℂ) ^ m').support,
          uDeg t ≤ m' := by
        simpa using uDeg_le_of_pow (m := m') (uDeg_le_one_linU (p i) i)
      rw [pow_succ, pow_succ, backSubst_mul p hm'_u (uDeg_le_one_linU (p i) i), ihm, hbase_b]
  have hprod_U : ∀ (S : Finset (Fin r)),
      (∀ t ∈ (∏ i ∈ S, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ) : StdPoly (r + 1) ℂ) ^ s i.succ).support,
        uDeg t ≤ ∑ i ∈ S, s i.succ) ∧
      backSubst p (∑ i ∈ S, s i.succ) (∏ i ∈ S, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ)) ^ s i.succ) =
        ∏ i ∈ S, (MvPolynomial.X i.succ) ^ s i.succ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun t ht => ?_, ?_⟩
      · rw [Finset.prod_empty, one_eq_monomial_zero_std] at ht
        have : t = 0 := by simpa [MvPolynomial.support_monomial] using ht
        subst this; simp [uDeg]
      · rw [Finset.prod_empty, Finset.sum_empty, one_eq_monomial_zero_std, backSubst_monomial]
        simp [uDeg]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have ha_u : ∀ w ∈ ((MvPolynomial.C (p a) * (1 + MvPolynomial.X a.succ) : StdPoly (r + 1) ℂ) ^ s a.succ).support,
          uDeg w ≤ s a.succ := by
        simpa using uDeg_le_of_pow (m := s a.succ) (uDeg_le_one_linU (p a) a)
      exact ⟨uDeg_le_of_mul ha_u ih.1, by rw [backSubst_mul p ha_u ih.1, hback_U a (s a.succ), ih.2]⟩
  have hC_b : backSubst p 0 (MvPolynomial.C (F.coeff s)) = MvPolynomial.C (F.coeff s) := by
    rw [MvPolynomial.C_apply, backSubst_monomial]; simp [uDeg]
  have hT_u : ∀ t ∈ ((1 + MvPolynomial.X 0 : StdPoly (r + 1) ℂ) ^ (s 0 + uDeg s)).support, uDeg t ≤ 0 := by
    simpa using uDeg_le_of_pow (m := s 0 + uDeg s) uDeg_le_zero_one_add_X0
  have hCT_u : ∀ t ∈ (MvPolynomial.C (F.coeff s) * (1 + MvPolynomial.X 0 : StdPoly (r + 1) ℂ) ^ (s 0 + uDeg s)).support,
      uDeg t ≤ 0 := by
    simpa using uDeg_le_of_mul (uDeg_le_zero_C (F.coeff s)) hT_u
  have hCT_b : backSubst p 0 (MvPolynomial.C (F.coeff s) * (1 + MvPolynomial.X 0) ^ (s 0 + uDeg s)) =
      MvPolynomial.C (F.coeff s) * (MvPolynomial.X 0) ^ (s 0 + uDeg s) := by
    have hmul0 := backSubst_mul p (d₁ := 0) (d₂ := 0) (uDeg_le_zero_C (F.coeff s)) hT_u
    rw [hC_b, hback_T] at hmul0
    exact hmul0
  have hprod_all_u : ∀ t ∈ (MvPolynomial.C (F.coeff s) * (1 + MvPolynomial.X 0) ^ (s 0 + uDeg s) *
      ∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ)) ^ s i.succ).support,
      uDeg t ≤ uDeg s := by
    have h := uDeg_le_of_mul hCT_u (hprod_U Finset.univ).1
    simpa [uDeg] using h
  have hback_uDeg : backSubst p (uDeg s)
      (MvPolynomial.C (F.coeff s) * (1 + MvPolynomial.X 0) ^ (s 0 + uDeg s) *
        ∏ i : Fin r, (MvPolynomial.C (p i) * (1 + MvPolynomial.X i.succ)) ^ s i.succ) =
      (MvPolynomial.C (F.coeff s) * (MvPolynomial.X 0) ^ (s 0 + uDeg s)) *
        ∏ i : Fin r, (MvPolynomial.X i.succ) ^ s i.succ := by
    have hmul_u := backSubst_mul p hCT_u (hprod_U Finset.univ).1
    rw [Nat.zero_add, hCT_b, (hprod_U Finset.univ).2] at hmul_u
    exact hmul_u
  have hd_eq : d = uDeg s + (d - uDeg s) := (Nat.add_sub_of_le hs_le).symm
  conv_lhs => rw [hd_eq]
  rw [backSubst_add_d p hprod_all_u, hback_uDeg]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ, pow_add]
  have hXpow : (MvPolynomial.X 0 : StdPoly (r + 1) ℂ) ^ (d - uDeg s) * (MvPolynomial.X 0) ^ uDeg s =
      (MvPolynomial.X 0) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hs_le]
  set X0 := (MvPolynomial.X 0 : StdPoly (r + 1) ℂ)
  set P := ∏ i : Fin r, (MvPolynomial.X i.succ : StdPoly (r + 1) ℂ) ^ s i.succ
  set c := MvPolynomial.C (F.coeff s)
  calc X0 ^ (d - uDeg s) * (c * (X0 ^ s 0 * X0 ^ uDeg s) * P)
      = (X0 ^ (d - uDeg s) * X0 ^ uDeg s) * (c * (X0 ^ s 0 * P)) := by ac_rfl
    _ = X0 ^ d * (c * (X0 ^ s 0 * P)) := by rw [hXpow]

lemma pointEval_inclYX_backSubst {r : ℕ} (p : Fin r → ℂ) (hp : ∀ i, p i ≠ 0) (d : ℕ)
    (q : StdPoly (r + 1) ℂ) :
    pointEval p (inclYX r (backSubst p d q)) = MvPolynomial.eval (0 : Fin (r + 1) → ℂ) q := by
  dsimp only [backSubst]
  rw [map_sum, map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  have hY0 : pointEval p (inclYX r (MvPolynomial.X 0)) = 1 := by
    simp [inclYX, pointEval, varY0]
  have hXi : ∀ i : Fin r, pointEval p (inclYX r (MvPolynomial.X i.succ)) = p i := fun i => by
    simp only [inclYX, MvPolynomial.aeval_X, Fin.cases_succ]
    dsimp only [pointEval, varX]
    rw [MvPolynomial.aeval_X]
    have h0 : ¬ (i.val + 1 = 0) := by omega
    have hx : i.val + 1 ≤ r := by omega
    rw [dif_neg h0, dif_pos hx]
    have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin r) = i := Fin.ext (by simp)
    rw [hfin]
  have hC : ∀ c : ℂ, pointEval p (inclYX r (MvPolynomial.C c)) = c := fun c => by
    simp [inclYX, pointEval]
  simp only [map_mul, map_pow, map_sub, map_one, map_prod, hC, hY0, hXi,
    sub_self, inv_mul_cancel₀ (hp _), one_pow, mul_one]
  rw [Fin.prod_univ_succ]
  simp only [Pi.zero_apply, mul_assoc]

/-- **핵심 정리 39C1.2 (고립영점 토러스 Bézout 정리 — `zero_dim_bezout_torus_of_isolated_zeros`)**:
국소 정칙열 조건 `hreg_loc` 대신 단순히 각 점 `pts β`가 고립영점이라는 조건(`hisol`)만으로
$$L \cdot M^t \le 2^r \cdot D^r!$$ -/
theorem zero_dim_bezout_torus_of_isolated_zeros {r L D M : ℕ} (hr : 0 < r) (hM : 1 ≤ M)
    (isFull : Bool)
    (pts : Fin L → (Fin r → ℂ)) (hinj : Function.Injective pts)
    (hnz : ∀ β i, pts β i ≠ 0)
    (P : Fin r → StdPoly (2 * r + 1) ℂ) (degP : Fin r → ℕ)
    (hP_hom : ∀ a, (P a).IsHomogeneous (degP a))
    (hP_deg : ∀ a, degP a ≤ D)
    (hvan0 : ∀ β a, dehomHom (pts β) (elimZ D (MvPolynomial.X (varY0 r) ^ (D - degP a) * P a)) ∈ originIdeal r ℂ)
    (hisol : ∀ β : Fin L, ∀ 𝔭 : Ideal (StdPoly r ℂ),
      𝔭.IsPrime →
      Ideal.span (Set.range fun a : Fin r =>
        dehomHom (pts β) (elimZ D (MvPolynomial.X (varY0 r) ^ (D - degP a) * P a))) ≤ 𝔭 →
      𝔭 ≤ originIdeal r ℂ → 𝔭 = originIdeal r ℂ)
    (hvan : ∀ k : ℕ, 1 ≤ k → ∀ β : Fin L,
      ∃ (A : Matrix (Fin r) (Fin r) ℂ) (hA : IsUnit A.det),
      ∀ a : Fin r, ∃ p : StdPoly r ℂ,
        jetMk r ℂ (k * M) p = torusTaylorHom (pts β) (k * M) (P a) ∧
        if isFull then p ∈ (originIdeal r ℂ) ^ M
        else (linearCoordEquiv A hA) p ∈ weightedIdeal r hr ℂ M) :
    let t := if isFull then r else r - 1
    L * M ^ t ≤ 2 ^ r * D ^ r := by
  classical
  -- Step 1: Pad `P a` to common homogeneous degree `D`: `P' a := Y_0^(D - degP a) * P a`!
  let P' (a : Fin r) : StdPoly (2 * r + 1) ℂ := MvPolynomial.X (varY0 r) ^ (D - degP a) * P a
  have hP'_hom : ∀ a, (P' a).IsHomogeneous D := fun a => by
    have h1 : (MvPolynomial.X (varY0 r) ^ (D - degP a) : StdPoly (2 * r + 1) ℂ).IsHomogeneous (D - degP a) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (varY0 r)).pow (D - degP a)
    have h2 := h1.mul (hP_hom a)
    rwa [Nat.sub_add_cancel (hP_deg a)] at h2
  -- Step 2: Apply `exists_simultaneous_regular_linear_comb` to `f β a := dehomHom (pts β) (elimZ D (P' a))`!
  let f (β : Fin L) (a : Fin r) : StdPoly r ℂ := dehomHom (pts β) (elimZ D (P' a))
  obtain ⟨C, hC_reg⟩ := exists_simultaneous_regular_linear_comb f hvan0 hisol
  -- Define `G a := ∑ b : Fin r, C a b • P' b` (homogeneous of degree `D`)!
  let G (a : Fin r) : StdPoly (2 * r + 1) ℂ := ∑ b : Fin r, C a b • P' b
  have hG_hom : ∀ a, (G a).IsHomogeneous D := fun a =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => by
      rw [MvPolynomial.smul_eq_C_mul]
      simpa using (MvPolynomial.isHomogeneous_C _ (C a b)).mul (hP'_hom b)
  -- Step 3: Verify `hvan` for `G` (since `torusTaylorHom Y_0 = 1` and `(originIdeal)^M`, `weightedIdeal` are ideals)!
  have hvan_G : ∀ k : ℕ, 1 ≤ k → ∀ β : Fin L,
      ∃ (A : Matrix (Fin r) (Fin r) ℂ) (hA : IsUnit A.det),
      ∀ a : Fin r, ∃ p : StdPoly r ℂ,
        jetMk r ℂ (k * M) p = torusTaylorHom (pts β) (k * M) (G a) ∧
        if isFull then p ∈ (originIdeal r ℂ) ^ M
        else (linearCoordEquiv A hA) p ∈ weightedIdeal r hr ℂ M := by
    intro k hk β
    obtain ⟨A, hA, hp⟩ := hvan k hk β
    choose pf hpf_eq hpf_mem using hp
    refine ⟨A, hA, fun a => ⟨∑ b : Fin r, C a b • pf b, ?_, ?_⟩⟩
    · rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, map_smul, hpf_eq b]
      congr 1
      dsimp only [P']
      rw [map_mul, map_pow, torusTaylorHom_varY0, one_pow, one_mul]
    · cases isFull with
      | true =>
        simp only [ite_true] at hpf_mem ⊢
        refine Ideal.sum_mem _ fun b _ => ?_
        rw [MvPolynomial.smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ (hpf_mem b)
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hpf_mem ⊢
        rw [map_sum]
        refine Ideal.sum_mem _ fun b _ => ?_
        rw [map_smul, MvPolynomial.smul_eq_C_mul]
        exact Ideal.mul_mem_left _ _ (hpf_mem b)
  -- Step 4: Verify `hreg_loc` for `G` at every `pointIdeal (pts β)` via `elimZ` + `thetaHom` + `nzd_lift_embedSucc` + `backSubst`!
  have hreg_G : ∀ a : Fin r, ∀ β : Fin L, ∀ x : StdPoly (2 * r + 1) ℂ,
      (∃ t ∉ pointIdeal (pts β), t * (x * G a) ∈
        torusIdeal r ℂ ⊔ Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = G b }) →
      ∃ s ∉ pointIdeal (pts β), s * x ∈
        torusIdeal r ℂ ⊔ Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = G b } := by
    intro a β x ⟨t, ht_nm, htxG⟩
    let p := pts β
    have hp : ∀ i, p i ≠ 0 := hnz β
    let g (b : Fin r) : StdPoly r ℂ := ∑ c : Fin r, C b c • f β c
    let I_a : Ideal (StdPoly r ℂ) := Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = g b }
    -- Note `dehomHom p (elimZ D (G b)) = g b`!
    have hdehom_G : ∀ b : Fin r, dehomHom p (elimZ D (G b)) = g b := fun b => by
      dsimp only [G, g, f]
      rw [elimZ_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [elimZ_smul, map_smul]
    have htheta_G : ∀ b : Fin r,
        thetaHom p (elimZ D (G b)) = (1 + MvPolynomial.X 0) ^ (D + r * D) * embedSucc r (g b) := fun b => by
      rw [thetaHom_of_isHomogeneous p (elimZ_isHomogeneous (hG_hom b) le_rfl), hdehom_G b]
    -- Unpack `t * (x * G a) = u + ∑_{b < a} w_b * G b` with `u ∈ torusIdeal r ℂ`!
    rw [Submodule.mem_sup] at htxG
    rcases htxG with ⟨u, hu_torus, v, hv_span, huv⟩
    -- Express `u = ∑ i, q_i * torusQuad r ℂ i`!
    have hu_sum : ∃ q : Fin r → StdPoly (2 * r + 1) ℂ, u = ∑ i : Fin r, q i * torusQuad r ℂ i := by
      have hspan_eq : torusIdeal r ℂ = Ideal.span (Set.range fun i : Fin r => torusQuad r ℂ i) := by
        rw [torusIdeal, torusPartialIdeal]
        congr 1; ext y; simp only [Set.mem_setOf_eq, Set.mem_range]
        exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, i.isLt, hi.symm⟩⟩
      rw [hspan_eq, Ideal.mem_span_range_iff_exists_fun] at hu_torus
      rcases hu_torus with ⟨q, hq⟩
      exact ⟨q, hq.symm⟩
    rcases hu_sum with ⟨qu, hqu⟩
    -- Express `v = ∑ b : Fin r, (if b.val < a.val then wv b * G b else 0)`!
    have hv_sum : ∃ wv : Fin r → StdPoly (2 * r + 1) ℂ,
        v = ∑ b ∈ Finset.univ.filter (fun b : Fin r => b.val < a.val), wv b * G b := by
      let S_a : Finset (Fin r) := Finset.univ.filter (fun b : Fin r => b.val < a.val)
      have hspan_eq : Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = G b } =
          Ideal.span (Set.range fun b : S_a => G b.val) := by
        congr 1; ext y; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, Finset.mem_filter,
          Finset.mem_univ, true_and, S_a]
        exact ⟨fun ⟨b, hb, hy⟩ => ⟨b, hb, hy.symm⟩, fun ⟨b, hb, hy⟩ => ⟨b, hb, hy.symm⟩⟩
      rw [hspan_eq, Ideal.mem_span_range_iff_exists_fun] at hv_span
      rcases hv_span with ⟨wv', hwv'⟩
      refine ⟨fun b => if hb : b ∈ S_a then wv' ⟨b, hb⟩ else 0, ?_⟩
      rw [← hwv', ← Finset.sum_attach S_a]
      refine Finset.sum_congr rfl fun b _ => by simp [b.property]
    rcases hv_sum with ⟨wv, hwv⟩
    -- Pick uniform `Z`-bounds `Nt, Nx, Nq, Nw` so `elimZ` commutes with everything and kills `u`!
    let zB (F : StdPoly (2 * r + 1) ℂ) : ℕ := F.totalDegree
    have hzB : ∀ F : StdPoly (2 * r + 1) ℂ, ∀ s ∈ F.support, ∀ i : Fin r, s (varZ r i) ≤ zB F :=
      fun F s hs i => by
        have h1 : s (varZ r i) ≤ s.degree := by
          change s (varZ r i) ≤ s.sum (fun _ n => n)
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        exact le_trans h1 (MvPolynomial.le_totalDegree hs)
    have hzG : ∀ b : Fin r, ∀ s ∈ (G b).support, ∀ i : Fin r, s (varZ r i) ≤ D := fun b s hs i => by
      have hdeg : s.degree = D := degree_eq_of_isHomogeneous (hG_hom b) hs
      have h1 : s (varZ r i) ≤ s.degree := by
        change s (varZ r i) ≤ s.sum (fun _ n => n)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    let Nt := zB t
    let Nx := zB x
    let Nmax := max (Nt + Nx + D) (max (Finset.univ.sup (fun i => zB (qu i) + 1))
      (Finset.univ.sup (fun b => zB (wv b)) + D))
    have hNt_le : Nt + Nx + D ≤ Nmax := le_max_left _ _
    have hNu_le : ∀ i : Fin r, zB (qu i) + 1 ≤ Nmax := fun i =>
      le_trans (Finset.le_sup (f := fun i => zB (qu i) + 1) (Finset.mem_univ i))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hNw_le : ∀ b : Fin r, zB (wv b) + D ≤ Nmax := fun b =>
      le_trans (Nat.add_le_add_right (Finset.le_sup (f := fun b => zB (wv b)) (Finset.mem_univ b)) D)
        (le_trans (le_max_right _ _) (le_max_right _ _))
    -- Apply `elimZ Nmax` to `u + v = t * (x * G a)`!
    have helim_u : elimZ Nmax u = 0 := by
      rw [hqu, elimZ_sum]
      refine Finset.sum_eq_zero fun i _ =>
        elimZ_torusQuad_mul (qu i) i fun s hs j => by
          have := hzB (qu i) s hs j; have := hNu_le i; omega
    have helim_lhs : elimZ Nmax (t * (x * G a)) =
        (∏ i : Fin r, MvPolynomial.X i.succ) ^ (Nmax - (Nt + Nx + D)) *
          (elimZ Nt t * (elimZ Nx x * elimZ D (G a))) := by
      have h1 : Nmax = (Nt + Nx + D) + (Nmax - (Nt + Nx + D)) := (Nat.add_sub_of_le hNt_le).symm
      have htxg_z : ∀ s ∈ (t * (x * G a)).support, ∀ i : Fin r, s (varZ r i) ≤ Nt + Nx + D := by
        intro s hs i
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂₃, hs₂₃, rfl⟩
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs₂₃) with ⟨s₂, hs₂, s₃, hs₃, rfl⟩
        simp only [Finsupp.add_apply]
        have := hzB t s₁ hs₁ i; have := hzB x s₂ hs₂ i; have := hzG a s₃ hs₃ i; omega
      have hxg_z : ∀ s ∈ (x * G a).support, ∀ i : Fin r, s (varZ r i) ≤ Nx + D := by
        intro s hs i
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₂, hs₂, s₃, hs₃, rfl⟩
        simp only [Finsupp.add_apply]
        have := hzB x s₂ hs₂ i; have := hzG a s₃ hs₃ i; omega
      conv_lhs => rw [h1]
      rw [elimZ_add_N htxg_z, Nat.add_assoc, elimZ_mul (hzB t) hxg_z, elimZ_mul (hzB x) (hzG a)]
    have helim_v : elimZ Nmax v =
        ∑ b ∈ Finset.univ.filter (fun b : Fin r => b.val < a.val),
          ((∏ i : Fin r, MvPolynomial.X i.succ) ^ (Nmax - (zB (wv b) + D)) * elimZ (zB (wv b)) (wv b)) *
            elimZ D (G b) := by
      rw [hwv, elimZ_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : Nmax = (zB (wv b) + D) + (Nmax - (zB (wv b) + D)) := (Nat.add_sub_of_le (hNw_le b)).symm
      have hwb_z : ∀ s ∈ (wv b * G b).support, ∀ i : Fin r, s (varZ r i) ≤ zB (wv b) + D := by
        intro s hs i
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
        simp only [Finsupp.add_apply]
        have := hzB (wv b) s₁ hs₁ i; have := hzG b s₂ hs₂ i; omega
      conv_lhs => rw [h1]
      rw [elimZ_add_N hwb_z, elimZ_mul (hzB (wv b)) (hzG b), mul_assoc]
    -- Apply `thetaHom p` to `elimZ Nmax (t * (x * G a)) = elimZ Nmax v`!
    have htheta_eq : thetaHom p (elimZ Nmax (t * (x * G a))) = thetaHom p (elimZ Nmax v) := by
      rw [← huv, elimZ_add, helim_u, zero_add]
    conv_lhs at htheta_eq => rw [helim_lhs, map_mul, map_mul, map_mul, htheta_G a]
    conv_rhs at htheta_eq => rw [helim_v, map_sum]
    -- Define the non-vanishing multiplier `T_mult` in `StdPoly (r + 1) ℂ`!
    let T_mult : StdPoly (r + 1) ℂ :=
      thetaHom p ((∏ i : Fin r, MvPolynomial.X i.succ) ^ (Nmax - (Nt + Nx + D))) *
        thetaHom p (elimZ Nt t) * (1 + MvPolynomial.X 0) ^ (D + r * D)
    have hT_mult_nm : T_mult ∉ originIdeal (r + 1) ℂ := by
      rw [originIdeal_eq_ker_eval_zero, RingHom.mem_ker]
      dsimp only [T_mult]
      rw [map_mul, map_mul, eval_zero_thetaHom, eval_zero_thetaHom]
      have h1 : pointEval p (inclYX r ((∏ i : Fin r, MvPolynomial.X i.succ) ^ (Nmax - (Nt + Nx + D)))) =
          (∏ i : Fin r, p i) ^ (Nmax - (Nt + Nx + D)) := by
        have hincl_prod : inclYX r (∏ i : Fin r, MvPolynomial.X i.succ) = prodX r := by
          rw [map_prod]; exact Finset.prod_congr rfl fun i _ => inclYX_X_succ r i
        rw [map_pow, hincl_prod, map_pow, pointEval_prodX p hp]
      have h2 : pointEval p (inclYX r (elimZ Nt t)) = (∏ i : Fin r, p i) ^ Nt * pointEval p t := by
        have hmem := inclYX_elimZ_sub_mem_torusIdeal t (hzB t)
        have hker : torusIdeal r ℂ ≤ RingHom.ker (pointEval p).toRingHom := by
          rw [torusIdeal, torusPartialIdeal, Ideal.span_le]
          rintro _ ⟨i, _, rfl⟩
          change pointEval p (torusQuad r ℂ i) = 0
          dsimp only [torusQuad]
          rw [map_sub, map_mul, map_pow]
          have hY : pointEval p (MvPolynomial.X (varY0 r)) = 1 := by simp [pointEval, varY0]
          have hX : pointEval p (MvPolynomial.X (varX r i)) = p i := by
            dsimp only [pointEval, varX]; rw [MvPolynomial.aeval_X]
            have h0 : ¬ (i.val + 1 = 0) := by omega
            have hx : i.val + 1 ≤ r := by omega
            rw [dif_neg h0, dif_pos hx]
            exact congrArg p (Fin.ext (by simp))
          have hZ : pointEval p (MvPolynomial.X (varZ r i)) = (p i)⁻¹ := by
            dsimp only [pointEval, varZ]; rw [MvPolynomial.aeval_X]
            have hi := i.isLt
            have h0 : ¬ (r + 1 + i.val = 0) := by omega
            have hx : ¬ (r + 1 + i.val ≤ r) := by omega
            rw [dif_neg h0, dif_neg hx]
            exact congrArg (fun k => (p k)⁻¹) (Fin.ext (show r + 1 + i.val - r - 1 = i.val by omega))
          rw [hX, hZ, hY, mul_inv_cancel₀ (hp i), one_pow, sub_self]
        have h0 : pointEval p ((prodX r) ^ Nt * t - inclYX r (elimZ Nt t)) = 0 := hker hmem
        rw [map_sub, map_mul, map_pow, pointEval_prodX p hp, sub_eq_zero] at h0
        exact h0.symm
      have h3 : MvPolynomial.eval (0 : Fin (r + 1) → ℂ) ((1 + MvPolynomial.X 0) ^ (D + r * D)) = 1 := by
        simp
      rw [h1, h2, h3, mul_one]
      have hprod_ne : (∏ i : Fin r, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
      have ht_ne : pointEval p t ≠ 0 := ht_nm
      exact mul_ne_zero (pow_ne_zero _ hprod_ne) (mul_ne_zero (pow_ne_zero _ hprod_ne) ht_ne)
    -- Show `T_mult * (thetaHom p (elimZ Nx x) * embedSucc r (g a)) ∈ Ideal.map (embedSucc r) I_a`!
    have hmem_map : T_mult * (thetaHom p (elimZ Nx x) * embedSucc r (g a)) ∈
        Ideal.map (embedSucc r).toRingHom I_a := by
      have hlhs_rw : T_mult * (thetaHom p (elimZ Nx x) * embedSucc r (g a)) =
          thetaHom p ((∏ i : Fin r, MvPolynomial.X i.succ) ^ (Nmax - (Nt + Nx + D))) *
            (thetaHom p (elimZ Nt t) * (thetaHom p (elimZ Nx x) *
              ((1 + MvPolynomial.X 0) ^ (D + r * D) * embedSucc r (g a)))) := by
        dsimp only [T_mult]; ac_rfl
      rw [hlhs_rw, htheta_eq]
      refine Ideal.sum_mem _ fun b hb => ?_
      rw [map_mul, htheta_G b]
      have hba : b.val < a.val := (Finset.mem_filter.mp hb).2
      have hgb : embedSucc r (g b) ∈ Ideal.map (embedSucc r).toRingHom I_a :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨b, hba, rfl⟩)
      rw [← mul_assoc]
      exact Ideal.mul_mem_left _ _ hgb
    -- Lift regularity from `StdPoly r ℂ` to `StdPoly (r + 1) ℂ` via `nzd_lift_embedSucc`!
    obtain ⟨s₁, hs₁_nm, hs₁_mem⟩ :=
      nzd_lift_embedSucc I_a (g a) (fun y hy => hC_reg β a y hy)
        (thetaHom p (elimZ Nx x)) ⟨T_mult, hT_mult_nm, hmem_map⟩
    -- Express `s₁ * thetaHom p (elimZ Nx x) = ∑_{b < a} u_b * embedSucc r (g b)`!
    have hs₁_sum : ∃ ub : Fin r → StdPoly (r + 1) ℂ,
        s₁ * thetaHom p (elimZ Nx x) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin r => b.val < a.val), ub b * embedSucc r (g b) := by
      let S_a : Finset (Fin r) := Finset.univ.filter (fun b : Fin r => b.val < a.val)
      have hmap_eq : Ideal.map (embedSucc r).toRingHom I_a =
          Ideal.span (Set.range fun b : S_a => embedSucc r (g b.val)) := by
        dsimp only [I_a]
        rw [Ideal.map_span]
        congr 1; ext y; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ, true_and, S_a]
        exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hy⟩ => ⟨b, hb, hy⟩, fun ⟨b, hb, hy⟩ => ⟨g b, ⟨b, hb, rfl⟩, hy⟩⟩
      rw [hmap_eq, Ideal.mem_span_range_iff_exists_fun] at hs₁_mem
      rcases hs₁_mem with ⟨ub', hub'⟩
      refine ⟨fun b => if hb : b ∈ S_a then ub' ⟨b, hb⟩ else 0, ?_⟩
      rw [← hub', ← Finset.sum_attach S_a]
      refine Finset.sum_congr rfl fun b _ => by simp [b.property]
    rcases hs₁_sum with ⟨ub, hub⟩
    -- Multiply by `(1 + X 0)^(D + r*D)` so RHS uses `thetaHom p (elimZ D (G b))`!
    have hmul_pow : (s₁ * (1 + MvPolynomial.X 0) ^ (D + r * D)) * thetaHom p (elimZ Nx x) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin r => b.val < a.val),
          ub b * thetaHom p (elimZ D (G b)) := by
      calc (s₁ * (1 + MvPolynomial.X 0) ^ (D + r * D)) * thetaHom p (elimZ Nx x)
          = (1 + MvPolynomial.X 0) ^ (D + r * D) * (s₁ * thetaHom p (elimZ Nx x)) := by ac_rfl
        _ = (1 + MvPolynomial.X 0) ^ (D + r * D) *
              ∑ b ∈ Finset.univ.filter (fun b : Fin r => b.val < a.val), ub b * embedSucc r (g b) := by rw [hub]
        _ = ∑ b ∈ Finset.univ.filter (fun b : Fin r => b.val < a.val),
              ub b * ((1 + MvPolynomial.X 0) ^ (D + r * D) * embedSucc r (g b)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ac_rfl
        _ = _ := Finset.sum_congr rfl fun b _ => by rw [htheta_G b]
    -- Apply `backSubst p d_all` for a common large `d_all`!
    let uB (q : StdPoly (r + 1) ℂ) : ℕ := q.totalDegree
    have huB : ∀ q : StdPoly (r + 1) ℂ, ∀ s ∈ q.support, uDeg s ≤ uB q := fun q s hs => by
      have hle : uDeg s ≤ s.degree := by
        dsimp only [uDeg]
        change ∑ i : Fin r, s i.succ ≤ s.sum (fun _ n => n)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]; omega
      exact le_trans hle (MvPolynomial.le_totalDegree hs)
    let q_s := s₁ * (1 + MvPolynomial.X 0) ^ (D + r * D)
    let ds := uB q_s
    let dx := uB (elimZ Nx x)
    let dG := D + r * D
    have hdG_u : ∀ b : Fin r, ∀ s ∈ (elimZ D (G b)).support, uDeg s ≤ dG := fun b s hs => by
      have hdeg : s.degree = dG := degree_eq_of_isHomogeneous (elimZ_isHomogeneous (hG_hom b) le_rfl) hs
      have hle : uDeg s ≤ s.degree := by
        dsimp only [uDeg]
        change ∑ i : Fin r, s i.succ ≤ s.sum (fun _ n => n)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]; omega
      omega
    let d_all := max (ds + dx) (Finset.univ.sup (fun b => uB (ub b)) + dG)
    have hds_le : ds + dx ≤ d_all := le_max_left _ _
    have hdu_le : ∀ b : Fin r, uB (ub b) + dG ≤ d_all := fun b =>
      le_trans (Nat.add_le_add_right (Finset.le_sup (f := fun b => uB (ub b)) (Finset.mem_univ b)) dG)
        (le_max_right _ _)
    have hback_eq := congrArg (backSubst p d_all) hmul_pow
    have hqs_tx_u : ∀ s ∈ (q_s * thetaHom p (elimZ Nx x)).support, uDeg s ≤ ds + dx :=
      uDeg_le_of_mul (huB q_s) (uDeg_le_of_thetaHom p (huB (elimZ Nx x)))
    have hlhs_back : backSubst p d_all (q_s * thetaHom p (elimZ Nx x)) =
        (MvPolynomial.X 0) ^ (d_all - ds) * backSubst p ds q_s * elimZ Nx x := by
      have h1 : d_all = (ds + dx) + (d_all - (ds + dx)) := (Nat.add_sub_of_le hds_le).symm
      conv_lhs => rw [h1]
      rw [backSubst_add_d p hqs_tx_u,
        backSubst_mul p (huB q_s) (uDeg_le_of_thetaHom p (huB (elimZ Nx x))),
        backSubst_thetaHom p hp (huB (elimZ Nx x))]
      have hexp : d_all - (ds + dx) + dx = d_all - ds := by omega
      have hpow : (MvPolynomial.X 0 : StdPoly (r + 1) ℂ) ^ (d_all - (ds + dx)) * MvPolynomial.X 0 ^ dx =
          MvPolynomial.X 0 ^ (d_all - ds) := by rw [← pow_add, hexp]
      set X0 := (MvPolynomial.X 0 : StdPoly (r + 1) ℂ)
      set B := backSubst p ds q_s
      set E := elimZ Nx x
      calc X0 ^ (d_all - (ds + dx)) * (B * (X0 ^ dx * E))
          = (X0 ^ (d_all - (ds + dx)) * X0 ^ dx) * B * E := by ac_rfl
        _ = X0 ^ (d_all - ds) * B * E := by rw [hpow]
    have hrhs_back : backSubst p d_all
        (∑ b ∈ Finset.univ.filter (fun b : Fin r => b.val < a.val), ub b * thetaHom p (elimZ D (G b))) =
        ∑ b ∈ Finset.univ.filter (fun b : Fin r => b.val < a.val),
          ((MvPolynomial.X 0) ^ (d_all - uB (ub b)) * backSubst p (uB (ub b)) (ub b)) * elimZ D (G b) := by
      rw [backSubst_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : d_all = (uB (ub b) + dG) + (d_all - (uB (ub b) + dG)) := (Nat.add_sub_of_le (hdu_le b)).symm
      have hub_u : ∀ s ∈ (ub b * thetaHom p (elimZ D (G b))).support, uDeg s ≤ uB (ub b) + dG :=
        uDeg_le_of_mul (huB (ub b)) (uDeg_le_of_thetaHom p (hdG_u b))
      conv_lhs => rw [h1]
      rw [backSubst_add_d p hub_u,
        backSubst_mul p (huB (ub b)) (uDeg_le_of_thetaHom p (hdG_u b)),
        backSubst_thetaHom p hp (hdG_u b)]
      have hexp : d_all - (uB (ub b) + dG) + dG = d_all - uB (ub b) := by omega
      have hpow : (MvPolynomial.X 0 : StdPoly (r + 1) ℂ) ^ (d_all - (uB (ub b) + dG)) * MvPolynomial.X 0 ^ dG =
          MvPolynomial.X 0 ^ (d_all - uB (ub b)) := by rw [← pow_add, hexp]
      set X0 := (MvPolynomial.X 0 : StdPoly (r + 1) ℂ)
      set B := backSubst p (uB (ub b)) (ub b)
      set E := elimZ D (G b)
      calc X0 ^ (d_all - (uB (ub b) + dG)) * (B * (X0 ^ dG * E))
          = (X0 ^ (d_all - (uB (ub b) + dG)) * X0 ^ dG) * B * E := by ac_rfl
        _ = (X0 ^ (d_all - uB (ub b)) * B) * E := by rw [hpow]
    rw [hlhs_back, hrhs_back] at hback_eq
    -- Apply `inclYX r` to `hback_eq`, and replace `inclYX r (elimZ N F)` with `prodX^N * F (mod torusIdeal)`!
    let s_final : StdPoly (2 * r + 1) ℂ :=
      inclYX r ((MvPolynomial.X 0) ^ (d_all - ds) * backSubst p ds q_s) * (prodX r) ^ Nx
    refine ⟨s_final, ?_, ?_⟩
    · intro hmem
      have h0 : pointEval p s_final = 0 := hmem
      dsimp only [s_final] at h0
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, inclYX_X_zero,
        pointEval_inclYX_backSubst p hp, pointEval_prodX p hp] at h0
      have hY0 : pointEval p (MvPolynomial.X (varY0 r)) = 1 := by simp [pointEval, varY0]
      have hqs_ev : MvPolynomial.eval (0 : Fin (r + 1) → ℂ) q_s = MvPolynomial.eval (0 : Fin (r + 1) → ℂ) s₁ := by
        dsimp only [q_s]; simp
      rw [hY0, one_pow, one_mul, hqs_ev] at h0
      have hs1_ne : MvPolynomial.eval (0 : Fin (r + 1) → ℂ) s₁ ≠ 0 := by
        intro heq
        exact hs₁_nm (by rw [originIdeal_eq_ker_eval_zero]; exact heq)
      have hprod_ne : (∏ i : Fin r, p i) ^ Nx ≠ 0 :=
        pow_ne_zero Nx (Finset.prod_ne_zero_iff.mpr fun i _ => hp i)
      exact mul_ne_zero hs1_ne hprod_ne h0
    · let J := torusIdeal r ℂ ⊔ Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = G b }
      have h1 : s_final * x - inclYX r ((MvPolynomial.X 0) ^ (d_all - ds) * backSubst p ds q_s * elimZ Nx x) ∈ J := by
        dsimp only [s_final]
        rw [map_mul (inclYX r) ((MvPolynomial.X 0) ^ (d_all - ds) * backSubst p ds q_s) (elimZ Nx x),
          mul_assoc, ← mul_sub]
        exact Ideal.mul_mem_left J _ (Ideal.mem_sup_left (inclYX_elimZ_sub_mem_torusIdeal x (hzB x)))
      have h2 : inclYX r ((MvPolynomial.X 0) ^ (d_all - ds) * backSubst p ds q_s * elimZ Nx x) ∈ J := by
        rw [hback_eq, map_sum]
        refine Ideal.sum_mem J fun b hb => ?_
        rw [map_mul]
        have hba : b.val < a.val := (Finset.mem_filter.mp hb).2
        have hG_J : (prodX r) ^ D * G b ∈ J :=
          Ideal.mul_mem_left J _ (Ideal.mem_sup_right (Ideal.subset_span ⟨b, hba, rfl⟩))
        have hdiff_J : (prodX r) ^ D * G b - inclYX r (elimZ D (G b)) ∈ J :=
          Ideal.mem_sup_left (inclYX_elimZ_sub_mem_torusIdeal (G b) (hzG b))
        have hincl_J : inclYX r (elimZ D (G b)) ∈ J := by
          have := J.sub_mem hG_J hdiff_J
          rwa [sub_sub_cancel] at this
        exact J.mul_mem_left _ hincl_J
      have := J.add_mem h1 h2
      rwa [sub_add_cancel] at this
  -- Step 5: Invoke `zero_dim_bezout_torus_weighted_mult` on `G`!
  exact zero_dim_bezout_torus_weighted_mult hr hM isFull pts hinj hnz G (fun _ => D)
    hG_hom (fun _ => le_rfl) hreg_G hvan_G

end ConeBridge

/-! ## 4. 로랑 다항식 환 `LaurPoly r`과 가중 차수 영차원 Bézout 정리 (`weighted_zero_dim_bezout_laurent`) -/

section WeightedLaurentBezout

/-- `r`-변수 복소 로랑 다항식 환 `ℂ[y_0^{±1}, ..., y_{r-1}^{±1}] = AddMonoidAlgebra ℂ (Fin r → ℤ)`. -/
abbrev LaurPoly (r : ℕ) := AddMonoidAlgebra ℂ (Fin r → ℤ)

/-- 토러스 점 `x ∈ (ℂ×)^r`에서의 로랑 다항식 평가 준동형 `laurEval x hx : LaurPoly r →ₐ[ℂ] ℂ`. -/
noncomputable def laurEval {r : ℕ} (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0) : LaurPoly r →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin r → ℤ)
    { toFun := fun m => ∏ i : Fin r, (x i) ^ (Multiplicative.toAdd m i)
      map_one' := by
        simp only [toAdd_one, Pi.zero_apply, zpow_zero, Finset.prod_const_one]
      map_mul' := fun m₁ m₂ => by
        simp only [toAdd_mul, Pi.add_apply]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _ }

lemma laurEval_single {r : ℕ} (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0) (m : Fin r → ℤ) (c : ℂ) :
    laurEval x hx (AddMonoidAlgebra.single m c) = c * ∏ i : Fin r, (x i) ^ (m i) := by
  dsimp only [laurEval]
  rw [AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Algebra.smul_def,
    Algebra.algebraMap_self, RingHom.id_apply]

lemma laurEval_apply {r : ℕ} (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0) (P : LaurPoly r) :
    laurEval x hx P = ∑ m ∈ P.coeff.support, P.coeff m * ∏ i : Fin r, (x i) ^ (m i) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P, Finsupp.sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => laurEval_single x hx m (P.coeff m)

/-- 로랑 환에서의 점 극대아이디얼 `laurPointIdeal x hx = ker (laurEval x hx)`. -/
noncomputable def laurPointIdeal {r : ℕ} (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0) : Ideal (LaurPoly r) :=
  RingHom.ker (laurEval x hx).toRingHom

lemma laurPointIdeal_isMaximal {r : ℕ} (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0) :
    (laurPointIdeal x hx).IsMaximal := by
  have hsurj : Function.Surjective (laurEval x hx).toRingHom := fun c =>
    ⟨AddMonoidAlgebra.single 0 c, by simp [laurEval_single]⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

lemma laurPointIdeal_isPrime {r : ℕ} (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0) :
    (laurPointIdeal x hx).IsPrime :=
  (laurPointIdeal_isMaximal x hx).isPrime

/-- 방향 행렬 `A : Matrix (Fin r) (Fin r) ℂ`의 열벡터들을 따라 다중지수 `α`만큼 반복 미분하는 오일러 미분 연산자
`laurIterDeriv A α P` (단항식 `y^m`에 `∏_j (∑_i m_i A_{i,j})^{α_j}`를 곱함). -/
noncomputable def laurIterDeriv {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (α : Fin r →₀ ℕ)
    (P : LaurPoly r) : LaurPoly r :=
  ∑ m ∈ P.coeff.support,
    AddMonoidAlgebra.single m (P.coeff m * ∏ j : Fin r, (∑ i : Fin r, (m i : ℂ) * A i j) ^ (α j))

lemma laurEval_laurIterDeriv {r : ℕ} (x : Fin r → ℂ) (hx : ∀ i, x i ≠ 0)
    (A : Matrix (Fin r) (Fin r) ℂ) (α : Fin r →₀ ℕ) (P : LaurPoly r) :
    laurEval x hx (laurIterDeriv A α P) =
      ∑ m ∈ P.coeff.support, (P.coeff m * ∏ i : Fin r, (x i) ^ (m i)) *
        ∏ j : Fin r, (∑ i : Fin r, (m i : ℂ) * A i j) ^ (α j) := by
  dsimp only [laurIterDeriv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [laurEval_single]; ring

/-- 가중 거듭제곱 치환 `y_i ↦ t_i^{w_i}`에 해당하는 `ℂ`-대수 준동형 `laurPowerSubst w : LaurPoly r →ₐ[ℂ] LaurPoly r`. -/
noncomputable def laurPowerSubst {r : ℕ} (w : Fin r → ℕ) : LaurPoly r →ₐ[ℂ] LaurPoly r :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
    { toFun := fun (m : Fin r → ℤ) (i : Fin r) => (w i : ℤ) * m i
      map_zero' := by ext i; simp
      map_add' := fun m₁ m₂ => by ext i; simp [mul_add] }

lemma laurPowerSubst_single {r : ℕ} (w : Fin r → ℕ) (m : Fin r → ℤ) (c : ℂ) :
    laurPowerSubst w (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (fun i => (w i : ℤ) * m i) c := by
  dsimp only [laurPowerSubst]
  exact AddMonoidAlgebra.mapDomain_single

lemma laurEval_laurPowerSubst {r : ℕ} (w : Fin r → ℕ) (t : Fin r → ℂ) (ht : ∀ i, t i ≠ 0)
    (P : LaurPoly r) :
    laurEval t ht (laurPowerSubst w P) =
      laurEval (fun i => (t i) ^ (w i)) (fun i => pow_ne_zero _ (ht i)) P := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P, Finsupp.sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single P, Finsupp.sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [laurPowerSubst_single, laurEval_single, laurEval_single]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_mul, zpow_natCast]

lemma laurPowerSubst_support_l1_le {r D₀ : ℕ} (w : Fin r → ℕ) (Q : LaurPoly r)
    (hQ : ∀ m ∈ Q.coeff.support, ∑ i : Fin r, w i * (m i).natAbs ≤ D₀) :
    ∀ m' ∈ (laurPowerSubst w Q).coeff.support, ∑ i : Fin r, (m' i).natAbs ≤ D₀ := by
  intro m' hm'
  rw [← AddMonoidAlgebra.sum_coeff_single Q, Finsupp.sum, map_sum] at hm'
  have hex : ∃ m ∈ Q.coeff.support, m' ∈ (laurPowerSubst w (AddMonoidAlgebra.single m (Q.coeff m))).coeff.support := by
    generalize hS : Q.coeff.support = S at hm' ⊢
    clear hQ hS
    classical
    induction S using Finset.induction_on with
    | empty => simp at hm'
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add] at hm'
      rcases Finset.mem_union.mp (Finsupp.support_add hm') with h | h
      · exact ⟨a, Finset.mem_insert_self _ _, h⟩
      · obtain ⟨b, hbT, hb⟩ := ih h
        exact ⟨b, Finset.mem_insert_of_mem hbT, hb⟩
  rcases hex with ⟨m, hm, hm'_s⟩
  rw [laurPowerSubst_single] at hm'_s
  have heq : m' = fun i => (w i : ℤ) * m i :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset hm'_s)
  subst heq
  calc ∑ i : Fin r, ((w i : ℤ) * m i).natAbs
      = ∑ i : Fin r, w i * (m i).natAbs :=
        Finset.sum_congr rfl fun i _ => by rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ D₀ := hQ m hm

/-- `w i ≥ 1`이면 `laurPowerSubst w`는 정수적 확장(`RingHom.IsIntegral`)이다! -/
lemma laurPowerSubst_isIntegral {r : ℕ} (w : Fin r → ℕ) (hw : ∀ i, 1 ≤ w i) :
    (laurPowerSubst w).toRingHom.IsIntegral := by
  classical
  let f : LaurPoly r →+* LaurPoly r := (laurPowerSubst w).toRingHom
  -- Show every `single m c` is integral over `f`, then conclude by finite sum!
  have hsingle : ∀ (m : Fin r → ℤ) (c : ℂ), f.IsIntegralElem (AddMonoidAlgebra.single m c) := by
    intro m c
    -- First show `x_i := single (Pi.single i (m i)) 1` is integral over `f`!
    have hcoord : ∀ i : Fin r, f.IsIntegralElem (AddMonoidAlgebra.single (Pi.single i (m i)) (1 : ℂ)) := by
      intro i
      let x : LaurPoly r := AddMonoidAlgebra.single (Pi.single i (m i)) 1
      have hpow : x ^ (w i) = f x := by
        have h1 : ∀ k : ℕ, x ^ k = AddMonoidAlgebra.single (Pi.single i ((k : ℤ) * m i)) (1 : ℂ) := by
          intro k
          induction k with
          | zero =>
            rw [pow_zero, AddMonoidAlgebra.one_def]
            congr 1; ext j; simp
          | succ k' ih =>
            rw [pow_succ, ih]
            dsimp only [x]
            rw [AddMonoidAlgebra.single_mul_single, one_mul]
            congr 1; ext j
            by_cases hji : j = i
            · subst hji; simp [add_mul]
            · simp [Pi.single_eq_of_ne hji]
        rw [h1 (w i)]
        change AddMonoidAlgebra.single (Pi.single i ((w i : ℤ) * m i)) 1 = laurPowerSubst w x
        dsimp only [x]
        rw [laurPowerSubst_single]
        congr 1; ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      refine ⟨Polynomial.X ^ (w i) - Polynomial.C x, ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C x (by have := hw i; omega)
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hpow, sub_self]
    have hdecomp : AddMonoidAlgebra.single m c =
        f (AddMonoidAlgebra.single 0 c) * ∏ i : Fin r, AddMonoidAlgebra.single (Pi.single i (m i)) (1 : ℂ) := by
      have h0 : f (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 c := by
        change laurPowerSubst w (AddMonoidAlgebra.single 0 c) = _
        rw [laurPowerSubst_single]; congr 1
      have hprod : ∀ (S : Finset (Fin r)),
          (∏ i ∈ S, AddMonoidAlgebra.single (Pi.single i (m i)) (1 : ℂ)) =
          AddMonoidAlgebra.single (fun j => if j ∈ S then m j else 0) 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty, AddMonoidAlgebra.one_def]
          congr 1
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul]
          congr 1; ext j
          by_cases hja : j = a
          · subst hja; simp [ha]
          · simp [Pi.single_eq_of_ne hja, hja]
      rw [h0, hprod Finset.univ, AddMonoidAlgebra.single_mul_single, mul_one, zero_add]
      congr 1; ext j; simp
    rw [hdecomp]
    let : Algebra (LaurPoly r) (LaurPoly r) := f.toAlgebra
    have hmul_int : IsIntegral (LaurPoly r)
        (∏ i : Fin r, AddMonoidAlgebra.single (Pi.single i (m i)) (1 : ℂ)) := by
      have hgen : ∀ (S : Finset (Fin r)),
          IsIntegral (LaurPoly r) (∏ i ∈ S, AddMonoidAlgebra.single (Pi.single i (m i)) (1 : ℂ)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => rw [Finset.prod_empty]; exact isIntegral_one
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          exact IsIntegral.mul (hcoord a) ih
      exact hgen Finset.univ
    exact IsIntegral.mul (isIntegral_algebraMap (x := AddMonoidAlgebra.single 0 c)) hmul_int
  intro P
  letI : Algebra (LaurPoly r) (LaurPoly r) := f.toAlgebra
  rw [← AddMonoidAlgebra.sum_coeff_single P, Finsupp.sum]
  have hgen : ∀ (S : Finset (Fin r → ℤ)),
      IsIntegral (LaurPoly r) (∑ m ∈ S, AddMonoidAlgebra.single m (P.coeff m)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact isIntegral_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact IsIntegral.add (hsingle a (P.coeff a)) ih
  exact hgen P.coeff.support

/-- 로랑 지수 `m : Fin r → ℤ`를 `D₀`차 사영 단항식 지수 `Fin (2 * r + 1) →₀ ℕ`으로 동차화. -/
noncomputable def homogLaurExp {r : ℕ} (D₀ : ℕ) (m : Fin r → ℤ) : Fin (2 * r + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin (2 * r + 1) =>
    match torusVarEquiv r j with
    | none => D₀ - ∑ i : Fin r, (m i).natAbs
    | some (Sum.inl i) => (m i).toNat
    | some (Sum.inr i) => (-m i).toNat

lemma homogLaurExp_varY0 {r : ℕ} (D₀ : ℕ) (m : Fin r → ℤ) :
    homogLaurExp D₀ m (varY0 r) = D₀ - ∑ i : Fin r, (m i).natAbs := by
  simp [homogLaurExp, torusVarEquiv, varY0]

lemma homogLaurExp_varX {r : ℕ} (D₀ : ℕ) (m : Fin r → ℤ) (i : Fin r) :
    homogLaurExp D₀ m (varX r i) = (m i).toNat := by
  have heq : torusVarEquiv r (varX r i) = some (Sum.inl i) :=
    (torusVarEquiv r).right_inv (some (Sum.inl i))
  simp [homogLaurExp, heq]

lemma homogLaurExp_varZ {r : ℕ} (D₀ : ℕ) (m : Fin r → ℤ) (i : Fin r) :
    homogLaurExp D₀ m (varZ r i) = (-m i).toNat := by
  have heq : torusVarEquiv r (varZ r i) = some (Sum.inr i) :=
    (torusVarEquiv r).right_inv (some (Sum.inr i))
  simp [homogLaurExp, heq]

lemma homogLaurExp_degree {r D₀ : ℕ} {m : Fin r → ℤ}
    (hm : ∑ i : Fin r, (m i).natAbs ≤ D₀) :
    (homogLaurExp D₀ m).degree = D₀ := by
  change (homogLaurExp D₀ m).sum (fun _ n => n) = D₀
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Equiv.sum_comp (torusVarEquiv r).symm]
  simp only [Fintype.sum_option, Fintype.sum_sum_type]
  change homogLaurExp D₀ m (varY0 r) +
      ((∑ i : Fin r, homogLaurExp D₀ m (varX r i)) +
        ∑ i : Fin r, homogLaurExp D₀ m (varZ r i)) = D₀
  simp only [homogLaurExp_varY0, homogLaurExp_varX, homogLaurExp_varZ]
  have hsum : (∑ i : Fin r, (m i).toNat) + (∑ i : Fin r, (-m i).toNat) = ∑ i : Fin r, (m i).natAbs := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by omega
  omega

/-- 로랑 다항식의 `D₀`차 사영 동차화 `homogLaurent D₀ Q : StdPoly (2 * r + 1) ℂ`. -/
noncomputable def homogLaurent {r : ℕ} (D₀ : ℕ) (Q : LaurPoly r) : StdPoly (2 * r + 1) ℂ :=
  ∑ m ∈ Q.coeff.support, MvPolynomial.monomial (homogLaurExp D₀ m) (Q.coeff m)

lemma homogLaurent_isHomogeneous {r D₀ : ℕ} {Q : LaurPoly r}
    (hQ : ∀ m ∈ Q.coeff.support, ∑ i : Fin r, (m i).natAbs ≤ D₀) :
    (homogLaurent D₀ Q).IsHomogeneous D₀ := by
  dsimp only [homogLaurent]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  apply MvPolynomial.isHomogeneous_monomial
  exact homogLaurExp_degree (hQ m hm)

/-- `dehomHom t (elimZ D₀ (homogLaurent D₀ Q))`와 `LaurPoly r → Localization.AtPrime (originIdeal r ℂ)`의 연결! -/
noncomputable def laurToOriginLoc {r : ℕ} (t : Fin r → ℂ) (ht : ∀ i, t i ≠ 0) :
    LaurPoly r →ₐ[ℂ] Localization.AtPrime (originIdeal r ℂ) :=
  let R₀ := Localization.AtPrime (originIdeal r ℂ)
  let φ : StdPoly r ℂ →ₐ[ℂ] R₀ := IsScalarTower.toAlgHom ℂ (StdPoly r ℂ) R₀
  have hunit : ∀ i : Fin r, IsUnit (φ (MvPolynomial.C (t i) * (1 + MvPolynomial.X i))) := fun i => by
    have hnm : MvPolynomial.C (t i) * (1 + MvPolynomial.X i) ∉ originIdeal r ℂ := by
      intro hmem
      rw [originIdeal_eq_ker_eval_zero, RingHom.mem_ker] at hmem
      simp [ht i] at hmem
    exact IsLocalization.map_units R₀ (⟨_, hnm⟩ : (originIdeal r ℂ).primeCompl)
  AddMonoidAlgebra.lift ℂ R₀ (Fin r → ℤ)
    { toFun := fun m => ∏ i : Fin r, (((hunit i).unit ^ (Multiplicative.toAdd m i) : R₀ˣ) : R₀)
      map_one' := by simp
      map_mul' := fun m₁ m₂ => by
        simp only [toAdd_mul, Pi.add_apply]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by rw [zpow_add, Units.val_mul] }

lemma algebraMap_dehomHom_elimZ_homogLaurent {r D₀ : ℕ} (t : Fin r → ℂ) (ht : ∀ i, t i ≠ 0)
    (Q : LaurPoly r) (hQ : ∀ m ∈ Q.coeff.support, ∑ i : Fin r, (m i).natAbs ≤ D₀) :
    let R₀ := Localization.AtPrime (originIdeal r ℂ)
    algebraMap (StdPoly r ℂ) R₀ (dehomHom t (elimZ D₀ (homogLaurent D₀ Q))) =
      algebraMap (StdPoly r ℂ) R₀ ((∏ i : Fin r, MvPolynomial.C (t i) * (1 + MvPolynomial.X i)) ^ D₀) *
        laurToOriginLoc t ht Q := by
  intro R₀
  let φ : StdPoly r ℂ →+* R₀ := algebraMap (StdPoly r ℂ) R₀
  have hnm_i : ∀ i : Fin r, MvPolynomial.C (t i) * (1 + MvPolynomial.X i) ∉ originIdeal r ℂ := fun i hmem => by
    rw [originIdeal_eq_ker_eval_zero, RingHom.mem_ker] at hmem
    simp [ht i] at hmem
  have hunit : ∀ i : Fin r, IsUnit (φ (MvPolynomial.C (t i) * (1 + MvPolynomial.X i))) := fun i =>
    IsLocalization.map_units R₀ (⟨MvPolynomial.C (t i) * (1 + MvPolynomial.X i), hnm_i i⟩ : (originIdeal r ℂ).primeCompl)
  have hrhs : laurToOriginLoc t ht Q =
      ∑ m ∈ Q.coeff.support, laurToOriginLoc t ht (AddMonoidAlgebra.single m (Q.coeff m)) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single Q, Finsupp.sum]
    rw [map_sum]
  rw [hrhs, Finset.mul_sum]
  dsimp only [homogLaurent]
  rw [elimZ_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [elimZ_monomial, MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq,
    AlgHom.commutes, MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_prod, Fin.prod_univ_succ]
  simp only [map_pow, dehomHom, MvPolynomial.aeval_X, Fin.cases_zero, Fin.cases_succ, one_pow,
    one_mul, elimZExp_succ, homogLaurExp_varX, homogLaurExp_varZ]
  rw [map_mul, map_prod, map_prod, ← Finset.prod_pow]
  have hterm : laurToOriginLoc t ht (AddMonoidAlgebra.single m (Q.coeff m)) =
      φ (MvPolynomial.C (Q.coeff m)) * ∏ i : Fin r, (((hunit i).unit ^ (m i) : R₀ˣ) : R₀) := by
    dsimp only [laurToOriginLoc]
    rw [AddMonoidAlgebra.lift_single]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Algebra.smul_def]
    congr 1
  rw [hterm, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi_le : (-m i).toNat ≤ D₀ := by
    have h1 : (m i).natAbs ≤ ∑ j : Fin r, (m j).natAbs :=
      Finset.single_le_sum (f := fun j => (m j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 := hQ m hm
    omega
  have hexp_int : ((D₀ : ℤ) + m i) = (((m i).toNat + (D₀ - (-m i).toNat) : ℕ) : ℤ) := by omega
  have hu_eq : ((hunit i).unit : R₀) = φ (MvPolynomial.C (t i) * (1 + MvPolynomial.X i)) :=
    (hunit i).unit_spec
  rw [map_pow]
  have h1 : (((hunit i).unit : R₀ˣ) : R₀) ^ ((m i).toNat + (D₀ - (-m i).toNat)) =
      (((hunit i).unit : R₀ˣ) : R₀) ^ D₀ * (((hunit i).unit ^ (m i) : R₀ˣ) : R₀) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← hexp_int, zpow_add, Units.val_mul,
      zpow_natCast, Units.val_pow_eq_pow_val]
  simpa only [hu_eq] using h1

lemma isolated_laur_implies_isolated_origin {r D₀ : ℕ} (t : Fin r → ℂ) (ht : ∀ i, t i ≠ 0)
    (Q : Fin r → LaurPoly r)
    (hQ : ∀ a, ∀ m ∈ (Q a).coeff.support, ∑ i : Fin r, (m i).natAbs ≤ D₀)
    (hisol : ∀ 𝔭 : Ideal (LaurPoly r), 𝔭.IsPrime → Ideal.span (Set.range Q) ≤ 𝔭 →
      𝔭 ≤ laurPointIdeal t ht → 𝔭 = laurPointIdeal t ht) :
    ∀ 𝔮 : Ideal (StdPoly r ℂ), 𝔮.IsPrime →
      Ideal.span (Set.range fun a : Fin r => dehomHom t (elimZ D₀ (homogLaurent D₀ (Q a)))) ≤ 𝔮 →
      𝔮 ≤ originIdeal r ℂ → 𝔮 = originIdeal r ℂ := by
  intro 𝔮 h𝔮_prime hspan_q hq_le
  let R₀ := Localization.AtPrime (originIdeal r ℂ)
  let φ : StdPoly r ℂ →+* R₀ := algebraMap (StdPoly r ℂ) R₀
  let ψ : LaurPoly r →+* R₀ := (laurToOriginLoc t ht).toRingHom
  have hdisj : Disjoint ((originIdeal r ℂ).primeCompl : Set (StdPoly r ℂ)) (𝔮 : Set (StdPoly r ℂ)) :=
    Set.disjoint_left.mpr fun x hx_pc hx_q => hx_pc (hq_le hx_q)
  have hmap_prime : (Ideal.map φ 𝔮).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (originIdeal r ℂ).primeCompl R₀ 𝔮 h𝔮_prime hdisj
  let 𝔭 : Ideal (LaurPoly r) := (Ideal.map φ 𝔮).comap ψ
  have h𝔭_prime : 𝔭.IsPrime := Ideal.comap_isPrime ψ (Ideal.map φ 𝔮)
  have hQ_le_p : Ideal.span (Set.range Q) ≤ 𝔭 := by
    rw [Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    change ψ (Q a) ∈ Ideal.map φ 𝔮
    have hmem_qa : φ (dehomHom t (elimZ D₀ (homogLaurent D₀ (Q a)))) ∈ Ideal.map φ 𝔮 :=
      Ideal.mem_map_of_mem φ (hspan_q (Ideal.subset_span (Set.mem_range_self a)))
    rw [algebraMap_dehomHom_elimZ_homogLaurent t ht (Q a) (hQ a)] at hmem_qa
    have hunit : IsUnit (φ ((∏ i : Fin r, MvPolynomial.C (t i) * (1 + MvPolynomial.X i)) ^ D₀)) := by
      have hnm : (∏ i : Fin r, MvPolynomial.C (t i) * (1 + MvPolynomial.X i)) ^ D₀ ∉ originIdeal r ℂ := by
        intro hmem
        rw [originIdeal_eq_ker_eval_zero, RingHom.mem_ker] at hmem
        simp only [map_pow, map_prod, map_mul, map_add, map_one, MvPolynomial.eval_C,
          MvPolynomial.eval_X, Pi.zero_apply, add_zero, mul_one] at hmem
        exact pow_ne_zero D₀ (Finset.prod_ne_zero_iff.mpr fun i _ => ht i) hmem
      exact IsLocalization.map_units R₀ (⟨_, hnm⟩ : (originIdeal r ℂ).primeCompl)
    obtain ⟨u, hu⟩ := hunit
    rw [← hu] at hmem_qa
    have hback := Ideal.mul_mem_left (Ideal.map φ 𝔮) ((u⁻¹ : R₀ˣ) : R₀) hmem_qa
    rwa [← mul_assoc, Units.inv_mul, one_mul] at hback
  have hp_le : 𝔭 ≤ laurPointIdeal t ht := by
    intro P hP
    have hmem_m : ψ P ∈ IsLocalRing.maximalIdeal R₀ := by
      have hle : Ideal.map φ 𝔮 ≤ IsLocalRing.maximalIdeal R₀ := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.map_mono hq_le
      exact hle hP
    have hnm_i : ∀ i : Fin r, MvPolynomial.C (t i) * (1 + MvPolynomial.X i) ∉ originIdeal r ℂ := fun i hmem => by
      rw [originIdeal_eq_ker_eval_zero, RingHom.mem_ker] at hmem
      simp [ht i] at hmem
    have hunit : ∀ i : Fin r, IsUnit (φ (MvPolynomial.C (t i) * (1 + MvPolynomial.X i))) := fun i =>
      IsLocalization.map_units R₀ (⟨MvPolynomial.C (t i) * (1 + MvPolynomial.X i), hnm_i i⟩ : (originIdeal r ℂ).primeCompl)
    have hdiff_m : ψ (P - AddMonoidAlgebra.single 0 (laurEval t ht P)) ∈ IsLocalRing.maximalIdeal R₀ := by
      have hgen : ∀ (S : Finset (Fin r → ℤ)),
          ψ (∑ m ∈ S, (AddMonoidAlgebra.single m (P.coeff m) -
            AddMonoidAlgebra.single 0 (P.coeff m * ∏ i : Fin r, (t i) ^ (m i)))) ∈
            IsLocalRing.maximalIdeal R₀ := by
        intro S
        rw [map_sum]
        refine Ideal.sum_mem _ fun m _ => ?_
        rw [map_sub]
        have h1 : ψ (AddMonoidAlgebra.single 0 (P.coeff m * ∏ i : Fin r, (t i) ^ (m i))) =
            φ (MvPolynomial.C (P.coeff m)) * ∏ i : Fin r, φ (MvPolynomial.C ((t i) ^ (m i))) := by
          change laurToOriginLoc t ht (AddMonoidAlgebra.single 0 _) = _
          dsimp only [laurToOriginLoc]
          rw [AddMonoidAlgebra.lift_single]
          simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Pi.zero_apply, zpow_zero,
            Units.val_one, Finset.prod_const_one, Algebra.smul_def, mul_one, ← map_prod, ← map_mul]
          exact (IsScalarTower.algebraMap_apply ℂ (StdPoly r ℂ) R₀ _).trans rfl
        have h2 : ψ (AddMonoidAlgebra.single m (P.coeff m)) =
            φ (MvPolynomial.C (P.coeff m)) * ∏ i : Fin r, (((hunit i).unit ^ (m i) : R₀ˣ) : R₀) := by
          change laurToOriginLoc t ht (AddMonoidAlgebra.single m (P.coeff m)) = _
          dsimp only [laurToOriginLoc]
          rw [AddMonoidAlgebra.lift_single]
          simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Algebra.smul_def]
          rfl
        rw [h1, h2, ← mul_sub]
        refine Ideal.mul_mem_left _ _ ?_
        have hfac : ∀ i : Fin r,
            (((hunit i).unit ^ (m i) : R₀ˣ) : R₀) - φ (MvPolynomial.C ((t i) ^ (m i))) ∈
              IsLocalRing.maximalIdeal R₀ := fun i => by
          let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀)
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
          have hbase : π (((hunit i).unit : R₀ˣ) : R₀) = π (φ (MvPolynomial.C (t i))) := by
            rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, (hunit i).unit_spec,
              ← map_sub, IsLocalization.AtPrime.to_map_mem_maximal_iff R₀ (originIdeal r ℂ),
              originIdeal_eq_ker_eval_zero, RingHom.mem_ker]
            simp
          have hti_unit : IsUnit (π (φ (MvPolynomial.C (t i)))) := by
            have : IsUnit (t i) := isUnit_iff_ne_zero.mpr (ht i)
            exact (this.map MvPolynomial.C).map (π.comp φ)
          have hval : π (φ (MvPolynomial.C ((t i) ^ (m i)))) =
              ((hti_unit.unit ^ (m i) : (R₀ ⧸ IsLocalRing.maximalIdeal R₀)ˣ) : _) := by
            have h_eq_u : Units.map (π.comp (φ.comp MvPolynomial.C)).toMonoidHom (isUnit_iff_ne_zero.mpr (ht i)).unit =
                hti_unit.unit := by
              ext; exact hti_unit.unit_spec.symm
            have h1' : (π.comp (φ.comp MvPolynomial.C)) ((t i) ^ (m i)) =
                ((Units.map (π.comp (φ.comp MvPolynomial.C)).toMonoidHom
                  ((isUnit_iff_ne_zero.mpr (ht i)).unit ^ (m i)) : _) : _) := by
              rw [Units.coe_map]
              change (π.comp (φ.comp MvPolynomial.C)) ((t i) ^ (m i)) =
                (π.comp (φ.comp MvPolynomial.C)) ((((isUnit_iff_ne_zero.mpr (ht i)).unit ^ (m i) : ℂˣ) : ℂ))
              congr 1
              rw [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec]
            rw [map_zpow, h_eq_u] at h1'
            exact h1'
          have hlhs : π (((hunit i).unit ^ (m i) : R₀ˣ) : R₀) =
              ((hti_unit.unit ^ (m i) : (R₀ ⧸ IsLocalRing.maximalIdeal R₀)ˣ) : _) := by
            have heq_u : Units.map π.toMonoidHom (hunit i).unit = hti_unit.unit := by
              ext; exact hbase.trans hti_unit.unit_spec.symm
            have h2' : π (((hunit i).unit ^ (m i) : R₀ˣ) : R₀) =
                ((Units.map π.toMonoidHom ((hunit i).unit ^ (m i)) : _) : _) := rfl
            rw [h2', map_zpow, heq_u]
          exact hlhs.trans hval.symm
        let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₀)
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_prod, map_prod, sub_eq_zero]
        refine Finset.prod_congr rfl fun i _ => ?_
        have := hfac i
        rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at this
      have hdecomp : P - AddMonoidAlgebra.single 0 (laurEval t ht P) =
          ∑ m ∈ P.coeff.support, (AddMonoidAlgebra.single m (P.coeff m) -
            AddMonoidAlgebra.single 0 (P.coeff m * ∏ i : Fin r, (t i) ^ (m i))) := by
        have hsingle_sum : ∑ m ∈ P.coeff.support,
            AddMonoidAlgebra.single (0 : Fin r → ℤ) (P.coeff m * ∏ i : Fin r, (t i) ^ (m i)) =
            AddMonoidAlgebra.single (0 : Fin r → ℤ) (∑ m ∈ P.coeff.support, P.coeff m * ∏ i : Fin r, (t i) ^ (m i)) := by
          simpa only [AddMonoidAlgebra.lsingle_apply] using
            (map_sum (AddMonoidAlgebra.lsingle (R := ℂ) (0 : Fin r → ℤ))
              (fun m => P.coeff m * ∏ i : Fin r, (t i) ^ (m i)) P.coeff.support).symm
        rw [Finset.sum_sub_distrib, hsingle_sum, ← laurEval_apply t ht P]
        congr 1
        exact (AddMonoidAlgebra.sum_coeff_single P).symm
      rw [hdecomp]
      exact hgen P.coeff.support
    have hconst_m : ψ (AddMonoidAlgebra.single 0 (laurEval t ht P)) ∈ IsLocalRing.maximalIdeal R₀ := by
      have := (IsLocalRing.maximalIdeal R₀).sub_mem hmem_m hdiff_m
      rwa [← map_sub, sub_sub_cancel] at this
    change laurEval t ht P = 0
    by_contra hne
    have hunit_c : IsUnit (ψ (AddMonoidAlgebra.single 0 (laurEval t ht P))) := by
      have hval : ψ (AddMonoidAlgebra.single 0 (laurEval t ht P)) = φ (MvPolynomial.C (laurEval t ht P)) := by
        change laurToOriginLoc t ht (AddMonoidAlgebra.single 0 _) = _
        dsimp only [laurToOriginLoc]
        rw [AddMonoidAlgebra.lift_single]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Pi.zero_apply, zpow_zero,
          Units.val_one, Finset.prod_const_one, Algebra.smul_def, mul_one]
        exact (IsScalarTower.algebraMap_apply ℂ (StdPoly r ℂ) R₀ _).trans rfl
      rw [hval]
      exact ((isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C).map φ
    exact (IsLocalRing.maximalIdeal.isMaximal R₀).ne_top (Ideal.eq_top_of_isUnit_mem _ hconst_m hunit_c)
  have hp_eq : 𝔭 = laurPointIdeal t ht := hisol 𝔭 h𝔭_prime hQ_le_p hp_le
  apply le_antisymm hq_le
  rw [originIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have hlin_in : AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ) -
      AddMonoidAlgebra.single 0 (t i) ∈ 𝔭 := by
    rw [hp_eq]
    change laurEval t ht (AddMonoidAlgebra.single (Pi.single i 1) 1 - AddMonoidAlgebra.single 0 (t i)) = 0
    rw [map_sub, laurEval_single, laurEval_single, one_mul]
    have hprod1 : (∏ j : Fin r, (t j) ^ (Pi.single (M := fun _ : Fin r => ℤ) i 1 j)) = t i := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [hprod1]
  have himg : ψ (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ) -
      AddMonoidAlgebra.single 0 (t i)) ∈ Ideal.map φ 𝔮 := hlin_in
  have hval_img : ψ (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ) -
      AddMonoidAlgebra.single 0 (t i)) = φ (MvPolynomial.C (t i) * MvPolynomial.X i) := by
    rw [map_sub]
    have h1 : ψ (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ)) =
        φ (MvPolynomial.C (t i) * (1 + MvPolynomial.X i)) := by
      change laurToOriginLoc t ht _ = _
      dsimp only [laurToOriginLoc]
      rw [AddMonoidAlgebra.lift_single]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, one_smul]
      rw [Finset.prod_eq_single i]
      · simp only [Pi.single_eq_same, zpow_one, IsUnit.unit_spec]
        rfl
      · intro j _ hji
        simp only [Pi.single_eq_of_ne hji, zpow_zero, Units.val_one]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 : ψ (AddMonoidAlgebra.single 0 (t i)) = φ (MvPolynomial.C (t i)) := by
      change laurToOriginLoc t ht _ = _
      dsimp only [laurToOriginLoc]
      rw [AddMonoidAlgebra.lift_single]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Pi.zero_apply, zpow_zero,
        Units.val_one, Finset.prod_const_one, Algebra.smul_def, mul_one]
      exact (IsScalarTower.algebraMap_apply ℂ (StdPoly r ℂ) R₀ _).trans rfl
    rw [h1, h2, ← map_sub]
    congr 1; ring
  rw [hval_img] at himg
  have hback : MvPolynomial.C (t i) * MvPolynomial.X i ∈ 𝔮 := by
    rw [IsLocalization.mem_map_algebraMap_iff (originIdeal r ℂ).primeCompl R₀] at himg
    rcases himg with ⟨⟨b, s⟩, hbs⟩
    have heq_loc : φ (s.val * (MvPolynomial.C (t i) * MvPolynomial.X i)) = φ b.val := by
      rw [map_mul, ← hbs, mul_comm]
    rw [IsLocalization.eq_iff_exists (originIdeal r ℂ).primeCompl R₀] at heq_loc
    rcases heq_loc with ⟨u, hu⟩
    have hprod_in : (u.val * s.val) * (MvPolynomial.C (t i) * MvPolynomial.X i) ∈ 𝔮 := by
      rw [mul_assoc, hu]; exact 𝔮.mul_mem_left u.val b.property
    rcases h𝔮_prime.mem_or_mem hprod_in with hus | hres
    · exfalso
      have hus_mem : u.val * s.val ∈ (originIdeal r ℂ).primeCompl :=
        Submonoid.mul_mem _ u.property s.property
      exact hus_mem (hq_le hus)
    · exact hres
  rcases h𝔮_prime.mem_or_mem hback with hC | hX
  · exfalso
    have h0 : MvPolynomial.eval (0 : Fin r → ℂ) (MvPolynomial.C (t i)) = 0 := by
      have := hq_le hC
      rwa [originIdeal_eq_ker_eval_zero, RingHom.mem_ker] at this
    simp [ht i] at h0
  · exact hX

/-- 절단 지수 다항식 `laurExpJetPoly t N Q : StdPoly r ℂ`:
`torusTaylorHom t N (homogLaurent D₀ Q)`의 정확한 다항식 리프트! -/
noncomputable def laurExpJetPoly {r : ℕ} (t : Fin r → ℂ) (N : ℕ) (Q : LaurPoly r) : StdPoly r ℂ :=
  ∑ m ∈ Q.coeff.support,
    (Q.coeff m * ∏ i : Fin r, (t i) ^ (m i)) •
      jetTruncExp (K := ℂ) N (∑ i : Fin r, (m i : ℂ) • (MvPolynomial.X i : StdPoly r ℂ))

/-- 다항 정리 전개: `(∑ j, c j • X j)^k`의 `X^α` 계수는 `α.degree = k`일 때
`k! * (∏ j, (α j)!⁻¹ * c j ^ α j)`이고, 아니면 `0`이다! -/
lemma coeff_linear_sum_pow {r : ℕ} (c : Fin r → ℂ) (k : ℕ) (α : Fin r →₀ ℕ) :
    ((∑ j : Fin r, (c j) • (MvPolynomial.X j : StdPoly r ℂ)) ^ k).coeff α =
      if α.degree = k then (k.factorial : ℂ) * ∏ j : Fin r, ((α j).factorial : ℂ)⁻¹ * (c j) ^ (α j)
      else 0 := by
  induction k generalizing α with
  | zero =>
    rw [pow_zero, MvPolynomial.coeff_one]
    by_cases hα : α = 0
    · subst hα
      have hd : (0 : Fin r →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
      simp [hd]
    · have hne : α.degree ≠ 0 := by
        intro h0
        apply hα; ext j
        have hle : α j ≤ α.degree := by
          change α j ≤ α.sum (fun _ n => n)
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      simp [Ne.symm hα, hne]
  | succ k' ih =>
    rw [pow_succ, Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ j : Fin r,
        (((∑ i : Fin r, c i • (MvPolynomial.X i : StdPoly r ℂ)) ^ k') * (c j • MvPolynomial.X j)).coeff α =
        if 1 ≤ α j then
          c j * ((∑ i : Fin r, c i • (MvPolynomial.X i : StdPoly r ℂ)) ^ k').coeff (α - Finsupp.single j 1)
        else 0 := fun j => by
      rw [mul_smul_comm, MvPolynomial.coeff_smul, smul_eq_mul]
      rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial']
      by_cases h1 : 1 ≤ α j
      · have hle : Finsupp.single j 1 ≤ α := fun i => by
          by_cases hij : j = i
          · subst hij; simpa using h1
          · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
        rw [if_pos hle, if_pos h1, mul_one]
      · have hle : ¬ Finsupp.single j 1 ≤ α := fun h => h1 (by have := h j; simpa using this)
        rw [if_neg hle, if_neg h1, mul_zero]
    simp_rw [hterm]
    by_cases hdeg : α.degree = k' + 1
    · rw [if_pos hdeg]
      have hterm2 : ∀ j : Fin r,
          (if 1 ≤ α j then
            c j * ((∑ i : Fin r, c i • (MvPolynomial.X i : StdPoly r ℂ)) ^ k').coeff (α - Finsupp.single j 1)
          else 0) =
          ((α j : ℂ) * (k'.factorial : ℂ)) * ∏ i : Fin r, ((α i).factorial : ℂ)⁻¹ * (c i) ^ (α i) := fun j => by
        by_cases hj : 1 ≤ α j
        · rw [if_pos hj, ih (α - Finsupp.single j 1)]
          have hsub_deg : (α - Finsupp.single j 1).degree = k' := by
            have hadd : (α - Finsupp.single j 1) + Finsupp.single j 1 = α := by
              ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hij : j = i
              · subst hij; simp; omega
              · simp [hij]
            have h1 : (α - Finsupp.single j 1).degree + (Finsupp.single j 1).degree = α.degree := by
              rw [← map_add, hadd]
            have h2 : (Finsupp.single j 1).degree = 1 := by
              change (Finsupp.single j 1).sum (fun _ n => n) = 1
              rw [Finsupp.sum_single_index rfl]
            omega
          rw [if_pos hsub_deg]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          let β : Fin r →₀ ℕ := α - Finsupp.single j 1
          have herase : ∏ i ∈ Finset.univ.erase j, ((β i).factorial : ℂ)⁻¹ * c i ^ (β i) =
              ∏ i ∈ Finset.univ.erase j, ((α i).factorial : ℂ)⁻¹ * c i ^ α i :=
            Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [β, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne]
          change c j * (k'.factorial * (((β j).factorial : ℂ)⁻¹ * c j ^ β j *
              ∏ i ∈ Finset.univ.erase j, ((β i).factorial : ℂ)⁻¹ * c i ^ β i)) = _
          rw [herase]
          have hsub_j : β j = α j - 1 := by simp [β]
          rw [hsub_j]
          have hfac : ((α j).factorial : ℂ) = (α j : ℂ) * ((α j - 1).factorial : ℂ) := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : α j ≠ 0) with ⟨m, hm⟩
            rw [hm, Nat.succ_sub_one, Nat.factorial_succ]; push_cast; ring
          have hpow : c j ^ α j = c j * c j ^ (α j - 1) := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : α j ≠ 0) with ⟨m, hm⟩
            rw [hm, Nat.succ_sub_one, pow_succ']
          have hne_a : (α j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hne_f : ((α j - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [hfac, hpow]
          field_simp [hne_a, hne_f]
        · rw [if_neg hj]
          have hj0 : α j = 0 := by omega
          simp [hj0]
      simp_rw [hterm2]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hsum_α : (∑ j : Fin r, (α j : ℂ)) = (k' + 1 : ℂ) := by
        have hnat : ∑ j : Fin r, α j = k' + 1 := by
          change (α.sum fun _ n => n) = k' + 1 at hdeg
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
        exact_mod_cast hnat
      rw [hsum_α, Nat.factorial_succ]
      push_cast; ring
    · rw [if_neg hdeg]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : 1 ≤ α j
      · rw [if_pos hj, ih (α - Finsupp.single j 1)]
        have hsub_ne : (α - Finsupp.single j 1).degree ≠ k' := by
          intro heq
          apply hdeg
          have hadd : (α - Finsupp.single j 1) + Finsupp.single j 1 = α := by
            ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hij : j = i
            · subst hij; simp; omega
            · simp [hij]
          have h1 : (α - Finsupp.single j 1).degree + (Finsupp.single j 1).degree = α.degree := by
            rw [← map_add, hadd]
          have h2 : (Finsupp.single j 1).degree = 1 := by
            change (Finsupp.single j 1).sum (fun _ n => n) = 1
            rw [Finsupp.sum_single_index rfl]
          omega
        rw [if_neg hsub_ne, mul_zero]
      · rw [if_neg hj]

lemma jetMk_laurExpJetPoly {r D₀ N : ℕ} (hN : 1 ≤ N) (t : Fin r → ℂ) (ht : ∀ i, t i ≠ 0)
    (Q : LaurPoly r) (hQ : ∀ m ∈ Q.coeff.support, ∑ i : Fin r, (m i).natAbs ≤ D₀) :
    jetMk r ℂ N (laurExpJetPoly t N Q) = torusTaylorHom t N (homogLaurent D₀ Q) := by
  dsimp only [laurExpJetPoly, homogLaurent]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    ← Equiv.prod_comp (torusVarEquiv r).symm]
  simp only [Fintype.prod_option, Fintype.prod_sum_type]
  change (Q.coeff m * ∏ i : Fin r, t i ^ m i) •
      jetMk r ℂ N (jetTruncExp (K := ℂ) N (∑ i : Fin r, (m i : ℂ) • (MvPolynomial.X i : StdPoly r ℂ))) =
    (Q.coeff m) • (torusTaylorHom t N (MvPolynomial.X (varY0 r) ^ homogLaurExp D₀ m (varY0 r)) *
      ((∏ i : Fin r, torusTaylorHom t N (MvPolynomial.X (varX r i) ^ homogLaurExp D₀ m (varX r i))) *
       (∏ i : Fin r, torusTaylorHom t N (MvPolynomial.X (varZ r i) ^ homogLaurExp D₀ m (varZ r i)))))
  simp only [map_pow, torusTaylorHom_varY0, torusTaylorHom_varX, torusTaylorHom_varZ, one_pow,
    one_mul, homogLaurExp_varX, homogLaurExp_varZ]
  -- Helper: `(jetTruncExp N u)^k = jetTruncExp N ((k : ℂ) • u)` for nilpotent `u` of order `N`!
  have hnil_all : ∀ (u v : JetRing r ℂ N),
      (∀ s, s ∈ (originIdeal r ℂ) → True) →
      (∃ p : StdPoly r ℂ, p ∈ originIdeal r ℂ ∧ jetMk r ℂ N p = u) →
      (∃ q : StdPoly r ℂ, q ∈ originIdeal r ℂ ∧ jetMk r ℂ N q = v) →
      jetTruncExp (K := ℂ) N u * jetTruncExp (K := ℂ) N v = jetTruncExp (K := ℂ) N (u + v) := by
    rintro u v _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    refine jetTruncExp_mul_of_nil fun a b hab => ?_
    rw [← map_pow, ← map_pow, ← map_mul, jetMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    have hpow : p ^ a * q ^ b ∈ (originIdeal r ℂ) ^ (a + b) := by
      rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hp a) (Ideal.pow_mem_pow hq b)
    exact Ideal.pow_le_pow_right hab hpow
  have hpow_exp : ∀ (u : JetRing r ℂ N), (∃ p ∈ originIdeal r ℂ, jetMk r ℂ N p = u) →
      ∀ k : ℕ, (jetTruncExp (K := ℂ) N u) ^ k = jetTruncExp (K := ℂ) N ((k : ℂ) • u) := by
    rintro u ⟨p, hp, rfl⟩ k
    induction k with
    | zero => rw [pow_zero, Nat.cast_zero, zero_smul, jetTruncExp_zero hN]
    | succ k' ih =>
      rw [pow_succ, ih, hnil_all _ _ (fun _ _ => trivial)
        ⟨(k' : ℂ) • p, by rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hp, map_smul _ _ _⟩
        ⟨p, hp, rfl⟩]
      congr 1; push_cast; rw [add_smul, one_smul]
  have hterm_i : ∀ i : Fin r,
      ((t i • jetTruncExp (K := ℂ) N (jetMk r ℂ N (MvPolynomial.X i))) ^ (m i).toNat) *
      (((t i)⁻¹ • jetTruncExp (K := ℂ) N (-(jetMk r ℂ N (MvPolynomial.X i)))) ^ (-m i).toNat) =
      (t i ^ m i) • jetTruncExp (K := ℂ) N ((m i : ℂ) • jetMk r ℂ N (MvPolynomial.X i)) := fun i => by
    rw [smul_pow, smul_pow, smul_mul_smul_comm]
    have hti : (t i) ^ (m i).toNat * ((t i)⁻¹) ^ (-m i).toNat = (t i) ^ (m i) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (ht i)]
      congr 1; omega
    rw [hti]
    congr 1
    have hXi_mem : (MvPolynomial.X i : StdPoly r ℂ) ∈ originIdeal r ℂ :=
      Ideal.subset_span (Set.mem_range_self i)
    rw [hpow_exp _ ⟨MvPolynomial.X i, hXi_mem, rfl⟩,
      hpow_exp _ ⟨-MvPolynomial.X i, (originIdeal r ℂ).neg_mem hXi_mem, map_neg _ _⟩,
      hnil_all _ _ (fun _ _ => trivial)
        ⟨((m i).toNat : ℂ) • MvPolynomial.X i,
          by rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hXi_mem, map_smul _ _ _⟩
        ⟨((-m i).toNat : ℂ) • (-MvPolynomial.X i),
          by rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ ((originIdeal r ℂ).neg_mem hXi_mem),
          by rw [map_smul, map_neg]⟩]
    congr 1
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    have hint : ((m i).toNat : ℤ) - ((-m i).toNat : ℤ) = m i := by omega
    exact_mod_cast hint
  rw [← Finset.prod_mul_distrib]
  simp_rw [hterm_i]
  -- Pull scalars out of product and combine `∏ jetTruncExp` into `jetTruncExp (∑ ...)`!
  have hprod_comb : ∀ (S : Finset (Fin r)),
      (∏ i ∈ S, (t i ^ m i) • jetTruncExp (K := ℂ) N ((m i : ℂ) • jetMk r ℂ N (MvPolynomial.X i))) =
      (∏ i ∈ S, t i ^ m i) • jetTruncExp (K := ℂ) N (∑ i ∈ S, (m i : ℂ) • jetMk r ℂ N (MvPolynomial.X i)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp [jetTruncExp_zero hN]
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih, smul_mul_smul_comm]
      congr 1
      have ha_m : (MvPolynomial.X a : StdPoly r ℂ) ∈ originIdeal r ℂ :=
        Ideal.subset_span (Set.mem_range_self a)
      have hT_m : (∑ i ∈ T, (m i : ℂ) • (MvPolynomial.X i : StdPoly r ℂ)) ∈ originIdeal r ℂ :=
        Ideal.sum_mem _ fun i _ => by
          rw [MvPolynomial.smul_eq_C_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
      exact hnil_all _ _ (fun _ _ => trivial)
        ⟨(m a : ℂ) • MvPolynomial.X a,
          by rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ ha_m, map_smul _ _ _⟩
        ⟨∑ i ∈ T, (m i : ℂ) • MvPolynomial.X i, hT_m, by rw [map_sum]; simp_rw [map_smul]⟩
  rw [hprod_comb Finset.univ, smul_smul]
  congr 1
  dsimp only [jetTruncExp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_pow, map_sum]
  simp_rw [map_smul]

/-- `linearCoordEquiv A hA (laurExpJetPoly t N Q)`의 `X^α` 계수 = `(∏ (α j)!⁻¹) * laurEval t (laurIterDeriv A α Q)` (`α.degree < N`)! -/
lemma coeff_linearCoordEquiv_laurExpJetPoly {r N : ℕ} (t : Fin r → ℂ) (ht : ∀ i, t i ≠ 0)
    (A : Matrix (Fin r) (Fin r) ℂ) (hA : IsUnit A.det) (Q : LaurPoly r) (α : Fin r →₀ ℕ) :
    ((linearCoordEquiv A hA) (laurExpJetPoly t N Q)).coeff α =
      if α.degree < N then
        (∏ j : Fin r, ((α j).factorial : ℂ)⁻¹) * laurEval t ht (laurIterDeriv A α Q)
      else 0 := by
  dsimp only [laurExpJetPoly]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ m ∈ Q.coeff.support,
      ((linearCoordEquiv A hA) ((Q.coeff m * ∏ i : Fin r, t i ^ m i) •
        jetTruncExp (K := ℂ) N (∑ i : Fin r, (m i : ℂ) • (MvPolynomial.X i : StdPoly r ℂ)))).coeff α =
      if α.degree < N then
        (∏ j : Fin r, ((α j).factorial : ℂ)⁻¹) *
          ((Q.coeff m * ∏ i : Fin r, t i ^ m i) * ∏ j : Fin r, (∑ i : Fin r, (m i : ℂ) * A i j) ^ (α j))
      else 0 := fun m _ => by
    rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
    dsimp only [jetTruncExp]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hlin : (linearCoordEquiv A hA) (∑ i : Fin r, (m i : ℂ) • (MvPolynomial.X i : StdPoly r ℂ)) =
        ∑ j : Fin r, (∑ i : Fin r, (m i : ℂ) * A i j) • (MvPolynomial.X j : StdPoly r ℂ) := by
      rw [map_sum]
      have hX : ∀ i : Fin r, (linearCoordEquiv A hA) (MvPolynomial.X i) =
          ∑ j : Fin r, MvPolynomial.C (A i j) * MvPolynomial.X j := fun i => by
        simp [linearCoordEquiv]
      simp_rw [map_smul, hX, Finset.smul_sum, ← MvPolynomial.smul_eq_C_mul, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_smul]
    have hterm_k : ∀ k ∈ Finset.range N,
        ((linearCoordEquiv A hA) (((k.factorial : ℂ)⁻¹) •
          (∑ i : Fin r, (m i : ℂ) • (MvPolynomial.X i : StdPoly r ℂ)) ^ k)).coeff α =
        if α.degree = k then
          ∏ j : Fin r, ((α j).factorial : ℂ)⁻¹ * (∑ i : Fin r, (m i : ℂ) * A i j) ^ (α j)
        else 0 := fun k _ => by
      rw [map_smul, map_pow, hlin, MvPolynomial.coeff_smul, smul_eq_mul, coeff_linear_sum_pow]
      split_ifs
      · have hne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hterm_k]
    by_cases hlt : α.degree < N
    · rw [if_pos hlt, Finset.sum_eq_single α.degree]
      · rw [if_pos rfl, Finset.prod_mul_distrib]; ring
      · intro k _ hne; rw [if_neg (Ne.symm hne)]
      · intro hnm; exact absurd (Finset.mem_range.mpr hlt) hnm
    · rw [if_neg hlt]
      have h0 : ∑ k ∈ Finset.range N, (if α.degree = k then
          ∏ j : Fin r, ((α j).factorial : ℂ)⁻¹ * (∑ i : Fin r, (m i : ℂ) * A i j) ^ (α j) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk' : k < N := Finset.mem_range.mp hk
          rw [if_neg (by omega)]
      rw [h0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  split_ifs
  · rw [← Finset.mul_sum, laurEval_laurIterDeriv]
  · simp

/-- **핵심 정리 39C1.3 (가중 차수 로랑 다항식 영차원 Bézout 정리 — `weighted_zero_dim_bezout_laurent`)**:
`r ≥ 1`, `M ≥ 1`, 양의 정수 가중치 `w : Fin r → ℕ` (`∀ i, 1 ≤ w i`),
`L`개의 서로 다른 토러스 점 `pts : Fin L → (Fin r → ℂ)` (`∀ β i, pts β i ≠ 0`),
`r`개의 로랑 다항식 `P : Fin r → LaurPoly r`이 다음을 만족할 때:
1. (가중 $L^1$-차수) 모든 `a`와 `m ∈ (P a).support`에 대해 `∑ i, w i * |m i| ≤ D₀`.
2. (고립영점) 각 `pts β`는 `P 0, ..., P (r-1)`의 고립영점.
3. (오일러 미분 소멸 차수 `M`) 각 `β`마다 가역행렬 `A_β ∈ GL_r(ℂ)`가 존재하여,
   `α.degree < M`인 모든 `α` (`isFull = false`이면 `α (r-1) = 0`)에 대해
   `laurEval (pts β) (laurIterDeriv A_β α (P a)) = 0`.
그러면:
$$\left(L \cdot \prod_{i=0}^{r-1} w_i\right) \cdot M^t \le 2^r \cdot D_0^r \qquad (t = r\text{ if isFull else }r - 1)!$$ -/
theorem weighted_zero_dim_bezout_laurent {r L D₀ M : ℕ} (hr : 0 < r) (hM : 1 ≤ M)
    (isFull : Bool)
    (w : Fin r → ℕ) (hw : ∀ i, 1 ≤ w i)
    (pts : Fin L → (Fin r → ℂ)) (hinj : Function.Injective pts)
    (hnz : ∀ β i, pts β i ≠ 0)
    (P : Fin r → LaurPoly r)
    (hdeg : ∀ a : Fin r, ∀ m ∈ (P a).coeff.support, ∑ i : Fin r, w i * (m i).natAbs ≤ D₀)
    (hvan0 : ∀ β a, laurEval (pts β) (hnz β) (P a) = 0)
    (hisol : ∀ β : Fin L, ∀ 𝔭 : Ideal (LaurPoly r),
      𝔭.IsPrime → Ideal.span (Set.range P) ≤ 𝔭 →
      𝔭 ≤ laurPointIdeal (pts β) (hnz β) → 𝔭 = laurPointIdeal (pts β) (hnz β))
    (hderiv : ∀ β : Fin L, ∃ (A : Matrix (Fin r) (Fin r) ℂ), IsUnit A.det ∧
      ∀ a : Fin r, ∀ α : Fin r →₀ ℕ, α.degree < M →
        (isFull = true ∨ α ⟨r - 1, by omega⟩ = 0) →
        laurEval (pts β) (hnz β) (laurIterDeriv A α (P a)) = 0) :
    let t := if isFull then r else r - 1
    (L * ∏ i : Fin r, w i) * M ^ t ≤ 2 ^ r * D₀ ^ r := by
  classical
  -- Step 1: Collect all `L * ∏ w_i` preimage points `t ∈ (ℂ×)^r` with `t_i^{w_i} = pts β i`!
  let W : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal fun i => (w i : ℤ)
  have hW_det : W.det = ∏ i : Fin r, (w i : ℤ) := by
    dsimp only [W]; exact Matrix.det_diagonal
  have hW_det_ne : W.det ≠ 0 := by
    rw [hW_det]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Int.natCast_ne_zero.mpr (by have := hw i; omega)
  have hW_abs : W.det.natAbs = ∏ i : Fin r, w i := by
    rw [hW_det]
    have hprod_cast : (∏ i : Fin r, (w i : ℤ)) = ((∏ i : Fin r, w i : ℕ) : ℤ) := by push_cast; rfl
    rw [hprod_cast, Int.natAbs_natCast]
  have hfiber : ∀ β : Fin L, ∃ F : Finset (Fin r → ℂ),
      F.card = ∏ i : Fin r, w i ∧
      ∀ x ∈ F, (∀ i, x i ≠ 0) ∧ ∀ i, (x i) ^ (w i) = pts β i := fun β => by
    obtain ⟨F, hcard, hmem⟩ := card_torus_isogeny_fiber_eq_natAbs_det W hW_det_ne (pts β) (hnz β)
    refine ⟨F, hcard.trans hW_abs, fun x hx => ?_⟩
    obtain ⟨hx_nz, hx_eq⟩ := hmem x hx
    refine ⟨hx_nz, fun i => ?_⟩
    have hi := hx_eq i
    rw [Finset.prod_eq_single i] at hi
    · simpa [W, Matrix.diagonal_apply_eq, zpow_natCast] using hi
    · intro j _ hji; simp [W, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  choose fib hfib_card hfib_prop using hfiber
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin L)) : Set (Fin L)) fib := by
    intro β₁ _ β₂ _ hne
    change Disjoint (fib β₁) (fib β₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    apply hne
    apply hinj
    funext i
    rw [← (hfib_prop β₁ x hx1).2 i, (hfib_prop β₂ x hx2).2 i]
  let AllPts : Finset (Fin r → ℂ) := Finset.univ.biUnion fib
  have hAll_card : AllPts.card = L * ∏ i : Fin r, w i := by
    rw [Finset.card_biUnion (fun β₁ h1 β₂ h2 hne =>
      hdisj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hne)]
    simp [hfib_card]
  -- Enumerate `AllPts` as `pts' : Fin AllPts.card → (Fin r → ℂ)`!
  let eAll : Fin AllPts.card ≃ AllPts := (Fintype.equivFinOfCardEq (Fintype.card_coe AllPts)).symm
  let pts' : Fin AllPts.card → (Fin r → ℂ) := fun γ => (eAll γ).val
  have hpts'_inj : Function.Injective pts' := fun γ₁ γ₂ h =>
    eAll.injective (Subtype.ext h)
  have hpts'_parent : ∀ γ : Fin AllPts.card, ∃ β : Fin L, pts' γ ∈ fib β := fun γ => by
    have hmem : pts' γ ∈ AllPts := (eAll γ).property
    rcases Finset.mem_biUnion.mp hmem with ⟨β, _, hβ⟩
    exact ⟨β, hβ⟩
  have hpts'_nz : ∀ γ i, pts' γ i ≠ 0 := fun γ i => by
    obtain ⟨β, hβ⟩ := hpts'_parent γ
    exact (hfib_prop β (pts' γ) hβ).1 i
  -- Step 2: Pull back polynomials `Q a := laurPowerSubst w (P a)` and homogenize `Ph a := homogLaurent D₀ (Q a)`!
  let Q (a : Fin r) : LaurPoly r := laurPowerSubst w (P a)
  have hQ_l1 : ∀ a, ∀ m ∈ (Q a).coeff.support, ∑ i : Fin r, (m i).natAbs ≤ D₀ := fun a =>
    laurPowerSubst_support_l1_le w (P a) (hdeg a)
  let Ph (a : Fin r) : StdPoly (2 * r + 1) ℂ := homogLaurent D₀ (Q a)
  have hPh_hom : ∀ a, (Ph a).IsHomogeneous D₀ := fun a => homogLaurent_isHomogeneous (hQ_l1 a)
  -- Step 3: Verify isolatedness of every `pts' γ` for `Q` via integral incomparability!
  have hisol_Q : ∀ γ : Fin AllPts.card, ∀ 𝔭 : Ideal (LaurPoly r),
      𝔭.IsPrime → Ideal.span (Set.range Q) ≤ 𝔭 →
      𝔭 ≤ laurPointIdeal (pts' γ) (hpts'_nz γ) → 𝔭 = laurPointIdeal (pts' γ) (hpts'_nz γ) := by
    intro γ 𝔭 h𝔭_prime hQ_le h𝔭_le
    obtain ⟨β, hβ⟩ := hpts'_parent γ
    let f := (laurPowerSubst w).toRingHom
    have hcomap_pt : (laurPointIdeal (pts' γ) (hpts'_nz γ)).comap f = laurPointIdeal (pts β) (hnz β) := by
      ext R
      change laurEval (pts' γ) (hpts'_nz γ) (laurPowerSubst w R) = 0 ↔ laurEval (pts β) (hnz β) R = 0
      rw [laurEval_laurPowerSubst]
      have hfun : (fun i => (pts' γ i) ^ (w i)) = pts β := funext (hfib_prop β (pts' γ) hβ).2
      simp only [hfun]
    have hP_le : Ideal.span (Set.range P) ≤ 𝔭.comap f := by
      rw [Ideal.span_le]; rintro _ ⟨a, rfl⟩
      exact hQ_le (Ideal.subset_span (Set.mem_range_self a))
    have hcomap_le : 𝔭.comap f ≤ laurPointIdeal (pts β) (hnz β) :=
      hcomap_pt ▸ Ideal.comap_mono h𝔭_le
    have hcomap_eq : 𝔭.comap f = laurPointIdeal (pts β) (hnz β) :=
      hisol β (𝔭.comap f) (Ideal.comap_isPrime f 𝔭) hP_le hcomap_le
    have h𝔭_max : 𝔭.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap f (laurPowerSubst_isIntegral w hw) 𝔭
        (hcomap_eq.symm ▸ laurPointIdeal_isMaximal (pts β) (hnz β))
    exact h𝔭_max.eq_of_le (laurPointIdeal_isMaximal _ _).ne_top h𝔭_le
  -- Step 4: Verify `hvan0` and `hisol` for `zero_dim_bezout_torus_of_isolated_zeros`!
  have hvan0_orig : ∀ γ a,
      dehomHom (pts' γ) (elimZ D₀ (MvPolynomial.X (varY0 r) ^ (D₀ - D₀) * Ph a)) ∈ originIdeal r ℂ := by
    intro γ a
    rw [Nat.sub_self, pow_zero, one_mul, originIdeal_eq_ker_eval_zero, RingHom.mem_ker]
    obtain ⟨β, hβ⟩ := hpts'_parent γ
    have hQa_zero : laurEval (pts' γ) (hpts'_nz γ) (Q a) = 0 := by
      dsimp only [Q]
      rw [laurEval_laurPowerSubst]
      have hfun : (fun i => (pts' γ i) ^ (w i)) = pts β := funext (hfib_prop β (pts' γ) hβ).2
      simp only [hfun]
      exact hvan0 β a
    dsimp only [Ph, homogLaurent]
    rw [elimZ_sum, map_sum, map_sum]
    have hterm : ∀ m ∈ (Q a).coeff.support,
        MvPolynomial.eval (0 : Fin r → ℂ) (dehomHom (pts' γ) (elimZ D₀ (MvPolynomial.monomial (homogLaurExp D₀ m) ((Q a).coeff m)))) =
        (∏ i : Fin r, (pts' γ i) ^ D₀) * ((Q a).coeff m * ∏ i : Fin r, (pts' γ i) ^ (m i)) := fun m hm => by
      rw [elimZ_monomial, MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq,
        AlgHom.commutes, MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_prod, Fin.prod_univ_succ]
      simp only [map_mul, map_pow, map_prod, dehomHom, MvPolynomial.aeval_X, Fin.cases_zero,
        Fin.cases_succ, one_pow, one_mul, MvPolynomial.eval_C, map_add, map_one, MvPolynomial.eval_X,
        Pi.zero_apply, add_zero, mul_one, elimZExp_succ, homogLaurExp_varX, homogLaurExp_varZ]
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hmi_le : (-m i).toNat ≤ D₀ := by
        have h1 : (m i).natAbs ≤ ∑ j : Fin r, (m j).natAbs :=
          Finset.single_le_sum (f := fun j : Fin r => (m j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h2 := hQ_l1 a m hm
        omega
      have hexp : ((m i).toNat + (D₀ - (-m i).toNat) : ℕ) = (D₀ : ℤ) + m i := by omega
      rw [← zpow_natCast, hexp, zpow_add₀ (hpts'_nz γ i), zpow_natCast]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← laurEval_apply (pts' γ) (hpts'_nz γ) (Q a),
      hQa_zero, mul_zero]
  have hisol_orig : ∀ γ : Fin AllPts.card, ∀ 𝔮 : Ideal (StdPoly r ℂ),
      𝔮.IsPrime →
      Ideal.span (Set.range fun a : Fin r =>
        dehomHom (pts' γ) (elimZ D₀ (MvPolynomial.X (varY0 r) ^ (D₀ - D₀) * Ph a))) ≤ 𝔮 →
      𝔮 ≤ originIdeal r ℂ → 𝔮 = originIdeal r ℂ := by
    intro γ 𝔮 h𝔮 hspan hle
    have hspan' : Ideal.span (Set.range fun a : Fin r => dehomHom (pts' γ) (elimZ D₀ (homogLaurent D₀ (Q a)))) ≤ 𝔮 := by
      simpa [Ph] using hspan
    exact isolated_laur_implies_isolated_origin (pts' γ) (hpts'_nz γ) Q hQ_l1 (hisol_Q γ) 𝔮 h𝔮 hspan' hle
  -- Step 5: Verify `hvan` for `Ph` at every `pts' γ` using `laurExpJetPoly` + scaled matrix `A'`!
  have hvan_Ph : ∀ k : ℕ, 1 ≤ k → ∀ γ : Fin AllPts.card,
      ∃ (A' : Matrix (Fin r) (Fin r) ℂ) (hA' : IsUnit A'.det),
      ∀ a : Fin r, ∃ p : StdPoly r ℂ,
        jetMk r ℂ (k * M) p = torusTaylorHom (pts' γ) (k * M) (Ph a) ∧
        if isFull then p ∈ (originIdeal r ℂ) ^ M
        else (linearCoordEquiv A' hA') p ∈ weightedIdeal r hr ℂ M := by
    intro k hk γ
    obtain ⟨β, hβ⟩ := hpts'_parent γ
    obtain ⟨A, hA, hA_deriv⟩ := hderiv β
    let Dinv : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => ((w i : ℂ))⁻¹
    let A' : Matrix (Fin r) (Fin r) ℂ := Dinv * A
    have hA'_apply : ∀ i j : Fin r, A' i j = (w i : ℂ)⁻¹ * A i j := fun i j => by
      simp [A', Dinv, Matrix.diagonal_mul]
    have hA'_det : IsUnit A'.det := by
      rw [Matrix.det_mul, Matrix.det_diagonal]
      refine IsUnit.mul ?_ hA
      rw [isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ =>
        inv_ne_zero (Nat.cast_ne_zero.mpr (by have := hw i; omega))
    -- Show `laurEval (pts' γ) (laurIterDeriv A' α (Q a)) = laurEval (pts β) (laurIterDeriv A α (P a))`!
    have hderiv_pull : ∀ (a : Fin r) (α : Fin r →₀ ℕ),
        laurEval (pts' γ) (hpts'_nz γ) (laurIterDeriv A' α (Q a)) =
        laurEval (pts β) (hnz β) (laurIterDeriv A α (P a)) := fun a α => by
      -- Prove `laurIterDeriv A' α (laurPowerSubst w R) = laurPowerSubst w (laurIterDeriv A α R)` for any `R`!
      have hcomm : ∀ R : LaurPoly r,
          laurIterDeriv A' α (laurPowerSubst w R) = laurPowerSubst w (laurIterDeriv A α R) := by
        intro R
        have hlin_D : ∀ (B : Matrix (Fin r) (Fin r) ℂ) (S : Finset (Fin r → ℤ)) (f : (Fin r → ℤ) → ℂ),
            laurIterDeriv B α (∑ m ∈ S, AddMonoidAlgebra.single m (f m)) =
            ∑ m ∈ S, AddMonoidAlgebra.single m (f m * ∏ j : Fin r, (∑ i : Fin r, (m i : ℂ) * B i j) ^ (α j)) := by
          intro B S f
          apply AddMonoidAlgebra.coeff_inj.mp
          ext m'
          have hcoeff_sum : ∀ (T : Finset (Fin r → ℤ)) (g : (Fin r → ℤ) → LaurPoly r),
              (∑ x ∈ T, g x).coeff m' = ∑ x ∈ T, (g x).coeff m' := by
            intro T g
            induction T using Finset.induction_on with
            | empty => simp
            | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
          let c : (Fin r → ℤ) → ℂ := fun m => ∏ j : Fin r, (∑ i : Fin r, (m i : ℂ) * B i j) ^ α j
          change (∑ m ∈ (∑ m ∈ S, AddMonoidAlgebra.single m (f m)).coeff.support,
              AddMonoidAlgebra.single m ((∑ m ∈ S, AddMonoidAlgebra.single m (f m)).coeff m * c m)).coeff m' =
            (∑ m ∈ S, AddMonoidAlgebra.single m (f m * c m)).coeff m'
          refine Eq.trans (hcoeff_sum _ _) (Eq.trans ?_ (hcoeff_sum _ _).symm)
          simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          have hL : ∑ m ∈ (∑ m ∈ S, AddMonoidAlgebra.single m (f m)).coeff.support,
              (if m = m' then (∑ m ∈ S, AddMonoidAlgebra.single m (f m)).coeff m * c m else 0) =
              (∑ m ∈ S, AddMonoidAlgebra.single m (f m)).coeff m' * c m' := by
            by_cases hm' : m' ∈ (∑ m ∈ S, AddMonoidAlgebra.single m (f m)).coeff.support
            · rw [Finset.sum_eq_single m' (fun m _ hne => if_neg hne) (fun h => absurd hm' h), if_pos rfl]
            · rw [Finsupp.notMem_support_iff.mp hm', zero_mul]
              exact Finset.sum_eq_zero fun m hm => if_neg (fun (h : m = m') => hm' (h ▸ hm))
          have hR : ∑ m ∈ S, (if m = m' then f m * c m else 0) =
              (∑ m ∈ S, AddMonoidAlgebra.single m (f m)).coeff m' * c m' := by
            rw [hcoeff_sum]
            simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
            by_cases hS : m' ∈ S
            · rw [Finset.sum_eq_single m' (fun m _ hne => if_neg hne) (fun h => absurd hS h), if_pos rfl,
                Finset.sum_eq_single m' (fun m _ hne => if_neg hne) (fun h => absurd hS h), if_pos rfl]
            · rw [Finset.sum_eq_zero (fun m hm => if_neg (fun (h : m = m') => hS (h ▸ hm))),
                Finset.sum_eq_zero (fun m hm => if_neg (fun (h : m = m') => hS (h ▸ hm))), zero_mul]
          rw [hL, hR]
        have hR : laurPowerSubst w R = ∑ m ∈ R.coeff.support, AddMonoidAlgebra.single (fun i => (w i : ℤ) * m i) (R.coeff m) := by
          conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single R, Finsupp.sum, map_sum]
          exact Finset.sum_congr rfl fun m _ => laurPowerSubst_single w m (R.coeff m)
        let g : (Fin r → ℤ) → (Fin r → ℤ) := fun m i => (w i : ℤ) * m i
        have hg_inj : Function.Injective g := fun m₁ m₂ heq => by
          funext i
          have hi : (w i : ℤ) * m₁ i = (w i : ℤ) * m₂ i := congrFun heq i
          have hwi : (w i : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by have := hw i; omega)
          exact mul_left_cancel₀ hwi hi
        have hsum_img : laurPowerSubst w R =
            ∑ m' ∈ R.coeff.support.image g, AddMonoidAlgebra.single m' (if h : ∃ m ∈ R.coeff.support, g m = m' then R.coeff h.choose else 0) := by
          rw [hR, Finset.sum_image (fun a _ b _ hab => hg_inj hab)]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hex : ∃ m₀ ∈ R.coeff.support, g m₀ = g m := ⟨m, hm, rfl⟩
          rw [dif_pos hex]
          have hch : hex.choose = m := hg_inj hex.choose_spec.2
          rw [hch]
        rw [hsum_img, hlin_D A', Finset.sum_image (fun a _ b _ hab => hg_inj hab)]
        dsimp only [laurIterDeriv]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hex : ∃ m₀ ∈ R.coeff.support, g m₀ = g m := ⟨m, hm, rfl⟩
        rw [dif_pos hex, hg_inj hex.choose_spec.2, laurPowerSubst_single]
        congr 1; congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hA'_apply i j]
        dsimp only [g]
        push_cast
        have hwi : (w i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hw i; omega)
        field_simp [hwi]
      dsimp only [Q]
      rw [hcomm (P a), laurEval_laurPowerSubst]
      have hfun : (fun i => (pts' γ i) ^ (w i)) = pts β := funext (hfib_prop β (pts' γ) hβ).2
      simp only [hfun]
    refine ⟨A', hA'_det, fun a => ⟨laurExpJetPoly (pts' γ) (k * M) (Q a), ?_, ?_⟩⟩
    · exact jetMk_laurExpJetPoly (Nat.mul_pos hk hM) (pts' γ) (hpts'_nz γ) (Q a) (hQ_l1 a)
    · -- Prove membership in `(originIdeal)^M` (if `isFull = true`) or `weightedIdeal` (if `isFull = false`)!
      have hN_ge : M ≤ k * M := Nat.le_mul_of_pos_left M hk
      cases hfull : isFull with
      | true =>
        simp only [ite_true]
        have hmem_lin : (linearCoordEquiv A' hA'_det) (laurExpJetPoly (pts' γ) (k * M) (Q a)) ∈
            (originIdeal r ℂ) ^ M := by
          rw [mem_originIdeal_pow_iff]
          intro α hα
          by_contra hlt
          push Not at hlt
          have hcoeff0 : ((linearCoordEquiv A' hA'_det) (laurExpJetPoly (pts' γ) (k * M) (Q a))).coeff α = 0 := by
            rw [coeff_linearCoordEquiv_laurExpJetPoly (pts' γ) (hpts'_nz γ) A' hA'_det (Q a) α,
              if_pos (lt_of_lt_of_le hlt hN_ge), hderiv_pull a α,
              hA_deriv a α hlt (Or.inl hfull), mul_zero]
          exact MvPolynomial.mem_support_iff.mp hα hcoeff0
        have hmap_orig : ∀ q ∈ (originIdeal r ℂ) ^ M,
            (linearCoordEquiv A' hA'_det).symm q ∈ (originIdeal r ℂ) ^ M := by
          intro q hq
          have hle1 : Ideal.map ((linearCoordEquiv A' hA'_det).symm.toRingHom) (originIdeal r ℂ) ≤
              originIdeal r ℂ := by
            rw [Ideal.map_le_iff_le_comap, originIdeal, Ideal.span_le]
            rintro _ ⟨i, rfl⟩
            change (linearCoordEquiv A' hA'_det).symm (MvPolynomial.X i) ∈ originIdeal r ℂ
            have hX : (linearCoordEquiv A' hA'_det).symm (MvPolynomial.X i) =
                ∑ j : Fin r, MvPolynomial.C (A'⁻¹ i j) * MvPolynomial.X j := by
              simp [linearCoordEquiv]
            rw [hX]
            exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))
          have hle : Ideal.map ((linearCoordEquiv A' hA'_det).symm.toRingHom) ((originIdeal r ℂ) ^ M) ≤
              (originIdeal r ℂ) ^ M := by
            rw [Ideal.map_pow]
            exact Ideal.pow_right_mono hle1 M
          exact hle (Ideal.mem_map_of_mem _ hq)
        have hback := hmap_orig _ hmem_lin
        simpa using hback
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        set q := (linearCoordEquiv A' hA'_det) (laurExpJetPoly (pts' γ) (k * M) (Q a))
        rw [MvPolynomial.as_sum q]
        refine Ideal.sum_mem _ fun α hα => ?_
        let last : Fin r := ⟨r - 1, by omega⟩
        by_cases hlast : 1 ≤ α last
        · -- `monomial α (q.coeff α)` is a multiple of `X last`, hence in `weightedIdeal`!
          have hadd : (α - Finsupp.single last 1) + Finsupp.single last 1 = α := by
            ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hi : last = i
            · subst hi; simp; omega
            · simp [hi]
          have hmon : MvPolynomial.monomial α (q.coeff α) =
              MvPolynomial.monomial (α - Finsupp.single last 1) (q.coeff α) * MvPolynomial.X last := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hadd]
          rw [hmon]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
        · -- `α last = 0`, so `M ≤ α.degree` (otherwise `q.coeff α = 0`), hence `monomial α c ∈ I_rest^M ≤ weightedIdeal`!
          have hlast0 : α last = 0 := by omega
          have hdeg_ge : M ≤ α.degree := by
            by_contra hlt
            push Not at hlt
            have hcoeff0 : q.coeff α = 0 := by
              dsimp only [q]
              rw [coeff_linearCoordEquiv_laurExpJetPoly (pts' γ) (hpts'_nz γ) A' hA'_det (Q a) α,
                if_pos (lt_of_lt_of_le hlt hN_ge), hderiv_pull a α,
                hA_deriv a α hlt (Or.inr hlast0), mul_zero]
            exact MvPolynomial.mem_support_iff.mp hα hcoeff0
          -- Prove by induction on `d = α.degree` that `α last = 0 ∧ m ≤ α.degree → monomial α c ∈ I_rest^m`!
          let I_rest : Ideal (StdPoly r ℂ) :=
            Ideal.span { p : StdPoly r ℂ | ∃ i : Fin r, i.val < r - 1 ∧ p = MvPolynomial.X i }
          have hmon_rest : ∀ (d : ℕ) (s : Fin r →₀ ℕ), s.degree = d → s last = 0 →
              ∀ (m : ℕ), m ≤ d → ∀ c : ℂ, MvPolynomial.monomial s c ∈ I_rest ^ m := by
            intro d
            induction d with
            | zero =>
              intro s _ _ m hm c
              have hm0 : m = 0 := by omega
              subst hm0; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
            | succ d' ihd =>
              intro s hsd hslast m hm c
              cases m with
              | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
              | succ m' =>
                obtain ⟨i, hi_pos⟩ : ∃ i : Fin r, 1 ≤ s i := by
                  by_contra hall; push Not at hall
                  have hs0 : s = 0 := Finsupp.ext fun j => Nat.lt_one_iff.mp (hall j)
                  have : s.degree = 0 := by simp [hs0, Finsupp.degree]
                  omega
                have hi_lt : i.val < r - 1 := by
                  have hne : i ≠ last := fun h => by subst h; omega
                  have hi' := i.isLt
                  have hval : i.val ≠ r - 1 := fun h => hne (Fin.ext h)
                  omega
                let s' := s - Finsupp.single i 1
                have hs'_add : s' + Finsupp.single i 1 = s := by
                  ext j; simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                  by_cases hj : i = j
                  · subst hj; simp; omega
                  · simp [hj]
                have hs'_deg : s'.degree = d' := by
                  have h1 : s'.degree + (Finsupp.single i 1).degree = s.degree := by
                    rw [← map_add, hs'_add]
                  have h2 : (Finsupp.single i 1).degree = 1 := by
                    change (Finsupp.single i 1).sum (fun _ n => n) = 1
                    rw [Finsupp.sum_single_index rfl]
                  omega
                have hs'_last : s' last = 0 := by
                  have hne : last ≠ i := fun h => by subst h; omega
                  simp [s', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, hslast]
                have hmon_s : MvPolynomial.monomial s c =
                    MvPolynomial.monomial s' c * MvPolynomial.X i := by
                  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hs'_add]
                rw [hmon_s, pow_succ]
                exact Ideal.mul_mem_mul (ihd s' hs'_deg hs'_last m' (by omega) c)
                  (Ideal.subset_span ⟨i, hi_lt, rfl⟩)
          exact Ideal.mem_sup_right (hmon_rest α.degree α rfl hlast0 M hdeg_ge (q.coeff α))
  -- Step 6: Invoke `zero_dim_bezout_torus_of_isolated_zeros`!
  have hbez := zero_dim_bezout_torus_of_isolated_zeros hr hM isFull pts' hpts'_inj hpts'_nz
    Ph (fun _ => D₀) hPh_hom (fun _ => le_rfl) hvan0_orig hisol_orig hvan_Ph
  simpa [hAll_card] using hbez

end WeightedLaurentBezout

end AbcResearch
