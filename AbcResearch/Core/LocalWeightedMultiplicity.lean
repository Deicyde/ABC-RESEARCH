import Mathlib
import AbcResearch.Core.ProjectiveBezout
import AbcResearch.Core.CongruenceLatticeEngine

/-!
# Module 39B: Local Weighted Multiplicity, Torus Bézout Bound, Cauchy–Binet, & Finite Isogeny Fibers

`ProjectiveBezout.lean`의 귀납적 Bézout 정리(`bezout_hilbert_bound_torus`)를
토러스 $(\mathbb{C}^\times)^r$ 위의 영차원 가중 중복도 Bézout 정리로 연결하는 핵심 대수/기하 엔진
(`sorry` / `admit` / 커스텀 `axiom` 0개):

1. **절단 테일러 환 `JetRing r K N = K[u_0, ..., u_{r-1}] / 𝔪_0^N`과 가중 Samuel 중복도 하계**:
   - `originIdeal r K`, `JetRing r K N`, `weightedIdeal r hr K M`.
   - `r`-생성원 아이디얼 여과 `R_N ⊇ Q ⊇ Q^2 ⊇ ... ⊇ Q^k`의 차원 상계:
     $$\dim_K(R_N / Q^k) \le \dim_K(R_N / Q) \cdot \binom{k + r - 1}{r}.$$
   - 단항식 개수 하계 (`card_weighted_monomials_ge`, `card_full_monomials_ge`):
     $$r! \cdot \dim_K(A / J_M^k) \ge M^{r-1} \cdot k^r, \qquad r! \cdot \dim_K(A / \mathfrak{m}_0^{k M}) \ge M^r \cdot k^r.$$
2. **절단 지수 함수 `jetTruncExp N`에 의한 토러스 테일러 준동형 `torusTaylorHom p hp N`**:
   - $Y_0 \mapsto 1$, $X_i \mapsto p_i \sum_{j < N} u_i^j / j!$, $Z_i \mapsto p_i^{-1} \sum_{j < N} (-u_i)^j / j!$.
   - `torusIdeal r K ≤ ker (torusTaylorHom p hp N)`.
   - `pointIdeal p` 밖의 원소 $s \notin \mathfrak{m}_p$는 `JetRing r K N`에서 **가역원(unit)**!
   - 서로 다른 점 $p_1, \dots, p_L \in (K^\times)^r$에 대해 라그랑주 보간 + 하향 귀납으로
     `homPiece (2 * r + 1) K d → ∏ β, JetRing r K N`의 전사성(`torusTaylor_pi_surjective`) 증명!
3. **영차원 가중 중복도 토러스 Bézout 정리 (`zero_dim_bezout_torus_weighted_mult`)**:
   - $L$개의 서로 다른 점 $p_\beta \in (K^\times)^r$에서 차수 $\le D$인 동차 다항식 $P_0, \dots, P_{r-1}$이
     비퇴화 조건(`havoid`) 및 (선형 좌표변환 후) 가중 차수 $M$ (또는 전차수 $M$) 소멸 조건을 만족하면:
     $$L \cdot M^t \le 2^r \cdot D^r \qquad (t \in \{r - 1, r\}).$$
4. **Cauchy–Binet 최대 소행렬식 (`exists_max_minor_sq_ge`) & 유한 동종사상 파이버 개수 (`card_torus_isogeny_fiber_eq_natAbs_det`)**:
   - $r \times n$ 행렬 $B$에 대해 $\exists f : \mathrm{Fin}\ r \hookrightarrow_o \mathrm{Fin}\ n$,
     $\det(B B^T) \le \binom{n}{r} (\det B_f)^2 \le 2^n (\det B_f)^2$.
   - $r \times r$ 비특이 정수행렬 $A$ ($\det A \ne 0$)와 $c \in (\mathbb{C}^\times)^r$에 대해,
     $\{ y \in (\mathbb{C}^\times)^r \mid \forall i, \prod_j y_j^{A_{i, j}} = c_i \}$는 정확히 $|\det A|$개의 점을 포함!
-/

namespace AbcResearch

open scoped BigOperators Matrix Pointwise
open MeasureTheory

/-! ## 1. 절단 테일러 환 `JetRing r K N`과 가중 Samuel 중복도 하계 -/

section JetWeightedMult

variable {K : Type*} [Field K]

/-- 원점 극대 아이디얼 `𝔪_0 = (u_0, ..., u_{r-1}) ⊆ K[u_0, ..., u_{r-1}]`. -/
noncomputable def originIdeal (r : ℕ) (K : Type*) [Field K] : Ideal (StdPoly r K) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin r → StdPoly r K))

/-- `N`차 절단 테일러 환 `JetRing r K N = K[u_0, ..., u_{r-1}] ⧸ 𝔪_0^N`. -/
abbrev JetRing (r : ℕ) (K : Type*) [Field K] (N : ℕ) :=
  StdPoly r K ⧸ (originIdeal r K) ^ N

/-- 자연스러운 `K`-대수 사영 `StdPoly r K →ₐ[K] JetRing r K N`. -/
noncomputable def jetMk (r : ℕ) (K : Type*) [Field K] (N : ℕ) :
    StdPoly r K →ₐ[K] JetRing r K N :=
  Ideal.Quotient.mkₐ K ((originIdeal r K) ^ N)

lemma jetMk_surjective (r : ℕ) (K : Type*) [Field K] (N : ℕ) :
    Function.Surjective (jetMk r K N) :=
  Ideal.Quotient.mk_surjective

/-- 단항식 `monomial s c`는 `N ≤ s.degree`이면 `originIdeal^N`에 속한다. -/
lemma monomial_mem_originIdeal_pow {r N : ℕ} {s : Fin r →₀ ℕ} (c : K)
    (hs : N ≤ s.degree) :
    MvPolynomial.monomial s c ∈ (originIdeal r K) ^ N := by
  -- Proof by induction on `s.degree`, factoring out one `X i` when `N ≥ 1`.
  suffices h : ∀ d : ℕ, ∀ s : Fin r →₀ ℕ, s.degree = d → ∀ N ≤ d, ∀ c : K,
      MvPolynomial.monomial s c ∈ (originIdeal r K) ^ N from h s.degree s rfl N hs c
  intro d
  induction d with
  | zero =>
    intro s _ N hN c
    have hN0 : N = 0 := by omega
    subst hN0; simp
  | succ d ih =>
    intro s hs_deg N hN c
    cases N with
    | zero => simp
    | succ N' =>
      have hne0 : s ≠ 0 := by
        intro h0
        have : s.degree = 0 := by simp [h0, Finsupp.degree]
        omega
      obtain ⟨i, hi⟩ : ∃ i : Fin r, 0 < s i := by
        by_contra hall; push Not at hall
        apply hne0; ext j; exact Nat.eq_zero_of_le_zero (hall j)
      let s' : Fin r →₀ ℕ := s - Finsupp.single i 1
      have hs_eq : s' + Finsupp.single i 1 = s := by
        ext j
        simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; simp; omega
        · simp [hj]
      have hs'_deg : s'.degree = d := by
        have hsum : s'.degree + (Finsupp.single i 1).degree = s.degree := by
          rw [← map_add, hs_eq]
        have h1 : (Finsupp.single i 1).degree = 1 := by
          change (Finsupp.single i 1).sum (fun _ n => n) = 1
          rw [Finsupp.sum_single_index rfl]
        omega
      have hmon : MvPolynomial.monomial s c =
          MvPolynomial.monomial s' c * MvPolynomial.X i := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hs_eq]
      rw [hmon, pow_succ]
      exact Ideal.mul_mem_mul (ih s' hs'_deg N' (by omega) c)
        (Ideal.subset_span (Set.mem_range_self i))

/-- 다항식 `p`가 `originIdeal^N`에 속할 필요충분조건: 모든 지지의 차수가 `≥ N`. -/
lemma mem_originIdeal_pow_iff {r N : ℕ} (p : StdPoly r K) :
    p ∈ (originIdeal r K) ^ N ↔ ∀ s ∈ p.support, N ≤ s.degree := by
  constructor
  · intro hp
    -- Define the ideal `I_N = { p | ∀ s ∈ p.support, N ≤ s.degree }`, show `originIdeal^N ≤ I_N`.
    suffices hle : (originIdeal r K) ^ N ≤
        { carrier := { q : StdPoly r K | ∀ s ∈ q.support, N ≤ s.degree }
          add_mem' := fun {a b} ha hb s hs => by
            rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
            · exact ha s h
            · exact hb s h
          zero_mem' := fun s hs => by simp at hs
          smul_mem' := fun c {a} ha s hs => by
            rw [smul_eq_mul] at hs
            rcases Finset.mem_add.mp (MvPolynomial.support_mul c a hs) with ⟨u, _, v, hv, rfl⟩
            have hv_deg := ha v hv
            rw [map_add]; omega } from hle hp
    clear hp
    induction N with
    | zero => intro q _ s _; exact Nat.zero_le _
    | succ N' ih =>
      rw [pow_succ, Ideal.mul_le]
      intro a ha b hb s hs
      rcases Finset.mem_add.mp (MvPolynomial.support_mul a b hs) with ⟨u, hu, v, hv, rfl⟩
      have hu_deg : N' ≤ u.degree := ih ha u hu
      have hv_deg : 1 ≤ v.degree := by
        -- Every element of `originIdeal r K` has constant term 0, so `v ≠ 0`, hence `1 ≤ v.degree`.
        have hb0 : b.coeff 0 = 0 := by
          have hker : originIdeal r K ≤ RingHom.ker (MvPolynomial.constantCoeff (σ := Fin r) (R := K)) := by
            rw [originIdeal, Ideal.span_le]
            rintro _ ⟨i, rfl⟩
            simp [RingHom.mem_ker]
          exact hker hb
        have hv_ne0 : v ≠ 0 := by
          intro h0; subst h0
          exact (MvPolynomial.mem_support_iff.mp hv) hb0
        obtain ⟨i, hi⟩ : ∃ i : Fin r, 0 < v i := by
          by_contra hall; push Not at hall
          apply hv_ne0; ext j; exact Nat.eq_zero_of_le_zero (hall j)
        have hle : v i ≤ v.degree := by
          change v i ≤ v.sum (fun _ n => n)
          rw [Finsupp.sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi.ne')
        omega
      rw [map_add]; omega
  · intro hp
    rw [MvPolynomial.as_sum p]
    exact Ideal.sum_mem _ fun s hs => monomial_mem_originIdeal_pow (p.coeff s) (hp s hs)

/-- `JetRing r K N`은 유한 차원 `K`-벡터공간이다. -/
instance finiteDimensional_jetRing (r N : ℕ) : FiniteDimensional K (JetRing r K N) := by
  let S : Finset (Fin r →₀ ℕ) :=
    (Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin r => N)))
  have hspan : Submodule.span K ((fun s : Fin r →₀ ℕ => jetMk r K N (MvPolynomial.monomial s 1)) '' (S : Set (Fin r →₀ ℕ))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, rfl⟩ := jetMk_surjective r K N x
    rw [MvPolynomial.as_sum p, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    by_cases hdeg : s.degree < N
    · have hs_mem : s ∈ S := by
        simp only [S, Finset.mem_Iic]
        intro i
        have hle : s i ≤ s.degree := by
          by_cases h0 : s i = 0
          · omega
          · change s i ≤ s.sum (fun _ n => n)
            rw [Finsupp.sum]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
        change s i ≤ N; omega
      have hsmul : jetMk r K N (MvPolynomial.monomial s (p.coeff s)) =
          (p.coeff s) • jetMk r K N (MvPolynomial.monomial s 1) := by
        rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs_mem, rfl⟩)
    · have h0 : jetMk r K N (MvPolynomial.monomial s (p.coeff s)) = 0 := by
        rw [jetMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact monomial_mem_originIdeal_pow (p.coeff s) (by omega)
      rw [h0]; exact Submodule.zero_mem _
  have hfin : ((fun s : Fin r →₀ ℕ => jetMk r K N (MvPolynomial.monomial s 1)) '' (S : Set (Fin r →₀ ℕ))).Finite :=
    S.finite_toSet.image _
  exact Module.Finite.of_fg_top ⟨hfin.toFinset, by simpa using hspan⟩

/-- 가중 단항식 차수 함수 `w_M(s) = M * s_{r-1} + ∑_{i < r-1} s_i` (`r ≥ 1`). -/
def weightedDeg (r : ℕ) (hr : 0 < r) (M : ℕ) (s : Fin r →₀ ℕ) : ℕ :=
  M * s ⟨r - 1, by omega⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < r - 1), s i

lemma weightedDeg_add (r : ℕ) (hr : 0 < r) (M : ℕ) (s t : Fin r →₀ ℕ) :
    weightedDeg r hr M (s + t) = weightedDeg r hr M s + weightedDeg r hr M t := by
  simp only [weightedDeg, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  ring

lemma weightedDeg_ge_degree {r M : ℕ} (hr : 0 < r) (hM : 1 ≤ M) (s : Fin r →₀ ℕ) :
    s.degree ≤ weightedDeg r hr M s := by
  change s.sum (fun _ n => n) ≤ _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hsplit : ∑ i : Fin r, s i =
      s ⟨r - 1, by omega⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < r - 1), s i := by
    have hpart : (Finset.univ : Finset (Fin r)) =
        insert ⟨r - 1, by omega⟩ (Finset.univ.filter (fun i : Fin r => i.val < r - 1)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases h : i.val < r - 1
      · exact Or.inr h
      · have hi_lt := i.isLt
        exact Or.inl (Fin.ext (show i.val = r - 1 by omega))
    have hnotmem : (⟨r - 1, by omega⟩ : Fin r) ∉
        Finset.univ.filter (fun i : Fin r => i.val < r - 1) := by
      simp
    conv_lhs => rw [hpart, Finset.sum_insert hnotmem]
  rw [hsplit, weightedDeg]
  have : s ⟨r - 1, by omega⟩ ≤ M * s ⟨r - 1, by omega⟩ := Nat.le_mul_of_pos_left _ hM
  omega

/-- 가중 아이디얼 `J_M = (u_{r-1}) + (u_0, ..., u_{r-2})^M ⊆ K[u_0, ..., u_{r-1}]` (`r ≥ 1`). -/
noncomputable def weightedIdeal (r : ℕ) (hr : 0 < r) (K : Type*) [Field K] (M : ℕ) :
    Ideal (StdPoly r K) :=
  Ideal.span {MvPolynomial.X ⟨r - 1, by omega⟩} ⊔
    (Ideal.span { p : StdPoly r K | ∃ i : Fin r, i.val < r - 1 ∧ p = MvPolynomial.X i }) ^ M

/-- `originIdeal^(k * M) ≤ (weightedIdeal r hr K M)^k` (`M ≥ 1`). -/
lemma originIdeal_pow_le_weightedIdeal_pow {r M k : ℕ} (hr : 0 < r) (hM : 1 ≤ M) :
    (originIdeal r K) ^ (k * M) ≤ (weightedIdeal r hr K M) ^ k := by
  intro p hp
  have hdeg := (mem_originIdeal_pow_iff p).mp hp
  rw [MvPolynomial.as_sum p]
  refine Ideal.sum_mem _ fun s hs => ?_
  have hs_deg : k * M ≤ s.degree := hdeg s hs
  let last : Fin r := ⟨r - 1, by omega⟩
  let s_rest : Fin r →₀ ℕ := s - Finsupp.single last (s last)
  have hs_eq : s = Finsupp.single last (s last) + s_rest := by
    ext j
    simp only [s_rest, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hj : last = j
    · subst hj; simp
    · simp [hj]
  have hs_rest_last : s_rest last = 0 := by simp [s_rest]
  have hs_rest_deg : s_rest.degree + s last = s.degree := by
    have h1 : (Finsupp.single last (s last)).degree + s_rest.degree = s.degree := by
      rw [← map_add, ← hs_eq]
    have h2 : (Finsupp.single last (s last)).degree = s last := by
      change (Finsupp.single last (s last)).sum (fun _ n => n) = s last
      rw [Finsupp.sum_single_index rfl]
    omega
  -- Helper: any monomial `monomial t c` with `t last = 0` and `m ≤ t.degree` lies in `I_rest^m`!
  let I_rest : Ideal (StdPoly r K) :=
    Ideal.span { q : StdPoly r K | ∃ i : Fin r, i.val < r - 1 ∧ q = MvPolynomial.X i }
  have hrest_mem : ∀ d : ℕ, ∀ t : Fin r →₀ ℕ, t.degree = d → t last = 0 → ∀ m ≤ d, ∀ c : K,
      MvPolynomial.monomial t c ∈ I_rest ^ m := by
    intro d
    induction d with
    | zero =>
      intro t _ _ m hm c
      have hm0 : m = 0 := by omega
      subst hm0; simp
    | succ d ih =>
      intro t ht_deg ht_last m hm c
      cases m with
      | zero => simp
      | succ m' =>
        have hne0 : t ≠ 0 := by
          intro h0
          have : t.degree = 0 := by simp [h0, Finsupp.degree]
          omega
        obtain ⟨i, hi⟩ : ∃ i : Fin r, 0 < t i := by
          by_contra hall; push Not at hall
          apply hne0; ext j; exact Nat.eq_zero_of_le_zero (hall j)
        have hi_lt : i.val < r - 1 := by
          have hne : i ≠ last := fun h => by rw [h, ht_last] at hi; omega
          have hne_val : i.val ≠ r - 1 := fun hv => hne (Fin.ext hv)
          omega
        let t' := t - Finsupp.single i 1
        have ht_eq : t' + Finsupp.single i 1 = t := by
          ext j; simp only [t', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : i = j
          · subst hj; simp; omega
          · simp [hj]
        have ht'_deg : t'.degree = d := by
          have h1 : t'.degree + (Finsupp.single i 1).degree = t.degree := by rw [← map_add, ht_eq]
          have h2 : (Finsupp.single i 1).degree = 1 := by
            change (Finsupp.single i 1).sum (fun _ n => n) = 1
            rw [Finsupp.sum_single_index rfl]
          omega
        have ht'_last : t' last = 0 := by
          simp only [t', Finsupp.tsub_apply, ht_last, Nat.zero_sub]
        have hmon : MvPolynomial.monomial t c = MvPolynomial.monomial t' c * MvPolynomial.X i := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ht_eq]
        rw [hmon, pow_succ]
        exact Ideal.mul_mem_mul (ih t' ht'_deg ht'_last m' (by omega) c)
          (Ideal.subset_span ⟨i, hi_lt, rfl⟩)
  -- Split cases: `k ≤ s last` vs `s last < k`!
  have hsplit_mon : MvPolynomial.monomial s (p.coeff s) =
      (MvPolynomial.X last : StdPoly r K) ^ (s last) * MvPolynomial.monomial s_rest (p.coeff s) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, ← hs_eq]
  rw [hsplit_mon]
  by_cases hk : k ≤ s last
  · have hpow : (MvPolynomial.X last : StdPoly r K) ^ (s last) =
        (MvPolynomial.X last : StdPoly r K) ^ k * (MvPolynomial.X last : StdPoly r K) ^ (s last - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [hpow, mul_assoc]
    have hmem_k : (MvPolynomial.X last : StdPoly r K) ^ k ∈ (weightedIdeal r hr K M) ^ k :=
      Ideal.pow_mem_pow ((le_sup_left : _ ≤ weightedIdeal r hr K M) (Ideal.subset_span (Set.mem_singleton _))) k
    exact Ideal.mul_mem_right _ _ hmem_k
  · push Not at hk
    have hrest_ge : (k - s last) * M ≤ s_rest.degree := by
      have h1 : s last ≤ s last * M := Nat.le_mul_of_pos_right _ hM
      have h2 : (k - s last) * M + s last * M = k * M := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hk)]
      omega
    have hmem_rest : MvPolynomial.monomial s_rest (p.coeff s) ∈ (I_rest ^ M) ^ (k - s last) := by
      rw [← pow_mul, mul_comm]
      exact hrest_mem s_rest.degree s_rest rfl hs_rest_last ((k - s last) * M) hrest_ge (p.coeff s)
    have hmem1 : (MvPolynomial.X last : StdPoly r K) ^ (s last) ∈ (weightedIdeal r hr K M) ^ (s last) :=
      Ideal.pow_mem_pow ((le_sup_left : _ ≤ weightedIdeal r hr K M) (Ideal.subset_span (Set.mem_singleton _))) (s last)
    have hpow_mono : ∀ {I J : Ideal (StdPoly r K)} (hIJ : I ≤ J) (n : ℕ), I ^ n ≤ J ^ n := by
      intro I J hIJ n
      induction n with
      | zero => simp
      | succ n' ihn => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ihn hIJ
    have hmem2 : MvPolynomial.monomial s_rest (p.coeff s) ∈ (weightedIdeal r hr K M) ^ (k - s last) :=
      hpow_mono (le_sup_right : I_rest ^ M ≤ weightedIdeal r hr K M) (k - s last) hmem_rest
    have hmul := Ideal.mul_mem_mul hmem1 hmem2
    rwa [← pow_add, Nat.add_sub_cancel' (le_of_lt hk)] at hmul

/-- `(weightedIdeal r hr K M)^k`의 모든 원소는 가중 차수 `≥ k * M`인 단항식만으로 이루어진다. -/
lemma mem_weightedIdeal_pow_weightedDeg {r M k : ℕ} (hr : 0 < r) {p : StdPoly r K}
    (hp : p ∈ (weightedIdeal r hr K M) ^ k) :
    ∀ s ∈ p.support, k * M ≤ weightedDeg r hr M s := by
  classical
  -- Define the ideal `W_t = { q | ∀ s ∈ q.support, t ≤ weightedDeg r hr M s }`.
  let W (t : ℕ) : Ideal (StdPoly r K) :=
    { carrier := { q : StdPoly r K | ∀ s ∈ q.support, t ≤ weightedDeg r hr M s }
      add_mem' := fun {a b} ha hb s hs => by
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
        · exact ha s h
        · exact hb s h
      zero_mem' := fun s hs => by simp at hs
      smul_mem' := fun c {a} ha s hs => by
        rw [smul_eq_mul] at hs
        rcases Finset.mem_add.mp (MvPolynomial.support_mul c a hs) with ⟨u, _, v, hv, rfl⟩
        rw [weightedDeg_add]; have := ha v hv; omega }
  have hW_mul : ∀ t₁ t₂, W t₁ * W t₂ ≤ W (t₁ + t₂) := fun t₁ t₂ => by
    rw [Ideal.mul_le]
    intro a ha b hb s hs
    rcases Finset.mem_add.mp (MvPolynomial.support_mul a b hs) with ⟨u, hu, v, hv, rfl⟩
    rw [weightedDeg_add]; have := ha u hu; have := hb v hv; omega
  have hbase : weightedIdeal r hr K M ≤ W M := by
    rw [weightedIdeal, sup_le_iff]
    constructor
    · rw [Ideal.span_singleton_le_iff_mem]
      intro s hs
      rw [MvPolynomial.X, MvPolynomial.support_monomial] at hs
      split_ifs at hs with h0
      · exact absurd h0 one_ne_zero
      · rw [Finset.mem_singleton.mp hs, weightedDeg, Finsupp.single_eq_same]
        omega
    · -- `(span {X i | i < r - 1})^M ≤ W M`: by induction on `m`, `I_rest^m ≤ W m`!
      suffices hrest : ∀ m : ℕ,
          (Ideal.span { q : StdPoly r K | ∃ i : Fin r, i.val < r - 1 ∧ q = MvPolynomial.X i }) ^ m ≤ W m from
        hrest M
      intro m
      induction m with
      | zero => intro q _ s _; exact Nat.zero_le _
      | succ m' ihm =>
        rw [pow_succ]
        refine le_trans (Ideal.mul_mono ihm ?_) (hW_mul m' 1)
        rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩ s hs
        rw [MvPolynomial.X, MvPolynomial.support_monomial] at hs
        split_ifs at hs with h0
        · exact absurd h0 one_ne_zero
        · rw [Finset.mem_singleton.mp hs, weightedDeg]
          have hmem : i ∈ Finset.univ.filter (fun j : Fin r => j.val < r - 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          have hle : (Finsupp.single i 1) i ≤
              ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < r - 1), (Finsupp.single i 1) j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          rw [Finsupp.single_eq_same] at hle
          omega
  suffices hpow : (weightedIdeal r hr K M) ^ k ≤ W (k * M) from hpow hp
  clear hp
  induction k with
  | zero => rw [pow_zero, zero_mul]; intro q _ s _; exact Nat.zero_le _
  | succ k' ihk =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (Ideal.mul_mono ihk hbase) (hW_mul (k' * M) M)

/-- 초등 부등식: `m^r ≤ r! * choose (m + r - 1) r` (`m ≥ 1, r ≥ 1`) — 실제로 `∀ m r, m^r ≤ r! * choose (m + r - 1) r`. -/
lemma pow_le_factorial_mul_choose (m r : ℕ) :
    m ^ r ≤ r.factorial * Nat.choose (m + r - 1) r := by
  have hdesc_mono : ∀ {a b t : ℕ}, a ≤ b → Nat.descFactorial a t ≤ Nat.descFactorial b t := by
    intro a b t hab
    induction t with
    | zero => simp
    | succ t' ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  cases r with
  | zero => simp
  | succ r' =>
    have h1 : (r' + 1).factorial * Nat.choose (m + (r' + 1) - 1) (r' + 1) =
        Nat.descFactorial (m + r') (r' + 1) := by
      have hsub : m + (r' + 1) - 1 = m + r' := by omega
      rw [hsub, Nat.descFactorial_eq_factorial_mul_choose]
    rw [h1]
    clear h1
    induction r' with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ]
      have hfac_ge : m ≤ m + (k + 1) - (k + 1) := by omega
      calc m ^ (k + 1) * m
          ≤ Nat.descFactorial (m + k) (k + 1) * m := Nat.mul_le_mul_right m ih
        _ ≤ Nat.descFactorial (m + (k + 1)) (k + 1) * (m + (k + 1) - (k + 1)) :=
            Nat.mul_le_mul (hdesc_mono (by omega)) hfac_ge
        _ = (m + (k + 1) - (k + 1)) * Nat.descFactorial (m + (k + 1)) (k + 1) := mul_comm _ _

/-- 초등 상계: `r! * choose (k + r - 1) r ≤ (k + r)^r`. -/
lemma factorial_mul_choose_le_pow (k r : ℕ) :
    r.factorial * Nat.choose (k + r - 1) r ≤ (k + r) ^ r := by
  cases r with
  | zero => simp
  | succ r' =>
    have h1 : (r' + 1).factorial * Nat.choose (k + (r' + 1) - 1) (r' + 1) =
        Nat.descFactorial (k + r') (r' + 1) := by
      have hsub : k + (r' + 1) - 1 = k + r' := by omega
      rw [hsub, Nat.descFactorial_eq_factorial_mul_choose]
    rw [h1]
    have h2 : Nat.descFactorial (k + r') (r' + 1) ≤ (k + r') ^ (r' + 1) :=
      Nat.descFactorial_le_pow _ _
    exact le_trans h2 (Nat.pow_le_pow_left (by omega) (r' + 1))

/-- 초등 합 부등식: `k^r ≤ r * ∑ j ∈ range k, (j + 1)^(r - 1)` (`r ≥ 1`). -/
lemma pow_le_mul_sum_pow (k r : ℕ) (hr : 1 ≤ r) :
    k ^ r ≤ r * ∑ j ∈ Finset.range k, (j + 1) ^ (r - 1) := by
  induction k with
  | zero => simp [zero_pow (by omega : r ≠ 0)]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep : (k + 1) ^ r - k ^ r ≤ r * (k + 1) ^ (r - 1) := by
      have hid : (k + 1) ^ r = k ^ r + ∑ i ∈ Finset.range r, (k + 1) ^ i * k ^ (r - 1 - i) := by
        have hgeom : ∀ t : ℕ, (k + 1) ^ t = k ^ t + ∑ i ∈ Finset.range t, (k + 1) ^ i * k ^ (t - 1 - i) := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Finset.sum_range_succ]
            simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ]
            have hsum_k : ∑ i ∈ Finset.range t, (k + 1) ^ i * k ^ (t - i) =
                (∑ i ∈ Finset.range t, (k + 1) ^ i * k ^ (t - 1 - i)) * k := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi_lt : i < t := Finset.mem_range.mp hi
              have hsub : t - i = (t - 1 - i) + 1 := by omega
              rw [hsub, pow_succ]; ring
            rw [hsum_k, show (k + 1) ^ t * (k + 1) = (k + 1) ^ t * k + (k + 1) ^ t by ring, iht]
            ring
        exact hgeom r
      have hsum_le : ∑ i ∈ Finset.range r, (k + 1) ^ i * k ^ (r - 1 - i) ≤ r * (k + 1) ^ (r - 1) := by
        calc ∑ i ∈ Finset.range r, (k + 1) ^ i * k ^ (r - 1 - i)
            ≤ ∑ _i ∈ Finset.range r, (k + 1) ^ (r - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_lt : i < r := Finset.mem_range.mp hi
              calc (k + 1) ^ i * k ^ (r - 1 - i)
                  ≤ (k + 1) ^ i * (k + 1) ^ (r - 1 - i) :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) _)
                _ = (k + 1) ^ (i + (r - 1 - i)) := (pow_add _ _ _).symm
                _ = (k + 1) ^ (r - 1) := by congr 1; omega
          _ = r * (k + 1) ^ (r - 1) := by simp
      omega
    have hpow_le : k ^ r ≤ (k + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ k) r
    omega

/-- 하키스틱 항등식: `∑ d ∈ range m, choose (d + s) s = choose (m + s) (s + 1)`. -/
lemma sum_choose_eq_choose_succ (m s : ℕ) :
    ∑ d ∈ Finset.range m, Nat.choose (d + s) s = Nat.choose (m + s) (s + 1) := by
  induction m with
  | zero => simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + s = (m + s) + 1 by omega, Nat.choose_succ_succ]
    ring

/-- 차수 `d`인 단항식 집합의 크기 = `choose (d + m - 1) (m - 1)` (`1 ≤ m`). -/
lemma card_monomials_of_degree (m d : ℕ) (hm : 1 ≤ m) :
    ((Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin m => d))).filter
      (fun s : Fin m →₀ ℕ => s.degree = d)).card = Nat.choose (d + m - 1) (m - 1) := by
  let S_d := (Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin m => d))).filter
    (fun s : Fin m →₀ ℕ => s.degree = d)
  -- The monomials `monomial s 1` for `s ∈ S_d` form a `ℚ`-basis of `homPiece m ℚ d`!
  have hind : LinearIndependent ℚ (fun s : S_d => (⟨MvPolynomial.monomial s.val (1 : ℚ),
      by apply MvPolynomial.isHomogeneous_monomial; exact (Finset.mem_filter.mp s.property).2⟩ :
      homPiece m ℚ d)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hval := congrArg Subtype.val hc
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at hval
    have hcoeff := congrArg (fun p : StdPoly m ℚ => p.coeff s.val) hval
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
    have hterm : ∀ t : S_d, ((c t • (⟨MvPolynomial.monomial t.val (1 : ℚ),
        by apply MvPolynomial.isHomogeneous_monomial; exact (Finset.mem_filter.mp t.property).2⟩ :
        homPiece m ℚ d) : homPiece m ℚ d) :
        StdPoly m ℚ).coeff s.val = if t = s then c s else 0 := fun t => by
      change (c t • MvPolynomial.monomial t.val (1 : ℚ)).coeff s.val = _
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial]
      by_cases hts : t = s
      · subst hts; simp
      · have hne : t.val ≠ s.val := fun h => hts (Subtype.ext h)
        simp [hts, hne]
    simp_rw [hterm] at hcoeff
    simpa using hcoeff
  have hspan : Submodule.span ℚ (Set.range (fun s : S_d => (⟨MvPolynomial.monomial s.val (1 : ℚ),
      by apply MvPolynomial.isHomogeneous_monomial; exact (Finset.mem_filter.mp s.property).2⟩ :
      homPiece m ℚ d))) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p, hp⟩ _
    have hp_sum : (⟨p, hp⟩ : homPiece m ℚ d) =
        ∑ s ∈ p.support.attach, (p.coeff s.val) •
          (⟨MvPolynomial.monomial s.val 1,
            by apply MvPolynomial.isHomogeneous_monomial; exact degree_eq_of_isHomogeneous hp s.property⟩ :
            homPiece m ℚ d) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change p = _
      conv_lhs => rw [MvPolynomial.as_sum p]
      rw [← Finset.sum_attach p.support (fun s => MvPolynomial.monomial s (p.coeff s))]
      refine Finset.sum_congr rfl fun s _ => ?_
      change MvPolynomial.monomial s.val (p.coeff s.val) = (p.coeff s.val) • MvPolynomial.monomial s.val 1
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hp_sum]
    refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
    have hs_deg : s.val.degree = d := degree_eq_of_isHomogeneous hp s.property
    have hs_mem : s.val ∈ S_d := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun i => ?_, hs_deg⟩
      change s.val i ≤ d
      by_cases h0 : s.val i = 0
      · omega
      · have hle : s.val i ≤ s.val.degree := by
          change s.val i ≤ s.val.sum (fun _ n => n)
          rw [Finsupp.sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
        omega
    exact Submodule.subset_span ⟨⟨s.val, hs_mem⟩, rfl⟩
  have hfin := finrank_span_eq_card hind
  rw [hspan, finrank_top, Fintype.card_coe, finrank_homPiece_eq_choose hm] at hfin
  exact hfin.symm

/-- 가중 차수 `< k * M`인 단항식 집합의 크기 하계: `M^(r-1) * k^r ≤ r! * card S`. -/
lemma card_weighted_monomials_ge {r M k : ℕ} (hr : 0 < r) (hM : 1 ≤ M) :
    ∃ S : Finset (Fin r →₀ ℕ),
      (∀ s ∈ S, weightedDeg r hr M s < k * M) ∧
      M ^ (r - 1) * k ^ r ≤ r.factorial * S.card := by
  let S : Finset (Fin r →₀ ℕ) :=
    (Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin r => k * M))).filter
      (fun s : Fin r →₀ ℕ => weightedDeg r hr M s < k * M)
  refine ⟨S, fun s hs => (Finset.mem_filter.mp hs).2, ?_⟩
  by_cases hr1 : r = 1
  · subst hr1
    simp only [Nat.sub_self, pow_zero, one_mul, pow_one, Nat.factorial_one]
    -- Map `b ∈ range k` to `Finsupp.single 0 b ∈ S`!
    let f : ℕ → (Fin 1 →₀ ℕ) := fun b => Finsupp.single 0 b
    have hsub : (Finset.range k).image f ⊆ S := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨b, hb, rfl⟩
      have hb_lt : b < k := Finset.mem_range.mp hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun i => ?_, ?_⟩
      · fin_cases i
        change (Finsupp.single (0 : Fin 1) b) 0 ≤ (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 => k * M) 0
        rw [Finsupp.single_eq_same]
        change b ≤ k * M
        exact le_trans (le_of_lt hb_lt) (Nat.le_mul_of_pos_right k hM)
      · simp only [weightedDeg, f]
        have hempty : Finset.univ.filter (fun i : Fin 1 => i.val < 0) = ∅ := by ext i; simp
        rw [hempty, Finset.sum_empty, add_zero]
        have h0 : (⟨1 - 1, by omega⟩ : Fin 1) = 0 := Fin.ext rfl
        rw [h0, Finsupp.single_eq_same, mul_comm M b]
        exact Nat.mul_lt_mul_of_pos_right hb_lt hM
    have hinj : Set.InjOn f (Finset.range k : Set ℕ) := fun a _ b _ h => by
      have := congrArg (fun g : Fin 1 →₀ ℕ => g 0) h
      simpa [f] using this
    calc k = (Finset.range k).card := (Finset.card_range k).symm
      _ = ((Finset.range k).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  · -- `r ≥ 2`: for each `b ∈ range k` and `d ∈ range ((k - b) * M)`, lift `s' : Fin (r - 1) →₀ ℕ` of degree `d`!
    have hr2 : 2 ≤ r := by omega
    let r' := r - 1
    have hr'_pos : 1 ≤ r' := by omega
    have hr_eq : r' + 1 = r := by omega
    -- Embed `b : ℕ` and `s' : Fin r' →₀ ℕ` into `Fin r →₀ ℕ` by placing `b` at index `r - 1`.
    let lift (b : ℕ) (s' : Fin r' →₀ ℕ) : Fin r →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun i : Fin r =>
        if h : i.val < r' then s' ⟨i.val, h⟩ else b
    have hlift_wdeg : ∀ b s', weightedDeg r hr M (lift b s') = M * b + s'.degree := by
      intro b s'
      dsimp only [weightedDeg]
      have hlast : lift b s' ⟨r - 1, by omega⟩ = b := by
        simp [lift, r']
      rw [hlast]
      congr 1
      change ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < r - 1), lift b s' i = s'.sum (fun _ n => n)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r'))
        (fun _ _ => Finset.mem_univ _)
        (fun (i₁ : Fin r) _ (i₂ : Fin r) _ h => Fin.ext (show i₁.val = i₂.val from congrArg (fun x : Fin r' => x.val) h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have hlt : i.val < r' := (Finset.mem_filter.mp hi).2
          simp [lift, hlt])
    have hlift_inj : ∀ b₁ s₁ b₂ s₂, lift b₁ s₁ = lift b₂ s₂ → b₁ = b₂ ∧ s₁ = s₂ := by
      intro b₁ s₁ b₂ s₂ h
      constructor
      · have hlast := congrArg (fun g : Fin r →₀ ℕ => g ⟨r - 1, by omega⟩) h
        simpa [lift, r'] using hlast
      · ext j
        have hj := congrArg (fun g : Fin r →₀ ℕ => g ⟨j.val, by omega⟩) h
        simpa [lift, j.isLt] using hj
    -- Build disjoint finsets `T b d` for `b < k`, `d < (k - b) * M`:
    let MonDeg (d : ℕ) : Finset (Fin r' →₀ ℕ) :=
      (Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin r' => d))).filter
        (fun s' : Fin r' →₀ ℕ => s'.degree = d)
    let Pairs : Finset (ℕ × (Fin r' →₀ ℕ)) :=
      (Finset.range k).biUnion fun b =>
        ((Finset.range ((k - b) * M)).biUnion fun d => (MonDeg d).image (fun s' => (b, s')))
    have hPairs_sub : Pairs.image (fun p => lift p.1 p.2) ⊆ S := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨⟨b, s'⟩, hp, rfl⟩
      rcases Finset.mem_biUnion.mp hp with ⟨b', hb', hp1⟩
      rcases Finset.mem_biUnion.mp hp1 with ⟨d, hd, hp2⟩
      rcases Finset.mem_image.mp hp2 with ⟨s'', hs'', heq⟩
      cases heq
      have hb_lt : b < k := Finset.mem_range.mp hb'
      have hd_lt : d < (k - b) * M := Finset.mem_range.mp hd
      have hs'_deg : s'.degree = d := (Finset.mem_filter.mp hs'').2
      have hw : weightedDeg r hr M (lift b s') < k * M := by
        rw [hlift_wdeg, hs'_deg]
        have : M * b + (k - b) * M = k * M := by
          rw [mul_comm M b, ← add_mul, Nat.add_sub_cancel' (le_of_lt hb_lt)]
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun i => ?_, hw⟩
      have hle : lift b s' i ≤ (lift b s').degree := by
        by_cases h0 : lift b s' i = 0
        · omega
        · change lift b s' i ≤ (lift b s').sum (fun _ n => n)
          rw [Finsupp.sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
      have hdeg_le := weightedDeg_ge_degree hr hM (lift b s')
      change lift b s' i ≤ k * M; omega
    have hPairs_card : Pairs.card = ∑ b ∈ Finset.range k, Nat.choose ((k - b) * M + r' - 1) r' := by
      dsimp only [Pairs]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_biUnion]
        · have hsum_d : ∑ d ∈ Finset.range ((k - b) * M), ((MonDeg d).image (fun s' => (b, s'))).card =
              ∑ d ∈ Finset.range ((k - b) * M), Nat.choose (d + (r' - 1)) (r' - 1) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
            have h1 : d + (r' - 1) = d + r' - 1 := by omega
            rw [h1]
            exact card_monomials_of_degree r' d hr'_pos
          rw [hsum_d, sum_choose_eq_choose_succ]
          have h1 : (k - b) * M + (r' - 1) = (k - b) * M + r' - 1 := by omega
          have h2 : r' - 1 + 1 = r' := by omega
          rw [h1, h2]
        · intro d₁ _ d₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          rcases Finset.mem_image.mp hp₁ with ⟨s₁, hs₁, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨s₂, hs₂, heq⟩
          have hs_eq : s₂ = s₁ := (Prod.mk.inj heq).2
          subst hs_eq
          exact hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_biUnion.mp hp₁ with ⟨_, _, h1⟩
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_biUnion.mp hp₂ with ⟨_, _, h2⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hcard_le : Pairs.card ≤ S.card := by
      have hinj : Function.Injective (fun p : ℕ × (Fin r' →₀ ℕ) => lift p.1 p.2) :=
        fun ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ h => by
          obtain ⟨hb, hs⟩ := hlift_inj b₁ s₁ b₂ s₂ h
          exact Prod.ext hb hs
      rw [← Finset.card_image_of_injective Pairs hinj]
      exact Finset.card_le_card hPairs_sub
    -- Now bound `r! * Pairs.card = r * ∑_{b < k} r'! * choose ((k - b) * M + r' - 1) r' ≥ M^r' * k^r`!
    have hfac : r.factorial = r * r'.factorial := by
      conv_lhs => rw [← hr_eq, Nat.factorial_succ, hr_eq]
    have hreidx : ∑ b ∈ Finset.range k, ((k - b) * M) ^ r' =
        ∑ j ∈ Finset.range k, ((j + 1) * M) ^ r' := by
      refine Finset.sum_bij (fun b hb => k - 1 - b)
        (fun b hb => Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega))
        (fun b₁ hb₁ b₂ hb₂ h => by
          have := Finset.mem_range.mp hb₁; have := Finset.mem_range.mp hb₂; omega)
        (fun j hj => ⟨k - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩)
        (fun b hb => by have := Finset.mem_range.mp hb; congr 2; omega)
    calc M ^ (r - 1) * k ^ r
        ≤ M ^ r' * (r * ∑ j ∈ Finset.range k, (j + 1) ^ r') :=
          Nat.mul_le_mul_left _ (pow_le_mul_sum_pow k r (by omega))
      _ = r * ∑ j ∈ Finset.range k, ((j + 1) * M) ^ r' := by
          rw [← mul_assoc, mul_comm (M ^ r') r, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
      _ = r * ∑ b ∈ Finset.range k, ((k - b) * M) ^ r' := by rw [hreidx]
      _ ≤ r * ∑ b ∈ Finset.range k, r'.factorial * Nat.choose ((k - b) * M + r' - 1) r' := by
          refine Nat.mul_le_mul_left r (Finset.sum_le_sum fun b _ => ?_)
          exact pow_le_factorial_mul_choose ((k - b) * M) r'
      _ = r.factorial * Pairs.card := by
          rw [hfac, hPairs_card, ← Finset.mul_sum, mul_assoc]
      _ ≤ r.factorial * S.card := Nat.mul_le_mul_left _ hcard_le

/-- 전차수 `< k * M`인 단항식 집합의 크기 하계: `M^r * k^r ≤ r! * card S`. -/
lemma card_full_monomials_ge {r M k : ℕ} (hr : 0 < r) :
    ∃ S : Finset (Fin r →₀ ℕ),
      (∀ s ∈ S, s.degree < k * M) ∧
      M ^ r * k ^ r ≤ r.factorial * S.card := by
  let MonDeg (d : ℕ) : Finset (Fin r →₀ ℕ) :=
    (Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin r => d))).filter
      (fun s : Fin r →₀ ℕ => s.degree = d)
  let S : Finset (Fin r →₀ ℕ) := (Finset.range (k * M)).biUnion MonDeg
  refine ⟨S, fun s hs => ?_, ?_⟩
  · rcases Finset.mem_biUnion.mp hs with ⟨d, hd, hs'⟩
    rw [(Finset.mem_filter.mp hs').2]
    exact Finset.mem_range.mp hd
  · have hcard : S.card = Nat.choose (k * M + r - 1) r := by
      dsimp only [S]
      rw [Finset.card_biUnion]
      · have hsum : ∑ d ∈ Finset.range (k * M), (MonDeg d).card =
            ∑ d ∈ Finset.range (k * M), Nat.choose (d + (r - 1)) (r - 1) :=
          Finset.sum_congr rfl fun d _ => by
            have h1 : d + (r - 1) = d + r - 1 := by omega
            rw [h1]
            exact card_monomials_of_degree r d hr
        rw [hsum, sum_choose_eq_choose_succ]
        have h1 : k * M + (r - 1) = k * M + r - 1 := by omega
        have h2 : r - 1 + 1 = r := by omega
        rw [h1, h2]
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s hs₁ hs₂
        exact hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
    rw [hcard, ← mul_pow, mul_comm M k]
    exact pow_le_factorial_mul_choose (k * M) r

/-- 단항식 집합 `S`의 원소들이 아이디얼 `I`의 어떤 비영 원소의 지지에도 모두 포함되지 않으면
(즉 `∀ p ∈ I, ∀ s ∈ p.support, s ∉ S`), `S`는 `StdPoly r K ⧸ I`에서 `K`-선형독립이므로
`S.card ≤ Module.finrank K (StdPoly r K ⧸ I)`! -/
lemma card_le_finrank_quot_of_support_disjoint {r : ℕ} {I : Ideal (StdPoly r K)}
    [FiniteDimensional K (StdPoly r K ⧸ I)]
    (S : Finset (Fin r →₀ ℕ))
    (hdisj : ∀ p ∈ I, ∀ s ∈ p.support, s ∉ S) :
    S.card ≤ Module.finrank K (StdPoly r K ⧸ I) := by
  have hind : LinearIndependent K (fun s : S =>
      Ideal.Quotient.mk I (MvPolynomial.monomial s.val (1 : K))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    let p : StdPoly r K := ∑ t : S, MvPolynomial.monomial t.val (c t)
    have hp_mem : p ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K I, map_sum]
      convert hc using 2 with t _
      change Ideal.Quotient.mkₐ K I (MvPolynomial.monomial t.val (c t)) =
        c t • Ideal.Quotient.mkₐ K I (MvPolynomial.monomial t.val 1)
      rw [show MvPolynomial.monomial t.val (c t) = c t • MvPolynomial.monomial t.val (1 : K) by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    by_contra hne
    have hs_supp : s.val ∈ p.support := by
      rw [MvPolynomial.mem_support_iff]
      have hcoeff : p.coeff s.val = c s := by
        dsimp only [p]
        rw [MvPolynomial.coeff_sum]
        have hterm : ∀ t : S, (MvPolynomial.monomial t.val (c t)).coeff s.val =
            if t = s then c s else 0 := fun t => by
          rw [MvPolynomial.coeff_monomial]
          by_cases hts : t = s
          · subst hts; simp
          · have hne' : t.val ≠ s.val := fun h => hts (Subtype.ext h)
            simp [hts, hne']
        simp_rw [hterm]
        simp
      rw [hcoeff]; exact hne
    exact hdisj p hp_mem s.val hs_supp s.property
  simpa [Fintype.card_coe] using hind.fintype_card_le_finrank

/-- **핵심 여과 상계**: `R`이 유한차원 `K`-대수이고 `Q = (g_0, ..., g_{r-1}) ⊆ R`이 `r`개 원소로
생성된 아이디얼이면, 모든 `k : ℕ`에 대해
$$\dim_K(R / Q^k) \le \dim_K(R / Q) \cdot \binom{k + r - 1}{r}!$$ -/
lemma finrank_quot_pow_le_choose {R : Type*} [CommRing R] [Algebra K R] [FiniteDimensional K R]
    {r : ℕ} (hr : 0 < r) (g : Fin r → R) (k : ℕ) :
    let Q := Ideal.span (Set.range g)
    Module.finrank K (R ⧸ Q ^ k) ≤ Module.finrank K (R ⧸ Q) * Nat.choose (k + r - 1) r := by
  intro Q
  -- Prove by induction on `k`: for each step `j → j + 1`,
  -- `dim(R / Q^(j+1)) - dim(R / Q^j) = dim(Q^j / Q^(j+1)) ≤ dim(R / Q) * choose (j + r - 1) (r - 1)`.
  induction k with
  | zero =>
    have hsub : Subsingleton (R ⧸ Q ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.Quotient.subsingleton_iff.mpr rfl
    have h0 : Module.finrank K (R ⧸ Q ^ 0) = 0 := Module.finrank_zero_of_subsingleton
    rw [h0]; exact Nat.zero_le _
  | succ k ih =>
    -- Short exact sequence of `K`-vector spaces:
    -- `0 → Q^k / Q^(k+1) → R / Q^(k+1) → R / Q^k → 0`
    let π : (R ⧸ Q ^ (k + 1)) →ₗ[K] (R ⧸ Q ^ k) :=
      Submodule.liftQ ((Q ^ (k + 1)).restrictScalars K)
        (Ideal.Quotient.mkₐ K (Q ^ k)).toLinearMap
        (fun x hx => by
          rw [LinearMap.mem_ker]
          change Ideal.Quotient.mk (Q ^ k) x = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.pow_le_pow_right (Nat.le_succ k) hx)
    have hπ_surj : Function.Surjective π := fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk (Q ^ (k + 1)) x, rfl⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top] at hrank
    -- Bound `finrank K (ker π)` by exhibiting a surjective `K`-linear map from `(S_k → (R ⧸ Q))` onto `ker π`,
    -- where `S_k = { s : Fin r →₀ ℕ | s.degree = k }` has cardinality `choose (k + r - 1) (r - 1)`!
    let S_k : Finset (Fin r →₀ ℕ) :=
      (Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin r => k))).filter
        (fun s : Fin r →₀ ℕ => s.degree = k)
    have hSk_card : S_k.card = Nat.choose (k + r - 1) (r - 1) :=
      card_monomials_of_degree r k hr
    -- For each `s ∈ S_k`, define the monomial `g^s := ∏ i : Fin r, (g i)^(s i) ∈ Q^k`.
    let gpow (s : Fin r →₀ ℕ) : R := ∏ i : Fin r, (g i) ^ (s i)
    have hgpow_mem : ∀ s ∈ S_k, gpow s ∈ Q ^ k := fun s hs => by
      have hs_deg : s.degree = k := (Finset.mem_filter.mp hs).2
      have hsum : ∑ i : Fin r, s i = k := by
        rw [← hs_deg]
        change ∑ i : Fin r, s i = s.sum (fun _ n => n)
        exact (Finsupp.sum_fintype s (fun _ n => n) (fun _ => rfl)).symm
      rw [← hsum]
      dsimp only [gpow]
      suffices h : ∀ (T : Finset (Fin r)), (∏ i ∈ T, (g i) ^ (s i)) ∈ Q ^ (∑ i ∈ T, s i) from h Finset.univ
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ihT =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self a)) (s a)) ihT
    -- For each `s ∈ S_k`, multiplication by `gpow s` induces a `K`-linear map `(R ⧸ Q) →ₗ[K] (R ⧸ Q^(k+1))`
    -- landing in `LinearMap.ker π`!
    let mulMap (s : S_k) : (R ⧸ Q) →ₗ[K] LinearMap.ker π :=
      Submodule.liftQ (Q.restrictScalars K)
        { toFun := fun x =>
            ⟨Ideal.Quotient.mkₐ K (Q ^ (k + 1)) (x * gpow s.val), by
              rw [LinearMap.mem_ker]
              change Ideal.Quotient.mk (Q ^ k) (x * gpow s.val) = (0 : R ⧸ Q ^ k)
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mul_mem_left _ x (hgpow_mem s.val s.property)⟩
          map_add' := fun x y => Subtype.ext (by
            change Ideal.Quotient.mkₐ K (Q ^ (k + 1)) ((x + y) * gpow s.val) =
              Ideal.Quotient.mkₐ K (Q ^ (k + 1)) (x * gpow s.val) +
              Ideal.Quotient.mkₐ K (Q ^ (k + 1)) (y * gpow s.val)
            rw [add_mul, map_add])
          map_smul' := fun c x => Subtype.ext (by
            change Ideal.Quotient.mkₐ K (Q ^ (k + 1)) ((c • x) * gpow s.val) =
              c • Ideal.Quotient.mkₐ K (Q ^ (k + 1)) (x * gpow s.val)
            rw [smul_mul_assoc, map_smul]) }
        (fun x hx => by
          rw [LinearMap.mem_ker]; apply Subtype.ext
          change Ideal.Quotient.mk (Q ^ (k + 1)) (x * gpow s.val) = (0 : R ⧸ Q ^ (k + 1))
          rw [Ideal.Quotient.eq_zero_iff_mem, pow_succ, mul_comm x (gpow s.val)]
          have hxQ : x ∈ Q := hx
          exact Ideal.mul_mem_mul (hgpow_mem s.val s.property) hxQ)
    -- Sum `mulMap s` over `s : S_k` to get a linear map `(S_k → (R ⧸ Q)) →ₗ[K] LinearMap.ker π`:
    let Φ : (S_k → (R ⧸ Q)) →ₗ[K] LinearMap.ker π :=
      { toFun := fun v => ∑ s : S_k, mulMap s (v s)
        map_add' := fun u v => by simp [Finset.sum_add_distrib]
        map_smul' := fun c u => by simp [Finset.smul_sum] }
    have hΦ_surj : Function.Surjective Φ := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hx_mem : x ∈ Q ^ k := by
        rw [LinearMap.mem_ker] at hy
        exact (Submodule.Quotient.mk_eq_zero _).mp hy
      -- Prove that `Q^k ≤ Ideal.span (gpow '' S_k)`!
      have hQk_le : Q ^ k ≤ Ideal.span (gpow '' (S_k : Set (Fin r →₀ ℕ))) := by
        -- Show by induction on `m` that `Q^m ≤ Ideal.span { gpow s | s.degree = m }`.
        suffices hm : ∀ m : ℕ, Q ^ m ≤ Ideal.span { z : R | ∃ s : Fin r →₀ ℕ, s.degree = m ∧ z = gpow s } by
          refine le_trans (hm k) (Ideal.span_mono ?_)
          rintro z ⟨s, hs_deg, rfl⟩
          refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr fun i => ?_, hs_deg⟩, rfl⟩
          change s i ≤ k
          by_cases h0 : s i = 0
          · omega
          · have hle : s i ≤ s.degree := by
              change s i ≤ s.sum (fun _ n => n)
              rw [Finsupp.sum]
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
            omega
        intro m
        induction m with
        | zero =>
          rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
          exact Ideal.subset_span ⟨0, by simp [Finsupp.degree], by simp [gpow]⟩
        | succ m' ihm =>
          rw [pow_succ, Ideal.mul_le]
          intro a ha b hb
          have ha' := ihm ha
          refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by
            rw [add_mul]; exact Ideal.add_mem _ h1 h2) (fun c _ _ h1 => by
            rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c h1) ha'
          rintro _ ⟨s, hs_deg, rfl⟩
          refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by
            rw [mul_add]; exact Ideal.add_mem _ h1 h2) (fun c _ _ h1 => by
            rw [smul_eq_mul, ← mul_assoc, mul_comm (gpow s) c, mul_assoc]
            exact Ideal.mul_mem_left _ c h1) hb
          rintro _ ⟨i, rfl⟩
          have hmul : gpow s * g i = gpow (s + Finsupp.single i 1) := by
            dsimp only [gpow]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            have herase : ∏ j ∈ Finset.univ.erase i, g j ^ ((s + Finsupp.single i (1 : ℕ) : Fin r →₀ ℕ) j) =
                ∏ j ∈ Finset.univ.erase i, g j ^ s j :=
              Finset.prod_congr rfl fun j hj => by
                have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
                simp [Finsupp.add_apply, Finsupp.single_apply, hne]
            rw [herase, Finsupp.add_apply, Finsupp.single_eq_same, pow_succ]
            ring
          rw [hmul]
          refine Ideal.subset_span ⟨s + Finsupp.single i 1, ?_, rfl⟩
          rw [map_add, hs_deg]
          have h1 : (Finsupp.single i 1).degree = 1 := by
            change (Finsupp.single i 1).sum (fun _ n => n) = 1
            rw [Finsupp.sum_single_index rfl]
          omega
      have hx_span := hQk_le hx_mem
      -- Write `x = ∑ s : S_k, a s * gpow s.val` via `Ideal.mem_span_finset`!
      have hspan_eq : Ideal.span (gpow '' (S_k : Set (Fin r →₀ ℕ))) =
          Ideal.span (Set.range (fun s : S_k => gpow s.val)) := by
        congr 1; ext z; simp
      rw [hspan_eq, Ideal.mem_span_range_iff_exists_fun] at hx_span
      rcases hx_span with ⟨a, ha⟩
      refine ⟨fun s => Ideal.Quotient.mk Q (a s), ?_⟩
      apply Subtype.ext
      have hval : (Φ (fun s => Ideal.Quotient.mk Q (a s))).val =
          ∑ s : S_k, Ideal.Quotient.mk (Q ^ (k + 1)) (a s * gpow s.val) := by
        change (∑ s : S_k, mulMap s (Ideal.Quotient.mk Q (a s))).val = _
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun s _ => rfl
      rw [hval, ← map_sum]
      change Ideal.Quotient.mk (Q ^ (k + 1)) (∑ s : S_k, a s * gpow s.val) =
        Ideal.Quotient.mk (Q ^ (k + 1)) x
      exact congrArg (Ideal.Quotient.mk (Q ^ (k + 1))) ha
    have hker_le : Module.finrank K (LinearMap.ker π) ≤
        Module.finrank K (R ⧸ Q) * S_k.card := by
      have h1 := LinearMap.finrank_range_le Φ
      rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top] at h1
      have h2 : Module.finrank K (S_k → (R ⧸ Q)) = S_k.card * Module.finrank K (R ⧸ Q) := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      rw [h2, mul_comm] at h1
      exact h1
    have hstep_le : Module.finrank K (R ⧸ Q ^ (k + 1)) ≤
        Module.finrank K (R ⧸ Q) * Nat.choose (k + r - 1) r +
        Module.finrank K (R ⧸ Q) * Nat.choose (k + r - 1) (r - 1) := by
      rw [hSk_card] at hker_le
      omega
    have hch : Nat.choose (k + r - 1) r + Nat.choose (k + r - 1) (r - 1) =
        Nat.choose (k + 1 + r - 1) r := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
      have h1 : k + (r' + 1) - 1 = k + r' := by omega
      have h2 : k + 1 + (r' + 1) - 1 = (k + r') + 1 := by omega
      have h3 : r' + 1 - 1 = r' := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ, add_comm]
    rw [← mul_add, hch] at hstep_le
    exact hstep_le

/-- 선형 동형 `T ∈ GL_r(K)`에 의해 유도되는 `StdPoly r K`의 `K`-대수 자기동형. -/
noncomputable def linearCoordEquiv {r : ℕ} (A : Matrix (Fin r) (Fin r) K)
    (hA : IsUnit A.det) : StdPoly r K ≃ₐ[K] StdPoly r K :=
  let Ainv : Matrix (Fin r) (Fin r) K := A⁻¹
  have hmul1 : A * Ainv = 1 := Matrix.mul_nonsing_inv A hA
  have hmul2 : Ainv * A = 1 := Matrix.nonsing_inv_mul A hA
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i : Fin r => ∑ j : Fin r, MvPolynomial.C (A i j) * MvPolynomial.X j)
    (MvPolynomial.aeval fun i : Fin r => ∑ j : Fin r, MvPolynomial.C (Ainv i j) * MvPolynomial.X j)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      calc ∑ j : Fin r, MvPolynomial.C (Ainv i j) * ∑ l : Fin r, MvPolynomial.C (A j l) * MvPolynomial.X l
          = ∑ l : Fin r, MvPolynomial.C ((Ainv * A) i l) * MvPolynomial.X l := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        _ = MvPolynomial.X i := by
            rw [hmul2]
            have hterm : ∀ l : Fin r, MvPolynomial.C ((1 : Matrix (Fin r) (Fin r) K) i l) * MvPolynomial.X l =
                if l = i then MvPolynomial.X i else 0 := fun l => by
              by_cases hli : l = i
              · subst hli; simp
              · simp [Matrix.one_apply_ne (Ne.symm hli), hli]
            simp [hterm])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
        MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      calc ∑ j : Fin r, MvPolynomial.C (A i j) * ∑ l : Fin r, MvPolynomial.C (Ainv j l) * MvPolynomial.X l
          = ∑ l : Fin r, MvPolynomial.C ((A * Ainv) i l) * MvPolynomial.X l := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        _ = MvPolynomial.X i := by
            rw [hmul1]
            have hterm : ∀ l : Fin r, MvPolynomial.C ((1 : Matrix (Fin r) (Fin r) K) i l) * MvPolynomial.X l =
                if l = i then MvPolynomial.X i else 0 := fun l => by
              by_cases hli : l = i
              · subst hli; simp
              · simp [Matrix.one_apply_ne (Ne.symm hli), hli]
            simp [hterm])

lemma linearCoordEquiv_map_originIdeal {r : ℕ} (A : Matrix (Fin r) (Fin r) K) (hA : IsUnit A.det) :
    Ideal.map (linearCoordEquiv A hA : StdPoly r K →+* StdPoly r K) (originIdeal r K) = originIdeal r K := by
  have hle : ∀ (B : Matrix (Fin r) (Fin r) K) (hB : IsUnit B.det),
      Ideal.map (linearCoordEquiv B hB : StdPoly r K →+* StdPoly r K) (originIdeal r K) ≤ originIdeal r K := by
    intro B hB
    rw [Ideal.map_le_iff_le_comap, originIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change (linearCoordEquiv B hB) (MvPolynomial.X i) ∈ originIdeal r K
    rw [show (linearCoordEquiv B hB) (MvPolynomial.X i) =
        ∑ j : Fin r, MvPolynomial.C (B i j) * MvPolynomial.X j by simp [linearCoordEquiv]]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))
  apply le_antisymm (hle A hA)
  intro p hp
  have hinv_mem : (linearCoordEquiv A hA).symm p ∈ originIdeal r K := by
    have hsymm : (linearCoordEquiv A hA).symm = linearCoordEquiv A⁻¹ (by
        have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
        have hdet : A⁻¹.det * A.det = 1 := by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul A hA, Matrix.det_one]
        exact isUnit_iff_exists_inv.mpr ⟨A.det, hdet⟩) := by
      ext1; simp [linearCoordEquiv]
    rw [hsymm]
    exact hle A⁻¹ _ (Ideal.mem_map_of_mem _ hp)
  have hback := Ideal.mem_map_of_mem (linearCoordEquiv A hA : StdPoly r K →+* StdPoly r K) hinv_mem
  simpa using hback

lemma linearCoordEquiv_map_originIdeal_pow {r : ℕ} (A : Matrix (Fin r) (Fin r) K) (hA : IsUnit A.det) (N : ℕ) :
    Ideal.map (linearCoordEquiv A hA : StdPoly r K →+* StdPoly r K) ((originIdeal r K) ^ N) =
      (originIdeal r K) ^ N := by
  rw [Ideal.map_pow, linearCoordEquiv_map_originIdeal]

/-- **국소 가중/전차수 Samuel 중복도 하계 (`jet_colength_weighted_ge`)**:
`r ≥ 1`, `M ≥ 1`, `k ≥ 1`, `N = k * M`, 그리고 `g : Fin r → JetRing r K N`이 생성하는 아이디얼 `Q`에 대해:
선형 좌표변환 `A ∈ GL_r(K)`이 존재하여, 모든 `a : Fin r`에 대해 `g a`가 `JetRing r K N`에서
- `isFull = true`이면 `(originIdeal r K)^M`의 상에 속하고 (`t = r`),
- `isFull = false`이면 `linearCoordEquiv A hA`를 통해 `weightedIdeal r hr K M`의 상에 속하면 (`t = r - 1`),
다음이 성립한다:
$$M^t \cdot k^r \le \dim_K(\mathrm{JetRing}\ r\ K\ N \mathbin{/} Q) \cdot (k + r)^r!$$ -/
theorem jet_colength_weighted_ge {r M k : ℕ} (hr : 0 < r) (hM : 1 ≤ M)
    (isFull : Bool) (A : Matrix (Fin r) (Fin r) K) (hA : IsUnit A.det)
    (g : Fin r → JetRing r K (k * M))
    (hvan : ∀ a : Fin r, ∃ p : StdPoly r K,
      jetMk r K (k * M) p = g a ∧
      if isFull then p ∈ (originIdeal r K) ^ M
      else (linearCoordEquiv A hA) p ∈ weightedIdeal r hr K M) :
    let Q := Ideal.span (Set.range g)
    let t := if isFull then r else r - 1
    M ^ t * k ^ r ≤ Module.finrank K (JetRing r K (k * M) ⧸ Q) * (k + r) ^ r := by
  intro Q t
  -- Step 1: Upper bound on `finrank K (JetRing / Q^k)` via `finrank_quot_pow_le_choose`.
  have hupper : Module.finrank K (JetRing r K (k * M) ⧸ Q ^ k) ≤
      Module.finrank K (JetRing r K (k * M) ⧸ Q) * Nat.choose (k + r - 1) r :=
    finrank_quot_pow_le_choose hr g k
  -- Step 2: Lower bound on `finrank K (JetRing / Q^k)` via surjection onto `StdPoly r K / Target^k`!
  let Target : Ideal (StdPoly r K) :=
    if isFull then (originIdeal r K) ^ M else weightedIdeal r hr K M
  let e : StdPoly r K ≃ₐ[K] StdPoly r K :=
    if isFull then AlgEquiv.refl else linearCoordEquiv A hA
  have he_origin : Ideal.map (e : StdPoly r K →+* StdPoly r K) ((originIdeal r K) ^ (k * M)) =
      (originIdeal r K) ^ (k * M) := by
    cases isFull
    · exact linearCoordEquiv_map_originIdeal_pow A hA (k * M)
    · simp [e, Ideal.map_id]
  have horigin_le_Tk : (originIdeal r K) ^ (k * M) ≤ Target ^ k := by
    cases isFull
    · simpa [Target] using originIdeal_pow_le_weightedIdeal_pow (K := K) (k := k) hr hM
    · simp [Target, ← pow_mul, mul_comm]
  -- Define surjective `K`-algebra hom `ψ : JetRing r K (k * M) →ₐ[K] StdPoly r K ⧸ Target^k`
  -- induced by `jetMk ↦ Ideal.Quotient.mk (Target^k) ∘ e`!
  let ψ_base : StdPoly r K →ₐ[K] (StdPoly r K ⧸ Target ^ k) :=
    (Ideal.Quotient.mkₐ K (Target ^ k)).comp e.toAlgHom
  have hker_orig : (originIdeal r K) ^ (k * M) ≤ RingHom.ker ψ_base.toRingHom := by
    intro p hp
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (Target ^ k) (e p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hep : e p ∈ (originIdeal r K) ^ (k * M) := by
      rw [← he_origin]; exact Ideal.mem_map_of_mem _ hp
    exact horigin_le_Tk hep
  let ψ : JetRing r K (k * M) →ₐ[K] (StdPoly r K ⧸ Target ^ k) :=
    Ideal.Quotient.liftₐ ((originIdeal r K) ^ (k * M)) ψ_base hker_orig
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨jetMk r K (k * M) (e.symm q), ?_⟩
    change Ideal.Quotient.mk (Target ^ k) (e (e.symm q)) = Ideal.Quotient.mk (Target ^ k) q
    rw [AlgEquiv.apply_symm_apply]
  have hQ_ker : Q ^ k ≤ RingHom.ker ψ.toRingHom := by
    -- Suffices `∀ a, g a ∈ (RingHom.ker ψ)`? No, `ψ (g a) ∈ Target / Target^k` so `ψ (Q^k) = 0`!
    have hQ_maps : ∀ x ∈ Q, ∃ q ∈ Target, ψ x = Ideal.Quotient.mk (Target ^ k) q := by
      intro x hx
      refine Submodule.span_induction ?_ ⟨0, Target.zero_mem, by simp⟩
        (fun a b _ _ ⟨q₁, hq₁, ha⟩ ⟨q₂, hq₂, hb⟩ => ⟨q₁ + q₂, Target.add_mem hq₁ hq₂, by simp [ha, hb]⟩)
        (fun c a _ ⟨q₁, hq₁, ha⟩ => ?_) hx
      · rintro _ ⟨a, rfl⟩
        obtain ⟨p, hpg, hp_mem⟩ := hvan a
        refine ⟨e p, ?_, ?_⟩
        · cases isFull <;> simpa [Target, e] using hp_mem
        · rw [← hpg]; rfl
      · obtain ⟨r_lift, rfl⟩ := jetMk_surjective r K (k * M) c
        refine ⟨e r_lift * q₁, Target.mul_mem_left _ hq₁, ?_⟩
        rw [smul_eq_mul, map_mul, ha]
        rfl
    -- By induction on `m`, `∀ x ∈ Q^m, ∃ q ∈ Target^m, ψ x = mk (Target^k) q`!
    suffices hm : ∀ m : ℕ, ∀ x ∈ Q ^ m, ∃ q ∈ Target ^ m, ψ x = Ideal.Quotient.mk (Target ^ k) q by
      intro x hx
      obtain ⟨q, hq, hψx⟩ := hm k x hx
      rw [RingHom.mem_ker]
      change ψ x = 0
      rw [hψx, Ideal.Quotient.eq_zero_iff_mem]
      exact hq
    intro m
    induction m with
    | zero =>
      intro x _
      obtain ⟨r_lift, rfl⟩ := jetMk_surjective r K (k * M) x
      exact ⟨e r_lift, by simp, rfl⟩
    | succ m' ihm =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx
        (fun a ha b hb => by
          obtain ⟨q₁, hq₁, h1⟩ := ihm a ha
          obtain ⟨q₂, hq₂, h2⟩ := hQ_maps b hb
          exact ⟨q₁ * q₂, by rw [pow_succ]; exact Ideal.mul_mem_mul hq₁ hq₂, by
            rw [map_mul, h1, h2, map_mul]⟩)
        (fun a b ⟨q₁, hq₁, h1⟩ ⟨q₂, hq₂, h2⟩ =>
          ⟨q₁ + q₂, (Target ^ (m' + 1)).add_mem hq₁ hq₂, by rw [map_add, h1, h2, map_add]⟩)
  -- `ψ` factors through a surjection `(JetRing / Q^k) →ₗ[K] (StdPoly r K / Target^k)`!
  let ψ_bar : (JetRing r K (k * M) ⧸ Q ^ k) →ₗ[K] (StdPoly r K ⧸ Target ^ k) :=
    Submodule.liftQ ((Q ^ k).restrictScalars K) ψ.toLinearMap hQ_ker
  have hψ_bar_surj : Function.Surjective ψ_bar := by
    intro y
    obtain ⟨x, rfl⟩ := hψ_surj y
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have hfin_target : FiniteDimensional K (StdPoly r K ⧸ Target ^ k) :=
    Module.Finite.of_surjective ψ_bar hψ_bar_surj
  have hlower_quot : Module.finrank K (StdPoly r K ⧸ Target ^ k) ≤
      Module.finrank K (JetRing r K (k * M) ⧸ Q ^ k) := by
    have h1 := LinearMap.finrank_range_le ψ_bar
    rwa [LinearMap.range_eq_top.mpr hψ_bar_surj, finrank_top] at h1
  -- Step 3: Count monomials outside `Target^k`!
  have hmono_lb : M ^ t * k ^ r ≤ r.factorial * Module.finrank K (StdPoly r K ⧸ Target ^ k) := by
    cases isFull
    · obtain ⟨S, hS_wdeg, hS_card⟩ := card_weighted_monomials_ge (k := k) hr hM
      have hcard_le : S.card ≤ Module.finrank K (StdPoly r K ⧸ Target ^ k) :=
        card_le_finrank_quot_of_support_disjoint S fun p hp s hs hsS => by
          have hge := mem_weightedIdeal_pow_weightedDeg hr (by simpa [Target] using hp) s hs
          have hlt := hS_wdeg s hsS
          omega
      exact le_trans hS_card (Nat.mul_le_mul_left _ hcard_le)
    · obtain ⟨S, hS_deg, hS_card⟩ := card_full_monomials_ge (M := M) (k := k) hr
      have hcard_le : S.card ≤ Module.finrank K (StdPoly r K ⧸ Target ^ k) :=
        card_le_finrank_quot_of_support_disjoint S fun p hp s hs hsS => by
          have hp' : p ∈ (originIdeal r K) ^ (k * M) := by
            simpa [Target, ← pow_mul, mul_comm] using hp
          have hge := (mem_originIdeal_pow_iff p).mp hp' s hs
          have hlt := hS_deg s hsS
          omega
      exact le_trans hS_card (Nat.mul_le_mul_left _ hcard_le)
  -- Step 4: Combine!
  calc M ^ t * k ^ r
      ≤ r.factorial * Module.finrank K (StdPoly r K ⧸ Target ^ k) := hmono_lb
    _ ≤ r.factorial * Module.finrank K (JetRing r K (k * M) ⧸ Q ^ k) :=
        Nat.mul_le_mul_left _ hlower_quot
    _ ≤ r.factorial * (Module.finrank K (JetRing r K (k * M) ⧸ Q) * Nat.choose (k + r - 1) r) :=
        Nat.mul_le_mul_left _ hupper
    _ = Module.finrank K (JetRing r K (k * M) ⧸ Q) * (r.factorial * Nat.choose (k + r - 1) r) := by ring
    _ ≤ Module.finrank K (JetRing r K (k * M) ⧸ Q) * (k + r) ^ r :=
        Nat.mul_le_mul_left _ (factorial_mul_choose_le_pow k r)

end JetWeightedMult

/-! ## 2. 절단 지수 함수 `jetTruncExp N`과 토러스 테일러 준동형 `torusTaylorHom` -/

section TorusTaylor

variable {K : Type*} [Field K] [CharZero K]

/-- `N`차 절단 지수 다항식 `jetTruncExp N x = ∑ j ∈ range N, (j! : K)⁻¹ • x^j`. -/
noncomputable def jetTruncExp {R : Type*} [CommRing R] [Algebra K R] (N : ℕ) (x : R) : R :=
  ∑ j ∈ Finset.range N, ((j.factorial : K)⁻¹) • x ^ j

/-- 절단 지수의 덧셈 공식: `x^N = 0` 및 `y^N = 0`일 필요 없이, `∀ j + k ≥ N, x^j * y^k = 0`이면
`jetTruncExp N x * jetTruncExp N y = jetTruncExp N (x + y)`! -/
lemma jetTruncExp_mul_of_nil {R : Type*} [CommRing R] [Algebra K R] {N : ℕ} {x y : R}
    (hnil : ∀ a b : ℕ, N ≤ a + b → x ^ a * y ^ b = 0) :
    jetTruncExp (K := K) N x * jetTruncExp (K := K) N y = jetTruncExp (K := K) N (x + y) := by
  dsimp only [jetTruncExp]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  -- Group pairs `(a, b) ∈ range N × range N` by `m = a + b`!
  have hsplit : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      ((a.factorial : K)⁻¹ * (b.factorial : K)⁻¹) • (x ^ a * y ^ b) =
      ∑ m ∈ Finset.range N, ∑ a ∈ Finset.range (m + 1),
        ((a.factorial : K)⁻¹ * ((m - a).factorial : K)⁻¹) • (x ^ a * y ^ (m - a)) := by
    rw [← Finset.sum_product']
    let Good : Finset (ℕ × ℕ) := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N)
    have hzero : ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        ((p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹) • (x ^ p.1 * y ^ p.2) =
        ∑ p ∈ Good, ((p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹) • (x ^ p.1 * y ^ p.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N) (fun p => p.1 + p.2 < N)]
      have hrest : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ p.1 + p.2 < N),
          ((p.1.factorial : K)⁻¹ * (p.2.factorial : K)⁻¹) • (x ^ p.1 * y ^ p.2) = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hge : N ≤ p.1 + p.2 := by have := (Finset.mem_filter.mp hp).2; omega
          rw [hnil p.1 p.2 hge, smul_zero]
      rw [hrest, add_zero]
    rw [hzero]
    symm
    have hsig : ∑ m ∈ Finset.range N, ∑ a ∈ Finset.range (m + 1),
          ((a.factorial : K)⁻¹ * ((m - a).factorial : K)⁻¹) • (x ^ a * y ^ (m - a)) =
        ∑ p ∈ (Finset.range N).sigma (fun m => Finset.range (m + 1)),
          ((p.2.factorial : K)⁻¹ * ((p.1 - p.2).factorial : K)⁻¹) • (x ^ p.2 * y ^ (p.1 - p.2)) :=
      (Finset.sum_sigma (Finset.range N) (fun m => Finset.range (m + 1))
        (fun p => ((p.2.factorial : K)⁻¹ * ((p.1 - p.2).factorial : K)⁻¹) • (x ^ p.2 * y ^ (p.1 - p.2)))).symm
    rw [hsig]
    refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2))
      (fun p hp => by
        rcases Finset.mem_sigma.mp hp with ⟨hm, ha⟩
        have hm' := Finset.mem_range.mp hm
        have ha' := Finset.mem_range.mp ha
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩)
      (fun p₁ hp₁ p₂ hp₂ h => by
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, ha₁⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, ha₂⟩
        have h1 := Finset.mem_range.mp ha₁
        have h2 := Finset.mem_range.mp ha₂
        have hfst : p₁.2 = p₂.2 := congrArg Prod.fst h
        have hsnd : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd h
        exact Sigma.ext (by omega) (heq_of_eq hfst))
      (fun ⟨a, b⟩ hq => by
        rcases Finset.mem_filter.mp hq with ⟨_, hlt⟩
        exact ⟨⟨a + b, a⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr hlt, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right a b))⟩,
          Prod.ext rfl (Nat.add_sub_cancel_left a b)⟩)
      (fun _ _ => rfl)
  rw [hsplit]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hch : ((m.choose a : ℕ) : K) * (m.factorial : K)⁻¹ =
      (a.factorial : K)⁻¹ * ((m - a).factorial : K)⁻¹ := by
    have hmul : (m.choose a : K) * (a.factorial : K) * ((m - a).factorial : K) = (m.factorial : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha_le
    have hne1 : (a.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hne2 : ((m - a).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - a))
    have hne3 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hne1, hne2, hne3]
    linear_combination hmul
  rw [show x ^ a * y ^ (m - a) * (m.choose a : R) = ((m.choose a : ℕ) : K) • (x ^ a * y ^ (m - a)) by
    rw [Algebra.smul_def, mul_comm, map_natCast]]
  rw [smul_smul, mul_comm ((m.factorial : K)⁻¹), hch]

/-- `jetTruncExp N 0 = 1` (`1 ≤ N`). -/
lemma jetTruncExp_zero {R : Type*} [CommRing R] [Algebra K R] {N : ℕ} (hN : 1 ≤ N) :
    jetTruncExp (K := K) N (0 : R) = 1 := by
  dsimp only [jetTruncExp]
  have hterm : ∀ j ∈ Finset.range N, ((j.factorial : K)⁻¹) • (0 : R) ^ j =
      if j = 0 then (1 : R) else 0 := fun j _ => by
    cases j with
    | zero => simp
    | succ j' => simp [zero_pow (Nat.succ_ne_zero j')]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hN)]

/-- 토러스 점 `p ∈ (K×)^r`에서의 `N`차 절단 지수 테일러 준동형:
- `Y_0 ↦ 1`,
- `X_i ↦ p_i * jetTruncExp N u_i`,
- `Z_i ↦ p_i⁻¹ * jetTruncExp N (-u_i)`. -/
noncomputable def torusTaylorHom {r : ℕ} (p : Fin r → K) (N : ℕ) :
    StdPoly (2 * r + 1) K →ₐ[K] JetRing r K N :=
  MvPolynomial.aeval fun idx : Fin (2 * r + 1) =>
    if h0 : idx.val = 0 then (1 : JetRing r K N)
    else if hx : idx.val ≤ r then
      (p ⟨idx.val - 1, by omega⟩) •
        jetTruncExp (K := K) N (jetMk r K N (MvPolynomial.X ⟨idx.val - 1, by omega⟩))
    else
      (p ⟨idx.val - r - 1, by omega⟩)⁻¹ •
        jetTruncExp (K := K) N (-(jetMk r K N (MvPolynomial.X ⟨idx.val - r - 1, by omega⟩)))

lemma torusTaylorHom_varY0 {r : ℕ} (p : Fin r → K) (N : ℕ) :
    torusTaylorHom p N (MvPolynomial.X (varY0 r)) = 1 := by
  simp [torusTaylorHom, varY0]

lemma torusTaylorHom_varX {r : ℕ} (p : Fin r → K) (N : ℕ) (i : Fin r) :
    torusTaylorHom p N (MvPolynomial.X (varX r i)) =
      (p i) • jetTruncExp (K := K) N (jetMk r K N (MvPolynomial.X i)) := by
  dsimp only [torusTaylorHom, varX]
  rw [MvPolynomial.aeval_X]
  have h0 : ¬ (i.val + 1 = 0) := by omega
  have hx : i.val + 1 ≤ r := by omega
  rw [dif_neg h0, dif_pos hx]
  have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin r) = i := Fin.ext (by simp)
  rw [hfin]

lemma torusTaylorHom_varZ {r : ℕ} (p : Fin r → K) (N : ℕ) (i : Fin r) :
    torusTaylorHom p N (MvPolynomial.X (varZ r i)) =
      (p i)⁻¹ • jetTruncExp (K := K) N (-(jetMk r K N (MvPolynomial.X i))) := by
  dsimp only [torusTaylorHom, varZ]
  rw [MvPolynomial.aeval_X]
  have hi := i.isLt
  have h0 : ¬ (r + 1 + i.val = 0) := by omega
  have hx : ¬ (r + 1 + i.val ≤ r) := by omega
  rw [dif_neg h0, dif_neg hx]
  have hfin : (⟨r + 1 + i.val - r - 1, by omega⟩ : Fin r) = i :=
    Fin.ext (show r + 1 + i.val - r - 1 = i.val by omega)
  rw [hfin]

/-- `torusIdeal r K`는 `torusTaylorHom p N`의 핵에 포함된다 (`1 ≤ N`, `∀ i, p i ≠ 0`)! -/
lemma torusIdeal_le_ker_torusTaylorHom {r N : ℕ} (hN : 1 ≤ N)
    (p : Fin r → K) (hp : ∀ i, p i ≠ 0) :
    torusIdeal r K ≤ RingHom.ker (torusTaylorHom p N).toRingHom := by
  rw [torusIdeal, torusPartialIdeal, Ideal.span_le]
  rintro _ ⟨i, _, rfl⟩
  change torusTaylorHom p N (torusQuad r K i) = 0
  dsimp only [torusQuad]
  rw [map_sub, map_mul, map_pow, torusTaylorHom_varX, torusTaylorHom_varZ, torusTaylorHom_varY0,
    one_pow, smul_mul_smul_comm, mul_inv_cancel₀ (hp i), one_smul]
  have hnil : ∀ a b : ℕ, N ≤ a + b →
      (jetMk r K N (MvPolynomial.X i)) ^ a * (-(jetMk r K N (MvPolynomial.X i))) ^ b = 0 := by
    intro a b hab
    rw [neg_pow, mul_comm ((-1 : JetRing r K N) ^ b), ← mul_assoc, ← pow_add, ← map_pow]
    have h0 : jetMk r K N ((MvPolynomial.X i : StdPoly r K) ^ (a + b)) = 0 := by
      rw [jetMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.X_pow_eq_monomial]
      refine monomial_mem_originIdeal_pow 1 ?_
      have hdeg : (Finsupp.single i (a + b)).degree = a + b := by
        change (Finsupp.single i (a + b)).sum (fun _ n => n) = a + b
        rw [Finsupp.sum_single_index rfl]
      omega
    rw [h0, zero_mul]
  rw [jetTruncExp_mul_of_nil hnil, add_neg_cancel, jetTruncExp_zero hN, sub_self]

/-- 점 평가 준동형 `pointEval p : StdPoly (2 * r + 1) K →ₐ[K] K` (`Y_0 ↦ 1, X_i ↦ p_i, Z_i ↦ p_i⁻¹`). -/
noncomputable def pointEval {r : ℕ} (p : Fin r → K) :
    StdPoly (2 * r + 1) K →ₐ[K] K :=
  MvPolynomial.aeval fun idx : Fin (2 * r + 1) =>
    if h0 : idx.val = 0 then (1 : K)
    else if h : idx.val ≤ r then p ⟨idx.val - 1, by omega⟩
    else (p ⟨idx.val - r - 1, by omega⟩)⁻¹

/-- 점 극대(소) 아이디얼 `pointIdeal p = ker (pointEval p)`. -/
noncomputable def pointIdeal {r : ℕ} (p : Fin r → K) : Ideal (StdPoly (2 * r + 1) K) :=
  RingHom.ker (pointEval p).toRingHom

lemma pointIdeal_isMaximal {r : ℕ} (p : Fin r → K) : (pointIdeal p).IsMaximal := by
  have hsurj : Function.Surjective (pointEval p).toRingHom := fun c =>
    ⟨MvPolynomial.C c, by simp [pointEval]⟩
  exact RingHom.ker_isMaximal_of_surjective _ hsurj

lemma pointIdeal_isPrime {r : ℕ} (p : Fin r → K) : (pointIdeal p).IsPrime :=
  (pointIdeal_isMaximal p).isPrime

/-- 원점 평가 `jetEvalZero : JetRing r K N →ₐ[K] K` (`1 ≤ N`). -/
noncomputable def jetEvalZero (r : ℕ) (K : Type*) [Field K] {N : ℕ} (hN : 1 ≤ N) :
    JetRing r K N →ₐ[K] K :=
  Ideal.Quotient.liftₐ ((originIdeal r K) ^ N)
    (MvPolynomial.aeval (fun _ : Fin r => (0 : K)))
    (fun p hp => by
      have h0 : p.coeff 0 = 0 := by
        by_contra hne
        have hdeg := (mem_originIdeal_pow_iff p).mp hp 0 (MvPolynomial.mem_support_iff.mpr hne)
        have : (0 : Fin r →₀ ℕ).degree = 0 := by simp [Finsupp.degree]
        omega
      change (MvPolynomial.aeval (fun _ : Fin r => (0 : K)) p) = 0
      rw [MvPolynomial.as_sum p, map_sum]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [MvPolynomial.aeval_monomial]
      have hne0 : s ≠ 0 := fun hs0 => (MvPolynomial.mem_support_iff.mp hs) (hs0 ▸ h0)
      obtain ⟨i, hi⟩ : ∃ i : Fin r, 0 < s i := by
        by_contra hall; push Not at hall
        apply hne0; ext j; exact Nat.eq_zero_of_le_zero (hall j)
      have hprod0 : (s.prod fun _ e => (0 : K) ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi.ne') (zero_pow hi.ne')
      rw [hprod0, mul_zero])

lemma jetEvalZero_comp_torusTaylorHom {r N : ℕ} (hN : 1 ≤ N) (p : Fin r → K) :
    (jetEvalZero r K hN).comp (torusTaylorHom p N) = pointEval p := by
  apply MvPolynomial.algHom_ext
  intro idx
  simp only [AlgHom.coe_comp, Function.comp_apply, torusTaylorHom, pointEval, MvPolynomial.aeval_X]
  split_ifs with h0 hx
  · simp
  · rw [map_smul]
    have htr : jetEvalZero r K hN (jetTruncExp (K := K) N (jetMk r K N (MvPolynomial.X ⟨idx.val - 1, by omega⟩))) = 1 := by
      dsimp only [jetTruncExp]
      rw [map_sum]
      have hterm : ∀ j ∈ Finset.range N,
          jetEvalZero r K hN (((j.factorial : K)⁻¹) • (jetMk r K N (MvPolynomial.X ⟨idx.val - 1, by omega⟩)) ^ j) =
          if j = 0 then (1 : K) else 0 := fun j _ => by
        rw [map_smul, map_pow]
        have hx0 : jetEvalZero r K hN (jetMk r K N (MvPolynomial.X ⟨idx.val - 1, by omega⟩)) = 0 := by
          change MvPolynomial.aeval (fun _ : Fin r => (0 : K)) (MvPolynomial.X _) = 0
          simp
        rw [hx0]
        cases j with
        | zero => simp
        | succ j' => simp [zero_pow (Nat.succ_ne_zero j')]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hN)]
    rw [htr, smul_eq_mul, mul_one]
  · rw [map_smul]
    have htr : jetEvalZero r K hN (jetTruncExp (K := K) N (-(jetMk r K N (MvPolynomial.X ⟨idx.val - r - 1, by omega⟩)))) = 1 := by
      dsimp only [jetTruncExp]
      rw [map_sum]
      have hterm : ∀ j ∈ Finset.range N,
          jetEvalZero r K hN (((j.factorial : K)⁻¹) • (-(jetMk r K N (MvPolynomial.X ⟨idx.val - r - 1, by omega⟩))) ^ j) =
          if j = 0 then (1 : K) else 0 := fun j _ => by
        rw [map_smul, map_pow, map_neg]
        have hx0 : jetEvalZero r K hN (jetMk r K N (MvPolynomial.X ⟨idx.val - r - 1, by omega⟩)) = 0 := by
          change MvPolynomial.aeval (fun _ : Fin r => (0 : K)) (MvPolynomial.X _) = 0
          simp
        rw [hx0, neg_zero]
        cases j with
        | zero => simp
        | succ j' => simp [zero_pow (Nat.succ_ne_zero j')]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hN)]
    rw [htr, smul_eq_mul, mul_one]

/-- `jetEvalZero x = 0`이면 `x^N = 0` in `JetRing r K N`! -/
lemma jet_pow_eq_zero_of_evalZero_eq_zero {r N : ℕ} (hN : 1 ≤ N)
    {x : JetRing r K N} (hx : jetEvalZero r K hN x = 0) : x ^ N = 0 := by
  obtain ⟨p, rfl⟩ := jetMk_surjective r K N x
  have hp0 : p.coeff 0 = 0 := by
    have h1 : MvPolynomial.aeval (fun _ : Fin r => (0 : K)) p = 0 := hx
    have h2 : MvPolynomial.aeval (fun _ : Fin r => (0 : K)) p = p.coeff 0 := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      rw [map_sum]
      have hterm : ∀ s ∈ p.support,
          MvPolynomial.aeval (fun _ : Fin r => (0 : K)) (MvPolynomial.monomial s (p.coeff s)) =
          if s = 0 then p.coeff 0 else 0 := fun s _ => by
        rw [MvPolynomial.aeval_monomial]
        by_cases hs0 : s = 0
        · subst hs0; simp
        · obtain ⟨i, hi⟩ : ∃ i : Fin r, 0 < s i := by
            by_contra hall; push Not at hall
            apply hs0; ext j; exact Nat.eq_zero_of_le_zero (hall j)
          have hprod0 : (s.prod fun _ e => (0 : K) ^ e) = 0 := by
            rw [Finsupp.prod]
            exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi.ne') (zero_pow hi.ne')
          rw [hprod0, mul_zero, if_neg hs0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases h0s : (0 : Fin r →₀ ℕ) ∈ p.support
      · rw [if_pos h0s]
      · rw [if_neg h0s, (MvPolynomial.notMem_support_iff.mp h0s).symm]
    exact h2.symm.trans h1
  have hp_orig : p ∈ originIdeal r K := by
    rw [← pow_one (originIdeal r K), mem_originIdeal_pow_iff]
    intro s hs
    have hne0 : s ≠ 0 := fun hs0 => (MvPolynomial.mem_support_iff.mp hs) (hs0 ▸ hp0)
    obtain ⟨i, hi⟩ : ∃ i : Fin r, 0 < s i := by
      by_contra hall; push Not at hall
      apply hne0; ext j; exact Nat.eq_zero_of_le_zero (hall j)
    have hle : s i ≤ s.degree := by
      change s i ≤ s.sum (fun _ n => n)
      rw [Finsupp.sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi.ne')
    omega
  rw [← map_pow, jetMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hp_orig N

/-- `s ∉ pointIdeal p`이면 `torusTaylorHom p N s`는 `JetRing r K N`에서 가역원(unit)이다! -/
lemma isUnit_torusTaylorHom_of_not_mem_pointIdeal {r N : ℕ} (hN : 1 ≤ N)
    {p : Fin r → K} {s : StdPoly (2 * r + 1) K} (hs : s ∉ pointIdeal p) :
    IsUnit (torusTaylorHom p N s) := by
  have hc_ne : pointEval p s ≠ 0 := fun h => hs h
  set c : K := pointEval p s
  set x : JetRing r K N := torusTaylorHom p N s
  let η : JetRing r K N := c⁻¹ • x - 1
  have hη0 : jetEvalZero r K hN η = 0 := by
    dsimp only [η]
    rw [map_sub, map_smul, map_one]
    have hx_ev : jetEvalZero r K hN x = c := by
      have := congrArg (fun f => f s) (jetEvalZero_comp_torusTaylorHom (r := r) hN p)
      exact this
    rw [hx_ev, smul_eq_mul, inv_mul_cancel₀ hc_ne, sub_self]
  have hη_nil : η ^ N = 0 := jet_pow_eq_zero_of_evalZero_eq_zero hN hη0
  -- `(1 + η) * ∑ j < N, (-η)^j = 1 - (-η)^N = 1`!
  let inv_x : JetRing r K N := c⁻¹ • ∑ j ∈ Finset.range N, (-η) ^ j
  have hmul : x * inv_x = 1 := by
    have hx_eq : x = c • (1 + η) := by
      dsimp only [η]
      rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    rw [hx_eq]
    dsimp only [inv_x]
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc_ne, one_smul]
    have hgeom : ∀ m : ℕ, (1 + η) * ∑ j ∈ Finset.range m, (-η) ^ j = 1 - (-η) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, mul_add, ihm, pow_succ]
        ring
    rw [hgeom N, neg_pow, hη_nil, mul_zero, sub_zero]
  exact isUnit_iff_exists_inv.mpr ⟨inv_x, hmul⟩

/-- 국소 동치 이전: `J`가 `pointIdeal p`에서 `torusIdeal r K ⊔ span (range P)`와 같은 국소화를 가지면,
`torusTaylorHom p N`의 상에서 `J`는 정확히 `span (range (torusTaylorHom p N ∘ P))`로 매핑된다! -/
lemma torusTaylorHom_mem_span_of_loc {r N : ℕ} (hN : 1 ≤ N)
    {p : Fin r → K} (hp : ∀ i, p i ≠ 0)
    {P : Fin r → StdPoly (2 * r + 1) K}
    {J : Ideal (StdPoly (2 * r + 1) K)}
    (hloc : ∃ s ∉ pointIdeal p, ∀ x ∈ J, s * x ∈ torusIdeal r K ⊔ Ideal.span (Set.range P)) :
    ∀ x ∈ J, torusTaylorHom p N x ∈ Ideal.span (Set.range (fun a => torusTaylorHom p N (P a))) := by
  obtain ⟨s, hs_nm, hs⟩ := hloc
  obtain ⟨u, hu⟩ := isUnit_torusTaylorHom_of_not_mem_pointIdeal (r := r) hN hs_nm
  intro x hx
  have hsx := hs x hx
  rw [Submodule.mem_sup] at hsx
  rcases hsx with ⟨y, hy, z, hz, hyz⟩
  have hmap : torusTaylorHom p N s * torusTaylorHom p N x = torusTaylorHom p N z := by
    rw [← map_mul, ← hyz, map_add]
    have hy0 : torusTaylorHom p N y = 0 := torusIdeal_le_ker_torusTaylorHom hN p hp hy
    rw [hy0, zero_add]
  have hz_mem : torusTaylorHom p N z ∈ Ideal.span (Set.range (fun a => torusTaylorHom p N (P a))) := by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact Ideal.add_mem _ ha hb)
      (fun c a _ ha => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ha) hz
    rintro _ ⟨a, rfl⟩
    exact Ideal.subset_span ⟨a, rfl⟩
  have hx_eq : torusTaylorHom p N x = ↑u⁻¹ * torusTaylorHom p N z := by
    rw [← hmap, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hx_eq]
  exact Ideal.mul_mem_left _ _ hz_mem

/-- **단일 점에서의 `homPiece → JetRing` 전사성 (하향 귀납)**:
임의의 `p ∈ (K×)^r`과 `N ≥ 1`에 대해, 모든 `y : JetRing r K N`은 차수 `N - 1`인 동차 다항식
`F ∈ homPiece (2 * r + 1) K (N - 1)`의 상 `torusTaylorHom p N F = y`로 표현된다! -/
lemma torusTaylorHom_homPiece_surjective {r N : ℕ} (hN : 1 ≤ N)
    (p : Fin r → K) (hp : ∀ i, p i ≠ 0) :
    ∀ y : JetRing r K N, ∃ F : StdPoly (2 * r + 1) K,
      F.IsHomogeneous (N - 1) ∧ torusTaylorHom p N F = y := by
  intro y
  by_cases hN1 : N = 1
  · subst hN1
    let c : K := jetEvalZero r K le_rfl y
    refine ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c, ?_⟩
    obtain ⟨q, rfl⟩ := jetMk_surjective r K 1 y
    have hdiff : q - MvPolynomial.C c ∈ originIdeal r K := by
      rw [← pow_one (originIdeal r K), mem_originIdeal_pow_iff]
      intro s hs
      have hne0 : s ≠ 0 := by
        intro h0; subst h0
        have hc_eq : c = q.coeff 0 := by
          dsimp only [c]
          change MvPolynomial.aeval (fun _ : Fin r => (0 : K)) q = q.coeff 0
          conv_lhs => rw [MvPolynomial.as_sum q]
          rw [map_sum]
          have hterm : ∀ u ∈ q.support,
              MvPolynomial.aeval (fun _ : Fin r => (0 : K)) (MvPolynomial.monomial u (q.coeff u)) =
              if u = 0 then q.coeff 0 else 0 := fun u _ => by
            rw [MvPolynomial.aeval_monomial]
            by_cases hu0 : u = 0
            · subst hu0; simp
            · obtain ⟨i, hi⟩ : ∃ i : Fin r, 0 < u i := by
                by_contra hall; push Not at hall
                apply hu0; ext j; exact Nat.eq_zero_of_le_zero (hall j)
              have hprod0 : (u.prod fun _ e => (0 : K) ^ e) = 0 := by
                rw [Finsupp.prod]
                exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi.ne') (zero_pow hi.ne')
              rw [hprod0, mul_zero, if_neg hu0]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          by_cases h0q : (0 : Fin r →₀ ℕ) ∈ q.support
          · rw [if_pos h0q]
          · rw [if_neg h0q, (MvPolynomial.notMem_support_iff.mp h0q).symm]
        have hcoeff0 : (q - MvPolynomial.C c).coeff 0 = 0 := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_pos rfl, hc_eq, sub_self]
        exact (MvPolynomial.mem_support_iff.mp hs) hcoeff0
      obtain ⟨i, hi⟩ : ∃ i : Fin r, 0 < s i := by
        by_contra hall; push Not at hall
        apply hne0; ext j; exact Nat.eq_zero_of_le_zero (hall j)
      have hle : s i ≤ s.degree := by
        change s i ≤ s.sum (fun _ n => n)
        rw [Finsupp.sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi.ne')
      omega
    have hq_eq : jetMk r K 1 q = jetMk r K 1 (MvPolynomial.C c) := by
      rw [← sub_eq_zero, ← map_sub, jetMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, pow_one]
      exact hdiff
    rw [hq_eq]
    simp [torusTaylorHom, jetMk]
  · have hN2 : 2 ≤ N := by omega
    -- Linear homogeneous forms `L i = (p i)⁻¹ * X_i - Y_0` of degree 1.
    let L : Fin r → StdPoly (2 * r + 1) K :=
      fun i => MvPolynomial.C (p i)⁻¹ * MvPolynomial.X (varX r i) - MvPolynomial.X (varY0 r)
    have hL_hom : ∀ i, (L i).IsHomogeneous 1 := fun i => by
      have h1 : (MvPolynomial.C (p i)⁻¹ * MvPolynomial.X (varX r i) : StdPoly (2 * r + 1) K).IsHomogeneous 1 := by
        simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (2 * r + 1)) (p i)⁻¹).mul
          (MvPolynomial.isHomogeneous_X K (varX r i))
      exact h1.sub (MvPolynomial.isHomogeneous_X K (varY0 r))
    let t_poly (i : Fin r) : StdPoly r K :=
      ∑ j ∈ (Finset.range N).erase 0, ((j.factorial : K)⁻¹) • (MvPolynomial.X i : StdPoly r K) ^ j
    have ht_eq : ∀ i, torusTaylorHom p N (L i) = jetMk r K N (t_poly i) := fun i => by
      dsimp only [L]
      rw [map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, torusTaylorHom_varX, torusTaylorHom_varY0,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
        inv_mul_cancel₀ (hp i), one_smul]
      dsimp only [jetTruncExp, t_poly]
      rw [map_sum]
      have h0mem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr hN
      rw [← Finset.add_sum_erase _ _ h0mem]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, map_pow]
    have ht_orig : ∀ i, t_poly i ∈ originIdeal r K := fun i => by
      refine Ideal.sum_mem _ fun j hj => ?_
      have hj_pos : 1 ≤ j := by
        have hne0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        omega
      rw [MvPolynomial.smul_eq_C_mul]
      refine Ideal.mul_mem_left _ _ ?_
      have hpow : (MvPolynomial.X i : StdPoly r K) ^ j =
          (MvPolynomial.X i : StdPoly r K) ^ (j - 1) * MvPolynomial.X i := by
        rw [← pow_succ, Nat.sub_add_cancel hj_pos]
      rw [hpow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
    have ht_diff : ∀ i, t_poly i - MvPolynomial.X i ∈ (originIdeal r K) ^ 2 := fun i => by
      have h1mem : (1 : ℕ) ∈ (Finset.range N).erase 0 :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega)⟩
      have hsub : t_poly i - MvPolynomial.X i =
          ∑ j ∈ ((Finset.range N).erase 0).erase 1,
            ((j.factorial : K)⁻¹) • (MvPolynomial.X i : StdPoly r K) ^ j := by
        dsimp only [t_poly]
        rw [← Finset.add_sum_erase _ _ h1mem]
        simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_smul, add_sub_cancel_left]
      rw [hsub]
      refine Ideal.sum_mem _ fun j hj => ?_
      have hj2 : 2 ≤ j := by
        have hne1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
        have hne0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        omega
      rw [MvPolynomial.smul_eq_C_mul]
      refine Ideal.mul_mem_left _ _ ?_
      rw [MvPolynomial.X_pow_eq_monomial]
      refine monomial_mem_originIdeal_pow 1 ?_
      have hdeg : (Finsupp.single i j).degree = j := by
        change (Finsupp.single i j).sum (fun _ n => n) = j
        rw [Finsupp.sum_single_index rfl]
      omega
    -- Telescoping helper: `(t_poly i)^e - (X i)^e ∈ 𝔪_0^(e + 1)`!
    have ht_pow_diff : ∀ (i : Fin r) (e : ℕ),
        (t_poly i) ^ e - (MvPolynomial.X i : StdPoly r K) ^ e ∈ (originIdeal r K) ^ (e + 1) := by
      intro i e
      induction e with
      | zero => simp
      | succ e' ihe =>
        have hdecomp : (t_poly i) ^ (e' + 1) - (MvPolynomial.X i : StdPoly r K) ^ (e' + 1) =
            (t_poly i - MvPolynomial.X i) * (t_poly i) ^ e' +
            (MvPolynomial.X i) * ((t_poly i) ^ e' - (MvPolynomial.X i) ^ e') := by ring
        rw [hdecomp]
        refine Ideal.add_mem _ ?_ ?_
        · have hpow_t : (t_poly i) ^ e' ∈ (originIdeal r K) ^ e' :=
            Ideal.pow_mem_pow (ht_orig i) e'
          have hmul := Ideal.mul_mem_mul (ht_diff i) hpow_t
          rwa [← pow_add, show 2 + e' = e' + 1 + 1 by omega] at hmul
        · have hX_mem : (MvPolynomial.X i : StdPoly r K) ∈ (originIdeal r K) ^ 1 := by
            rw [pow_one]; exact Ideal.subset_span (Set.mem_range_self i)
          have hmul := Ideal.mul_mem_mul hX_mem ihe
          rwa [← pow_add, show 1 + (e' + 1) = e' + 1 + 1 by omega] at hmul
    -- Product helper: `∏ i, (t_poly i)^(s i) - monomial s 1 ∈ 𝔪_0^(s.degree + 1)`!
    have ht_prod_diff : ∀ s : Fin r →₀ ℕ,
        (∏ i : Fin r, (t_poly i) ^ (s i)) - MvPolynomial.monomial s (1 : K) ∈
          (originIdeal r K) ^ (s.degree + 1) := by
      intro s
      have hmon_eq : MvPolynomial.monomial s (1 : K) = ∏ i : Fin r, (MvPolynomial.X i : StdPoly r K) ^ (s i) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [hmon_eq]
      have hdeg_eq : s.degree = ∑ i : Fin r, s i := by
        change s.sum (fun _ n => n) = _
        exact Finsupp.sum_fintype _ _ (fun _ => rfl)
      rw [hdeg_eq]
      suffices hT : ∀ T : Finset (Fin r),
          (∏ i ∈ T, (t_poly i) ^ (s i)) - (∏ i ∈ T, (MvPolynomial.X i : StdPoly r K) ^ (s i)) ∈
            (originIdeal r K) ^ ((∑ i ∈ T, s i) + 1) from hT Finset.univ
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ihT =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
        have hdecomp : (t_poly a) ^ (s a) * (∏ i ∈ T, (t_poly i) ^ (s i)) -
            (MvPolynomial.X a) ^ (s a) * (∏ i ∈ T, (MvPolynomial.X i) ^ (s i)) =
            ((t_poly a) ^ (s a) - (MvPolynomial.X a) ^ (s a)) * (∏ i ∈ T, (t_poly i) ^ (s i)) +
            (MvPolynomial.X a) ^ (s a) *
              ((∏ i ∈ T, (t_poly i) ^ (s i)) - (∏ i ∈ T, (MvPolynomial.X i) ^ (s i))) := by ring
        rw [hdecomp]
        have hprod_t : ∀ U : Finset (Fin r), (∏ i ∈ U, (t_poly i) ^ (s i)) ∈ (originIdeal r K) ^ (∑ i ∈ U, s i) := by
          intro U
          induction U using Finset.induction_on with
          | empty => simp
          | insert b U hb ihU =>
            rw [Finset.prod_insert hb, Finset.sum_insert hb, pow_add]
            exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ht_orig b) (s b)) ihU
        refine Ideal.add_mem _ ?_ ?_
        · have h1 := Ideal.mul_mem_mul (ht_pow_diff a (s a)) (hprod_t T)
          rwa [← pow_add, show s a + 1 + ∑ i ∈ T, s i = s a + ∑ i ∈ T, s i + 1 by omega] at h1
        · have hXa : (MvPolynomial.X a : StdPoly r K) ^ (s a) ∈ (originIdeal r K) ^ (s a) :=
            Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self a)) (s a)
          have h2 := Ideal.mul_mem_mul hXa ihT
          rwa [← pow_add, show s a + (∑ i ∈ T, s i + 1) = s a + ∑ i ∈ T, s i + 1 by omega] at h2
    -- Downward induction on `d ≤ N`: every `q ∈ 𝔪_0^(N - d)` is hit by `homPiece (N - 1)`!
    suffices hind : ∀ d ≤ N, ∀ q ∈ (originIdeal r K) ^ (N - d),
        ∃ F : StdPoly (2 * r + 1) K, F.IsHomogeneous (N - 1) ∧
          torusTaylorHom p N F = jetMk r K N q by
      obtain ⟨q, rfl⟩ := jetMk_surjective r K N y
      exact hind N le_rfl q (by simp)
    intro d
    induction d with
    | zero =>
      intro _ q hq
      refine ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
      rw [map_zero]
      symm
      rw [jetMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      simpa using hq
    | succ d' ihd =>
      intro hd q hq
      let m := N - (d' + 1)
      have hm_lt : m < N := by omega
      have hsucc_m : m + 1 = N - d' := by omega
      let S_m := q.support.filter (fun s : Fin r →₀ ℕ => s.degree = m)
      -- Leading homogeneous lift in `StdPoly (2 * r + 1) K` of degree `N - 1`:
      let F_lead : StdPoly (2 * r + 1) K :=
        ∑ s ∈ S_m, MvPolynomial.C (q.coeff s) *
          (∏ i : Fin r, (L i) ^ (s i)) * (MvPolynomial.X (varY0 r)) ^ (N - 1 - m)
      have hF_lead_hom : F_lead.IsHomogeneous (N - 1) := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
        have hs_deg : s.degree = m := (Finset.mem_filter.mp hs).2
        have hprod_hom : (∏ i : Fin r, (L i) ^ (s i)).IsHomogeneous m := by
          rw [← hs_deg]
          have hsum_deg : s.degree = ∑ i : Fin r, s i := by
            change s.sum (fun _ n => n) = _; exact Finsupp.sum_fintype _ _ (fun _ => rfl)
          rw [hsum_deg]
          suffices hU : ∀ U : Finset (Fin r), (∏ i ∈ U, (L i) ^ (s i)).IsHomogeneous (∑ i ∈ U, s i) from hU Finset.univ
          intro U
          induction U using Finset.induction_on with
          | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (2 * r + 1)) K
          | insert a U ha ihU =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            have hLa : ((L a) ^ (s a)).IsHomogeneous (s a) := by
              simpa [one_mul] using (hL_hom a).pow (s a)
            exact hLa.mul ihU
        have hY_hom : ((MvPolynomial.X (varY0 r) : StdPoly (2 * r + 1) K) ^ (N - 1 - m)).IsHomogeneous (N - 1 - m) := by
          simpa [one_mul] using (MvPolynomial.isHomogeneous_X K (varY0 r)).pow (N - 1 - m)
        have hC_hom := (MvPolynomial.isHomogeneous_C (Fin (2 * r + 1)) (q.coeff s)).mul hprod_hom
        rw [zero_add] at hC_hom
        have htot := hC_hom.mul hY_hom
        rwa [Nat.add_sub_cancel' (by omega : m ≤ N - 1)] at htot
      let q_lead : StdPoly r K :=
        ∑ s ∈ S_m, MvPolynomial.C (q.coeff s) * (∏ i : Fin r, (t_poly i) ^ (s i))
      have hF_lead_img : torusTaylorHom p N F_lead = jetMk r K N q_lead := by
        dsimp only [F_lead, q_lead]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, map_mul, map_pow, torusTaylorHom_varY0, one_pow, mul_one,
          map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_prod, map_prod]
        have hC : (algebraMap K (JetRing r K N)) (q.coeff s) = jetMk r K N (MvPolynomial.C (q.coeff s)) := by
          simp [jetMk]
        rw [hC]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, ht_eq i]
      have hrem_mem : q - q_lead ∈ (originIdeal r K) ^ (N - d') := by
        rw [← hsucc_m]
        have hq_split : q - ∑ s ∈ S_m, MvPolynomial.monomial s (q.coeff s) ∈ (originIdeal r K) ^ (m + 1) := by
          have hq_sum : q = (∑ s ∈ S_m, MvPolynomial.monomial s (q.coeff s)) +
              (∑ s ∈ q.support.filter (fun s => s.degree ≠ m), MvPolynomial.monomial s (q.coeff s)) := by
            conv_lhs => rw [MvPolynomial.as_sum q]
            exact (Finset.sum_filter_add_sum_filter_not q.support (fun s => s.degree = m) _).symm
          have hsub_eq : q - ∑ s ∈ S_m, MvPolynomial.monomial s (q.coeff s) =
              ∑ s ∈ q.support.filter (fun s => s.degree ≠ m), MvPolynomial.monomial s (q.coeff s) :=
            sub_eq_iff_eq_add'.mpr hq_sum
          rw [hsub_eq]
          refine Ideal.sum_mem _ fun s hs => ?_
          have hs_supp : s ∈ q.support := (Finset.mem_filter.mp hs).1
          have hs_ne : s.degree ≠ m := (Finset.mem_filter.mp hs).2
          have hs_ge : m ≤ s.degree := (mem_originIdeal_pow_iff q).mp hq s hs_supp
          exact monomial_mem_originIdeal_pow (q.coeff s) (by omega)
        have hlead_diff : (∑ s ∈ S_m, MvPolynomial.monomial s (q.coeff s)) - q_lead ∈ (originIdeal r K) ^ (m + 1) := by
          dsimp only [q_lead]
          rw [← Finset.sum_sub_distrib]
          refine Ideal.sum_mem _ fun s hs => ?_
          have hs_deg : s.degree = m := (Finset.mem_filter.mp hs).2
          have hfac : MvPolynomial.monomial s (q.coeff s) -
              MvPolynomial.C (q.coeff s) * (∏ i : Fin r, (t_poly i) ^ (s i)) =
              -(MvPolynomial.C (q.coeff s) *
                ((∏ i : Fin r, (t_poly i) ^ (s i)) - MvPolynomial.monomial s 1)) := by
            have hmon1 : MvPolynomial.monomial s (q.coeff s) =
                MvPolynomial.C (q.coeff s) * MvPolynomial.monomial s 1 := by
              rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
            rw [hmon1]; ring
          rw [hfac]
          refine Submodule.neg_mem _ (Ideal.mul_mem_left _ _ ?_)
          simpa [hs_deg] using ht_prod_diff s
        have hsum := Ideal.add_mem _ hq_split hlead_diff
        simpa [sub_add_sub_cancel] using hsum
      obtain ⟨F_rem, hF_rem_hom, hF_rem_img⟩ := ihd (by omega) (q - q_lead) hrem_mem
      refine ⟨F_lead + F_rem, hF_lead_hom.add hF_rem_hom, ?_⟩
      rw [map_add, hF_lead_img, hF_rem_img, ← map_add, add_sub_cancel]

/-- **다중 점에서의 `homPiece → ∏ β, JetRing` 전사성 (라그랑주 범프 + 단일 점 전사성)**:
서로 다른 `L`개의 점 `pts : Fin L → (Fin r → K)` (`∀ β i, pts β i ≠ 0`)과 `N ≥ 1`, `d ≥ N * L`에 대해,
동차 다항식 공간 `homPiece (2 * r + 1) K d`에서 `∏ β : Fin L, JetRing r K N`으로의 평가 사상은 전사이다! -/
lemma torusTaylor_pi_surjective {r L N d : ℕ} (hN : 1 ≤ N) (hd : N * L ≤ d)
    (pts : Fin L → (Fin r → K)) (hinj : Function.Injective pts)
    (hnz : ∀ β i, pts β i ≠ 0) :
    ∀ v : Fin L → JetRing r K N, ∃ F : StdPoly (2 * r + 1) K,
      F.IsHomogeneous d ∧ ∀ β : Fin L, torusTaylorHom (pts β) N F = v β := by
  intro v
  cases L with
  | zero =>
    exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, fun β => Fin.elim0 β⟩
  | succ L' =>
    -- For each `β : Fin (L' + 1)`, build Lagrange bump `E β` of degree `N * L'`!
    have hsep : ∀ β γ : Fin (L' + 1), γ ≠ β → ∃ i : Fin r, pts γ i ≠ pts β i := by
      intro β γ hne
      by_contra hall; push Not at hall
      exact hne (hinj (funext hall))
    let sepIdx (β γ : Fin (L' + 1)) (h : γ ≠ β) : Fin r := (hsep β γ h).choose
    have hsepIdx : ∀ β γ (h : γ ≠ β), pts γ (sepIdx β γ h) ≠ pts β (sepIdx β γ h) :=
      fun β γ h => (hsep β γ h).choose_spec
    let linFactor (β γ : Fin (L' + 1)) (h : γ ≠ β) : StdPoly (2 * r + 1) K :=
      MvPolynomial.X (varX r (sepIdx β γ h)) - MvPolynomial.C (pts γ (sepIdx β γ h)) * MvPolynomial.X (varY0 r)
    have hlin_hom : ∀ β γ (h : γ ≠ β), (linFactor β γ h).IsHomogeneous 1 := fun β γ h => by
      have h2 : (MvPolynomial.C (pts γ (sepIdx β γ h)) * MvPolynomial.X (varY0 r) : StdPoly (2 * r + 1) K).IsHomogeneous 1 := by
        simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (2 * r + 1)) _).mul
          (MvPolynomial.isHomogeneous_X K (varY0 r))
      exact (MvPolynomial.isHomogeneous_X K _).sub h2
    -- For each `β`, construct `F_β` homogeneous of degree `d` hitting `v β` at `β` and `0` at `γ ≠ β`!
    have hterm : ∀ β : Fin (L' + 1), ∃ F_β : StdPoly (2 * r + 1) K,
        F_β.IsHomogeneous d ∧
        (torusTaylorHom (pts β) N F_β = v β) ∧
        (∀ γ : Fin (L' + 1), γ ≠ β → torusTaylorHom (pts γ) N F_β = 0) := by
      intro β
      let E : StdPoly (2 * r + 1) K :=
        ∏ γ ∈ (Finset.univ.erase β).attach,
          (linFactor β γ.val (Finset.mem_erase.mp γ.property).1) ^ N
      have hE_hom : E.IsHomogeneous (N * L') := by
        have hcard : ((Finset.univ.erase β).attach).card = L' := by
          rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_univ β), Finset.card_univ, Fintype.card_fin]
          omega
        suffices hU : ∀ U : Finset { γ : Fin (L' + 1) // γ ∈ Finset.univ.erase β },
            (∏ γ ∈ U, (linFactor β γ.val (Finset.mem_erase.mp γ.property).1) ^ N).IsHomogeneous (N * U.card) by
          simpa [E, hcard] using hU (Finset.univ.erase β).attach
        intro U
        induction U using Finset.induction_on with
        | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (2 * r + 1)) K
        | insert a U ha ihU =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_add, mul_one, add_comm (N * U.card) N]
          have h1 : ((linFactor β a.val (Finset.mem_erase.mp a.property).1) ^ N).IsHomogeneous N := by
            simpa [one_mul] using (hlin_hom β a.val (Finset.mem_erase.mp a.property).1).pow N
          exact h1.mul ihU
      have hE_not_mem : E ∉ pointIdeal (pts β) := by
        intro hmem
        rw [pointIdeal, RingHom.mem_ker] at hmem
        change pointEval (pts β) E = 0 at hmem
        dsimp only [E] at hmem
        rw [map_prod, Finset.prod_eq_zero_iff] at hmem
        rcases hmem with ⟨⟨γ, hγ⟩, _, h0⟩
        rw [map_pow, pow_eq_zero_iff (by omega : N ≠ 0)] at h0
        have hne : γ ≠ β := (Finset.mem_erase.mp hγ).1
        have hev : pointEval (pts β) (linFactor β γ hne) =
            pts β (sepIdx β γ hne) - pts γ (sepIdx β γ hne) := by
          dsimp only [linFactor, pointEval, varX, varY0]
          rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
          have h0x : ¬ ((sepIdx β γ hne).val + 1 = 0) := by omega
          have hle : (sepIdx β γ hne).val + 1 ≤ r := (sepIdx β γ hne).isLt
          rw [dif_neg h0x, dif_pos hle, dif_pos rfl]
          have hfin : (⟨(sepIdx β γ hne).val + 1 - 1, by omega⟩ : Fin r) = sepIdx β γ hne :=
            Fin.ext (by simp)
          rw [hfin]
          simp
        rw [hev, sub_eq_zero] at h0
        exact hsepIdx β γ hne h0.symm
      obtain ⟨u, hu⟩ := isUnit_torusTaylorHom_of_not_mem_pointIdeal (r := r) hN hE_not_mem
      have hE_zero : ∀ γ : Fin (L' + 1), γ ≠ β → torusTaylorHom (pts γ) N E = 0 := fun γ hne => by
        dsimp only [E]
        rw [map_prod]
        refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨γ, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ γ⟩⟩) ?_
        rw [map_pow]
        refine jet_pow_eq_zero_of_evalZero_eq_zero hN ?_
        have hcomp := congrArg (fun f => f (linFactor β γ hne))
          (jetEvalZero_comp_torusTaylorHom (r := r) hN (pts γ))
        change jetEvalZero r K hN (torusTaylorHom (pts γ) N (linFactor β γ hne)) =
          pointEval (pts γ) (linFactor β γ hne) at hcomp
        rw [hcomp]
        dsimp only [linFactor, pointEval, varX, varY0]
        rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        have h0x : ¬ ((sepIdx β γ hne).val + 1 = 0) := by omega
        have hle : (sepIdx β γ hne).val + 1 ≤ r := (sepIdx β γ hne).isLt
        rw [dif_neg h0x, dif_pos hle, dif_pos rfl]
        have hfin : (⟨(sepIdx β γ hne).val + 1 - 1, by omega⟩ : Fin r) = sepIdx β γ hne :=
          Fin.ext (by simp)
        rw [hfin]
        simp
      obtain ⟨G, hG_hom, hG_img⟩ := torusTaylorHom_homPiece_surjective hN (pts β) (hnz β) (↑u⁻¹ * v β)
      let pad := d - (N * L' + (N - 1))
      have hdeg_sum : N * L' + (N - 1) + pad = d := by
        dsimp only [pad]
        have : N * L' + (N - 1) ≤ N * (L' + 1) := by rw [mul_add, mul_one]; omega
        omega
      let F_β : StdPoly (2 * r + 1) K := E * G * (MvPolynomial.X (varY0 r)) ^ pad
      refine ⟨F_β, ?_, ?_, ?_⟩
      · have h1 := (hE_hom.mul hG_hom).mul (by simpa [one_mul] using (MvPolynomial.isHomogeneous_X K (varY0 r)).pow pad)
        rwa [hdeg_sum] at h1
      · dsimp only [F_β]
        rw [map_mul, map_mul, map_pow, torusTaylorHom_varY0, one_pow, mul_one, ← hu, hG_img,
          ← mul_assoc, Units.mul_inv, one_mul]
      · intro γ hne
        dsimp only [F_β]
        rw [map_mul, map_mul, hE_zero γ hne, zero_mul, zero_mul]
    choose F_β hF_hom hF_self hF_other using hterm
    refine ⟨∑ β : Fin (L' + 1), F_β β,
      MvPolynomial.IsHomogeneous.sum _ _ _ (fun β _ => hF_hom β), fun γ => ?_⟩
    rw [map_sum]
    have hterms : ∀ β : Fin (L' + 1), torusTaylorHom (pts γ) N (F_β β) =
        if β = γ then v γ else 0 := fun β => by
      by_cases h : β = γ
      · subst h; rw [if_pos rfl, hF_self β]
      · rw [if_neg h, hF_other β γ (Ne.symm h)]
    simp [hterms]

/-! ## 3. 영차원 가중 중복도 토러스 Bézout 정리 (`zero_dim_bezout_torus_weighted_mult`) -/

/-- 초등 `ℕ` 극한 보조정리: 모든 `k ≥ 1`에 대해 `A * k^r ≤ B * (k + r)^r`이면 `A ≤ B`! -/
lemma le_of_mul_pow_le_mul_add_pow {A B r : ℕ}
    (h : ∀ k : ℕ, 1 ≤ k → A * k ^ r ≤ B * (k + r) ^ r) : A ≤ B := by
  by_contra hgt; push Not at hgt
  have hAB : B + 1 ≤ A := hgt
  -- First show `(k + r)^r ≤ k^r + k^(r - 1) * (1 + r)^r` for all `k ≥ 1`!
  have hbin : ∀ k : ℕ, 1 ≤ k → (k + r) ^ r ≤ k ^ r + k ^ (r - 1) * (1 + r) ^ r := by
    intro k hk
    cases r with
    | zero => simp
    | succ r' =>
      rw [add_pow]
      have hmem : r' + 1 ∈ Finset.range (r' + 1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
      rw [← Finset.add_sum_erase _ _ hmem]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.add_sub_cancel, Nat.cast_one]
      refine Nat.add_le_add_left ?_ (k ^ (r' + 1))
      have hterm_le : ∀ j ∈ (Finset.range (r' + 1 + 1)).erase (r' + 1),
          k ^ j * (r' + 1) ^ (r' + 1 - j) * (r' + 1).choose j ≤
            k ^ r' * (1 ^ j * (r' + 1) ^ (r' + 1 - j) * (r' + 1).choose j) := fun j hj => by
        have hj_lt : j < r' + 1 := by
          have h1 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
          have h2 := (Finset.mem_erase.mp hj).1
          omega
        simp only [one_pow, one_mul]
        have hk_pow : k ^ j ≤ k ^ r' := Nat.pow_le_pow_right hk (by omega)
        calc k ^ j * (r' + 1) ^ (r' + 1 - j) * (r' + 1).choose j
            = k ^ j * ((r' + 1) ^ (r' + 1 - j) * (r' + 1).choose j) := by ring
          _ ≤ k ^ r' * ((r' + 1) ^ (r' + 1 - j) * (r' + 1).choose j) := Nat.mul_le_mul_right _ hk_pow
      calc ∑ j ∈ (Finset.range (r' + 1 + 1)).erase (r' + 1),
              k ^ j * (r' + 1) ^ (r' + 1 - j) * (r' + 1).choose j
          ≤ ∑ j ∈ (Finset.range (r' + 1 + 1)).erase (r' + 1),
              k ^ r' * (1 ^ j * (r' + 1) ^ (r' + 1 - j) * (r' + 1).choose j) := Finset.sum_le_sum hterm_le
        _ = k ^ r' * ∑ j ∈ (Finset.range (r' + 1 + 1)).erase (r' + 1),
              1 ^ j * (r' + 1) ^ (r' + 1 - j) * (r' + 1).choose j := (Finset.mul_sum _ _ _).symm
        _ ≤ k ^ r' * ∑ j ∈ Finset.range (r' + 1 + 1),
              1 ^ j * (r' + 1) ^ (r' + 1 - j) * (r' + 1).choose j :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
        _ = k ^ r' * (1 + (r' + 1)) ^ (r' + 1) := by
            congr 1; simpa using (add_pow (1 : ℕ) (r' + 1) (r' + 1)).symm
  cases r with
  | zero =>
    have h1 := h 1 le_rfl
    simp at h1; omega
  | succ r' =>
    let k : ℕ := B * (1 + (r' + 1)) ^ (r' + 1) + 1
    have hk1 : 1 ≤ k := by omega
    have hstep := h k hk1
    have hstep2 : (B + 1) * k ^ (r' + 1) ≤ B * (k ^ (r' + 1) + k ^ r' * (1 + (r' + 1)) ^ (r' + 1)) :=
      le_trans (Nat.mul_le_mul_right _ hAB) (le_trans hstep (Nat.mul_le_mul_left B (hbin k hk1)))
    have hcancel : k ^ (r' + 1) ≤ B * (1 + (r' + 1)) ^ (r' + 1) * k ^ r' := by
      have : B * k ^ (r' + 1) + k ^ (r' + 1) ≤
          B * k ^ (r' + 1) + B * (1 + (r' + 1)) ^ (r' + 1) * k ^ r' := by
        linarith [hstep2]
      omega
    have hk_pow : k ^ (r' + 1) = k * k ^ r' := by rw [pow_succ, mul_comm]
    rw [hk_pow] at hcancel
    have hk_pos : 0 < k ^ r' := pow_pos (by omega) r'
    have hle : k ≤ B * (1 + (r' + 1)) ^ (r' + 1) := Nat.le_of_mul_le_mul_right hcancel hk_pos
    omega

/-- **핵심 정리 39B.1 (영차원 가중 중복도 토러스 Bézout 정리 — `zero_dim_bezout_torus_weighted_mult`)**:
`r ≥ 1`, `M ≥ 1`, `L`개의 서로 다른 점 `pts : Fin L → (Fin r → K)` (`∀ β i, pts β i ≠ 0`),
`r`개의 동차 다항식 `P : Fin r → StdPoly (2 * r + 1) K` (차수 `degP a ≤ D`)가 다음을 만족할 때:
1. (비퇴화 조건 `havoid`): 각 `a : Fin r`와 `β : Fin L`에서, `torusIdeal r K + (P_0, ..., P_{a-1})`을
   포함하고 `pointIdeal (pts β)`에 포함되는 소아이디얼은 `P a`를 포함하지 않는다.
2. (가중/전차수 소멸 조건 `hvan`): 모든 `k ≥ 1`, 모든 `β : Fin L`, 모든 `a : Fin r`에 대해,
   `torusTaylorHom (pts β) (k * M) (P a)`는 (선형 좌표변환 `A_β ∈ GL_r(K)` 아래에서)
   - `isFull = true`이면 `(originIdeal r K)^M`의 상에 속하고 (`t = r`),
   - `isFull = false`이면 `weightedIdeal r hr K M`의 상에 속한다 (`t = r - 1`).
그러면:
$$L \cdot M^t \le 2^r \cdot D^r!$$ -/
theorem zero_dim_bezout_torus_weighted_mult {r L D M : ℕ} (hr : 0 < r) (hM : 1 ≤ M)
    (isFull : Bool)
    (pts : Fin L → (Fin r → K)) (hinj : Function.Injective pts)
    (hnz : ∀ β i, pts β i ≠ 0)
    (P : Fin r → StdPoly (2 * r + 1) K) (degP : Fin r → ℕ)
    (hP_hom : ∀ a, (P a).IsHomogeneous (degP a))
    (hP_deg : ∀ a, degP a ≤ D)
    (hreg_loc : ∀ a : Fin r, ∀ β : Fin L, ∀ x : StdPoly (2 * r + 1) K,
      (∃ t ∉ pointIdeal (pts β), t * (x * P a) ∈
        torusIdeal r K ⊔ Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = P b }) →
      ∃ s ∉ pointIdeal (pts β), s * x ∈
        torusIdeal r K ⊔ Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = P b })
    (hvan : ∀ k : ℕ, 1 ≤ k → ∀ β : Fin L,
      ∃ (A : Matrix (Fin r) (Fin r) K) (hA : IsUnit A.det),
      ∀ a : Fin r, ∃ p : StdPoly r K,
        jetMk r K (k * M) p = torusTaylorHom (pts β) (k * M) (P a) ∧
        if isFull then p ∈ (originIdeal r K) ^ M
        else (linearCoordEquiv A hA) p ∈ weightedIdeal r hr K M) :
    let t := if isFull then r else r - 1
    L * M ^ t ≤ 2 ^ r * D ^ r := by
  intro t
  -- Step 1: Apply `bezout_hilbert_bound_torus` ONCE to `M_pts = Finset.univ.image (fun β => pointIdeal (pts β))`!
  let M_pts : Finset (Ideal (StdPoly (2 * r + 1) K)) :=
    Finset.univ.image (fun β : Fin L => pointIdeal (pts β))
  have hM_prime : ∀ 𝔪 ∈ M_pts, 𝔪.IsPrime := fun 𝔪 h𝔪 => by
    rcases Finset.mem_image.mp h𝔪 with ⟨β, _, rfl⟩
    exact pointIdeal_isPrime (pts β)
  have hreg_M : ∀ a : Fin r, ∀ 𝔪 ∈ M_pts, ∀ x : StdPoly (2 * r + 1) K,
      (∃ t ∉ 𝔪, t * (x * P a) ∈
        torusIdeal r K ⊔ Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = P b }) →
      ∃ s ∉ 𝔪, s * x ∈
        torusIdeal r K ⊔ Ideal.span { q | ∃ b : Fin r, b.val < a.val ∧ q = P b } := fun a 𝔪 h𝔪 x hx => by
    rcases Finset.mem_image.mp h𝔪 with ⟨β, _, rfl⟩
    exact hreg_loc a β x hx
  obtain ⟨J_r, d₀, _, _, hloc_M, hH_bound⟩ :=
    bezout_hilbert_bound_torus P degP hP_hom hP_deg M_pts hM_prime hreg_M
  -- Step 2: For every `k ≥ 1`, prove `L * M^t * k^r ≤ (2^r * D^r) * (k + r)^r`, then apply `le_of_mul_pow_le_mul_add_pow`!
  refine le_of_mul_pow_le_mul_add_pow (r := r) fun k hk => ?_
  let N := k * M
  have hN : 1 ≤ N := Nat.mul_pos hk hM
  -- For each `β`, let `Q β = span (range (torusTaylorHom (pts β) N ∘ P)) ⊆ JetRing r K N`.
  let Q (β : Fin L) : Ideal (JetRing r K N) :=
    Ideal.span (Set.range (fun a : Fin r => torusTaylorHom (pts β) N (P a)))
  -- Step 2a: Sum of local colengths `∑ β, finrank K (JetRing / Q β) ≤ 2^r * D^r`!
  have hsum_le : ∑ β : Fin L, Module.finrank K (JetRing r K N ⧸ Q β) ≤ 2 ^ r * D ^ r := by
    let d := max d₀ (N * L)
    let Φ : homPiece (2 * r + 1) K d →ₗ[K] (∀ β : Fin L, JetRing r K N ⧸ Q β) :=
      { toFun := fun F β => Ideal.Quotient.mkₐ K (Q β) (torusTaylorHom (pts β) N F.val)
        map_add' := fun F G => funext fun β => by
          change Ideal.Quotient.mkₐ K (Q β) (torusTaylorHom (pts β) N (F.val + G.val)) = _
          rw [map_add, map_add]; rfl
        map_smul' := fun c F => funext fun β => by
          change Ideal.Quotient.mkₐ K (Q β) (torusTaylorHom (pts β) N (c • F.val)) = _
          rw [map_smul, map_smul]; rfl }
    have hΦ_surj : Function.Surjective Φ := by
      intro w
      have hlift : ∀ β : Fin L, ∃ y : JetRing r K N, Ideal.Quotient.mk (Q β) y = w β :=
        fun β => Ideal.Quotient.mk_surjective (w β)
      choose v hv using hlift
      obtain ⟨F, hF_hom, hF_img⟩ := torusTaylor_pi_surjective hN (le_max_right d₀ (N * L)) pts hinj hnz v
      refine ⟨⟨F, hF_hom⟩, funext fun β => ?_⟩
      change Ideal.Quotient.mk (Q β) (torusTaylorHom (pts β) N F) = w β
      rw [hF_img β, hv β]
    have hker_le : idealPiece J_r d ≤ LinearMap.ker Φ := by
      rintro ⟨F, hF_hom⟩ hF_mem
      rw [mem_idealPiece] at hF_mem
      rw [LinearMap.mem_ker]
      funext β
      change Ideal.Quotient.mk (Q β) (torusTaylorHom (pts β) N F) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hloc_β := hloc_M (pointIdeal (pts β)) (Finset.mem_image_of_mem _ (Finset.mem_univ β))
      exact torusTaylorHom_mem_span_of_loc hN (hnz β) hloc_β F hF_mem
    -- Factor `Φ` through `homPiece (2 * r + 1) K d ⧸ idealPiece J_r d`!
    let Φ_bar : (homPiece (2 * r + 1) K d ⧸ idealPiece J_r d) →ₗ[K] (∀ β : Fin L, JetRing r K N ⧸ Q β) :=
      Submodule.liftQ (idealPiece J_r d) Φ hker_le
    have hΦ_bar_surj : Function.Surjective Φ_bar := by
      intro w
      obtain ⟨F, rfl⟩ := hΦ_surj w
      exact ⟨Submodule.Quotient.mk F, rfl⟩
    have hfin_le := LinearMap.finrank_range_le Φ_bar
    rw [LinearMap.range_eq_top.mpr hΦ_bar_surj, finrank_top, Module.finrank_pi_fintype] at hfin_le
    exact le_trans hfin_le (hH_bound d (le_max_left d₀ (N * L)))
  -- Step 2b: Apply `jet_colength_weighted_ge` at each `β : Fin L` and sum!
  have hpoint_ge : ∀ β : Fin L,
      M ^ t * k ^ r ≤ Module.finrank K (JetRing r K N ⧸ Q β) * (k + r) ^ r := fun β => by
    obtain ⟨A, hA, hvan_β⟩ := hvan k hk β
    exact jet_colength_weighted_ge hr hM isFull A hA
      (fun a => torusTaylorHom (pts β) N (P a)) hvan_β
  calc (L * M ^ t) * k ^ r
      = ∑ _β : Fin L, M ^ t * k ^ r := by simp [mul_assoc]
    _ ≤ ∑ β : Fin L, Module.finrank K (JetRing r K N ⧸ Q β) * (k + r) ^ r :=
        Finset.sum_le_sum fun β _ => hpoint_ge β
    _ = (∑ β : Fin L, Module.finrank K (JetRing r K N ⧸ Q β)) * (k + r) ^ r :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 ^ r * D ^ r) * (k + r) ^ r := Nat.mul_le_mul_right _ hsum_le

end TorusTaylor

/-! ## 4. Cauchy–Binet 최대 소행렬식 & 유한 동종사상 파이버 개수 -/

section CauchyBinetAndIsogeny

/-- 순증가 함수 `f : Fin r → Fin n`의 집합. -/
def strictMonoFinset (r n : ℕ) : Finset (Fin r → Fin n) :=
  Finset.univ.filter StrictMono

/-- `strictMonoFinset r n`의 크기는 `≤ 2^n`이다 (이미지 단사성). -/
lemma card_strictMonoFinset_le_two_pow (r n : ℕ) :
    (strictMonoFinset r n).card ≤ 2 ^ n := by
  let toSub : (Fin r → Fin n) → Finset (Fin n) := fun f => Finset.univ.image f
  have hinj : Set.InjOn toSub (strictMonoFinset r n : Set (Fin r → Fin n)) := by
    intro f hf g hg hfg
    have hf_sm : StrictMono f := (Finset.mem_filter.mp hf).2
    have hg_sm : StrictMono g := (Finset.mem_filter.mp hg).2
    -- Two strictly monotone functions `Fin r → Fin n` with the same image are equal!
    have hcard_f : (Finset.univ.image f).card = r := by
      rw [Finset.card_image_of_injective _ hf_sm.injective, Finset.card_univ, Fintype.card_fin]
    have hf_eq : f = ⇑((Finset.univ.image f).orderEmbOfFin hcard_f) :=
      Finset.orderEmbOfFin_unique hcard_f (fun k => Finset.mem_image_of_mem f (Finset.mem_univ k)) hf_sm
    have hcard_g : (Finset.univ.image g).card = r := by
      rw [Finset.card_image_of_injective _ hg_sm.injective, Finset.card_univ, Fintype.card_fin]
    have hg_eq : g = ⇑((Finset.univ.image g).orderEmbOfFin hcard_g) :=
      Finset.orderEmbOfFin_unique hcard_g (fun k => Finset.mem_image_of_mem g (Finset.mem_univ k)) hg_sm
    have hset : Finset.univ.image f = Finset.univ.image g := hfg
    have hgeneral : ∀ (s₁ s₂ : Finset (Fin n)) (hs : s₁ = s₂) (h1 : s₁.card = r) (h2 : s₂.card = r),
        ⇑(s₁.orderEmbOfFin h1) = ⇑(s₂.orderEmbOfFin h2) := by
      rintro s _ rfl h1 h2; rfl
    rw [hf_eq, hg_eq]
    exact hgeneral _ _ hset hcard_f hcard_g
  have hsub : (strictMonoFinset r n).image toSub ⊆ (Finset.univ : Finset (Fin n)).powerset := fun s _ =>
    Finset.mem_powerset.mpr (Finset.subset_univ s)
  calc (strictMonoFinset r n).card
      = ((strictMonoFinset r n).image toSub).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin n)).powerset.card := Finset.card_le_card hsub
    _ = 2 ^ n := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

/-- **Cauchy–Binet 항등식**: 임의의 `r × n` 실수 행렬 `B`에 대해
$$\det(B \cdot B^T) = \sum_{f \in \mathrm{strictMonoFinset}\, r\, n} \big(\det(B.\mathrm{submatrix}\ \mathrm{id}\ f)\big)^2.$$ -/
theorem cauchy_binet_gram {r n : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) :
    (B * Bᵀ).det =
      ∑ f ∈ strictMonoFinset r n, (B.submatrix id f).det ^ 2 := by
  -- Expand `det (B * Bᵀ) = ∑ σ, sign σ * ∏ i, ∑ j, B (σ i) j * B i j`
  -- Wait: `Matrix.det_apply` is `∑ σ, sign σ * ∏ i, M (σ i) i`.
  rw [Matrix.det_apply]
  have hprod_expand : ∀ σ : Equiv.Perm (Fin r),
      (∏ i : Fin r, (B * Bᵀ) (σ i) i) =
      ∑ φ : Fin r → Fin n, (∏ i : Fin r, B (σ i) (φ i)) * (∏ i : Fin r, B i (φ i)) := fun σ => by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod_expand, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ φ : Fin r → Fin n,
      (∑ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ) • ((∏ i : Fin r, B (σ i) (φ i)) * (∏ i : Fin r, B i (φ i)))) =
      (B.submatrix id φ).det * (∏ i : Fin r, B i (φ i)) := fun φ => by
    rw [Matrix.det_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply, id_eq]
    ring
  simp_rw [hinner]
  -- Drop non-injective `φ` (two identical columns → `det = 0`)!
  let InjFuns : Finset (Fin r → Fin n) := Finset.univ.filter Function.Injective
  have hdrop : ∑ φ : Fin r → Fin n, (B.submatrix id φ).det * (∏ i : Fin r, B i (φ i)) =
      ∑ φ ∈ InjFuns, (B.submatrix id φ).det * (∏ i : Fin r, B i (φ i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective]
    have h0 : ∑ φ ∈ Finset.univ.filter (fun φ : Fin r → Fin n => ¬ Function.Injective φ),
        (B.submatrix id φ).det * (∏ i : Fin r, B i (φ i)) = 0 :=
      Finset.sum_eq_zero fun φ hφ => by
        have hnotinj : ¬ Function.Injective φ := (Finset.mem_filter.mp hφ).2
        unfold Function.Injective at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨j₁, j₂, hjeq, hjne⟩
        have hdet0 : (B.submatrix id φ).det = 0 :=
          Matrix.det_zero_of_column_eq hjne (fun i => by simp only [Matrix.submatrix_apply, id_eq, hjeq])
        rw [hdet0, zero_mul]
    rw [h0, add_zero]
  rw [hdrop]
  -- Biject `strictMonoFinset r n ×ˢ Finset.univ (Perm (Fin r))` onto `InjFuns` via `(f, τ) ↦ f ∘ τ`!
  have hbij : ∑ φ ∈ InjFuns, (B.submatrix id φ).det * (∏ i : Fin r, B i (φ i)) =
      ∑ f ∈ strictMonoFinset r n, ∑ τ : Equiv.Perm (Fin r),
        (B.submatrix id (f ∘ τ)).det * (∏ i : Fin r, B i (f (τ i))) := by
    symm
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 ∘ p.2)
      (fun p hp => by
        rcases Finset.mem_product.mp hp with ⟨hf, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hf).2.injective.comp p.2.injective⟩)
      (fun p₁ hp₁ p₂ hp₂ hcomp => by
        rcases Finset.mem_product.mp hp₁ with ⟨hf₁, _⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hf₂, _⟩
        have hsm₁ : StrictMono p₁.1 := (Finset.mem_filter.mp hf₁).2
        have hsm₂ : StrictMono p₂.1 := (Finset.mem_filter.mp hf₂).2
        have himg : Finset.univ.image p₁.1 = Finset.univ.image p₂.1 := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            refine ⟨p₂.2 (p₁.2.symm i), ?_⟩
            have h1 := congrFun hcomp (p₁.2.symm i)
            simpa using h1.symm
          · rintro ⟨i, rfl⟩
            refine ⟨p₁.2 (p₂.2.symm i), ?_⟩
            have h1 := congrFun hcomp (p₂.2.symm i)
            simpa using h1
        have hf_eq : p₁.1 = p₂.1 := by
          have hc1 : (Finset.univ.image p₁.1).card = r := by
            rw [Finset.card_image_of_injective _ hsm₁.injective, Finset.card_univ, Fintype.card_fin]
          have hc2 : (Finset.univ.image p₂.1).card = r := by
            rw [Finset.card_image_of_injective _ hsm₂.injective, Finset.card_univ, Fintype.card_fin]
          have he1 : p₁.1 = ⇑((Finset.univ.image p₁.1).orderEmbOfFin hc1) :=
            Finset.orderEmbOfFin_unique hc1 (fun k => Finset.mem_image_of_mem p₁.1 (Finset.mem_univ k)) hsm₁
          have he2 : p₂.1 = ⇑((Finset.univ.image p₂.1).orderEmbOfFin hc2) :=
            Finset.orderEmbOfFin_unique hc2 (fun k => Finset.mem_image_of_mem p₂.1 (Finset.mem_univ k)) hsm₂
          have hgeneral : ∀ (s₁ s₂ : Finset (Fin n)) (hs : s₁ = s₂) (h1 : s₁.card = r) (h2 : s₂.card = r),
              ⇑(s₁.orderEmbOfFin h1) = ⇑(s₂.orderEmbOfFin h2) := by
            rintro s _ rfl h1 h2; rfl
          rw [he1, he2]
          exact hgeneral _ _ himg hc1 hc2
        have hτ_eq : p₁.2 = p₂.2 :=
          Equiv.ext fun i => hsm₁.injective (by
            have := congrFun hcomp i
            simpa [hf_eq] using this)
        exact Prod.ext hf_eq hτ_eq)
      (fun φ hφ => by
        have hφ_inj : Function.Injective φ := (Finset.mem_filter.mp hφ).2
        let S := Finset.univ.image φ
        have hS_card : S.card = r := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
        let f : Fin r → Fin n := fun i => S.orderEmbOfFin hS_card i
        have hf_sm : StrictMono f := (S.orderEmbOfFin hS_card).strictMono
        have hmem_S : ∀ i : Fin r, ∃ j : Fin r, f j = φ i := fun i => by
          have hφi : φ i ∈ S := Finset.mem_image_of_mem φ (Finset.mem_univ i)
          have hrange : Set.range (S.orderEmbOfFin hS_card) = (S : Set (Fin n)) :=
            Finset.range_orderEmbOfFin S hS_card
          have : φ i ∈ Set.range (S.orderEmbOfFin hS_card) := by rw [hrange]; exact hφi
          exact this
        choose τfun hτfun using hmem_S
        have hτ_inj : Function.Injective τfun := fun a b hab => by
          apply hφ_inj
          rw [← hτfun a, ← hτfun b, hab]
        let τ : Equiv.Perm (Fin r) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
        refine ⟨(f, τ), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_sm⟩, Finset.mem_univ _⟩, ?_⟩
        funext i; exact hτfun i)
      (fun _ _ => rfl)
  rw [hbij]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hperm : ∀ τ : Equiv.Perm (Fin r),
      (B.submatrix id (f ∘ τ)).det = (Equiv.Perm.sign τ : ℤ) • (B.submatrix id f).det := fun τ => by
    have hsub : B.submatrix id (f ∘ τ) = (B.submatrix id f).submatrix id τ := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute', zsmul_eq_mul]
  simp_rw [hperm]
  have hpull : ∑ τ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign τ : ℤ) • (B.submatrix id f).det) * (∏ i : Fin r, B i (f (τ i))) =
      (B.submatrix id f).det * ∑ τ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign τ : ℤ) • (∏ i : Fin r, (B.submatrix id f) i (τ i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [zsmul_eq_mul, Matrix.submatrix_apply, id_eq]
    ring
  rw [hpull, sq]
  congr 1
  -- `∑ τ, sign τ * ∏ i, M i (τ i) = det Mᵀ = det M`!
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rfl

/-- **핵심 따름정리 39B.2 (최대 소행렬식 존재)**:
`r ≤ n`인 `r × n` 행렬 `B`에 대해 순증가 열선택 `f : Fin r → Fin n`이 존재하여:
$$\det(B \cdot B^T) \le 2^n \cdot \big(\det(B.\mathrm{submatrix}\ \mathrm{id}\ f)\big)^2!$$ -/
theorem exists_max_minor_sq_ge {r n : ℕ} (hrn : r ≤ n) (B : Matrix (Fin r) (Fin n) ℝ) :
    ∃ f : Fin r → Fin n, StrictMono f ∧
      (B * Bᵀ).det ≤ (2 : ℝ) ^ n * (B.submatrix id f).det ^ 2 := by
  have hne : (strictMonoFinset r n).Nonempty := by
    refine ⟨fun i : Fin r => ⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro a b hab; exact hab
  obtain ⟨f, hf_mem, hf_max⟩ :=
    Finset.exists_max_image (strictMonoFinset r n) (fun g => (B.submatrix id g).det ^ 2) hne
  refine ⟨f, (Finset.mem_filter.mp hf_mem).2, ?_⟩
  rw [cauchy_binet_gram]
  calc ∑ g ∈ strictMonoFinset r n, (B.submatrix id g).det ^ 2
      ≤ ∑ _g ∈ strictMonoFinset r n, (B.submatrix id f).det ^ 2 := Finset.sum_le_sum hf_max
    _ = ((strictMonoFinset r n).card : ℝ) * (B.submatrix id f).det ^ 2 := by simp
    _ ≤ (2 : ℝ) ^ n * (B.submatrix id f).det ^ 2 := by
        gcongr
        exact_mod_cast card_strictMonoFinset_le_two_pow r n

/-- **정수행렬 격자 지수 정리 (`exists_coset_reps_matrix_range`)**:
`A : Matrix (Fin r) (Fin r) ℤ`가 `A.det ≠ 0`을 만족할 때, `L = range (A *ᵥ ·) ≤ (Fin r → ℤ)`의
완전 잉여류 대표 집합 `T : Finset (Fin r → ℤ)`가 존재하여 `T.card = A.det.natAbs`이다! -/
theorem exists_coset_reps_matrix_range {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (hdet : A.det ≠ 0) :
    let L : AddSubgroup (Fin r → ℤ) := AddMonoidHom.range A.mulVecLin.toAddMonoidHom
    ∃ T : Finset (Fin r → ℤ),
      T.card = A.det.natAbs ∧
      (∀ x ∈ T, ∀ y ∈ T, x - y ∈ L → x = y) ∧
      (∀ z : Fin r → ℤ, ∃ t ∈ T, z - t ∈ L) := by
  intro L
  -- Step 1: `A.det • z ∈ L` for every `z : Fin r → ℤ`, so `(Fin r → ℤ) ⧸ L` is finite!
  let D : ℕ := A.det.natAbs
  have hD_pos : 0 < D := Int.natAbs_pos.mpr hdet
  have hD_mem : ∀ z : Fin r → ℤ, (D : ℤ) • z ∈ L := fun z => by
    have hmul : A *ᵥ (A.adjugate *ᵥ z) = A.det • z := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    by_cases hpos : 0 ≤ A.det
    · refine ⟨A.adjugate *ᵥ z, ?_⟩
      change A *ᵥ (A.adjugate *ᵥ z) = (D : ℤ) • z
      rw [hmul, Int.natAbs_of_nonneg hpos]
    · refine ⟨-(A.adjugate *ᵥ z), ?_⟩
      change A *ᵥ (-(A.adjugate *ᵥ z)) = (D : ℤ) • z
      rw [Matrix.mulVec_neg, hmul, ← neg_smul]
      have hneg : (D : ℤ) = -A.det := by omega
      rw [hneg]
  -- Every `z` has a representative in `Box = { w : Fin r → ℤ | ∀ i, 0 ≤ w i < D }`!
  have hfin_quot : Finite ((Fin r → ℤ) ⧸ L) := by
    let Box : Set (Fin r → ℤ) := Set.pi Set.univ (fun _ => Set.Ico (0 : ℤ) (D : ℤ))
    have hBox_fin : Box.Finite := Set.Finite.pi (fun _ => Set.finite_Ico 0 (D : ℤ))
    have hsurj : Set.SurjOn (QuotientAddGroup.mk : (Fin r → ℤ) → (Fin r → ℤ) ⧸ L) Box Set.univ := by
      intro q _
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
      let w : Fin r → ℤ := fun i => z i % (D : ℤ)
      have hw_mem : w ∈ Box := fun i _ =>
        ⟨Int.emod_nonneg (z i) (by positivity), Int.emod_lt_of_pos (z i) (by positivity)⟩
      refine ⟨w, hw_mem, ?_⟩
      rw [QuotientAddGroup.eq]
      have hdiff : -w + z = (D : ℤ) • (fun i => z i / (D : ℤ)) := by
        ext i; dsimp only [w]
        simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        have := Int.mul_ediv_add_emod (z i) (D : ℤ)
        linarith
      rw [hdiff]
      exact hD_mem (fun i => z i / (D : ℤ))
    exact Set.finite_univ_iff.mp (hBox_fin.image _ |>.subset (fun q hq => hsurj hq))
  letI : Fintype ((Fin r → ℤ) ⧸ L) := Fintype.ofFinite _
  let T : Finset (Fin r → ℤ) := Finset.univ.image (fun q : (Fin r → ℤ) ⧸ L => Quotient.out q)
  have hT_dist : ∀ x ∈ T, ∀ y ∈ T, x - y ∈ L → x = y := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨qx, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨qy, _, rfl⟩
    have hqeq : qx = qy := by
      rw [← Quotient.out_eq qx, ← Quotient.out_eq qy]
      change QuotientAddGroup.mk (Quotient.out qx) = QuotientAddGroup.mk (Quotient.out qy)
      rw [QuotientAddGroup.eq]
      have : -Quotient.out qx + Quotient.out qy = -(Quotient.out qx - Quotient.out qy) := by abel
      rw [this]; exact L.neg_mem hxy
    rw [hqeq]
  have hT_cover : ∀ z : Fin r → ℤ, ∃ t ∈ T, z - t ∈ L := by
    intro z
    let q : (Fin r → ℤ) ⧸ L := QuotientAddGroup.mk z
    refine ⟨Quotient.out q, Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩
    have hqeq : QuotientAddGroup.mk (Quotient.out q) = QuotientAddGroup.mk z := Quotient.out_eq q
    rw [QuotientAddGroup.eq] at hqeq
    have : z - Quotient.out q = -Quotient.out q + z := by abel
    rw [this]; exact hqeq
  -- Step 2: Prove `T.card = A.det.natAbs` by comparing volumes of two fundamental domains of `L_ℝ`!
  let A_R : Matrix (Fin r) (Fin r) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hA_R_det : A_R.det ≠ 0 := by
    rw [show A_R.det = (A.det : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) A).symm]
    exact Int.cast_ne_zero.mpr hdet
  have hA_cols_ind : LinearIndependent ℝ (fun j : Fin r => fun i : Fin r => A_R i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : A_R *ᵥ c = 0 := by
      ext i
      have hi := congrFun hc i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
    exact congrFun (Matrix.mulVec_injective_of_det_ne_zero hA_R_det (h0.trans (Matrix.mulVec_zero A_R).symm))
  let bA : Module.Basis (Fin r) ℝ (Fin r → ℝ) :=
    Module.Basis.mk hA_cols_ind (by
      rw [top_le_iff]
      exact Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hA_cols_ind, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin]))
  let bStd : Module.Basis (Fin r) ℝ (Fin r → ℝ) := Pi.basisFun ℝ (Fin r)
  let emb : (Fin r → ℤ) →+ (Fin r → ℝ) :=
    { toFun := fun z i => (z i : ℝ)
      map_zero' := by ext i; simp
      map_add' := fun a b => by ext i; simp }
  let L_R : AddSubgroup (Fin r → ℝ) := L.map emb
  have hLR_eq_span : L_R = (Submodule.span ℤ (Set.range bA)).toAddSubgroup := by
    ext x
    simp only [L_R, AddSubgroup.mem_map, L, AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      have hsum : emb (A *ᵥ k) = ∑ j : Fin r, k j • bA j := by
        ext i
        simp only [emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
          Finset.sum_apply, zsmul_eq_mul, bA, Module.Basis.mk_apply, A_R,
          Matrix.map_apply]
        push_cast
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      change emb (A *ᵥ k) ∈ _
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    · intro hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨k, rfl⟩
      refine ⟨A *ᵥ k, ⟨k, rfl⟩, ?_⟩
      ext i
      simp only [emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
        Finset.sum_apply, zsmul_eq_mul, bA, Module.Basis.mk_apply, A_R,
        Matrix.map_apply]
      push_cast
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- Fundamental domain 1: `ZSpan.fundamentalDomain bA` has volume `|A.det|`!
  have hfund_A : IsAddFundamentalDomain L_R (ZSpan.fundamentalDomain bA) (volume : Measure (Fin r → ℝ)) := by
    rw [hLR_eq_span]
    exact ZSpan.isAddFundamentalDomain bA volume
  have hvol_A : volume (ZSpan.fundamentalDomain bA) = ENNReal.ofReal (A.det.natAbs : ℝ) := by
    rw [ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of bA = A_Rᵀ := by
      ext j i; simp [bA, A_R]
    rw [hmat, Matrix.det_transpose, show A_R.det = (A.det : ℝ) from
      (RingHom.map_det (Int.castRingHom ℝ) A).symm]
    congr 1
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  -- Fundamental domain 2: `F_union = ⋃ t ∈ T, emb t +ᵥ ZSpan.fundamentalDomain bStd` has volume `T.card`!
  let F0 : Set (Fin r → ℝ) := ZSpan.fundamentalDomain bStd
  let F_union : Set (Fin r → ℝ) := ⋃ t ∈ T, emb t +ᵥ F0
  have hF0_meas : MeasurableSet F0 := ZSpan.fundamentalDomain_measurableSet bStd
  have hF0_vol : volume F0 = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of bStd = (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext j i; simp [bStd, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hmat, Matrix.det_one, abs_one, ENNReal.ofReal_one]
  have hZ_eq_span : (AddSubgroup.map emb ⊤ : AddSubgroup (Fin r → ℝ)) =
      (Submodule.span ℤ (Set.range bStd)).toAddSubgroup := by
    ext x
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨z, rfl⟩
      have hsum : emb z = ∑ j : Fin r, z j • bStd j := by
        ext i; simp [emb, bStd, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
    · intro hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      rcases hx with ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      ext i; simp [emb, bStd, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]
  have hfund_std : IsAddFundamentalDomain (AddSubgroup.map emb ⊤) F0 (volume : Measure (Fin r → ℝ)) := by
    rw [hZ_eq_span]; exact ZSpan.isAddFundamentalDomain bStd volume
  have hemb_inj : Function.Injective emb := fun a b h => by
    ext i; exact Int.cast_injective (congrFun h i)
  have hF_disj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → Disjoint (emb t₁ +ᵥ F0) (emb t₂ +ᵥ F0) := by
    intro t₁ _ t₂ _ hne
    rw [Set.disjoint_left]
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
    -- `emb t₁ + y₁ = emb t₂ + y₂` where `y₁, y₂ ∈ [0, 1)^r`, so `emb t₁ = emb t₂`!
    have hdiff_eq : emb (t₁ - t₂) = y₂ - y₁ := by
      ext i
      have hi := congrFun hxy i
      simp only [vadd_eq_add, Pi.add_apply, Pi.sub_apply, emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Int.cast_sub] at hi ⊢
      linarith
    have hzero : t₁ - t₂ = 0 := by
      ext i
      have hy1_i : y₁ i ∈ Set.Ico (0 : ℝ) 1 := by
        have h1 : y₁ ∈ ZSpan.fundamentalDomain bStd := hy₁
        rw [ZSpan.mem_fundamentalDomain] at h1
        exact h1 i
      have hy2_i : y₂ i ∈ Set.Ico (0 : ℝ) 1 := by
        have h2 : y₂ ∈ ZSpan.fundamentalDomain bStd := hy₂
        rw [ZSpan.mem_fundamentalDomain] at h2
        exact h2 i
      have hi : ((t₁ - t₂) i : ℝ) = y₂ i - y₁ i := congrFun hdiff_eq i
      have hlt1 : ((t₁ - t₂) i : ℝ) < 1 := by linarith [hy1_i.1, hy2_i.2]
      have hgt1 : -1 < ((t₁ - t₂) i : ℝ) := by linarith [hy1_i.2, hy2_i.1]
      have hlt_z : (t₁ - t₂) i < 1 := by exact_mod_cast hlt1
      have hgt_z : -1 < (t₁ - t₂) i := by exact_mod_cast hgt1
      simp only [Pi.zero_apply]
      omega
    exact hne (sub_eq_zero.mp hzero)
  have hfund_union : IsAddFundamentalDomain L_R F_union (volume : Measure (Fin r → ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · exact (Finset.measurableSet_biUnion T fun t _ => hF0_meas.const_vadd (emb t)).nullMeasurableSet
    · -- `∀ᵐ x, ∃ g : L_R, g +ᵥ x ∈ F_union` (in fact for EVERY `x`!)
      filter_upwards with x
      let z : Fin r → ℤ := fun i => ⌊x i⌋
      obtain ⟨t', ht'T, hzt'⟩ := hT_cover z
      refine ⟨⟨emb (-(z - t')), ⟨-(z - t'), L.neg_mem hzt', rfl⟩⟩, ?_⟩
      refine Set.mem_biUnion ht'T ?_
      refine ⟨x - emb z, ?_, ?_⟩
      · rw [ZSpan.mem_fundamentalDomain]
        intro i
        change (x i - (⌊x i⌋ : ℝ)) ∈ Set.Ico (0 : ℝ) 1
        exact ⟨sub_nonneg.mpr (Int.floor_le (x i)), sub_lt_iff_lt_add'.mpr (by linarith [Int.lt_floor_add_one (x i)])⟩
      · ext i
        change emb t' i + (x i - emb z i) = emb (-(z - t')) i + x i
        simp only [emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.neg_apply, Pi.sub_apply,
          Int.cast_neg, Int.cast_sub]
        ring
    · -- `Pairwise (AEDisjoint volume on fun g : L_R => g +ᵥ F_union)`!
      intro g₁ g₂ hne
      apply Disjoint.aedisjoint
      rw [Set.disjoint_left]
      rintro x hx₁ hx₂
      rcases hx₁ with ⟨u₁, hu₁, rfl⟩
      rcases hx₂ with ⟨u₂, hu₂, hxeq⟩
      rcases Set.mem_iUnion₂.mp hu₁ with ⟨t₁, ht₁, ⟨y₁, hy₁, rfl⟩⟩
      rcases Set.mem_iUnion₂.mp hu₂ with ⟨t₂, ht₂, ⟨y₂, hy₂, rfl⟩⟩
      rcases g₁.property with ⟨l₁, hl₁, hg₁⟩
      rcases g₂.property with ⟨l₂, hl₂, hg₂⟩
      have hdiff_eq : emb (l₁ + t₁ - (l₂ + t₂)) = y₂ - y₁ := by
        rw [map_sub, map_add, map_add, hg₁, hg₂]
        have h1 : (g₁ : Fin r → ℝ) + (emb t₁ + y₁) = (g₂ : Fin r → ℝ) + (emb t₂ + y₂) := hxeq.symm
        ext i
        have hi := congrFun h1 i
        simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
        linarith
      have hzero : l₁ + t₁ - (l₂ + t₂) = 0 := by
        ext i
        have hy1_i : y₁ i ∈ Set.Ico (0 : ℝ) 1 := by
          have h1 : y₁ ∈ ZSpan.fundamentalDomain bStd := hy₁
          rw [ZSpan.mem_fundamentalDomain] at h1
          exact h1 i
        have hy2_i : y₂ i ∈ Set.Ico (0 : ℝ) 1 := by
          have h2 : y₂ ∈ ZSpan.fundamentalDomain bStd := hy₂
          rw [ZSpan.mem_fundamentalDomain] at h2
          exact h2 i
        have hi : ((l₁ + t₁ - (l₂ + t₂)) i : ℝ) = y₂ i - y₁ i := congrFun hdiff_eq i
        have hlt1 : ((l₁ + t₁ - (l₂ + t₂)) i : ℝ) < 1 := by linarith [hy1_i.1, hy2_i.2]
        have hgt1 : -1 < ((l₁ + t₁ - (l₂ + t₂)) i : ℝ) := by linarith [hy1_i.2, hy2_i.1]
        have hlt_z : (l₁ + t₁ - (l₂ + t₂)) i < 1 := by exact_mod_cast hlt1
        have hgt_z : -1 < (l₁ + t₁ - (l₂ + t₂)) i := by exact_mod_cast hgt1
        simp only [Pi.zero_apply]
        omega
      have ht_diff : t₁ - t₂ ∈ L := by
        have : t₁ - t₂ = l₂ - l₁ := by
          ext i
          have hi := congrFun hzero i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢
          omega
        rw [this]; exact L.sub_mem hl₂ hl₁
      have ht_eq : t₁ = t₂ := hT_dist t₁ ht₁ t₂ ht₂ ht_diff
      have hl_eq : l₁ = l₂ := by
        ext i
        have hi := congrFun hzero i
        simp only [ht_eq, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi
        omega
      exact hne (Subtype.ext (by rw [← hg₁, ← hg₂, hl_eq]))
  have hvol_union : volume F_union = (T.card : ENNReal) := by
    dsimp only [F_union]
    rw [measure_biUnion_finset (fun t₁ ht₁ t₂ ht₂ hne => hF_disj t₁ ht₁ t₂ ht₂ hne)
      (fun t _ => hF0_meas.const_vadd (emb t))]
    have hterm : ∀ t ∈ T, volume (emb t +ᵥ F0) = 1 := fun t _ => by
      rw [measure_vadd, hF0_vol]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  haveI : Countable L_R := by
    have hsurj : Function.Surjective (fun l : L => (⟨emb l.val, ⟨l.val, l.property, rfl⟩⟩ : L_R)) := by
      rintro ⟨x, l, hl, rfl⟩; exact ⟨⟨l, hl⟩, rfl⟩
    exact hsurj.countable
  have hvol_eq := hfund_union.measure_eq hfund_A
  rw [hvol_union, hvol_A, ← ENNReal.ofReal_natCast T.card,
    ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at hvol_eq
  have hcard_eq : T.card = A.det.natAbs := by exact_mod_cast hvol_eq
  exact ⟨T, hcard_eq, hT_dist, hT_cover⟩

/-- **핵심 정리 39B.3 (유한 토러스 동종사상 파이버 개수 — `card_torus_isogeny_fiber_eq_natAbs_det`)**:
`r × r` 비특이 정수행렬 `A` (`A.det ≠ 0`)와 임의의 `c : Fin r → ℂ` (`∀ i, c i ≠ 0`)에 대해,
방정식 $\prod_{j=0}^{r-1} y_j^{A_{i, j}} = c_i$ ($\forall i$)의 $(\mathbb{C}^\times)^r$ 해들로 이루어진
크기 `|det A|`의 유한집합 `F`가 존재한다! -/
theorem card_torus_isogeny_fiber_eq_natAbs_det {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℤ) (hdet : A.det ≠ 0)
    (c : Fin r → ℂ) (hc : ∀ i, c i ≠ 0) :
    ∃ F : Finset (Fin r → ℂ),
      F.card = A.det.natAbs ∧
      ∀ y ∈ F, (∀ j, y j ≠ 0) ∧ ∀ i, (∏ j : Fin r, (y j) ^ (A i j)) = c i := by
  let A_C : Matrix (Fin r) (Fin r) ℂ := A.map (Int.cast : ℤ → ℂ)
  have hA_C_det : IsUnit A_C.det := by
    rw [isUnit_iff_ne_zero, show A_C.det = (A.det : ℂ) from (RingHom.map_det (Int.castRingHom ℂ) A).symm]
    exact Int.cast_ne_zero.mpr hdet
  let Ainv : Matrix (Fin r) (Fin r) ℂ := A_C⁻¹
  have hAAinv : A_C * Ainv = 1 := Matrix.mul_nonsing_inv A_C hA_C_det
  have hAinvA : Ainv * A_C = 1 := Matrix.nonsing_inv_mul A_C hA_C_det
  -- Step 1: Particular solution `y₀ j = exp ((Ainv *ᵥ (log ∘ c)) j)`!
  let w0 : Fin r → ℂ := fun i => Complex.log (c i)
  let z0 : Fin r → ℂ := Ainv *ᵥ w0
  let y0 : Fin r → ℂ := fun j => Complex.exp (z0 j)
  have hy0_nz : ∀ j, y0 j ≠ 0 := fun j => Complex.exp_ne_zero _
  have hy0_sol : ∀ i, (∏ j : Fin r, (y0 j) ^ (A i j)) = c i := fun i => by
    have hpow : ∀ j : Fin r, (y0 j) ^ (A i j) = Complex.exp ((A i j : ℂ) * z0 j) := fun j => by
      dsimp only [y0]
      rw [← Complex.exp_int_mul]
    simp_rw [hpow, ← Complex.exp_sum]
    have hsum : ∑ j : Fin r, (A i j : ℂ) * z0 j = w0 i := by
      have h1 : (A_C *ᵥ z0) i = w0 i := by
        dsimp only [z0]
        rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      simpa [A_C, Matrix.mulVec, dotProduct] using h1
    rw [hsum]
    exact Complex.exp_log (hc i)
  -- Step 2: Obtain `|det A|` distinct coset reps `T` of `(Fin r → ℤ) / range (A *ᵥ ·)`!
  obtain ⟨T, hT_card, hT_dist, _⟩ := exists_coset_reps_matrix_range A hdet
  let twopiI : ℂ := (2 : ℂ) * (Real.pi : ℂ) * Complex.I
  let toSol (t : Fin r → ℤ) : Fin r → ℂ :=
    fun j => y0 j * Complex.exp (twopiI * (Ainv *ᵥ (fun i => (t i : ℂ))) j)
  have htoSol_nz : ∀ t j, toSol t j ≠ 0 := fun t j =>
    mul_ne_zero (hy0_nz j) (Complex.exp_ne_zero _)
  have htoSol_sol : ∀ t i, (∏ j : Fin r, (toSol t j) ^ (A i j)) = c i := fun t i => by
    have hfac : ∀ j : Fin r, (toSol t j) ^ (A i j) =
        (y0 j) ^ (A i j) * Complex.exp (twopiI * ((A i j : ℂ) * (Ainv *ᵥ (fun l => (t l : ℂ))) j)) := fun j => by
      dsimp only [toSol]
      rw [mul_zpow]
      congr 1
      rw [← Complex.exp_intCast_mul]
      congr 1; ring
    simp_rw [hfac, Finset.prod_mul_distrib, hy0_sol i, ← Complex.exp_sum]
    have hsum : ∑ j : Fin r, twopiI * ((A i j : ℂ) * (Ainv *ᵥ (fun l => (t l : ℂ))) j) =
        (t i : ℂ) * twopiI := by
      rw [← Finset.mul_sum, mul_comm]
      congr 1
      have h1 : (A_C *ᵥ (Ainv *ᵥ (fun l => (t l : ℂ)))) i = (t i : ℂ) := by
        rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      simpa [A_C, Matrix.mulVec, dotProduct] using h1
    rw [hsum]
    have hexp1 : Complex.exp ((t i : ℂ) * twopiI) = 1 := by
      dsimp only [twopiI]
      simpa [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (t i)
    rw [hexp1, mul_one]
  have htoSol_inj : Set.InjOn toSol (T : Set (Fin r → ℤ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    -- From `toSol t₁ = toSol t₂`, deduce `exp(2πi * (Ainv *ᵥ (t₁ - t₂)) j) = 1`, hence `∃ k : Fin r → ℤ, Ainv *ᵥ (t₁ - t₂) = k`, so `t₁ - t₂ = A *ᵥ k`!
    have hexp_eq : ∀ j : Fin r,
        Complex.exp (twopiI * (Ainv *ᵥ (fun l => ((t₁ - t₂) l : ℂ))) j) = 1 := fun j => by
      have hj := congrFun heq j
      dsimp only [toSol] at hj
      have hj' := mul_left_cancel₀ (hy0_nz j) hj
      have hdiv : Complex.exp (twopiI * (Ainv *ᵥ (fun l => (t₁ l : ℂ))) j) *
          (Complex.exp (twopiI * (Ainv *ᵥ (fun l => (t₂ l : ℂ))) j))⁻¹ = 1 := by
        rw [hj', mul_inv_cancel₀ (Complex.exp_ne_zero _)]
      rw [← Complex.exp_neg, ← Complex.exp_add] at hdiv
      have hlin : twopiI * (Ainv *ᵥ (fun l => (t₁ l : ℂ))) j +
          -(twopiI * (Ainv *ᵥ (fun l => (t₂ l : ℂ))) j) =
          twopiI * (Ainv *ᵥ (fun l => ((t₁ - t₂) l : ℂ))) j := by
        rw [← mul_neg, ← mul_add]
        congr 1
        have hsub : (Ainv *ᵥ (fun l => (t₁ l : ℂ))) - (Ainv *ᵥ (fun l => (t₂ l : ℂ))) =
            Ainv *ᵥ (fun l => ((t₁ - t₂) l : ℂ)) := by
          rw [← Matrix.mulVec_sub]
          congr 1; ext l; simp
        have := congrFun hsub j
        simpa [sub_eq_add_neg] using this
      rwa [← hlin]
    have hex_k : ∀ j : Fin r, ∃ k : ℤ, (Ainv *ᵥ (fun l => ((t₁ - t₂) l : ℂ))) j = (k : ℂ) := fun j => by
      have h1 := Complex.exp_eq_one_iff.mp (hexp_eq j)
      rcases h1 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have htwopi_ne : twopiI ≠ 0 := by
        dsimp only [twopiI]
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      apply mul_left_cancel₀ htwopi_ne
      dsimp only [twopiI] at hk ⊢
      linear_combination hk
    choose k hk using hex_k
    have hmem_L : t₁ - t₂ ∈ AddMonoidHom.range A.mulVecLin.toAddMonoidHom := by
      refine ⟨k, ?_⟩
      ext i
      apply Int.cast_injective (α := ℂ)
      have h1 : (A_C *ᵥ (fun j => (k j : ℂ))) i = ((t₁ - t₂) i : ℂ) := by
        have hk_vec : (fun j => (k j : ℂ)) = Ainv *ᵥ (fun l => ((t₁ - t₂) l : ℂ)) :=
          funext fun j => (hk j).symm
        rw [hk_vec, Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      simpa [A_C, Matrix.mulVec, dotProduct] using h1
    exact hT_dist t₁ ht₁ t₂ ht₂ hmem_L
  refine ⟨T.image toSol, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn htoSol_inj, hT_card]
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact ⟨htoSol_nz t, htoSol_sol t⟩

end CauchyBinetAndIsogeny

end AbcResearch
