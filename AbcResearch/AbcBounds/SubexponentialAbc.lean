import Mathlib
import AbcResearch.Slab.MultiDimShearedEngine

/-!
# 모듈 60: 무조건적 전역 부다항식 `abc` 정리 (`SubexponentialAbc`)

이 모듈은 임의의 $\varepsilon > 0$에 대해 상수 $C_\varepsilon > 0$가 존재하여 모든 서로소 자연수
$a + b = c$에서
$$\log c \le C_\varepsilon \cdot \operatorname{rad}(a b c)^{\varepsilon}$$
가 성립함을 **완전히 무조건적으로** (`sorry`, `admit`, 커스텀 `axiom` 0개) 증명한다!

## 핵심 수학적 돌파구 (4개 기둥)
1. **Section 1 (`unimodular_lucas_simplex_zero_free`) — 단모듈러 루카스 절단 단체 영점 정리**:
   소수 $q$에 대해 이항 기저 위의 이동 연산자 $\delta_t c(k) = c(k + q e_t)$가 루카스 합동식에 의해
   $\mathrm{eval}(\delta_t c, j) = \mathrm{eval}(c, j + q e_t) - \mathrm{eval}(c, j) \pmod q$를
   만족함을 보이고, 단모듈러 기저 변환 $d_0 = \delta_0$, $d_t = \delta_t - \delta_{t-1}$을 통해
   최대 $q$-몫 계수 $M_{\max} \le \lfloor (D - 1)/q \rfloor$를 제거하여 **베주(Bézout) $r!$ 손실 없이**
   $L = D + q$만으로 Bohr 여과 단체 위의 비영 다항식 비소멸을 증명한다!
2. **Section 2 (`card_primes_in_band_ge`) — 초등 체비셰프 구간 소수 개수 하계**:
   Mathlib의 `Nat.four_pow_lt_mul_centralBinom`, `Nat.factorization_choose_le_log`,
   `primorial_le_four_pow`만으로 $[X / 16, X]$ 구간의 소수 개수가 $\ge \frac{X}{4 \log X}$임을 증명한다.
3. **Section 3 (`exists_prime_hit_all_buckets`) — 페예르(Fejér) 핵 소수 평균 보조정리**:
   실수 코사인 페예르 핵 $K_M(\theta) = 1 + 2 \sum_{k=1}^M (1 - \frac{k}{M+1}) \cos(2\pi k \theta) \ge 0$과
   망원 삼각합(telescoping sum)만으로, 임의의 큰 정수 집합 $H \subset [1, U]$에 대해
   $\{q h / e_0\} \bmod 1$이 $[0, 1)$의 모든 $r$등분 구간을 맞히는 소수 $q \in [X/16, X]$의 존재를 증명한다.
4. **Section 4 (`unconditional_global_subexponential_abc`) — 전역 부다항식 `abc` 및 Frey–Szpiro 따름정리**:
   최소 소인수 $p \in P_{\mathrm{dom}}$ ($p \le R^{1/3}$)에서 단일 충돌 섬유 $F$ (크기 $N + 1 \approx R^{\varepsilon/10}$)를
   추출하고 Section 1–3과 모듈 59의 무손실 $p$-진 행렬식 부치 하계(`det_rect_sheared_r_padic_val_ge`) 및
   비영 소행렬식 추출(`exists_nonzero_minor_r_dim`)을 결합하여 모순을 도출한다!
-/

namespace AbcResearch

open Nat Finset Matrix
open scoped Classical

section SubexponentialAbc

/-! ## Section 1: 단모듈러 루카스 절단 단체 영점 정리 (`unimodular_lucas_simplex_zero_free`) -/

/-- `r`차원 이항 다항식 `∏ t, C(X_t, k_t)` (`MvPolynomial (Fin r) ℚ`). -/
private noncomputable def binomPolyR (r : ℕ) (k : Fin r → ℕ) : MvPolynomial (Fin r) ℚ :=
  ∏ t : Fin r,
    (MvPolynomial.C ((k t).factorial : ℚ)⁻¹ *
      ∏ i ∈ Finset.range (k t), (MvPolynomial.X t - MvPolynomial.C (i : ℚ)))

private lemma eval_binomPolyR {r : ℕ} (k j : Fin r → ℕ) :
    MvPolynomial.eval (fun t => (j t : ℚ)) (binomPolyR r k) =
      ∏ t : Fin r, ((j t).choose (k t) : ℚ) := by
  dsimp only [binomPolyR]
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  have hdesc : ∏ i ∈ Finset.range (k t), ((j t : ℚ) - (i : ℚ)) = ((j t).descFactorial (k t) : ℚ) := by
    have hind : ∀ n : ℕ, ∏ i ∈ Finset.range n, ((j t : ℚ) - (i : ℚ)) = ((j t).descFactorial n : ℚ) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
        push_cast
        by_cases hle : n ≤ j t
        · rw [Nat.cast_sub hle]
        · have h0 : (j t).descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          have h0' : (j t).descFactorial (n + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [Nat.descFactorial_succ] at h0'
          have hzero : (j t - n) * (j t).descFactorial n = 0 := h0'
          simp [h0]
    exact hind (k t)
  have hprod : ∏ x ∈ Finset.range (k t),
      MvPolynomial.eval (fun s => (j s : ℚ)) (MvPolynomial.X t - MvPolynomial.C (x : ℚ)) =
      ∏ x ∈ Finset.range (k t), ((j t : ℚ) - (x : ℚ)) := by
    refine Finset.prod_congr rfl fun x _ => by simp
  rw [hprod, hdesc]
  have hch := Nat.descFactorial_eq_factorial_mul_choose (j t) (k t)
  have hch_q : ((j t).descFactorial (k t) : ℚ) = ((k t).factorial : ℚ) * ((j t).choose (k t) : ℚ) := by
    exact_mod_cast hch
  have hfac_ne : ((k t).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hch_q]; field_simp [hfac_ne]

private lemma totalDegree_prod_le {r : ℕ} {α : Type*} (s : Finset α)
    (f : α → MvPolynomial (Fin r) ℚ) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma totalDegree_binomPolyR_le {r : ℕ} (k : Fin r → ℕ) :
    (binomPolyR r k).totalDegree ≤ ∑ t : Fin r, k t := by
  dsimp only [binomPolyR]
  refine le_trans (totalDegree_prod_le Finset.univ
    (fun t : Fin r => MvPolynomial.C ((k t).factorial : ℚ)⁻¹ *
      ∏ i ∈ Finset.range (k t), (MvPolynomial.X t - MvPolynomial.C (i : ℚ)))) ?_
  refine Finset.sum_le_sum fun t _ => ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (totalDegree_prod_le (Finset.range (k t))
    (fun i : ℕ => (MvPolynomial.X t : MvPolynomial (Fin r) ℚ) - MvPolynomial.C (i : ℚ))) ?_
  have h1 : ∀ i ∈ Finset.range (k t),
      ((MvPolynomial.X t : MvPolynomial (Fin r) ℚ) - MvPolynomial.C (i : ℚ)).totalDegree ≤ 1 := fun i _ => by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X t).le
    · rw [MvPolynomial.totalDegree_C]; omega
  have h2 : ∑ i ∈ Finset.range (k t),
      ((MvPolynomial.X t : MvPolynomial (Fin r) ℚ) - MvPolynomial.C (i : ℚ)).totalDegree ≤
      ∑ _i ∈ Finset.range (k t), 1 := Finset.sum_le_sum h1
  simpa using h2

/-- 임의의 총차수 `< D`인 `P : MvPolynomial (Fin r) ℚ`는 이항 다항식 `binomPolyR r k` (`k ∈ simplexR r D`)의
선형 결합으로 유일하게 전개된다! (`P ≠ 0`이면 비영 계수가 존재한다.) -/
private lemma exists_binom_expansion_rat {r D : ℕ} (P : MvPolynomial (Fin r) ℚ)
    (hP_ne : P ≠ 0) (hP_deg : P.totalDegree < D) :
    ∃ c : (Fin r → ℕ) → ℚ,
      (∃ k ∈ simplexR r D, c k ≠ 0) ∧
      ∀ j : Fin r → ℕ,
        MvPolynomial.eval (fun t => (j t : ℚ)) P =
          ∑ k ∈ simplexR r D, c k * ∏ t : Fin r, ((j t).choose (k t) : ℚ) := by
  -- Step 1: `binomPolyR r k` (`k ∈ simplexR r D`) are linearly independent over `ℚ`
  -- by evaluating at minimal-sum `k_min`!
  have hli : LinearIndependent ℚ (fun k : {k // k ∈ simplexR r D} => binomPolyR r k.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    have hsupp_ne : (Finset.univ.filter (fun k : {k // k ∈ simplexR r D} => g k ≠ 0)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne; intro k
      by_contra hgk
      have hmem : k ∈ Finset.univ.filter (fun k : {k // k ∈ simplexR r D} => g k ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    obtain ⟨k0, hk0_mem, hk0_min⟩ :=
      Finset.exists_min_image _ (fun k : {k // k ∈ simplexR r D} => ∑ t : Fin r, k.val t) hsupp_ne
    have hgk0 : g k0 ≠ 0 := (Finset.mem_filter.mp hk0_mem).2
    have hev := congrArg (MvPolynomial.eval (fun t => (k0.val t : ℚ))) hg
    rw [map_sum, map_zero] at hev
    have hterm : ∀ k : {k // k ∈ simplexR r D},
        MvPolynomial.eval (fun t => (k0.val t : ℚ)) (g k • binomPolyR r k.val) =
          if k = k0 then g k0 else 0 := fun k => by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_binomPolyR]
      split_ifs with hk
      · subst hk; simp [Nat.choose_self]
      · by_cases hgk : g k = 0
        · simp [hgk]
        · have hk_ge : ∑ t : Fin r, k0.val t ≤ ∑ t : Fin r, k.val t :=
            hk0_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩)
          have hex_gt : ∃ t : Fin r, k0.val t < k.val t := by
            by_contra hle; push Not at hle
            have heq : k.val = k0.val := by
              funext t
              by_contra hne_t
              have hlt_t : k.val t < k0.val t := lt_of_le_of_ne (hle t) hne_t
              have hsum_lt : ∑ s : Fin r, k.val s < ∑ s : Fin r, k0.val s :=
                Finset.sum_lt_sum (fun s _ => hle s) ⟨t, Finset.mem_univ _, hlt_t⟩
              omega
            exact hk (Subtype.ext heq)
          obtain ⟨t, ht⟩ := hex_gt
          have hprod0 : ∏ s : Fin r, ((k0.val s).choose (k.val s) : ℚ) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) (by rw [Nat.choose_eq_zero_of_lt ht, Nat.cast_zero])
          rw [hprod0, mul_zero]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite_eq', if_pos (Finset.mem_univ k0)] at hev
    exact hgk0 hev
  -- Step 2: `binomPolyR r k` (`k ∈ simplexR r D`) span the subspace `V` of polynomials of totalDegree < D!
  let V : Submodule ℚ (MvPolynomial (Fin r) ℚ) :=
    Submodule.span ℚ (Set.range fun k : {k // k ∈ simplexR r D} =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.val) (1 : ℚ))
  have hbinom_mem : ∀ k : {k // k ∈ simplexR r D}, binomPolyR r k.val ∈ V := fun k => by
    have hdeg_k : (binomPolyR r k.val).totalDegree < D :=
      lt_of_le_of_lt (totalDegree_binomPolyR_le k.val) (mem_simplexR.mp k.property)
    rw [MvPolynomial.as_sum (binomPolyR r k.val)]
    refine Submodule.sum_mem V fun d hd => ?_
    have hd_sum : ∑ t : Fin r, d t < D := by
      have h1 : d.sum (fun _ e => e) ≤ (binomPolyR r k.val).totalDegree :=
        MvPolynomial.le_totalDegree hd
      have h2 : d.sum (fun _ e => e) = ∑ t : Fin r, d t := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      omega
    have hd_mem : (fun t => d t) ∈ simplexR r D := mem_simplexR.mpr hd_sum
    have hd_eq : d = Finsupp.equivFunOnFinite.symm (⟨fun t => d t, hd_mem⟩ : {k // k ∈ simplexR r D}).val :=
      Finsupp.ext fun _ => rfl
    have hmon_eq : MvPolynomial.monomial d ((binomPolyR r k.val).coeff d) =
        (binomPolyR r k.val).coeff d •
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (⟨fun t => d t, hd_mem⟩ : {k // k ∈ simplexR r D}).val) (1 : ℚ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← hd_eq]
    rw [hmon_eq]
    exact Submodule.smul_mem V _ (Submodule.subset_span ⟨⟨fun t => d t, hd_mem⟩, rfl⟩)
  have hP_mem : P ∈ V := by
    rw [MvPolynomial.as_sum P]
    refine Submodule.sum_mem V fun d hd => ?_
    have hd_sum : ∑ t : Fin r, d t < D := by
      have h1 : d.sum (fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
      have h2 : d.sum (fun _ e => e) = ∑ t : Fin r, d t := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      omega
    have hd_mem : (fun t => d t) ∈ simplexR r D := mem_simplexR.mpr hd_sum
    have hd_eq : d = Finsupp.equivFunOnFinite.symm (⟨fun t => d t, hd_mem⟩ : {k // k ∈ simplexR r D}).val :=
      Finsupp.ext fun _ => rfl
    have hmon_eq : MvPolynomial.monomial d (P.coeff d) =
        P.coeff d •
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (⟨fun t => d t, hd_mem⟩ : {k // k ∈ simplexR r D}).val) (1 : ℚ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← hd_eq]
    rw [hmon_eq]
    exact Submodule.smul_mem V _ (Submodule.subset_span ⟨⟨fun t => d t, hd_mem⟩, rfl⟩)
  have hmon_li : LinearIndependent ℚ (fun k : {k // k ∈ simplexR r D} =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.val) (1 : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hc := congrArg (fun p : MvPolynomial (Fin r) ℚ => p.coeff (Finsupp.equivFunOnFinite.symm k.val)) hg
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
    have hterm : ∀ k' : {k // k ∈ simplexR r D},
        (g k' • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k'.val) (1 : ℚ)).coeff
          (Finsupp.equivFunOnFinite.symm k.val) =
          if k' = k then g k else 0 := fun k' => by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial]
      by_cases hkk : k' = k
      · subst hkk; simp
      · have hne_d : Finsupp.equivFunOnFinite.symm k'.val ≠ Finsupp.equivFunOnFinite.symm k.val := fun h =>
          hkk (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
        simp [hkk, hne_d]
    rw [Finset.sum_congr rfl (fun k' _ => hterm k'), Finset.sum_ite_eq', if_pos (Finset.mem_univ k)] at hc
    exact hc
  let vSub : {k // k ∈ simplexR r D} → V := fun k => ⟨binomPolyR r k.val, hbinom_mem k⟩
  have hvSub_li : LinearIndependent ℚ vSub := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k : {k // k ∈ simplexR r D}, g k • binomPolyR r k.val = 0 := by
      have h1 := congrArg Subtype.val hg
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using h1
    exact Fintype.linearIndependent_iff.mp hli g hg'
  let monSub : {k // k ∈ simplexR r D} → V := fun k =>
    ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.val) (1 : ℚ), Submodule.subset_span ⟨k, rfl⟩⟩
  have hmonSub_li : LinearIndependent ℚ monSub := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ k : {k // k ∈ simplexR r D},
        g k • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.val) (1 : ℚ) = 0 := by
      have h1 := congrArg Subtype.val hg
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using h1
    exact Fintype.linearIndependent_iff.mp hmon_li g hg'
  have hmonSub_span : Submodule.span ℚ (Set.range monSub) = ⊤ := by
    rw [eq_top_iff]; intro ⟨x, hx⟩ _
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add y z hy hz ihy ihz => exact (Submodule.span ℚ (Set.range monSub)).add_mem (ihy trivial) (ihz trivial)
    | smul a y hy ihy => exact (Submodule.span ℚ (Set.range monSub)).smul_mem a (ihy trivial)
  let bMon : Module.Basis {k // k ∈ simplexR r D} ℚ V := Module.Basis.mk hmonSub_li hmonSub_span.ge
  have : Nonempty {k // k ∈ simplexR r D} :=
    ⟨⟨fun _ => 0, mem_simplexR.mpr (by simp; omega)⟩⟩
  have hfinrank : Module.finrank ℚ V = Fintype.card {k // k ∈ simplexR r D} :=
    Module.finrank_eq_card_basis bMon
  have hvSub_span : Submodule.span ℚ (Set.range vSub) = ⊤ :=
    hvSub_li.span_eq_top_of_card_eq_finrank hfinrank.symm
  let bV : Module.Basis {k // k ∈ simplexR r D} ℚ V := Module.Basis.mk hvSub_li hvSub_span.ge
  let coords := bV.repr ⟨P, hP_mem⟩
  have hP_eq : P = ∑ k : {k // k ∈ simplexR r D}, coords k • binomPolyR r k.val := by
    have h1 := bV.sum_repr ⟨P, hP_mem⟩
    have h2 := congrArg Subtype.val h1
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, bV, Module.Basis.coe_mk, vSub] using h2.symm
  let c : (Fin r → ℕ) → ℚ := fun k => if hk : k ∈ simplexR r D then coords ⟨k, hk⟩ else 0
  refine ⟨c, ?_, ?_⟩
  · by_contra hzero; push Not at hzero
    apply hP_ne
    rw [hP_eq]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hc0 : coords k = 0 := by
      have h := hzero k.val k.property
      dsimp only [c] at h; rw [dif_pos k.property] at h; exact h
    rw [hc0, zero_smul]
  · intro j
    rw [hP_eq, map_sum, ← Finset.sum_coe_sort (simplexR r D)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_binomPolyR]
    dsimp only [c]; rw [dif_pos k.property]

/-- 유한 지지 유리 계수 배열 `c`를 소수 `q`에 대해 원시적(primitive) `ZMod q` 계수 배열로 정규화! -/
private lemma exists_primitive_zmod_of_rat {r D q : ℕ} (hq : Nat.Prime q)
    (c : (Fin r → ℕ) → ℚ) (hc_ne : ∃ k ∈ simplexR r D, c k ≠ 0) :
    ∃ (b : (Fin r → ℕ) → ℤ),
      (∃ k ∈ simplexR r D, (b k : ZMod q) ≠ 0) ∧
      (∀ k, k ∉ simplexR r D → b k = 0) ∧
      (∃ scale : ℚ, scale ≠ 0 ∧ ∀ k ∈ simplexR r D, (b k : ℚ) = scale * c k) := by
  let denProd : ℕ := ∏ k ∈ simplexR r D, (c k).den
  have hden_pos : 0 < denProd := Finset.prod_pos fun k _ => (c k).pos
  let a : (Fin r → ℕ) → ℤ := fun k =>
    if k ∈ simplexR r D then (c k).num * ((denProd / (c k).den : ℕ) : ℤ) else 0
  have ha_eq : ∀ k ∈ simplexR r D, (a k : ℚ) = (denProd : ℚ) * c k := fun k hk => by
    dsimp only [a]; rw [if_pos hk]
    have hdvd : (c k).den ∣ denProd := Finset.dvd_prod_of_mem (fun k => (c k).den) hk
    have hmul_q : ((denProd / (c k).den : ℕ) : ℚ) * ((c k).den : ℚ) = (denProd : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((c k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c k).pos.ne'
    have hnum_eq : c k * ((c k).den : ℚ) = ((c k).num : ℚ) := Rat.mul_den_eq_num (c k)
    push_cast
    calc ((c k).num : ℚ) * ((denProd / (c k).den : ℕ) : ℚ)
        = (c k * ((c k).den : ℚ)) * ((denProd / (c k).den : ℕ) : ℚ) := by rw [hnum_eq]
      _ = c k * (((denProd / (c k).den : ℕ) : ℚ) * ((c k).den : ℚ)) := by ring
      _ = (denProd : ℚ) * c k := by rw [hmul_q]; ring
  have ha_ne : ∃ k ∈ simplexR r D, a k ≠ 0 := by
    obtain ⟨k0, hk0, hck0⟩ := hc_ne
    refine ⟨k0, hk0, ?_⟩
    intro h0
    have hq0 := ha_eq k0 hk0
    rw [h0, Int.cast_zero] at hq0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hden_pos.ne') hck0 hq0.symm
  -- Find minimal `q`-adic valuation `v_min` among nonzero `a k`!
  let nzSet := (simplexR r D).filter (fun k => a k ≠ 0)
  have hnz_ne : nzSet.Nonempty := by
    obtain ⟨k0, hk0, ha0⟩ := ha_ne
    exact ⟨k0, Finset.mem_filter.mpr ⟨hk0, ha0⟩⟩
  obtain ⟨k_min, hkmin_mem, hkmin_le⟩ :=
    Finset.exists_min_image nzSet (fun k => (a k).natAbs.factorization q) hnz_ne
  set vmin : ℕ := (a k_min).natAbs.factorization q
  have hdvd_all : ∀ k ∈ simplexR r D, ((q ^ vmin : ℕ) : ℤ) ∣ a k := fun k hk => by
    by_cases h0 : a k = 0
    · rw [h0]; exact dvd_zero _
    · have hk_nz : k ∈ nzSet := Finset.mem_filter.mpr ⟨hk, h0⟩
      have hvle : vmin ≤ (a k).natAbs.factorization q := hkmin_le k hk_nz
      have hnat_dvd : q ^ vmin ∣ (a k).natAbs :=
        (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h0)).mpr hvle
      exact Int.natCast_dvd.mpr hnat_dvd
  let b : (Fin r → ℕ) → ℤ := fun k => if k ∈ simplexR r D then a k / ((q ^ vmin : ℕ) : ℤ) else 0
  have hb_eq : ∀ k ∈ simplexR r D, (b k : ℚ) = ((denProd : ℚ) / ((q ^ vmin : ℕ) : ℚ)) * c k := fun k hk => by
    dsimp only [b]; rw [if_pos hk]
    have hmul : (a k / ((q ^ vmin : ℕ) : ℤ)) * ((q ^ vmin : ℕ) : ℤ) = a k :=
      Int.ediv_mul_cancel (hdvd_all k hk)
    have hmul_q : ((a k / ((q ^ vmin : ℕ) : ℤ) : ℤ) : ℚ) * ((q ^ vmin : ℕ) : ℚ) = (a k : ℚ) := by
      exact_mod_cast hmul
    have hq_ne : ((q ^ vmin : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)
    rw [ha_eq k hk] at hmul_q
    field_simp [hq_ne]; linarith only [hmul_q]
  have hb_kmin_ne : (b k_min : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hkmin_D : k_min ∈ simplexR r D := (Finset.mem_filter.mp hkmin_mem).1
    have hak_ne : a k_min ≠ 0 := (Finset.mem_filter.mp hkmin_mem).2
    have hb_val : b k_min = a k_min / ((q ^ vmin : ℕ) : ℤ) := if_pos hkmin_D
    rw [hb_val] at h0
    have hdvd1 : ((q ^ (vmin + 1) : ℕ) : ℤ) ∣ a k_min := by
      rcases h0 with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hmul := Int.ediv_mul_cancel (hdvd_all k_min hkmin_D)
      rw [hm] at hmul
      calc a k_min = (q : ℤ) * m * ((q ^ vmin : ℕ) : ℤ) := hmul.symm
        _ = ((q ^ (vmin + 1) : ℕ) : ℤ) * m := by push_cast [pow_succ]; ring
    have hnat : q ^ (vmin + 1) ∣ (a k_min).natAbs := Int.natCast_dvd.mp hdvd1
    have hle := (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hak_ne)).mp hnat
    omega
  refine ⟨b, ⟨k_min, (Finset.mem_filter.mp hkmin_mem).1, hb_kmin_ne⟩, ?_, ?_⟩
  · intro k hk; dsimp only [b]; rw [if_neg hk]
  · refine ⟨(denProd : ℚ) / ((q ^ vmin : ℕ) : ℚ),
      div_ne_zero (Nat.cast_ne_zero.mpr hden_pos.ne') (Nat.cast_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)),
      hb_eq⟩

/-- 루카스 보조정리 (1변수): 소수 `q`에 대해 `C(n + q, k) ≡ C(n, k) + (if k ≥ q then C(n, k - q) else 0) (mod q)`. -/
private lemma choose_add_prime_zmod {q : ℕ} (hq : Nat.Prime q) (n k : ℕ) :
    ((n + q).choose k : ZMod q) =
      (n.choose k : ZMod q) + if q ≤ k then (n.choose (k - q) : ZMod q) else 0 := by
  rw [Nat.add_choose_eq, Nat.cast_sum]
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((n.choose x.1 * q.choose x.2 : ℕ) : ZMod q) =
        if x.2 = 0 then (n.choose k : ZMod q)
        else if x.2 = q then (n.choose (k - q) : ZMod q)
        else 0 := fun x hx => by
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    push_cast
    by_cases h0 : x.2 = 0
    · rw [if_pos h0, h0, Nat.choose_zero_right, Nat.cast_one, mul_one, show x.1 = k by omega]
    · rw [if_neg h0]
      by_cases hqq : x.2 = q
      · rw [if_pos hqq, hqq, Nat.choose_self, Nat.cast_one, mul_one, show x.1 = k - q by omega]
      · rw [if_neg hqq]
        by_cases hlt : x.2 < q
        · have hdvd : q ∣ q.choose x.2 := hq.dvd_choose_self h0 hlt
          have hz : (q.choose x.2 : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          rw [hz, mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (show q < x.2 by omega), Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      (if x.2 = 0 then (n.choose k : ZMod q)
       else if x.2 = q then (n.choose (k - q) : ZMod q)
       else 0) =
      (if x = (k, 0) then (n.choose k : ZMod q) else 0) +
      (if x = (k - q, q) then (if q ≤ k then (n.choose (k - q) : ZMod q) else 0) else 0) := fun x hx => by
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hq_ne0 : q ≠ 0 := hq.ne_zero
    rcases x with ⟨x1, x2⟩
    dsimp only at hsum ⊢
    by_cases h0 : x2 = 0
    · have hx1 : (x1, x2) = (k, 0) := Prod.ext (by omega) h0
      have hx2 : (x1, x2) ≠ (k - q, q) := fun h => hq_ne0 (by have := congrArg Prod.snd h; omega)
      rw [if_pos h0, if_pos hx1, if_neg hx2, add_zero]
    · by_cases hqq : x2 = q
      · have hqk : q ≤ k := by omega
        have hx1 : (x1, x2) ≠ (k, 0) := fun h => h0 (congrArg Prod.snd h)
        have hx2 : (x1, x2) = (k - q, q) := Prod.ext (by omega) hqq
        rw [if_neg h0, if_pos hqq, if_neg hx1, if_pos hx2, if_pos hqk, zero_add]
      · have hx1 : (x1, x2) ≠ (k, 0) := fun h => h0 (congrArg Prod.snd h)
        have hx2 : (x1, x2) ≠ (k - q, q) := fun h => hqq (congrArg Prod.snd h)
        rw [if_neg h0, if_neg hqq, if_neg hx1, if_neg hx2, add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hmem1 : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
  rw [Finset.sum_ite_eq', if_pos hmem1]
  by_cases hqk : q ≤ k
  · have hmem2 : (k - q, q) ∈ Finset.HasAntidiagonal.antidiagonal k :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.sub_add_cancel hqk)
    rw [Finset.sum_ite_eq', if_pos hmem2, if_pos hqk]
  · simp [hqk]

/-- `ZMod q` 계수 배열의 이항 평가 함수. -/
private def evalBinomZ (r D q : ℕ) (c : (Fin r → ℕ) → ZMod q) (j : Fin r → ℕ) : ZMod q :=
  ∑ k ∈ simplexR r D, c k * ∏ t : Fin r, ((j t).choose (k t) : ZMod q)

/-- 좌표 `t`의 계수를 `q`만큼 아래로 이동하는 선형 연산자 `δOp t`. -/
private def δOp (r q : ℕ) (t : Fin r) (c : (Fin r → ℕ) → ZMod q) : (Fin r → ℕ) → ZMod q :=
  fun k => c (fun i => if i = t then k i + q else k i)

/-- 단모듈러 차분 연산자 `dOp t`: `dOp 0 = δOp 0`, `dOp t = δOp t - δOp (t - 1)`. -/
private def dOp (r q : ℕ) (t : Fin r) (c : (Fin r → ℕ) → ZMod q) : (Fin r → ℕ) → ZMod q :=
  if h : t.val = 0 then δOp r q t c else fun k => δOp r q t c k - δOp r q ⟨t.val - 1, by omega⟩ c k

private lemma δOp_comm (r q : ℕ) (t s : Fin r) (c : (Fin r → ℕ) → ZMod q) :
    δOp r q t (δOp r q s c) = δOp r q s (δOp r q t c) := by
  funext k; dsimp only [δOp]; congr 1; funext i
  split_ifs <;> omega

private lemma δOp_add (r q : ℕ) (t : Fin r) (c₁ c₂ : (Fin r → ℕ) → ZMod q) :
    δOp r q t (fun k => c₁ k + c₂ k) = fun k => δOp r q t c₁ k + δOp r q t c₂ k := rfl

private lemma δOp_sub (r q : ℕ) (t : Fin r) (c₁ c₂ : (Fin r → ℕ) → ZMod q) :
    δOp r q t (fun k => c₁ k - c₂ k) = fun k => δOp r q t c₁ k - δOp r q t c₂ k := rfl

private lemma δOp_zero (r q : ℕ) (t : Fin r) :
    δOp r q t (fun _ => (0 : ZMod q)) = fun _ => 0 := rfl

private lemma dOp_comm (r q : ℕ) (t s : Fin r) (c : (Fin r → ℕ) → ZMod q) :
    dOp r q t (dOp r q s c) = dOp r q s (dOp r q t c) := by
  funext k; dsimp only [dOp]
  split_ifs with ht hs hs'
  · exact congrFun (δOp_comm r q t s c) k
  · simp only [δOp_sub]
    rw [congrFun (δOp_comm r q t s c) k, congrFun (δOp_comm r q t ⟨s.val - 1, _⟩ c) k]
  · simp only [δOp_sub]
    rw [congrFun (δOp_comm r q t s c) k, congrFun (δOp_comm r q ⟨t.val - 1, _⟩ s c) k]
  · simp only [δOp_sub]
    rw [congrFun (δOp_comm r q t s c) k,
        congrFun (δOp_comm r q t ⟨s.val - 1, _⟩ c) k,
        congrFun (δOp_comm r q ⟨t.val - 1, _⟩ s c) k,
        congrFun (δOp_comm r q ⟨t.val - 1, _⟩ ⟨s.val - 1, _⟩ c) k]
    ring

private lemma dOp_add (r q : ℕ) (t : Fin r) (c₁ c₂ : (Fin r → ℕ) → ZMod q) :
    dOp r q t (fun k => c₁ k + c₂ k) = fun k => dOp r q t c₁ k + dOp r q t c₂ k := by
  funext k; dsimp only [dOp]; split_ifs <;> simp [δOp] <;> ring

private lemma dOp_sub (r q : ℕ) (t : Fin r) (c₁ c₂ : (Fin r → ℕ) → ZMod q) :
    dOp r q t (fun k => c₁ k - c₂ k) = fun k => dOp r q t c₁ k - dOp r q t c₂ k := by
  funext k; dsimp only [dOp]; split_ifs <;> simp [δOp] <;> ring

private lemma dOp_zero (r q : ℕ) (t : Fin r) :
    dOp r q t (fun _ => (0 : ZMod q)) = fun _ => 0 := by
  funext k; dsimp only [dOp]; split_ifs <;> simp [δOp]

/-- `δOp t`는 `∑_{u ≤ t} dOp u`로 전개된다! -/
private lemma δOp_eq_sum_dOp (r q : ℕ) (t : Fin r) (c : (Fin r → ℕ) → ZMod q) (k : Fin r → ℕ) :
    δOp r q t c k = ∑ u ∈ Finset.univ.filter (fun u : Fin r => u.val ≤ t.val), dOp r q u c k := by
  rcases t with ⟨tv, htv⟩
  induction tv with
  | zero =>
    have hfilt : Finset.univ.filter (fun u : Fin r => u.val ≤ 0) = {⟨0, htv⟩} := by
      ext u; simp [Fin.ext_iff]
    rw [hfilt, Finset.sum_singleton]; dsimp only [dOp]; simp
  | succ m ih =>
    have hm : m < r := by omega
    have hsplit : Finset.univ.filter (fun u : Fin r => u.val ≤ m + 1) =
        insert ⟨m + 1, htv⟩ (Finset.univ.filter (fun u : Fin r => u.val ≤ m)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨m + 1, htv⟩ : Fin r) ∉ Finset.univ.filter (fun u : Fin r => u.val ≤ m) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, ← ih hm]
    dsimp only [dOp]
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    ring

private def applyOpList {α : Type*} : List (α → α) → α → α
  | [], x => x
  | f :: fs, x => f (applyOpList fs x)

private def δOpPow (r q : ℕ) (a : Fin r → ℕ) (c : (Fin r → ℕ) → ZMod q) : (Fin r → ℕ) → ZMod q :=
  applyOpList ((List.finRange r).map (fun t => (δOp r q t)^[a t])) c

private def dOpPow' (r q : ℕ) (b : Fin r → ℕ) (c : (Fin r → ℕ) → ZMod q) : (Fin r → ℕ) → ZMod q :=
  applyOpList ((List.finRange r).map (fun t => (dOp r q t)^[b t])) c

private lemma δOp_iter_eval (r q : ℕ) (t : Fin r) (n : ℕ) (c : (Fin r → ℕ) → ZMod q) (k : Fin r → ℕ) :
    (δOp r q t)^[n] c k = c (fun i => if i = t then k i + n * q else k i) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', δOp, ih]
    congr 1; funext i
    by_cases hi : i = t
    · subst hi; simp; ring
    · simp [hi]

private lemma δOpPow_eval (r q : ℕ) (a : Fin r → ℕ) (c : (Fin r → ℕ) → ZMod q) (k : Fin r → ℕ) :
    δOpPow r q a c k = c (fun i => k i + a i * q) := by
  have hgen : ∀ (l : List (Fin r)), l.Nodup →
      ∀ (k : Fin r → ℕ),
        applyOpList (l.map (fun t => (δOp r q t)^[a t])) c k =
          c (fun i => if i ∈ l then k i + a i * q else k i) := by
    intro l hnd
    induction l with
    | nil => intro k; simp [applyOpList]
    | cons t ts ih =>
      intro k
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, applyOpList]
      rw [δOp_iter_eval, ih hnd.2]
      congr 1; funext i
      by_cases hit : i = t
      · subst hit; simp [hnd.1]
      · by_cases hits : i ∈ ts <;> simp [hit, hits]
  dsimp only [δOpPow]
  rw [hgen (List.finRange r) (List.nodup_finRange r) k]
  congr 1; funext i; simp [List.mem_finRange]

/-- 핵심 루카스 이동 항등식: `c`가 `simplexR r D` 밖에서 `0`이면
`evalBinomZ (δOp t c) j = evalBinomZ c (j + q e_t) - evalBinomZ c j`! -/
private lemma evalBinomZ_δOp {r D q : ℕ} (hq : Nat.Prime q)
    (c : (Fin r → ℕ) → ZMod q) (hc_supp : ∀ k, k ∉ simplexR r D → c k = 0)
    (t : Fin r) (j : Fin r → ℕ) :
    evalBinomZ r D q (δOp r q t c) j =
      evalBinomZ r D q c (fun i => if i = t then j i + q else j i) - evalBinomZ r D q c j := by
  -- Expand RHS using `choose_add_prime_zmod` at coordinate `t`!
  dsimp only [evalBinomZ]
  rw [← Finset.sum_sub_distrib]
  have hrhs_term : ∀ k ∈ simplexR r D,
      c k * (∏ i : Fin r, (((if i = t then j i + q else j i).choose (k i)) : ZMod q)) -
      c k * (∏ i : Fin r, ((j i).choose (k i) : ZMod q)) =
      if q ≤ k t then
        c k * (∏ i : Fin r, ((j i).choose (if i = t then k i - q else k i) : ZMod q))
      else 0 := fun k _ => by
    have hprod1 : ∏ i : Fin r, (((if i = t then j i + q else j i).choose (k i)) : ZMod q) =
        ((j t + q).choose (k t) : ZMod q) * ∏ i ∈ Finset.univ.erase t, ((j i).choose (k i) : ZMod q) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    have hprod2 : ∏ i : Fin r, ((j i).choose (k i) : ZMod q) =
        ((j t).choose (k t) : ZMod q) * ∏ i ∈ Finset.univ.erase t, ((j i).choose (k i) : ZMod q) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)).symm
    rw [hprod1, hprod2, choose_add_prime_zmod hq]
    by_cases hqk : q ≤ k t
    · rw [if_pos hqk, if_pos hqk]
      have hprod3 : ∏ i : Fin r, ((j i).choose (if i = t then k i - q else k i) : ZMod q) =
          ((j t).choose (k t - q) : ZMod q) * ∏ i ∈ Finset.univ.erase t, ((j i).choose (k i) : ZMod q) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [hprod3]; ring
    · rw [if_neg hqk, if_neg hqk]; ring
  rw [Finset.sum_congr rfl hrhs_term]
  -- Biject `{k ∈ simplexR r D | q ≤ k t}` with `{k' ∈ simplexR r D | ∑ k' + q < D}` via `k' = k - q e_t`!
  let shiftUp : (Fin r → ℕ) → (Fin r → ℕ) := fun k i => if i = t then k i + q else k i
  let shiftDn : (Fin r → ℕ) → (Fin r → ℕ) := fun k i => if i = t then k i - q else k i
  have hsum_up : ∀ k, ∑ i : Fin r, shiftUp k i = (∑ i : Fin r, k i) + q := fun k => by
    dsimp only [shiftUp]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t),
        ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ t)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase t, (if x = t then k x + q else k x) =
        ∑ x ∈ Finset.univ.erase t, k x :=
      Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
    rw [hrest]; ring
  rw [← Finset.sum_filter]
  -- On LHS, restrict to `k ∈ simplexR r D` with `shiftUp k ∈ simplexR r D` (since `c (shiftUp k) = 0` otherwise!)
  have hlhs_filt : ∑ k ∈ simplexR r D, δOp r q t c k * ∏ i : Fin r, ((j i).choose (k i) : ZMod q) =
      ∑ k ∈ (simplexR r D).filter (fun k => shiftUp k ∈ simplexR r D),
        δOp r q t c k * ∏ i : Fin r, ((j i).choose (k i) : ZMod q) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
    have hnot_up : shiftUp k ∉ simplexR r D := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
    have h0 : δOp r q t c k = 0 := hc_supp (shiftUp k) hnot_up
    rw [h0, zero_mul]
  rw [hlhs_filt]
  refine Finset.sum_bij (fun k _ => shiftUp k) ?_ ?_ ?_ ?_
  · intro k hk
    have hup := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨hup, ?_⟩
    dsimp only [shiftUp]; simp
  · intro k₁ _ k₂ _ heq
    funext i
    have hi := congrFun heq i
    dsimp only [shiftUp] at hi
    by_cases hit : i = t
    · rw [if_pos hit, if_pos hit] at hi; omega
    · rw [if_neg hit, if_neg hit] at hi; exact hi
  · intro k hk
    have hkD := (Finset.mem_filter.mp hk).1
    have hqk := (Finset.mem_filter.mp hk).2
    refine ⟨shiftDn k, ?_, ?_⟩
    · have hdn_up : shiftUp (shiftDn k) = k := by
        funext i; dsimp only [shiftUp, shiftDn]
        by_cases hit : i = t
        · subst hit; simp [Nat.sub_add_cancel hqk]
        · simp [hit]
      refine Finset.mem_filter.mpr ⟨?_, by rwa [hdn_up]⟩
      rw [mem_simplexR]
      have hsum_k : ∑ i : Fin r, k i < D := mem_simplexR.mp hkD
      have hup_s := hsum_up (shiftDn k)
      rw [hdn_up] at hup_s
      omega
    · funext i; dsimp only [shiftUp, shiftDn]
      by_cases hit : i = t
      · subst hit; simp [Nat.sub_add_cancel hqk]
      · simp [hit]
  · intro k _
    dsimp only [δOp, shiftUp]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hit : i = t
    · subst hit; simp
    · simp [hit]

/-- 핵심 지원 보존 보조정리: `c`가 `∑ (k i / q) ≤ M` 및 `∑ k i < D`에 지지되면,
`dOp t c`는 `∑ (k i / q) + 1 ≤ M` 및 `∑ k i + q < D`에 지지된다! -/
private lemma dOp_support {r q M D : ℕ} (hq : 1 ≤ q) (t : Fin r)
    (c : (Fin r → ℕ) → ZMod q)
    (hc_rank : ∀ k, c k ≠ 0 → ∑ i : Fin r, k i / q ≤ M)
    (hc_deg : ∀ k, c k ≠ 0 → ∑ i : Fin r, k i < D) :
    (∀ k, dOp r q t c k ≠ 0 → (∑ i : Fin r, k i / q) + 1 ≤ M) ∧
    (∀ k, dOp r q t c k ≠ 0 → (∑ i : Fin r, k i) + q < D) := by
  have hδ : ∀ (s : Fin r) (k : Fin r → ℕ), δOp r q s c k ≠ 0 →
      (∑ i : Fin r, k i / q) + 1 ≤ M ∧ (∑ i : Fin r, k i) + q < D := fun s k hne => by
    have hrk := hc_rank _ hne
    have hdg := hc_deg _ hne
    have hq_pos : 0 < q := by omega
    have hsum_rk : ∑ i : Fin r, (if i = s then k i + q else k i) / q = (∑ i : Fin r, k i / q) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
          ← Finset.add_sum_erase Finset.univ (fun i => k i / q) (Finset.mem_univ s)]
      simp only [↓reduceIte, Nat.add_div_right _ hq_pos]
      have hrest : ∑ x ∈ Finset.univ.erase s, (if x = s then k x + q else k x) / q =
          ∑ x ∈ Finset.univ.erase s, k x / q :=
        Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
      rw [hrest]; ring
    have hsum_dg : ∑ i : Fin r, (if i = s then k i + q else k i) = (∑ i : Fin r, k i) + q := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
          ← Finset.add_sum_erase Finset.univ k (Finset.mem_univ s)]
      simp only [↓reduceIte]
      have hrest : ∑ x ∈ Finset.univ.erase s, (if x = s then k x + q else k x) =
          ∑ x ∈ Finset.univ.erase s, k x :=
        Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
      rw [hrest]; ring
    rw [hsum_rk] at hrk; rw [hsum_dg] at hdg
    exact ⟨hrk, hdg⟩
  constructor <;> intro k hne <;> dsimp only [dOp] at hne
  · split_ifs at hne with ht
    · exact (hδ t k hne).1
    · by_cases h1 : δOp r q t c k ≠ 0
      · exact (hδ t k h1).1
      · push Not at h1
        have h2 : δOp r q ⟨t.val - 1, by omega⟩ c k ≠ 0 := fun h => by
          change δOp r q t c k - δOp r q ⟨t.val - 1, by omega⟩ c k ≠ 0 at hne
          rw [h1, h, sub_self] at hne; exact hne rfl
        exact (hδ ⟨t.val - 1, by omega⟩ k h2).1
  · split_ifs at hne with ht
    · exact (hδ t k hne).2
    · by_cases h1 : δOp r q t c k ≠ 0
      · exact (hδ t k h1).2
      · push Not at h1
        have h2 : δOp r q ⟨t.val - 1, by omega⟩ c k ≠ 0 := fun h => by
          change δOp r q t c k - δOp r q ⟨t.val - 1, by omega⟩ c k ≠ 0 at hne
          rw [h1, h, sub_self] at hne; exact hne rfl
        exact (hδ ⟨t.val - 1, by omega⟩ k h2).2

/-- `dOpPow' r q b c`의 지원: `∑ b t = M`이면 모든 비영 계수는 `∀ t, k t < q` 및 `∑ k t + M * q < D`! -/
private lemma dOpPow'_support {r q D : ℕ} (hq : 1 ≤ q)
    (c : (Fin r → ℕ) → ZMod q) (M : ℕ)
    (hc_rank : ∀ k, c k ≠ 0 → ∑ i : Fin r, k i / q ≤ M)
    (hc_deg : ∀ k, c k ≠ 0 → ∑ i : Fin r, k i < D)
    (b : Fin r → ℕ) :
    (∀ k, dOpPow' r q b c k ≠ 0 → (∑ i : Fin r, k i / q) + ∑ t : Fin r, b t ≤ M) ∧
    (∀ k, dOpPow' r q b c k ≠ 0 → (∑ i : Fin r, k i) + (∑ t : Fin r, b t) * q < D) := by
  have hiter : ∀ (t : Fin r) (n : ℕ) (f : (Fin r → ℕ) → ZMod q) (M₀ D₀ : ℕ),
      (∀ k, f k ≠ 0 → ∑ i : Fin r, k i / q ≤ M₀) →
      (∀ k, f k ≠ 0 → ∑ i : Fin r, k i < D₀) →
      (∀ k, (dOp r q t)^[n] f k ≠ 0 → (∑ i : Fin r, k i / q) + n ≤ M₀) ∧
      (∀ k, (dOp r q t)^[n] f k ≠ 0 → (∑ i : Fin r, k i) + n * q < D₀) := fun t n => by
    induction n with
    | zero =>
      intro f M₀ D₀ hrk hdg; simpa using ⟨hrk, hdg⟩
    | succ n ih =>
      intro f M₀ D₀ hrk hdg
      have ⟨h1, h2⟩ := ih f M₀ D₀ hrk hdg
      have h1' : ∀ k, (dOp r q t)^[n] f k ≠ 0 → ∑ i : Fin r, k i / q ≤ M₀ - n := fun k hk => by
        have := h1 k hk; omega
      have h2' : ∀ k, (dOp r q t)^[n] f k ≠ 0 → ∑ i : Fin r, k i < D₀ - n * q := fun k hk => by
        have := h2 k hk; omega
      have ⟨ha, hb⟩ := dOp_support hq t ((dOp r q t)^[n] f) h1' h2'
      constructor <;> intro k hk <;> rw [Function.iterate_succ_apply'] at hk
      · have := ha k hk
        have hle_n : n ≤ M₀ := by
          have : M₀ - n ≥ 1 := by omega
          by_contra hlt; push Not at hlt
          have hz : M₀ - n = 0 := Nat.sub_eq_zero_of_le hlt.le
          omega
        omega
      · have := hb k hk
        have hle_nq : n * q ≤ D₀ := by
          by_contra hlt; push Not at hlt
          have hz : D₀ - n * q = 0 := Nat.sub_eq_zero_of_le hlt.le
          omega
        have hmul : (n + 1) * q = n * q + q := by ring
        omega
  have hlist : ∀ (l : List (Fin r)),
      (∀ k, applyOpList (l.map (fun t => (dOp r q t)^[b t])) c k ≠ 0 →
        (∑ i : Fin r, k i / q) + (l.map b).sum ≤ M) ∧
      (∀ k, applyOpList (l.map (fun t => (dOp r q t)^[b t])) c k ≠ 0 →
        (∑ i : Fin r, k i) + (l.map b).sum * q < D) := by
    intro l; induction l with
    | nil => simpa [applyOpList] using ⟨hc_rank, hc_deg⟩
    | cons t ts ih =>
      simp only [List.map_cons, applyOpList, List.sum_cons]
      have ⟨h1, h2⟩ := ih
      have h1' : ∀ k, applyOpList (ts.map (fun s => (dOp r q s)^[b s])) c k ≠ 0 →
          ∑ i : Fin r, k i / q ≤ M - (ts.map b).sum := fun k hk => by have := h1 k hk; omega
      have h2' : ∀ k, applyOpList (ts.map (fun s => (dOp r q s)^[b s])) c k ≠ 0 →
          ∑ i : Fin r, k i < D - (ts.map b).sum * q := fun k hk => by have := h2 k hk; omega
      have ⟨ha, hb⟩ := hiter t (b t) _ (M - (ts.map b).sum) (D - (ts.map b).sum * q) h1' h2'
      constructor <;> intro k hk
      · have hstep := ha k hk
        -- Note: if `(ts.map b).sum > M` then `M - (ts.map b).sum = 0`, wait: `b t` could be `0`!
        -- Handle `b t = 0` vs `b t ≥ 1` cleanly using direct `h1`!
        by_cases hbt0 : b t = 0
        · rw [hbt0] at hk ⊢; simp only [Function.iterate_zero, id_eq] at hk; simpa using h1 k hk
        · have hle : (ts.map b).sum ≤ M := by
            by_contra hgt; push Not at hgt
            have hz : M - (ts.map b).sum = 0 := Nat.sub_eq_zero_of_le hgt.le
            omega
          omega
      · have hstep := hb k hk
        by_cases hbt0 : b t = 0
        · rw [hbt0] at hk ⊢; simp only [Function.iterate_zero, id_eq] at hk; simpa using h2 k hk
        · have hle : (ts.map b).sum * q ≤ D := by
            by_contra hgt; push Not at hgt
            have hz : D - (ts.map b).sum * q = 0 := Nat.sub_eq_zero_of_le hgt.le
            omega
          have hmul : (b t + (ts.map b).sum) * q = b t * q + (ts.map b).sum * q := by ring
          omega
  have hsum_eq : ((List.finRange r).map b).sum = ∑ t : Fin r, b t := by
    rw [← Fin.sum_univ_def]
  simpa only [dOpPow', hsum_eq] using hlist (List.finRange r)

/-- 존재성: `δOpPow r q a c ≠ 0`이면 `∑ b t = ∑ a t`이고 `dOpPow' r q b c ≠ 0`인 `b`가 존재한다! -/
private lemma exists_dOpPow'_ne_zero_of_δOpPow_ne_zero {r q : ℕ}
    (c : (Fin r → ℕ) → ZMod q) (a : Fin r → ℕ) (hne : δOpPow r q a c ≠ 0) :
    ∃ b : Fin r → ℕ, (∑ t : Fin r, b t = ∑ t : Fin r, a t) ∧ dOpPow' r q b c ≠ 0 := by
  have hcomm_iter : ∀ (u t : Fin r) (m : ℕ) (f : (Fin r → ℕ) → ZMod q),
      dOp r q u ((dOp r q t)^[m] f) = (dOp r q t)^[m] (dOp r q u f) := fun u t m => by
    induction m with
    | zero => intro f; rfl
    | succ m ih =>
      intro f
      rw [Function.iterate_succ_apply' (dOp r q t), dOp_comm, ih, ← Function.iterate_succ_apply' (dOp r q t)]
  have hdOp_dOpPow' : ∀ (u : Fin r) (b : Fin r → ℕ) (f : (Fin r → ℕ) → ZMod q),
      dOp r q u (dOpPow' r q b f) = dOpPow' r q (fun t => if t = u then b t + 1 else b t) f := fun u b f => by
    have hlist : ∀ (l : List (Fin r)), l.Nodup → u ∈ l →
        ∀ g : (Fin r → ℕ) → ZMod q,
          dOp r q u (applyOpList (l.map (fun t => (dOp r q t)^[b t])) g) =
          applyOpList (l.map (fun t => (dOp r q t)^[if t = u then b t + 1 else b t])) g := by
      intro l hnd hu
      induction l with
      | nil => simp at hu
      | cons t ts ih =>
        intro g
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, applyOpList]
        by_cases htu : t = u
        · subst htu
          rw [if_pos rfl, Function.iterate_succ_apply' (dOp r q t)]
          refine congrArg ((dOp r q t) ∘ (dOp r q t)^[b t]) ?_
          refine congrArg (fun fs => applyOpList fs g) ?_
          refine List.map_congr_left fun s hs => ?_
          have hsu : s ≠ t := fun h => hnd.1 (h ▸ hs)
          rw [if_neg hsu]
        · rw [if_neg htu, hcomm_iter u t (b t)]
          have hus : u ∈ ts := (List.mem_cons.mp hu).resolve_left (Ne.symm htu)
          rw [ih hnd.2 hus g]
    exact hlist (List.finRange r) (List.nodup_finRange r) (List.mem_finRange u) f
  -- Strong induction: `δOpPow r q a c` is a finite sum of `dOpPow' r q b c` with `∑ b = n`!
  have hexpand : ∀ (n : ℕ) (a : Fin r → ℕ), ∑ t : Fin r, a t = n →
      ∃ (S : List (Fin r → ℕ)), (∀ b ∈ S, ∑ t : Fin r, b t = n) ∧
        ∀ k, δOpPow r q a c k = (S.map (fun b => dOpPow' r q b c k)).sum := by
    intro n; induction n with
    | zero =>
      intro a hsum
      have ha0 : a = fun _ => 0 := by
        funext t
        have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
        omega
      subst ha0
      refine ⟨[fun _ => 0], by simp, fun k => ?_⟩
      have h1 : ∀ (l : List (Fin r)) (g : (Fin r → ℕ) → ZMod q),
          applyOpList (l.map (fun _ => id)) g = g := fun l => by
        induction l with
        | nil => intro g; rfl
        | cons _ ts ih => intro g; exact ih g
      have hδ0 : δOpPow r q (fun _ => 0) c = c := h1 _ c
      have hd0 : dOpPow' r q (fun _ => 0) c = c := h1 _ c
      simp [hδ0, hd0]
    | succ n ih =>
      intro a hsum
      have hex_pos : ∃ t : Fin r, 1 ≤ a t := by
        by_contra h0; push Not at h0
        have : ∑ t : Fin r, a t = 0 := Finset.sum_eq_zero fun t _ => by have := h0 t; omega
        omega
      obtain ⟨t0, ht0⟩ := hex_pos
      let a' : Fin r → ℕ := fun t => if t = t0 then a t - 1 else a t
      have ha'_sum : ∑ t : Fin r, a' t = n := by
        have h1 : ∑ t : Fin r, a' t + 1 = ∑ t : Fin r, a t := by
          rw [← Finset.add_sum_erase Finset.univ a' (Finset.mem_univ t0),
              ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ t0)]
          have hrest : ∑ x ∈ Finset.univ.erase t0, a' x = ∑ x ∈ Finset.univ.erase t0, a x :=
            Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
          rw [hrest]; dsimp only [a']; rw [if_pos rfl]; omega
        omega
      obtain ⟨S', hS'_sum, hS'_eq⟩ := ih a' ha'_sum
      have hstep : ∀ k, δOpPow r q a c k = δOp r q t0 (δOpPow r q a' c) k := fun k => by
        rw [δOpPow_eval, δOp, δOpPow_eval]
        congr 1; funext i; dsimp only [a']
        by_cases hi : i = t0
        · subst hi; simp only [↓reduceIte]
          have h1 : a i = (a i - 1) + 1 := by omega
          calc k i + a i * q = k i + ((a i - 1) + 1) * q := by rw [← h1]
            _ = k i + q + (a i - 1) * q := by ring
        · simp [hi]
      let U : List (Fin r) := (List.finRange r).filter (fun u => decide (u.val ≤ t0.val))
      let S_new : List (Fin r → ℕ) :=
        U.flatMap (fun u => S'.map (fun b => fun t => if t = u then b t + 1 else b t))
      refine ⟨S_new, ?_, ?_⟩
      · intro b hb
        simp only [S_new, List.mem_flatMap, List.mem_map] at hb
        rcases hb with ⟨u, _, b', hb', rfl⟩
        have hb'_s := hS'_sum b' hb'
        rw [← Finset.add_sum_erase Finset.univ b' (Finset.mem_univ u)] at hb'_s
        rw [← Finset.add_sum_erase Finset.univ (fun t => if t = u then b' t + 1 else b' t) (Finset.mem_univ u)]
        simp only [↓reduceIte]
        have hrest : ∑ x ∈ Finset.univ.erase u, (if x = u then b' x + 1 else b' x) =
            ∑ x ∈ Finset.univ.erase u, b' x :=
          Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
        rw [hrest]; omega
      · intro k
        rw [hstep k, δOp_eq_sum_dOp]
        have hsum_U : ∑ u ∈ Finset.univ.filter (fun u : Fin r => u.val ≤ t0.val),
            dOp r q u (δOpPow r q a' c) k =
            (U.map (fun u => dOp r q u (δOpPow r q a' c) k)).sum := by
          have htoFinset : U.toFinset = Finset.univ.filter (fun u : Fin r => u.val ≤ t0.val) := by
            ext u; simp [U, List.mem_finRange]
          rw [← htoFinset, List.sum_toFinset _ ((List.nodup_finRange r).filter _)]
        rw [hsum_U]
        have hlin : ∀ (u : Fin r) (L : List (Fin r → ℕ)) (f : (Fin r → ℕ) → ZMod q),
            (∀ k', f k' = (L.map (fun b => dOpPow' r q b c k')).sum) →
            dOp r q u f k = (L.map (fun b => dOp r q u (dOpPow' r q b c) k)).sum := fun u L => by
          induction L with
          | nil =>
            intro f hf
            have hf0 : f = fun _ => 0 := funext fun k' => by simpa using hf k'
            rw [hf0, dOp_zero]; simp
          | cons b bs ihL =>
            intro f hf
            let f_rest : (Fin r → ℕ) → ZMod q := fun k' => (bs.map (fun b' => dOpPow' r q b' c k')).sum
            have hf_eq : f = fun k' => dOpPow' r q b c k' + f_rest k' := funext fun k' => by
              simpa [f_rest] using hf k'
            rw [hf_eq, dOp_add, List.map_cons, List.sum_cons]
            dsimp only
            rw [ihL f_rest (fun _ => rfl)]
        have hflat : ∀ (L : List (Fin r)),
            ((L.flatMap (fun u => S'.map (fun b => fun t => if t = u then b t + 1 else b t))).map
              (fun b => dOpPow' r q b c k)).sum =
            (L.map (fun u => (S'.map (fun b => dOpPow' r q (fun t => if t = u then b t + 1 else b t) c k)).sum)).sum := by
          intro L; induction L with
          | nil => simp
          | cons u us ihL =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ihL, List.map_map]
            rfl
        dsimp only [S_new]
        rw [hflat U]
        congr 1
        refine List.map_congr_left fun u _ => ?_
        rw [hlin u S' (δOpPow r q a' c) hS'_eq]
        congr 1; refine List.map_congr_left fun b _ => ?_
        rw [hdOp_dOpPow']
  obtain ⟨S, hS_sum, hS_eq⟩ := hexpand (∑ t : Fin r, a t) a rfl
  by_contra hnone; push Not at hnone
  apply hne
  funext k
  rw [hS_eq k]
  have hzero : S.map (fun b => dOpPow' r q b c k) = S.map (fun _ => (0 : ZMod q)) := by
    refine List.map_congr_left fun b hb => ?_
    have h0 := hnone b (hS_sum b hb)
    rw [h0]; rfl
  rw [hzero]
  clear hzero hS_eq hS_sum hnone hne
  induction S with
  | nil => rfl
  | cons _ ts ih => simp [ih]

/-- 보조: `evalBinomZ (dOp t c) j`는 `t = 0`일 때 `j + q e_0`와 `j`의 차,
`t ≥ 1`일 때 `j + q e_t`와 `j + q e_{t-1}`의 차이다! -/
private lemma evalBinomZ_dOp {r D q : ℕ} (hq : Nat.Prime q)
    (c : (Fin r → ℕ) → ZMod q) (hc_supp : ∀ k, k ∉ simplexR r D → c k = 0)
    (t : Fin r) (j : Fin r → ℕ) :
    evalBinomZ r D q (dOp r q t c) j =
      if h : t.val = 0 then
        evalBinomZ r D q c (fun i => if i = t then j i + q else j i) - evalBinomZ r D q c j
      else
        evalBinomZ r D q c (fun i => if i = t then j i + q else j i) -
        evalBinomZ r D q c (fun i => if i = ⟨t.val - 1, by omega⟩ then j i + q else j i) := by
  dsimp only [dOp]
  split_ifs with ht
  · exact evalBinomZ_δOp hq c hc_supp t j
  · have hsub : evalBinomZ r D q (fun k => δOp r q t c k - δOp r q ⟨t.val - 1, by omega⟩ c k) j =
        evalBinomZ r D q (δOp r q t c) j - evalBinomZ r D q (δOp r q ⟨t.val - 1, by omega⟩ c) j := by
      dsimp only [evalBinomZ]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsub, evalBinomZ_δOp hq c hc_supp t j, evalBinomZ_δOp hq c hc_supp ⟨t.val - 1, by omega⟩ j]
    ring

/-- 1단계 단모듈러 전파 보조정리:
`f`가 `∑ j' < L'`이고 `∑ ξ·j' + Φ_rem ≡ Ψ (mod 1)` (`Ψ ∈ [0, δ']`)인 모든 점에서 소멸하면,
`dOp r q t f`는 `∑ j + q < L'`이고 `∑ ξ·j + (Φ_rem + α_{t-1}) ≡ Ψ (mod 1)` (`Ψ ∈ [0, δ' - Δ]`)인
모든 점에서 소멸한다! -/
private lemma evalBinomZ_dOp_propagate {r D q : ℕ} (hq : Nat.Prime q)
    (f : (Fin r → ℕ) → ZMod q) (hf_supp : ∀ k, k ∉ simplexR r D → f k = 0)
    (ξ : Fin r → ℝ) (Δ : ℝ)
    (hα_mono : ∀ t : Fin r, (ht : t.val + 1 < r) →
      Int.fract ((q : ℝ) * ξ t) ≤ Int.fract ((q : ℝ) * ξ ⟨t.val + 1, ht⟩))
    (hα_gap0 : ∀ (hr : 1 ≤ r), Int.fract ((q : ℝ) * ξ ⟨0, hr⟩) ≤ Δ)
    (hα_gap : ∀ t : Fin r, (ht : t.val + 1 < r) →
      Int.fract ((q : ℝ) * ξ ⟨t.val + 1, ht⟩) - Int.fract ((q : ℝ) * ξ t) ≤ Δ)
    (t : Fin r) (L' : ℕ) (Φ_rem δ' : ℝ)
    (hf_van : ∀ j' : Fin r → ℕ, ∑ i : Fin r, j' i < L' →
      (∃ (m : ℤ) (Ψ : ℝ), 0 ≤ Ψ ∧ Ψ ≤ δ' ∧
        (∑ i : Fin r, ξ i * (j' i : ℝ)) + Φ_rem = (m : ℝ) + Ψ) →
      evalBinomZ r D q f j' = 0) :
    ∀ j : Fin r → ℕ, (∑ i : Fin r, j i) + q < L' →
      (∃ (m : ℤ) (Ψ : ℝ), 0 ≤ Ψ ∧ Ψ + Δ ≤ δ' ∧
        (∑ i : Fin r, ξ i * (j i : ℝ)) +
          (Φ_rem + if h : t.val = 0 then (0 : ℝ)
                   else Int.fract ((q : ℝ) * ξ ⟨t.val - 1, by omega⟩)) = (m : ℝ) + Ψ) →
      evalBinomZ r D q (dOp r q t f) j = 0 := by
  intro j hjL ⟨m, Ψ, hΨ0, hΨΔ, hphase⟩
  have hsum_shift : ∀ (s : Fin r),
      ∑ i : Fin r, (if i = s then j i + q else j i) = (∑ i : Fin r, j i) + q := fun s => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.add_sum_erase Finset.univ j (Finset.mem_univ s)]
    simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase s, (if x = s then j x + q else j x) =
        ∑ x ∈ Finset.univ.erase s, j x :=
      Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
    rw [hrest]; ring
  have hdot_shift : ∀ (s : Fin r),
      ∑ i : Fin r, ξ i * ((if i = s then j i + q else j i : ℕ) : ℝ) =
        (∑ i : Fin r, ξ i * (j i : ℝ)) + (q : ℝ) * ξ s := fun s => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.add_sum_erase Finset.univ (fun i => ξ i * (j i : ℝ)) (Finset.mem_univ s)]
    simp only [↓reduceIte, Nat.cast_add]
    have hrest : ∑ x ∈ Finset.univ.erase s, ξ x * ((if x = s then j x + q else j x : ℕ) : ℝ) =
        ∑ x ∈ Finset.univ.erase s, ξ x * (j x : ℝ) :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
    rw [hrest]; ring
  have hΔ_nn : 0 ≤ Δ := by
    have hr : 1 ≤ r := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 t)
    exact le_trans (Int.fract_nonneg _) (hα_gap0 hr)
  rw [evalBinomZ_dOp hq f hf_supp t j]
  split_ifs with ht0
  · -- Case `t.val = 0`: `f(j + q e_0) - f(j)`
    have hteq : t = ⟨0, Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 t)⟩ := Fin.ext ht0
    have h0_le : Int.fract ((q : ℝ) * ξ t) ≤ Δ := by rw [hteq]; exact hα_gap0 _
    have h0_nn : 0 ≤ Int.fract ((q : ℝ) * ξ t) := Int.fract_nonneg _
    have hphase0 : (∑ i : Fin r, ξ i * (j i : ℝ)) + Φ_rem = (m : ℝ) + Ψ := by
      simp only [ht0, ↓reduceDIte, add_zero] at hphase; exact hphase
    have hv1 : evalBinomZ r D q f (fun i => if i = t then j i + q else j i) = 0 := by
      refine hf_van _ (by rw [hsum_shift]; exact hjL) ⟨m + ⌊(q : ℝ) * ξ t⌋, Ψ + Int.fract ((q : ℝ) * ξ t),
        by linarith only [hΨ0, h0_nn], by linarith only [hΨΔ, h0_le], ?_⟩
      rw [hdot_shift]
      have hfr : (q : ℝ) * ξ t = (⌊(q : ℝ) * ξ t⌋ : ℝ) + Int.fract ((q : ℝ) * ξ t) := by
        unfold Int.fract; ring
      push_cast; linarith only [hphase0, hfr]
    have hv2 : evalBinomZ r D q f j = 0 :=
      hf_van j (by omega) ⟨m, Ψ, hΨ0, by linarith only [hΨΔ, hΔ_nn], hphase0⟩
    rw [hv1, hv2, sub_self]
  · -- Case `t.val ≥ 1`: `f(j + q e_t) - f(j + q e_{t-1})`
    set t_prev : Fin r := ⟨t.val - 1, by omega⟩
    have ht_succ : t_prev.val + 1 < r := by dsimp only [t_prev]; omega
    have ht_eq : (⟨t_prev.val + 1, ht_succ⟩ : Fin r) = t := by
      ext; dsimp only [t_prev]; omega
    have hdiff_nn : 0 ≤ Int.fract ((q : ℝ) * ξ t) - Int.fract ((q : ℝ) * ξ t_prev) := by
      have h := hα_mono t_prev ht_succ; rw [ht_eq] at h; linarith only [h]
    have hdiff_le : Int.fract ((q : ℝ) * ξ t) - Int.fract ((q : ℝ) * ξ t_prev) ≤ Δ := by
      have h := hα_gap t_prev ht_succ; rw [ht_eq] at h; exact h
    have hphase1 : (∑ i : Fin r, ξ i * (j i : ℝ)) + (Φ_rem + Int.fract ((q : ℝ) * ξ t_prev)) = (m : ℝ) + Ψ := by
      simp only [ht0, ↓reduceDIte] at hphase; exact hphase
    have hv1 : evalBinomZ r D q f (fun i => if i = t then j i + q else j i) = 0 := by
      refine hf_van _ (by rw [hsum_shift]; exact hjL)
        ⟨m + ⌊(q : ℝ) * ξ t⌋, Ψ + (Int.fract ((q : ℝ) * ξ t) - Int.fract ((q : ℝ) * ξ t_prev)),
          by linarith only [hΨ0, hdiff_nn], by linarith only [hΨΔ, hdiff_le], ?_⟩
      rw [hdot_shift]
      have hfr : (q : ℝ) * ξ t = (⌊(q : ℝ) * ξ t⌋ : ℝ) + Int.fract ((q : ℝ) * ξ t) := by
        unfold Int.fract; ring
      push_cast; linarith only [hphase1, hfr]
    have hv2 : evalBinomZ r D q f (fun i => if i = t_prev then j i + q else j i) = 0 := by
      refine hf_van _ (by rw [hsum_shift]; exact hjL)
        ⟨m + ⌊(q : ℝ) * ξ t_prev⌋, Ψ, hΨ0, by linarith only [hΨΔ, hΔ_nn], ?_⟩
      rw [hdot_shift]
      have hfr : (q : ℝ) * ξ t_prev = (⌊(q : ℝ) * ξ t_prev⌋ : ℝ) + Int.fract ((q : ℝ) * ξ t_prev) := by
        unfold Int.fract; ring
      push_cast; linarith only [hphase1, hfr]
    rw [hv1, hv2, sub_self]

/-- **핵심 정리 60.1 (`unimodular_lucas_simplex_zero_free` — 단모듈러 루카스 절단 단체 영점 정리)**:
소수 $q$, $r \ge 1$, $D \ge 1$, $L = D + q$, $\delta \in (0, 1)$, $\Delta > 0$에 대해
$\alpha_t = \{q \xi_t\}$가 단조증가이고 원주 최대 간격이 $\Delta$ 이하이며
$(\lfloor (D - 1)/q \rfloor + 1) \Delta \le \delta$이면, 총차수 $< D$인 어떤 비영 다항식
$P \in \mathbb{Q}[X_0, \dots, X_{r-1}]$도 Bohr 여과 단체 $\{j \in \Delta_L^r : \{\xi \cdot j\} \le \delta\}$
위에서 항등적으로 $0$이 될 수 없다! -/
theorem unimodular_lucas_simplex_zero_free {r D q : ℕ} (hr : 1 ≤ r) (hD : 1 ≤ D) (hq : Nat.Prime q)
    (ξ : Fin r → ℝ) (δ Δ : ℝ) (hδ_lt1 : δ < 1)
    (hα_mono : ∀ t : Fin r, (ht : t.val + 1 < r) →
      Int.fract ((q : ℝ) * ξ t) ≤ Int.fract ((q : ℝ) * ξ ⟨t.val + 1, ht⟩))
    (hα_gap0 : Int.fract ((q : ℝ) * ξ ⟨0, hr⟩) ≤ Δ)
    (hα_gap : ∀ t : Fin r, (ht : t.val + 1 < r) →
      Int.fract ((q : ℝ) * ξ ⟨t.val + 1, ht⟩) - Int.fract ((q : ℝ) * ξ t) ≤ Δ)
    (hα_gap1 : 1 - Int.fract ((q : ℝ) * ξ ⟨r - 1, by omega⟩) ≤ Δ)
    (hΔ_le : (((D - 1) / q + 1 : ℕ) : ℝ) * Δ ≤ δ)
    (P : MvPolynomial (Fin r) ℚ) (hP_ne : P ≠ 0) (hP_deg : P.totalDegree < D) :
    ∃ j ∈ simplexR r (D + q),
      Int.fract (∑ t : Fin r, ξ t * (j t : ℝ)) ≤ δ ∧
      MvPolynomial.eval (fun t => (j t : ℚ)) P ≠ 0 := by
  by_contra hvan_all; push Not at hvan_all
  -- Step 1: Expand `P` in the binomial basis over `ℚ` and normalize to primitive `ZMod q` coefficients `c`!
  obtain ⟨c_rat, hc_rat_ne, hc_rat_eval⟩ := exists_binom_expansion_rat P hP_ne hP_deg
  obtain ⟨b_int, hb_nz, hb_supp, scale, hscale_ne, hb_scale⟩ := exists_primitive_zmod_of_rat hq c_rat hc_rat_ne
  let c : (Fin r → ℕ) → ZMod q := fun k => (b_int k : ZMod q)
  have hc_supp : ∀ k, k ∉ simplexR r D → c k = 0 := fun k hk => by
    dsimp only [c]; rw [hb_supp k hk, Int.cast_zero]
  have hc_van : ∀ j ∈ simplexR r (D + q), Int.fract (∑ t : Fin r, ξ t * (j t : ℝ)) ≤ δ →
      evalBinomZ r D q c j = 0 := fun j hj hfr => by
    have hP0 : MvPolynomial.eval (fun t => (j t : ℚ)) P = 0 := hvan_all j hj hfr
    have hsum_int_q : ((∑ k ∈ simplexR r D, b_int k * ∏ t : Fin r, ((j t).choose (k t) : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast
      calc ∑ k ∈ simplexR r D, (b_int k : ℚ) * ∏ t : Fin r, ((j t).choose (k t) : ℚ)
          = ∑ k ∈ simplexR r D, (scale * c_rat k) * ∏ t : Fin r, ((j t).choose (k t) : ℚ) :=
            Finset.sum_congr rfl fun k hk => by rw [hb_scale k hk]
        _ = scale * ∑ k ∈ simplexR r D, c_rat k * ∏ t : Fin r, ((j t).choose (k t) : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = scale * MvPolynomial.eval (fun t => (j t : ℚ)) P := by rw [hc_rat_eval j]
        _ = 0 := by rw [hP0, mul_zero]
    have hsum_int0 : ∑ k ∈ simplexR r D, b_int k * ∏ t : Fin r, ((j t).choose (k t) : ℤ) = 0 := by
      exact_mod_cast hsum_int_q
    have hcast := congrArg (Int.cast (R := ZMod q)) hsum_int0
    simpa only [evalBinomZ, c, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_zero] using hcast
  -- Step 2: Maximize `qRank k = ∑ t, k t / q` over nonzero `c k`!
  let suppC := (simplexR r D).filter (fun k => c k ≠ 0)
  have hsuppC_ne : suppC.Nonempty := by
    obtain ⟨k0, hk0, hck0⟩ := hb_nz
    exact ⟨k0, Finset.mem_filter.mpr ⟨hk0, hck0⟩⟩
  obtain ⟨k_max, hkmax_mem, hkmax_max⟩ :=
    Finset.exists_max_image suppC (fun k => ∑ t : Fin r, k t / q) hsuppC_ne
  set M : ℕ := ∑ t : Fin r, k_max t / q
  have hM_le : M ≤ (D - 1) / q := by
    have hkmax_D : ∑ t : Fin r, k_max t < D := mem_simplexR.mp (Finset.mem_filter.mp hkmax_mem).1
    have hmul_le : M * q ≤ ∑ t : Fin r, k_max t := by
      dsimp only [M]; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ => Nat.div_mul_le_self (k_max t) q
    have hle1 : M * q ≤ D - 1 := by omega
    exact (Nat.le_div_iff_mul_le hq.pos).mpr hle1
  have hc_rank : ∀ k, c k ≠ 0 → ∑ t : Fin r, k t / q ≤ M := fun k hck => by
    have hkD : k ∈ simplexR r D := by by_contra h; exact hck (hc_supp k h)
    exact hkmax_max k (Finset.mem_filter.mpr ⟨hkD, hck⟩)
  have hc_deg : ∀ k, c k ≠ 0 → ∑ t : Fin r, k t < D := fun k hck => by
    by_contra h; exact hck (hc_supp k (by rwa [mem_simplexR]))
  -- Step 3: Extract `b : Fin r → ℕ` with `∑ b t = M` and `Q := dOpPow' r q b c ≠ 0`!
  let a_star : Fin r → ℕ := fun t => k_max t / q
  have hδ_ne0 : δOpPow r q a_star c ≠ 0 := by
    intro h0
    have hval := congrFun h0 (fun t => k_max t % q)
    rw [δOpPow_eval] at hval
    have heq : (fun i => k_max i % q + a_star i * q) = k_max := by
      funext i; dsimp only [a_star]
      have hdm := Nat.div_add_mod (k_max i) q
      linarith only [hdm, mul_comm q (k_max i / q)]
    rw [heq] at hval
    exact (Finset.mem_filter.mp hkmax_mem).2 hval
  obtain ⟨b, hb_sum, hQ_ne0⟩ := exists_dOpPow'_ne_zero_of_δOpPow_ne_zero c a_star hδ_ne0
  have hb_sum_M : ∑ t : Fin r, b t = M := hb_sum
  set Q : (Fin r → ℕ) → ZMod q := dOpPow' r q b c
  have ⟨hQ_rank, hQ_deg⟩ := dOpPow'_support hq.one_le c M hc_rank hc_deg b
  rw [hb_sum_M] at hQ_rank hQ_deg
  -- Every nonzero `Q k` has `∀ t, k t < q` and `∑ k t + M * q < D`!
  have hQ_lt_q : ∀ k, Q k ≠ 0 → ∀ t : Fin r, k t < q := fun k hk t => by
    have hrk : (∑ i : Fin r, k i / q) + M ≤ M := hQ_rank k hk
    have hsum0 : ∑ i : Fin r, k i / q = 0 := Nat.eq_zero_of_le_zero (by omega)
    have hdiv0 : k t / q = 0 :=
      Nat.eq_zero_of_le_zero (hsum0 ▸ Finset.single_le_sum (f := fun i => k i / q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
    exact (Nat.div_eq_zero_iff_lt hq.pos).mp hdiv0
  have hQ_supp : ∀ k, k ∉ simplexR r D → Q k = 0 := fun k hk => by
    by_contra hne
    have h1 := hQ_deg k hne
    exact hk (mem_simplexR.mpr (by omega))
  -- Therefore `Q` is periodic modulo `q` in every coordinate (`δOp t Q = 0`)!
  have hQ_per : ∀ (t : Fin r) (j : Fin r → ℕ),
      evalBinomZ r D q Q (fun i => if i = t then j i + q else j i) = evalBinomZ r D q Q j := fun t j => by
    have hδ0 : δOp r q t Q = fun _ => 0 := by
      funext k; dsimp only [δOp]
      by_contra hne
      have hlt := hQ_lt_q _ hne t
      simp only [↓reduceIte] at hlt
      omega
    have h1 := evalBinomZ_δOp hq Q hQ_supp t j
    rw [hδ0] at h1
    have hzero : evalBinomZ r D q (fun _ => 0) j = 0 := by simp [evalBinomZ]
    rw [hzero] at h1
    exact (sub_eq_zero.mp h1.symm)
  -- Step 4: Propagate vanishing through `dOpPow' r q b c`!
  have hprop_list : ∀ (l : List (Fin r)),
      (∀ k, applyOpList (l.map (fun t => (dOp r q t)^[b t])) c k ≠ 0 → k ∈ simplexR r D) ∧
      (∀ j : Fin r → ℕ, (∑ i : Fin r, j i) + (l.map b).sum * q < D + q →
        (∃ (m : ℤ) (Ψ : ℝ), 0 ≤ Ψ ∧ Ψ + ((l.map b).sum : ℝ) * Δ ≤ δ ∧
          (∑ i : Fin r, ξ i * (j i : ℝ)) +
            (l.map (fun t => (b t : ℝ) *
              if h : t.val = 0 then (0 : ℝ) else Int.fract ((q : ℝ) * ξ ⟨t.val - 1, by omega⟩))).sum =
            (m : ℝ) + Ψ) →
        evalBinomZ r D q (applyOpList (l.map (fun t => (dOp r q t)^[b t])) c) j = 0) := by
    intro l; induction l with
    | nil =>
      refine ⟨fun k hk => by by_contra h; exact hk (hc_supp k h), ?_⟩
      intro j hjL ⟨m, Ψ, hΨ0, hΨδ, hphase⟩
      simp only [List.map_nil, List.sum_nil, Nat.cast_zero, zero_mul, add_zero] at hjL hΨδ hphase
      have hΨ_lt1 : Ψ < 1 := lt_of_le_of_lt hΨδ hδ_lt1
      have hfr_eq : Int.fract (∑ i : Fin r, ξ i * (j i : ℝ)) = Ψ := by
        rw [hphase, add_comm, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hΨ0, hΨ_lt1⟩]
      exact hc_van j (mem_simplexR.mpr hjL) (by rw [hfr_eq]; exact hΨδ)
    | cons t ts ih =>
      rcases ih with ⟨ih_supp, ih_van⟩
      set f0 := applyOpList (ts.map (fun s => (dOp r q s)^[b s])) c
      set S_ts : ℕ := (ts.map b).sum
      set Φ_ts : ℝ := (ts.map (fun s => (b s : ℝ) *
        if h : s.val = 0 then (0 : ℝ) else Int.fract ((q : ℝ) * ξ ⟨s.val - 1, by omega⟩))).sum
      -- Iterate `evalBinomZ_dOp_propagate` `n` times on `f0`!
      have hiter : ∀ (n : ℕ),
          (∀ k, (dOp r q t)^[n] f0 k ≠ 0 → k ∈ simplexR r D) ∧
          (∀ j : Fin r → ℕ, (∑ i : Fin r, j i) + (n + S_ts) * q < D + q →
            (∃ (m : ℤ) (Ψ : ℝ), 0 ≤ Ψ ∧ Ψ + ((n + S_ts : ℕ) : ℝ) * Δ ≤ δ ∧
              (∑ i : Fin r, ξ i * (j i : ℝ)) +
                ((n : ℝ) * (if h : t.val = 0 then (0 : ℝ) else Int.fract ((q : ℝ) * ξ ⟨t.val - 1, by omega⟩)) + Φ_ts) =
                (m : ℝ) + Ψ) →
            evalBinomZ r D q ((dOp r q t)^[n] f0) j = 0) := by
        intro n; induction n with
        | zero =>
          refine ⟨ih_supp, ?_⟩
          intro j hjL ⟨m, Ψ, hΨ0, hΨδ, hphase⟩
          simp only [Nat.cast_zero, zero_mul, zero_add] at hjL hΨδ hphase
          exact ih_van j hjL ⟨m, Ψ, hΨ0, hΨδ, hphase⟩
        | succ n ihn =>
          rcases ihn with ⟨ihn_supp, ihn_van⟩
          have hsupp_succ : ∀ k, (dOp r q t)^[n + 1] f0 k ≠ 0 → k ∈ simplexR r D := fun k hk => by
            rw [Function.iterate_succ_apply'] at hk
            have hdeg := (dOp_support (M := D) hq.one_le t ((dOp r q t)^[n] f0)
              (fun k' hk' => le_trans (Finset.sum_le_sum fun i _ => Nat.div_le_self (k' i) q)
                (mem_simplexR.mp (ihn_supp k' hk')).le)
              (fun k' hk' => mem_simplexR.mp (ihn_supp k' hk'))).2
            have hlt := hdeg k hk
            exact mem_simplexR.mpr (by omega)
          refine ⟨hsupp_succ, ?_⟩
          intro j hjL ⟨m, Ψ, hΨ0, hΨδ, hphase⟩
          rw [Function.iterate_succ_apply']
          have hfn_supp : ∀ k, k ∉ simplexR r D → (dOp r q t)^[n] f0 k = 0 := fun k hk => by
            by_contra hne; exact hk (ihn_supp k hne)
          set L' := D + q - (n + S_ts) * q
          have hL'_eq : (n + S_ts) * q + q = (n + 1 + S_ts) * q := by ring
          have hjL' : (∑ i : Fin r, j i) + q < L' := by dsimp only [L']; omega
          refine evalBinomZ_dOp_propagate hq _ hfn_supp ξ Δ hα_mono
            (fun _ => hα_gap0) hα_gap t L'
            ((n : ℝ) * (if h : t.val = 0 then (0 : ℝ) else Int.fract ((q : ℝ) * ξ ⟨t.val - 1, by omega⟩)) + Φ_ts)
            (δ - ((n + S_ts : ℕ) : ℝ) * Δ) ?_ j hjL' ?_
          · intro j' hj' ⟨m', Ψ', hΨ'0, hΨ'le, hph'⟩
            have hj'_sum : (∑ i : Fin r, j' i) + (n + S_ts) * q < D + q := by dsimp only [L'] at hj'; omega
            exact ihn_van j' hj'_sum ⟨m', Ψ', hΨ'0, by linarith only [hΨ'le], hph'⟩
          · refine ⟨m, Ψ, hΨ0, ?_, ?_⟩
            · push_cast at hΨδ ⊢; linarith only [hΨδ]
            · push_cast at hphase ⊢; linarith only [hphase]
      simpa only [List.map_cons, applyOpList, List.sum_cons] using hiter (b t)
  have hQ_van_shift := (hprop_list (List.finRange r)).2
  have hsum_b_list : ((List.finRange r).map b).sum = M := by rw [← Fin.sum_univ_def, hb_sum]
  set Φ0 : ℝ := ((List.finRange r).map (fun t => (b t : ℝ) *
    if h : t.val = 0 then (0 : ℝ) else Int.fract ((q : ℝ) * ξ ⟨t.val - 1, by omega⟩))).sum
  -- Step 5: Pick `k_min` with `Q k_min ≠ 0` and minimal coordinate sum `∑ k_min t`!
  let suppQ := (simplexR r D).filter (fun k => Q k ≠ 0)
  have hsuppQ_ne : suppQ.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hQ_ne0; funext k
    by_contra hqk
    have hkD : k ∈ simplexR r D := by by_contra h; exact hqk (hQ_supp k h)
    have hmem : k ∈ suppQ := Finset.mem_filter.mpr ⟨hkD, hqk⟩
    rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
  obtain ⟨k_min, hkmin_mem, hkmin_min⟩ :=
    Finset.exists_min_image suppQ (fun k => ∑ t : Fin r, k t) hsuppQ_ne
  have hQkmin_ne : Q k_min ≠ 0 := (Finset.mem_filter.mp hkmin_mem).2
  -- Step 5a: On one hand, `evalBinomZ Q k_min = Q k_min ≠ 0` (4 lines!)
  have hev_ne0 : evalBinomZ r D q Q k_min ≠ 0 := by
    dsimp only [evalBinomZ]
    have hterm : ∀ k ∈ simplexR r D,
        Q k * ∏ t : Fin r, ((k_min t).choose (k t) : ZMod q) =
          if k = k_min then Q k_min else 0 := fun k hkD => by
      split_ifs with heq
      · subst heq; simp [Nat.choose_self]
      · by_cases hQk : Q k = 0
        · simp [hQk]
        · have hge : ∑ t : Fin r, k_min t ≤ ∑ t : Fin r, k t :=
            hkmin_min k (Finset.mem_filter.mpr ⟨hkD, hQk⟩)
          have hex_gt : ∃ t : Fin r, k_min t < k t := by
            by_contra hle; push Not at hle
            apply heq; funext t; by_contra hne_t
            have hsum_lt : ∑ s : Fin r, k s < ∑ s : Fin r, k_min s :=
              Finset.sum_lt_sum (fun s _ => hle s) ⟨t, Finset.mem_univ _, lt_of_le_of_ne (hle t) hne_t⟩
            omega
          obtain ⟨t, ht⟩ := hex_gt
          have hprod0 : ∏ s : Fin r, ((k_min s).choose (k s) : ZMod q) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) (by rw [Nat.choose_eq_zero_of_lt ht, Nat.cast_zero])
          rw [hprod0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_filter.mp hkmin_mem).1]
    exact hQkmin_ne
  -- Step 5b: On the other hand, find a shift `0` or `q e_t` landing `ξ · k_min + Φ0` in `[0, Δ]`,
  -- so `evalBinomZ Q k_min = evalBinomZ Q (shifted) = 0`!
  set θ : ℝ := Int.fract ((∑ t : Fin r, ξ t * (k_min t : ℝ)) + Φ0)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  have hkmin_deg : (∑ t : Fin r, k_min t) + M * q < D := hQ_deg k_min hQkmin_ne
  have hMΔ_le : ((M + 1 : ℕ) : ℝ) * Δ ≤ δ := by
    have hΔ_nn : 0 ≤ Δ := le_trans (Int.fract_nonneg _) hα_gap0
    have hM1 : ((M + 1 : ℕ) : ℝ) ≤ (((D - 1) / q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hM_le 1
    exact le_trans (mul_le_mul_of_nonneg_right hM1 hΔ_nn) hΔ_le
  have hΔ_M_le : Δ + (M : ℝ) * Δ ≤ δ := by push_cast at hMΔ_le; linarith only [hMΔ_le]
  have hev_zero : evalBinomZ r D q Q k_min = 0 := by
    by_cases hθ_small : θ ≤ Δ
    · refine hQ_van_shift k_min (by rw [hsum_b_list]; omega)
        ⟨⌊(∑ t : Fin r, ξ t * (k_min t : ℝ)) + Φ0⌋, θ, hθ0, ?_, ?_⟩
      · rw [hsum_b_list]; linarith only [hθ_small, hΔ_M_le]
      · unfold θ Int.fract; ring
    · push Not at hθ_small
      -- Then `1 - θ < 1 - Δ ≤ Int.fract (q * ξ (r - 1))`, so pick minimal `t` with `1 - θ ≤ Int.fract (q * ξ t)`!
      have hex_ge : ∃ t : Fin r, 1 - θ ≤ Int.fract ((q : ℝ) * ξ t) :=
        ⟨⟨r - 1, by omega⟩, by linarith only [hθ_small, hα_gap1]⟩
      let goodT := Finset.univ.filter (fun t : Fin r => 1 - θ ≤ Int.fract ((q : ℝ) * ξ t))
      have hgoodT_ne : goodT.Nonempty := by
        obtain ⟨t, ht⟩ := hex_ge; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
      obtain ⟨t0, ht0_mem, ht0_min⟩ := Finset.exists_min_image goodT (fun t : Fin r => t.val) hgoodT_ne
      have ht0_ge : 1 - θ ≤ Int.fract ((q : ℝ) * ξ t0) := (Finset.mem_filter.mp ht0_mem).2
      have hΨ_le : θ + Int.fract ((q : ℝ) * ξ t0) - 1 ≤ Δ := by
        by_cases ht0_0 : t0.val = 0
        · have heq : t0 = ⟨0, hr⟩ := Fin.ext ht0_0
          rw [heq]; linarith only [hθ1, hα_gap0]
        · set t_prev : Fin r := ⟨t0.val - 1, by omega⟩
          have hnot_mem : t_prev ∉ goodT := fun hm => by
            have := ht0_min t_prev hm; dsimp only [t_prev] at this; omega
          have hlt_prev : Int.fract ((q : ℝ) * ξ t_prev) < 1 - θ := by
            by_contra hge; push Not at hge
            exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
          have hgap := hα_gap t_prev (by dsimp only [t_prev]; omega)
          have heq : (⟨t_prev.val + 1, by dsimp only [t_prev]; omega⟩ : Fin r) = t0 := by
            ext; dsimp only [t_prev]; omega
          rw [heq] at hgap
          linarith only [hlt_prev, hgap]
      rw [← hQ_per t0 k_min]
      have hsum_sh : ∑ i : Fin r, (if i = t0 then k_min i + q else k_min i) = (∑ i : Fin r, k_min i) + q := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t0),
            ← Finset.add_sum_erase Finset.univ k_min (Finset.mem_univ t0)]
        simp only [↓reduceIte]
        have hrest : ∑ x ∈ Finset.univ.erase t0, (if x = t0 then k_min x + q else k_min x) =
            ∑ x ∈ Finset.univ.erase t0, k_min x :=
          Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
        rw [hrest]; ring
      have hdot_sh : ∑ i : Fin r, ξ i * ((if i = t0 then k_min i + q else k_min i : ℕ) : ℝ) =
          (∑ i : Fin r, ξ i * (k_min i : ℝ)) + (q : ℝ) * ξ t0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t0),
            ← Finset.add_sum_erase Finset.univ (fun i => ξ i * (k_min i : ℝ)) (Finset.mem_univ t0)]
        simp only [↓reduceIte, Nat.cast_add]
        have hrest : ∑ x ∈ Finset.univ.erase t0, ξ x * ((if x = t0 then k_min x + q else k_min x : ℕ) : ℝ) =
            ∑ x ∈ Finset.univ.erase t0, ξ x * (k_min x : ℝ) :=
          Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
        rw [hrest]; ring
      refine hQ_van_shift (fun i => if i = t0 then k_min i + q else k_min i)
        (by rw [hsum_sh, hsum_b_list]; omega)
        ⟨⌊(∑ t : Fin r, ξ t * (k_min t : ℝ)) + Φ0⌋ + ⌊(q : ℝ) * ξ t0⌋ + 1,
          θ + Int.fract ((q : ℝ) * ξ t0) - 1,
          by linarith only [ht0_ge], ?_, ?_⟩
      · rw [hsum_b_list]; linarith only [hΨ_le, hΔ_M_le]
      · rw [hdot_sh]
        have hfr1 : (∑ t : Fin r, ξ t * (k_min t : ℝ)) + Φ0 =
            (⌊(∑ t : Fin r, ξ t * (k_min t : ℝ)) + Φ0⌋ : ℝ) + θ := by unfold θ Int.fract; ring
        have hfr2 : (q : ℝ) * ξ t0 = (⌊(q : ℝ) * ξ t0⌋ : ℝ) + Int.fract ((q : ℝ) * ξ t0) := by
          unfold Int.fract; ring
        push_cast; linarith only [hfr1, hfr2]
  exact hev_ne0 hev_zero

/-! ## Section 2: 초등 체비셰프 구간 소수 개수 하계 (`card_primes_in_band_ge`) -/

/-- 구간 `[A, B]` 안의 소수 집합. -/
def primesInBand (A B : ℕ) : Finset ℕ :=
  (Finset.Icc A B).filter Nat.Prime

/-- 초등 체비셰프 하계: `X ≥ 10`에 대해 `[1, X]` 안의 소수 개수는 `(X * log 2) / log X - 2` 이상이다. -/
private lemma card_primes_le_ge {X : ℕ} (hX : 10 ≤ X) :
    ((X : ℝ) * Real.log 2) / Real.log (X : ℝ) - 2 ≤ ((primesInBand 1 X).card : ℝ) := by
  set n : ℕ := X / 2
  have hn_ge4 : 4 ≤ n := by omega
  have h2n_le : 2 * n ≤ X := Nat.mul_div_le X 2
  have hX_le : X ≤ 2 * n + 1 := by omega
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  -- Every prime `p ∣ n.centralBinom` satisfies `p ∈ primesInBand 1 X` and `p ^ (factorization p) ≤ X`!
  have hpf_sub : n.centralBinom.primeFactors ⊆ primesInBand 1 X := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ (2 * n).choose n := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ 2 * n := by
      have hdvd_fac : p ∣ (2 * n).factorial := by
        have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
        exact dvd_trans hdvd ⟨n.factorial * (2 * n - n).factorial, by linarith only [hmul]⟩
      exact (hpr.dvd_factorial).mp hdvd_fac
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, by omega⟩, hpr⟩
  have hcb_le_pow : n.centralBinom ≤ X ^ (primesInBand 1 X).card := by
    calc n.centralBinom
        = ∏ p ∈ n.centralBinom.primeFactors, p ^ n.centralBinom.factorization p :=
          Nat.prod_primeFactors_pow_factorization hcb_pos.ne'
      _ ≤ ∏ _p ∈ n.centralBinom.primeFactors, X := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hle_log : n.centralBinom.factorization p ≤ Nat.log p (2 * n) :=
            Nat.factorization_choose_le_log
          calc p ^ n.centralBinom.factorization p
              ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hpr.pos hle_log
            _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)
            _ ≤ X := h2n_le
      _ = X ^ n.centralBinom.primeFactors.card := by simp
      _ ≤ X ^ (primesInBand 1 X).card :=
          Nat.pow_le_pow_right (by omega) (Finset.card_le_card hpf_sub)
  have h4n : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn_ge4
  have h4n_le : (4 : ℝ) ^ n ≤ (X : ℝ) * (X : ℝ) ^ (primesInBand 1 X).card := by
    have h1 : 4 ^ n ≤ X * X ^ (primesInBand 1 X).card :=
      le_trans h4n.le (Nat.mul_le_mul (by omega) hcb_le_pow)
    exact_mod_cast h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hX_ne0 : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ineq := Real.log_le_log (by positivity) h4n_le
  rw [Real.log_pow, Real.log_mul hX_ne0 (pow_ne_zero _ hX_ne0), Real.log_pow] at hlog_ineq
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
  rw [hlog4] at hlog_ineq
  have h2n_ge : (X : ℝ) - 1 ≤ 2 * (n : ℝ) := by
    have h1 : (X : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast hX_le
    linarith only [h1]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_logX : Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X))
  rw [sub_le_iff_le_add, div_le_iff₀ hlogX_pos]
  nlinarith only [hlog_ineq, h2n_ge, hlog2_pos, hlog2_le_logX, hlogX_pos]

/-- 초등 체비셰프 상계: `Y ≥ 16`에 대해 `[1, Y]` 안의 소수 개수는 `√Y + 4 * Y * log 2 / log Y` 이하이다. -/
private lemma card_primes_le_le {Y : ℕ} (hY : 16 ≤ Y) :
    ((primesInBand 1 Y).card : ℝ) ≤ Real.sqrt (Y : ℝ) + 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) := by
  set S_lo : Finset ℕ := (primesInBand 1 Y).filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt (Y : ℝ))
  set S_hi : Finset ℕ := (primesInBand 1 Y).filter (fun p : ℕ => Real.sqrt (Y : ℝ) < (p : ℝ))
  have hcard_split : (primesInBand 1 Y).card = S_lo.card + S_hi.card := by
    have hnot : S_hi = (primesInBand 1 Y).filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt (Y : ℝ)) := by
      ext p; simp [S_hi, not_le]
    rw [hnot, Finset.card_filter_add_card_filter_not]
  have hlo_le : (S_lo.card : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    have hsub : S_lo ⊆ Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊ := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hpIcc := (Finset.mem_filter.mp hp1.1).1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpIcc).1, Nat.le_floor hp1.2⟩
    have h1 : S_lo.card ≤ ⌊Real.sqrt (Y : ℝ)⌋₊ := by
      simpa using Finset.card_le_card hsub
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.sqrt_nonneg _))
  have hhi_le : (S_hi.card : ℝ) ≤ 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) := by
    have hsub_prim : S_hi ⊆ (Finset.range (Y + 1)).filter Nat.Prime := by
      intro p hp
      have hp1 := (Finset.mem_filter.mp hp).1
      have hpIcc := (Finset.mem_filter.mp hp1).1
      have hpr := (Finset.mem_filter.mp hp1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hpIcc).2; omega), hpr⟩
    have hprod_le : (∏ p ∈ S_hi, p) ≤ 4 ^ Y := by
      calc ∏ p ∈ S_hi, p
          ≤ ∏ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, p :=
            Finset.prod_le_prod_of_subset_of_one_le hsub_prim fun p hp _ =>
              (Finset.mem_filter.mp hp).2.one_lt.le
        _ = primorial Y := rfl
        _ ≤ 4 ^ Y := primorial_le_four_pow Y
    have hsqrt_pos : 0 < Real.sqrt (Y : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Y))
    have hpow_le : (Real.sqrt (Y : ℝ)) ^ S_hi.card ≤ (4 : ℝ) ^ Y := by
      calc (Real.sqrt (Y : ℝ)) ^ S_hi.card
          = ∏ _p ∈ S_hi, Real.sqrt (Y : ℝ) := by simp
        _ ≤ ∏ p ∈ S_hi, (p : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => hsqrt_pos.le) fun p hp => (Finset.mem_filter.mp hp).2.le
        _ = ((∏ p ∈ S_hi, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
        _ ≤ (4 : ℝ) ^ Y := by exact_mod_cast hprod_le
    have hlog := Real.log_le_log (pow_pos hsqrt_pos _) hpow_le
    rw [Real.log_pow, Real.log_pow, Real.log_sqrt (by exact_mod_cast (by omega : 0 ≤ Y))] at hlog
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    rw [hlog4] at hlog
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
    rw [le_div_iff₀ hlogY_pos]
    linarith only [hlog]
  rw [hcard_split, Nat.cast_add]
  linarith only [hlo_le, hhi_le]

/-- **핵심 보조정리 60.2 (`card_primes_in_band_ge` — 초등 체비셰프 구간 소수 개수 하계)**:
$X \ge 10^6$이면 구간 $[\lfloor X/16 \rfloor + 1, X]$ 안의 소수 개수는 $\frac{X}{4 \log X}$ 이상이다! -/
theorem card_primes_in_band_ge {X : ℕ} (hX : 10 ^ 6 ≤ X) :
    (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ ((primesInBand (X / 16 + 1) X).card : ℝ) := by
  set Y : ℕ := X / 16
  have hY_ge : 16 ≤ Y := by omega
  have hdisj : Disjoint (primesInBand 1 Y) (primesInBand (Y + 1) X) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  have hunion : primesInBand 1 X = primesInBand 1 Y ∪ primesInBand (Y + 1) X := by
    ext p; simp only [primesInBand, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      by_cases hle : p ≤ Y
      · exact Or.inl ⟨⟨h1, hle⟩, hpr⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hpr⟩
    · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩)
      · exact ⟨⟨h1, by omega⟩, hpr⟩
      · exact ⟨⟨by omega, h2⟩, hpr⟩
  have hcard_eq : (primesInBand 1 X).card = (primesInBand 1 Y).card + (primesInBand (Y + 1) X).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hlo := card_primes_le_ge (by omega : 10 ≤ X)
  have hhi := card_primes_le_le hY_ge
  have hX_r : (10 ^ 6 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hY_r_le : (Y : ℝ) ≤ (X : ℝ) / 16 := by
    have h1 : 16 * Y ≤ X := Nat.mul_div_le X 16
    have h2 : 16 * (Y : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hY_r_ge : (X : ℝ) / 32 ≤ (Y : ℝ) := by
    have h1 : X ≤ 32 * Y := by omega
    have h2 : (X : ℝ) ≤ 32 * (Y : ℝ) := by exact_mod_cast h1
    linarith only [h2]
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith only [hX_r])
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlog2_ge : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 0.70 := by linarith only [Real.log_two_lt_d9]
  -- `log X ≥ 6 * log 10 ≥ 13.8` and `log Y ≥ log X - log 32 ≥ log X - 3.5 ≥ 0.7 * log X`!
  have hlogX_ge12 : (12 : ℝ) ≤ Real.log (X : ℝ) := by
    have h2_18 : (2 : ℝ) ^ (18 : ℕ) ≤ (X : ℝ) := by
      calc (2 : ℝ) ^ (18 : ℕ) = 262144 := by norm_num
        _ ≤ (10 ^ 6 : ℝ) := by norm_num
        _ ≤ (X : ℝ) := hX_r
    have h1 := Real.log_le_log (by positivity) h2_18
    rw [Real.log_pow] at h1
    push_cast at h1; linarith only [h1, hlog2_ge]
  have hlogY_ge : (7 : ℝ) / 10 * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hY_r_ge
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; ring
    rw [hlog32] at h1
    linarith only [h1, hlog2_le, hlogX_ge12]
  -- `4 * Y * log 2 / log Y ≤ (X / 4) * log 2 / (0.7 * log X) = (5/14) * X * log 2 / log X`!
  have hterm_hi : 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ) ≤
      (5 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) := by
    have hnum : 4 * (Y : ℝ) * Real.log 2 ≤ ((X : ℝ) * Real.log 2) / 4 := by
      have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_ge]
      nlinarith only [hY_r_le, hlog2_pos]
    calc 4 * (Y : ℝ) * Real.log 2 / Real.log (Y : ℝ)
        ≤ (((X : ℝ) * Real.log 2) / 4) / ((7 : ℝ) / 10 * Real.log (X : ℝ)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlogY_ge
      _ = (5 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) := by ring
  -- `√Y + 2 ≤ X / (10 * log X)` (since `log X ≤ √X / 10` for `X ≥ 10^6`, specifically `log X ≤ 2 * X^(1/4)`!)
  have hsqrtY_le : Real.sqrt (Y : ℝ) + 2 ≤ (X : ℝ) / (10 * Real.log (X : ℝ)) := by
    have hsqrt_le : Real.sqrt (Y : ℝ) ≤ Real.sqrt (X : ℝ) / 4 := by
      calc Real.sqrt (Y : ℝ) ≤ Real.sqrt ((X : ℝ) / 16) := Real.sqrt_le_sqrt hY_r_le
        _ = Real.sqrt (X : ℝ) / Real.sqrt 16 := Real.sqrt_div (by positivity) 16
        _ = Real.sqrt (X : ℝ) / 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [show (1000 : ℝ) = Real.sqrt (10 ^ 6) by rw [show (10 ^ 6 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hX_r
    -- Elementary: `log X = 4 * log (X^(1/4)) ≤ 4 * X^(1/4)` (using `log u ≤ u`), and `X^(1/4) = √(√X)`!
    have hlog_le_sqrt : Real.log (X : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h1 : Real.log (Real.sqrt (Real.sqrt (X : ℝ))) ≤ Real.sqrt (Real.sqrt (X : ℝ)) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))) (by linarith)
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by positivity)] at h1
      linarith only [h1]
    have hmul_le : (Real.sqrt (X : ℝ) / 4 + 2) * (10 * Real.log (X : ℝ)) ≤ (X : ℝ) := by
      set s := Real.sqrt (X : ℝ)
      have hs_sq : s * s = (X : ℝ) := Real.mul_self_sqrt (by positivity)
      have hs_ge : 1000 ≤ s := hsqrt_ge
      have hss_le : Real.sqrt s ≤ s / 30 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith only [hs_ge]
      have hlog_le_s : Real.log (X : ℝ) ≤ 4 * (s / 30) := by linarith only [hlog_le_sqrt, hss_le]
      nlinarith only [hs_sq, hs_ge, hlog_le_s, hlogX_pos]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hsqrt_le, hmul_le, hlogX_pos]
  -- Combine: `card ≥ (9/14) * X * log 2 / log X - X / (10 * log X) ≥ X / (4 * log X)`!
  have hcard_r : ((primesInBand (Y + 1) X).card : ℝ) =
      ((primesInBand 1 X).card : ℝ) - ((primesInBand 1 Y).card : ℝ) := by
    have : ((primesInBand 1 X).card : ℝ) = ((primesInBand 1 Y).card : ℝ) + ((primesInBand (Y + 1) X).card : ℝ) := by
      exact_mod_cast hcard_eq
    linarith only [this]
  rw [hcard_r]
  have hmain : (X : ℝ) / (4 * Real.log (X : ℝ)) + (X : ℝ) / (10 * Real.log (X : ℝ)) ≤
      (9 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) := by
    have hlhs : (X : ℝ) / (4 * Real.log (X : ℝ)) + (X : ℝ) / (10 * Real.log (X : ℝ)) =
        (7 : ℝ) / 20 * ((X : ℝ) / Real.log (X : ℝ)) := by field_simp [hlogX_pos.ne']; ring
    have hrhs : (9 : ℝ) / 14 * ((X : ℝ) * Real.log 2 / Real.log (X : ℝ)) =
        ((9 : ℝ) / 14 * Real.log 2) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith only [hlog2_ge]
  linarith only [hlo, hhi, hterm_hi, hsqrtY_le, hmain]

/-! ## Section 3: 실수 페예르 핵 소수 평균 보조정리 (`exists_prime_hit_all_buckets`) -/

/-- 망원 삼각합 1: `2 sin(π θ) ∑_{n ∈ Icc A B} cos(2π n θ) = sin(π(2B+1)θ) - sin(π(2A-1)θ)`. -/
private lemma two_sin_mul_sum_cos_Icc (A B : ℕ) (hAB : A ≤ B) (θ : ℝ) :
    2 * Real.sin (Real.pi * θ) * (∑ n ∈ Finset.Icc A B, Real.cos (2 * Real.pi * (n : ℝ) * θ)) =
      Real.sin (Real.pi * (2 * (B : ℝ) + 1) * θ) - Real.sin (Real.pi * (2 * (A : ℝ) - 1) * θ) := by
  have hstep : ∀ n : ℕ,
      2 * Real.sin (Real.pi * θ) * Real.cos (2 * Real.pi * (n : ℝ) * θ) =
        Real.sin (Real.pi * (2 * (n : ℝ) + 1) * θ) - Real.sin (Real.pi * (2 * (n : ℝ) - 1) * θ) := fun n => by
    have h1 := Real.sin_add (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have h2 := Real.sin_sub (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have ha1 : 2 * Real.pi * (n : ℝ) * θ + Real.pi * θ = Real.pi * (2 * (n : ℝ) + 1) * θ := by ring
    have ha2 : 2 * Real.pi * (n : ℝ) * θ - Real.pi * θ = Real.pi * (2 * (n : ℝ) - 1) * θ := by ring
    rw [ha1] at h1; rw [ha2] at h2
    linarith only [h1, h2]
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun n _ => hstep n]
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc A k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hmatch : Real.pi * (2 * ((k + 1 : ℕ) : ℝ) - 1) * θ = Real.pi * (2 * (k : ℝ) + 1) * θ := by
      push_cast; ring
    rw [hmatch]; ring

/-- 망원 삼각합 2: `2 sin(π θ) ∑_{n ∈ Icc A B} sin(2π n θ) = cos(π(2A-1)θ) - cos(π(2B+1)θ)`. -/
private lemma two_sin_mul_sum_sin_Icc (A B : ℕ) (hAB : A ≤ B) (θ : ℝ) :
    2 * Real.sin (Real.pi * θ) * (∑ n ∈ Finset.Icc A B, Real.sin (2 * Real.pi * (n : ℝ) * θ)) =
      Real.cos (Real.pi * (2 * (A : ℝ) - 1) * θ) - Real.cos (Real.pi * (2 * (B : ℝ) + 1) * θ) := by
  have hstep : ∀ n : ℕ,
      2 * Real.sin (Real.pi * θ) * Real.sin (2 * Real.pi * (n : ℝ) * θ) =
        Real.cos (Real.pi * (2 * (n : ℝ) - 1) * θ) - Real.cos (Real.pi * (2 * (n : ℝ) + 1) * θ) := fun n => by
    have h1 := Real.cos_add (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have h2 := Real.cos_sub (2 * Real.pi * (n : ℝ) * θ) (Real.pi * θ)
    have ha1 : 2 * Real.pi * (n : ℝ) * θ + Real.pi * θ = Real.pi * (2 * (n : ℝ) + 1) * θ := by ring
    have ha2 : 2 * Real.pi * (n : ℝ) * θ - Real.pi * θ = Real.pi * (2 * (n : ℝ) - 1) * θ := by ring
    rw [ha1] at h1; rw [ha2] at h2
    linarith only [h1, h2]
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun n _ => hstep n]
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc A k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hmatch : Real.pi * (2 * ((k + 1 : ℕ) : ℝ) - 1) * θ = Real.pi * (2 * (k : ℝ) + 1) * θ := by
      push_cast; ring
    rw [hmatch]; ring

/-- 코사인 합 상계: `sin(π θ) ≠ 0`이면 `|∑_{n ∈ Icc A B} cos(2π n θ)| ≤ 1 / |sin(π θ)|`. -/
private lemma abs_sum_cos_Icc_le (A B : ℕ) (hAB : A ≤ B) (θ : ℝ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    |∑ n ∈ Finset.Icc A B, Real.cos (2 * Real.pi * (n : ℝ) * θ)| ≤ 1 / |Real.sin (Real.pi * θ)| := by
  have h1 := congrArg abs (two_sin_mul_sum_cos_Icc A B hAB θ)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  have h2 : |Real.sin (Real.pi * (2 * (B : ℝ) + 1) * θ) - Real.sin (Real.pi * (2 * (A : ℝ) - 1) * θ)| ≤ 2 := by
    calc _ ≤ |Real.sin (Real.pi * (2 * (B : ℝ) + 1) * θ)| + |Real.sin (Real.pi * (2 * (A : ℝ) - 1) * θ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have h3 : 2 * |Real.sin (Real.pi * θ)| * |∑ n ∈ Finset.Icc A B, Real.cos (2 * Real.pi * (n : ℝ) * θ)| ≤ 2 := by
    linarith only [h1, h2]
  have hpos : 0 < |Real.sin (Real.pi * θ)| := abs_pos.mpr hsin
  rw [le_div_iff₀ hpos]; linarith only [h3]

/-- 페예르 핵 항등식:
`(∑_{j=0}^M cos(2π j θ))^2 + (∑_{j=0}^M sin(2π j θ))^2 = (M + 1) + 2 ∑_{k=1}^M (M + 1 - k) cos(2π k θ)`. -/
private lemma fejer_kernel_identity (M : ℕ) (θ : ℝ) :
    (∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
    (∑ j ∈ Finset.range (M + 1), Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 =
      ((M + 1 : ℕ) : ℝ) +
      2 * ∑ k ∈ Finset.Icc 1 M, (((M + 1 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) := by
  have hexp :
      (∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
      (∑ j ∈ Finset.range (M + 1), Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 =
      ∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
        Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hsub := Real.cos_sub (2 * Real.pi * (j : ℝ) * θ) (2 * Real.pi * (l : ℝ) * θ)
    have harg : 2 * Real.pi * (j : ℝ) * θ - 2 * Real.pi * (l : ℝ) * θ =
        2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ := by ring
    rw [harg] at hsub; linarith only [hsub]
  rw [hexp]; clear hexp
  -- Induction on `M`!
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : ∑ j ∈ Finset.range (M + 2), ∑ l ∈ Finset.range (M + 2),
          Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ) =
        (∑ j ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1),
          Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ)) +
        1 + 2 * ∑ k ∈ Finset.Icc 1 (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
      rw [Finset.sum_range_succ]
      have hinner : ∀ j ∈ Finset.range (M + 1),
          ∑ l ∈ Finset.range (M + 2), Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ) =
          (∑ l ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * ((j : ℝ) - (l : ℝ)) * θ)) +
          Real.cos (2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) := fun j hj => by
        rw [Finset.sum_range_succ]
        have hjle : j ≤ M + 1 := by have := Finset.mem_range.mp hj; omega
        have harg : 2 * Real.pi * ((j : ℝ) - ((M + 1 : ℕ) : ℝ)) * θ =
            -(2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) := by
          rw [Nat.cast_sub hjle]; ring
        rw [harg, Real.cos_neg]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (f := fun l => Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℝ) - (l : ℝ)) * θ))]
      have hdiag : Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℝ) - ((M + 1 : ℕ) : ℝ)) * θ) = 1 := by
        simp
      rw [hdiag]
      have hbij : ∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) =
          ∑ k ∈ Finset.Icc 1 (M + 1), Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
        refine Finset.sum_bij (fun j _ => M + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ h; have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
        · intro k hk; have := Finset.mem_Icc.mp hk
          exact ⟨M + 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; rfl
      have hbij2 : ∑ l ∈ Finset.range (M + 1),
            Real.cos (2 * Real.pi * (((M + 1 : ℕ) : ℝ) - (l : ℝ)) * θ) =
          ∑ j ∈ Finset.range (M + 1), Real.cos (2 * Real.pi * ((M + 1 - j : ℕ) : ℝ) * θ) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hle : l ≤ M + 1 := by have := Finset.mem_range.mp hl; omega
        rw [Nat.cast_sub hle]
      rw [hbij2, hbij]; ring
    rw [hsplit, ih]
    have hIcc_succ : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc_succ, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        (((M + 2 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) =
        (((M + 1 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) +
        Real.cos (2 * Real.pi * (k : ℝ) * θ) := fun k hk => by
      have hk_le : k ≤ M := (Finset.mem_Icc.mp hk).2
      have hsub : M + 2 - k = (M + 1 - k) + 1 := by omega
      rw [hsub]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp only [show M + 2 - (M + 1) = 1 by omega, Nat.cast_one, one_mul]
    push_cast; ring

/-- 페예르 핵 상계: `sin(π θ) ≠ 0`이면
`1 + 2 ∑_{k=1}^M (1 - k/(M+1)) cos(2π k θ) ≤ 2 / ((M + 1) * sin(π θ)^2)`. -/
private lemma fejer_kernel_le (M : ℕ) (θ : ℝ) (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    1 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * θ) ≤
      2 / (((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * θ) ^ 2) := by
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hident := fejer_kernel_identity M θ
  have hlhs_eq :
      1 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * θ) =
      (((M + 1 : ℕ) : ℝ) +
        2 * ∑ k ∈ Finset.Icc 1 M, (((M + 1 - k : ℕ) : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * θ))) /
        ((M + 1 : ℕ) : ℝ) := by
    rw [add_div, div_self hM1_pos.ne', mul_div_assoc, Finset.sum_div]
    congr 2; refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ M + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
    rw [Nat.cast_sub hk_le]; field_simp [hM1_pos.ne']
  rw [hlhs_eq, ← hident]
  have hIcc_eq : Finset.range (M + 1) = Finset.Icc 0 M := by ext j; simp
  rw [hIcc_eq]
  have hcos_bd : |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)| ≤ 2 := by
    rw [two_sin_mul_sum_cos_Icc 0 M (Nat.zero_le M) θ]
    calc _ ≤ |Real.sin (Real.pi * (2 * (M : ℝ) + 1) * θ)| + |Real.sin (Real.pi * (2 * (0 : ℝ) - 1) * θ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have hsin_bd : |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)| ≤ 2 := by
    rw [two_sin_mul_sum_sin_Icc 0 M (Nat.zero_le M) θ]
    calc _ ≤ |Real.cos (Real.pi * (2 * (0 : ℝ) - 1) * θ)| + |Real.cos (Real.pi * (2 * (M : ℝ) + 1) * θ)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hsq1 : (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)| ≤ |2| by simpa using hcos_bd)
    linarith only [this]
  have hsq2 : (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)| ≤ |2| by simpa using hsin_bd)
    linarith only [this]
  have hsin2_pos : 0 < Real.sin (Real.pi * θ) ^ 2 := sq_pos_of_ne_zero hsin
  have hsum_le :
      (∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
      (∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 ≤
      2 / Real.sin (Real.pi * θ) ^ 2 := by
    rw [le_div_iff₀ hsin2_pos]
    have hexp1 : 4 * Real.sin (Real.pi * θ) ^ 2 *
        ((∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
         (∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2) =
        (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
        (2 * Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 := by ring
    linarith only [hexp1, hsq1, hsq2]
  calc ((∑ j ∈ Finset.Icc 0 M, Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
        (∑ j ∈ Finset.Icc 0 M, Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2) / ((M + 1 : ℕ) : ℝ)
      ≤ (2 / Real.sin (Real.pi * θ) ^ 2) / ((M + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hsum_le hM1_pos.le
    _ = 2 / (((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * θ) ^ 2) := by ring

/-- 원주 거리와 사인 하계: 모든 정수 `m`에 대해 `|x - m| ≥ d` (`0 ≤ d ≤ 1/2`)이면 `2 d ≤ |sin(π x)|`. -/
private lemma two_mul_le_abs_sin_pi (x d : ℝ) (hd0 : 0 ≤ d) (hd_le : d ≤ 1 / 2)
    (hdist : ∀ m : ℤ, d ≤ |x - (m : ℝ)|) :
    2 * d ≤ |Real.sin (Real.pi * x)| := by
  set m : ℤ := ⌊x + 1 / 2⌋
  set y : ℝ := x - (m : ℝ)
  have hy_lo : -(1 / 2 : ℝ) ≤ y := by
    have h1 : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
    dsimp only [y]; linarith only [h1]
  have hy_hi : y ≤ 1 / 2 := by
    have h1 : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
    dsimp only [y]; linarith only [h1]
  have hy_abs_le : |y| ≤ 1 / 2 := abs_le.mpr ⟨hy_lo, hy_hi⟩
  have hy_abs_ge : d ≤ |y| := hdist m
  have hsin_eq : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * y)| := by
    have hx : Real.pi * x = Real.pi * y + (m : ℝ) * Real.pi := by dsimp only [y]; ring
    rw [hx, Real.sin_add_int_mul_pi, abs_mul]
    have h1 : |((-1 : ℝ) ^ m)| = 1 := by
      rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show (k + k : ℤ) = 2 * k by ring, _root_.zpow_mul]; norm_num
      · rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul]; norm_num
    rw [h1, one_mul]
  rw [hsin_eq]
  have hsin_abs : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith only [Real.pi_pos, hy_hi]))]
    · have hnn : 0 ≤ -y := by linarith only [hy0]
      have hle : -y ≤ 1 / 2 := by linarith only [hy_lo]
      have hsin_nn : 0 ≤ Real.sin (Real.pi * (-y)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith only [Real.pi_pos, hle])
      have hneg_sin : Real.sin (Real.pi * y) = -Real.sin (Real.pi * (-y)) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [abs_of_nonpos hy0, hneg_sin, abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_abs]
  have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |y|)
    (by nlinarith only [Real.pi_pos, hy_abs_le] : Real.pi * |y| ≤ Real.pi / 2)
  have hsimp : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp [Real.pi_pos.ne']
  rw [hsimp] at h1
  linarith only [h1, hy_abs_ge]

/-- 조화합 상계: `1 ≤ N`에 대해 `∑_{d=1}^N 1 / d ≤ 1 + log N`. -/
private lemma harmonic_sum_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [(by linarith only [hk_pos] : (k : ℝ) + 1 ≠ 0)]; ring
      linarith only [hlog, hsub]
    linarith only [ih, hstep]

/-- 단사 양수열의 역수합 상계: 크기 `N` 이하의 유한집합 위에서 단사 함수 `d : α → ℕ` (`∀ x, 1 ≤ d x`)에 대해
`∑ x ∈ S, 1 / d x ≤ 2 + log N`! (정렬 없이 8줄!) -/
private lemma sum_inv_inj_le {α : Type*} (S : Finset α) (N : ℕ) (hN : 1 ≤ N)
    (hcard : S.card ≤ N) (d : α → ℕ) (hd_pos : ∀ x ∈ S, 1 ≤ d x)
    (hd_inj : Set.InjOn d S) :
    ∑ x ∈ S, (1 : ℝ) / (d x : ℝ) ≤ 2 + Real.log (N : ℝ) := by
  set S_le := S.filter (fun x => d x ≤ N)
  set S_gt := S.filter (fun x => ¬ d x ≤ N)
  have hsplit : ∑ x ∈ S, (1 : ℝ) / (d x : ℝ) =
      (∑ x ∈ S_le, (1 : ℝ) / (d x : ℝ)) + (∑ x ∈ S_gt, (1 : ℝ) / (d x : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => d x ≤ N) (fun x => (1 : ℝ) / (d x : ℝ))).symm
  have hle1 : ∑ x ∈ S_le, (1 : ℝ) / (d x : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have himg : ∑ x ∈ S_le, (1 : ℝ) / (d x : ℝ) = ∑ m ∈ S_le.image d, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      exact hd_inj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    rw [himg]
    have hsub : S_le.image d ⊆ Finset.Icc 1 N := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      have hx1 := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨hd_pos x hx1.1, hx1.2⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (harmonic_sum_le_one_add_log N hN)
  have hle2 : ∑ x ∈ S_gt, (1 : ℝ) / (d x : ℝ) ≤ 1 := by
    calc ∑ x ∈ S_gt, (1 : ℝ) / (d x : ℝ)
        ≤ ∑ _x ∈ S_gt, (1 : ℝ) / (N : ℝ) := Finset.sum_le_sum fun x hx => by
          have hgt : N < d x := not_le.mp (Finset.mem_filter.mp hx).2
          exact one_div_le_one_div_of_le (by exact_mod_cast hN) (by exact_mod_cast hgt.le)
      _ = (S_gt.card : ℝ) * (1 / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast le_trans (Finset.card_filter_le _ _) hcard) (by positivity)
      _ = 1 := by field_simp [Nat.cast_ne_zero.mpr (by omega : N ≠ 0)]
  linarith only [hsplit, hle1, hle2]

private lemma sum_comm4 {α β γ δ : Type*} (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (s₄ : Finset δ)
    (g : α → β → γ → δ → ℝ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, g a b c d =
      ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ a ∈ s₁, g a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- **핵심 정리 60.3 (`exists_prime_hit_all_buckets` — 실수 페예르 핵 소수 평균 보조정리)**:
$r \ge 2$, $e_0 \ge 1$, $U \ge 1$, $X \ge 10^6$, $H \subset [1, U]$ (크기 $N \ge 1$)에 대해
$M := 32 r^2$이 $2 M U < e_0$를 만족하고
$$64 M^2 \cdot \left(X + 4 e_0 (2 + \log N)\right) \cdot \log X < N \cdot X$$
이면, 구간 $[\lfloor X/16 \rfloor + 1, X]$ 안에 소수 $q$가 존재하여,
**모든** 버킷 $b \in \mathrm{Fin}\ r$마다 $h \in H$가 존재해
$$\frac{b}{r} \le \operatorname{fract}\!\left(\frac{q \cdot h}{e_0}\right) < \frac{b + 1}{r}$$
를 만족한다! -/
theorem exists_prime_hit_all_buckets {r e₀ U X : ℕ} (hr : 2 ≤ r) (he0 : 1 ≤ e₀) (hX : 10 ^ 6 ≤ X)
    (H : Finset ℕ) (hH_ne : H.Nonempty) (hH_sub : ∀ h ∈ H, 1 ≤ h ∧ h ≤ U)
    (hMU_lt : 2 * (32 * r ^ 2) * U < e₀)
    (hN_big : 64 * ((32 * r ^ 2 : ℕ) : ℝ) ^ 2 *
      ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H.card : ℝ))) * Real.log (X : ℝ) <
      (H.card : ℝ) * (X : ℝ)) :
    ∃ q ∈ primesInBand (X / 16 + 1) X,
      ∀ b : Fin r, ∃ h ∈ H,
        (b.val : ℝ) / (r : ℝ) ≤ Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) ∧
        Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) < ((b.val : ℝ) + 1) / (r : ℝ) := by
  set M : ℕ := 32 * r ^ 2
  set N : ℕ := H.card
  have hN_pos : 1 ≤ N := Finset.card_pos.mpr hH_ne
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hM_pos : 1 ≤ M := by dsimp only [M]; nlinarith
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  set Qset := primesInBand (X / 16 + 1) X
  have hQ_ge := card_primes_in_band_ge hX
  -- Define the exponential-sum energy `E(n) = ∑_{k=1}^M ( (1/N ∑_H cos)^2 + (1/N ∑_H sin)^2 )`:
  let E_fn : ℕ → ℝ := fun n =>
    ∑ k ∈ Finset.Icc 1 M,
      (((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2 +
       ((∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2)
  have hE_nn : ∀ n, 0 ≤ E_fn n := fun n =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Step 1: If a prime `q ∈ Qset` misses some bucket `b : Fin r`, then `1 / (16 * M) ≤ E_fn q`!
  have hmiss_lb : ∀ q ∈ Qset,
      (¬ ∀ b : Fin r, ∃ h ∈ H,
        (b.val : ℝ) / (r : ℝ) ≤ Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) ∧
        Int.fract ((q : ℝ) * (h : ℝ) / (e₀ : ℝ)) < ((b.val : ℝ) + 1) / (r : ℝ)) →
      1 / (16 * (M : ℝ)) ≤ E_fn q := fun q _ hmiss => by
    push Not at hmiss
    obtain ⟨b, hb⟩ := hmiss
    set phi : ℝ := ((b.val : ℝ) + 1 / 2) / (r : ℝ)
    -- Every `h ∈ H` has circle distance `≥ 1 / (2 * r)` from `phi`!
    have hdist : ∀ h ∈ H, ∀ m : ℤ, 1 / (2 * (r : ℝ)) ≤ |(q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi - (m : ℝ)| := fun h hh m => by
      set x : ℝ := (q : ℝ) * (h : ℝ) / (e₀ : ℝ)
      set fx : ℝ := Int.fract x
      have hfx0 : 0 ≤ fx := Int.fract_nonneg x
      have hfx1 : fx < 1 := Int.fract_lt_one x
      have hfx_out : fx < (b.val : ℝ) / (r : ℝ) ∨ ((b.val : ℝ) + 1) / (r : ℝ) ≤ fx := by
        by_contra hnot; push Not at hnot
        exact absurd (hb h hh hnot.1) (not_le.mpr hnot.2)
      set k : ℤ := ⌊x⌋ - m
      have hdiff_eq : x - phi - (m : ℝ) = fx - phi + (k : ℝ) := by
        dsimp only [fx, k, Int.fract]; push_cast; ring
      rw [hdiff_eq]
      have hb_hi : ((b.val : ℝ) + 1) / (r : ℝ) ≤ 1 := by
        rw [div_le_one hr_rpos]; exact_mod_cast b.isLt
      have hphi_lo : 1 / (2 * (r : ℝ)) ≤ phi := by
        dsimp only [phi]
        rw [div_le_div_iff₀ (by positivity) hr_rpos]
        have hb0 : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
        nlinarith only [hb0, hr_rpos]
      have hphi_hi : phi ≤ 1 - 1 / (2 * (r : ℝ)) := by
        have h1 : phi + 1 / (2 * (r : ℝ)) = ((b.val : ℝ) + 1) / (r : ℝ) := by
          dsimp only [phi]; field_simp [hr_rpos.ne']; ring
        linarith only [h1, hb_hi]
      have h2r_pos : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by positivity
      rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        have hneg : fx - phi + (k : ℝ) ≤ -(1 / (2 * (r : ℝ))) := by linarith only [hfx1, hphi_lo, hk_le]
        rw [abs_of_nonpos (by linarith only [hneg, h2r_pos])]; linarith only [hneg]
      · rw [hk_zero, Int.cast_zero, add_zero]
        rcases hfx_out with hlt | hge
        · have h1 : fx - phi ≤ -(1 / (2 * (r : ℝ))) := by
            have h2 : phi - (b.val : ℝ) / (r : ℝ) = 1 / (2 * (r : ℝ)) := by
              dsimp only [phi]; field_simp [hr_rpos.ne']; ring
            linarith only [hlt, h2]
          rw [abs_of_nonpos (by linarith only [h1, h2r_pos])]; linarith only [h1]
        · have h1 : 1 / (2 * (r : ℝ)) ≤ fx - phi := by
            have h2 : ((b.val : ℝ) + 1) / (r : ℝ) - phi = 1 / (2 * (r : ℝ)) := by
              dsimp only [phi]; field_simp [hr_rpos.ne']; ring
            linarith only [hge, h2]
          rw [abs_of_nonneg (by linarith only [h1, h2r_pos])]; exact h1
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have hpos : 1 / (2 * (r : ℝ)) ≤ fx - phi + (k : ℝ) := by linarith only [hfx0, hphi_hi, hk_ge]
        rw [abs_of_nonneg (by linarith only [hpos, h2r_pos])]; exact hpos
    -- Apply Fejér kernel upper bound to each `h ∈ H`!
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hfejer_h : ∀ h ∈ H,
        1 + 2 * ∑ k ∈ Finset.Icc 1 M,
          (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ≤
        1 / 16 := fun h hh => by
      have hsin_ge : 1 / (r : ℝ) ≤ |Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))| := by
        have h1 := two_mul_le_abs_sin_pi ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi) (1 / (2 * (r : ℝ)))
          (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hr_ge2])
          (hdist h hh)
        have h2 : 2 * (1 / (2 * (r : ℝ))) = 1 / (r : ℝ) := by field_simp [hr_rpos.ne']
        linarith only [h1, h2]
      have hsin_ne : Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ≠ 0 :=
        abs_pos.mp (lt_of_lt_of_le (by positivity) hsin_ge)
      have hfk := fejer_kernel_le M ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi) hsin_ne
      have hsq : (1 / (r : ℝ)) ^ 2 ≤ Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2 := by
        rw [← sq_abs (Real.sin _)]
        exact pow_le_pow_left₀ (by positivity) hsin_ge 2
      have hden_ge : 32 ≤ ((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2 := by
        have hM_ge : 32 * (r : ℝ) ^ 2 ≤ ((M + 1 : ℕ) : ℝ) := by dsimp only [M]; push_cast; linarith
        calc (32 : ℝ) = 32 * (r : ℝ) ^ 2 * (1 / (r : ℝ)) ^ 2 := by field_simp [hr_rpos.ne']
          _ ≤ ((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2 :=
              mul_le_mul hM_ge hsq (by positivity) (by positivity)
      calc _ ≤ 2 / (((M + 1 : ℕ) : ℝ) * Real.sin (Real.pi * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) ^ 2) := hfk
        _ ≤ 2 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
        _ = 1 / 16 := by norm_num
    -- Average over `h ∈ H` and apply Cauchy-Schwarz!
    have havg : (15 : ℝ) / 16 ≤
        -2 * ∑ k ∈ Finset.Icc 1 M,
          (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ)) := by
      have hsum := Finset.sum_le_sum hfejer_h
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm] at hsum
      have hcomm : ∑ k ∈ Finset.Icc 1 M, ∑ h ∈ H,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) =
          ∑ k ∈ Finset.Icc 1 M,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            ∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) :=
        Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      rw [hcomm] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum hN_rpos.le
      rw [add_div, div_self hN_rpos.ne', mul_div_assoc, Finset.sum_div, mul_div_cancel_left₀ _ hN_rpos.ne'] at hdiv
      have hterm_div : ∑ k ∈ Finset.Icc 1 M,
            ((1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
              ∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ) =
          ∑ k ∈ Finset.Icc 1 M,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ)) :=
        Finset.sum_congr rfl fun k _ => mul_div_assoc _ _ _
      rw [hterm_div] at hdiv
      linarith only [hdiv]
    -- Bound each `k`-term by `√(C_k^2 + S_k^2)`:
    let Ck : ℕ → ℝ := fun k => (∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)
    let Sk : ℕ → ℝ := fun k => (∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)
    have hterm_le : ∀ k ∈ Finset.Icc 1 M,
        |(1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ))| ≤
        Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := fun k hk => by
      have hk_le : (k : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ M + 1 by have := (Finset.mem_Icc.mp hk).2; omega)
      have hw0 : 0 ≤ 1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact hk_le
      have hw1 : 1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
        have : (0 : ℝ) ≤ (k : ℝ) / ((M + 1 : ℕ) : ℝ) := by positivity
        linarith only [this]
      have hcos_exp : (∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ) =
          Ck k * Real.cos (2 * Real.pi * (k : ℝ) * phi) + Sk k * Real.sin (2 * Real.pi * (k : ℝ) * phi) := by
        have h1 : ∀ h ∈ H,
            Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi)) =
            Real.cos (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * phi) +
            Real.sin (2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ)) * Real.sin (2 * Real.pi * (k : ℝ) * phi) := fun h _ => by
          have ha : 2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi) =
              2 * Real.pi * (k : ℝ) * (q : ℝ) * (h : ℝ) / (e₀ : ℝ) - 2 * Real.pi * (k : ℝ) * phi := by ring
          rw [ha, Real.cos_sub]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, add_div]
        dsimp only [Ck, Sk]; ring
      rw [abs_mul, abs_of_nonneg hw0, hcos_exp]
      have hcs : |Ck k * Real.cos (2 * Real.pi * (k : ℝ) * phi) + Sk k * Real.sin (2 * Real.pi * (k : ℝ) * phi)| ≤
          Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        have htrig : Real.cos (2 * Real.pi * (k : ℝ) * phi) ^ 2 + Real.sin (2 * Real.pi * (k : ℝ) * phi) ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq _
        have hsq_nn : 0 ≤ (Ck k * Real.sin (2 * Real.pi * (k : ℝ) * phi) - Sk k * Real.cos (2 * Real.pi * (k : ℝ) * phi)) ^ 2 :=
          sq_nonneg _
        nlinarith only [htrig, hsq_nn]
      calc (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
              |Ck k * Real.cos (2 * Real.pi * (k : ℝ) * phi) + Sk k * Real.sin (2 * Real.pi * (k : ℝ) * phi)|
          ≤ 1 * Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := mul_le_mul hw1 hcs (abs_nonneg _) (by norm_num)
        _ = Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := one_mul _
    have hsum_sqrt : (15 : ℝ) / 32 ≤ ∑ k ∈ Finset.Icc 1 M, Real.sqrt (Ck k ^ 2 + Sk k ^ 2) := by
      have h1 : (15 : ℝ) / 32 ≤ |∑ k ∈ Finset.Icc 1 M,
          (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
          ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ))| := by
        have h2 : (15 : ℝ) / 32 ≤ -(∑ k ∈ Finset.Icc 1 M,
            (1 - (k : ℝ) / ((M + 1 : ℕ) : ℝ)) *
            ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * ((q : ℝ) * (h : ℝ) / (e₀ : ℝ) - phi))) / (N : ℝ))) := by
          linarith only [havg]
        exact le_trans h2 (neg_le_abs _)
      exact le_trans h1 (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm_le))
    -- Cauchy-Schwarz: `(∑_{k=1}^M √(Ck^2 + Sk^2))^2 ≤ M * ∑_{k=1}^M (Ck^2 + Sk^2)`!
    have hcs_M := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 M) (f := fun k => Real.sqrt (Ck k ^ 2 + Sk k ^ 2))
    have hcard_Icc : (Finset.Icc 1 M).card = M := by simp
    rw [hcard_Icc] at hcs_M
    have hsq_eq : ∑ k ∈ Finset.Icc 1 M, Real.sqrt (Ck k ^ 2 + Sk k ^ 2) ^ 2 = E_fn q :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hsq_eq] at hcs_M
    have hsq_lb : ((15 : ℝ) / 32) ^ 2 ≤ (M : ℝ) * E_fn q :=
      le_trans (pow_le_pow_left₀ (by norm_num) hsum_sqrt 2) hcs_M
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hsq_lb, hM_rpos]
  -- Step 2: Upper-bound `∑_{q ∈ Qset} E_fn q ≤ ∑_{n ∈ Icc (X/16+1) X} E_fn n`!
  set A : ℕ := X / 16 + 1
  have hAX : A ≤ X := by dsimp only [A]; omega
  have hQ_sub : Qset ⊆ Finset.Icc A X := Finset.filter_subset _ _
  have hsum_le_Icc : ∑ q ∈ Qset, E_fn q ≤ ∑ n ∈ Finset.Icc A X, E_fn n :=
    Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun n _ _ => hE_nn n
  have hsum_Icc_ub : ∑ n ∈ Finset.Icc A X, E_fn n ≤
      ((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
    -- Expand `E_fn n` and interchange sums cleanly!
    have hrew : ∑ n ∈ Finset.Icc A X, E_fn n =
        (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
          ∑ n ∈ Finset.Icc A X, Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) := by
      let g : ℕ → ℕ → ℕ → ℕ → ℝ := fun n k h₁ h₂ =>
        Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ)))
      have hstep : ∀ n ∈ Finset.Icc A X, E_fn n =
          (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, g n k h₁ h₂ := fun n _ => by
        dsimp only [E_fn, g]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdiv : ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2 +
            ((∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) / (N : ℝ)) ^ 2 =
            (1 / ((N : ℝ) ^ 2)) *
              ((∑ h ∈ H, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) ^ 2 +
               (∑ h ∈ H, Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h : ℝ) / (e₀ : ℝ))) ^ 2) := by ring
        rw [hdiv]
        congr 1
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        have hsub := Real.cos_sub (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₁ : ℝ) / (e₀ : ℝ))
          (2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₂ : ℝ) / (e₀ : ℝ))
        have harg : 2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₁ : ℝ) / (e₀ : ℝ) -
            2 * Real.pi * (k : ℝ) * (n : ℝ) * (h₂ : ℝ) / (e₀ : ℝ) =
            2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ)) := by ring
        rw [harg] at hsub; linarith only [hsub]
      calc ∑ n ∈ Finset.Icc A X, E_fn n
          = ∑ n ∈ Finset.Icc A X, (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, g n k h₁ h₂ :=
            Finset.sum_congr rfl hstep
        _ = (1 / ((N : ℝ) ^ 2)) * ∑ n ∈ Finset.Icc A X, ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, g n k h₁ h₂ :=
            (Finset.mul_sum _ _ _).symm
        _ = (1 / ((N : ℝ) ^ 2)) * ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H, ∑ n ∈ Finset.Icc A X, g n k h₁ h₂ := by
            rw [sum_comm4]
    rw [hrew]
    -- Bound each `k ∈ Icc 1 M` and `h₁ ∈ H`!
    have hinner_h1 : ∀ k ∈ Finset.Icc 1 M, ∀ h₁ ∈ H,
        ∑ h₂ ∈ H, ∑ n ∈ Finset.Icc A X,
          Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) ≤
        (X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)) := fun k hk h₁ hh₁ => by
      have hk_lo : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_hi : k ≤ M := (Finset.mem_Icc.mp hk).2
      have hsplit : ∑ h₂ ∈ H, ∑ n ∈ Finset.Icc A X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) =
          (∑ n ∈ Finset.Icc A X, Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₁ : ℝ)) / (e₀ : ℝ)))) +
          ∑ h₂ ∈ H.erase h₁, ∑ n ∈ Finset.Icc A X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) :=
        (Finset.add_sum_erase H _ hh₁).symm
      rw [hsplit]
      have hdiag : ∑ n ∈ Finset.Icc A X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₁ : ℝ)) / (e₀ : ℝ))) ≤ (X : ℝ) := by
        simp only [sub_self, mul_zero, zero_div, Real.cos_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_le : (Finset.Icc A X).card ≤ X := by rw [Nat.card_Icc]; dsimp only [A]; omega
        exact_mod_cast hcard_le
      have hoff : ∀ h₂ ∈ H.erase h₁,
          ∑ n ∈ Finset.Icc A X,
            Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) ≤
          (e₀ : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) := fun h₂ hh₂ => by
        have hne : h₂ ≠ h₁ := (Finset.mem_erase.mp hh₂).1
        have hh₂_H : h₂ ∈ H := (Finset.mem_erase.mp hh₂).2
        set d_nat : ℕ := Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ))
        have hd_pos : 1 ≤ d_nat := by dsimp only [d_nat]; omega
        have hd_le_U : d_nat ≤ U := by
          have h1 := hH_sub h₁ hh₁; have h2 := hH_sub h₂ hh₂_H
          dsimp only [d_nat]; omega
        have hd_cast : |(h₁ : ℝ) - (h₂ : ℝ)| = (d_nat : ℝ) := by
          rcases le_total h₁ h₂ with hle | hle
          · have hd_eq : d_nat = h₂ - h₁ := by dsimp only [d_nat]; omega
            rw [hd_eq, Nat.cast_sub hle, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))]
            ring
          · have hd_eq : d_nat = h₁ - h₂ := by dsimp only [d_nat]; omega
            rw [hd_eq, Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
        set θ : ℝ := (k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ)
        have hθ_abs : |θ| = (k : ℝ) * (d_nat : ℝ) / (e₀ : ℝ) := by
          dsimp only [θ]
          rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), hd_cast, abs_of_pos (by exact_mod_cast he0)]
        have hθ_lt_half : |θ| < 1 / 2 := by
          rw [hθ_abs, div_lt_iff₀ (by exact_mod_cast he0 : (0 : ℝ) < (e₀ : ℝ))]
          have hprod_le : 2 * (k * d_nat) < e₀ := by
            calc 2 * (k * d_nat) ≤ 2 * (M * U) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk_hi hd_le_U)
              _ = 2 * M * U := by ring
              _ < e₀ := hMU_lt
          have hprod_r : 2 * ((k : ℝ) * (d_nat : ℝ)) < (e₀ : ℝ) := by exact_mod_cast hprod_le
          linarith only [hprod_r]
        have hθ_pos : 0 < |θ| := by rw [hθ_abs]; positivity
        have hsin_ge : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
          have h1 := two_mul_le_abs_sin_pi θ |θ| hθ_pos.le hθ_lt_half.le fun m => by
            rcases lt_trichotomy m 0 with hm | hm | hm
            · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
              have hlo : 1 - |θ| ≤ θ - (m : ℝ) := by have := neg_abs_le θ; linarith only [this, hm1]
              have : |θ| ≤ 1 - |θ| := by linarith only [hθ_lt_half]
              exact le_trans (by linarith only [this]) (le_trans hlo (le_abs_self _))
            · rw [hm, Int.cast_zero, sub_zero]
            · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hhi : θ - (m : ℝ) ≤ -(1 - |θ|) := by have := le_abs_self θ; linarith only [this, hm1]
              have : |θ| ≤ 1 - |θ| := by linarith only [hθ_lt_half]
              have hneg : 1 - |θ| ≤ |θ - (m : ℝ)| := le_trans (by linarith only [hhi]) (neg_le_abs _)
              linarith only [this, hneg]
          exact h1
        have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hsin_ge)
        have hcos_le := le_trans (le_abs_self _) (abs_sum_cos_Icc_le A X hAX θ hsin_ne)
        have hinv_le : 1 / |Real.sin (Real.pi * θ)| ≤ (e₀ : ℝ) / (d_nat : ℝ) := by
          have h2θ_ge : (d_nat : ℝ) / (e₀ : ℝ) ≤ 2 * |θ| := by
            rw [hθ_abs]
            have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
            have h1 : (d_nat : ℝ) ≤ 2 * ((k : ℝ) * (d_nat : ℝ)) := by nlinarith only [hk_ge1, show (0 : ℝ) ≤ (d_nat : ℝ) by positivity]
            have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (e₀ : ℝ))
            rwa [mul_div_assoc] at h2
          calc 1 / |Real.sin (Real.pi * θ)|
              ≤ 1 / ((d_nat : ℝ) / (e₀ : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_trans h2θ_ge hsin_ge)
            _ = (e₀ : ℝ) / (d_nat : ℝ) := by field_simp [(by exact_mod_cast hd_pos : (0 : ℝ) < (d_nat : ℝ)).ne',
                (by exact_mod_cast he0 : (0 : ℝ) < (e₀ : ℝ)).ne']
        exact le_trans hcos_le hinv_le
      -- Split `H.erase h₁` into `h₂ < h₁` and `h₁ < h₂` so `d_nat` is injective on each half!
      set H_lt := (H.erase h₁).filter (fun h₂ => h₂ < h₁)
      set H_gt := (H.erase h₁).filter (fun h₂ => ¬ h₂ < h₁)
      have hsum_er : ∑ h₂ ∈ H.erase h₁, (e₀ : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) ≤
          4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)) := by
        have hsp : ∑ h₂ ∈ H.erase h₁, (e₀ : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) =
            (e₀ : ℝ) * (∑ h₂ ∈ H_lt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ)) +
            (e₀ : ℝ) * (∑ h₂ ∈ H_gt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (H.erase h₁) (fun h₂ => h₂ < h₁),
              Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun h₂ _ => by ring
        rw [hsp]
        have hlt_bd : ∑ h₂ ∈ H_lt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) ≤ 2 + Real.log (N : ℝ) := by
          refine sum_inv_inj_le H_lt N hN_pos
            (le_trans (Finset.card_filter_le _ _) (Finset.card_erase_le))
            (fun h₂ => Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)))
            (fun h₂ hh₂ => by have := (Finset.mem_filter.mp hh₂).2; omega)
            (fun x hx y hy hxy => by
              have hx1 := (Finset.mem_filter.mp hx).2; have hy1 := (Finset.mem_filter.mp hy).2
              dsimp only at hxy; omega)
        have hgt_bd : ∑ h₂ ∈ H_gt, (1 : ℝ) / ((Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)) : ℕ) : ℝ) ≤ 2 + Real.log (N : ℝ) := by
          refine sum_inv_inj_le H_gt N hN_pos
            (le_trans (Finset.card_filter_le _ _) (Finset.card_erase_le))
            (fun h₂ => Int.natAbs ((h₁ : ℤ) - (h₂ : ℤ)))
            (fun h₂ hh₂ => by
              have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp hh₂).1).1
              have hge := not_lt.mp (Finset.mem_filter.mp hh₂).2
              omega)
            (fun x hx y hy hxy => by
              have hnx := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
              have hgx := not_lt.mp (Finset.mem_filter.mp hx).2
              have hny := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
              have hgy := not_lt.mp (Finset.mem_filter.mp hy).2
              dsimp only at hxy; omega)
        have he0_nn : (0 : ℝ) ≤ (e₀ : ℝ) := Nat.cast_nonneg _
        have hlog_nn : 0 ≤ 2 + Real.log (N : ℝ) := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN_pos)
          linarith only [this]
        nlinarith only [hlt_bd, hgt_bd, he0_nn, hlog_nn]
      linarith only [hdiag, le_trans (Finset.sum_le_sum hoff) hsum_er]
    have htot : ∑ k ∈ Finset.Icc 1 M, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
          ∑ n ∈ Finset.Icc A X, Real.cos (2 * Real.pi * (n : ℝ) * ((k : ℝ) * ((h₁ : ℝ) - (h₂ : ℝ)) / (e₀ : ℝ))) ≤
        (M : ℝ) * (N : ℝ) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑ _h₁ ∈ H, ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) :=
            Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun h₁ hh₁ => hinner_h1 k hk h₁ hh₁
        _ = (M : ℝ) * (N : ℝ) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; push_cast; simp [N]; ring
    calc (1 / (N : ℝ) ^ 2) * _
        ≤ (1 / (N : ℝ) ^ 2) * ((M : ℝ) * (N : ℝ) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = ((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) := by
          field_simp [hN_rpos.ne']
  -- Step 3: If EVERY `q ∈ Qset` missed some bucket, we get a contradiction with `hN_big`!
  by_contra hnone; push Not at hnone
  have hlb_sum : (Qset.card : ℝ) * (1 / (16 * (M : ℝ))) ≤ ∑ q ∈ Qset, E_fn q := by
    calc (Qset.card : ℝ) * (1 / (16 * (M : ℝ)))
        = ∑ _q ∈ Qset, (1 / (16 * (M : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ Qset, E_fn q := Finset.sum_le_sum fun q hq => by
          refine hmiss_lb q hq ?_
          intro hall
          obtain ⟨b, hb⟩ := hnone q hq
          obtain ⟨h, hh, h1, h2⟩ := hall b
          exact absurd h2 (not_lt.mpr (hb h hh h1))
  have hcomb : ((X : ℝ) / (4 * Real.log (X : ℝ))) * (1 / (16 * (M : ℝ))) ≤
      ((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) :=
    le_trans (mul_le_mul_of_nonneg_right hQ_ge (by positivity))
      (le_trans hlb_sum (le_trans hsum_le_Icc hsum_Icc_ub))
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 64 * (M : ℝ) * (N : ℝ) * Real.log (X : ℝ) by positivity)
  have hlhs_simp : (64 * (M : ℝ) * (N : ℝ) * Real.log (X : ℝ)) *
      (((X : ℝ) / (4 * Real.log (X : ℝ))) * (1 / (16 * (M : ℝ)))) = (N : ℝ) * (X : ℝ) := by
    field_simp [hlogX_pos.ne', hM_rpos.ne']; ring
  have hrhs_simp : (64 * (M : ℝ) * (N : ℝ) * Real.log (X : ℝ)) *
      (((M : ℝ) / (N : ℝ)) * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ)))) =
      64 * (M : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (N : ℝ))) * Real.log (X : ℝ) := by
    field_simp [hN_rpos.ne']
  rw [hlhs_simp, hrhs_simp] at hmul
  linarith only [hmul, hN_big]

/-! ## Section 4: 전역 부다항식 `abc` 정리 (`unconditional_global_subexponential_abc`) -/

private lemma card_filter_not_dvd_Icc_ge_subexp {a b q : ℕ} (hq : 2 ≤ q) (hab : a ≤ b) :
    (b - a + 1) / 2 ≤ ((Finset.Icc a b).filter (fun d => ¬ q ∣ d)).card := by
  set I := Finset.Icc a b
  set S_bad := I.filter (fun d => q ∣ d)
  set S_good := I.filter (fun d => ¬ q ∣ d)
  have hsum : S_bad.card + S_good.card = b - a + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Nat.card_Icc]; omega
  have hinj : ∀ d ∈ S_bad, d + 1 ∈ S_good ∨ d = b := fun d hd => by
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdvd⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hda, hdb⟩
    by_cases hlt : d < b
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      intro hdvd1
      have h1 : q ∣ 1 := by
        have := Nat.dvd_sub hdvd1 hdvd
        simpa [Nat.add_sub_cancel_left] using this
      have := Nat.le_of_dvd (by norm_num) h1
      omega
    · right; omega
  have hbad_le : S_bad.card ≤ S_good.card + 1 := by
    set S_bad' := S_bad.erase b
    have hcard_er : S_bad.card ≤ S_bad'.card + 1 := by
      by_cases hb : b ∈ S_bad
      · dsimp only [S_bad']; rw [Finset.card_erase_of_mem hb]; have := Finset.card_pos.mpr ⟨b, hb⟩; omega
      · dsimp only [S_bad']; rw [Finset.erase_eq_of_notMem hb]; omega
    have hsub : S_bad'.image (fun d => d + 1) ⊆ S_good := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      rcases Finset.mem_erase.mp hd with ⟨hneb, hd_bad⟩
      rcases hinj d hd_bad with h | h
      · exact h
      · exact absurd h hneb
    have hcard_im : S_bad'.card ≤ S_good.card := by
      have h1 : (S_bad'.image (fun d => d + 1)).card = S_bad'.card :=
        Finset.card_image_of_injective _ (fun x y h => by omega)
      rw [← h1]; exact Finset.card_le_card hsub
    omega
  omega

/-- **핵심 보조정리 60.4 (`exists_collision_fiber_subexp` — 단일 충돌 섬유 추출)**:
충분히 큰 `U_cnt`에 대해 `(ZMod p)ˣ × (Fin (s - 1) → Fin B)` 비둘기집을 적용하여
크기 `≥ N_fib`인 차이 집합 `H ⊆ [1, U_cnt]`와 공통 분모 `d₀ ∈ [Q/2, Q]`를 추출한다.
모든 `h ∈ H`는 `s_flip = 1` 고정으로 정확히 `v h k0 = h`, 버킷 오차 `≤ 1 / B`,
그리고 `β h ≠ 0, 1`, `QValGe p 0 (β h)`, `QValGe p 0 (β h)⁻¹`, `QValGe p 1 (β h - 1)`을 만족한다! -/
theorem exists_collision_fiber_subexp
    {p s U_cnt B Q N_fib : ℕ} (hs : 1 ≤ s)
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    (hp : p.Prime)
    (hq_prime : ∀ k, (q k).Prime)
    (hq_inj : Function.Injective q)
    (hq_ne_p : ∀ k, q k ≠ p)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (he_pos : ∀ k, 1 ≤ e k)
    (hB_pos : 1 ≤ B) (hQ_ge2 : 2 ≤ Q) (hQ_lt_p : Q < p) (hN_pos : 1 ≤ N_fib)
    (hpigeon : N_fib * ((p - 1) * B ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2)) :
    ∃ (H : Finset ℕ) (d₀ : ℕ) (v : ℕ → Fin s → ℤ) (d : ℕ → ℕ),
      H.Nonempty ∧
      N_fib ≤ H.card ∧
      (∀ h ∈ H, 1 ≤ h ∧ h ≤ U_cnt) ∧
      Q / 2 ≤ d₀ ∧ d₀ ≤ Q ∧
      (∀ h ∈ H, Q / 2 ≤ d h ∧ d h ≤ Q) ∧
      (∀ h ∈ H, v h ⟨0, hs⟩ = (h : ℤ)) ∧
      (∀ h ∈ H, ∀ k : Fin s,
        |(v h k : ℝ) - ((h : ℝ) / (e ⟨0, hs⟩ : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ)) ∧
      (∀ h ∈ H,
        let β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ k * v h k)) * (d h : ℚ) / (d₀ : ℚ)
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
    card_filter_not_dvd_Icc_ge_subexp (hq_prime k0).two_le (Nat.div_le_self Q 2)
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
    (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn x.1 k : ℤ))) * (x.2 : ZMod p)
  have hres_ne0 : ∀ x ∈ Dom, resMap x ≠ 0 := fun x hx => by
    rcases Finset.mem_product.mp hx with ⟨_, hd⟩
    refine mul_ne_zero ?_ (hd_unit x.2 hd).ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact zpow_ne_zero _ (hq_unit k).ne_zero
  let resUnit : (x : ℕ × ℕ) → x ∈ Dom → (ZMod p)ˣ := fun x hx =>
    Units.mk0 (resMap x) (hres_ne0 x hx)
  let buckMap : ℕ → (Fin (s - 1) → Fin B) := fun t j =>
    ⟨(B * ((t * e ⟨j.1 + 1, by omega⟩) % e0)) / e0, by
      have hmod : (t * e ⟨j.1 + 1, by omega⟩) % e0 < e0 := Nat.mod_lt _ he0_pos
      exact (Nat.div_lt_iff_lt_mul he0_pos).mpr (Nat.mul_lt_mul_of_pos_left hmod hB_pos)⟩
  let f : ℕ × ℕ → (ZMod p)ˣ × (Fin (s - 1) → Fin B) := fun x =>
    if hx : x ∈ Dom then (resUnit x hx, buckMap x.1)
    else (1, fun _ => ⟨0, hB_pos⟩)
  set Cod : Finset ((ZMod p)ˣ × (Fin (s - 1) → Fin B)) := Finset.univ
  have hcod_card : Cod.card = (p - 1) * B ^ (s - 1) := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient,
        Nat.totient_prime hp, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hdom_gt : Cod.card * N_fib < Dom.card := by
    rw [hcod_card, Finset.card_product, Finset.card_range, Nat.mul_comm]
    exact lt_of_lt_of_le hpigeon (Nat.mul_le_mul_left U_cnt hD_card)
  obtain ⟨y_fib, _, hy_big⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := f) (fun _ _ => Finset.mem_univ _) hdom_gt
  set F : Finset (ℕ × ℕ) := Dom.filter (fun x => f x = y_fib)
  have hF_card : N_fib < F.card := hy_big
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
    have hprod_unit : IsUnit (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn x₂.1 k : ℤ))) :=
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
  have hSt_card : N_fib < S_t.card := by
    rw [Finset.card_image_of_injOn hfst_inj]; exact hF_card
  have hSt_ne : S_t.Nonempty := Finset.card_pos.mp (by omega)
  set n₀ : ℕ := S_t.min' hSt_ne
  have hn0_St : n₀ ∈ S_t := Finset.min'_mem S_t hSt_ne
  have hn0_le : ∀ n ∈ S_t, n₀ ≤ n := fun n hn => Finset.min'_le S_t n hn
  set H : Finset ℕ := (S_t.erase n₀).image (fun n => n - n₀)
  have hH_card : N_fib ≤ H.card := by
    have hinj_sub : Set.InjOn (fun n => n - n₀) (S_t.erase n₀ : Set ℕ) := by
      intro x hx y hy hxy
      have hx' := hn0_le x (Finset.mem_of_mem_erase hx)
      have hy' := hn0_le y (Finset.mem_of_mem_erase hy)
      dsimp only at hxy; omega
    rw [Finset.card_image_of_injOn hinj_sub, Finset.card_erase_of_mem hn0_St]
    omega
  have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hH_mem_St : ∀ h ∈ H, n₀ + h ∈ S_t ∧ 1 ≤ h ∧ h ≤ U_cnt := fun h hh => by
    rcases Finset.mem_image.mp hh with ⟨n, hn, rfl⟩
    have hne : n ≠ n₀ := (Finset.mem_erase.mp hn).1
    have hn_St : n ∈ S_t := (Finset.mem_erase.mp hn).2
    have hle : n₀ ≤ n := hn0_le n hn_St
    rcases Finset.mem_image.mp hn_St with ⟨⟨n', d'⟩, hxF, hn'⟩
    dsimp only at hn'; subst hn'
    have hn_lt : n' < U_cnt := Finset.mem_range.mp (Finset.mem_product.mp (hF_sub hxF)).1
    have hadd : n₀ + (n' - n₀) = n' := Nat.add_sub_of_le hle
    exact ⟨hadd.symm ▸ hn_St, by omega, by omega⟩
  have hex_d : ∀ t ∈ S_t, ∃ d : ℕ, (t, d) ∈ F := fun t ht => by
    rcases Finset.mem_image.mp ht with ⟨⟨t', d⟩, hxF, ht'⟩
    dsimp only at ht'; subst ht'; exact ⟨d, hxF⟩
  obtain ⟨d₀, hd0_F⟩ := hex_d n₀ hn0_St
  let d_fn : ℕ → ℕ := fun h =>
    if hh : h ∈ H then Classical.choose (hex_d (n₀ + h) (hH_mem_St h hh).1) else d₀
  have hd_fn_F : ∀ h ∈ H, (n₀ + h, d_fn h) ∈ F := fun h hh => by
    dsimp only [d_fn]; rw [dif_pos hh]; exact Classical.choose_spec (hex_d (n₀ + h) (hH_mem_St h hh).1)
  let v_fn : ℕ → Fin s → ℤ := fun h k => (u_fn (n₀ + h) k : ℤ) - (u_fn n₀ k : ℤ)
  have hd0_D : d₀ ∈ D_set := (Finset.mem_product.mp (hF_sub hd0_F)).2
  have hd0_Icc : Q / 2 ≤ d₀ ∧ d₀ ≤ Q := Finset.mem_Icc.mp (Finset.mem_filter.mp hd0_D).1
  have hd_D : ∀ h ∈ H, d_fn h ∈ D_set := fun h hh => (Finset.mem_product.mp (hF_sub (hd_fn_F h hh))).2
  have hd_Icc : ∀ h ∈ H, Q / 2 ≤ d_fn h ∧ d_fn h ≤ Q := fun h hh =>
    Finset.mem_Icc.mp (Finset.mem_filter.mp (hd_D h hh)).1
  have hv_k0 : ∀ h ∈ H, v_fn h k0 = (h : ℤ) := fun h _ => by
    dsimp only [v_fn]; rw [hu_fn_0, hu_fn_0]; push_cast; ring
  refine ⟨H, d₀, v_fn, d_fn, hH_ne, hH_card,
    fun h hh => ⟨(hH_mem_St h hh).2.1, (hH_mem_St h hh).2.2⟩,
    hd0_Icc.1, hd0_Icc.2, hd_Icc, hv_k0, ?_, ?_⟩
  · -- Bucket error `≤ 1 / B` for every `h ∈ H, k : Fin s`
    intro h hh k
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = k0 := Fin.ext hk0
      rw [hk_eq, hv_k0 h hh, Int.cast_natCast]
      have he0_r : (e k0 : ℝ) ≠ 0 := by exact_mod_cast he0_pos.ne'
      have hsub0 : (h : ℝ) - (h : ℝ) / (e k0 : ℝ) * (e k0 : ℝ) = 0 := by field_simp [he0_r]; ring
      rw [hsub0, abs_zero]
      exact div_nonneg zero_le_one (Nat.cast_nonneg B)
    · have hbuck_eq : buckMap (n₀ + h) = buckMap n₀ := (hF_eq (n₀ + h, d_fn h) (hd_fn_F h hh) (n₀, d₀) hd0_F).2
      set j : Fin (s - 1) := ⟨k.1 - 1, by omega⟩
      have hjk : (⟨j.1 + 1, by omega⟩ : Fin s) = k := Fin.ext (by dsimp only [j]; omega)
      have hbj : (B * (((n₀ + h) * e k) % e0)) / e0 = (B * ((n₀ * e k) % e0)) / e0 := by
        have h1 := congrArg Fin.val (congrFun hbuck_eq j)
        dsimp only [buckMap] at h1
        rwa [hjk] at h1
      set m1 := ((n₀ + h) * e k) % e0
      set m0 := (n₀ * e k) % e0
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
      have hdiv1 : (u_fn (n₀ + h) k : ℝ) = ((n₀ + h : ℕ) : ℝ) * (e k : ℝ) / (e0 : ℝ) - (m1 : ℝ) / (e0 : ℝ) := by
        have hnat := Nat.div_add_mod ((n₀ + h) * e k) e0
        have hr' : ((e0 * u_fn (n₀ + h) k + m1 : ℕ) : ℝ) = (((n₀ + h) * e k : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hr'
        have he0_r : (e0 : ℝ) ≠ 0 := by exact_mod_cast he0_pos.ne'
        have hr'' : (u_fn (n₀ + h) k : ℝ) * (e0 : ℝ) = ((n₀ + h : ℕ) : ℝ) * (e k : ℝ) - (m1 : ℝ) := by
          push_cast at hr' ⊢; linarith only [hr']
        rw [← sub_div, eq_div_iff he0_r]; exact hr''
      have hdiv0 : (u_fn n₀ k : ℝ) = (n₀ : ℝ) * (e k : ℝ) / (e0 : ℝ) - (m0 : ℝ) / (e0 : ℝ) := by
        have hnat := Nat.div_add_mod (n₀ * e k) e0
        have hr' : ((e0 * u_fn n₀ k + m0 : ℕ) : ℝ) = ((n₀ * e k : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hr'
        have he0_r : (e0 : ℝ) ≠ 0 := by exact_mod_cast he0_pos.ne'
        have hr'' : (u_fn n₀ k : ℝ) * (e0 : ℝ) = (n₀ : ℝ) * (e k : ℝ) - (m0 : ℝ) := by
          push_cast at hr' ⊢; linarith only [hr']
        rw [← sub_div, eq_div_iff he0_r]; exact hr''
      have hdiff_eq : (v_fn h k : ℝ) - (h : ℝ) / (e0 : ℝ) * (e k : ℝ) = -((m1 : ℝ) - (m0 : ℝ)) / (e0 : ℝ) := by
        have hvk : (v_fn h k : ℝ) = (u_fn (n₀ + h) k : ℝ) - (u_fn n₀ k : ℝ) := by dsimp only [v_fn]; push_cast; ring
        rw [hvk, hdiv1, hdiv0]
        have he0_r : (e0 : ℝ) ≠ 0 := by exact_mod_cast he0_pos.ne'
        push_cast; field_simp [he0_r]; ring
      rw [hdiff_eq, abs_div, abs_neg]
      have he0_rpos : (0 : ℝ) < (e0 : ℝ) := by exact_mod_cast he0_pos
      rw [abs_of_pos he0_rpos, div_le_iff₀ he0_rpos]
      calc |(m1 : ℝ) - (m0 : ℝ)| ≤ (e0 : ℝ) / (B : ℝ) := hm_diff
        _ = 1 / (B : ℝ) * (e0 : ℝ) := by ring
  · -- Properties of `β h` for every `h ∈ H`
    intro h hh
    dsimp only
    set β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ k * v_fn h k)) * (d_fn h : ℚ) / (d₀ : ℚ)
    have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_prime k).ne_zero
    have hd0_pos : 0 < d₀ := by have := hd0_Icc.1; omega
    have hdh_pos : 0 < d_fn h := by have := (hd_Icc h hh).1; omega
    have hd0_ne0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0_pos.ne'
    have hdh_ne0 : (d_fn h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdh_pos.ne'
    have hβ_ne0 : β ≠ 0 := by
      dsimp only [β]
      exact div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_ne0 k)) hdh_ne0) hd0_ne0
    let e_eff : Fin s → ℤ := fun k => σ k * v_fn h k
    let numN : ℕ := (∏ k : Fin s, (q k) ^ (e_eff k).toNat) * d_fn h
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
      change (∏ k : Fin s, (q k : ℚ) ^ (e_eff k)) * (d_fn h : ℚ) / (d₀ : ℚ) = _
      rw [hprod_rat]; push_cast; ring
    have hβ_ne1 : β ≠ 1 := by
      intro hβ1
      have hden_ne : (denN : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenN_pos.ne'
      have hnum_eq_den : numN = denN := by
        have hq_eq : (numN : ℚ) = (denN : ℚ) := by
          rw [hβ_eq_frac] at hβ1; exact (div_eq_one_iff_eq hden_ne).mp hβ1
        exact_mod_cast hq_eq
      have hv0_pos : 0 < v_fn h k0 := by rw [hv_k0 h hh]; have := (hH_mem_St h hh).2.1; omega
      have hσ_ne : σ k0 ≠ 0 := by rcases hσ k0 with h1 | h1 <;> rw [h1] <;> norm_num
      have heff_ne0 : e_eff k0 ≠ 0 := mul_ne_zero hσ_ne (by omega)
      have hq0_pr : (q k0).Prime := hq_prime k0
      have hnot_dvd_d0 : ¬ q k0 ∣ d₀ := (Finset.mem_filter.mp hd0_D).2
      have hnot_dvd_dh : ¬ q k0 ∣ d_fn h := (Finset.mem_filter.mp (hd_D h hh)).2
      have hprime_dvd_prod : ∀ {P : ℕ}, P.Prime → ∀ (T : Finset (Fin s)) (g : Fin s → ℕ),
          P ∣ ∏ k ∈ T, g k → ∃ k ∈ T, P ∣ g k := fun hP T g => by
        induction T using Finset.induction_on with
        | empty => intro h'; simp at h'; exact absurd h' hP.ne_one
        | insert a s' ha ih =>
          intro h'; rw [Finset.prod_insert ha] at h'
          rcases hP.dvd_mul.mp h' with h1 | h2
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
        rcases hq0_pr.dvd_mul.mp hdvd_den with hprod_d | hdh_d
        · exact hnot_dvd_prod_of_zero (fun k => (e_eff k).toNat) (Int.toNat_of_nonpos (by omega)) hprod_d
        · exact hnot_dvd_dh hdh_d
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
      have hprod0 : QValGe p 0 (∏ k : Fin s, (q k : ℚ) ^ (σ k * v_fn h k)) := by
        simpa using QValGe_finset_prod hp Finset.univ (fun _ => 0)
          (fun k => (q k : ℚ) ^ (σ k * v_fn h k)) (fun k _ => hq_qval k _)
      simpa using QValGe_mul hp (QValGe_mul hp hprod0 (QValGe_nat p hp (d_fn h))) (hd_qinv d₀ hd0_D)
    have hβinv_q0 : QValGe p 0 β⁻¹ := by
      dsimp only [β]
      rw [inv_div, div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib]
      have hprod0 : QValGe p 0 (∏ k : Fin s, ((q k : ℚ) ^ (σ k * v_fn h k))⁻¹) := by
        have h1 : ∀ k : Fin s, ((q k : ℚ) ^ (σ k * v_fn h k))⁻¹ = (q k : ℚ) ^ (-(σ k * v_fn h k)) :=
          fun k => (_root_.zpow_neg _ _).symm
        simpa using QValGe_finset_prod hp Finset.univ (fun _ => 0)
          (fun k => ((q k : ℚ) ^ (σ k * v_fn h k))⁻¹) (fun k _ => by rw [h1 k]; exact hq_qval k _)
      simpa using QValGe_mul hp (QValGe_nat p hp d₀) (QValGe_mul hp hprod0 (hd_qinv (d_fn h) (hd_D h hh)))
    have hβ_q1 : QValGe p 1 (β - 1) := by
      have hres_eq : resMap (n₀ + h, d_fn h) = resMap (n₀, d₀) :=
        (hF_eq (n₀ + h, d_fn h) (hd_fn_F h hh) (n₀, d₀) hd0_F).1
      have hdenN_not_dvd : ¬ p ∣ denN := by
        intro hdvd
        rcases hp.dvd_mul.mp hdvd with hprod_d | hd0_d
        · have hprime_dvd_prod : ∀ (T : Finset (Fin s)),
              p ∣ ∏ k ∈ T, (q k) ^ (-e_eff k).toNat → ∃ k ∈ T, p ∣ (q k) ^ (-e_eff k).toNat := fun T => by
            induction T using Finset.induction_on with
            | empty => intro h'; simp at h'; exact absurd h' hp.ne_one
            | insert a s' ha ih =>
              intro h'; rw [Finset.prod_insert ha] at h'
              rcases hp.dvd_mul.mp h' with h1 | h2
              · exact ⟨a, Finset.mem_insert_self a s', h1⟩
              · obtain ⟨k, hk, hpk⟩ := ih h2; exact ⟨k, Finset.mem_insert_of_mem hk, hpk⟩
          obtain ⟨k, _, hpk⟩ := hprime_dvd_prod Finset.univ hprod_d
          exact hq_ne_p k ((Nat.prime_dvd_prime_iff_eq hp (hq_prime k)).mp (hp.dvd_of_dvd_pow hpk)).symm
        · exact Nat.not_dvd_of_pos_of_lt hd0_pos (lt_of_le_of_lt hd0_Icc.2 hQ_lt_p) hd0_d
      have hmod_eq : (numN : ZMod p) = (denN : ZMod p) := by
        have hprod_zmod :
            (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (e_eff k)) * (d_fn h : ZMod p) = (d₀ : ZMod p) := by
          dsimp only [e_eff, v_fn]
          have hstep : ∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * ((u_fn (n₀ + h) k : ℤ) - (u_fn n₀ k : ℤ))) =
              (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (n₀ + h) k : ℤ))) *
              (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn n₀ k : ℤ)))⁻¹ := by
            rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun k _ => ?_
            have hne_u : ((hq_unit k).unit : ZMod p) ≠ 0 := by rw [(hq_unit k).unit_spec]; exact (hq_unit k).ne_zero
            rw [mul_sub, zpow_sub₀ hne_u, div_eq_mul_inv]
          rw [hstep]
          have hres' : (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (n₀ + h) k : ℤ))) * (d_fn h : ZMod p) =
              (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn n₀ k : ℤ))) * (d₀ : ZMod p) := hres_eq
          have hpu : (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn n₀ k : ℤ))) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (by rw [(hq_unit k).unit_spec]; exact (hq_unit k).ne_zero)
          calc (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (n₀ + h) k : ℤ))) *
                  (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn n₀ k : ℤ)))⁻¹ * (d_fn h : ZMod p)
              = ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn (n₀ + h) k : ℤ))) * (d_fn h : ZMod p)) *
                  (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn n₀ k : ℤ)))⁻¹ := by ring
            _ = ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn n₀ k : ℤ))) * (d₀ : ZMod p)) *
                  (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn n₀ k : ℤ)))⁻¹ := by rw [hres']
            _ = (d₀ : ZMod p) * ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn n₀ k : ℤ))) *
                  (∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (σ k * (u_fn n₀ k : ℤ)))⁻¹) := by ring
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
        calc (∏ k : Fin s, (q k : ZMod p) ^ (e_eff k).toNat) * (d_fn h : ZMod p)
            = ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (e_eff k)) *
                (∏ k : Fin s, (q k : ZMod p) ^ (-e_eff k).toNat)) * (d_fn h : ZMod p) := by rw [← hnum_den]
          _ = (∏ k : Fin s, (q k : ZMod p) ^ (-e_eff k).toNat) *
                ((∏ k : Fin s, ((hq_unit k).unit : ZMod p) ^ (e_eff k)) * (d_fn h : ZMod p)) := by ring
          _ = (∏ k : Fin s, (q k : ZMod p) ^ (-e_eff k).toNat) * (d₀ : ZMod p) := by rw [hprod_zmod]
      have hdvd_diff : (p : ℤ) ∣ (numN : ℤ) - (denN : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; rw [hmod_eq, sub_self]
      rcases hdvd_diff with ⟨a_int, ha_int⟩
      refine ⟨a_int, denN, hdenN_not_dvd, hdenN_pos, ?_⟩
      rw [hβ_eq_frac, pow_one]
      have hden_ne : (denN : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenN_pos.ne'
      have ha_q : (numN : ℚ) - (denN : ℚ) = (p : ℚ) * (a_int : ℚ) := by exact_mod_cast ha_int
      field_simp [hden_ne]; linarith only [ha_q]
    exact ⟨hβ_ne0, hβ_ne1, hβ_q0, hβinv_q0, hβ_q1⟩

private lemma choose_le_two_pow_subexp (n k : ℕ) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have h1 : n.choose k ≤ 2 ^ n := by
    calc n.choose k ≤ ∑ j ∈ Finset.range (n + 1), n.choose j := by
          by_cases hk : k ≤ n
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast h1

private lemma log_factorial_le_mul_log_subexp (N : ℕ) :
    Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  by_cases hN : N = 0
  · subst hN; simp
  have hle : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
  have h1 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
    (by exact_mod_cast hle : (N.factorial : ℝ) ≤ (N : ℝ) ^ N)
  rwa [Real.log_pow] at h1

set_option maxHeartbeats 1200000 in
/-- **핵심 보조정리 60.5 (`sheared_r_dim_contradiction_given_tuple` — 고정 `r`-튜플 전단 모순 엔진)**:
이미 선택된 `r`-튜플 `(h, v, d₀, d)` (`s_flip = 1` 고정)에 대해,
절단 Bohr 단체 위의 다항식 비소멸(`hpoly_zf`)과 행렬식 높이 부등식(`hcontra`)이 동시에 성립하면 `False`! -/
theorem sheared_r_dim_contradiction_given_tuple
    {r p s m D₁ L U_cnt B Q a₀ b₀ d₀ : ℕ} {s_α : ℤ} {δ : ℝ}
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    {h : Fin r → ℕ} {v : Fin r → Fin s → ℤ} {d : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hp : p.Prime)
    (hq_prime : ∀ k, (q k).Prime) (hq_ne_p : ∀ k, q k ≠ p)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (he_pos : ∀ k, 1 ≤ e k)
    (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hp_a0 : ¬ p ∣ a₀) (hp_b0 : ¬ p ∣ b₀)
    (hs_α : s_α = 1 ∨ s_α = -1)
    (hm : 1 ≤ m) (hD1 : 1 ≤ D₁) (hL_ge2 : 2 ≤ L)
    (hB_pos : 1 ≤ B) (hQ_ge2 : 2 ≤ Q)
    (hd0_lo : Q / 2 ≤ d₀) (hd0_hi : d₀ ≤ Q)
    (hd_Icc : ∀ t : Fin r, Q / 2 ≤ d t ∧ d t ≤ Q)
    (hh_pos : ∀ t : Fin r, 1 ≤ h t) (hh_le : ∀ t : Fin r, h t ≤ U_cnt)
    (hbuck : ∀ (t : Fin r) (k : Fin s),
      |(v t k : ℝ) - ((h t : ℝ) / (e ⟨0, hs⟩ : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ))
    (hβ_props : ∀ t : Fin r,
      let β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ k * v t k)) * (d t : ℚ) / (d₀ : ℚ)
      β ≠ 0 ∧ β ≠ 1 ∧ QValGe p 0 β ∧ QValGe p 0 β⁻¹ ∧ QValGe p 1 (β - 1))
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hpoly_zf :
      let ξ : Fin r → ℝ := fun t => (h t : ℝ) / (e ⟨0, hs⟩ : ℝ)
      ∀ P : MvPolynomial (Fin r) ℚ, P ≠ 0 → P.totalDegree < (m + D₁) + D₁ →
        ∃ j ∈ simplexR r (L - 1),
          Int.fract (∑ t : Fin r, ξ t * (j t : ℝ)) ≤ δ - ξ ⟨0, hr⟩ ∧
          MvPolynomial.eval (fun t => (j t : ℚ)) P ≠ 0)
    (hα_cong : QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) - 1))
    (hcontra :
      let D₀ : ℕ := m + D₁
      let K₀ : ℕ := (simplexR r D₀).card
      let K₁ : ℕ := (simplexR r D₁).card
      let N : ℕ := K₀ + K₁
      let ξ_max : ℝ := (U_cnt : ℝ) / (e ⟨0, hs⟩ : ℝ)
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
  set α : ℚ := (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ)))
  let β : Fin r → ℚ := fun t => (∏ k : Fin s, (q k : ℚ) ^ (σ k * v t k)) * (d t : ℚ) / (d₀ : ℚ)
  have hd0_pos : 0 < d₀ := by omega
  have hd_pos : ∀ t : Fin r, 0 < d t := fun t => by have := (hd_Icc t).1; omega
  have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_prime k).ne_zero
  have ha0_ne0 : (a₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0_ne0 : (b₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsα_ne0 : (s_α : ℚ) ≠ 0 := by rcases hs_α with rfl | rfl <;> norm_num
  have hα_ne0 : α ≠ 0 := by
    dsimp only [α]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hsα_ne0 ha0_ne0) hb0_ne0)
      (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_ne0 k))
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
    have h1 : QValGe p 0 ((s_α : ℚ) * (a₀ : ℚ)) := by
      simpa using QValGe_mul hp (QValGe_int p hp s_α) (QValGe_nat p hp a₀)
    have h2 : QValGe p 0 (b₀ : ℚ)⁻¹ :=
      ⟨1, b₀, hp_b0, by omega, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩
    simpa using QValGe_mul hp (QValGe_mul hp h1 h2) (hQ0_prod _)
  have hα_inv0 : QValGe p 0 α⁻¹ := by
    dsimp only [α]
    rw [mul_inv, div_eq_mul_inv, mul_inv, inv_inv, ← Finset.prod_inv_distrib]
    have hprod_inv : QValGe p 0 (∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹) := by
      have heq : (∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹) =
          ∏ k : Fin s, (q k : ℚ) ^ (-(σ k * (e k : ℤ))) :=
        Finset.prod_congr rfl fun k _ => (_root_.zpow_neg _ _).symm
      rw [heq]; exact hQ0_prod _
    have hs_inv : QValGe p 0 (s_α : ℚ)⁻¹ := by
      rcases hs_α with rfl | rfl
      · simpa using QValGe_nat p hp 1
      · simpa using QValGe_int p hp (-1)
    have ha_inv : QValGe p 0 (a₀ : ℚ)⁻¹ :=
      ⟨1, a₀, hp_a0, by omega, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩
    have hprod_mul : QValGe p 0 ((s_α : ℚ)⁻¹ * (a₀ : ℚ)⁻¹ * (b₀ : ℚ) *
        (∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹)) := by
      simpa using QValGe_mul hp (QValGe_mul hp (QValGe_mul hp hs_inv ha_inv) (QValGe_nat p hp b₀)) hprod_inv
    have hcomm : ((s_α : ℚ) * (a₀ : ℚ))⁻¹ * (b₀ : ℚ) * (∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹) =
        (s_α : ℚ)⁻¹ * (a₀ : ℚ)⁻¹ * (b₀ : ℚ) * (∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹) := by
      rw [mul_inv]
    simpa only [hcomm] using hprod_mul
  have he0_rpos : (0 : ℝ) < (e k0 : ℝ) := by exact_mod_cast he_pos k0
  set ξ_max : ℝ := (U_cnt : ℝ) / (e k0 : ℝ)
  let ξ : Fin r → ℝ := fun t => (h t : ℝ) / (e k0 : ℝ)
  have hξ_pos : ∀ t : Fin r, 0 < ξ t := fun t => div_pos (by exact_mod_cast hh_pos t) he0_rpos
  have hξ_le_max : ∀ t : Fin r, ξ t ≤ ξ_max := fun t =>
    div_le_div_of_nonneg_right (by exact_mod_cast hh_le t) he0_rpos.le
  let i : (Fin r → ℕ) → ℤ := fun j => -⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋
  set S : Finset (Fin r → ℕ) :=
    (simplexR r L).filter (fun j => Int.fract (∑ t : Fin r, ξ t * (j t : ℝ)) ≤ δ)
  set S' : Finset (Fin r → ℕ) :=
    (simplexR r (L - 1)).filter (fun j => Int.fract (∑ t : Fin r, ξ t * (j t : ℝ)) ≤ δ - ξ t0)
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
      have hfr' : (∑ t : Fin r, ξ t * (j t : ℝ)) - (f0 : ℝ) ≤ δ - ξ t0 := hfr
      constructor
      · linarith only [hf0_le, hξ_pos t0]
      · linarith only [hfr', hδ_lt1]
    refine ⟨Finset.mem_filter.mpr ⟨mem_simplexR.mpr (by have := mem_simplexR.mp hsim; omega), ?_⟩, ?_⟩
    · change (∑ t : Fin r, ξ t * (j' t : ℝ)) - ((⌊∑ t : Fin r, ξ t * (j' t : ℝ)⌋ : ℤ) : ℝ) ≤ δ
      have hfr' : (∑ t : Fin r, ξ t * (j t : ℝ)) - (f0 : ℝ) ≤ δ - ξ t0 := hfr
      rw [hfl_j', hdot_j']; linarith only [hfr']
    · dsimp only [i]; rw [hfl_j']
  -- Step 1: Nonzero minor via `exists_nonzero_minor_r_dim` + `hpoly_zf`!
  obtain ⟨T, _hT_inj, hT_mem, hM_det_ne⟩ :=
    exists_nonzero_minor_r_dim (D₀ := D₀) (D₁ := D₁) hr hα_ne0
      (fun t => (hβ_props t).1) (hβ_props t0).2.1
      hS'_sub (fun j hj => (hS'_succ_and_const j hj).1) (fun j hj => (hS'_succ_and_const j hj).2)
      (fun R hR0 hRdeg hvan => by
        obtain ⟨j, hj_sim, hj_fr, hj_ne⟩ := hpoly_zf R hR0 hRdeg
        exact hj_ne (hvan j (Finset.mem_filter.mpr ⟨hj_sim, hj_fr⟩)))
  set M := rectShearedRMatrix r D₀ D₁ α β i T
  -- Step 2: Lossless `p`-adic determinant valuation via `det_rect_sheared_r_padic_val_ge`!
  have hM_qval : QValGe p (K₁ * m) M.det :=
    det_rect_sheared_r_padic_val_ge hp (by omega : m + D₁ ≤ D₀) hα_ne0 hα_0 hα_inv0 hα_cong
      (fun t => (hβ_props t).2.2.2.2) i T
  -- Step 3: Uniform denominator `D_bot` clearing all bottom-row entries!
  set posS : Finset (Fin s) := Finset.univ.filter (fun k : Fin s => σ k = 1)
  set negS : Finset (Fin s) := Finset.univ.filter (fun k : Fin s => σ k = -1)
  have hdisj_pn : Disjoint posS negS := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion_pn : posS ∪ negS = Finset.univ := by
    ext k; simp only [posS, negS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hσ k
  set E_a0 : ℕ := ⌈ξ_max * (L : ℝ)⌉₊
  set E_pos : ℕ := ⌈(L : ℝ) / (B : ℝ)⌉₊
  let E_neg : Fin s → ℕ := fun k => ⌈δ * (e k : ℝ) + (L : ℝ) / (B : ℝ)⌉₊
  set D_bot : ℕ := a₀ ^ E_a0 * (∏ k ∈ posS, (q k) ^ E_pos) * (∏ k ∈ negS, (q k) ^ (E_neg k)) * d₀ ^ L
  have hD_pos : 0 < D_bot :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) _)
      (Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _))
      (Finset.prod_pos fun k _ => pow_pos (hq_prime k).pos _)) (pow_pos hd0_pos _)
  have hD_entry_int : ∀ j ∈ S, ∃ z : ℤ,
      (z : ℚ) = (D_bot : ℚ) * α ^ (i j) * (∏ t : Fin r, (β t) ^ (j t)) := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨hsim, hfrac⟩
    have hfrac' : (∑ t : Fin r, ξ t * (j t : ℝ)) - ((⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℤ) : ℝ) ≤ δ := hfrac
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
      dsimp only [i]; push_cast; linarith only [hfrac']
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
      s_α ^ n_i * (a₀ : ℤ) ^ (E_a0 - n_i) * (b₀ : ℤ) ^ n_i *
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
    have ha0_eq : (a₀ : ℚ) ^ E_a0 * (a₀ : ℚ) ^ i j = (a₀ : ℚ) ^ (E_a0 - n_i) := by
      rw [hi_eq, ← zpow_natCast (a₀ : ℚ) E_a0, ← zpow_add₀ ha0_ne0, ← zpow_natCast]
      congr 1; omega
    have hb0_eq : ((b₀ : ℚ) ^ i j)⁻¹ = (b₀ : ℚ) ^ n_i := by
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
        ((∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j *
         (∏ t : Fin r, (∏ k : Fin s, (q k : ℚ) ^ (σ k * v t k)) ^ (j t))) =
        (∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + ∑ t : Fin r, v t k * (j t : ℤ)).toNat) *
        (∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - ∑ t : Fin r, v t k * (j t : ℤ)).toNat) := by
      have hp1 : (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j =
          ∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ) * i j) := by
        rw [hi_eq, _root_.zpow_neg, zpow_natCast, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k _ => by
          rw [← zpow_natCast ((q k : ℚ) ^ _), ← _root_.zpow_neg, ← _root_.zpow_mul, mul_neg]
      have hp2 : (∏ t : Fin r, (∏ k : Fin s, (q k : ℚ) ^ (σ k * v t k)) ^ (j t)) =
          ∏ k : Fin s, (q k : ℚ) ^ (∑ t : Fin r, σ k * v t k * (j t : ℤ)) := by
        calc ∏ t : Fin r, (∏ k : Fin s, (q k : ℚ) ^ (σ k * v t k)) ^ (j t)
            = ∏ t : Fin r, ∏ k : Fin s, ((q k : ℚ) ^ (σ k * v t k)) ^ (j t) :=
              Finset.prod_congr rfl fun t _ => (Finset.prod_pow _ _ _).symm
          _ = ∏ k : Fin s, ∏ t : Fin r, ((q k : ℚ) ^ (σ k * v t k)) ^ (j t) := Finset.prod_comm
          _ = ∏ k : Fin s, ∏ t : Fin r, (q k : ℚ) ^ (σ k * v t k * (j t : ℤ)) :=
              Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun t _ => by
                rw [← zpow_natCast ((q k : ℚ) ^ _), ← _root_.zpow_mul]
          _ = ∏ k : Fin s, (q k : ℚ) ^ (∑ t : Fin r, σ k * v t k * (j t : ℤ)) := by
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
          (∏ k ∈ posS, (q k : ℚ) ^ (σ k * (e k : ℤ) * i j) *
            (q k : ℚ) ^ (∑ t : Fin r, σ k * v t k * (j t : ℤ))) =
          ∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + ∑ t : Fin r, v t k * (j t : ℤ)).toNat := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hσk : σ k = 1 := (Finset.mem_filter.mp hk).2
        simp only [hσk, one_mul]
        rw [← zpow_natCast (q k : ℚ) E_pos, ← zpow_add₀ (hq_ne0 k), ← zpow_add₀ (hq_ne0 k), ← zpow_natCast]
        congr 1; have hnn := hexp_pos k hk; omega
      have hneg_m : (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
          (∏ k ∈ negS, (q k : ℚ) ^ (σ k * (e k : ℤ) * i j) *
            (q k : ℚ) ^ (∑ t : Fin r, σ k * v t k * (j t : ℤ))) =
          ∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - ∑ t : Fin r, v t k * (j t : ℤ)).toNat := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hσk : σ k = -1 := (Finset.mem_filter.mp hk).2
        have hsum_neg : (∑ t : Fin r, σ k * v t k * (j t : ℤ)) = -(∑ t : Fin r, v t k * (j t : ℤ)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => by rw [hσk]; ring
        rw [hsum_neg, hσk, neg_one_mul, neg_mul, ← zpow_natCast (q k : ℚ) (E_neg k),
            ← zpow_add₀ (hq_ne0 k), ← zpow_add₀ (hq_ne0 k), ← zpow_natCast]
        congr 1; have hnn := hexp_neg k hk; omega
      calc _ = ((∏ k ∈ posS, (q k : ℚ) ^ E_pos) *
                (∏ k ∈ posS, (q k : ℚ) ^ (σ k * (e k : ℤ) * i j) *
                  (q k : ℚ) ^ (∑ t : Fin r, σ k * v t k * (j t : ℤ)))) *
               ((∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
                (∏ k ∈ negS, (q k : ℚ) ^ (σ k * (e k : ℤ) * i j) *
                  (q k : ℚ) ^ (∑ t : Fin r, σ k * v t k * (j t : ℤ)))) := by ring
        _ = _ := by rw [hpos_m, hneg_m]
    have hβ_prod_split : (∏ t : Fin r, ((∏ k : Fin s, (q k : ℚ) ^ (σ k * v t k)) * (d t : ℚ) / (d₀ : ℚ)) ^ (j t)) =
        (∏ t : Fin r, (∏ k : Fin s, (q k : ℚ) ^ (σ k * v t k)) ^ (j t)) *
        (∏ t : Fin r, ((d t : ℚ) / (d₀ : ℚ)) ^ (j t)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => by rw [mul_div_assoc, mul_pow]
    push_cast
    rw [mul_zpow, div_zpow, mul_zpow, hβ_prod_split]
    calc _ = (s_α : ℚ) ^ n_i * (a₀ : ℚ) ^ (E_a0 - n_i) * (b₀ : ℚ) ^ n_i *
              ((∏ k ∈ posS, (q k : ℚ) ^ ((E_pos : ℤ) + (e k : ℤ) * i j + ∑ t : Fin r, v t k * (j t : ℤ)).toNat) *
               (∏ k ∈ negS, (q k : ℚ) ^ ((E_neg k : ℤ) - (e k : ℤ) * i j - ∑ t : Fin r, v t k * (j t : ℤ)).toNat)) *
              ((∏ t : Fin r, (d t : ℚ) ^ (j t)) * (d₀ : ℚ) ^ (L - ∑ t : Fin r, j t)) := by ring
      _ = ((s_α : ℚ) ^ i j) * ((a₀ : ℚ) ^ E_a0 * (a₀ : ℚ) ^ i j) * ((b₀ : ℚ) ^ i j)⁻¹ *
              ((∏ k ∈ posS, (q k : ℚ) ^ E_pos) * (∏ k ∈ negS, (q k : ℚ) ^ (E_neg k)) *
                ((∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) ^ i j *
                 (∏ t : Fin r, (∏ k : Fin s, (q k : ℚ) ^ (σ k * v t k)) ^ (j t)))) *
              ((d₀ : ℚ) ^ L * (∏ t : Fin r, ((d t : ℚ) / (d₀ : ℚ)) ^ (j t))) := by
          rw [hsα_zpow, ha0_eq, hb0_eq, hprod_eq, hd0_eq]
      _ = _ := by rw [div_eq_mul_inv ((s_α : ℚ) ^ i j * (a₀ : ℚ) ^ i j)]; ring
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
      rw [Fintype.prod_sum_type]; simp [scale, K₁]
    rw [hdet_scale, hprod_scale]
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
  set W_pos : ℝ := ∑ k ∈ posS, (e k : ℝ) * Real.log (q k : ℝ)
  set W_neg : ℝ := ∑ k ∈ negS, (e k : ℝ) * Real.log (q k : ℝ)
  set W_all : ℝ := ∑ k : Fin s, Real.log (q k : ℝ)
  set α_r : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)))
  have hα_r_pos : 0 < α_r :=
    mul_pos (div_pos (by exact_mod_cast ha₀) (by exact_mod_cast hb₀))
      (Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _)
  set B_bot : ℝ := (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * max W_pos W_neg + δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ)
  have hentry_bd : ∀ c : RowR r D₀ D₁, |(entryInt c : ℝ)| ≤ Real.exp B_bot := fun c => by
    set j : Fin r → ℕ := T c
    have hj_mem : j ∈ S := hT_mem c
    rcases Finset.mem_filter.mp hj_mem with ⟨hsim, hfrac⟩
    have hfrac' : (∑ t : Fin r, ξ t * (j t : ℝ)) - ((⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℤ) : ℝ) ≤ δ := hfrac
    have hsum_le_L : ∑ t : Fin r, j t ≤ L := by have := mem_simplexR.mp hsim; omega
    have hprod_q_e_pos : 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)) :=
      Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
    have hprod_q_v_pos : ∀ t : Fin r, 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ k * v t k) := fun t =>
      Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast (hq_prime k).pos) _
    let β_r : Fin r → ℝ := fun t => (∏ k : Fin s, (q k : ℝ) ^ (σ k * v t k)) * (d t : ℝ) / (d₀ : ℝ)
    have hβ_rpos : ∀ t : Fin r, 0 < β_r t := fun t =>
      div_pos (mul_pos (hprod_q_v_pos t) (by exact_mod_cast hd_pos t)) (by exact_mod_cast hd0_pos)
    have heq_r : |(entryInt c : ℝ)| = (D_bot : ℝ) * α_r ^ (i j) * (∏ t : Fin r, (β_r t) ^ (j t)) := by
      have hq_cast : ((entryInt c : ℚ) : ℝ) = ((D_bot : ℚ) * α ^ (i j) * (∏ t : Fin r, (β t) ^ (j t)) : ℚ) :=
        congrArg (Rat.cast : ℚ → ℝ) (hentryInt_eq c)
      have hα_abs : |(α : ℝ)| = α_r := by
        dsimp only [α, α_r]; push_cast
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by exact_mod_cast ha₀ : (0 : ℝ) < (a₀ : ℝ)),
            abs_of_pos (by exact_mod_cast hb₀ : (0 : ℝ) < (b₀ : ℝ)), abs_of_pos hprod_q_e_pos]
        have hsα_abs : |(s_α : ℝ)| = 1 := by rcases hs_α with rfl | rfl <;> norm_num
        rw [hsα_abs, one_mul]
      have hβ_abs : ∀ t : Fin r, |(β t : ℝ)| = β_r t := fun t => by
        dsimp only [β, β_r]; push_cast; exact abs_of_pos (hβ_rpos t)
      have hlhs : ((entryInt c : ℚ) : ℝ) = (entryInt c : ℝ) := by simp
      rw [hlhs] at hq_cast; rw [hq_cast]; push_cast
      rw [abs_mul, abs_mul, abs_of_pos (by exact_mod_cast hD_pos : (0 : ℝ) < (D_bot : ℝ)),
          abs_zpow, hα_abs, Finset.abs_prod]
      congr 1; refine Finset.prod_congr rfl fun t _ => by rw [abs_pow, hβ_abs t]
    have hentry_pos : 0 < |(entryInt c : ℝ)| := by
      rw [heq_r]
      exact mul_pos (mul_pos (by exact_mod_cast hD_pos) (zpow_pos hα_r_pos _))
        (Finset.prod_pos fun t _ => pow_pos (hβ_rpos t) _)
    rw [← Real.log_le_iff_le_exp hentry_pos]
    have hlog_eq : Real.log |(entryInt c : ℝ)| =
        ((E_a0 : ℝ) + (i j : ℝ)) * Real.log (a₀ : ℝ) + (-(i j : ℝ)) * Real.log (b₀ : ℝ) +
        (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
        (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) +
        ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) *
          (∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
        (∑ k : Fin s, (σ k : ℝ) *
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
          (E_a0 : ℝ) * Real.log (a₀ : ℝ) +
          (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
          (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) +
          (L : ℝ) * Real.log (d₀ : ℝ) := by
        dsimp only [D_bot]; push_cast
        have h1 : (0 : ℝ) < (a₀ : ℝ) ^ E_a0 := pow_pos (by exact_mod_cast ha₀) _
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
          Real.log (a₀ : ℝ) - Real.log (b₀ : ℝ) + ∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) := by
        dsimp only [α_r]
        rw [Real.log_mul (div_pos (by exact_mod_cast ha₀) (by exact_mod_cast hb₀)).ne' hprod_q_e_pos.ne',
            Real.log_div (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
      have hlogβ : ∀ t : Fin r, Real.log ((β_r t) ^ (j t)) =
          (j t : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ)) +
          (j t : ℝ) * Real.log (d t : ℝ) - (j t : ℝ) * Real.log (d₀ : ℝ) := fun t => by
        rw [Real.log_pow]; dsimp only [β_r]
        rw [Real.log_div (mul_pos (hprod_q_v_pos t) (by exact_mod_cast hd_pos t)).ne' (by exact_mod_cast hd0_pos.ne'),
            Real.log_mul (hprod_q_v_pos t).ne' (by exact_mod_cast (hd_pos t).ne'),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
        have hsum_eq : ∑ k : Fin s, Real.log ((q k : ℝ) ^ (σ k * v t k)) =
            ∑ k : Fin s, (σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ) :=
          Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
        rw [hsum_eq]; ring
      have hsum_logβ : ∑ t : Fin r, Real.log ((β_r t) ^ (j t)) =
          (∑ t : Fin r, (j t : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ))) +
          (∑ t : Fin r, (j t : ℝ) * Real.log (d t : ℝ)) - (∑ t : Fin r, (j t : ℝ)) * Real.log (d₀ : ℝ) := by
        calc ∑ t : Fin r, Real.log ((β_r t) ^ (j t))
            = ∑ t : Fin r, ((j t : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ)) +
                (j t : ℝ) * Real.log (d t : ℝ) - (j t : ℝ) * Real.log (d₀ : ℝ)) :=
              Finset.sum_congr rfl fun t _ => hlogβ t
          _ = (∑ t : Fin r, (j t : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ))) +
              (∑ t : Fin r, (j t : ℝ) * Real.log (d t : ℝ)) - ∑ t : Fin r, (j t : ℝ) * Real.log (d₀ : ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          _ = _ := by rw [Finset.sum_mul]
      rw [hlogD, hlogα, hsum_logβ]
      have hsum_split :
          (i j : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
          (∑ t : Fin r, (j t : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ))) =
          ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) *
            (∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) +
          (∑ k : Fin s, (σ k : ℝ) *
            (∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)) * Real.log (q k : ℝ)) := by
        have hswap : (∑ t : Fin r, (j t : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ))) =
            ∑ k : Fin s, (σ k : ℝ) * (∑ t : Fin r, (v t k : ℝ) * (j t : ℝ)) * Real.log (q k : ℝ) := by
          calc ∑ t : Fin r, (j t : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ))
              = ∑ t : Fin r, ∑ k : Fin s, (j t : ℝ) * ((σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ)) :=
                Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
            _ = ∑ k : Fin s, ∑ t : Fin r, (j t : ℝ) * ((σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ)) :=
                Finset.sum_comm
            _ = ∑ k : Fin s, (σ k : ℝ) * (∑ t : Fin r, (v t k : ℝ) * (j t : ℝ)) * Real.log (q k : ℝ) := by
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
    have hlog_a0_nn : 0 ≤ Real.log (a₀ : ℝ) := Real.log_nonneg (by exact_mod_cast ha₀)
    have hlog_b0_nn : 0 ≤ Real.log (b₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hb₀)
    have hlog_q_nn : ∀ k : Fin s, 0 ≤ Real.log (q k : ℝ) := fun k =>
      Real.log_nonneg (by exact_mod_cast (hq_prime k).one_lt.le)
    have hdot_nn : 0 ≤ ∑ t : Fin r, ξ t * (j t : ℝ) :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hξ_pos t).le (Nat.cast_nonneg _)
    have hfl_nn : (0 : ℝ) ≤ (⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hdot_nn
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
    have hlog_a0b0 : Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ) = Real.log ((a₀ : ℝ) * (b₀ : ℝ)) :=
      (Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0))).symm
    have hgrp1 : ((E_a0 : ℝ) + (i j : ℝ)) * Real.log (a₀ : ℝ) + (-(i j : ℝ)) * Real.log (b₀ : ℝ) ≤
        (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
      have hi_neg : -(i j : ℝ) = (⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℝ) := by dsimp only [i]; push_cast; ring
      rw [hi_neg]
      have h1 : ((E_a0 : ℝ) + (i j : ℝ)) * Real.log (a₀ : ℝ) ≤ (E_a0 : ℝ) * Real.log (a₀ : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hi_neg, hfl_nn]) hlog_a0_nn
      have h2 : (⌊∑ t : Fin r, ξ t * (j t : ℝ)⌋ : ℝ) * Real.log (b₀ : ℝ) ≤ (E_a0 : ℝ) * Real.log (b₀ : ℝ) :=
        mul_le_mul_of_nonneg_right hfl_le_Ea0 hlog_b0_nn
      have h3 : (E_a0 : ℝ) * (Real.log (a₀ : ℝ) + Real.log (b₀ : ℝ)) ≤
          (ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
        rw [hlog_a0b0]; exact mul_le_mul_of_nonneg_right hEa0_le (by linarith only [hlog_a0_nn, hlog_b0_nn, hlog_a0b0])
      linarith only [h1, h2, h3]
    have hgrp2 : (∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ)) +
        (∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)) ≤
        δ * max W_pos W_neg + ((L : ℝ) / (B : ℝ) + 1) * W_all := by
      have hEpos_le : (E_pos : ℝ) ≤ (L : ℝ) / (B : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hEneg_le : ∀ k : Fin s, (E_neg k : ℝ) ≤ δ * (e k : ℝ) + (L : ℝ) / (B : ℝ) + 1 := fun k => by
        have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ δ * (e k : ℝ) + (L : ℝ) / (B : ℝ) by positivity)).le
        linarith only [this]
      have hpos_bd : ∑ k ∈ posS, (E_pos : ℝ) * Real.log (q k : ℝ) ≤
          ((L : ℝ) / (B : ℝ) + 1) * ∑ k ∈ posS, Real.log (q k : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right hEpos_le (hlog_q_nn k)
      have hneg_bd : ∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ) ≤
          δ * W_neg + ((L : ℝ) / (B : ℝ) + 1) * ∑ k ∈ negS, Real.log (q k : ℝ) := by
        calc ∑ k ∈ negS, (E_neg k : ℝ) * Real.log (q k : ℝ)
            ≤ ∑ k ∈ negS, (δ * (e k : ℝ) + ((L : ℝ) / (B : ℝ) + 1)) * Real.log (q k : ℝ) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by linarith only [hEneg_le k]) (hlog_q_nn k)
          _ = (∑ k ∈ negS, δ * ((e k : ℝ) * Real.log (q k : ℝ))) +
              (∑ k ∈ negS, ((L : ℝ) / (B : ℝ) + 1) * Real.log (q k : ℝ)) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = δ * W_neg + ((L : ℝ) / (B : ℝ) + 1) * ∑ k ∈ negS, Real.log (q k : ℝ) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hWall_split : (∑ k ∈ posS, Real.log (q k : ℝ)) + (∑ k ∈ negS, Real.log (q k : ℝ)) = W_all := by
        rw [← Finset.sum_union hdisj_pn, hunion_pn]
      have hdist_W : ((L : ℝ) / (B : ℝ) + 1) * (∑ k ∈ posS, Real.log (q k : ℝ)) +
          ((L : ℝ) / (B : ℝ) + 1) * (∑ k ∈ negS, Real.log (q k : ℝ)) = ((L : ℝ) / (B : ℝ) + 1) * W_all := by
        rw [← mul_add, hWall_split]
      have hδW : δ * W_neg ≤ δ * max W_pos W_neg := mul_le_mul_of_nonneg_left (le_max_right _ _) hδ_pos.le
      linarith only [hpos_bd, hneg_bd, hdist_W, hδW]
    have hgrp3 : ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) *
        (∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ)) ≤
        δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
      have hx_nn : 0 ≤ (∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ) := by
        dsimp only [i]; push_cast; linarith only [Int.floor_le (∑ t : Fin r, ξ t * (j t : ℝ))]
      have hx_le : (∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ) ≤ δ := by
        dsimp only [i]; push_cast; linarith only [hfrac']
      have hsum_eq : ∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) =
          Real.log α_r - (Real.log (a₀ : ℝ) - Real.log (b₀ : ℝ)) := by
        have hlogα : Real.log α_r =
            Real.log (a₀ : ℝ) - Real.log (b₀ : ℝ) + ∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) := by
          dsimp only [α_r]
          rw [Real.log_mul (div_pos (by exact_mod_cast ha₀) (by exact_mod_cast hb₀)).ne' hprod_q_e_pos.ne',
              Real.log_div (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)),
              Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast (hq_prime k).pos) _).ne')]
          congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
        linarith only [hlogα]
      have hsum_le : ∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) ≤
          |Real.log α_r| + Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
        rw [hsum_eq]
        have h1 : Real.log α_r ≤ |Real.log α_r| := le_abs_self _
        linarith only [h1, hlog_a0_nn, hlog_b0_nn, hlog_a0b0]
      have hpos_rhs : 0 ≤ |Real.log α_r| + Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by
        have := abs_nonneg (Real.log α_r); linarith only [this, hlog_a0_nn, hlog_b0_nn, hlog_a0b0]
      calc ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) *
            (∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ))
          ≤ ((∑ t : Fin r, ξ t * (j t : ℝ)) + (i j : ℝ)) *
            (|Real.log α_r| + Real.log ((a₀ : ℝ) * (b₀ : ℝ))) := mul_le_mul_of_nonneg_left hsum_le hx_nn
        _ ≤ δ * (|Real.log α_r| + Real.log ((a₀ : ℝ) * (b₀ : ℝ))) := mul_le_mul_of_nonneg_right hx_le hpos_rhs
        _ = δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
    have hgrp4 : (∑ k : Fin s, (σ k : ℝ) *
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
            have hσabs : |(σ k : ℝ)| = 1 := by rcases hσ k with h | h <;> rw [h] <;> norm_num
            have hle1 : (σ k : ℝ) * (∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ)) ≤ (L : ℝ) / (B : ℝ) := by
              calc _ ≤ |(σ k : ℝ) * (∑ t : Fin r, ((v t k : ℝ) - ξ t * (e k : ℝ)) * (j t : ℝ))| := le_abs_self _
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
    linarith only [hgrp1, hgrp2, hgrp3, hgrp4, hgrp5,
      show ((L : ℝ) / (B : ℝ) + 1) * W_all + ((L : ℝ) / (B : ℝ)) * W_all = (2 * (L : ℝ) / (B : ℝ) + 1) * W_all by ring]
  have hcard_row : Fintype.card (RowR r D₀ D₁) = N := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  have hdet_le : |(M_int.det : ℝ)| ≤ (N.factorial : ℝ) * ((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁ := by
    have hdet_r : (M_int.det : ℝ) =
        ∑ σp : Equiv.Perm (RowR r D₀ D₁),
          ((Equiv.Perm.sign σp : ℤ) : ℝ) * (∏ row : RowR r D₀ D₁, (M_int (σp row) row : ℝ)) := by
      rw [Matrix.det_apply]; push_cast
      refine Finset.sum_congr rfl fun σp _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet_r]
    have hterm_le : ∀ σp : Equiv.Perm (RowR r D₀ D₁),
        |((Equiv.Perm.sign σp : ℤ) : ℝ) * (∏ row : RowR r D₀ D₁, (M_int (σp row) row : ℝ))| ≤
          ((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁ := fun σp => by
      rw [abs_mul]
      have hsign1 : |((Equiv.Perm.sign σp : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σp) with h' | h' <;> rw [h'] <;> norm_num
      rw [hsign1, one_mul, Finset.abs_prod]
      have hreindex : (∏ row : RowR r D₀ D₁, |(M_int (σp row) row : ℝ)|) =
          ∏ row : RowR r D₀ D₁, |(M_int row (σp.symm row) : ℝ)| :=
        (Equiv.prod_comp σp.symm (fun i => |(M_int (σp i) i : ℝ)|)).symm.trans
          (Finset.prod_congr rfl fun row _ => by simp)
      rw [hreindex, Fintype.prod_sum_type]
      have hbinom_bd : ∀ (col : RowR r D₀ D₁) (k : Fin r → ℕ),
          |∏ t : Fin r, ((T col t).choose (k t) : ℝ)| ≤ (2 : ℝ) ^ L := fun col k => by
        have hj_sum : ∑ t : Fin r, T col t ≤ L := by
          have := mem_simplexR.mp (Finset.mem_filter.mp (hT_mem col)).1; omega
        rw [abs_of_nonneg (Finset.prod_nonneg fun t _ => Nat.cast_nonneg _)]
        calc ∏ t : Fin r, ((T col t).choose (k t) : ℝ)
            ≤ ∏ t : Fin r, (2 : ℝ) ^ (T col t) :=
              Finset.prod_le_prod₀ (fun t _ => Nat.cast_nonneg _) (fun t _ => choose_le_two_pow_subexp _ _)
          _ = (2 : ℝ) ^ (∑ t : Fin r, T col t) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hj_sum
      have htop : (∏ k : {k // k ∈ simplexR r D₀}, |(M_int (Sum.inl k) (σp.symm (Sum.inl k)) : ℝ)|) ≤ ((2 : ℝ) ^ L) ^ K₀ := by
        calc _ ≤ ∏ _k : {k // k ∈ simplexR r D₀}, (2 : ℝ) ^ L := by
              refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
              dsimp only [M_int]; push_cast; exact hbinom_bd _ _
          _ = ((2 : ℝ) ^ L) ^ K₀ := by simp [K₀]
      have hbot : (∏ k : {k // k ∈ simplexR r D₁}, |(M_int (Sum.inr k) (σp.symm (Sum.inr k)) : ℝ)|) ≤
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
    calc |∑ σp : Equiv.Perm (RowR r D₀ D₁),
            ((Equiv.Perm.sign σp : ℤ) : ℝ) * (∏ row : RowR r D₀ D₁, (M_int (σp row) row : ℝ))|
        ≤ ∑ σp : Equiv.Perm (RowR r D₀ D₁),
            |((Equiv.Perm.sign σp : ℤ) : ℝ) * (∏ row : RowR r D₀ D₁, (M_int (σp row) row : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σp : Equiv.Perm (RowR r D₀ D₁), (((2 : ℝ) ^ L) ^ N * (Real.exp B_bot) ^ K₁) :=
          Finset.sum_le_sum fun σp _ => hterm_le σp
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
    have hfac := log_factorial_le_mul_log_subexp N
    linarith only [h1, hfac]
  linarith only [hlow_log, hup_log, hcontra]

private lemma card_large_primes_le_subexp {S : Finset ℕ} {R : ℕ} {α : ℝ}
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

private lemma exists_thresh_log_rpow_le_subexp (A β : ℝ) (hA : 0 < A) (hβ : 0 < β) :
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

set_option maxHeartbeats 1600000 in
/-- **핵심 보조정리 60.6 (`kill_at_min_prime_subexp` — 최소 우세 소인수 $p \le R^{1/3}$에서의 모순 소거)**:
임의의 $\varepsilon \in (0, 1/10]$에 대해, 충분히 큰 $R$에서 $H > R^\varepsilon$이고
$z$의 우세 소인수 $p$가 $R^{\varepsilon/8} < p \le R^{1/3}$와 $\gamma_p \ge \varepsilon^2 / 1000$을 만족하면
Section 1–3 (`unimodular_lucas_simplex_zero_free`, `exists_prime_hit_all_buckets`)과
`exists_collision_fiber_subexp`, `sheared_r_dim_contradiction_given_tuple`의 결합으로 `False`가 도출된다! -/
private lemma kill_at_min_prime_subexp
    {x y z R p : ℕ} {ε H K_hb K_s : ℝ}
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
    (hp_cub : (p : ℝ) ^ (3 : ℕ) ≤ (R : ℝ))
    (hγ_ge : ε ^ 2 / 1000 ≤ ((z.factorization p : ℝ) * Real.log (p : ℝ)) / H)
    (hH_big : (R : ℝ) ^ ε < H)
    (hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    (hR_thresh :
      let γ_min : ℝ := ε ^ 2 / 1000
      let δ_min : ℝ := (ε / 10) * γ_min
      let K : ℕ := ⌈20 / ε⌉₊
      let η : ℝ := ε / 40
      let M_bud : ℝ := ε ^ 3 / 100000
      let r : ℕ := max 2 ⌈64 * (K : ℝ) / δ_min⌉₊
      let M_fejer : ℕ := 32 * r ^ 2
      let B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      let C_eX : ℝ := 32 * (K : ℝ) / (ε * γ_min)
      let C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
      let C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
      max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) ∧
      (2 * K_hb + K_s) * (10 / M_bud) ≤ (R : ℝ) ^ (ε / 12) ∧
      (16 / ε + 3) * K_s / M_bud ≤ (R : ℝ) ^ (ε / 4) ∧
      (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε ∧
      (10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ_min)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε ∧
      (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) ∧
      C_pig ≤ (R : ℝ) ^ (ε / 15) ∧
      (2 * (M_fejer : ℝ) + 16 / (ε * δ_min) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) ∧
      C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) ∧
      H ≤ (R : ℝ)) :
    False := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_ge2]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_ge2])
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set γ_min : ℝ := ε ^ 2 / 1000
  set δ_min : ℝ := (ε / 10) * γ_min
  set K : ℕ := ⌈20 / ε⌉₊
  set η : ℝ := ε / 40
  set M_bud : ℝ := ε ^ 3 / 100000
  set r : ℕ := max 2 ⌈64 * (K : ℝ) / δ_min⌉₊
  set M_fejer : ℕ := 32 * r ^ 2
  set B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 32 * (K : ℝ) / (ε * γ_min)
  set C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
  set C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
  rcases hR_thresh with ⟨hR_log_big, hRt1, hRt2, hRt3, hRt4, hRt5, hRt6, hRt7, hRt8, hR_H_le⟩
  have hγmin_pos : 0 < γ_min := by positivity
  have hδmin_pos : 0 < δ_min := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 400 := by dsimp only [η]; linarith only [hε_le]
  have hMbud_pos : 0 < M_bud := by positivity
  have hr_ge2 : 2 ≤ r := le_max_left _ _
  have hr_ge1 : 1 ≤ r := by omega
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_ge1
  have hB_pos : 1 ≤ B_const := le_max_left _ _
  have hK_ge_real : 20 / ε ≤ (K : ℝ) := Nat.le_ceil _
  have hK_ge200 : (200 : ℝ) ≤ (K : ℝ) := by
    have h1 : (200 : ℝ) ≤ 20 / ε := by rw [le_div_iff₀ hε_pos]; linarith only [hε_le]
    exact le_trans h1 hK_ge_real
  have hK_pos : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by linarith only [hK_ge200]
    exact_mod_cast this
  have hCNK_ge1 : 1 ≤ C_NK := by dsimp only [C_NK]; linarith [pow_nonneg (show (0 : ℝ) ≤ 16 * (r : ℝ) / η by positivity) r]
  have hlogR_ge_1000 : 1000 / ε ≤ Real.log (R : ℝ) := le_trans (le_max_left _ _) hR_log_big
  have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) := by
    have : (1 : ℝ) ≤ 1000 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
    linarith only [hlogR_ge_1000, this]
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
  have hp_rpow_le : (p : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (by positivity) hp_cub (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul hp_rpos.le] at h1
    simpa only [show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] using h1
  set m : ℕ := z.factorization p
  have hm_pos : 1 ≤ m := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  set γ : ℝ := ((m : ℝ) * Real.log (p : ℝ)) / H
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]; rw [div_le_one hH_pos]
    have hpm_le_z : p ^ m ≤ z := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p)
    have h1 := Real.log_le_log (pow_pos hp_rpos m) (by exact_mod_cast hpm_le_z : (p : ℝ) ^ m ≤ (z : ℝ))
    rw [Real.log_pow] at h1; exact le_trans h1 hz_le_H
  have hγ_pos : 0 < γ := lt_of_lt_of_le hγmin_pos hγ_ge
  have hm_ge_raw : γ_min * H / Real.log (R : ℝ) ≤ (m : ℝ) := by
    have h1 : γ_min * H ≤ (m : ℝ) * Real.log (p : ℝ) := (le_div_iff₀ hH_pos).mp hγ_ge
    rw [div_le_iff₀ hlogR_pos]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg m))
  have hm_le_raw : (m : ℝ) ≤ (8 / ε) * (H / Real.log (R : ℝ)) := by
    have h1 : (m : ℝ) * ((ε / 8) * Real.log (R : ℝ)) ≤ H :=
      le_trans (mul_le_mul_of_nonneg_left hlogp_ge (Nat.cast_nonneg m)) ((div_le_one hH_pos).mp hγ_le1)
    have h3 : (m : ℝ) ≤ H / ((ε / 8) * Real.log (R : ℝ)) := (le_div_iff₀ (by positivity)).mpr h1
    have h4 : H / ((ε / 8) * Real.log (R : ℝ)) = (8 / ε) * (H / Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hlogR_pos.ne']
    linarith only [h3, h4]
  have hm_big : 10 ^ 7 * (K : ℝ) * (r : ℝ) / η ≤ (m : ℝ) := by
    have h1 : (10 ^ 7 * (K : ℝ) * (r : ℝ) / η) * Real.log (R : ℝ) =
        γ_min * ((10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ_min)) * Real.log (R : ℝ)) := by
      field_simp [hγmin_pos.ne', hη_pos.ne']
    have h2 : (10 ^ 7 * (K : ℝ) * (r : ℝ) / η) * Real.log (R : ℝ) ≤ γ_min * H := by
      rw [h1]; exact mul_le_mul_of_nonneg_left (le_trans hRt4 hH_big.le) hγmin_pos.le
    exact le_trans ((le_div_iff₀ hlogR_pos).mpr h2) hm_ge_raw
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
    have h1 := card_large_primes_le_subexp hR_ge2 (by positivity : (0 : ℝ) < ε / 8) hPxy_prod_le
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
          dsimp only [M_bud]; have : ε ^ 3 ≤ 1 := pow_le_one₀ hε_pos.le (by linarith only [hε_le]); linarith only [this]
        have h10 : 1 ≤ 10 / M_bud := (one_le_div hMbud_pos).mpr (by linarith only [hmb])
        nlinarith only [h10, hK_hb, hK_s]
      have h3 : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ ε := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      calc 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4)
          ≤ (2 * K_hb + K_s) * (R : ℝ) ^ (ε / 4) := by nlinarith only [h1, hK_hb]
        _ ≤ (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right (le_trans h2 hRt1) (by positivity)
        _ ≤ (R : ℝ) ^ ε := h3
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
  have hq0_big_R : (R : ℝ) ^ (ε / 8) < (q₀ : ℝ) := by
    rcases Finset.mem_union.mp hq₀_mem with h | h <;> exact (Finset.mem_filter.mp h).2
  have hlog_q0_ge : (ε / 8) * Real.log (R : ℝ) ≤ Real.log (q₀ : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hq0_big_R
    rw [Real.log_rpow hR_pos] at h1; exact h1.le
  have hlog_q0_le : Real.log (q₀ : ℝ) ≤ Real.log (R : ℝ) := by
    have hq0_dvd : q₀ ∣ R := by
      have h1 : q₀ ∣ ∏ q ∈ Pxy, q := Finset.dvd_prod_of_mem id hq₀_mem
      have hsub : Pxy ⊆ (x * y * z).primeFactors := Finset.union_subset
        (fun q hq => Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
        (fun q hq => Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
      exact dvd_trans h1 (by rw [hR_eq]; exact Finset.prod_dvd_prod_of_subset _ _ id hsub)
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    exact Real.log_le_log (by exact_mod_cast hq0p.pos) (by exact_mod_cast Nat.le_of_dvd (by rw [hR_eq]; exact rad_pos _) hq0_dvd)
  set e₀ : ℕ := e_fn ⟨0, hs_pos⟩
  have he0_pos : 1 ≤ e₀ := he_pos ⟨0, hs_pos⟩
  have he0_big : (ε / 8) * H / Real.log (R : ℝ) ≤ (e₀ : ℝ) := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    rw [he0_eq, div_le_iff₀ hlogR_pos]
    exact le_trans hq₀_big (mul_le_mul_of_nonneg_left hlog_q0_le (Nat.cast_nonneg _))
  have he0_le : (e₀ : ℝ) ≤ (16 / ε) * (H / Real.log (R : ℝ)) := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    have hpow_le : q₀ ^ e₀ ≤ x * y := by
      rw [he0_eq]; exact Nat.le_of_dvd (by positivity) (Nat.ordProj_dvd (x * y) q₀)
    have hlog_le : (e₀ : ℝ) * Real.log (q₀ : ℝ) ≤ 2 * H := by
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hq0p.pos) e₀)
        (by exact_mod_cast hpow_le : (q₀ : ℝ) ^ e₀ ≤ ((x * y : ℕ) : ℝ))
      rw [Real.log_pow, Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))] at h1
      linarith only [h1, hx_le_H, hy_le_H]
    have h2 : (e₀ : ℝ) * ((ε / 8) * Real.log (R : ℝ)) ≤ 2 * H :=
      le_trans (mul_le_mul_of_nonneg_left hlog_q0_ge (Nat.cast_nonneg e₀)) hlog_le
    have h3 : (e₀ : ℝ) ≤ (2 * H) / ((ε / 8) * Real.log (R : ℝ)) := (le_div_iff₀ (by positivity)).mpr h2
    have h4 : (2 * H) / ((ε / 8) * Real.log (R : ℝ)) = (16 / ε) * (H / Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hlogR_pos.ne']; ring
    linarith only [h3, h4]
  -- Choose `δ`, `D₁`, `D₀`, `D_tot`, `X`, `Q`, `N_fib`, `U_cnt`!
  set δ : ℝ := (ε / 10) * γ
  have hδ_ge_min : δ_min ≤ δ := mul_le_mul_of_nonneg_left hγ_ge (by positivity)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; nlinarith only [hε_pos, hε_le, hγ_le1]
  set D₁ : ℕ := max 1 ⌈η * (m : ℝ) / 4⌉₊
  have hD1_pos : 1 ≤ D₁ := le_max_left _ _
  set D₀ : ℕ := m + D₁
  set D_tot : ℕ := D₀ + D₁
  have hD1_ge_2r : 2 * (r : ℝ) ≤ (D₁ : ℝ) := by
    have h1 : η * (m : ℝ) / 4 ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈η * (m : ℝ) / 4⌉₊)
    have h2 : 250 * (r : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      nlinarith only [hm1, hsimp, hK_ge200, hr_rpos]
    linarith only [h1, h2, hr_rpos]
  have hD1_le : (D₁ : ℝ) ≤ η * (m : ℝ) / 2 := by
    have h2 : (1 : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      nlinarith only [hm1, hsimp, hK_ge200, hr1]
    have hceil_ge1 : 1 ≤ ⌈η * (m : ℝ) / 4⌉₊ := by exact_mod_cast le_trans h2 (Nat.le_ceil _)
    rw [show D₁ = ⌈η * (m : ℝ) / 4⌉₊ from max_eq_right hceil_ge1]
    have h1 : (⌈η * (m : ℝ) / 4⌉₊ : ℝ) ≤ η * (m : ℝ) / 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hDtot_le : (D_tot : ℝ) ≤ (1 + η) * (m : ℝ) := by dsimp only [D_tot, D₀]; push_cast; linarith only [hD1_le]
  set X : ℕ := D_tot / K
  have hX_ge_1e6 : 10 ^ 6 ≤ X := by
    have hDtot_ge : (10 ^ 6 : ℝ) * (K : ℝ) ≤ (D_tot : ℝ) := by
      have hm1 : (10 ^ 6 : ℝ) * (K : ℝ) ≤ (m : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
        have hinv : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).mpr (by linarith only [hη_le])
        have hmul : (10 ^ 6 : ℝ) * (K : ℝ) ≤ 10 ^ 7 * (K : ℝ) * (r : ℝ) / η := by
          rw [le_div_iff₀ hη_pos]; nlinarith only [hK_ge200, hr1, hη_pos, hη_le]
        exact le_trans hmul hm_big
      have hle : (m : ℝ) ≤ (D_tot : ℝ) := by
        dsimp only [D_tot, D₀]; push_cast
        have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg D₁
        linarith only [hD1_nn]
      exact le_trans hm1 hle
    have hnat : 10 ^ 6 * K ≤ D_tot := by exact_mod_cast hDtot_ge
    exact (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr hnat
  have hX_ge_div2K : (γ_min / (2 * (K : ℝ))) * (H / Real.log (R : ℝ)) ≤ (X : ℝ) := by
    have hdiv_add : D_tot ≤ K * X + K := by
      have h1 := Nat.div_add_mod D_tot K
      have h2 := Nat.mod_lt D_tot (by omega : 0 < K)
      change K * X + D_tot % K = D_tot at h1
      omega
    have hr1 : (D_tot : ℝ) ≤ (K : ℝ) * (X : ℝ) + (K : ℝ) := by exact_mod_cast hdiv_add
    have hK_le : (K : ℝ) ≤ (K : ℝ) * (X : ℝ) := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      nlinarith only [hK_ge200, hX1]
    have hD_le_2KX : (D_tot : ℝ) ≤ 2 * (K : ℝ) * (X : ℝ) := by linarith only [hr1, hK_le]
    have hm_le_D : (m : ℝ) ≤ (D_tot : ℝ) := by
      dsimp only [D_tot, D₀]; push_cast
      have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg D₁
      linarith only [hD1_nn]
    have h1 : γ_min * (H / Real.log (R : ℝ)) ≤ 2 * (K : ℝ) * (X : ℝ) := by
      calc γ_min * (H / Real.log (R : ℝ)) = γ_min * H / Real.log (R : ℝ) := by ring
        _ ≤ (m : ℝ) := hm_ge_raw
        _ ≤ (D_tot : ℝ) := hm_le_D
        _ ≤ 2 * (K : ℝ) * (X : ℝ) := hD_le_2KX
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
    have hsimp : (2 * (K : ℝ) * (X : ℝ)) / (2 * (K : ℝ)) = (X : ℝ) := by
      have hK_ne : (K : ℝ) ≠ 0 := by linarith only [hK_ge200]
      field_simp [hK_ne]
    linarith only [h2, hsimp, show γ_min * (H / Real.log (R : ℝ)) / (2 * (K : ℝ)) =
      (γ_min / (2 * (K : ℝ))) * (H / Real.log (R : ℝ)) by ring]
  have he0_le_CeX : (e₀ : ℝ) ≤ C_eX * (X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hX_ge_div2K (show (0 : ℝ) ≤ C_eX by positivity)
    have hsimp : C_eX * ((γ_min / (2 * (K : ℝ))) * (H / Real.log (R : ℝ))) = (16 / ε) * (H / Real.log (R : ℝ)) := by
      have hK_ne : (K : ℝ) ≠ 0 := by linarith only [hK_ge200]
      dsimp only [C_eX]; field_simp [hK_ne, hε_pos.ne', hγmin_pos.ne']; ring
    linarith only [he0_le, h1, hsimp]
  -- Choose `Q = ⌊p^(1 - ε/2)⌋₊`, `N_fib = ⌈R^(ε/10)⌉₊`, `U_cnt`!
  set Q : ℕ := ⌊(p : ℝ) ^ (1 - ε / 2)⌋₊
  have hp_pow_eps : (8 : ℝ) ≤ (p : ℝ) ^ (ε / 2) := by
    have h1 : (R : ℝ) ^ (ε ^ 2 / 16) = ((R : ℝ) ^ (ε / 8)) ^ (ε / 2) := by
      rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
    have h2 : ((R : ℝ) ^ (ε / 8)) ^ (ε / 2) ≤ (p : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hp_big.le (by positivity)
    linarith only [hRt5, h1, h2]
  have hp_pow_main : (8 : ℝ) ≤ (p : ℝ) ^ (1 - ε / 2) := by
    have h1 : (p : ℝ) ^ (ε / 2) ≤ (p : ℝ) ^ (1 - ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith only [hε_le])
    exact le_trans hp_pow_eps h1
  have hQ_ge7 : 7 ≤ Q := by
    have h1 : (7 : ℝ) ≤ (p : ℝ) ^ (1 - ε / 2) - 1 := by linarith only [hp_pow_main]
    have h2 : (p : ℝ) ^ (1 - ε / 2) - 1 < (Q : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - ε / 2)); linarith only [this]
    have h3 : (7 : ℝ) < (Q : ℝ) := lt_of_le_of_lt h1 h2
    exact_mod_cast h3.le
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_le_rpow : (Q : ℝ) ≤ (p : ℝ) ^ (1 - ε / 2) := Nat.floor_le (by positivity)
  have hQ_lt_p : Q < p := by
    have hprod : (p : ℝ) ^ (1 - ε / 2) * (p : ℝ) ^ (ε / 2) = (p : ℝ) := by
      rw [← Real.rpow_add hp_rpos]; simp
    have hlt : (Q : ℝ) < (p : ℝ) := by nlinarith only [hQ_le_rpow, hprod, hp_pow_eps, hp_pow_main]
    exact_mod_cast hlt
  have hlogQ_le : Real.log (Q : ℝ) ≤ (1 - ε / 2) * Real.log (p : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_le_rpow
    rwa [Real.log_rpow hp_rpos] at h1
  set N_fib : ℕ := ⌈(R : ℝ) ^ (ε / 10)⌉₊
  have hNfib_pos : 1 ≤ N_fib := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hNfib_le : (N_fib : ℝ) ≤ 2 * (R : ℝ) ^ (ε / 10) := by
    have h1 : (N_fib : ℝ) ≤ (R : ℝ) ^ (ε / 10) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (1 : ℝ) ≤ (R : ℝ) ^ (ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    linarith only [h1, h2]
  set U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)⌉₊ + 2
  have hU_le_R3 : (U_cnt : ℝ) ≤ (R : ℝ) ^ (ε / 3) := by
    have h1 : (U_cnt : ℝ) ≤ 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 3 := by
      dsimp only [U_cnt]; push_cast
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) by positivity)).le
      linarith only [this]
    have hpow_add : (R : ℝ) ^ (ε / 10) * (R : ℝ) ^ (ε / 6) = (R : ℝ) ^ (4 * ε / 15) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have hpow_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ (4 * ε / 15) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    have h2 : 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) ≤
        64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (R : ℝ) ^ (4 * ε / 15) := by
      calc 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)
          ≤ 32 * (2 * (R : ℝ) ^ (ε / 10)) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) := by
            have hnn : 0 ≤ (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) := by positivity
            nlinarith only [hNfib_le, hnn]
        _ = 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * ((R : ℝ) ^ (ε / 10) * (R : ℝ) ^ (ε / 6)) := by ring
        _ = 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (R : ℝ) ^ (4 * ε / 15) := by rw [hpow_add]
    have h3 : (U_cnt : ℝ) ≤ C_pig * (R : ℝ) ^ (4 * ε / 15) := by
      dsimp only [C_pig]; nlinarith only [h1, h2, hpow_ge1]
    calc (U_cnt : ℝ) ≤ C_pig * (R : ℝ) ^ (4 * ε / 15) := h3
      _ ≤ (R : ℝ) ^ (ε / 15) * (R : ℝ) ^ (4 * ε / 15) := mul_le_mul_of_nonneg_right hRt6 (by positivity)
      _ = (R : ℝ) ^ (ε / 3) := by rw [← Real.rpow_add hR_pos]; congr 1; ring
  -- Verify Pigeonhole condition for `exists_collision_fiber_subexp`!
  have hpigeon : N_fib * ((p - 1) * B_const ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2) := by
    have hQ4 : (p : ℝ) ^ (1 - ε / 2) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have hnat : Q ≤ 4 * ((Q - Q / 2 + 1) / 2) := by omega
      have hr1 : (Q : ℝ) ≤ 4 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hQ_gt : (p : ℝ) ^ (1 - ε / 2) / 2 ≤ (Q : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - ε / 2))
        linarith only [hlt, hp_pow_main]
      linarith only [hQ_gt, hr1]
    have hp_eps_le_R6 : (p : ℝ) ^ (ε / 2) ≤ (R : ℝ) ^ (ε / 6) := by
      have h1 := Real.rpow_le_rpow hp_rpos.le hp_rpow_le (show (0 : ℝ) ≤ ε / 2 by positivity)
      rw [← Real.rpow_mul hR_pos.le] at h1
      simpa only [show ((1 : ℝ) / 3) * (ε / 2) = ε / 6 by ring] using h1
    have hp_le : (p : ℝ) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (R : ℝ) ^ (ε / 6) := by
      have hprod : (p : ℝ) = (p : ℝ) ^ (1 - ε / 2) * (p : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hp_rpos]; simp
      rw [hprod]
      exact mul_le_mul hQ4 hp_eps_le_R6 (by positivity) (by positivity)
    have hB_mono : (B_const : ℝ) ^ (s - 1) ≤ (B_const : ℝ) ^ (⌈8 / ε⌉₊) :=
      pow_le_pow_right₀ (by exact_mod_cast hB_pos) hs_le_ceil
    have hU_gt : 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) < (U_cnt : ℝ) := by
      dsimp only [U_cnt]; push_cast
      have := Nat.le_ceil (32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊))
      linarith only [this]
    have hQdiv_pos : (0 : ℝ) < (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have : 1 ≤ (Q - Q / 2 + 1) / 2 := by omega
      exact_mod_cast this
    have hr_lt : ((N_fib * ((p - 1) * B_const ^ (s - 1)) : ℕ) : ℝ) < ((U_cnt * ((Q - Q / 2 + 1) / 2) : ℕ) : ℝ) := by
      push_cast
      have hpm1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      calc (N_fib : ℝ) * (((p - 1 : ℕ) : ℝ) * (B_const : ℝ) ^ (s - 1))
          ≤ (N_fib : ℝ) * ((p : ℝ) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpm1 hB_mono (by positivity) (by positivity)) (Nat.cast_nonneg _)
        _ ≤ (N_fib : ℝ) * ((8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (R : ℝ) ^ (ε / 6)) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_le (by positivity)) (Nat.cast_nonneg _)
        _ = (8 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by ring
        _ ≤ (32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
            have hnn : 0 ≤ (N_fib : ℝ) * (R : ℝ) ^ (ε / 6) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by positivity
            linarith only [hnn]
        _ < (U_cnt : ℝ) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hU_gt hQdiv_pos
    exact_mod_cast hr_lt
  -- Step 1: Extract collision fiber `H` of size `≥ N_fib`!
  obtain ⟨H_fib, d₀, v_fib, d_fib, hHfib_ne, hHfib_card, hHfib_sub, hd0_lo, hd0_hi, hd_Icc_fib,
      hv_k0_fib, hbuck_fib, hβ_fib⟩ :=
    exists_collision_fiber_subexp hs_pos hp hq_prime hq_inj hq_ne_p hσ_fn he_pos
      hB_pos hQ_ge2 hQ_lt_p hNfib_pos hpigeon
  -- Step 2: Apply Fejér prime averaging (`exists_prime_hit_all_buckets`) to `H_fib`!
  have hMU_lt : 2 * M_fejer * U_cnt < e₀ := by
    have h1 : (2 * (M_fejer : ℝ)) * ((8 / ε) * Real.log (R : ℝ)) < (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 < (16 / (ε * δ_min) + 1) * (8 / ε) * Real.log (R : ℝ) := by positivity
      linarith only [hRt7, hpos]
    have h2 : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have h3 : (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ)) < H := by
      calc (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ))
          = ((2 * (M_fejer : ℝ)) * ((8 / ε) * Real.log (R : ℝ))) * (U_cnt : ℝ) := by ring
        _ < (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) := by
            have hU_pos : (0 : ℝ) < (U_cnt : ℝ) := by dsimp only [U_cnt]; positivity
            calc _ < (R : ℝ) ^ (ε / 6) * (U_cnt : ℝ) := mul_lt_mul_of_pos_right h1 hU_pos
              _ ≤ (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) := mul_le_mul_of_nonneg_left hU_le_R3 (by positivity)
        _ ≤ (R : ℝ) ^ ε := h2
        _ < H := hH_big
    have h4 : (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) < (ε / 8) * H / Real.log (R : ℝ) := by
      rw [lt_div_iff₀ hlogR_pos]
      have hmul := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < ε / 8 by positivity)
      have hsimp : (ε / 8) * ((2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * ((8 / ε) * Real.log (R : ℝ))) =
          (2 * (M_fejer : ℝ) * (U_cnt : ℝ)) * Real.log (R : ℝ) := by field_simp [hε_pos.ne']
      linarith only [hmul, hsimp]
    have h5 : ((2 * M_fejer * U_cnt : ℕ) : ℝ) < (e₀ : ℝ) := by push_cast; exact lt_of_lt_of_le h4 he0_big
    exact_mod_cast h5
  have hN_big_fejer :
      64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ) <
      (H_fib.card : ℝ) * (X : ℝ) := by
    have hH_le_U : H_fib.card ≤ U_cnt := by
      have hsub : H_fib ⊆ Finset.Icc 1 U_cnt := fun h hh => Finset.mem_Icc.mpr (hHfib_sub h hh)
      calc H_fib.card ≤ (Finset.Icc 1 U_cnt).card := Finset.card_le_card hsub
        _ = U_cnt := by rw [Nat.card_Icc]; omega
    have hlogH_le : Real.log (H_fib.card : ℝ) ≤ Real.log (R : ℝ) := by
      have hle_R : (H_fib.card : ℝ) ≤ (R : ℝ) := by
        calc (H_fib.card : ℝ) ≤ (U_cnt : ℝ) := by exact_mod_cast hH_le_U
          _ ≤ (R : ℝ) ^ (ε / 3) := hU_le_R3
          _ ≤ (R : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_le])
          _ = (R : ℝ) := Real.rpow_one _
      exact Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hHfib_ne) hle_R
    have hlogX_le : Real.log (X : ℝ) ≤ Real.log (R : ℝ) := by
      have hX_le_R : (X : ℝ) ≤ (R : ℝ) := by
        have hX_le_D : (X : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast Nat.div_le_self D_tot K
        have hD_le_2m : (D_tot : ℝ) ≤ 2 * (m : ℝ) := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith only [hDtot_le, hη_le, hm_nn]
        have h16_le : 16 / ε ≤ Real.log (R : ℝ) := by
          have h16 : 16 / ε ≤ 1000 / ε := div_le_div_of_nonneg_right (by norm_num) hε_pos.le
          linarith only [hlogR_ge_1000, h16]
        have h2m_le : 2 * (m : ℝ) ≤ H := by
          calc 2 * (m : ℝ) ≤ 2 * ((8 / ε) * (H / Real.log (R : ℝ))) := mul_le_mul_of_nonneg_left hm_le_raw (by norm_num)
            _ = ((16 / ε) / Real.log (R : ℝ)) * H := by ring
            _ ≤ 1 * H := mul_le_mul_of_nonneg_right ((div_le_one hlogR_pos).mpr h16_le) hH_pos.le
            _ = H := one_mul _
        linarith only [hX_le_D, hD_le_2m, h2m_le, hR_H_le]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) hX_le_R
    have h2logH : 2 + Real.log (H_fib.card : ℝ) ≤ 3 * Real.log (R : ℝ) := by linarith only [hlogH_le, hlogR_ge1]
    have hX_rpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hinner : (X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ)) ≤
        (1 + 12 * C_eX) * Real.log (R : ℝ) * (X : ℝ) := by
      have h1 : 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ)) ≤ 4 * (C_eX * (X : ℝ)) * (3 * Real.log (R : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left he0_le_CeX (by norm_num)) h2logH
          (by have := Real.log_nonneg (show (1 : ℝ) ≤ (H_fib.card : ℝ) by exact_mod_cast Finset.card_pos.mpr hHfib_ne); linarith only [this])
          (by positivity)
      have h2 : (X : ℝ) ≤ Real.log (R : ℝ) * (X : ℝ) := by nlinarith only [hlogR_ge1, hX_rpos]
      linarith only [h1, h2, show 4 * (C_eX * (X : ℝ)) * (3 * Real.log (R : ℝ)) = 12 * C_eX * Real.log (R : ℝ) * (X : ℝ) by ring]
    have hH_ge_R10 : (R : ℝ) ^ (ε / 10) ≤ (H_fib.card : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hHfib_card)
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    calc 64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ)
        ≤ 64 * (M_fejer : ℝ) ^ 2 * ((1 + 12 * C_eX) * Real.log (R : ℝ) * (X : ℝ)) * Real.log (R : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinner (by positivity)) hlogX_le hlogX_nn (by positivity)
      _ = (C_fejer * (Real.log (R : ℝ)) ^ 2) * (X : ℝ) := by dsimp only [C_fejer]; ring
      _ < (R : ℝ) ^ (ε / 10) * (X : ℝ) := mul_lt_mul_of_pos_right hRt8 hX_rpos
      _ ≤ (H_fib.card : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hH_ge_R10 hX_rpos.le
  obtain ⟨q_aux, hqaux_mem, hqaux_hit⟩ :=
    exists_prime_hit_all_buckets hr_ge2 he0_pos hX_ge_1e6 H_fib hHfib_ne hHfib_sub hMU_lt hN_big_fejer
  have hqaux_pr : q_aux.Prime := (Finset.mem_filter.mp hqaux_mem).2
  have hqaux_Icc : X / 16 + 1 ≤ q_aux ∧ q_aux ≤ X := Finset.mem_Icc.mp (Finset.mem_filter.mp hqaux_mem).1
  choose h_sel hh_sel_mem hh_sel_lo hh_sel_hi using hqaux_hit
  -- Step 3: Set `L = D_tot + q_aux + 1` and verify `unimodular_lucas_simplex_zero_free`!
  set L : ℕ := D_tot + q_aux + 1
  have hL_ge2 : 2 ≤ L := by omega
  have hξ_max_le_R2 : (U_cnt : ℝ) / (e₀ : ℝ) ≤ (R : ℝ) ^ (-(ε / 2)) := by
    have h1 : (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 ≤ (2 * (M_fejer : ℝ) + 16 / (ε * δ_min)) * (8 / ε) * Real.log (R : ℝ) := by positivity
      linarith only [hRt7, hpos]
    have hpow : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) = (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    rw [div_le_iff₀ he0_rpos]
    have h2 : (U_cnt : ℝ) ≤ (R : ℝ) ^ (-(ε / 2)) * ((ε / 8) * H / Real.log (R : ℝ)) := by
      rw [show (R : ℝ) ^ (-(ε / 2)) * ((ε / 8) * H / Real.log (R : ℝ)) =
          ((R : ℝ) ^ (-(ε / 2)) * H) / ((8 / ε) * Real.log (R : ℝ)) by field_simp [hε_pos.ne', hlogR_pos.ne'],
          le_div_iff₀ (by positivity)]
      calc (U_cnt : ℝ) * ((8 / ε) * Real.log (R : ℝ))
          ≤ (R : ℝ) ^ (ε / 3) * (R : ℝ) ^ (ε / 6) := mul_le_mul hU_le_R3 h1 (by positivity) (by positivity)
        _ = (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε := by linarith only [hpow]
        _ ≤ (R : ℝ) ^ (-(ε / 2)) * H := mul_le_mul_of_nonneg_left hH_big.le (by positivity)
    exact le_trans h2 (mul_le_mul_of_nonneg_left he0_big (by positivity))
  have hξ_max_le_δhalf : (U_cnt : ℝ) / (e₀ : ℝ) ≤ δ_min / 2 := by
    have h1 : (2 / δ_min) * ((8 / ε) * Real.log (R : ℝ)) ≤ (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 ≤ (2 * (M_fejer : ℝ) + 1) * (8 / ε) * Real.log (R : ℝ) := by positivity
      have h2le : 2 / δ_min ≤ 16 / (ε * δ_min) := by
        rw [div_le_div_iff₀ hδmin_pos (by positivity)]
        have : 2 * ε ≤ 16 := by linarith only [hε_le]
        nlinarith only [this, hδmin_pos]
      have h3 : (2 / δ_min) * ((8 / ε) * Real.log (R : ℝ)) ≤ (16 / (ε * δ_min)) * ((8 / ε) * Real.log (R : ℝ)) :=
        mul_le_mul_of_nonneg_right h2le (by positivity)
      linarith only [hRt7, hpos, h3]
    have hpow : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    rw [div_le_iff₀ he0_rpos]
    have h2 : (U_cnt : ℝ) ≤ (δ_min / 2) * ((ε / 8) * H / Real.log (R : ℝ)) := by
      rw [show (δ_min / 2) * ((ε / 8) * H / Real.log (R : ℝ)) =
          H / ((2 / δ_min) * ((8 / ε) * Real.log (R : ℝ))) by field_simp [hδmin_pos.ne', hε_pos.ne', hlogR_pos.ne'],
          le_div_iff₀ (by positivity)]
      calc (U_cnt : ℝ) * ((2 / δ_min) * ((8 / ε) * Real.log (R : ℝ)))
          ≤ (R : ℝ) ^ (ε / 3) * (R : ℝ) ^ (ε / 6) := mul_le_mul hU_le_R3 h1 (by positivity) (by positivity)
        _ ≤ (R : ℝ) ^ ε := by linarith only [hpow]
        _ ≤ H := hH_big.le
    exact le_trans h2 (mul_le_mul_of_nonneg_left he0_big (by positivity))
  have hpoly_zf :
      let ξ : Fin r → ℝ := fun t => (h_sel t : ℝ) / (e₀ : ℝ)
      ∀ P : MvPolynomial (Fin r) ℚ, P ≠ 0 → P.totalDegree < (m + D₁) + D₁ →
        ∃ j ∈ simplexR r (L - 1),
          Int.fract (∑ t : Fin r, ξ t * (j t : ℝ)) ≤ δ - ξ ⟨0, hr_ge1⟩ ∧
          MvPolynomial.eval (fun t => (j t : ℚ)) P ≠ 0 := by
    intro ξ P hP0 hPdeg
    have hL1 : L - 1 = D_tot + q_aux := by dsimp only [L]; omega
    rw [hL1]
    set δ' : ℝ := δ - ξ ⟨0, hr_ge1⟩
    set Δ : ℝ := 2 / (r : ℝ)
    have hξ0_le : ξ ⟨0, hr_ge1⟩ ≤ δ_min / 2 := by
      have hle : ξ ⟨0, hr_ge1⟩ ≤ (U_cnt : ℝ) / (e₀ : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (hHfib_sub _ (hh_sel_mem ⟨0, hr_ge1⟩)).2) (Nat.cast_nonneg _)
      exact le_trans hle hξ_max_le_δhalf
    have hδ'_ge : δ_min / 2 ≤ δ' := by dsimp only [δ']; linarith only [hδ_ge_min, hξ0_le]
    have hδ'_lt1 : δ' < 1 := by
      have hξ0_pos : 0 < ξ ⟨0, hr_ge1⟩ :=
        div_pos (by exact_mod_cast (hHfib_sub _ (hh_sel_mem ⟨0, hr_ge1⟩)).1) (by exact_mod_cast he0_pos)
      dsimp only [δ']; linarith only [hδ_lt1, hξ0_pos]
    have hdiv_le : (D_tot - 1) / q_aux + 1 ≤ 16 * K := by
      have h16q : X + 1 ≤ 16 * q_aux := by omega
      have hD_lt : D_tot < K * (X + 1) := by
        have h1 := Nat.div_add_mod D_tot K
        have h2 := Nat.mod_lt D_tot (by omega : 0 < K)
        change K * X + D_tot % K = D_tot at h1
        have hmul : K * (X + 1) = K * X + K := by ring
        omega
      have hD_lt_16Kq : D_tot < 16 * K * q_aux := by
        calc D_tot < K * (X + 1) := hD_lt
          _ ≤ K * (16 * q_aux) := Nat.mul_le_mul_left K h16q
          _ = 16 * K * q_aux := by ring
      have hq_div_lt : (D_tot - 1) / q_aux < 16 * K :=
        (Nat.div_lt_iff_lt_mul hqaux_pr.pos).mpr (by
          calc D_tot - 1 < D_tot := by omega
            _ < 16 * K * q_aux := hD_lt_16Kq)
      omega
    have hMΔ_le : ((((D_tot - 1) / q_aux + 1 : ℕ) : ℝ)) * Δ ≤ δ' := by
      have hr_ge_ceil : 64 * (K : ℝ) / δ_min ≤ (r : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 2 ⌈64 * (K : ℝ) / δ_min⌉₊))
      have h1 : (16 * (K : ℝ)) * (2 / (r : ℝ)) ≤ δ_min / 2 := by
        rw [show (16 * (K : ℝ)) * (2 / (r : ℝ)) = 32 * (K : ℝ) / (r : ℝ) by ring, div_le_iff₀ hr_rpos]
        have h2 := (div_le_iff₀ hδmin_pos).mp hr_ge_ceil
        linarith only [h2]
      have hdiv_r : ((((D_tot - 1) / q_aux + 1 : ℕ) : ℝ)) ≤ 16 * (K : ℝ) := by exact_mod_cast hdiv_le
      calc ((((D_tot - 1) / q_aux + 1 : ℕ) : ℝ)) * Δ
          ≤ (16 * (K : ℝ)) * (2 / (r : ℝ)) := mul_le_mul_of_nonneg_right hdiv_r (by positivity)
        _ ≤ δ_min / 2 := h1
        _ ≤ δ' := hδ'_ge
    have hqξ_eq : ∀ t : Fin r, (q_aux : ℝ) * ξ t = (q_aux : ℝ) * (h_sel t : ℝ) / (e₀ : ℝ) := fun t => by
      dsimp only [ξ]; ring
    exact unimodular_lucas_simplex_zero_free hr_ge1 (by dsimp only [D_tot, D₀]; omega : 1 ≤ D_tot) hqaux_pr
      ξ δ' Δ hδ'_lt1
      (fun t ht => by
        rw [hqξ_eq, hqξ_eq]
        have h1 := hh_sel_hi t; have h2 := hh_sel_lo ⟨t.1 + 1, ht⟩
        dsimp only at h1 h2; push_cast at h2; linarith only [h1, h2])
      (by
        rw [hqξ_eq]
        have hhi := hh_sel_hi ⟨0, hr_ge1⟩
        simp only [Nat.cast_zero, zero_add] at hhi
        dsimp only [Δ]
        have h12 : 1 / (r : ℝ) ≤ 2 / (r : ℝ) := div_le_div_of_nonneg_right (by norm_num) hr_rpos.le
        linarith only [hhi, h12])
      (fun t ht => by
        rw [hqξ_eq, hqξ_eq]
        have h1 := hh_sel_lo t; have h2 := hh_sel_hi ⟨t.1 + 1, ht⟩
        dsimp only at h1 h2; push_cast at h2; dsimp only [Δ]
        have hdiff : ((t.1 : ℝ) + 1 + 1) / (r : ℝ) - (t.1 : ℝ) / (r : ℝ) = 2 / (r : ℝ) := by ring
        linarith only [h1, h2, hdiff])
      (by
        rw [hqξ_eq]
        have h1 := hh_sel_lo ⟨r - 1, by omega⟩; dsimp only at h1
        have hrsub : (((r - 1 : ℕ) : ℝ)) / (r : ℝ) = 1 - 1 / (r : ℝ) := by
          rw [Nat.cast_sub hr_ge1, Nat.cast_one, sub_div, div_self hr_rpos.ne']
        rw [hrsub] at h1; dsimp only [Δ]
        have : 1 / (r : ℝ) ≤ 2 / (r : ℝ) := div_le_div_of_nonneg_right (by norm_num) hr_rpos.le
        linarith only [h1, this])
      hMΔ_le P hP0 hPdeg
  -- Step 4: Construct `s_α` and `hα_cong` (identical to `MultiDimShearedEngine.lean`!)
  set s_α : ℤ := if x + y = z then -1 else 1
  have hs_α : s_α = 1 ∨ s_α = -1 := by dsimp only [s_α]; split_ifs <;> simp
  have hα_val_eq :
      (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
      (s_α : ℚ) * ((x : ℚ) / (y : ℚ)) := by
    have hprod_split : (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
        ((∏ q ∈ Px, q ^ x.factorization q : ℕ) : ℚ) / ((∏ q ∈ Py, q ^ y.factorization q : ℕ) : ℚ) := by
      have hposS : Finset.univ.filter (fun k : Fin s => q_fn k ∈ Px) = Finset.univ.filter (fun k : Fin s => σ_fn k = 1) := by
        ext k; simp [σ_fn]
      have hnegS : Finset.univ.filter (fun k : Fin s => ¬ q_fn k ∈ Px) = Finset.univ.filter (fun k : Fin s => σ_fn k = -1) := by
        ext k; simp [σ_fn]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => q_fn k ∈ Px)]
      have hp1 : (∏ k ∈ Finset.univ.filter (fun k : Fin s => q_fn k ∈ Px), (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
          ((∏ q ∈ Px, q ^ x.factorization q : ℕ) : ℚ) := by
        have himg : (Finset.univ.filter (fun k : Fin s => q_fn k ∈ Px)).image q_fn = Px := by
          ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact hk
          · intro hq
            have hq_Pxy : q ∈ Pxy := Finset.mem_union_left Py hq
            rw [← hq_surj] at hq_Pxy
            rcases Finset.mem_image.mp hq_Pxy with ⟨k, _, rfl⟩
            exact ⟨k, hq, rfl⟩
        conv_rhs => rw [← himg]
        rw [Finset.prod_image (fun a _ b _ h => hq_inj h), Nat.cast_prod]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hpx : q_fn k ∈ Px := (Finset.mem_filter.mp hk).2
        have hσ1 : σ_fn k = 1 := by dsimp only [σ_fn]; simp [hpx]
        have hqy : y.factorization (q_fn k) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpx).1) hd)
        have heq : e_fn k = x.factorization (q_fn k) := by
          dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]
        rw [hσ1, one_mul, zpow_natCast, heq]; push_cast; rfl
      have hp2 : (∏ k ∈ Finset.univ.filter (fun k : Fin s => ¬ q_fn k ∈ Px), (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
          (((∏ q ∈ Py, q ^ y.factorization q : ℕ) : ℚ))⁻¹ := by
        have himg : (Finset.univ.filter (fun k : Fin s => ¬ q_fn k ∈ Px)).image q_fn = Py := by
          ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact (Finset.mem_union.mp (hq_mem k)).resolve_left hk
          · intro hq
            have hq_Pxy : q ∈ Pxy := Finset.mem_union_right Px hq
            rw [← hq_surj] at hq_Pxy
            rcases Finset.mem_image.mp hq_Pxy with ⟨k, _, rfl⟩
            exact ⟨k, Finset.disjoint_right.mp hdisj_Pxy hq, rfl⟩
        conv_rhs => rw [← himg]
        rw [Finset.prod_image (fun a _ b _ h => hq_inj h), Nat.cast_prod, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hnpx : q_fn k ∉ Px := (Finset.mem_filter.mp hk).2
        have hpy : q_fn k ∈ Py := (Finset.mem_union.mp (hq_mem k)).resolve_left hnpx
        have hσm : σ_fn k = -1 := by dsimp only [σ_fn]; simp [hnpx]
        have hqx : x.factorization (q_fn k) = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (hq_prime k).not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpy).1))
        have heq : e_fn k = y.factorization (q_fn k) := by
          dsimp only [e_fn]; rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]
        rw [hσm, neg_one_mul, _root_.zpow_neg, zpow_natCast, heq]; push_cast; rfl
      rw [hp1, hp2, div_eq_mul_inv]
    rw [hprod_split]
    have hx_q : (x : ℚ) = (a₀ : ℚ) * ((∏ q ∈ Px, q ^ x.factorization q : ℕ) : ℚ) := by exact_mod_cast hx_fact.symm
    have hy_q : (y : ℚ) = (b₀ : ℚ) * ((∏ q ∈ Py, q ^ y.factorization q : ℕ) : ℚ) := by exact_mod_cast hy_fact.symm
    rw [hx_q, hy_q]; ring
  have hα_cong : QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) - 1) := by
    rw [hα_val_eq]
    have hpm_dvd_z : p ^ m ∣ z := Nat.ordProj_dvd z p
    rcases hpm_dvd_z with ⟨z_q, hz_q⟩
    have hy_ne0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases hrel with hxy_z | hyz_x
    · have hs_eq : s_α = -1 := by dsimp only [s_α]; simp [hxy_z]
      refine ⟨-(z_q : ℤ), y, hp_ndvd_y, by omega, ?_⟩
      rw [hs_eq]; push_cast
      have hnum : -(x : ℚ) - (y : ℚ) = -(z : ℚ) := by exact_mod_cast (by omega : -(x : ℤ) - (y : ℤ) = -(z : ℤ))
      have hz_cast : (z : ℚ) = (p : ℚ) ^ m * (z_q : ℚ) := by exact_mod_cast hz_q
      field_simp [hy_ne0]; linarith only [hnum, hz_cast]
    · have hne : ¬ (x + y = z) := by omega
      have hs_eq : s_α = 1 := by dsimp only [s_α]; simp [hne]
      refine ⟨(z_q : ℤ), y, hp_ndvd_y, by omega, ?_⟩
      rw [hs_eq]; push_cast
      have hnum : (x : ℚ) - (y : ℚ) = (z : ℚ) := by exact_mod_cast (by omega : (x : ℤ) - (y : ℤ) = (z : ℤ))
      have hz_cast : (z : ℚ) = (p : ℚ) ^ m * (z_q : ℚ) := by exact_mod_cast hz_q
      field_simp [hy_ne0]; linarith only [hnum, hz_cast]
  -- Step 5: Invoke `sheared_r_dim_contradiction_given_tuple` and verify `hcontra`!
  refine sheared_r_dim_contradiction_given_tuple hr_ge1 hs_pos hp hq_prime hq_ne_p hσ_fn he_pos
    ha0_pos hb0_pos hp_ndvd_a0 hp_ndvd_b0 hs_α hm_pos hD1_pos hL_ge2 hB_pos hQ_ge2
    hd0_lo hd0_hi (fun t => hd_Icc_fib (h_sel t) (hh_sel_mem t))
    (fun t => (hHfib_sub (h_sel t) (hh_sel_mem t)).1)
    (fun t => (hHfib_sub (h_sel t) (hh_sel_mem t)).2)
    (fun t k => hbuck_fib (h_sel t) (hh_sel_mem t) k)
    (fun t => hβ_fib (h_sel t) (hh_sel_mem t))
    hδ_pos hδ_lt1 hpoly_zf hα_cong ?_
  -- Verify `hcontra`!
  dsimp only
  set K₀ : ℕ := (simplexR r D₀).card
  set K₁ : ℕ := (simplexR r D₁).card
  set N : ℕ := K₀ + K₁
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast card_simplexR_pos (r := r) hD1_pos
  have hL_le_sharp : (L : ℝ) ≤ (1 + ε / 10) * (m : ℝ) := by
    have hq_le_DK : (q_aux : ℝ) ≤ (D_tot : ℝ) / (K : ℝ) := by
      have h1 : q_aux ≤ D_tot / K := hqaux_Icc.2
      have h2 : K * q_aux ≤ D_tot := le_trans (Nat.mul_le_mul_left K h1) (Nat.mul_div_le D_tot K)
      rw [le_div_iff₀ (by exact_mod_cast hK_pos : (0 : ℝ) < (K : ℝ))]
      have h3 : (K : ℝ) * (q_aux : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast h2
      linarith only [h3]
    have hq_le_eps : (q_aux : ℝ) ≤ (ε / 20) * (D_tot : ℝ) := by
      calc (q_aux : ℝ) ≤ (D_tot : ℝ) / (K : ℝ) := hq_le_DK
        _ ≤ (D_tot : ℝ) / (20 / ε) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hK_ge_real
        _ = (ε / 20) * (D_tot : ℝ) := by field_simp [hε_pos.ne']
    have h1_le_m : (1 : ℝ) ≤ (ε / 100) * (m : ℝ) := by
      have hm1 : (100 / ε) ≤ (m : ℝ) := by
        have h100 : 100 / ε ≤ 10 ^ 7 * (K : ℝ) * (r : ℝ) / η := by
          rw [div_le_div_iff₀ hε_pos hη_pos]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
          have hKr : (200 : ℝ) ≤ (K : ℝ) * (r : ℝ) := by nlinarith only [hK_ge200, hr1]
          dsimp only [η]; nlinarith only [hKr, hε_pos]
        exact le_trans h100 hm_big
      have h2 := mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ ε / 100 by positivity)
      have h3 : (ε / 100) * (100 / ε) = 1 := by field_simp [hε_pos.ne']
      linarith only [h2, h3]
    have hL_r : (L : ℝ) = (D_tot : ℝ) + (q_aux : ℝ) + 1 := by dsimp only [L]; push_cast; ring
    have hD_prod : (1 + ε / 20) * (1 + η) ≤ 1 + 9 * ε / 100 := by
      dsimp only [η]; nlinarith only [hε_pos, hε_le]
    calc (L : ℝ) = (D_tot : ℝ) + (q_aux : ℝ) + 1 := hL_r
      _ ≤ (1 + ε / 20) * (D_tot : ℝ) + (ε / 100) * (m : ℝ) := by linarith only [hq_le_eps, h1_le_m]
      _ ≤ (1 + ε / 20) * ((1 + η) * (m : ℝ)) + (ε / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hDtot_le (show (0 : ℝ) ≤ 1 + ε / 20 by positivity)]
      _ ≤ (1 + 9 * ε / 100) * (m : ℝ) + (ε / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hD_prod (Nat.cast_nonneg m)]
      _ = (1 + ε / 10) * (m : ℝ) := by ring
  have hL_le_2m : (L : ℝ) ≤ 2 * (m : ℝ) := by
    have : 1 + ε / 10 ≤ 2 := by linarith only [hε_le]
    exact le_trans hL_le_sharp (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg m))
  have hNK1_le : (N : ℝ) / (K₁ : ℝ) ≤ C_NK := by
    have hD0_le : (D₀ : ℝ) ≤ 2 * (m : ℝ) := by
      dsimp only [D₀]; push_cast
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith only [hD1_le, hη_le, hm_nn]
    have hK0_le : (K₀ : ℝ) ≤ (2 * (m : ℝ)) ^ r := by
      have h1 : (K₀ : ℝ) ≤ (D₀ : ℝ) ^ r := by exact_mod_cast card_simplexR_le_pow r D₀
      exact le_trans h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hD0_le r)
    have hK1_ge : ((η / (8 * (r : ℝ))) * (m : ℝ)) ^ r ≤ (K₁ : ℝ) := by
      have h1 := card_simplexR_ge_div_pow (r := r) (D := D₁) hr_ge1
      have hdiv_ge : (η / (8 * (r : ℝ))) * (m : ℝ) ≤ ((D₁ / r : ℕ) : ℝ) := by
        have hnat : D₁ ≤ r * (D₁ / r) + r := by
          have := Nat.div_add_mod D₁ r; have := Nat.mod_lt D₁ (by omega : 0 < r); omega
        have hr1 : (D₁ : ℝ) ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hnat
        have h2 : (D₁ : ℝ) / 2 ≤ (r : ℝ) * ((D₁ / r : ℕ) : ℝ) := by linarith only [hr1, hD1_ge_2r]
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
  rw [show (K₁ : ℝ) * (m : ℝ) * Real.log (p : ℝ) = (K₁ : ℝ) * (γ * H) by
    dsimp only [γ]; field_simp [hH_pos.ne']]
  suffices hdiv_goal :
      ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) + ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 +
      (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
              (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
      δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
      δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
      (L : ℝ) * Real.log (Q : ℝ) < γ * H by
    have hmul := mul_lt_mul_of_pos_left hdiv_goal hK1_pos
    have hlhs_eq : (K₁ : ℝ) * (((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) + ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 +
        (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
                (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
        δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
        δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
        (L : ℝ) * Real.log (Q : ℝ)) =
        (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 +
        (K₁ : ℝ) * ((((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
          δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
                  (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) +
          δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| +
          δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
          (2 * (L : ℝ) / (B_const : ℝ) + 1) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) +
          (L : ℝ) * Real.log (Q : ℝ)) := by field_simp [hK1_pos.ne']; ring
    linarith only [hmul, hlhs_eq]
  -- Main term 1: `δ * max W_pos W_neg ≤ δ * H`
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
  -- Main term 2 + strict positive margin `10 * M_bud * H ≤ (γ - δ) * H - L * log Q`!
  have hmargin : 10 * M_bud * H ≤ (γ - δ) * H - (L : ℝ) * Real.log (Q : ℝ) := by
    have hmp_eq : (m : ℝ) * Real.log (p : ℝ) = γ * H := by dsimp only [γ]; field_simp [hH_pos.ne']
    have hLlogQ_le : (L : ℝ) * Real.log (Q : ℝ) ≤ (1 + ε / 10) * (1 - ε / 2) * (γ * H) := by
      calc (L : ℝ) * Real.log (Q : ℝ)
          ≤ ((1 + ε / 10) * (m : ℝ)) * ((1 - ε / 2) * Real.log (p : ℝ)) :=
            mul_le_mul hL_le_sharp hlogQ_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))) (by positivity)
        _ = (1 + ε / 10) * (1 - ε / 2) * ((m : ℝ) * Real.log (p : ℝ)) := by ring
        _ = (1 + ε / 10) * (1 - ε / 2) * (γ * H) := by rw [hmp_eq]
    have hcoeff : 10 * M_bud ≤ (1 - ε / 10 - (1 + ε / 10) * (1 - ε / 2)) * γ := by
      have h1 : 3 * ε / 10 ≤ 1 - ε / 10 - (1 + ε / 10) * (1 - ε / 2) := by nlinarith only [hε_pos]
      have hγ_ge' : ε ^ 2 / 1000 ≤ γ := hγ_ge
      dsimp only [M_bud]; nlinarith only [h1, hγ_ge', hε_pos]
    have h1 := mul_le_mul_of_nonneg_right hcoeff hH_pos.le
    dsimp only [δ]
    nlinarith only [h1, hLlogQ_le, hH_pos, hγ_pos]
  -- Error budget 1: `(N / K₁) * log N ≤ M_bud * H`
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
            have h1' := mul_le_mul_of_nonneg_left hlogR_ge_1000 (show (0 : ℝ) ≤ ε / 8 by positivity)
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
      _ ≤ M_bud * (R : ℝ) ^ ε := (div_le_iff₀ hMbud_pos).mp hRt3 |>.trans (by ring_nf; rfl)
      _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le
  -- Error budget 2: `(N / K₁) * L * log 2 ≤ M_bud * H`
  have herr2 : ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 ≤ M_bud * H := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogR_ge : C_NK * 16 / (ε * M_bud) ≤ Real.log (R : ℝ) := le_trans (le_max_right _ _) hR_log_big
    calc ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2
        ≤ C_NK * (2 * ((8 / ε) * (H / Real.log (R : ℝ)))) * 1 := by
          refine mul_le_mul ?_ hlog2_le1 (Real.log_nonneg (by norm_num)) (by positivity)
          exact mul_le_mul hNK1_le (le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num)))
            (Nat.cast_nonneg L) (by linarith only [hCNK_ge1])
      _ = (C_NK * 16 / (ε * Real.log (R : ℝ))) * H := by ring
      _ ≤ M_bud * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
          rw [div_le_iff₀ (mul_pos hε_pos hlogR_pos)]
          have h1 := (div_le_iff₀ (mul_pos hε_pos hMbud_pos)).mp hlogR_ge
          linarith only [h1]
  -- Error budget 3: `((U_cnt / e₀) * L + 1 + δ) * log(a₀ b₀) ≤ M_bud * H`
  have herr3 : (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ M_bud * H := by
    have hlog_a0b0_nn : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by nlinarith only [ha0_pos, hb0_pos] : 1 ≤ a₀ * b₀))
    have hL_H : (L : ℝ) ≤ (16 / ε) * H := by
      calc (L : ℝ) ≤ 2 * ((8 / ε) * (H / Real.log (R : ℝ))) :=
            le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num))
        _ = (16 / ε) * (H / Real.log (R : ℝ)) := by ring
        _ ≤ (16 / ε) * H := mul_le_mul_of_nonneg_left (div_le_self hH_pos.le hlogR_ge1) (by positivity)
    have hξL_le : ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) ≤ (16 / ε) * (R : ℝ) ^ (-(ε / 2)) * H := by
      calc ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ)
          ≤ (R : ℝ) ^ (-(ε / 2)) * ((16 / ε) * H) := mul_le_mul hξ_max_le_R2 hL_H (Nat.cast_nonneg L) (by positivity)
        _ = (16 / ε) * (R : ℝ) ^ (-(ε / 2)) * H := by ring
    have h1_le_H : 1 + δ ≤ 3 * (R : ℝ) ^ (-(ε / 2)) * H := by
      have hpow : (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε = (R : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      have hge1 : 1 ≤ (R : ℝ) ^ (ε / 2) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
      have hle : 1 ≤ (R : ℝ) ^ (-(ε / 2)) * H := by
        calc (1 : ℝ) ≤ (R : ℝ) ^ (ε / 2) := hge1
          _ = (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ ε := hpow.symm
          _ ≤ (R : ℝ) ^ (-(ε / 2)) * H := mul_le_mul_of_nonneg_left hH_big.le (by positivity)
      linarith only [hle, hδ_lt1]
    have hpow_comb : (R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ (ε / 4) = ((R : ℝ) ^ (ε / 4))⁻¹ := by
      rw [← Real.rpow_add hR_pos, ← Real.rpow_neg hR_pos.le]; congr 1; ring
    calc (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
        = (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + (1 + δ)) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
      _ ≤ ((16 / ε + 3) * (R : ℝ) ^ (-(ε / 2)) * H) * (K_s * (R : ℝ) ^ (ε / 4)) :=
          mul_le_mul (by linarith only [hξL_le, h1_le_H]) hlog_a0b0_le hlog_a0b0_nn (by positivity)
      _ = ((16 / ε + 3) * K_s * ((R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ (ε / 4))) * H := by ring
      _ = ((16 / ε + 3) * K_s / (R : ℝ) ^ (ε / 4)) * H := by
          rw [hpow_comb, div_eq_mul_inv ((16 / ε + 3) * K_s)]
      _ ≤ M_bud * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
          have h1 := (div_le_iff₀ hMbud_pos).mp hRt2
          linarith only [h1]
  -- Error budget 4: `δ * |log α_r| ≤ M_bud * H`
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
    have hpow_le : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    calc δ * |Real.log (x : ℝ) - Real.log (y : ℝ)|
        ≤ 1 * (K_hb * (R : ℝ) ^ (ε / 16)) := mul_le_mul hδ_lt1.le habs_le (abs_nonneg _) (by norm_num)
      _ = K_hb * (R : ℝ) ^ (ε / 16) := one_mul _
      _ ≤ (M_bud * (R : ℝ) ^ (ε / 12)) * (R : ℝ) ^ (ε / 16) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : M_bud * ((2 * K_hb + K_s) * (10 / M_bud)) ≤ M_bud * (R : ℝ) ^ (ε / 12) :=
            mul_le_mul_of_nonneg_left hRt1 hMbud_pos.le
          have hsimp : M_bud * ((2 * K_hb + K_s) * (10 / M_bud)) = 10 * (2 * K_hb + K_s) := by field_simp [hMbud_pos.ne']
          linarith only [h1, hsimp, hK_hb, hK_s]
      _ = M_bud * ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16)) := by ring
      _ ≤ M_bud * (R : ℝ) ^ ε := mul_le_mul_of_nonneg_left hpow_le hMbud_pos.le
      _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le
  -- Error budget 5: `(2 * L / B_const + 1) * W_all ≤ 2 * M_bud * H`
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
    have hB_big : 32 / (ε * M_bud) ≤ (B_const : ℝ) := by
      have h1 : 64 / (ε * M_bud) ≤ (B_const : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 1 (⌈64 / (ε * M_bud)⌉₊ + 1)))
      have h32 : 32 / (ε * M_bud) ≤ 64 / (ε * M_bud) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [h1, h32]
    have hterm1 : (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ M_bud * H := by
      calc (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ))
          ≤ (2 * (2 * ((8 / ε) * (H / Real.log (R : ℝ)))) / (B_const : ℝ)) * Real.log (R : ℝ) := by
            refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num))) (by norm_num)) (by positivity))
              hWall_le hWall_nn (by positivity)
        _ = (32 / (ε * (B_const : ℝ))) * H := by
            field_simp [hlogR_pos.ne', hε_pos.ne', (show (0 : ℝ) < (B_const : ℝ) by exact_mod_cast hB_pos).ne']; ring
        _ ≤ M_bud * H := by
            refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
            have hB_rpos : (0 : ℝ) < (B_const : ℝ) := by exact_mod_cast hB_pos
            rw [div_le_iff₀ (mul_pos hε_pos hB_rpos)]
            have h1 := (div_le_iff₀ (mul_pos hε_pos hMbud_pos)).mp hB_big
            linarith only [h1]
    have hterm2 : Real.log (R : ℝ) ≤ M_bud * H := by
      have h1 : (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * (R : ℝ) ^ ε := by
        have h1' := (div_le_iff₀ hMbud_pos).mp hRt3; linarith only [h1']
      have h2 : Real.log (R : ℝ) ≤ (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) := by
        have : 1 ≤ 2 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1, hr_rpos]
        nlinarith only [this, hlogR_pos]
      exact le_trans (le_trans h2 h1) (mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le)
    linarith only [hterm1, hterm2, hWall_le]
  have hδW_le : δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
      (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ δ * H :=
    mul_le_mul_of_nonneg_left hmaxW_le hδ_pos.le
  nlinarith only [hδW_le, hmargin, herr1, herr2, herr3, herr4, herr5, hMbud_pos, hH_pos]

/-- **주 정리 60.1 (`unconditional_global_subexponential_abc` — 무조건적 전역 부다항식 `abc` 정리!!)**:
임의의 $\varepsilon > 0$에 대해 상수 $C_\varepsilon > 0$가 존재하여, 모든 서로소 자연수 $a + b = c$에서
$$\log c \le C_\varepsilon \cdot \operatorname{rad}(a b c)^{\varepsilon}$$
가 성립한다! (Stewart–Yu 2001의 $1/3$ 장벽, 모듈 58의 $1/4$ 장벽, 그리고 Wall 1의 모든 양수 지수 장벽을 완전히 돌파!) -/
theorem unconditional_global_subexponential_abc :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤ C * ((rad (a * b * c) : ℝ) ^ ε) := by
  intro ε₀ hε₀
  set ε : ℝ := min ε₀ (1 / 10)
  have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
  have hε_le : ε ≤ 1 / 10 := min_le_right _ _
  have hε_le_0 : ε ≤ ε₀ := min_le_left _ _
  set γ_min : ℝ := ε ^ 2 / 1000
  set δ_min : ℝ := (ε / 10) * γ_min
  set K : ℕ := ⌈20 / ε⌉₊
  set η : ℝ := ε / 40
  set M_bud : ℝ := ε ^ 3 / 100000
  set r : ℕ := max 2 ⌈64 * (K : ℝ) / δ_min⌉₊
  set M_fejer : ℕ := 32 * r ^ 2
  set B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 32 * (K : ℝ) / (ε * γ_min)
  set C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
  set C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
  have hγmin_pos : 0 < γ_min := by positivity
  have hδmin_pos : 0 < δ_min := by positivity
  have hη_pos : 0 < η := by positivity
  have hMbud_pos : 0 < M_bud := by positivity
  have hK_pos : 0 < (K : ℝ) := lt_of_lt_of_le (by positivity : (0 : ℝ) < 20 / ε) (Nat.le_ceil _)
  have hr_rpos : 0 < (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hMfejer_pos : 0 < (M_fejer : ℝ) := by dsimp only [M_fejer]; positivity
  have hCfejer_pos : 0 < C_fejer := by dsimp only [C_fejer, C_eX]; positivity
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
  set A_log : ℝ := max (1000 / ε) (C_NK * 16 / (ε * M_bud))
  set A1 : ℝ := max ((2 * K_hb + K_s) * (10 / M_bud)) ((2 * K_hb + K_s) * (100 / ε))
  set A2 : ℝ := (16 / ε + 3) * K_s / M_bud
  obtain ⟨T3, _, hT3⟩ := exists_thresh_log_rpow_le_subexp ((2 * C_NK * ((r : ℝ) + 2) + 2) / M_bud) ε (by positivity) hε_pos
  obtain ⟨T4, _, hT4⟩ := exists_thresh_log_rpow_le_subexp (10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ_min)) ε (by positivity) hε_pos
  obtain ⟨T7, _, hT7⟩ := exists_thresh_log_rpow_le_subexp ((2 * (M_fejer : ℝ) + 16 / (ε * δ_min) + 1) * (8 / ε)) (ε / 6) (by positivity) (by positivity)
  obtain ⟨T8, _, hT8⟩ := exists_thresh_log_rpow_le_subexp (Real.sqrt (2 * C_fejer)) (ε / 20) (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  set R0_real : ℝ :=
    max (max (max (K0 ^ 2 + 1) (Real.exp A_log)) (max (A1 ^ (12 / ε)) (A2 ^ (4 / ε))))
        (max (max ((8 : ℝ) ^ (16 / ε ^ 2)) (C_pig ^ (15 / ε))) (max (max T3 T4) (max T7 T8)))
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
  suffices hmain : Real.log (c_nat : ℝ) ≤ C_tot * (R : ℝ) ^ ε by
    have hmono : (R : ℝ) ^ ε ≤ (R : ℝ) ^ ε₀ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) hε_le_0
    exact le_trans hmain (mul_le_mul_of_nonneg_left hmono (by linarith only [hC_ge1]))
  by_cases hR_small : R ≤ R0
  · have h1 := hK0 a b c_nat ha hb hcop habc
    have h13_eq : (1 : ℝ) / 3 + 1 / 6 = 1 / 2 := by norm_num
    rw [h13_eq] at h1
    have hRle2 : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R0 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow hR_pos.le (by exact_mod_cast hR_small) (by norm_num)
    have hRpow1 : (1 : ℝ) ≤ (R : ℝ) ^ ε := Real.one_le_rpow (by linarith only [hR_r]) hε_pos.le
    calc Real.log (c_nat : ℝ) ≤ K0 * (R : ℝ) ^ ((1 : ℝ) / 2) := h1
      _ ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hRle2 hK0_pos.le
      _ = C_small * 1 := by dsimp only [C_small]; ring
      _ ≤ C_tot * (R : ℝ) ^ ε := mul_le_mul (le_max_left _ _) hRpow1 (by norm_num) (by linarith only [hC_ge1])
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
  have hR_Rt1_hb : (2 * K_hb + K_s) * (100 / ε) ≤ (R : ℝ) ^ (ε / 12) := le_trans (le_max_right _ _) hR_A1
  have hR_Rt2 : A2 ≤ (R : ℝ) ^ (ε / 4) := by
    have h1 : A2 ^ (4 / ε) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hR_gt_real.le
    have hA2_pos : 0 < A2 := by dsimp only [A2]; positivity
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hA2_pos.le _) h1 (show (0 : ℝ) ≤ ε / 4 by positivity)
    rw [← Real.rpow_mul hA2_pos.le, show (4 / ε) * (ε / 4) = 1 by field_simp [hε_pos.ne'], Real.rpow_one] at h2
    exact h2
  have hR_Rt5 : (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) := by
    have h1 : (8 : ℝ) ^ (16 / ε ^ 2) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hR_gt_real.le
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ ε ^ 2 / 16 by positivity)
    rw [← Real.rpow_mul (by norm_num), show (16 / ε ^ 2) * (ε ^ 2 / 16) = 1 by field_simp [hε_pos.ne'], Real.rpow_one] at h2
    exact h2
  have hR_Rt6 : C_pig ≤ (R : ℝ) ^ (ε / 15) := by
    have h1 : C_pig ^ (15 / ε) ≤ (R : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hR_gt_real.le
    have hCp_pos : 0 < C_pig := by dsimp only [C_pig]; positivity
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hCp_pos.le _) h1 (show (0 : ℝ) ≤ ε / 15 by positivity)
    rw [← Real.rpow_mul hCp_pos.le, show (15 / ε) * (ε / 15) = 1 by field_simp [hε_pos.ne'], Real.rpow_one] at h2
    exact h2
  have hR_Rt3 : (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε := by
    have h1 := hT3 (R : ℝ) (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hR_gt_real.le)
    rwa [div_mul_eq_mul_div] at h1
  have hR_Rt4 : (10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ_min)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε :=
    hT4 (R : ℝ) (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hR_gt_real.le)
  have hR_Rt7 : (2 * (M_fejer : ℝ) + 16 / (ε * δ_min) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) :=
    hT7 (R : ℝ) (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hR_gt_real.le)
  have hR_Rt8 : C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) := by
    have h1 := hT8 (R : ℝ) (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hR_gt_real.le)
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((R : ℝ) ^ (ε / 20)) 2,
        ← Real.rpow_mul hR_pos.le, show (ε / 20) * ((2 : ℕ) : ℝ) = ε / 10 by push_cast; ring] at hsq
    have hpos : 0 < C_fejer * (Real.log (R : ℝ)) ^ 2 := by positivity
    linarith only [hsq, hpos]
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
    have hr' : (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
    exact le_trans hhb_bd (mul_le_mul hC hr' (by positivity) (by linarith only [hC_ge1]))
  by_contra hnot; push Not at hnot
  set H : ℝ := Real.log (c_nat : ℝ)
  have hH_big : (R : ℝ) ^ ε < H :=
    lt_of_le_of_lt (by have h1 := mul_le_mul_of_nonneg_right hC_ge1 (Real.rpow_nonneg hR_pos.le ε); linarith only [h1]) hnot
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
  set P_dom : Finset ℕ := P_big.filter (fun q => γ_min ≤ γ_fn q)
  have hcop_ac : a.Coprime c_nat := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c_nat := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hPbig_card_le : (P_big.card : ℝ) ≤ 8 / ε := by
    have hprod : ∏ q ∈ P_big, q ≤ R :=
      Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
    have h1 := card_large_primes_le_subexp hR_r (by positivity : (0 : ℝ) < ε / 8) hprod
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
        have hadd : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ ε := by
          rw [← Real.rpow_add hR_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
        calc 2 * K_hb * (R : ℝ) ^ (ε / 16) + K_s * (R : ℝ) ^ (ε / 4)
            ≤ (2 * K_hb + K_s) * (R : ℝ) ^ (ε / 4) := by nlinarith only [h1, hKhb1]
          _ ≤ ((ε / 100) * (R : ℝ) ^ (ε / 12)) * (R : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (ε / 100) * ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4)) := by ring
          _ ≤ (ε / 100) * (R : ℝ) ^ ε := mul_le_mul_of_nonneg_left hadd (by positivity)
          _ ≤ (ε / 100) * H := mul_le_mul_of_nonneg_left hH_big.le (by positivity)
      linarith only [hlog_abc, hsum_all, hgap_a', hgap_b', hsmooth, herr]
    have hdiv : ∑ q ∈ P_big, γ_fn q = (∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H := by
      dsimp only [γ_fn]; rw [Finset.sum_div]
    rw [hdiv, le_div_iff₀ hH_pos]; exact hsum_Pbig_H
  have hsum_Pdom_ge : 3 - ε / 50 ≤ ∑ q ∈ P_dom, γ_fn q := by
    have hsplit : ∑ q ∈ P_big, γ_fn q =
        (∑ q ∈ P_dom, γ_fn q) + (∑ q ∈ P_big.filter (fun q => ¬ γ_min ≤ γ_fn q), γ_fn q) :=
      (Finset.sum_filter_add_sum_filter_not P_big (fun q => γ_min ≤ γ_fn q) γ_fn).symm
    have htail : ∑ q ∈ P_big.filter (fun q => ¬ γ_min ≤ γ_fn q), γ_fn q ≤ ε / 100 := by
      calc _ ≤ ∑ _q ∈ P_big.filter (fun q => ¬ γ_min ≤ γ_fn q), γ_min :=
            Finset.sum_le_sum fun q hq => le_of_lt (not_le.mp (Finset.mem_filter.mp hq).2)
        _ = ((P_big.filter (fun q => ¬ γ_min ≤ γ_fn q)).card : ℝ) * γ_min := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P_big.card : ℝ) * γ_min :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hγmin_pos.le
        _ ≤ (8 / ε) * (ε ^ 2 / 1000) := mul_le_mul_of_nonneg_right hPbig_card_le hγmin_pos.le
        _ = 8 * ε / 1000 := by field_simp [hε_pos.ne']
        _ ≤ ε / 100 := by linarith only [hε_pos]
    linarith only [hsum_Pbig_ge, hsplit, htail]
  -- Every `q ∈ P_dom` has `γ_fn q ≤ 1`, so `3 ≤ P_dom.card`, hence `p := P_dom.min'` satisfies `p ^ 3 ≤ R`!
  have hγ_le1_all : ∀ q ∈ P_dom, γ_fn q ≤ 1 := fun q hq => by
    have hq_pf : q ∈ (a * b * c_nat).primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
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
  have hPdom_card_ge3 : 3 ≤ P_dom.card := by
    have hsum_le : ∑ q ∈ P_dom, γ_fn q ≤ (P_dom.card : ℝ) := by
      calc ∑ q ∈ P_dom, γ_fn q ≤ ∑ _q ∈ P_dom, (1 : ℝ) := Finset.sum_le_sum hγ_le1_all
        _ = (P_dom.card : ℝ) := by simp
    have hgt2 : (2 : ℝ) < (P_dom.card : ℝ) := by linarith only [hsum_Pdom_ge, hsum_le, hε_le]
    have hgt2_nat : 2 < P_dom.card := by exact_mod_cast hgt2
    omega
  have hPdom_ne : P_dom.Nonempty := Finset.card_pos.mp (by omega)
  set p : ℕ := P_dom.min' hPdom_ne
  have hp_dom : p ∈ P_dom := Finset.min'_mem P_dom hPdom_ne
  have hp_big_mem : p ∈ P_big := (Finset.mem_filter.mp hp_dom).1
  have hp_pf : p ∈ (a * b * c_nat).primeFactors := (Finset.mem_filter.mp hp_big_mem).1
  have hp_big : (R : ℝ) ^ (ε / 8) < (p : ℝ) := (Finset.mem_filter.mp hp_big_mem).2
  have hp_γ_ge : γ_min ≤ γ_fn p := (Finset.mem_filter.mp hp_dom).2
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hp_cub : (p : ℝ) ^ (3 : ℕ) ≤ (R : ℝ) := by
    have hnat : p ^ 3 ≤ R := by
      have h1 : p ^ 3 ≤ p ^ P_dom.card := Nat.pow_le_pow_right hp_pr.pos hPdom_card_ge3
      have h2 : p ^ P_dom.card ≤ ∏ q ∈ P_dom, q := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun q hq => Finset.min'_le P_dom q hq
      have h3 : ∏ q ∈ P_dom, q ≤ R :=
        Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      exact le_trans (le_trans h1 h2) h3
    exact_mod_cast hnat
  have hlog_a_le : Real.log (a : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat))
  have hlog_b_le : Real.log (b : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat))
  have hthresh :
      max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) ∧
      (2 * K_hb + K_s) * (10 / M_bud) ≤ (R : ℝ) ^ (ε / 12) ∧
      (16 / ε + 3) * K_s / M_bud ≤ (R : ℝ) ^ (ε / 4) ∧
      (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε ∧
      (10 ^ 7 * (K : ℝ) * (r : ℝ) / (η * γ_min)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε ∧
      (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) ∧
      C_pig ≤ (R : ℝ) ^ (ε / 15) ∧
      (2 * (M_fejer : ℝ) + 16 / (ε * δ_min) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) ∧
      C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) ∧
      H ≤ (R : ℝ) :=
    ⟨hR_log_big, hR_Rt1, hR_Rt2, hR_Rt3, hR_Rt4, hR_Rt5, hR_Rt6, hR_Rt7, hR_Rt8, hlogc_le_R⟩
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
      exact kill_at_min_prime_subexp hc1 hb ha hcop_bc.symm hcop_ac.symm hcop.symm
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos hKhb1 hKs1
        le_rfl hlog_b_le hlog_a_le hgap_c' hgap_b' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_a, by omega⟩) hp_big hp_cub
        (by rwa [← hγ_eq]) hH_big hR_r hthresh
    · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_b)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hp_b h)
      have hfact_eq : (a * b * c_nat).factorization p = b.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_fn p = ((b.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * a * b = a * b * c_nat := by ring
      exact kill_at_min_prime_subexp hc1 ha hb hcop_ac.symm hcop_bc.symm hcop
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos hKhb1 hKs1
        le_rfl hlog_a_le hlog_b_le hgap_c' hgap_a' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_b, by omega⟩) hp_big hp_cub
        (by rwa [← hγ_eq]) hH_big hR_r hthresh
  · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hp_c)
    have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hp_c)
    have hfact_eq : (a * b * c_nat).factorization p = c_nat.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
      simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nb]
    have hγ_eq : γ_fn p = ((c_nat.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_fn]; rw [hfact_eq]
    exact kill_at_min_prime_subexp ha hb hc1 hcop hcop_ac hcop_bc
      (Or.inl habc) rfl hε_pos hε_le hH_pos hKhb1 hKs1
      hlog_a_le hlog_b_le le_rfl hgap_a' hgap_b' hsmooth
      (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_c, by omega⟩) hp_big hp_cub
      (by rwa [← hγ_eq]) hH_big hR_r hthresh

/-- **주 정리 60.2 (`unconditional_global_subexponential_frey_szpiro` — 무조건적 전역 부다항식 Frey–Szpiro 정리!!)**:
임의의 $\varepsilon > 0$에 대해 상수 $C_\varepsilon > 0$가 존재하여, 모든 서로소 자연수 $a + b = c$의 Frey 타원곡선에서
$$\log \max(|\Delta(E_{a,b})|, |c_4(E_{a,b})|^3) \le C_\varepsilon \cdot \operatorname{rad}(\Delta(E_{a,b}))^{\varepsilon}$$
가 성립한다! -/
theorem unconditional_global_subexponential_frey_szpiro :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          C * ((rad (freyCurve a b).Δ.natAbs : ℝ) ^ ε) := by
  intro ε hε
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_subexponential_abc ε hε
  refine ⟨6 * C0 + 14, by positivity, ?_⟩
  intro a b c ha hb hcop habc
  have hmain := hC0 a b c ha hb hcop habc
  rw [freyCurve_rad_Δ_eq ha hb hcop habc]
  set R : ℕ := rad (a * b * c)
  have hc1 : 1 ≤ c := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hΔ_le : ((freyCurve a b).Δ.natAbs : ℝ) ≤ 16 * (c : ℝ) ^ (6 : ℕ) := by
    have hΔ_eq : (freyCurve a b).Δ.natAbs = 16 * (a * b * c) ^ 2 := by
      rw [freyCurve_Δ habc]
      rw [show (16 * ((a : ℤ) * (b : ℤ) * (c : ℤ)) ^ 2) = ((16 * (a * b * c) ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [hΔ_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have h1 : (a : ℝ) * (b : ℝ) * (c : ℝ) ≤ (c : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)) (Nat.cast_nonneg c)
      linarith only [this, show (c : ℝ) * (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 3 by ring]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith only [h2, show ((c : ℝ) ^ 3) ^ 2 = (c : ℝ) ^ 6 by ring]
  have hc4_le : (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤ 110592 * (c : ℝ) ^ (6 : ℕ) := by
    have hc4_eq : (freyCurve a b).c₄.natAbs = 16 * (a ^ 2 + a * b + b ^ 2) := by
      rw [freyCurve_c4]
      rw [show (16 * ((a : ℤ) ^ 2 + (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2)) = ((16 * (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    rw [hc4_eq]; push_cast
    have ha_le : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : a ≤ c)
    have hb_le : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : b ≤ c)
    have h1 : (a : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le 2
    have h2 : (b : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le 2
    have h3 : (a : ℝ) * (b : ℝ) ≤ (c : ℝ) ^ 2 := by
      have := mul_le_mul ha_le hb_le (Nat.cast_nonneg b) (Nat.cast_nonneg c)
      linarith only [this, show (c : ℝ) * (c : ℝ) = (c : ℝ) ^ 2 by ring]
    have hbase : 16 * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) ≤ 48 * (c : ℝ) ^ 2 := by linarith only [h1, h2, h3]
    have h4 := pow_le_pow_left₀ (by positivity) hbase 3
    linarith only [h4, show (48 * (c : ℝ) ^ 2) ^ 3 = 110592 * (c : ℝ) ^ 6 by ring]
  have hmax_le : max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) ≤
      110592 * (c : ℝ) ^ (6 : ℕ) := by
    refine max_le ?_ hc4_le
    have hnn : (0 : ℝ) ≤ (c : ℝ) ^ (6 : ℕ) := by positivity
    linarith only [hΔ_le, hnn]
  have hmax_pos : 0 < max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)) := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [freyCurve_Δ habc]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  have hlog_max := Real.log_le_log hmax_pos hmax_le
  rw [Real.log_mul (by norm_num) (pow_pos (by exact_mod_cast (by omega : 0 < c)) 6).ne',
      Real.log_pow, Nat.cast_ofNat] at hlog_max
  have hlog110k : Real.log (110592 : ℝ) ≤ 14 := by
    have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
    have h14 : (110592 : ℝ) ≤ Real.exp 14 := by
      calc (110592 : ℝ) ≤ (2.7 : ℝ) ^ 14 := by norm_num
        _ ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) he27 14
        _ = Real.exp 14 := by rw [← Real.exp_natCast_mul]; norm_num
    have := Real.log_le_log (by norm_num) h14; rwa [Real.log_exp] at this
  have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ ε := Real.one_le_rpow (by linarith only [hR_r]) hε.le
  dsimp only [R] at hR1
  linarith only [hlog_max, hlog110k, hmain, hR1]

end SubexponentialAbc

end AbcResearch


