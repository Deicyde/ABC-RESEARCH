import Mathlib
import AbcResearch.AbcBounds.SubpolynomialAbc

/-!
# 모듈 62: 다중 스케일 계단식 루카스(Multi-Scale Cascading Lucas) 및 날카로운 부다항식 전역 `abc` 정리 (`SharpSubpolynomialAbc`)

모듈 61(`SubpolynomialAbc.lean`)이 1-단계 루카스 차원 $r = O(\varepsilon^{-2})$로 증명한
$$\log c \le \exp\!\left(C \cdot \log R \cdot \sqrt{\frac{\log_3 R}{\log_2 R}}\right)$$
의 **제곱근 장벽을 완전히 깨뜨리고**, 절대 상수 $C > 0$에 대해 모든 서로소 $a + b = c$ ($R = \operatorname{rad}(abc)$)에서
$$\log c \le \exp\!\left(C \cdot \frac{\log R \cdot (\log_3 R)^3}{\log_2 R}\right)
  = R^{C \cdot \frac{(\log\log\log R)^3}{\log\log R}}$$
및 대응하는 날카로운 부다항식 **Frey–Szpiro 정리**를 **완전히 무조건적으로** (`sorry`, `admit`, 커스텀 `axiom` 0개)
형식화·증명한다!

## 핵심 수학적 돌파구 — 다중 스케일 계단식 단모듈러 루카스 (`multiscale_cascading_lucas_zero_free`)
- 1-단계 루카스($L = D + q$)는 차원 하계 $\delta (1 + r / (M+1)) \ge 1$로 인해 필연적으로 $r \ge M / \delta \approx \varepsilon^{-2}$를 강제한다.
- 대신 $k = \lceil \log_2(256 / \varepsilon) \rceil$개의 **이진 기하 스케일** $\rho_i = 2^{-i}$ ($i = 0, \dots, k - 1$)을 도입하고
  총 $r = k \cdot m_{\text{blk}}$개의 변수를 $k$개의 블록(각 크기 $m_{\text{blk}} = 16 M_{\text{tot}}$)으로 분할한다:
  - 블록 $i$의 위상 $\alpha_{i, t} = \{q \xi_{i, t}\}$는 구간 $[0, 2^{-i}]$를 최대 간격 $\Delta_i \le \frac{2^{-(i+1)}}{4 M_{\text{tot}}}$로 덮는다.
  - 블록 $k - 1$부터 $0$까지 역순으로, 각 블록 $i$ 내부의 가중치-1 단모듈러 차분 $d_{i, t}$로 블록 $i$의 최대 $q$-몫 계수 $M_i$를 제거한다
    (위상 손실 $\le M_i \Delta_i \le w / 2$, 나머지 블록 $i' > i$의 $q$-주기성 보존).
  - 이어서 블록 $i$의 $q$-주기성과 단일 이동 $+ q e_{i, t}$(가중치 1!)를 이용해 소멸 호(arc)의 폭을 $w' \ge \Delta_i$에서
    $w' + (\rho_i - \Delta_i) \ge \rho_i = 2^{-i}$로 **기하급수적으로 증폭**한다 (단체 여유는 $k q \to (k-1) q \to \dots \to 0$으로 1씩만 감소!).
  - 결과적으로 $L = D + k q$만으로 총 차원을 $r = O(\varepsilon^{-2})$에서 **$r = O(k^2 / \varepsilon) = O((\log(1/\varepsilon))^2 / \varepsilon)$**로 압축하여,
    $C_{NK} = (16 r / \eta)^r \le (\log R)^{0.1}$ 조건이 $\varepsilon(R) = C \frac{(\log_3 R)^3}{\log_2 R}$에서 성립하게 된다!
-/

namespace AbcResearch

open Nat Finset Matrix
open scoped Classical

section SharpSubpolynomialAbc

/-! ## Section 1: 다중 스케일 계단식 단모듈러 루카스 영점 정리 (`multiscale_cascading_lucas_zero_free`) -/

/-- 블록 `i : Fin k` 내 슬롯 `t : Fin m_blk`의 선형 인덱스 `i * m_blk + t`. -/
private def blkIdx {k m_blk : ℕ} (i : Fin k) (t : Fin m_blk) : Fin (k * m_blk) :=
  ⟨i.val * m_blk + t.val, by
    have h1 : i.val + 1 ≤ k := i.isLt
    have h2 : i.val * m_blk + m_blk = (i.val + 1) * m_blk := by ring
    have h3 : (i.val + 1) * m_blk ≤ k * m_blk := Nat.mul_le_mul_right m_blk h1
    omega⟩

private lemma blkIdx_inj {k m_blk : ℕ} {i₁ i₂ : Fin k} {t₁ t₂ : Fin m_blk}
    (h : blkIdx i₁ t₁ = blkIdx i₂ t₂) : i₁ = i₂ ∧ t₁ = t₂ := by
  have hv : m_blk * i₁.val + t₁.val = m_blk * i₂.val + t₂.val := by
    have h0 : i₁.val * m_blk + t₁.val = i₂.val * m_blk + t₂.val := congrArg Fin.val h
    linarith only [h0, mul_comm i₁.val m_blk, mul_comm i₂.val m_blk]
  have hm_pos : 0 < m_blk := Nat.pos_of_ne_zero (by omega)
  have hdiv := congrArg (· / m_blk) hv
  have hmod := congrArg (· % m_blk) hv
  rw [Nat.mul_add_div hm_pos, Nat.mul_add_div hm_pos,
      Nat.div_eq_of_lt t₁.isLt, Nat.div_eq_of_lt t₂.isLt, add_zero, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at hmod
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

private lemma blkIdx_ne_of_block_ne {k m_blk : ℕ} {i₁ i₂ : Fin k} (hi : i₁ ≠ i₂)
    (t₁ t₂ : Fin m_blk) : blkIdx i₁ t₁ ≠ blkIdx i₂ t₂ :=
  fun h => hi (blkIdx_inj h).1

private lemma blkIdx_ne_of_slot_ne {k m_blk : ℕ} (i : Fin k) {t₁ t₂ : Fin m_blk} (ht : t₁ ≠ t₂) :
    blkIdx i t₁ ≠ blkIdx i t₂ :=
  fun h => ht (blkIdx_inj h).2

/-- 원주 위 호(arc) 포함 조건: `x = m + a₀ + Ψ` (`m : ℤ`, `0 ≤ Ψ ≤ w`). -/
private def InArc (x a₀ w : ℝ) : Prop :=
  ∃ (m : ℤ) (Ψ : ℝ), 0 ≤ Ψ ∧ Ψ ≤ w ∧ x = (m : ℝ) + a₀ + Ψ

private lemma inArc_of_one_le {x a₀ w : ℝ} (hw : 1 ≤ w) : InArc x a₀ w := by
  refine ⟨⌊x - a₀⌋, Int.fract (x - a₀), Int.fract_nonneg _, le_trans (Int.fract_lt_one _).le hw, ?_⟩
  have h := Int.floor_add_fract (x - a₀)
  linarith only [h]

private lemma fract_le_of_inArc_zero {x δ : ℝ} (hδ1 : δ < 1) (h : InArc x 0 δ) :
    Int.fract x ≤ δ := by
  rcases h with ⟨m, Ψ, hΨ0, hΨδ, hx⟩
  have hx' : x = Ψ + (m : ℝ) := by linarith only [hx]
  rw [hx', Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hΨ0, lt_of_le_of_lt hΨδ hδ1⟩]
  exact hΨδ

/-- `r`차원 이항 다항식 `∏ t, C(X_t, k_t)` (`MvPolynomial (Fin r) ℚ`). -/
private noncomputable def binomPolyM (r : ℕ) (k : Fin r → ℕ) : MvPolynomial (Fin r) ℚ :=
  ∏ t : Fin r,
    (MvPolynomial.C ((k t).factorial : ℚ)⁻¹ *
      ∏ i ∈ Finset.range (k t), (MvPolynomial.X t - MvPolynomial.C (i : ℚ)))

private lemma eval_binomPolyM {r : ℕ} (k j : Fin r → ℕ) :
    MvPolynomial.eval (fun t => (j t : ℚ)) (binomPolyM r k) =
      ∏ t : Fin r, ((j t).choose (k t) : ℚ) := by
  dsimp only [binomPolyM]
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
          simp [h0]
    exact hind (k t)
  have hprod : ∏ x ∈ Finset.range (k t),
      MvPolynomial.eval (fun s => (j s : ℚ)) (MvPolynomial.X t - MvPolynomial.C (x : ℚ)) =
      ∏ x ∈ Finset.range (k t), ((j t : ℚ) - (x : ℚ)) :=
    Finset.prod_congr rfl fun x _ => by simp
  rw [hprod, hdesc]
  have hch_q : ((j t).descFactorial (k t) : ℚ) = ((k t).factorial : ℚ) * ((j t).choose (k t) : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (j t) (k t)
  have hfac_ne : ((k t).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hch_q]; field_simp [hfac_ne]

private lemma totalDegree_prod_le_M {r : ℕ} {α : Type*} (s : Finset α)
    (f : α → MvPolynomial (Fin r) ℚ) :
    (∏ a ∈ s, f a).totalDegree ≤ ∑ a ∈ s, (f a).totalDegree := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma totalDegree_binomPolyM_le {r : ℕ} (k : Fin r → ℕ) :
    (binomPolyM r k).totalDegree ≤ ∑ t : Fin r, k t := by
  dsimp only [binomPolyM]
  refine le_trans (totalDegree_prod_le_M Finset.univ _) ?_
  refine Finset.sum_le_sum fun t _ => ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (totalDegree_prod_le_M (Finset.range (k t)) _) ?_
  have h1 : ∀ i ∈ Finset.range (k t),
      ((MvPolynomial.X t : MvPolynomial (Fin r) ℚ) - MvPolynomial.C (i : ℚ)).totalDegree ≤ 1 := fun i _ =>
    le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (MvPolynomial.totalDegree_X t).le (by rw [MvPolynomial.totalDegree_C]; omega))
  simpa using Finset.sum_le_sum h1

private lemma exists_binom_expansion_rat_M {r D : ℕ} (P : MvPolynomial (Fin r) ℚ)
    (hP_ne : P ≠ 0) (hP_deg : P.totalDegree < D) :
    ∃ c : (Fin r → ℕ) → ℚ,
      (∃ k ∈ simplexR r D, c k ≠ 0) ∧
      ∀ j : Fin r → ℕ,
        MvPolynomial.eval (fun t => (j t : ℚ)) P =
          ∑ k ∈ simplexR r D, c k * ∏ t : Fin r, ((j t).choose (k t) : ℚ) := by
  have hli : LinearIndependent ℚ (fun k : {k // k ∈ simplexR r D} => binomPolyM r k.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg; by_contra hne
    have hsupp_ne : (Finset.univ.filter (fun k : {k // k ∈ simplexR r D} => g k ≠ 0)).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne; intro k; by_contra hgk
      have hmem : k ∈ Finset.univ.filter (fun k : {k // k ∈ simplexR r D} => g k ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    obtain ⟨k0, hk0_mem, hk0_min⟩ :=
      Finset.exists_min_image _ (fun k : {k // k ∈ simplexR r D} => ∑ t : Fin r, k.val t) hsupp_ne
    have hgk0 : g k0 ≠ 0 := (Finset.mem_filter.mp hk0_mem).2
    have hev := congrArg (MvPolynomial.eval (fun t => (k0.val t : ℚ))) hg
    rw [map_sum, map_zero] at hev
    have hterm : ∀ k : {k // k ∈ simplexR r D},
        MvPolynomial.eval (fun t => (k0.val t : ℚ)) (g k • binomPolyM r k.val) =
          if k = k0 then g k0 else 0 := fun k => by
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_binomPolyM]
      split_ifs with hk
      · subst hk; simp [Nat.choose_self]
      · by_cases hgk : g k = 0
        · simp [hgk]
        · have hk_ge : ∑ t : Fin r, k0.val t ≤ ∑ t : Fin r, k.val t :=
            hk0_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk⟩)
          have hex_gt : ∃ t : Fin r, k0.val t < k.val t := by
            by_contra hle; push Not at hle
            have heq : k.val = k0.val := by
              funext t; by_contra hne_t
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
  let V : Submodule ℚ (MvPolynomial (Fin r) ℚ) :=
    Submodule.span ℚ (Set.range fun k : {k // k ∈ simplexR r D} =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.val) (1 : ℚ))
  have hmem_V : ∀ Q : MvPolynomial (Fin r) ℚ, Q.totalDegree < D → Q ∈ V := fun Q hQdeg => by
    rw [MvPolynomial.as_sum Q]
    refine Submodule.sum_mem V fun d hd => ?_
    have hd_sum : ∑ t : Fin r, d t < D := by
      have h1 : d.sum (fun _ e => e) ≤ Q.totalDegree := MvPolynomial.le_totalDegree hd
      have h2 : d.sum (fun _ e => e) = ∑ t : Fin r, d t := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      omega
    have hd_mem : (fun t => d t) ∈ simplexR r D := mem_simplexR.mpr hd_sum
    have hd_eq : d = Finsupp.equivFunOnFinite.symm (⟨fun t => d t, hd_mem⟩ : {k // k ∈ simplexR r D}).val :=
      Finsupp.ext fun _ => rfl
    have hmon_eq : MvPolynomial.monomial d (Q.coeff d) =
        Q.coeff d • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (⟨fun t => d t, hd_mem⟩ : {k // k ∈ simplexR r D}).val) (1 : ℚ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, ← hd_eq]
    rw [hmon_eq]
    exact Submodule.smul_mem V _ (Submodule.subset_span ⟨⟨fun t => d t, hd_mem⟩, rfl⟩)
  have hbinom_mem : ∀ k : {k // k ∈ simplexR r D}, binomPolyM r k.val ∈ V := fun k =>
    hmem_V _ (lt_of_le_of_lt (totalDegree_binomPolyM_le k.val) (mem_simplexR.mp k.property))
  have hP_mem : P ∈ V := hmem_V P hP_deg
  have hmon_li : LinearIndependent ℚ (fun k : {k // k ∈ simplexR r D} =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.val) (1 : ℚ)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg k
    have hc := congrArg (fun p : MvPolynomial (Fin r) ℚ => p.coeff (Finsupp.equivFunOnFinite.symm k.val)) hg
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
    have hterm : ∀ k' : {k // k ∈ simplexR r D},
        (g k' • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k'.val) (1 : ℚ)).coeff
          (Finsupp.equivFunOnFinite.symm k.val) = if k' = k then g k else 0 := fun k' => by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one, MvPolynomial.coeff_monomial]
      by_cases hkk : k' = k
      · subst hkk; simp
      · have hne_d : Finsupp.equivFunOnFinite.symm k'.val ≠ Finsupp.equivFunOnFinite.symm k.val := fun h =>
          hkk (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
        simp [hkk, hne_d]
    rw [Finset.sum_congr rfl (fun k' _ => hterm k'), Finset.sum_ite_eq', if_pos (Finset.mem_univ k)] at hc
    exact hc
  let vSub : {k // k ∈ simplexR r D} → V := fun k => ⟨binomPolyM r k.val, hbinom_mem k⟩
  have hvSub_li : LinearIndependent ℚ vSub := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg' : ∑ k : {k // k ∈ simplexR r D}, g k • binomPolyM r k.val = 0 := by
      have h1 := congrArg Subtype.val hg
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using h1
    exact Fintype.linearIndependent_iff.mp hli g hg'
  let monSub : {k // k ∈ simplexR r D} → V := fun k =>
    ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.val) (1 : ℚ), Submodule.subset_span ⟨k, rfl⟩⟩
  have hmonSub_li : LinearIndependent ℚ monSub := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg' : ∑ k : {k // k ∈ simplexR r D},
        g k • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k.val) (1 : ℚ) = 0 := by
      have h1 := congrArg Subtype.val hg
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using h1
    exact Fintype.linearIndependent_iff.mp hmon_li g hg'
  have hmonSub_span : Submodule.span ℚ (Set.range monSub) = ⊤ := by
    rw [eq_top_iff]; intro ⟨x, hx⟩ _
    induction hx using Submodule.span_induction with
    | mem y hy => rcases hy with ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => exact (Submodule.span ℚ (Set.range monSub)).add_mem (ihy trivial) (ihz trivial)
    | smul a y _ ihy => exact (Submodule.span ℚ (Set.range monSub)).smul_mem a (ihy trivial)
  let bMon : Module.Basis {k // k ∈ simplexR r D} ℚ V := Module.Basis.mk hmonSub_li hmonSub_span.ge
  have : Nonempty {k // k ∈ simplexR r D} := ⟨⟨fun _ => 0, mem_simplexR.mpr (by simp; omega)⟩⟩
  have hfinrank : Module.finrank ℚ V = Fintype.card {k // k ∈ simplexR r D} := Module.finrank_eq_card_basis bMon
  let bV : Module.Basis {k // k ∈ simplexR r D} ℚ V :=
    Module.Basis.mk hvSub_li (hvSub_li.span_eq_top_of_card_eq_finrank hfinrank.symm).ge
  let coords := bV.repr ⟨P, hP_mem⟩
  have hP_eq : P = ∑ k : {k // k ∈ simplexR r D}, coords k • binomPolyM r k.val := by
    have h1 := congrArg Subtype.val (bV.sum_repr ⟨P, hP_mem⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, bV, Module.Basis.coe_mk, vSub] using h1.symm
  let c : (Fin r → ℕ) → ℚ := fun k => if hk : k ∈ simplexR r D then coords ⟨k, hk⟩ else 0
  refine ⟨c, ?_, ?_⟩
  · by_contra hzero; push Not at hzero; apply hP_ne; rw [hP_eq]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hc0 : coords k = 0 := by have h := hzero k.val k.property; dsimp only [c] at h; rw [dif_pos k.property] at h; exact h
    rw [hc0, zero_smul]
  · intro j
    rw [hP_eq, map_sum, ← Finset.sum_coe_sort (simplexR r D)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_binomPolyM]
    dsimp only [c]; rw [dif_pos k.property]

private lemma exists_primitive_zmod_of_rat_M {r D q : ℕ} (hq : Nat.Prime q)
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
    have hnum_eq : c k * ((c k).den : ℚ) = ((c k).num : ℚ) := Rat.mul_den_eq_num (c k)
    push_cast
    calc ((c k).num : ℚ) * ((denProd / (c k).den : ℕ) : ℚ)
        = (c k * ((c k).den : ℚ)) * ((denProd / (c k).den : ℕ) : ℚ) := by rw [hnum_eq]
      _ = c k * (((denProd / (c k).den : ℕ) : ℚ) * ((c k).den : ℚ)) := by ring
      _ = (denProd : ℚ) * c k := by rw [hmul_q]; ring
  have ha_ne : ∃ k ∈ simplexR r D, a k ≠ 0 := by
    obtain ⟨k0, hk0, hck0⟩ := hc_ne; refine ⟨k0, hk0, fun h0 => ?_⟩
    have hq0 := ha_eq k0 hk0; rw [h0, Int.cast_zero] at hq0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hden_pos.ne') hck0 hq0.symm
  let nzSet := (simplexR r D).filter (fun k => a k ≠ 0)
  have hnz_ne : nzSet.Nonempty := by obtain ⟨k0, hk0, ha0⟩ := ha_ne; exact ⟨k0, Finset.mem_filter.mpr ⟨hk0, ha0⟩⟩
  obtain ⟨k_min, hkmin_mem, hkmin_le⟩ :=
    Finset.exists_min_image nzSet (fun k => (a k).natAbs.factorization q) hnz_ne
  set vmin : ℕ := (a k_min).natAbs.factorization q
  have hdvd_all : ∀ k ∈ simplexR r D, ((q ^ vmin : ℕ) : ℤ) ∣ a k := fun k hk => by
    by_cases h0 : a k = 0
    · rw [h0]; exact dvd_zero _
    · exact Int.natCast_dvd.mpr ((hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr h0)).mpr
        (hkmin_le k (Finset.mem_filter.mpr ⟨hk, h0⟩)))
  let b : (Fin r → ℕ) → ℤ := fun k => if k ∈ simplexR r D then a k / ((q ^ vmin : ℕ) : ℤ) else 0
  have hb_eq : ∀ k ∈ simplexR r D, (b k : ℚ) = ((denProd : ℚ) / ((q ^ vmin : ℕ) : ℚ)) * c k := fun k hk => by
    dsimp only [b]; rw [if_pos hk]
    have hmul_q : ((a k / ((q ^ vmin : ℕ) : ℤ) : ℤ) : ℚ) * ((q ^ vmin : ℕ) : ℚ) = (a k : ℚ) := by
      exact_mod_cast Int.ediv_mul_cancel (hdvd_all k hk)
    have hq_ne : ((q ^ vmin : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)
    rw [ha_eq k hk] at hmul_q; field_simp [hq_ne]; linarith only [hmul_q]
  have hb_kmin_ne : (b k_min : ZMod q) ≠ 0 := by
    intro h0; rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hkmin_D : k_min ∈ simplexR r D := (Finset.mem_filter.mp hkmin_mem).1
    have hak_ne : a k_min ≠ 0 := (Finset.mem_filter.mp hkmin_mem).2
    rw [show b k_min = a k_min / ((q ^ vmin : ℕ) : ℤ) from if_pos hkmin_D] at h0
    rcases h0 with ⟨m, hm⟩
    have hdvd1 : ((q ^ (vmin + 1) : ℕ) : ℤ) ∣ a k_min := ⟨m, by
      have hmul := Int.ediv_mul_cancel (hdvd_all k_min hkmin_D); rw [hm] at hmul
      calc a k_min = (q : ℤ) * m * ((q ^ vmin : ℕ) : ℤ) := hmul.symm
        _ = ((q ^ (vmin + 1) : ℕ) : ℤ) * m := by push_cast [pow_succ]; ring⟩
    have hle := (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hak_ne)).mp (Int.natCast_dvd.mp hdvd1)
    omega
  refine ⟨b, ⟨k_min, (Finset.mem_filter.mp hkmin_mem).1, hb_kmin_ne⟩,
    fun k hk => by dsimp only [b]; rw [if_neg hk],
    ⟨(denProd : ℚ) / ((q ^ vmin : ℕ) : ℚ),
      div_ne_zero (Nat.cast_ne_zero.mpr hden_pos.ne') (Nat.cast_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)), hb_eq⟩⟩

private lemma choose_add_prime_zmod_M {q : ℕ} (hq : Nat.Prime q) (n k : ℕ) :
    ((n + q).choose k : ZMod q) =
      (n.choose k : ZMod q) + if q ≤ k then (n.choose (k - q) : ZMod q) else 0 := by
  rw [Nat.add_choose_eq, Nat.cast_sum]
  have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      ((n.choose x.1 * q.choose x.2 : ℕ) : ZMod q) =
        if x.2 = 0 then (n.choose k : ZMod q)
        else if x.2 = q then (n.choose (k - q) : ZMod q) else 0 := fun x hx => by
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    push_cast
    by_cases h0 : x.2 = 0
    · rw [if_pos h0, h0, Nat.choose_zero_right, Nat.cast_one, mul_one, show x.1 = k by omega]
    · rw [if_neg h0]
      by_cases hqq : x.2 = q
      · rw [if_pos hqq, hqq, Nat.choose_self, Nat.cast_one, mul_one, show x.1 = k - q by omega]
      · rw [if_neg hqq]
        by_cases hlt : x.2 < q
        · rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hq.dvd_choose_self h0 hlt), mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (show q < x.2 by omega), Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      (if x.2 = 0 then (n.choose k : ZMod q) else if x.2 = q then (n.choose (k - q) : ZMod q) else 0) =
      (if x = (k, 0) then (n.choose k : ZMod q) else 0) +
      (if x = (k - q, q) then (if q ≤ k then (n.choose (k - q) : ZMod q) else 0) else 0) := fun x hx => by
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hq_ne0 : q ≠ 0 := hq.ne_zero
    rcases x with ⟨x1, x2⟩; dsimp only at hsum ⊢
    by_cases h0 : x2 = 0
    · rw [if_pos h0, if_pos (Prod.ext (by omega) h0), if_neg (fun h => hq_ne0 (by have := congrArg Prod.snd h; omega)), add_zero]
    · by_cases hqq : x2 = q
      · have hqk : q ≤ k := by omega
        rw [if_neg h0, if_pos hqq, if_neg (fun h => h0 (congrArg Prod.snd h)), if_pos (Prod.ext (by omega) hqq), if_pos hqk, zero_add]
      · rw [if_neg h0, if_neg hqq, if_neg (fun h => h0 (congrArg Prod.snd h)), if_neg (fun h => hqq (congrArg Prod.snd h)), add_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', if_pos (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega : k + 0 = k))]
  by_cases hqk : q ≤ k
  · rw [Finset.sum_ite_eq', if_pos (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.sub_add_cancel hqk)), if_pos hqk]
  · simp [hqk]

private def evalBinomM (r D q : ℕ) (c : (Fin r → ℕ) → ZMod q) (j : Fin r → ℕ) : ZMod q :=
  ∑ k ∈ simplexR r D, c k * ∏ t : Fin r, ((j t).choose (k t) : ZMod q)

private def δOpM (r q : ℕ) (u : Fin r) (c : (Fin r → ℕ) → ZMod q) : (Fin r → ℕ) → ZMod q :=
  fun k => c (fun i => if i = u then k i + q else k i)

private lemma δOpM_comm (r q : ℕ) (u v : Fin r) (c : (Fin r → ℕ) → ZMod q) :
    δOpM r q u (δOpM r q v c) = δOpM r q v (δOpM r q u c) := by
  funext k; dsimp only [δOpM]; congr 1; funext i; split_ifs <;> omega

private lemma δOpM_iter_eval (r q : ℕ) (u : Fin r) (n : ℕ) (c : (Fin r → ℕ) → ZMod q) (k : Fin r → ℕ) :
    (δOpM r q u)^[n] c k = c (fun i => if i = u then k i + n * q else k i) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', δOpM, ih]; congr 1; funext i
    by_cases hi : i = u
    · subst hi; simp; ring
    · simp [hi]

private lemma evalBinomM_δOpM {r D q : ℕ} (hq : Nat.Prime q)
    (c : (Fin r → ℕ) → ZMod q) (hc_supp : ∀ k, k ∉ simplexR r D → c k = 0)
    (u : Fin r) (j : Fin r → ℕ) :
    evalBinomM r D q (δOpM r q u c) j =
      evalBinomM r D q c (fun i => if i = u then j i + q else j i) - evalBinomM r D q c j := by
  dsimp only [evalBinomM]; rw [← Finset.sum_sub_distrib]
  have hrhs_term : ∀ k ∈ simplexR r D,
      c k * (∏ i : Fin r, (((if i = u then j i + q else j i).choose (k i)) : ZMod q)) -
      c k * (∏ i : Fin r, ((j i).choose (k i) : ZMod q)) =
      if q ≤ k u then c k * (∏ i : Fin r, ((j i).choose (if i = u then k i - q else k i) : ZMod q)) else 0 := fun k _ => by
    have hprod1 : ∏ i : Fin r, (((if i = u then j i + q else j i).choose (k i)) : ZMod q) =
        ((j u + q).choose (k u) : ZMod q) * ∏ i ∈ Finset.univ.erase u, ((j i).choose (k i) : ZMod q) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]; simp only [↓reduceIte]
      congr 1; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    have hprod2 : ∏ i : Fin r, ((j i).choose (k i) : ZMod q) =
        ((j u).choose (k u) : ZMod q) * ∏ i ∈ Finset.univ.erase u, ((j i).choose (k i) : ZMod q) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)).symm
    rw [hprod1, hprod2, choose_add_prime_zmod_M hq]
    by_cases hqk : q ≤ k u
    · rw [if_pos hqk, if_pos hqk]
      have hprod3 : ∏ i : Fin r, ((j i).choose (if i = u then k i - q else k i) : ZMod q) =
          ((j u).choose (k u - q) : ZMod q) * ∏ i ∈ Finset.univ.erase u, ((j i).choose (k i) : ZMod q) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)]; simp only [↓reduceIte]
        congr 1; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [hprod3]; ring
    · rw [if_neg hqk, if_neg hqk]; ring
  rw [Finset.sum_congr rfl hrhs_term, ← Finset.sum_filter]
  let shiftUp : (Fin r → ℕ) → (Fin r → ℕ) := fun k i => if i = u then k i + q else k i
  have hlhs_filt : ∑ k ∈ simplexR r D, δOpM r q u c k * ∏ i : Fin r, ((j i).choose (k i) : ZMod q) =
      ∑ k ∈ (simplexR r D).filter (fun k => shiftUp k ∈ simplexR r D),
        δOpM r q u c k * ∏ i : Fin r, ((j i).choose (k i) : ZMod q) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
    rw [show δOpM r q u c k = 0 from hc_supp (shiftUp k) (fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)), zero_mul]
  rw [hlhs_filt]
  refine Finset.sum_bij (fun k _ => shiftUp k) ?_ ?_ ?_ ?_
  · intro k hk; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, by dsimp only [shiftUp]; simp⟩
  · intro k₁ _ k₂ _ heq; funext i
    have hi := congrFun heq i; dsimp only [shiftUp] at hi
    by_cases hiu : i = u
    · subst hiu; simp only [↓reduceIte] at hi; omega
    · simp only [hiu, ↓reduceIte] at hi; exact hi
  · intro k' hk'
    rcases Finset.mem_filter.mp hk' with ⟨hk'D, hqk'⟩
    let k0 : Fin r → ℕ := fun i => if i = u then k' i - q else k' i
    have hk0_up : shiftUp k0 = k' := by funext i; dsimp only [shiftUp, k0]; by_cases hiu : i = u <;> simp [hiu]; omega
    have hk0_D : k0 ∈ simplexR r D := by
      rw [mem_simplexR] at hk'D ⊢
      exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ => by dsimp only [k0]; split_ifs <;> omega) hk'D
    exact ⟨k0, Finset.mem_filter.mpr ⟨hk0_D, hk0_up ▸ hk'D⟩, hk0_up⟩
  · intro k _
    dsimp only [δOpM, shiftUp]; congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hiu : i = u <;> simp [hiu]

/-- 블록 `i` 내부 단모듈러 차분 연산자 `dOpBlk i t`: `t = 0`이면 `δ(i,0)`, `t > 0`이면 `δ(i,t) - δ(i,t-1)`. -/
private def dOpBlk {k m_blk : ℕ} (q : ℕ) (i : Fin k) (t : Fin m_blk)
    (c : (Fin (k * m_blk) → ℕ) → ZMod q) : (Fin (k * m_blk) → ℕ) → ZMod q :=
  if h : t.val = 0 then δOpM (k * m_blk) q (blkIdx i t) c
  else fun u => δOpM (k * m_blk) q (blkIdx i t) c u - δOpM (k * m_blk) q (blkIdx i ⟨t.val - 1, by omega⟩) c u

private lemma dOpBlk_comm {k m_blk : ℕ} (q : ℕ) (i : Fin k) (t s : Fin m_blk)
    (c : (Fin (k * m_blk) → ℕ) → ZMod q) :
    dOpBlk q i t (dOpBlk q i s c) = dOpBlk q i s (dOpBlk q i t c) := by
  funext u; dsimp only [dOpBlk]
  split_ifs with ht hs hs'
  · exact congrFun (δOpM_comm _ q _ _ c) u
  · change δOpM _ q _ (fun v => _ - _) u = _
    dsimp only [δOpM]
    have h1 := congrFun (δOpM_comm _ q (blkIdx i t) (blkIdx i s) c) u
    have h2 := congrFun (δOpM_comm _ q (blkIdx i t) (blkIdx i ⟨s.val - 1, by omega⟩) c) u
    dsimp only [δOpM] at h1 h2; rw [h1, h2]
  · change _ = δOpM _ q _ (fun v => _ - _) u
    dsimp only [δOpM]
    have h1 := congrFun (δOpM_comm _ q (blkIdx i t) (blkIdx i s) c) u
    have h2 := congrFun (δOpM_comm _ q (blkIdx i ⟨t.val - 1, by omega⟩) (blkIdx i s) c) u
    dsimp only [δOpM] at h1 h2; rw [h1, h2]
  · change δOpM _ q _ (fun v => _ - _) u - δOpM _ q _ (fun v => _ - _) u =
           δOpM _ q _ (fun v => _ - _) u - δOpM _ q _ (fun v => _ - _) u
    dsimp only [δOpM]
    have h1 := congrFun (δOpM_comm _ q (blkIdx i t) (blkIdx i s) c) u
    have h2 := congrFun (δOpM_comm _ q (blkIdx i t) (blkIdx i ⟨s.val - 1, by omega⟩) c) u
    have h3 := congrFun (δOpM_comm _ q (blkIdx i ⟨t.val - 1, by omega⟩) (blkIdx i s) c) u
    have h4 := congrFun (δOpM_comm _ q (blkIdx i ⟨t.val - 1, by omega⟩) (blkIdx i ⟨s.val - 1, by omega⟩) c) u
    dsimp only [δOpM] at h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring

private lemma dOpBlk_add {k m_blk : ℕ} (q : ℕ) (i : Fin k) (t : Fin m_blk)
    (c₁ c₂ : (Fin (k * m_blk) → ℕ) → ZMod q) :
    dOpBlk q i t (fun u => c₁ u + c₂ u) = fun u => dOpBlk q i t c₁ u + dOpBlk q i t c₂ u := by
  funext u; dsimp only [dOpBlk]; split_ifs <;> simp [δOpM] <;> ring

private lemma dOpBlk_zero {k m_blk : ℕ} (q : ℕ) (i : Fin k) (t : Fin m_blk) :
    dOpBlk q i t (fun _ => (0 : ZMod q)) = fun _ => 0 := by
  funext u; dsimp only [dOpBlk]; split_ifs <;> simp [δOpM]

private lemma δOpBlk_eq_sum_dOpBlk {k m_blk : ℕ} (q : ℕ) (i : Fin k) (t : Fin m_blk)
    (c : (Fin (k * m_blk) → ℕ) → ZMod q) (u : Fin (k * m_blk) → ℕ) :
    δOpM (k * m_blk) q (blkIdx i t) c u =
      ∑ s ∈ Finset.univ.filter (fun s : Fin m_blk => s.val ≤ t.val), dOpBlk q i s c u := by
  rcases t with ⟨tv, htv⟩
  induction tv with
  | zero =>
    have hfilt : Finset.univ.filter (fun s : Fin m_blk => s.val ≤ 0) = {⟨0, htv⟩} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Fin.ext (by dsimp only; omega), fun h => by rw [h]⟩
    rw [hfilt, Finset.sum_singleton]; dsimp only [dOpBlk]; simp
  | succ tv ih =>
    have hsplit : Finset.univ.filter (fun s : Fin m_blk => s.val ≤ tv + 1) =
        insert ⟨tv + 1, htv⟩ (Finset.univ.filter (fun s : Fin m_blk => s.val ≤ tv)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases hEq : s.val = tv + 1
        · left; exact Fin.ext hEq
        · right; omega
      · intro h
        rcases h with rfl | h
        · dsimp only; omega
        · omega
    have hnot : (⟨tv + 1, htv⟩ : Fin m_blk) ∉ Finset.univ.filter (fun s : Fin m_blk => s.val ≤ tv) := by simp
    rw [hsplit, Finset.sum_insert hnot, ← ih (by omega)]
    dsimp only [dOpBlk]; rw [dif_neg (by omega)]; simp

private def applyOpListM {α : Type*} : List (α → α) → α → α
  | [], x => x
  | f :: fs, x => f (applyOpListM fs x)

private def δOpPowBlk {k m_blk : ℕ} (q : ℕ) (i : Fin k) (a : Fin m_blk → ℕ)
    (c : (Fin (k * m_blk) → ℕ) → ZMod q) : (Fin (k * m_blk) → ℕ) → ZMod q :=
  applyOpListM ((List.finRange m_blk).map (fun t => (δOpM (k * m_blk) q (blkIdx i t))^[a t])) c

private def dOpPowBlk {k m_blk : ℕ} (q : ℕ) (i : Fin k) (b : Fin m_blk → ℕ)
    (c : (Fin (k * m_blk) → ℕ) → ZMod q) : (Fin (k * m_blk) → ℕ) → ZMod q :=
  applyOpListM ((List.finRange m_blk).map (fun t => (dOpBlk q i t)^[b t])) c

private lemma δOpPowBlk_eval {k m_blk : ℕ} (q : ℕ) (i : Fin k) (a : Fin m_blk → ℕ)
    (c : (Fin (k * m_blk) → ℕ) → ZMod q) (u : Fin (k * m_blk) → ℕ) :
    δOpPowBlk q i a c u =
      c (fun idx => if h : ∃ t : Fin m_blk, blkIdx i t = idx then u idx + a h.choose * q else u idx) := by
  have hgen : ∀ (l : List (Fin m_blk)), l.Nodup →
      ∀ (u : Fin (k * m_blk) → ℕ),
        applyOpListM (l.map (fun t => (δOpM (k * m_blk) q (blkIdx i t))^[a t])) c u =
          c (fun idx => if h : ∃ t ∈ l, blkIdx i t = idx then u idx + a h.choose * q else u idx) := by
    intro l hnd
    induction l with
    | nil => intro u; simp [applyOpListM]
    | cons t ts ih =>
      intro u; rw [List.nodup_cons] at hnd
      simp only [List.map_cons, applyOpListM]
      rw [δOpM_iter_eval, ih hnd.2]
      congr 1; funext idx
      by_cases hEq : idx = blkIdx i t
      · subst hEq
        have hex1 : ∃ s ∈ t :: ts, blkIdx i s = blkIdx i t := ⟨t, List.mem_cons_self, rfl⟩
        have hch1 : hex1.choose = t := (blkIdx_inj hex1.choose_spec.2).2
        have hnot_ts : ¬ ∃ s ∈ ts, blkIdx i s = blkIdx i t := by
          rintro ⟨s, hs, hse⟩; exact hnd.1 ((blkIdx_inj hse).2 ▸ hs)
        rw [dif_neg hnot_ts, if_pos rfl, dif_pos hex1, hch1]
      · rw [if_neg hEq]
        by_cases hts : ∃ s ∈ ts, blkIdx i s = idx
        · have hex1 : ∃ s ∈ t :: ts, blkIdx i s = idx := ⟨hts.choose, List.mem_cons_of_mem t hts.choose_spec.1, hts.choose_spec.2⟩
          have hch : hex1.choose = hts.choose := (blkIdx_inj (hex1.choose_spec.2.trans hts.choose_spec.2.symm)).2
          rw [dif_pos hts, dif_pos hex1, hch]
        · have hnot1 : ¬ ∃ s ∈ t :: ts, blkIdx i s = idx := by
            rintro ⟨s, hs, hse⟩
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact hEq hse.symm
            · exact hts ⟨s, hs', hse⟩
          rw [dif_neg hts, dif_neg hnot1]
  dsimp only [δOpPowBlk]
  rw [hgen (List.finRange m_blk) (List.nodup_finRange m_blk) u]
  congr 1; funext idx
  by_cases hex : ∃ t : Fin m_blk, blkIdx i t = idx
  · have hex' : ∃ t ∈ List.finRange m_blk, blkIdx i t = idx := ⟨hex.choose, List.mem_finRange _, hex.choose_spec⟩
    have hch : hex'.choose = hex.choose := (blkIdx_inj (hex'.choose_spec.2.trans hex.choose_spec.symm)).2
    rw [dif_pos hex', dif_pos hex, hch]
  · have hnot' : ¬ ∃ t ∈ List.finRange m_blk, blkIdx i t = idx := fun ⟨t, _, ht⟩ => hex ⟨t, ht⟩
    rw [dif_neg hnot', dif_neg hex]

/-- 블록 `i` 내부 단모듈러 기저 변환 존재성: `δOpPowBlk q i a c ≠ 0`이면 `∑ b = ∑ a`이고 `dOpPowBlk q i b c ≠ 0`! -/
private lemma exists_dOpPowBlk_ne_zero {k m_blk q : ℕ} (i : Fin k)
    (c : (Fin (k * m_blk) → ℕ) → ZMod q) (a : Fin m_blk → ℕ) (hne : δOpPowBlk q i a c ≠ 0) :
    ∃ b : Fin m_blk → ℕ, (∑ t : Fin m_blk, b t = ∑ t : Fin m_blk, a t) ∧ dOpPowBlk q i b c ≠ 0 := by
  have hcomm_iter : ∀ (u t : Fin m_blk) (n : ℕ) (f : (Fin (k * m_blk) → ℕ) → ZMod q),
      dOpBlk q i u ((dOpBlk q i t)^[n] f) = (dOpBlk q i t)^[n] (dOpBlk q i u f) := fun u t n => by
    induction n with
    | zero => intro f; rfl
    | succ n ih => intro f; rw [Function.iterate_succ_apply' (dOpBlk q i t), dOpBlk_comm, ih, ← Function.iterate_succ_apply' (dOpBlk q i t)]
  have hdOp_pow : ∀ (u : Fin m_blk) (b : Fin m_blk → ℕ) (f : (Fin (k * m_blk) → ℕ) → ZMod q),
      dOpBlk q i u (dOpPowBlk q i b f) = dOpPowBlk q i (fun t => if t = u then b t + 1 else b t) f := fun u b f => by
    have hlist : ∀ (l : List (Fin m_blk)), l.Nodup → u ∈ l →
        ∀ g : (Fin (k * m_blk) → ℕ) → ZMod q,
          dOpBlk q i u (applyOpListM (l.map (fun t => (dOpBlk q i t)^[b t])) g) =
          applyOpListM (l.map (fun t => (dOpBlk q i t)^[if t = u then b t + 1 else b t])) g := by
      intro l hnd hu; induction l with
      | nil => simp at hu
      | cons t ts ih =>
        intro g; rw [List.nodup_cons] at hnd; simp only [List.map_cons, applyOpListM]
        by_cases htu : t = u
        · subst htu; rw [if_pos rfl, Function.iterate_succ_apply' (dOpBlk q i t)]
          refine congrArg ((dOpBlk q i t) ∘ (dOpBlk q i t)^[b t]) (congrArg (fun fs => applyOpListM fs g) ?_)
          exact List.map_congr_left fun s hs => by rw [if_neg (fun h : s = t => hnd.1 (h ▸ hs))]
        · rw [if_neg htu, hcomm_iter u t (b t), ih hnd.2 ((List.mem_cons.mp hu).resolve_left (Ne.symm htu)) g]
    exact hlist (List.finRange m_blk) (List.nodup_finRange m_blk) (List.mem_finRange u) f
  have hexpand : ∀ (n : ℕ) (a : Fin m_blk → ℕ), ∑ t : Fin m_blk, a t = n →
      ∃ (S : List (Fin m_blk → ℕ)), (∀ b ∈ S, ∑ t : Fin m_blk, b t = n) ∧
        ∀ u, δOpPowBlk q i a c u = (S.map (fun b => dOpPowBlk q i b c u)).sum := by
    intro n; induction n with
    | zero =>
      intro a hsum
      have ha0 : a = fun _ => 0 := funext fun t => by
        have := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t); omega
      subst ha0; refine ⟨[fun _ => 0], by simp, fun u => ?_⟩
      have h1 : ∀ (l : List (Fin m_blk)) (g : (Fin (k * m_blk) → ℕ) → ZMod q),
          applyOpListM (l.map (fun _ => id)) g = g := fun l => by
        induction l with | nil => intro g; rfl | cons _ ts ih => intro g; exact ih g
      have hδ0 : δOpPowBlk q i (fun _ => 0) c = c := h1 _ c
      have hd0 : dOpPowBlk q i (fun _ => 0) c = c := h1 _ c
      simp [hδ0, hd0]
    | succ n ih =>
      intro a hsum
      have hex_pos : ∃ t : Fin m_blk, 1 ≤ a t := by
        by_contra h0; push Not at h0
        have : ∑ t : Fin m_blk, a t = 0 := Finset.sum_eq_zero fun t _ => by have := h0 t; omega
        omega
      obtain ⟨t0, ht0⟩ := hex_pos
      let a' : Fin m_blk → ℕ := fun t => if t = t0 then a t - 1 else a t
      have ha'_sum : ∑ t : Fin m_blk, a' t = n := by
        have h1 : ∑ t : Fin m_blk, a' t + 1 = ∑ t : Fin m_blk, a t := by
          rw [← Finset.add_sum_erase Finset.univ a' (Finset.mem_univ t0),
              ← Finset.add_sum_erase Finset.univ a (Finset.mem_univ t0)]
          have hrest : ∑ x ∈ Finset.univ.erase t0, a' x = ∑ x ∈ Finset.univ.erase t0, a x :=
            Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
          rw [hrest]; dsimp only [a']; rw [if_pos rfl]; omega
        omega
      obtain ⟨S', hS'_sum, hS'_eq⟩ := ih a' ha'_sum
      have hstep : ∀ u, δOpPowBlk q i a c u = δOpM (k * m_blk) q (blkIdx i t0) (δOpPowBlk q i a' c) u := fun u => by
        rw [δOpPowBlk_eval, δOpM, δOpPowBlk_eval]; congr 1; funext idx
        by_cases hex : ∃ t : Fin m_blk, blkIdx i t = idx
        · rw [dif_pos hex, dif_pos hex]
          by_cases hEq : idx = blkIdx i t0
          · have hch : hex.choose = t0 := (blkIdx_inj (hex.choose_spec.trans hEq)).2
            rw [if_pos hEq, hch]; dsimp only [a']; rw [if_pos rfl]
            have h1 : a t0 = (a t0 - 1) + 1 := by omega
            calc u idx + a t0 * q = u idx + ((a t0 - 1) + 1) * q := by rw [← h1]
              _ = u idx + q + (a t0 - 1) * q := by ring
          · have hch_ne : hex.choose ≠ t0 := fun h => hEq (hex.choose_spec.symm.trans (congrArg (blkIdx i) h))
            rw [if_neg hEq]; dsimp only [a']; rw [if_neg hch_ne]
        · have hne0 : idx ≠ blkIdx i t0 := fun h => hex ⟨t0, h.symm⟩
          rw [dif_neg hex, dif_neg hex, if_neg hne0]
      let U : List (Fin m_blk) := (List.finRange m_blk).filter (fun u => decide (u.val ≤ t0.val))
      let S_new : List (Fin m_blk → ℕ) :=
        U.flatMap (fun u => S'.map (fun b => fun t => if t = u then b t + 1 else b t))
      refine ⟨S_new, ?_, ?_⟩
      · intro b hb; simp only [S_new, List.mem_flatMap, List.mem_map] at hb
        rcases hb with ⟨u, _, b', hb', rfl⟩
        have hb'_s := hS'_sum b' hb'
        rw [← Finset.add_sum_erase Finset.univ b' (Finset.mem_univ u)] at hb'_s
        rw [← Finset.add_sum_erase Finset.univ (fun t => if t = u then b' t + 1 else b' t) (Finset.mem_univ u)]
        simp only [↓reduceIte]
        have hrest : ∑ x ∈ Finset.univ.erase u, (if x = u then b' x + 1 else b' x) =
            ∑ x ∈ Finset.univ.erase u, b' x :=
          Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
        rw [hrest]; omega
      · intro u
        rw [hstep u, δOpBlk_eq_sum_dOpBlk]
        have hsum_U : ∑ s ∈ Finset.univ.filter (fun s : Fin m_blk => s.val ≤ t0.val),
            dOpBlk q i s (δOpPowBlk q i a' c) u =
            (U.map (fun s => dOpBlk q i s (δOpPowBlk q i a' c) u)).sum := by
          have htoF : U.toFinset = Finset.univ.filter (fun s : Fin m_blk => s.val ≤ t0.val) := by
            ext s; simp [U, List.mem_finRange]
          rw [← htoF, List.sum_toFinset _ ((List.nodup_finRange m_blk).filter _)]
        rw [hsum_U]
        have hlin : ∀ (s : Fin m_blk) (L : List (Fin m_blk → ℕ)) (f : (Fin (k * m_blk) → ℕ) → ZMod q),
            (∀ u', f u' = (L.map (fun b => dOpPowBlk q i b c u')).sum) →
            dOpBlk q i s f u = (L.map (fun b => dOpBlk q i s (dOpPowBlk q i b c) u)).sum := fun s L => by
          induction L with
          | nil => intro f hf; rw [show f = fun _ => 0 from funext fun u' => by simpa using hf u', dOpBlk_zero]; simp
          | cons b bs ihL =>
            intro f hf
            let f_rest : (Fin (k * m_blk) → ℕ) → ZMod q := fun u' => (bs.map (fun b' => dOpPowBlk q i b' c u')).sum
            rw [show f = fun u' => dOpPowBlk q i b c u' + f_rest u' from funext fun u' => by simpa [f_rest] using hf u',
                dOpBlk_add, List.map_cons, List.sum_cons]
            dsimp only; rw [ihL f_rest (fun _ => rfl)]
        have hflat : ∀ (L : List (Fin m_blk)),
            ((L.flatMap (fun s => S'.map (fun b => fun t => if t = s then b t + 1 else b t))).map
              (fun b => dOpPowBlk q i b c u)).sum =
            (L.map (fun s => (S'.map (fun b => dOpPowBlk q i (fun t => if t = s then b t + 1 else b t) c u)).sum)).sum := by
          intro L; induction L with
          | nil => simp
          | cons s ss ihL => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ihL, List.map_map]; rfl
        dsimp only [S_new]; rw [hflat U]; congr 1
        refine List.map_congr_left fun s _ => ?_
        rw [hlin s S' (δOpPowBlk q i a' c) hS'_eq]; congr 1
        exact List.map_congr_left fun b _ => by rw [hdOp_pow]
  obtain ⟨S, hS_sum, hS_eq⟩ := hexpand (∑ t : Fin m_blk, a t) a rfl
  have hex_u : ∃ u, δOpPowBlk q i a c u ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨u, hu⟩ := hex_u; rw [hS_eq u] at hu
  have hex_b : ∃ b ∈ S, dOpPowBlk q i b c u ≠ 0 := by
    by_contra hall; push Not at hall
    apply hu; exact List.sum_eq_zero fun x hx => by rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; exact hall b hb
  obtain ⟨b, hbS, hbu⟩ := hex_b
  exact ⟨b, hS_sum b hbS, fun h0 => hbu (congrFun h0 u)⟩

/-- **핵심 보조정리 62.1 (단일 블록 소거 및 호 증폭)**:
블록 `i`를 단모듈러 차분 `dOpPowBlk`으로 소거하여 블록 `i`에서 $q$-주기적으로 만든 뒤,
블록 `i`의 단일 이동 $+ q e_{i, t}$로 소멸 호의 폭을 `w`에서 `ρ_i` 이상으로 증폭한다! -/
private lemma eliminate_and_amplify_block
    {k m_blk D q : ℕ} (hq : Nat.Prime q)
    (ξ : Fin (k * m_blk) → ℝ)
    (i : Fin k) (ρ_i Δ_i : ℝ)
    (hΔ_pos : 0 < Δ_i)
    (hm : 1 ≤ m_blk)
    (hα_lo : Int.fract ((q : ℝ) * ξ (blkIdx i ⟨0, hm⟩)) ≤ Δ_i)
    (hα_mono : ∀ (t : Fin m_blk) (ht : t.val + 1 < m_blk),
      Int.fract ((q : ℝ) * ξ (blkIdx i t)) ≤ Int.fract ((q : ℝ) * ξ (blkIdx i ⟨t.val + 1, ht⟩)))
    (hα_gap : ∀ (t : Fin m_blk) (ht : t.val + 1 < m_blk),
      Int.fract ((q : ℝ) * ξ (blkIdx i ⟨t.val + 1, ht⟩)) - Int.fract ((q : ℝ) * ξ (blkIdx i t)) ≤ Δ_i)
    (hα_hi : ρ_i - Δ_i ≤ Int.fract ((q : ℝ) * ξ (blkIdx i ⟨m_blk - 1, by omega⟩)))
    {B_rem : ℕ} {a₀ w : ℝ}
    (hstep : (((D - 1) / q + 1 : ℕ) : ℝ) * Δ_i ≤ w / 2)
    (c : (Fin (k * m_blk) → ℕ) → ZMod q)
    (hc_nz : ∃ u, c u ≠ 0)
    (hc_deg : ∀ u, c u ≠ 0 → ∑ idx : Fin (k * m_blk), u idx < D)
    (hc_prev : ∀ u, c u ≠ 0 → ∀ (i' : Fin k), i.val < i'.val → ∀ t : Fin m_blk, u (blkIdx i' t) < q)
    (hc_van : ∀ j : Fin (k * m_blk) → ℕ, ∑ idx : Fin (k * m_blk), j idx < D + (B_rem + 1) * q →
      InArc (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) a₀ w →
      evalBinomM (k * m_blk) D q c j = 0) :
    ∃ (c' : (Fin (k * m_blk) → ℕ) → ZMod q) (M_i : ℕ) (a₀' w' : ℝ),
      (∃ u, c' u ≠ 0) ∧
      (∀ u, c' u ≠ 0 → (∑ idx : Fin (k * m_blk), u idx) + M_i * q < D) ∧
      (∀ u, c' u ≠ 0 → ∀ (i' : Fin k), i.val ≤ i'.val → ∀ t : Fin m_blk, u (blkIdx i' t) < q) ∧
      ρ_i ≤ w' ∧
      (∀ j : Fin (k * m_blk) → ℕ, (∑ idx : Fin (k * m_blk), j idx) + M_i * q < D + B_rem * q →
        InArc (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) a₀' w' →
        evalBinomM (k * m_blk) D q c' j = 0) := by
  have hc_supp : ∀ u, u ∉ simplexR (k * m_blk) D → c u = 0 := fun u hu => by
    by_contra hne; exact hu (mem_simplexR.mpr (hc_deg u hne))
  -- Step 1: Maximize block-`i` `q`-rank `M_i := max_{c u ≠ 0} ∑ t, u (blkIdx i t) / q`!
  let suppC := (simplexR (k * m_blk) D).filter (fun u => c u ≠ 0)
  have hsupp_ne : suppC.Nonempty := by
    obtain ⟨u0, hu0⟩ := hc_nz
    exact ⟨u0, Finset.mem_filter.mpr ⟨mem_simplexR.mpr (hc_deg u0 hu0), hu0⟩⟩
  obtain ⟨u_max, humax_mem, humax_max⟩ :=
    Finset.exists_max_image suppC (fun u => ∑ t : Fin m_blk, u (blkIdx i t) / q) hsupp_ne
  set M_i : ℕ := ∑ t : Fin m_blk, u_max (blkIdx i t) / q
  have hMi_le : M_i ≤ (D - 1) / q := by
    have hD_u : ∑ idx : Fin (k * m_blk), u_max idx < D := mem_simplexR.mp (Finset.mem_filter.mp humax_mem).1
    have hsub : (Finset.univ : Finset (Fin m_blk)).image (blkIdx i) ⊆ Finset.univ := Finset.subset_univ _
    have hblk_sum : ∑ t : Fin m_blk, u_max (blkIdx i t) ≤ ∑ idx : Fin (k * m_blk), u_max idx := by
      have himg : ∑ idx ∈ (Finset.univ : Finset (Fin m_blk)).image (blkIdx i), u_max idx = ∑ t : Fin m_blk, u_max (blkIdx i t) :=
        Finset.sum_image (fun a _ b _ h => (blkIdx_inj h).2)
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hmul : M_i * q ≤ ∑ t : Fin m_blk, u_max (blkIdx i t) := by
      dsimp only [M_i]; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ => Nat.div_mul_le_self _ q
    exact (Nat.le_div_iff_mul_le hq.pos).mpr (by omega)
  have hc_rank : ∀ u, c u ≠ 0 → ∑ t : Fin m_blk, u (blkIdx i t) / q ≤ M_i := fun u hu =>
    humax_max u (Finset.mem_filter.mpr ⟨mem_simplexR.mpr (hc_deg u hu), hu⟩)
  -- Step 2: Extract `b : Fin m_blk → ℕ` with `∑ b = M_i` and `Q := dOpPowBlk q i b c ≠ 0`!
  let a_star : Fin m_blk → ℕ := fun t => u_max (blkIdx i t) / q
  have hδ_ne : δOpPowBlk q i a_star c ≠ 0 := by
    intro h0
    let u_rem : Fin (k * m_blk) → ℕ := fun idx =>
      if h : ∃ t : Fin m_blk, blkIdx i t = idx then u_max idx % q else u_max idx
    have hval := congrFun h0 u_rem
    rw [δOpPowBlk_eval] at hval
    have heq : (fun idx => if h : ∃ t : Fin m_blk, blkIdx i t = idx then u_rem idx + a_star h.choose * q else u_rem idx) = u_max := by
      funext idx; dsimp only [u_rem, a_star]
      by_cases hex : ∃ t : Fin m_blk, blkIdx i t = idx
      · rw [dif_pos hex, dif_pos hex, hex.choose_spec]
        have hdm := Nat.div_add_mod (u_max idx) q
        linarith only [hdm, mul_comm q (u_max idx / q)]
      · rw [dif_neg hex, dif_neg hex]
    rw [heq] at hval
    exact (Finset.mem_filter.mp humax_mem).2 hval
  obtain ⟨b, hb_sum, hQ_ne⟩ := exists_dOpPowBlk_ne_zero i c a_star hδ_ne
  set Q : (Fin (k * m_blk) → ℕ) → ZMod q := dOpPowBlk q i b c
  -- Step 3: Support & degree & block-rank & previous-block preservation for `dOpBlk`!
  have hdOp_pres : ∀ (t : Fin m_blk) (f : (Fin (k * m_blk) → ℕ) → ZMod q) (R_cap D_cap : ℕ),
      (∀ u, f u ≠ 0 → ∑ s : Fin m_blk, u (blkIdx i s) / q ≤ R_cap) →
      (∀ u, f u ≠ 0 → ∑ idx : Fin (k * m_blk), u idx < D_cap) →
      (∀ u, f u ≠ 0 → ∀ (i' : Fin k), i.val < i'.val → ∀ s : Fin m_blk, u (blkIdx i' s) < q) →
      (∀ u, dOpBlk q i t f u ≠ 0 → (∑ s : Fin m_blk, u (blkIdx i s) / q) + 1 ≤ R_cap) ∧
      (∀ u, dOpBlk q i t f u ≠ 0 → (∑ idx : Fin (k * m_blk), u idx) + q < D_cap) ∧
      (∀ u, dOpBlk q i t f u ≠ 0 → ∀ (i' : Fin k), i.val < i'.val → ∀ s : Fin m_blk, u (blkIdx i' s) < q) := by
    intro t f R_cap D_cap hfR hfD hfP
    have hδ_pres : ∀ (t' : Fin m_blk) (u : Fin (k * m_blk) → ℕ),
        δOpM (k * m_blk) q (blkIdx i t') f u ≠ 0 →
        ((∑ s : Fin m_blk, u (blkIdx i s) / q) + 1 ≤ R_cap) ∧
        ((∑ idx : Fin (k * m_blk), u idx) + q < D_cap) ∧
        (∀ (i' : Fin k), i.val < i'.val → ∀ s : Fin m_blk, u (blkIdx i' s) < q) := fun t' u hu => by
      let u' : Fin (k * m_blk) → ℕ := fun idx => if idx = blkIdx i t' then u idx + q else u idx
      have hu'_ne : f u' ≠ 0 := hu
      have hR' := hfR u' hu'_ne
      have hD' := hfD u' hu'_ne
      have hP' := hfP u' hu'_ne
      refine ⟨?_, ?_, ?_⟩
      · have hsum_rk : ∑ s : Fin m_blk, u' (blkIdx i s) / q = (∑ s : Fin m_blk, u (blkIdx i s) / q) + 1 := by
          rw [← Finset.add_sum_erase Finset.univ (fun s => u' (blkIdx i s) / q) (Finset.mem_univ t'),
              ← Finset.add_sum_erase Finset.univ (fun s => u (blkIdx i s) / q) (Finset.mem_univ t')]
          have hrest : ∑ s ∈ Finset.univ.erase t', u' (blkIdx i s) / q =
              ∑ s ∈ Finset.univ.erase t', u (blkIdx i s) / q :=
            Finset.sum_congr rfl fun s hs => by
              dsimp only [u']; rw [if_neg (blkIdx_ne_of_slot_ne i (Finset.mem_erase.mp hs).1)]
          rw [hrest]; dsimp only [u']; rw [if_pos rfl, Nat.add_div_right _ hq.pos]; ring
        omega
      · have hsum_deg : ∑ idx : Fin (k * m_blk), u' idx = (∑ idx : Fin (k * m_blk), u idx) + q := by
          rw [← Finset.add_sum_erase Finset.univ u' (Finset.mem_univ (blkIdx i t')),
              ← Finset.add_sum_erase Finset.univ u (Finset.mem_univ (blkIdx i t'))]
          have hrest : ∑ idx ∈ Finset.univ.erase (blkIdx i t'), u' idx =
              ∑ idx ∈ Finset.univ.erase (blkIdx i t'), u idx :=
            Finset.sum_congr rfl fun idx hidx => by dsimp only [u']; rw [if_neg (Finset.mem_erase.mp hidx).1]
          rw [hrest]; dsimp only [u']; rw [if_pos rfl]; ring
        omega
      · intro i' hi' s
        have h1 := hP' i' hi' s
        have hne : blkIdx i' s ≠ blkIdx i t' := blkIdx_ne_of_block_ne (fun h => by rw [h] at hi'; omega) s t'
        dsimp only [u'] at h1; rwa [if_neg hne] at h1
    refine ⟨?_, ?_, ?_⟩
    · intro u hu; dsimp only [dOpBlk] at hu
      split_ifs at hu with ht0
      · exact (hδ_pres t u hu).1
      · dsimp only at hu
        by_cases h1 : δOpM (k * m_blk) q (blkIdx i t) f u ≠ 0
        · exact (hδ_pres t u h1).1
        · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hu; exact (hδ_pres ⟨t.val - 1, by omega⟩ u hu).1
    · intro u hu; dsimp only [dOpBlk] at hu
      split_ifs at hu with ht0
      · exact (hδ_pres t u hu).2.1
      · dsimp only at hu
        by_cases h1 : δOpM (k * m_blk) q (blkIdx i t) f u ≠ 0
        · exact (hδ_pres t u h1).2.1
        · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hu; exact (hδ_pres ⟨t.val - 1, by omega⟩ u hu).2.1
    · intro u hu; dsimp only [dOpBlk] at hu
      split_ifs at hu with ht0
      · exact (hδ_pres t u hu).2.2
      · dsimp only at hu
        by_cases h1 : δOpM (k * m_blk) q (blkIdx i t) f u ≠ 0
        · exact (hδ_pres t u h1).2.2
        · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hu; exact (hδ_pres ⟨t.val - 1, by omega⟩ u hu).2.2
  -- Step 4: One-step `evalBinomM` vanishing propagation through `dOpBlk q i t`!
  have hprop_one : ∀ (t : Fin m_blk) (f : (Fin (k * m_blk) → ℕ) → ZMod q)
      (D_lim : ℕ) (a_cur w_cur : ℝ),
      (∀ u, u ∉ simplexR (k * m_blk) D → f u = 0) →
      (∀ j : Fin (k * m_blk) → ℕ, ∑ idx : Fin (k * m_blk), j idx < D_lim + q →
        InArc (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) a_cur w_cur →
        evalBinomM (k * m_blk) D q f j = 0) →
      ∀ j : Fin (k * m_blk) → ℕ, ∑ idx : Fin (k * m_blk), j idx < D_lim →
        InArc (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ))
          (a_cur - if h : t.val = 0 then (0 : ℝ) else Int.fract ((q : ℝ) * ξ (blkIdx i ⟨t.val - 1, by omega⟩)))
          (w_cur - Δ_i) →
        evalBinomM (k * m_blk) D q (dOpBlk q i t f) j = 0 := by
    intro t f D_lim a_cur w_cur hf_supp hf_van j hj_lim harc
    have hsum_shift : ∀ (u : Fin (k * m_blk)),
        ∑ idx : Fin (k * m_blk), (if idx = u then j idx + q else j idx) = (∑ idx : Fin (k * m_blk), j idx) + q := fun u => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase Finset.univ j (Finset.mem_univ u)]
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1]; ring
    have hdot_shift : ∀ (u : Fin (k * m_blk)),
        ∑ idx : Fin (k * m_blk), ξ idx * ((if idx = u then j idx + q else j idx : ℕ) : ℝ) =
        (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) + (q : ℝ) * ξ u := fun u => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase Finset.univ (fun idx => ξ idx * (j idx : ℝ)) (Finset.mem_univ u)]
      simp only [↓reduceIte, Nat.cast_add]
      rw [Finset.sum_congr rfl fun x hx => by rw [if_neg (Finset.mem_erase.mp hx).1]]; ring
    rcases harc with ⟨m_arc, Ψ, hΨ0, hΨle, hphase⟩
    dsimp only [dOpBlk]
    split_ifs with ht0
    · rw [evalBinomM_δOpM hq f hf_supp]
      have ht_eq0 : t = ⟨0, hm⟩ := Fin.ext ht0
      have hα0_le : Int.fract ((q : ℝ) * ξ (blkIdx i t)) ≤ Δ_i := by
        rw [ht_eq0]; exact hα_lo
      have hj1 : evalBinomM (k * m_blk) D q f j = 0 := by
        refine hf_van j (by omega) ⟨m_arc, Ψ, hΨ0, by linarith only [hΨle, hΔ_pos], ?_⟩
        rw [dif_pos ht0, sub_zero] at hphase; exact hphase
      have hj2 : evalBinomM (k * m_blk) D q f (fun idx => if idx = blkIdx i t then j idx + q else j idx) = 0 := by
        refine hf_van _ (by rw [hsum_shift]; omega)
          ⟨m_arc + ⌊(q : ℝ) * ξ (blkIdx i t)⌋, Ψ + Int.fract ((q : ℝ) * ξ (blkIdx i t)),
            by linarith only [hΨ0, Int.fract_nonneg ((q : ℝ) * ξ (blkIdx i t))],
            by linarith only [hΨle, hα0_le], ?_⟩
        rw [dif_pos ht0, sub_zero] at hphase
        rw [hdot_shift, hphase, Int.cast_add]
        have hff := Int.floor_add_fract ((q : ℝ) * ξ (blkIdx i t))
        linarith only [hff]
      rw [hj1, hj2, sub_self]
    · set t' : Fin m_blk := ⟨t.val - 1, by omega⟩
      have hlin_sub : evalBinomM (k * m_blk) D q
          (fun u => δOpM (k * m_blk) q (blkIdx i t) f u - δOpM (k * m_blk) q (blkIdx i t') f u) j =
          evalBinomM (k * m_blk) D q (δOpM (k * m_blk) q (blkIdx i t) f) j -
          evalBinomM (k * m_blk) D q (δOpM (k * m_blk) q (blkIdx i t') f) j := by
        dsimp only [evalBinomM]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [hlin_sub, evalBinomM_δOpM hq f hf_supp, evalBinomM_δOpM hq f hf_supp]
      rw [dif_neg ht0] at hphase
      have htsucc : (⟨t'.val + 1, by dsimp only [t']; omega⟩ : Fin m_blk) = t := Fin.ext (by dsimp only [t']; omega)
      have hmono_t : Int.fract ((q : ℝ) * ξ (blkIdx i t')) ≤ Int.fract ((q : ℝ) * ξ (blkIdx i t)) := by
        have h := hα_mono t' (by dsimp only [t']; omega); rwa [htsucc] at h
      have hgap_t : Int.fract ((q : ℝ) * ξ (blkIdx i t)) - Int.fract ((q : ℝ) * ξ (blkIdx i t')) ≤ Δ_i := by
        have h := hα_gap t' (by dsimp only [t']; omega); rwa [htsucc] at h
      have hj_prev : evalBinomM (k * m_blk) D q f (fun idx => if idx = blkIdx i t' then j idx + q else j idx) = 0 := by
        refine hf_van _ (by rw [hsum_shift]; omega)
          ⟨m_arc + ⌊(q : ℝ) * ξ (blkIdx i t')⌋, Ψ, hΨ0, by linarith only [hΨle, hΔ_pos], ?_⟩
        rw [hdot_shift, hphase, Int.cast_add]
        have hff := Int.floor_add_fract ((q : ℝ) * ξ (blkIdx i t'))
        linarith only [hff]
      have hj_cur : evalBinomM (k * m_blk) D q f (fun idx => if idx = blkIdx i t then j idx + q else j idx) = 0 := by
        refine hf_van _ (by rw [hsum_shift]; omega)
          ⟨m_arc + ⌊(q : ℝ) * ξ (blkIdx i t)⌋,
            Ψ + (Int.fract ((q : ℝ) * ξ (blkIdx i t)) - Int.fract ((q : ℝ) * ξ (blkIdx i t'))),
            by linarith only [hΨ0, hmono_t], by linarith only [hΨle, hgap_t], ?_⟩
        rw [hdot_shift, hphase, Int.cast_add]
        have hff := Int.floor_add_fract ((q : ℝ) * ξ (blkIdx i t))
        linarith only [hff]
      rw [hj_cur, hj_prev]; ring
  -- Step 5: Propagate through the full list `dOpPowBlk q i b c`!
  have hlist_prop : ∀ (l : List (Fin m_blk)),
      let f_l := applyOpListM (l.map (fun t => (dOpBlk q i t)^[b t])) c
      let S_l : ℕ := (l.map b).sum
      let Φ_l : ℝ := (l.map (fun t => (b t : ℝ) *
        if h : t.val = 0 then (0 : ℝ) else Int.fract ((q : ℝ) * ξ (blkIdx i ⟨t.val - 1, by omega⟩)))).sum
      (∀ u, f_l u ≠ 0 → (∑ s : Fin m_blk, u (blkIdx i s) / q) + S_l ≤ M_i) ∧
      (∀ u, f_l u ≠ 0 → (∑ idx : Fin (k * m_blk), u idx) + S_l * q < D) ∧
      (∀ u, f_l u ≠ 0 → ∀ (i' : Fin k), i.val < i'.val → ∀ s : Fin m_blk, u (blkIdx i' s) < q) ∧
      (∀ j : Fin (k * m_blk) → ℕ, (∑ idx : Fin (k * m_blk), j idx) + S_l * q < D + (B_rem + 1) * q →
        InArc (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) (a₀ - Φ_l) (w - (S_l : ℝ) * Δ_i) →
        evalBinomM (k * m_blk) D q f_l j = 0) := by
    intro l; induction l with
    | nil =>
      simp only [List.map_nil, applyOpListM, List.sum_nil, add_zero, zero_mul, Nat.cast_zero, sub_zero]
      exact ⟨hc_rank, hc_deg, hc_prev, hc_van⟩
    | cons t ts ih =>
      rcases ih with ⟨ihR, ihD, ihP, ihV⟩
      set f0 := applyOpListM (ts.map (fun s => (dOpBlk q i s)^[b s])) c
      set S0 : ℕ := (ts.map b).sum
      set Φ0 : ℝ := (ts.map (fun s => (b s : ℝ) *
        if h : s.val = 0 then (0 : ℝ) else Int.fract ((q : ℝ) * ξ (blkIdx i ⟨s.val - 1, by omega⟩)))).sum
      set sh_t : ℝ := if h : t.val = 0 then (0 : ℝ) else Int.fract ((q : ℝ) * ξ (blkIdx i ⟨t.val - 1, by omega⟩))
      have hiter : ∀ n : ℕ,
          (∀ u, (dOpBlk q i t)^[n] f0 u ≠ 0 → (∑ s : Fin m_blk, u (blkIdx i s) / q) + (n + S0) ≤ M_i) ∧
          (∀ u, (dOpBlk q i t)^[n] f0 u ≠ 0 → (∑ idx : Fin (k * m_blk), u idx) + (n + S0) * q < D) ∧
          (∀ u, (dOpBlk q i t)^[n] f0 u ≠ 0 → ∀ (i' : Fin k), i.val < i'.val → ∀ s : Fin m_blk, u (blkIdx i' s) < q) ∧
          (∀ j : Fin (k * m_blk) → ℕ, (∑ idx : Fin (k * m_blk), j idx) + (n + S0) * q < D + (B_rem + 1) * q →
            InArc (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) (a₀ - ((n : ℝ) * sh_t + Φ0)) (w - ((n + S0 : ℕ) : ℝ) * Δ_i) →
            evalBinomM (k * m_blk) D q ((dOpBlk q i t)^[n] f0) j = 0) := by
        intro n; induction n with
        | zero =>
          simp only [Function.iterate_zero, id_eq, zero_add, Nat.cast_zero, zero_mul]
          exact ⟨ihR, ihD, ihP, ihV⟩
        | succ n ihn =>
          rcases ihn with ⟨hnR, hnD, hnP, hnV⟩
          have hfn_supp : ∀ u, u ∉ simplexR (k * m_blk) D → (dOpBlk q i t)^[n] f0 u = 0 := fun u hu => by
            by_contra hne; have := hnD u hne; exact hu (mem_simplexR.mpr (by omega))
          have hpres := hdOp_pres t ((dOpBlk q i t)^[n] f0) (M_i - (n + S0)) (D - (n + S0) * q)
            (fun u hu => by have := hnR u hu; omega)
            (fun u hu => by have := hnD u hu; omega)
            hnP
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro u hu; rw [Function.iterate_succ_apply'] at hu
            have h1 := hpres.1 u hu
            have hle : n + S0 ≤ M_i := by
              by_contra hgt; push Not at hgt
              have hz : M_i - (n + S0) = 0 := Nat.sub_eq_zero_of_le hgt.le; omega
            omega
          · intro u hu; rw [Function.iterate_succ_apply'] at hu
            have h1 := hpres.2.1 u hu
            have hle : (n + S0) * q ≤ D := by
              by_contra hgt; push Not at hgt
              have hz : D - (n + S0) * q = 0 := Nat.sub_eq_zero_of_le hgt.le; omega
            have hmul : (n + 1 + S0) * q = (n + S0) * q + q := by ring
            omega
          · intro u hu; rw [Function.iterate_succ_apply'] at hu; exact hpres.2.2 u hu
          · intro j hj harc
            rw [Function.iterate_succ_apply']
            have hlim_ge : (n + S0) * q + q ≤ D + (B_rem + 1) * q := by
              have hmul : (n + 1 + S0) * q = (n + S0) * q + q := by ring
              omega
            refine hprop_one t ((dOpBlk q i t)^[n] f0) (D + (B_rem + 1) * q - (n + 1 + S0) * q)
              (a₀ - ((n : ℝ) * sh_t + Φ0)) (w - ((n + S0 : ℕ) : ℝ) * Δ_i) hfn_supp
              (fun j' hj' harc' => hnV j' (by
                have hmul : (n + 1 + S0) * q = (n + S0) * q + q := by ring
                omega) harc')
              j (by omega) ?_
            have ha_eq : a₀ - ((n : ℝ) * sh_t + Φ0) - sh_t = a₀ - (((n + 1 : ℕ) : ℝ) * sh_t + Φ0) := by push_cast; ring
            have hw_eq : w - ((n + S0 : ℕ) : ℝ) * Δ_i - Δ_i = w - ((n + 1 + S0 : ℕ) : ℝ) * Δ_i := by push_cast; ring
            change InArc _ (a₀ - ((n : ℝ) * sh_t + Φ0) - sh_t) (w - ((n + S0 : ℕ) : ℝ) * Δ_i - Δ_i)
            rw [ha_eq, hw_eq]; exact harc
      simpa only [List.map_cons, applyOpListM, List.sum_cons] using hiter (b t)
  have hQ_all := hlist_prop (List.finRange m_blk)
  have hsum_b : ((List.finRange m_blk).map b).sum = M_i := by rw [← Fin.sum_univ_def]; exact hb_sum
  set Φ_tot : ℝ := ((List.finRange m_blk).map (fun t => (b t : ℝ) *
    if h : t.val = 0 then (0 : ℝ) else Int.fract ((q : ℝ) * ξ (blkIdx i ⟨t.val - 1, by omega⟩)))).sum
  have hQ_rank : ∀ u, Q u ≠ 0 → (∑ s : Fin m_blk, u (blkIdx i s) / q) + M_i ≤ M_i := by
    simpa only [Q, dOpPowBlk, hsum_b] using hQ_all.1
  have hQ_deg : ∀ u, Q u ≠ 0 → (∑ idx : Fin (k * m_blk), u idx) + M_i * q < D := by
    simpa only [Q, dOpPowBlk, hsum_b] using hQ_all.2.1
  have hQ_prev : ∀ u, Q u ≠ 0 → ∀ (i' : Fin k), i.val < i'.val → ∀ s : Fin m_blk, u (blkIdx i' s) < q := by
    simpa only [Q, dOpPowBlk] using hQ_all.2.2.1
  have hQ_van : ∀ j : Fin (k * m_blk) → ℕ, (∑ idx : Fin (k * m_blk), j idx) + M_i * q < D + (B_rem + 1) * q →
      InArc (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) (a₀ - Φ_tot) (w - (M_i : ℝ) * Δ_i) →
      evalBinomM (k * m_blk) D q Q j = 0 := by
    simpa only [Q, dOpPowBlk, hsum_b, Φ_tot] using hQ_all.2.2.2
  have hQ_lt_q : ∀ u, Q u ≠ 0 → ∀ s : Fin m_blk, u (blkIdx i s) < q := fun u hu s => by
    have h1 := hQ_rank u hu
    have hsum0 : ∑ t : Fin m_blk, u (blkIdx i t) / q = 0 := by omega
    have hdiv0 : u (blkIdx i s) / q = 0 :=
      Nat.eq_zero_of_le_zero (hsum0 ▸ Finset.single_le_sum (f := fun t => u (blkIdx i t) / q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    exact (Nat.div_eq_zero_iff_lt hq.pos).mp hdiv0
  have hQ_supp : ∀ u, u ∉ simplexR (k * m_blk) D → Q u = 0 := fun u hu => by
    by_contra hne; have := hQ_deg u hne; exact hu (mem_simplexR.mpr (by omega))
  have hQ_per : ∀ (t : Fin m_blk) (j : Fin (k * m_blk) → ℕ),
      evalBinomM (k * m_blk) D q Q (fun idx => if idx = blkIdx i t then j idx + q else j idx) =
      evalBinomM (k * m_blk) D q Q j := fun t j => by
    have hδ0 : δOpM (k * m_blk) q (blkIdx i t) Q = fun _ => 0 := by
      funext u; dsimp only [δOpM]; by_contra hne
      have hlt := hQ_lt_q _ hne t; simp only [↓reduceIte] at hlt; omega
    have h1 := evalBinomM_δOpM hq Q hQ_supp (blkIdx i t) j
    rw [hδ0, show evalBinomM (k * m_blk) D q (fun _ => 0) j = 0 by simp [evalBinomM]] at h1
    exact sub_eq_zero.mp h1.symm
  -- Step 6: Arc amplification via block-`i` `q`-periodicity!
  set a₁ : ℝ := a₀ - Φ_tot
  set w₁ : ℝ := w - (M_i : ℝ) * Δ_i
  have hΔ_le_w1 : Δ_i ≤ w₁ := by
    have hM1 : ((M_i : ℝ) + 1) * Δ_i ≤ (((D - 1) / q + 1 : ℕ) : ℝ) * Δ_i :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : M_i + 1 ≤ (D - 1) / q + 1)) hΔ_pos.le
    have hw_pos : 0 ≤ w := by
      have h1 : (1 : ℝ) * Δ_i ≤ (((D - 1) / q + 1 : ℕ) : ℝ) * Δ_i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ (D - 1) / q + 1)) hΔ_pos.le
      linarith only [h1, hstep, hΔ_pos]
    dsimp only [w₁]; linarith only [hM1, hstep, hw_pos]
  set a₀' : ℝ := a₁ - (ρ_i - Δ_i)
  set w' : ℝ := w₁ + (ρ_i - Δ_i)
  have hQ_nz : ∃ u, Q u ≠ 0 := by by_contra h; push Not at h; exact hQ_ne (funext h)
  refine ⟨Q, M_i, a₀', w', hQ_nz, hQ_deg, ?_, by dsimp only [w']; linarith only [hΔ_le_w1], ?_⟩
  · intro u hu i' hi' s
    by_cases hEq : i.val = i'.val
    · have : i' = i := Fin.ext hEq.symm; subst this; exact hQ_lt_q u hu s
    · exact hQ_prev u hu i' (by omega) s
  · intro j hj harc
    rcases harc with ⟨m_arc, Ψ, hΨ0, hΨle, hphase⟩
    by_cases hge : ρ_i - Δ_i ≤ Ψ
    · -- Case 1: already inside `[a₁, a₁ + w₁]` without shifting!
      refine hQ_van j (by
          have hmul : (B_rem + 1) * q = B_rem * q + q := by ring
          omega)
        ⟨m_arc, Ψ - (ρ_i - Δ_i), by linarith only [hge], by dsimp only [w'] at hΨle; linarith only [hΨle], ?_⟩
      dsimp only [a₀'] at hphase; linarith only [hphase]
    · -- Case 2: `Ψ < ρ_i - Δ_i`, let `y := (ρ_i - Δ_i) - Ψ ∈ (0, ρ_i - Δ_i]` and shift by smallest `t` with `y ≤ α_{i, t}`!
      push Not at hge
      set y : ℝ := (ρ_i - Δ_i) - Ψ
      have hy_pos : 0 < y := by dsimp only [y]; linarith only [hge]
      have hy_le : y ≤ ρ_i - Δ_i := by dsimp only [y]; linarith only [hΨ0]
      let Tset := Finset.univ.filter (fun t : Fin m_blk => y ≤ Int.fract ((q : ℝ) * ξ (blkIdx i t)))
      have hT_ne : Tset.Nonempty := ⟨⟨m_blk - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hy_le hα_hi⟩⟩
      obtain ⟨t_hit, ht_mem, ht_min⟩ := Finset.exists_min_image Tset (fun t => t.val) hT_ne
      have hy_le_α : y ≤ Int.fract ((q : ℝ) * ξ (blkIdx i t_hit)) := (Finset.mem_filter.mp ht_mem).2
      have hα_sub_y : Int.fract ((q : ℝ) * ξ (blkIdx i t_hit)) - y ≤ Δ_i := by
        by_cases ht0 : t_hit.val = 0
        · have ht_eq0 : t_hit = ⟨0, hm⟩ := Fin.ext ht0
          have hlo : Int.fract ((q : ℝ) * ξ (blkIdx i t_hit)) ≤ Δ_i := by rw [ht_eq0]; exact hα_lo
          linarith only [hlo, hy_pos]
        · set t_prev : Fin m_blk := ⟨t_hit.val - 1, by omega⟩
          have hprev_lt : Int.fract ((q : ℝ) * ξ (blkIdx i t_prev)) < y := by
            by_contra hge_p; push Not at hge_p
            have hle := ht_min t_prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge_p⟩)
            dsimp only [t_prev] at hle; omega
          have htsucc : (⟨t_prev.val + 1, by dsimp only [t_prev]; omega⟩ : Fin m_blk) = t_hit :=
            Fin.ext (by dsimp only [t_prev]; omega)
          have hgap := hα_gap t_prev (by dsimp only [t_prev]; omega)
          rw [htsucc] at hgap
          linarith only [hprev_lt, hgap]
      rw [← hQ_per t_hit j]
      have hsum_sh : ∑ idx : Fin (k * m_blk), (if idx = blkIdx i t_hit then j idx + q else j idx) =
          (∑ idx : Fin (k * m_blk), j idx) + q := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (blkIdx i t_hit)),
            ← Finset.add_sum_erase Finset.univ j (Finset.mem_univ (blkIdx i t_hit))]
        simp only [↓reduceIte]
        rw [Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1]; ring
      have hdot_sh : ∑ idx : Fin (k * m_blk), ξ idx * ((if idx = blkIdx i t_hit then j idx + q else j idx : ℕ) : ℝ) =
          (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) + (q : ℝ) * ξ (blkIdx i t_hit) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (blkIdx i t_hit)),
            ← Finset.add_sum_erase Finset.univ (fun idx => ξ idx * (j idx : ℝ)) (Finset.mem_univ (blkIdx i t_hit))]
        simp only [↓reduceIte, Nat.cast_add]
        rw [Finset.sum_congr rfl fun x hx => by rw [if_neg (Finset.mem_erase.mp hx).1]]; ring
      refine hQ_van _ (by
          rw [hsum_sh]
          have hmul : (B_rem + 1) * q = B_rem * q + q := by ring
          omega)
        ⟨m_arc + ⌊(q : ℝ) * ξ (blkIdx i t_hit)⌋, Int.fract ((q : ℝ) * ξ (blkIdx i t_hit)) - y,
          by linarith only [hy_le_α], by linarith only [hα_sub_y, hΔ_le_w1], ?_⟩
      rw [hdot_sh, hphase, Int.cast_add]
      have hff := Int.floor_add_fract ((q : ℝ) * ξ (blkIdx i t_hit))
      dsimp only [a₀', y]; linarith only [hff]

/-- **핵심 정리 62.1 (`multiscale_cascading_lucas_zero_free` — 다중 스케일 계단식 루카스 영점 정리!!)**:
$k \ge 1$개의 기하 스케일 블록(각 크기 $m_{\text{blk}} \ge 1$, 총 차원 $r = k \cdot m_{\text{blk}}$)이
$\rho_0 \ge 1$, $(\lfloor(D-1)/q\rfloor + 1)\Delta_{k-1} \le \delta/2$,
$(\lfloor(D-1)/q\rfloor + 1)\Delta_i \le \rho_{i+1}/2$ ($i + 1 < k$)를 만족하면,
총차수 $< D$인 어떤 비영 다항식 $P \in \mathbb{Q}[X_0, \dots, X_{r-1}]$도
Bohr 여과 단체 $\{j \in \Delta_{D + k q}^r : \{\xi \cdot j\} \le \delta\}$ 위에서 항등적으로 $0$이 될 수 없다! -/
theorem multiscale_cascading_lucas_zero_free
    {k m_blk D q : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m_blk) (hD : 1 ≤ D) (hq : Nat.Prime q)
    (ξ : Fin (k * m_blk) → ℝ) (δ : ℝ) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (ρ Δ : Fin k → ℝ)
    (hρ0 : 1 ≤ ρ ⟨0, hk⟩)
    (hΔ_pos : ∀ i : Fin k, 0 < Δ i)
    (hstep_last : (((D - 1) / q + 1 : ℕ) : ℝ) * Δ ⟨k - 1, by omega⟩ ≤ δ / 2)
    (hstep_link : ∀ i : Fin k, (hi : i.val + 1 < k) →
      (((D - 1) / q + 1 : ℕ) : ℝ) * Δ i ≤ ρ ⟨i.val + 1, hi⟩ / 2)
    (hα_lo : ∀ i : Fin k, Int.fract ((q : ℝ) * ξ (blkIdx i ⟨0, hm⟩)) ≤ Δ i)
    (hα_mono : ∀ (i : Fin k) (t : Fin m_blk) (ht : t.val + 1 < m_blk),
      Int.fract ((q : ℝ) * ξ (blkIdx i t)) ≤ Int.fract ((q : ℝ) * ξ (blkIdx i ⟨t.val + 1, ht⟩)))
    (hα_gap : ∀ (i : Fin k) (t : Fin m_blk) (ht : t.val + 1 < m_blk),
      Int.fract ((q : ℝ) * ξ (blkIdx i ⟨t.val + 1, ht⟩)) - Int.fract ((q : ℝ) * ξ (blkIdx i t)) ≤ Δ i)
    (hα_hi : ∀ i : Fin k, ρ i - Δ i ≤ Int.fract ((q : ℝ) * ξ (blkIdx i ⟨m_blk - 1, by omega⟩)))
    (P : MvPolynomial (Fin (k * m_blk)) ℚ) (hP_ne : P ≠ 0) (hP_deg : P.totalDegree < D) :
    ∃ j ∈ simplexR (k * m_blk) (D + k * q),
      Int.fract (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) ≤ δ ∧
      MvPolynomial.eval (fun idx => (j idx : ℚ)) P ≠ 0 := by
  by_contra hvan_all; push Not at hvan_all
  obtain ⟨c_rat, hc_rat_ne, hc_rat_eval⟩ := exists_binom_expansion_rat_M P hP_ne hP_deg
  obtain ⟨b_int, hb_nz, hb_supp, scale, _hscale_ne, hb_scale⟩ := exists_primitive_zmod_of_rat_M hq c_rat hc_rat_ne
  let c0 : (Fin (k * m_blk) → ℕ) → ZMod q := fun u => (b_int u : ZMod q)
  have hc0_van : ∀ j : Fin (k * m_blk) → ℕ, ∑ idx : Fin (k * m_blk), j idx < D + k * q →
      InArc (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) 0 δ →
      evalBinomM (k * m_blk) D q c0 j = 0 := fun j hj harc => by
    have hP0 : MvPolynomial.eval (fun idx => (j idx : ℚ)) P = 0 :=
      hvan_all j (mem_simplexR.mpr hj) (fract_le_of_inArc_zero hδ_lt1 harc)
    have hsum_q : ((∑ u ∈ simplexR (k * m_blk) D, b_int u * ∏ idx : Fin (k * m_blk), ((j idx).choose (u idx) : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast
      calc ∑ u ∈ simplexR (k * m_blk) D, (b_int u : ℚ) * ∏ idx : Fin (k * m_blk), ((j idx).choose (u idx) : ℚ)
          = ∑ u ∈ simplexR (k * m_blk) D, (scale * c_rat u) * ∏ idx : Fin (k * m_blk), ((j idx).choose (u idx) : ℚ) :=
            Finset.sum_congr rfl fun u hu => by rw [hb_scale u hu]
        _ = scale * ∑ u ∈ simplexR (k * m_blk) D, c_rat u * ∏ idx : Fin (k * m_blk), ((j idx).choose (u idx) : ℚ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
        _ = scale * MvPolynomial.eval (fun idx => (j idx : ℚ)) P := by rw [hc_rat_eval j]
        _ = 0 := by rw [hP0, mul_zero]
    have hsum_int : ∑ u ∈ simplexR (k * m_blk) D, b_int u * ∏ idx : Fin (k * m_blk), ((j idx).choose (u idx) : ℤ) = 0 := by
      exact_mod_cast hsum_q
    have hcast := congrArg (Int.cast (R := ZMod q)) hsum_int
    simpa only [evalBinomM, c0, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_zero] using hcast
  -- Induction on `steps = 0, 1, ..., k` eliminating blocks `k - 1, k - 2, ..., k - steps`!
  have hind : ∀ (steps : ℕ), steps ≤ k →
      ∃ (c_s : (Fin (k * m_blk) → ℕ) → ZMod q) (D_s : ℕ) (a_s w_s : ℝ),
        D_s ≤ D ∧
        (∃ u, c_s u ≠ 0) ∧
        (∀ u, c_s u ≠ 0 → ∑ idx : Fin (k * m_blk), u idx < D_s) ∧
        (∀ u, c_s u ≠ 0 → ∀ (i' : Fin k), k - steps ≤ i'.val → ∀ t : Fin m_blk, u (blkIdx i' t) < q) ∧
        (if h0 : steps = 0 then δ ≤ w_s else ρ ⟨k - steps, by omega⟩ ≤ w_s) ∧
        (∀ j : Fin (k * m_blk) → ℕ, ∑ idx : Fin (k * m_blk), j idx < D_s + (k - steps) * q →
          InArc (∑ idx : Fin (k * m_blk), ξ idx * (j idx : ℝ)) a_s w_s →
          evalBinomM (k * m_blk) D q c_s j = 0) := by
    intro steps; induction steps with
    | zero =>
      intro _
      obtain ⟨u0, hu0D, hu0nz⟩ := hb_nz
      refine ⟨c0, D, 0, δ, le_rfl, ⟨u0, hu0nz⟩, ?_, ?_, by simp, ?_⟩
      · intro u hu; by_contra hge; exact hu (by dsimp only [c0]; rw [hb_supp u (by rwa [mem_simplexR]), Int.cast_zero])
      · intro u _ i' hi'; omega
      · simpa only [Nat.sub_zero] using hc0_van
    | succ s ih =>
      intro hs_le
      obtain ⟨c_s, D_s, a_s, w_s, hDs_le, hcs_nz, hcs_deg, hcs_prev, hw_s, hcs_van⟩ := ih (by omega)
      have hDs_pos : 1 ≤ D_s := by obtain ⟨u0, hu0⟩ := hcs_nz; have := hcs_deg u0 hu0; omega
      set i_cur : Fin k := ⟨k - (s + 1), by omega⟩
      have hstep_cur : (((D_s - 1) / q + 1 : ℕ) : ℝ) * Δ i_cur ≤ w_s / 2 := by
        have hdiv_mono : (((D_s - 1) / q + 1 : ℕ) : ℝ) ≤ (((D - 1) / q + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right (by omega : D_s - 1 ≤ D - 1)) 1
        have h1 : (((D_s - 1) / q + 1 : ℕ) : ℝ) * Δ i_cur ≤ (((D - 1) / q + 1 : ℕ) : ℝ) * Δ i_cur :=
          mul_le_mul_of_nonneg_right hdiv_mono (hΔ_pos i_cur).le
        by_cases hs0 : s = 0
        · rw [dif_pos hs0] at hw_s
          have hi_eq : i_cur = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only [i_cur]; omega)
          rw [hi_eq] at h1 ⊢; linarith only [h1, hstep_last, hw_s]
        · rw [dif_neg hs0] at hw_s
          have hi_succ : (⟨i_cur.val + 1, by dsimp only [i_cur]; omega⟩ : Fin k) = ⟨k - s, by omega⟩ :=
            Fin.ext (by dsimp only [i_cur]; omega)
          have h2 := hstep_link i_cur (by dsimp only [i_cur]; omega)
          rw [hi_succ] at h2; linarith only [h1, h2, hw_s]
      have hc_eq_eval : ∀ (f : (Fin (k * m_blk) → ℕ) → ZMod q),
          (∀ u, f u ≠ 0 → ∑ idx : Fin (k * m_blk), u idx < D_s) →
          ∀ j, evalBinomM (k * m_blk) D_s q f j = evalBinomM (k * m_blk) D q f j := fun f hfD j => by
        dsimp only [evalBinomM]
        refine Finset.sum_subset (fun u hu => mem_simplexR.mpr (lt_of_lt_of_le (mem_simplexR.mp hu) hDs_le)) fun u _ hnot => ?_
        have h0 : f u = 0 := by by_contra hne; exact hnot (mem_simplexR.mpr (hfD u hne))
        rw [h0, zero_mul]
      have hks_eq : k - s = (k - (s + 1)) + 1 := by omega
      obtain ⟨c', M_i, a', w', hc'_nz, hc'_deg, hc'_prev, hw'_ge, hc'_van⟩ :=
        eliminate_and_amplify_block (D := D_s) (B_rem := k - (s + 1)) hq ξ i_cur (ρ i_cur) (Δ i_cur)
          (hΔ_pos i_cur) hm (hα_lo i_cur) (hα_mono i_cur) (hα_gap i_cur) (hα_hi i_cur)
          hstep_cur c_s hcs_nz hcs_deg
          (fun u hu i' hi' t => hcs_prev u hu i' (by dsimp only [i_cur] at hi'; omega) t)
          (fun j hj harc => by
            rw [hc_eq_eval c_s hcs_deg j]
            exact hcs_van j (by rw [hks_eq]; exact hj) harc)
      have hMi_q_le : M_i * q ≤ D_s := by obtain ⟨u0, hu0⟩ := hc'_nz; have := hc'_deg u0 hu0; omega
      refine ⟨c', D_s - M_i * q, a', w', by omega, hc'_nz,
        fun u hu => by have := hc'_deg u hu; omega,
        fun u hu i' hi' t => hc'_prev u hu i' (by dsimp only [i_cur]; omega) t,
        by rw [dif_neg (by omega)]; exact hw'_ge, ?_⟩
      intro j hj harc
      rw [← hc_eq_eval c' (fun u hu => by have := hc'_deg u hu; omega) j]
      exact hc'_van j (by omega) harc
  obtain ⟨c_fin, D_fin, a_fin, w_fin, hDfin_le, hcfin_nz, hcfin_deg, _hcfin_prev, hw_fin, hcfin_van⟩ := hind k le_rfl
  rw [dif_neg (by omega)] at hw_fin
  have h1_le_wfin : 1 ≤ w_fin := by
    have hk0 : (⟨k - k, by omega⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext (by simp)
    rw [hk0] at hw_fin; exact le_trans hρ0 hw_fin
  -- Pick minimal-degree nonzero `u_min` in `supp(c_fin)` → `evalBinomM c_fin u_min = c_fin u_min ≠ 0`, contradiction!
  let suppF := (simplexR (k * m_blk) D).filter (fun u => c_fin u ≠ 0)
  have hsuppF_ne : suppF.Nonempty := by
    obtain ⟨u0, hu0⟩ := hcfin_nz
    exact ⟨u0, Finset.mem_filter.mpr ⟨mem_simplexR.mpr (lt_of_lt_of_le (hcfin_deg u0 hu0) hDfin_le), hu0⟩⟩
  obtain ⟨u_min, humin_mem, humin_min⟩ :=
    Finset.exists_min_image suppF (fun u => ∑ idx : Fin (k * m_blk), u idx) hsuppF_ne
  have hc_umin : c_fin u_min ≠ 0 := (Finset.mem_filter.mp humin_mem).2
  have hev0 : evalBinomM (k * m_blk) D q c_fin u_min = 0 :=
    hcfin_van u_min (by simp only [Nat.sub_self, zero_mul, add_zero]; exact hcfin_deg u_min hc_umin)
      (inArc_of_one_le h1_le_wfin)
  have hev_self : evalBinomM (k * m_blk) D q c_fin u_min = c_fin u_min := by
    dsimp only [evalBinomM]
    have hterm : ∀ u ∈ simplexR (k * m_blk) D,
        c_fin u * ∏ idx : Fin (k * m_blk), ((u_min idx).choose (u idx) : ZMod q) =
          if u = u_min then c_fin u_min else 0 := fun u huD => by
      split_ifs with hu
      · subst hu; simp [Nat.choose_self]
      · by_cases hcu : c_fin u = 0
        · simp [hcu]
        · have hge : ∑ idx : Fin (k * m_blk), u_min idx ≤ ∑ idx : Fin (k * m_blk), u idx :=
            humin_min u (Finset.mem_filter.mpr ⟨huD, hcu⟩)
          have hex : ∃ idx : Fin (k * m_blk), u_min idx < u idx := by
            by_contra hle; push Not at hle
            apply hu; funext idx; by_contra hne
            have hlt : u idx < u_min idx := lt_of_le_of_ne (hle idx) hne
            have := Finset.sum_lt_sum (fun s _ => hle s) ⟨idx, Finset.mem_univ _, hlt⟩
            omega
          obtain ⟨idx, hidx⟩ := hex
          have hprod0 : ∏ s : Fin (k * m_blk), ((u_min s).choose (u s) : ZMod q) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ idx) (by rw [Nat.choose_eq_zero_of_lt hidx, Nat.cast_zero])
          rw [hprod0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_filter.mp humin_mem).1]
  exact hc_umin (hev_self.symm.trans hev0)

/-! ## Section 2: 다중 스케일 계단식 루카스 기반 가중 소수 소거 (`kill_at_weighted_prime_sharp`) -/

private lemma one_lt_log_three_sharp : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_lt_one_sharp : Real.log 2 < (1 : ℝ) := by
  have h : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have h1 := Real.log_lt_log (by norm_num) h
  rwa [Real.log_exp] at h1

private lemma log2R_gt_one_sharp (x : ℝ) : 1 < log2R x :=
  lt_of_lt_of_le one_lt_log_three_sharp (Real.log_le_log (by norm_num) (le_max_left 3 _))

private lemma log3R_gt_one_sharp (x : ℝ) : 1 < log3R x :=
  lt_of_lt_of_le one_lt_log_three_sharp (Real.log_le_log (by norm_num) (le_max_left 3 _))

private lemma log_le_half_self_sharp {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  linarith only [h1, log_two_lt_one_sharp]

private lemma log_le_sqrt_self_sharp {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 := log_le_half_self_sharp hs_pos
  rw [Real.log_sqrt hx.le] at h1
  linarith only [h1]

private lemma log_le_four_rpow_quarter_sharp {u : ℝ} (hu : 0 < u) : Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ((1 : ℝ) / 4))
  rw [Real.log_rpow hu] at h1
  linarith only [h1]

private lemma card_large_primes_le_sharp {S : Finset ℕ} {R : ℕ} {α : ℝ}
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

set_option maxHeartbeats 1600000 in
/-- **핵심 보조정리 62.2 (`kill_at_weighted_prime_sharp` — 다중 스케일 계단식 루카스 소거)**:
가중 비둘기집으로 선택된 우세 소인수 $p \mid z$ ($\frac{\log p}{\log R} \le \frac{2}{5} \gamma_p$, $p > R^{\varepsilon/8}$)에
$k_{\text{sc}} = \lceil\log_2(256/\varepsilon)\rceil$개의 기하 스케일 블록을 적용하여
총 차원 $r = k_{\text{sc}} \cdot m_{\text{blk}} = O((\log(1/\varepsilon))^2 / \varepsilon)$만으로 모순을 도출한다! -/
private lemma kill_at_weighted_prime_sharp
    {x y z R p : ℕ} {ε H : ℝ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (hR_eq : R = rad (x * y * z))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hH_pos : 0 < H)
    (hx_le_H : Real.log (x : ℝ) ≤ H) (hy_le_H : Real.log (y : ℝ) ≤ H) (hz_le_H : Real.log (z : ℝ) ≤ H)
    (hgap_x : H - Real.log (x : ℝ) ≤ (R : ℝ) ^ (ε / 16))
    (hgap_y : H - Real.log (y : ℝ) ≤ (R : ℝ) ^ (ε / 16))
    (hsmooth : ∑ q ∈ (x * y * z).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
        ((x * y * z).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R : ℝ) ^ (ε / 4))
    (hp_mem : p ∈ z.primeFactors)
    (hp_big : (R : ℝ) ^ (ε / 8) < (p : ℝ))
    (hp_weighted : Real.log (p : ℝ) / Real.log (R : ℝ) ≤ (2 / 5) * (((z.factorization p : ℝ) * Real.log (p : ℝ)) / H))
    (hH_big : (R : ℝ) ^ ε < H)
    (hR_ge2 : (2 : ℝ) ≤ (R : ℝ))
    (hR_thresh :
      let γ : ℝ := ((z.factorization p : ℝ) * Real.log (p : ℝ)) / H
      let τ : ℝ := min (1 / 2) (ε / (2 * γ))
      let δ : ℝ := (τ / 5) * γ
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / ε⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / τ⌉₊
      let η : ℝ := τ / 80
      let M_bud : ℝ := (τ * γ) / 200
      let m_blk : ℕ := 128 * K_step
      let r : ℕ := k_sc * m_blk
      let N_buck : ℕ := 2 ^ k_sc * m_blk
      let M_fejer : ℕ := 32 * N_buck ^ 2
      let B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      let C_eX : ℝ := 32 * (K_step : ℝ) / (ε * γ)
      let C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
      let C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
      max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) ∧
      30 / M_bud ≤ (R : ℝ) ^ (ε / 12) ∧
      (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) ∧
      (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε ∧
      (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε ∧
      (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) ∧
      C_pig ≤ (R : ℝ) ^ (ε / 30) ∧
      (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) ∧
      C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) ∧
      H ≤ (R : ℝ)) :
    False := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_ge2]
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith only [hR_ge2])
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set m : ℕ := z.factorization p
  have hm_pos : 1 ≤ m := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
  set γ : ℝ := ((m : ℝ) * Real.log (p : ℝ)) / H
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
  have hγ_le1 : γ ≤ 1 := by
    dsimp only [γ]; rw [div_le_one hH_pos]
    have hpm_le_z : p ^ m ≤ z := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd z p)
    have h1 := Real.log_le_log (pow_pos hp_rpos m) (by exact_mod_cast hpm_le_z : (p : ℝ) ^ m ≤ (z : ℝ))
    rw [Real.log_pow] at h1; exact le_trans h1 hz_le_H
  have hγ_ge : (5 / 16) * ε ≤ γ := by
    have h1 : ε / 8 ≤ Real.log (p : ℝ) / Real.log (R : ℝ) := (le_div_iff₀ hlogR_pos).mpr hlogp_ge
    have h2 : ε / 8 ≤ (2 / 5) * γ := le_trans h1 hp_weighted
    linarith only [h2]
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  set τ : ℝ := min (1 / 2) (ε / (2 * γ))
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_le_frac : τ ≤ ε / (2 * γ) := min_le_right _ _
  have hτ_ge_eps2 : ε / 2 ≤ τ := by
    refine le_min (by linarith only [hε_le]) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hγ_le1, hε_pos]
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge_eps2
  set δ : ℝ := (τ / 5) * γ
  have hδ_ge_lin : ε / 32 ≤ δ := by
    dsimp only [δ]
    by_cases hcase : ε / (2 * γ) ≤ 1 / 2
    · rw [show τ = ε / (2 * γ) from min_eq_right hcase]
      have hrew : (ε / (2 * γ) / 5) * γ = ε / 10 := by field_simp [hγ_pos.ne']; ring
      linarith only [hrew, hε_pos]
    · push Not at hcase
      rw [show τ = 1 / 2 from min_eq_left hcase.le]
      linarith only [hγ_ge]
  set k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / ε⌉₊ + 1))
  set K_step : ℕ := ⌈40 * (k_sc : ℝ) / τ⌉₊
  set η : ℝ := τ / 80
  set M_bud : ℝ := (τ * γ) / 200
  set m_blk : ℕ := 128 * K_step
  set r : ℕ := k_sc * m_blk
  set N_buck : ℕ := 2 ^ k_sc * m_blk
  set M_fejer : ℕ := 32 * N_buck ^ 2
  set B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 32 * (K_step : ℝ) / (ε * γ)
  set C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
  set C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
  rcases hR_thresh with ⟨hR_log_big, hRt1, hRt2, hRt3, hRt4, hRt5, hRt6, hRt7, hRt8, hR_H_le⟩
  change max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) at hR_log_big
  change 30 / M_bud ≤ (R : ℝ) ^ (ε / 12) at hRt1
  change (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) at hRt2
  change (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε at hRt3
  change (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε at hRt4
  change C_pig ≤ (R : ℝ) ^ (ε / 30) at hRt6
  change (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) at hRt7
  change C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) at hRt8
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; nlinarith only [hτ_le_half, hτ_pos, hγ_le1, hγ_pos]
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 160 := by dsimp only [η]; linarith only [hτ_le_half]
  have hMbud_pos : 0 < M_bud := by positivity
  have hk_pos : 1 ≤ k_sc := le_max_left _ _
  have hK_ge_real : 40 * (k_sc : ℝ) / τ ≤ (K_step : ℝ) := Nat.le_ceil _
  have hK_ge80 : (80 : ℝ) ≤ (K_step : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
    have h1 : (80 : ℝ) ≤ 40 * (k_sc : ℝ) / τ := by
      rw [le_div_iff₀ hτ_pos]; nlinarith only [hτ_le_half, hk1, hτ_pos]
    exact le_trans h1 hK_ge_real
  have hK_pos : 1 ≤ K_step := by
    have h1 : (1 : ℝ) ≤ (K_step : ℝ) := by linarith only [hK_ge80]
    exact_mod_cast h1
  have hmblk_pos : 1 ≤ m_blk := by dsimp only [m_blk]; omega
  have hr_ge2 : 2 ≤ r := by dsimp only [r, m_blk]; nlinarith only [hk_pos, hK_pos]
  have hr_ge1 : 1 ≤ r := by omega
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_ge1
  have hNbuck_ge2 : 2 ≤ N_buck := by
    have h2k : 2 ≤ 2 ^ k_sc := Nat.le_self_pow (by omega) 2
    dsimp only [N_buck]; nlinarith only [h2k, hmblk_pos]
  have hB_pos : 1 ≤ B_const := le_max_left _ _
  have hCNK_ge1 : 1 ≤ C_NK := by dsimp only [C_NK]; linarith [pow_nonneg (show (0 : ℝ) ≤ 16 * (r : ℝ) / η by positivity) r]
  have hlogR_ge_1000 : 1000 / ε ≤ Real.log (R : ℝ) := le_trans (le_max_left _ _) hR_log_big
  have hlogR_ge1 : 1 ≤ Real.log (R : ℝ) := by
    have : (1 : ℝ) ≤ 1000 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
    linarith only [hlogR_ge_1000, this]
  have hp_tau_le_R5 : (p : ℝ) ^ τ ≤ (R : ℝ) ^ (ε / 5) := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hp_rpos τ) (Real.rpow_pos_of_pos hR_pos _),
        Real.log_rpow hp_rpos, Real.log_rpow hR_pos]
    have hlogp_wt : Real.log (p : ℝ) ≤ (2 / 5) * γ * Real.log (R : ℝ) := (div_le_iff₀ hlogR_pos).mp hp_weighted
    calc τ * Real.log (p : ℝ)
        ≤ (ε / (2 * γ)) * ((2 / 5) * γ * Real.log (R : ℝ)) :=
          mul_le_mul hτ_le_frac hlogp_wt hlogp_pos.le (by positivity)
      _ = (ε / 5) * Real.log (R : ℝ) := by field_simp [hγ_pos.ne']
  have hm_ge_raw : γ * H / Real.log (R : ℝ) ≤ (m : ℝ) := by
    have h1 : γ * H = (m : ℝ) * Real.log (p : ℝ) := by dsimp only [γ]; field_simp [hH_pos.ne']
    rw [div_le_iff₀ hlogR_pos]
    exact le_trans h1.le (mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg m))
  have hm_le_raw : (m : ℝ) ≤ (8 / ε) * (H / Real.log (R : ℝ)) := by
    have h1 : (m : ℝ) * ((ε / 8) * Real.log (R : ℝ)) ≤ H :=
      le_trans (mul_le_mul_of_nonneg_left hlogp_ge (Nat.cast_nonneg m)) ((div_le_one hH_pos).mp hγ_le1)
    have h3 : (m : ℝ) ≤ H / ((ε / 8) * Real.log (R : ℝ)) := (le_div_iff₀ (by positivity)).mpr h1
    have h4 : H / ((ε / 8) * Real.log (R : ℝ)) = (8 / ε) * (H / Real.log (R : ℝ)) := by
      field_simp [hε_pos.ne', hlogR_pos.ne']
    linarith only [h3, h4]
  have hm_big : 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η ≤ (m : ℝ) := by
    have h1 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) * Real.log (R : ℝ) =
        γ * ((10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ)) * Real.log (R : ℝ)) := by
      field_simp [hγ_pos.ne', hη_pos.ne']
    have h2 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) * Real.log (R : ℝ) ≤ γ * H := by
      rw [h1]; exact mul_le_mul_of_nonneg_left (le_trans hRt4 hH_big.le) hγ_pos.le
    exact le_trans ((le_div_iff₀ hlogR_pos).mpr h2) hm_ge_raw
  -- Split `x`, `y` into smooth (`≤ R^(ε/8)`) and large (`> R^(ε/8)`) primes:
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
  have hlog_a0b0_le : Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ (R : ℝ) ^ (ε / 4) := by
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
    have h1 := card_large_primes_le_sharp hR_ge2 (by positivity : (0 : ℝ) < ε / 8) hPxy_prod_le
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
    have herr_le : 2 * (R : ℝ) ^ (ε / 16) + (R : ℝ) ^ (ε / 4) ≤ H := by
      have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      have hmb : M_bud ≤ 1 := by dsimp only [M_bud]; nlinarith only [hτ_le_half, hτ_pos, hγ_le1, hγ_pos]
      have h3le : (3 : ℝ) ≤ (R : ℝ) ^ (ε / 12) := le_trans (by
        have : (1 : ℝ) ≤ 10 / M_bud := (one_le_div hMbud_pos).mpr (by linarith only [hmb])
        linarith only [this, show 30 / M_bud = 3 * (10 / M_bud) by ring]) hRt1
      have h3 : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) ≤ (R : ℝ) ^ ε := by
        rw [← Real.rpow_add hR_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
      calc 2 * (R : ℝ) ^ (ε / 16) + (R : ℝ) ^ (ε / 4)
          ≤ 3 * (R : ℝ) ^ (ε / 4) := by linarith only [h1]
        _ ≤ (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_right h3le (by positivity)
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
  set D₁ : ℕ := max 1 ⌈η * (m : ℝ) / 4⌉₊
  have hD1_pos : 1 ≤ D₁ := le_max_left _ _
  set D₀ : ℕ := m + D₁
  set D_tot : ℕ := D₀ + D₁
  have hD1_ge_2r : 2 * (r : ℝ) ≤ (D₁ : ℝ) := by
    have h1 : η * (m : ℝ) / 4 ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈η * (m : ℝ) / 4⌉₊)
    have h2 : 250 * (r : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      nlinarith only [hm1, hsimp, hK_ge80, hr_rpos]
    linarith only [h1, h2, hr_rpos]
  have hD1_le : (D₁ : ℝ) ≤ η * (m : ℝ) / 2 := by
    have h2 : (1 : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      nlinarith only [hm1, hsimp, hK_ge80, hr1]
    have hceil_ge1 : 1 ≤ ⌈η * (m : ℝ) / 4⌉₊ := by exact_mod_cast le_trans h2 (Nat.le_ceil _)
    rw [show D₁ = ⌈η * (m : ℝ) / 4⌉₊ from max_eq_right hceil_ge1]
    have h1 : (⌈η * (m : ℝ) / 4⌉₊ : ℝ) ≤ η * (m : ℝ) / 4 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hDtot_le : (D_tot : ℝ) ≤ (1 + η) * (m : ℝ) := by dsimp only [D_tot, D₀]; push_cast; linarith only [hD1_le]
  set X : ℕ := D_tot / K_step
  have hX_ge_1e6 : 10 ^ 6 ≤ X := by
    have hDtot_ge : (10 ^ 6 : ℝ) * (K_step : ℝ) ≤ (D_tot : ℝ) := by
      have hm1 : (10 ^ 6 : ℝ) * (K_step : ℝ) ≤ (m : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
        have hmul : (10 ^ 6 : ℝ) * (K_step : ℝ) ≤ 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η := by
          rw [le_div_iff₀ hη_pos]; nlinarith only [hK_ge80, hr1, hη_pos, hη_le]
        exact le_trans hmul hm_big
      have hle : (m : ℝ) ≤ (D_tot : ℝ) := by
        dsimp only [D_tot, D₀]; push_cast
        have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg D₁
        linarith only [hD1_nn]
      exact le_trans hm1 hle
    have hnat : 10 ^ 6 * K_step ≤ D_tot := by exact_mod_cast hDtot_ge
    exact (Nat.le_div_iff_mul_le (by omega : 0 < K_step)).mpr hnat
  have hX_ge_div2K : (γ / (2 * (K_step : ℝ))) * (H / Real.log (R : ℝ)) ≤ (X : ℝ) := by
    have hdiv_add : D_tot ≤ K_step * X + K_step := by
      have h1 := Nat.div_add_mod D_tot K_step
      have h2 := Nat.mod_lt D_tot (by omega : 0 < K_step)
      change K_step * X + D_tot % K_step = D_tot at h1
      omega
    have hr1 : (D_tot : ℝ) ≤ (K_step : ℝ) * (X : ℝ) + (K_step : ℝ) := by exact_mod_cast hdiv_add
    have hK_le : (K_step : ℝ) ≤ (K_step : ℝ) * (X : ℝ) := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      nlinarith only [hK_ge80, hX1]
    have hD_le_2KX : (D_tot : ℝ) ≤ 2 * (K_step : ℝ) * (X : ℝ) := by linarith only [hr1, hK_le]
    have hm_le_D : (m : ℝ) ≤ (D_tot : ℝ) := by
      dsimp only [D_tot, D₀]; push_cast
      have hD1_nn : (0 : ℝ) ≤ (D₁ : ℝ) := Nat.cast_nonneg D₁
      linarith only [hD1_nn]
    have h1 : γ * (H / Real.log (R : ℝ)) ≤ 2 * (K_step : ℝ) * (X : ℝ) := by
      calc γ * (H / Real.log (R : ℝ)) = γ * H / Real.log (R : ℝ) := by ring
        _ ≤ (m : ℝ) := hm_ge_raw
        _ ≤ (D_tot : ℝ) := hm_le_D
        _ ≤ 2 * (K_step : ℝ) * (X : ℝ) := hD_le_2KX
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (K_step : ℝ))
    have hsimp : (2 * (K_step : ℝ) * (X : ℝ)) / (2 * (K_step : ℝ)) = (X : ℝ) := by
      have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge80]
      field_simp [hK_ne]
    linarith only [h2, hsimp, show γ * (H / Real.log (R : ℝ)) / (2 * (K_step : ℝ)) =
      (γ / (2 * (K_step : ℝ))) * (H / Real.log (R : ℝ)) by ring]
  have he0_le_CeX : (e₀ : ℝ) ≤ C_eX * (X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hX_ge_div2K (show (0 : ℝ) ≤ C_eX by positivity)
    have hsimp : C_eX * ((γ / (2 * (K_step : ℝ))) * (H / Real.log (R : ℝ))) = (16 / ε) * (H / Real.log (R : ℝ)) := by
      have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge80]
      dsimp only [C_eX]; field_simp [hK_ne, hε_pos.ne', hγ_pos.ne']; ring
    linarith only [he0_le, h1, hsimp]
  set Q : ℕ := ⌊(p : ℝ) ^ (1 - τ)⌋₊
  have hp_pow_tau : (8 : ℝ) ≤ (p : ℝ) ^ τ := by
    have h1 : (R : ℝ) ^ (ε ^ 2 / 16) = ((R : ℝ) ^ (ε / 8)) ^ (ε / 2) := by
      rw [← Real.rpow_mul hR_pos.le]; congr 1; ring
    have h2 : ((R : ℝ) ^ (ε / 8)) ^ (ε / 2) ≤ (p : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) hp_big.le (by positivity)
    have h3 : (p : ℝ) ^ (ε / 2) ≤ (p : ℝ) ^ τ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) hτ_ge_eps2
    linarith only [hRt5, h1, h2, h3]
  have hp_pow_main : (8 : ℝ) ≤ (p : ℝ) ^ (1 - τ) := by
    have h1 : (p : ℝ) ^ τ ≤ (p : ℝ) ^ (1 - τ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith only [hτ_le_half])
    exact le_trans hp_pow_tau h1
  have hQ_ge7 : 7 ≤ Q := by
    have h1 : (7 : ℝ) ≤ (p : ℝ) ^ (1 - τ) - 1 := by linarith only [hp_pow_main]
    have h2 : (p : ℝ) ^ (1 - τ) - 1 < (Q : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - τ)); linarith only [this]
    exact_mod_cast (lt_of_le_of_lt h1 h2).le
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_le_rpow : (Q : ℝ) ≤ (p : ℝ) ^ (1 - τ) := Nat.floor_le (by positivity)
  have hQ_lt_p : Q < p := by
    have hprod : (p : ℝ) ^ (1 - τ) * (p : ℝ) ^ τ = (p : ℝ) := by rw [← Real.rpow_add hp_rpos]; simp
    exact_mod_cast (by nlinarith only [hQ_le_rpow, hprod, hp_pow_tau, hp_pow_main] : (Q : ℝ) < (p : ℝ))
  have hlogQ_le : Real.log (Q : ℝ) ≤ (1 - τ) * Real.log (p : ℝ) := by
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
  set U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)⌉₊ + 2
  have hU_le_R3 : (U_cnt : ℝ) ≤ (R : ℝ) ^ (ε / 3) := by
    have h1 : (U_cnt : ℝ) ≤ 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 3 := by
      dsimp only [U_cnt]; push_cast
      have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) by positivity)).le
      linarith only [this]
    have hpow_add : (R : ℝ) ^ (ε / 10) * (R : ℝ) ^ (ε / 5) = (R : ℝ) ^ (3 * ε / 10) := by
      rw [← Real.rpow_add hR_pos]; congr 1; ring
    have hpow_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ (3 * ε / 10) := Real.one_le_rpow (by linarith only [hR_ge2]) (by positivity)
    have h2 : 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) ≤
        64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (R : ℝ) ^ (3 * ε / 10) := by
      calc 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)
          ≤ 32 * (2 * (R : ℝ) ^ (ε / 10)) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) := by
            have hnn : 0 ≤ (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) := by positivity
            nlinarith only [hNfib_le, hnn]
        _ = 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * ((R : ℝ) ^ (ε / 10) * (R : ℝ) ^ (ε / 5)) := by ring
        _ = 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (R : ℝ) ^ (3 * ε / 10) := by rw [hpow_add]
    have h3 : (U_cnt : ℝ) ≤ C_pig * (R : ℝ) ^ (3 * ε / 10) := by
      dsimp only [C_pig]; nlinarith only [h1, h2, hpow_ge1]
    calc (U_cnt : ℝ) ≤ C_pig * (R : ℝ) ^ (3 * ε / 10) := h3
      _ ≤ (R : ℝ) ^ (ε / 30) * (R : ℝ) ^ (3 * ε / 10) := mul_le_mul_of_nonneg_right hRt6 (by positivity)
      _ = (R : ℝ) ^ (ε / 3) := by rw [← Real.rpow_add hR_pos]; congr 1; ring
  have hpigeon : N_fib * ((p - 1) * B_const ^ (s - 1)) < U_cnt * ((Q - Q / 2 + 1) / 2) := by
    have hQ4 : (p : ℝ) ^ (1 - τ) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
      have hnat : Q ≤ 4 * ((Q - Q / 2 + 1) / 2) := by omega
      have hr1 : (Q : ℝ) ≤ 4 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hQ_gt : (p : ℝ) ^ (1 - τ) / 2 ≤ (Q : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ (1 - τ)); linarith only [hlt, hp_pow_main]
      linarith only [hQ_gt, hr1]
    have hp_le : (p : ℝ) ≤ 8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (R : ℝ) ^ (ε / 5) := by
      have hprod : (p : ℝ) = (p : ℝ) ^ (1 - τ) * (p : ℝ) ^ τ := by rw [← Real.rpow_add hp_rpos]; simp
      rw [hprod]; exact mul_le_mul hQ4 hp_tau_le_R5 (by positivity) (by positivity)
    have hB_mono : (B_const : ℝ) ^ (s - 1) ≤ (B_const : ℝ) ^ (⌈8 / ε⌉₊) :=
      pow_le_pow_right₀ (by exact_mod_cast hB_pos) hs_le_ceil
    have hU_gt : 32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) < (U_cnt : ℝ) := by
      dsimp only [U_cnt]; push_cast
      have := Nat.le_ceil (32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊))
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
        _ ≤ (N_fib : ℝ) * ((8 * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) * (R : ℝ) ^ (ε / 5)) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp_le (by positivity)) (Nat.cast_nonneg _)
        _ = (8 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by ring
        _ ≤ (32 * (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊)) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by
            have hnn : 0 ≤ (N_fib : ℝ) * (R : ℝ) ^ (ε / 5) * (B_const : ℝ) ^ (⌈8 / ε⌉₊) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := by positivity
            linarith only [hnn]
        _ < (U_cnt : ℝ) * (((Q - Q / 2 + 1) / 2 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hU_gt hQdiv_pos
    exact_mod_cast hr_lt
  obtain ⟨H_fib, d₀, v_fib, d_fib, hHfib_ne, hHfib_card, hHfib_sub, hd0_lo, hd0_hi, hd_Icc_fib,
      _hv_k0_fib, hbuck_fib, hβ_fib⟩ :=
    exists_collision_fiber_subexp hs_pos hp hq_prime hq_inj hq_ne_p hσ_fn he_pos
      hB_pos hQ_ge2 hQ_lt_p hNfib_pos hpigeon
  have hMU_lt : 2 * M_fejer * U_cnt < e₀ := by
    have h1 : (2 * (M_fejer : ℝ)) * ((8 / ε) * Real.log (R : ℝ)) < (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 < (16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) := by positivity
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
        have hX_le_D : (X : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast Nat.div_le_self D_tot K_step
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
  -- Hit all `N_buck = 2^k_sc * m_blk` uniform buckets via Fejér, then cherry-pick the `r = k_sc * m_blk` multi-scale slots!
  obtain ⟨q_aux, hqaux_mem, hqaux_hit⟩ :=
    exists_prime_hit_all_buckets hNbuck_ge2 he0_pos hX_ge_1e6 H_fib hHfib_ne hHfib_sub hMU_lt hN_big_fejer
  have hqaux_pr : q_aux.Prime := (Finset.mem_filter.mp hqaux_mem).2
  have hqaux_Icc : X / 16 + 1 ≤ q_aux ∧ q_aux ≤ X := Finset.mem_Icc.mp (Finset.mem_filter.mp hqaux_mem).1
  choose h_buck hh_buck_mem hh_buck_lo hh_buck_hi using hqaux_hit
  let pickBuck : Fin (k_sc * m_blk) → Fin N_buck := fun idx =>
    ⟨2 ^ (k_sc - idx.val / m_blk) * (idx.val % m_blk), by
      have hdiv : idx.val / m_blk < k_sc := (Nat.div_lt_iff_lt_mul (by omega : 0 < m_blk)).mpr (by simpa only [mul_comm] using idx.isLt)
      have hmod : idx.val % m_blk < m_blk := Nat.mod_lt idx.val (by omega)
      have hpow_le : 2 ^ (k_sc - idx.val / m_blk) ≤ 2 ^ k_sc := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      have hpow_pos : 0 < 2 ^ (k_sc - idx.val / m_blk) := Nat.pos_of_ne_zero (by positivity)
      calc 2 ^ (k_sc - idx.val / m_blk) * (idx.val % m_blk)
          < 2 ^ (k_sc - idx.val / m_blk) * m_blk := Nat.mul_lt_mul_of_pos_left hmod hpow_pos
        _ ≤ 2 ^ k_sc * m_blk := Nat.mul_le_mul_right m_blk hpow_le⟩
  have hpick_blk : ∀ (i : Fin k_sc) (t : Fin m_blk),
      (pickBuck (blkIdx i t)).val = 2 ^ (k_sc - i.val) * t.val := fun i t => by
    dsimp only [pickBuck, blkIdx]
    have hm_pos' : 0 < m_blk := by omega
    have hdiv : (i.val * m_blk + t.val) / m_blk = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos', Nat.div_eq_of_lt t.isLt, zero_add]
    have hmod : (i.val * m_blk + t.val) % m_blk = t.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
    rw [hdiv, hmod]
  let h_sel : Fin r → ℕ := fun idx => h_buck (pickBuck idx)
  have hh_sel_mem : ∀ idx : Fin r, h_sel idx ∈ H_fib := fun idx => hh_buck_mem (pickBuck idx)
  set L : ℕ := D_tot + k_sc * q_aux + 1
  have hL_ge2 : 2 ≤ L := by omega
  have hξ_max_le_R2 : (U_cnt : ℝ) / (e₀ : ℝ) ≤ (R : ℝ) ^ (-(ε / 2)) := by
    have h1 : (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 ≤ (2 * (M_fejer : ℝ) + 16 / (ε * δ)) * (8 / ε) * Real.log (R : ℝ) := by positivity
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
  have hξ_max_le_δhalf : (U_cnt : ℝ) / (e₀ : ℝ) ≤ δ / 2 := by
    have h1 : (2 / δ) * ((8 / ε) * Real.log (R : ℝ)) ≤ (R : ℝ) ^ (ε / 6) := by
      have hpos : 0 ≤ (2 * (M_fejer : ℝ) + 1) * (8 / ε) * Real.log (R : ℝ) := by positivity
      have h2le : 2 / δ ≤ 16 / (ε * δ) := by
        rw [div_le_div_iff₀ hδ_pos (by positivity)]
        have : 2 * ε ≤ 16 := by linarith only [hε_le]
        nlinarith only [this, hδ_pos]
      have h3 : (2 / δ) * ((8 / ε) * Real.log (R : ℝ)) ≤ (16 / (ε * δ)) * ((8 / ε) * Real.log (R : ℝ)) :=
        mul_le_mul_of_nonneg_right h2le (by positivity)
      linarith only [hRt7, hpos, h3]
    have hpow : (R : ℝ) ^ (ε / 6) * (R : ℝ) ^ (ε / 3) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    rw [div_le_iff₀ he0_rpos]
    have h2 : (U_cnt : ℝ) ≤ (δ / 2) * ((ε / 8) * H / Real.log (R : ℝ)) := by
      rw [show (δ / 2) * ((ε / 8) * H / Real.log (R : ℝ)) =
          H / ((2 / δ) * ((8 / ε) * Real.log (R : ℝ))) by field_simp [hδ_pos.ne', hε_pos.ne', hlogR_pos.ne'],
          le_div_iff₀ (by positivity)]
      calc (U_cnt : ℝ) * ((2 / δ) * ((8 / ε) * Real.log (R : ℝ)))
          ≤ (R : ℝ) ^ (ε / 3) * (R : ℝ) ^ (ε / 6) := mul_le_mul hU_le_R3 h1 (by positivity) (by positivity)
        _ ≤ (R : ℝ) ^ ε := by linarith only [hpow]
        _ ≤ H := hH_big.le
    exact le_trans h2 (mul_le_mul_of_nonneg_left he0_big (by positivity))
  -- Apply Multi-Scale Cascading Unimodular Lucas Zero-Free Theorem!
  have hpoly_zf :
      let ξ : Fin r → ℝ := fun t => (h_sel t : ℝ) / (e₀ : ℝ)
      ∀ P : MvPolynomial (Fin r) ℚ, P ≠ 0 → P.totalDegree < (m + D₁) + D₁ →
        ∃ j ∈ simplexR r (L - 1),
          Int.fract (∑ t : Fin r, ξ t * (j t : ℝ)) ≤ δ - ξ ⟨0, hr_ge1⟩ ∧
          MvPolynomial.eval (fun t => (j t : ℚ)) P ≠ 0 := by
    intro ξ P hP0 hPdeg
    have hL1 : L - 1 = D_tot + k_sc * q_aux := by dsimp only [L]; omega
    rw [hL1]
    set δ' : ℝ := δ - ξ ⟨0, hr_ge1⟩
    have hξ0_le : ξ ⟨0, hr_ge1⟩ ≤ δ / 2 := by
      have hle : ξ ⟨0, hr_ge1⟩ ≤ (U_cnt : ℝ) / (e₀ : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (hHfib_sub _ (hh_sel_mem ⟨0, hr_ge1⟩)).2) (Nat.cast_nonneg _)
      exact le_trans hle hξ_max_le_δhalf
    have hδ'_ge : δ / 2 ≤ δ' := by dsimp only [δ']; linarith only [hξ0_le]
    have hδ'_pos : 0 < δ' := lt_of_lt_of_le (by positivity) hδ'_ge
    have hδ'_lt1 : δ' < 1 := by
      have hξ0_pos : 0 < ξ ⟨0, hr_ge1⟩ :=
        div_pos (by exact_mod_cast (hHfib_sub _ (hh_sel_mem ⟨0, hr_ge1⟩)).1) (by exact_mod_cast he0_pos)
      dsimp only [δ']; linarith only [hδ_lt1, hξ0_pos]
    let ρ : Fin k_sc → ℝ := fun i => 1 / (2 : ℝ) ^ i.val
    let Δ : Fin k_sc → ℝ := fun i => 2 / ((2 : ℝ) ^ i.val * (m_blk : ℝ))
    have hdiv_le : (D_tot - 1) / q_aux + 1 ≤ 16 * K_step := by
      have h16q : X + 1 ≤ 16 * q_aux := by omega
      have hD_lt : D_tot < K_step * (X + 1) := by
        have h1 := Nat.div_add_mod D_tot K_step
        have h2 := Nat.mod_lt D_tot (by omega : 0 < K_step)
        change K_step * X + D_tot % K_step = D_tot at h1
        have hmul : K_step * (X + 1) = K_step * X + K_step := by ring
        omega
      have hD_lt_16Kq : D_tot < 16 * K_step * q_aux := by
        calc D_tot < K_step * (X + 1) := hD_lt
          _ ≤ K_step * (16 * q_aux) := Nat.mul_le_mul_left K_step h16q
          _ = 16 * K_step * q_aux := by ring
      have hq_div_lt : (D_tot - 1) / q_aux < 16 * K_step :=
        (Nat.div_lt_iff_lt_mul hqaux_pr.pos).mpr (lt_trans (by omega : D_tot - 1 < D_tot) hD_lt_16Kq)
      omega
    have hstep_gen : ∀ i : Fin k_sc,
        (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ i ≤ 1 / (4 * (2 : ℝ) ^ i.val) := fun i => by
      have hdiv_r : (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) ≤ 16 * (K_step : ℝ) := by exact_mod_cast hdiv_le
      have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge80]
      have h2_ne : (2 : ℝ) ^ i.val ≠ 0 := by positivity
      calc (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ i
          ≤ (16 * (K_step : ℝ)) * (2 / ((2 : ℝ) ^ i.val * (m_blk : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiv_r (by dsimp only [Δ]; positivity)
        _ = 1 / (4 * (2 : ℝ) ^ i.val) := by
            dsimp only [m_blk]; push_cast; field_simp [hK_ne, h2_ne]; ring
    have h2k_gt : 256 / ε < (2 : ℝ) ^ k_sc := by
      have h1 : ⌈256 / ε⌉₊ + 1 ≤ 2 ^ Nat.clog 2 (⌈256 / ε⌉₊ + 1) := Nat.le_pow_clog (by norm_num) _
      have h2 : 2 ^ Nat.clog 2 (⌈256 / ε⌉₊ + 1) ≤ 2 ^ k_sc :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _)
      have h3 : (⌈256 / ε⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ k_sc := by exact_mod_cast le_trans h1 h2
      have h4 : 256 / ε ≤ (⌈256 / ε⌉₊ : ℝ) := Nat.le_ceil _
      linarith only [h3, h4]
    have hstep_last : (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ ⟨k_sc - 1, by omega⟩ ≤ δ' / 2 := by
      have h1 := hstep_gen ⟨k_sc - 1, by omega⟩
      dsimp only at h1
      have hpow_eq : (2 : ℝ) ^ k_sc = 2 * (2 : ℝ) ^ (k_sc - 1) := by
        conv_lhs => rw [show k_sc = (k_sc - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h2 : 1 / (4 * (2 : ℝ) ^ (k_sc - 1)) ≤ ε / 512 := by
        rw [show 4 * (2 : ℝ) ^ (k_sc - 1) = 2 * (2 : ℝ) ^ k_sc by linarith only [hpow_eq],
            div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ hε_pos).mp h2k_gt
        linarith only [this]
      linarith only [h1, h2, hδ_ge_lin, hδ'_ge, hε_pos]
    have hstep_link : ∀ i : Fin k_sc, (hi : i.val + 1 < k_sc) →
        (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ i ≤ ρ ⟨i.val + 1, hi⟩ / 2 := fun i hi => by
      have h1 := hstep_gen i
      have hrew : 1 / (4 * (2 : ℝ) ^ i.val) = ρ ⟨i.val + 1, hi⟩ / 2 := by
        dsimp only [ρ]; rw [pow_succ]; ring
      linarith only [h1, hrew]
    have hqξ_eq : ∀ idx : Fin (k_sc * m_blk),
        (q_aux : ℝ) * ξ idx = (q_aux : ℝ) * (h_buck (pickBuck idx) : ℝ) / (e₀ : ℝ) := fun idx => by
      dsimp only [ξ, h_sel]; ring
    have hNbuck_cast : (N_buck : ℝ) = (2 : ℝ) ^ k_sc * (m_blk : ℝ) := by dsimp only [N_buck]; push_cast; rfl
    have hpow_split : ∀ i : Fin k_sc, (2 : ℝ) ^ k_sc = (2 : ℝ) ^ (k_sc - i.val) * (2 : ℝ) ^ i.val := fun i => by
      rw [← pow_add, Nat.sub_add_cancel (by omega : i.val ≤ k_sc)]
    have hα_lo : ∀ i : Fin k_sc, Int.fract ((q_aux : ℝ) * ξ (blkIdx i ⟨0, hmblk_pos⟩)) ≤ Δ i := fun i => by
      rw [hqξ_eq]
      have hhi := hh_buck_hi (pickBuck (blkIdx i ⟨0, hmblk_pos⟩))
      rw [hpick_blk i ⟨0, hmblk_pos⟩] at hhi
      simp only [mul_zero, Nat.cast_zero, zero_add] at hhi
      have h2i_le : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ k_sc :=
        pow_le_pow_right₀ (by norm_num) (by omega : i.val ≤ k_sc)
      have h1 : 1 / (N_buck : ℝ) ≤ 2 / ((2 : ℝ) ^ i.val * (m_blk : ℝ)) := by
        rw [hNbuck_cast, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_rpos : (0 : ℝ) < (m_blk : ℝ) := by exact_mod_cast hmblk_pos
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k_sc := by positivity
        nlinarith only [h2i_le, hm_rpos, h2k_pos]
      exact le_trans hhi.le h1
    have hα_mono : ∀ (i : Fin k_sc) (t : Fin m_blk) (ht : t.val + 1 < m_blk),
        Int.fract ((q_aux : ℝ) * ξ (blkIdx i t)) ≤ Int.fract ((q_aux : ℝ) * ξ (blkIdx i ⟨t.val + 1, ht⟩)) := fun i t ht => by
      rw [hqξ_eq, hqξ_eq]
      have hhi := hh_buck_hi (pickBuck (blkIdx i t))
      have hlo := hh_buck_lo (pickBuck (blkIdx i ⟨t.val + 1, ht⟩))
      rw [hpick_blk] at hhi hlo
      have hle_num : ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ) + 1 ≤ ((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) := by
        have h1 : 1 ≤ 2 ^ (k_sc - i.val) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 2 ^ (k_sc - i.val) * t.val + 1 ≤ 2 ^ (k_sc - i.val) * (t.val + 1) := by
          rw [mul_add, mul_one]; omega
        exact_mod_cast h2
      have hdiv := div_le_div_of_nonneg_right hle_num (Nat.cast_nonneg N_buck)
      linarith only [hhi, hlo, hdiv]
    have hα_gap : ∀ (i : Fin k_sc) (t : Fin m_blk) (ht : t.val + 1 < m_blk),
        Int.fract ((q_aux : ℝ) * ξ (blkIdx i ⟨t.val + 1, ht⟩)) - Int.fract ((q_aux : ℝ) * ξ (blkIdx i t)) ≤ Δ i := fun i t ht => by
      rw [hqξ_eq, hqξ_eq]
      have hlo := hh_buck_lo (pickBuck (blkIdx i t))
      have hhi := hh_buck_hi (pickBuck (blkIdx i ⟨t.val + 1, ht⟩))
      rw [hpick_blk] at hlo hhi
      have hnum : (((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) + 1) - ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ) ≤
          2 * (2 : ℝ) ^ (k_sc - i.val) := by
        push_cast
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k_sc - i.val) := one_le_pow₀ (by norm_num)
        linarith only [h1]
      have hfrac : ((((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) + 1) - ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ)) / (N_buck : ℝ) ≤ Δ i := by
        have h1 := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg N_buck)
        have h2 : 2 * (2 : ℝ) ^ (k_sc - i.val) / (N_buck : ℝ) = Δ i := by
          dsimp only [Δ]; rw [hNbuck_cast, hpow_split i]
          have hne1 : (2 : ℝ) ^ (k_sc - i.val) ≠ 0 := by positivity
          have hne2 : (2 : ℝ) ^ i.val ≠ 0 := by positivity
          have hne3 : (m_blk : ℝ) ≠ 0 := by exact_mod_cast (by omega : m_blk ≠ 0)
          field_simp [hne1, hne2, hne3]
        linarith only [h1, h2]
      have hsub : (((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) + 1) / (N_buck : ℝ) -
          ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ) / (N_buck : ℝ) =
          ((((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) + 1) - ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ)) / (N_buck : ℝ) := by ring
      linarith only [hlo, hhi, hfrac, hsub]
    have hα_hi : ∀ i : Fin k_sc, ρ i - Δ i ≤ Int.fract ((q_aux : ℝ) * ξ (blkIdx i ⟨m_blk - 1, by omega⟩)) := fun i => by
      rw [hqξ_eq]
      have hlo := hh_buck_lo (pickBuck (blkIdx i ⟨m_blk - 1, by omega⟩))
      rw [hpick_blk] at hlo
      have hval : ((2 ^ (k_sc - i.val) * (m_blk - 1) : ℕ) : ℝ) / (N_buck : ℝ) =
          1 / (2 : ℝ) ^ i.val - 1 / ((2 : ℝ) ^ i.val * (m_blk : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hmblk_pos, Nat.cast_one,
            hNbuck_cast, hpow_split i]
        have hne1 : (2 : ℝ) ^ (k_sc - i.val) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ i.val ≠ 0 := by positivity
        have hne3 : (m_blk : ℝ) ≠ 0 := by exact_mod_cast (by omega : m_blk ≠ 0)
        field_simp [hne1, hne2, hne3]
      have h12 : 1 / ((2 : ℝ) ^ i.val * (m_blk : ℝ)) ≤ Δ i := by
        dsimp only [Δ]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      dsimp only [ρ] at *; linarith only [hlo, hval, h12]
    exact multiscale_cascading_lucas_zero_free hk_pos hmblk_pos (by dsimp only [D_tot, D₀]; omega : 1 ≤ D_tot) hqaux_pr
      ξ δ' hδ'_pos hδ'_lt1 ρ Δ (by dsimp only [ρ]; norm_num) (fun i => by dsimp only [Δ]; positivity)
      hstep_last hstep_link hα_lo hα_mono hα_gap hα_hi P hP0 hPdeg
  set s_α : ℤ := if x + y = z then -1 else 1
  have hs_α : s_α = 1 ∨ s_α = -1 := by dsimp only [s_α]; split_ifs <;> simp
  have hα_val_eq :
      (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
      (s_α : ℚ) * ((x : ℚ) / (y : ℚ)) := by
    have hprod_split : (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
        ((∏ q ∈ Px, q ^ x.factorization q : ℕ) : ℚ) / ((∏ q ∈ Py, q ^ y.factorization q : ℕ) : ℚ) := by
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
  refine sheared_r_dim_contradiction_given_tuple hr_ge1 hs_pos hp hq_prime hq_ne_p hσ_fn he_pos
    ha0_pos hb0_pos hp_ndvd_a0 hp_ndvd_b0 hs_α hm_pos hD1_pos hL_ge2 hB_pos hQ_ge2
    hd0_lo hd0_hi (fun t => hd_Icc_fib (h_sel t) (hh_sel_mem t))
    (fun t => (hHfib_sub (h_sel t) (hh_sel_mem t)).1)
    (fun t => (hHfib_sub (h_sel t) (hh_sel_mem t)).2)
    (fun t k => hbuck_fib (h_sel t) (hh_sel_mem t) k)
    (fun t => hβ_fib (h_sel t) (hh_sel_mem t))
    hδ_pos hδ_lt1 hpoly_zf hα_cong ?_
  dsimp only
  set K₀ : ℕ := (simplexR r D₀).card
  set K₁ : ℕ := (simplexR r D₁).card
  set N : ℕ := K₀ + K₁
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast card_simplexR_pos (r := r) hD1_pos
  have hL_le_sharp : (L : ℝ) ≤ (1 + τ / 20) * (m : ℝ) := by
    have hq_le_DK : (q_aux : ℝ) ≤ (D_tot : ℝ) / (K_step : ℝ) := by
      have h1 : q_aux ≤ D_tot / K_step := hqaux_Icc.2
      have h2 : K_step * q_aux ≤ D_tot := le_trans (Nat.mul_le_mul_left K_step h1) (Nat.mul_div_le D_tot K_step)
      rw [le_div_iff₀ (by exact_mod_cast hK_pos : (0 : ℝ) < (K_step : ℝ))]
      have h3 : (K_step : ℝ) * (q_aux : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast h2
      linarith only [h3]
    have hkq_le_tau : (k_sc : ℝ) * (q_aux : ℝ) ≤ (τ / 40) * (D_tot : ℝ) := by
      have hk_rpos : (0 : ℝ) < (k_sc : ℝ) := by exact_mod_cast hk_pos
      calc (k_sc : ℝ) * (q_aux : ℝ)
          ≤ (k_sc : ℝ) * ((D_tot : ℝ) / (K_step : ℝ)) := mul_le_mul_of_nonneg_left hq_le_DK hk_rpos.le
        _ ≤ (k_sc : ℝ) * ((D_tot : ℝ) / (40 * (k_sc : ℝ) / τ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hK_ge_real) hk_rpos.le
        _ = (τ / 40) * (D_tot : ℝ) := by field_simp [hτ_pos.ne', hk_rpos.ne']
    have h1_le_m : (1 : ℝ) ≤ (τ / 100) * (m : ℝ) := by
      have hm1 : (100 / τ) ≤ (m : ℝ) := by
        have h100 : 100 / τ ≤ 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η := by
          rw [div_le_div_iff₀ hτ_pos hη_pos]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
          have hKr : (80 : ℝ) ≤ (K_step : ℝ) * (r : ℝ) := by nlinarith only [hK_ge80, hr1]
          dsimp only [η]; nlinarith only [hKr, hτ_pos]
        exact le_trans h100 hm_big
      have h2 := mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ τ / 100 by positivity)
      have h3 : (τ / 100) * (100 / τ) = 1 := by field_simp [hτ_pos.ne']
      linarith only [h2, h3]
    have hL_r : (L : ℝ) = (D_tot : ℝ) + (k_sc : ℝ) * (q_aux : ℝ) + 1 := by dsimp only [L]; push_cast; ring
    have hD_prod : (1 + τ / 40) * (1 + η) ≤ 1 + 4 * τ / 100 := by
      dsimp only [η]; nlinarith only [hτ_pos, hτ_le_half]
    calc (L : ℝ) = (D_tot : ℝ) + (k_sc : ℝ) * (q_aux : ℝ) + 1 := hL_r
      _ ≤ (1 + τ / 40) * (D_tot : ℝ) + (τ / 100) * (m : ℝ) := by linarith only [hkq_le_tau, h1_le_m]
      _ ≤ (1 + τ / 40) * ((1 + η) * (m : ℝ)) + (τ / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hDtot_le (show (0 : ℝ) ≤ 1 + τ / 40 by positivity)]
      _ ≤ (1 + 4 * τ / 100) * (m : ℝ) + (τ / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hD_prod (Nat.cast_nonneg (α := ℝ) m)]
      _ = (1 + τ / 20) * (m : ℝ) := by ring
  have hL_le_2m : (L : ℝ) ≤ 2 * (m : ℝ) := by
    have : 1 + τ / 20 ≤ 2 := by linarith only [hτ_le_half]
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
            _ = ∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = 1)).image q_fn, (x.factorization q : ℝ) * Real.log (q : ℝ) := himg.symm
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
            _ = ∑ q ∈ (Finset.univ.filter (fun k : Fin s => σ_fn k = -1)).image q_fn, (y.factorization q : ℝ) * Real.log (q : ℝ) := himg.symm
            _ ≤ ∑ q ∈ y.primeFactors, (y.factorization q : ℝ) * Real.log (q : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun q hq => by rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp (h1 k hk).1).1)
                  (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)))
        rwa [← log_eq_sum_factorization_mul_log (by omega : 0 < y)] at hsum_eq
      exact le_trans hle_y hy_le_H
  have hmargin : 10 * M_bud * H ≤ (γ - δ) * H - (L : ℝ) * Real.log (Q : ℝ) := by
    have hmp_eq : (m : ℝ) * Real.log (p : ℝ) = γ * H := by dsimp only [γ]; field_simp [hH_pos.ne']
    have hLlogQ_le : (L : ℝ) * Real.log (Q : ℝ) ≤ (1 + τ / 20) * (1 - τ) * (γ * H) := by
      calc (L : ℝ) * Real.log (Q : ℝ)
          ≤ ((1 + τ / 20) * (m : ℝ)) * ((1 - τ) * Real.log (p : ℝ)) :=
            mul_le_mul hL_le_sharp hlogQ_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))) (by positivity)
        _ = (1 + τ / 20) * (1 - τ) * ((m : ℝ) * Real.log (p : ℝ)) := by ring
        _ = (1 + τ / 20) * (1 - τ) * (γ * H) := by rw [hmp_eq]
    have hcoeff : 10 * M_bud ≤ (1 - τ / 5 - (1 + τ / 20) * (1 - τ)) * γ := by
      have h1 : (3 / 4) * τ ≤ 1 - τ / 5 - (1 + τ / 20) * (1 - τ) := by nlinarith only [hτ_pos]
      dsimp only [M_bud]; nlinarith only [h1, hτ_pos, hγ_pos]
    have h1 := mul_le_mul_of_nonneg_right hcoeff hH_pos.le
    dsimp only [δ]
    nlinarith only [h1, hLlogQ_le, hH_pos, hγ_pos]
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
  have herr2 : ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 ≤ M_bud * H := by
    have hlog2_le1 : Real.log 2 ≤ 1 := log_two_lt_one_sharp.le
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
      _ ≤ ((16 / ε + 3) * (R : ℝ) ^ (-(ε / 2)) * H) * (R : ℝ) ^ (ε / 4) :=
          mul_le_mul (by linarith only [hξL_le, h1_le_H]) hlog_a0b0_le hlog_a0b0_nn (by positivity)
      _ = ((16 / ε + 3) * ((R : ℝ) ^ (-(ε / 2)) * (R : ℝ) ^ (ε / 4))) * H := by ring
      _ = ((16 / ε + 3) / (R : ℝ) ^ (ε / 4)) * H := by rw [hpow_comb, div_eq_mul_inv (16 / ε + 3)]
      _ ≤ M_bud * H := by
          refine mul_le_mul_of_nonneg_right ?_ hH_pos.le
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
          have h1 := (div_le_iff₀ hMbud_pos).mp hRt2; linarith only [h1]
  have herr4 : δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| ≤ M_bud * H := by
    have hα_r_eq : (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))) = (x : ℝ) / (y : ℝ) := by
      have hq_cast := congrArg (Rat.cast : ℚ → ℝ) hα_val_eq
      push_cast at hq_cast
      have hs_ne : (s_α : ℝ) ≠ 0 := by rcases hs_α with h | h <;> rw [h] <;> norm_num
      have h1 : (s_α : ℝ) * ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)))) =
          (s_α : ℝ) * ((x : ℝ) / (y : ℝ)) := by linear_combination hq_cast
      exact mul_left_cancel₀ hs_ne h1
    rw [hα_r_eq, Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))]
    have habs_le : |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ (R : ℝ) ^ (ε / 16) := by
      rw [abs_le]; constructor <;> linarith only [hx_le_H, hy_le_H, hgap_x, hgap_y]
    have hpow_le : (R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ ε := by
      rw [← Real.rpow_add hR_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) (by linarith only [hε_pos])
    calc δ * |Real.log (x : ℝ) - Real.log (y : ℝ)|
        ≤ 1 * (R : ℝ) ^ (ε / 16) := mul_le_mul hδ_lt1.le habs_le (abs_nonneg _) (by norm_num)
      _ ≤ (M_bud * (R : ℝ) ^ (ε / 12)) * (R : ℝ) ^ (ε / 16) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : 30 ≤ M_bud * (R : ℝ) ^ (ε / 12) := by
            have := (div_le_iff₀ hMbud_pos).mp hRt1; linarith only [this]
          linarith only [h1]
      _ = M_bud * ((R : ℝ) ^ (ε / 12) * (R : ℝ) ^ (ε / 16)) := by ring
      _ ≤ M_bud * (R : ℝ) ^ ε := mul_le_mul_of_nonneg_left hpow_le hMbud_pos.le
      _ ≤ M_bud * H := mul_le_mul_of_nonneg_left hH_big.le hMbud_pos.le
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

/-! ## Section 3: 무조건적 전역 첨예 부다항식 `abc` 및 Frey–Szpiro 정리 -/

set_option maxHeartbeats 1600000 in
/-- **주 정리 62.1 (`unconditional_global_sharp_subpolynomial_abc` — 무조건적 전역 첨예 부다항식 `abc` 정리!!)**:
절대 상수 $C > 0$가 존재하여, 모든 서로소 자연수 $a + b = c$ ($R = \operatorname{rad}(a b c)$)에서
$$\log c \le \exp\!\left(C \cdot \frac{\log R \cdot (\log_3 R)^3}{\log_2 R}\right)
  = R^{C \frac{(\log\log\log R)^3}{\log\log R}}$$
가 성립한다! (Module 61의 $\sqrt{\frac{\log_3 R}{\log_2 R}}$ 장벽을 **지수적으로 붕괴**시켜 2-블록 전단 행렬식의 정보이론적 한계인 $\frac{(\log_3 R)^2}{\log_2 R}$의 단일 $\log_3 R$ 인자 이내로 도달한다!) -/
theorem unconditional_global_sharp_subpolynomial_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        Real.log (c : ℝ) ≤
          Real.exp (C * Real.log (rad (a * b * c) : ℝ) *
            ((log3R (rad (a * b * c) : ℝ)) ^ (3 : ℕ) / log2R (rad (a * b * c) : ℝ))) := by
  obtain ⟨K0, hK0_pos, hK0⟩ := unconditional_global_subexponential_abc (1 / 2) (by norm_num)
  set R0_real : ℝ := max (K0 ^ 2 + 1) (Real.exp (Real.exp ((10 : ℝ) ^ 40)))
  set R0 : ℕ := max 2 (⌈R0_real⌉₊ + 1)
  set C_small : ℝ := Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) * (Real.log (max 3 (Real.log (R0 : ℝ)))) / Real.log 2
  set C_tot : ℝ := max 4000000 (C_small + 1)
  have hC_ge4M : (4000000 : ℝ) ≤ C_tot := le_max_left _ _
  refine ⟨C_tot, by linarith only [hC_ge4M], ?_⟩
  intro a b c_nat ha hb hcop habc
  set R : ℕ := rad (a * b * c_nat)
  have hc1 : 1 ≤ c_nat := by omega
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨q0, hq0, hq0dvd⟩ := Nat.exists_prime_and_dvd (by omega : c_nat ≠ 1)
    exact le_trans hq0.two_le (Nat.le_of_dvd (rad_pos _)
      (Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq0, dvd_mul_of_dvd_right hq0dvd (a * b), by positivity⟩)))
  have hR_r : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r]
  set L : ℝ := Real.log (R : ℝ)
  set L2 : ℝ := log2R (R : ℝ)
  set L3 : ℝ := log3R (R : ℝ)
  have hL_ge_log2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hR_r
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.log_pos (by norm_num)) hL_ge_log2
  have hL2_gt1 : 1 < L2 := log2R_gt_one_sharp (R : ℝ)
  have hL3_gt1 : 1 < L3 := log3R_gt_one_sharp (R : ℝ)
  by_cases hR_small : R ≤ R0
  · have h1 := hK0 a b c_nat ha hb hcop habc
    have hRle : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ (R0 : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow hR_pos.le (by exact_mod_cast hR_small) (by norm_num)
    have hlogc_le : Real.log (c_nat : ℝ) ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2 := by
      have h2 := mul_le_mul_of_nonneg_left hRle hK0_pos.le
      linarith only [h1, h2]
    have hL2_le : L2 ≤ Real.log (max 3 (Real.log (R0 : ℝ))) := by
      dsimp only [L2, log2R]
      refine Real.log_le_log (by norm_num) (max_le (le_max_left _ _) ?_)
      exact le_trans (Real.log_le_log hR_pos (by exact_mod_cast hR_small)) (le_max_right _ _)
    have hcube_ge : 1 / L2 ≤ L3 ^ (3 : ℕ) / L2 :=
      div_le_div_of_nonneg_right (one_le_pow₀ hL3_gt1.le) (by linarith only [hL2_gt1])
    have hexp_ge : Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) ≤ C_tot * L * (L3 ^ (3 : ℕ) / L2) := by
      have hCsm : C_small ≤ C_tot := le_trans (by linarith) (le_max_right _ _)
      have hKR0_nn : (0 : ℝ) ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      have hlog_nn : 0 ≤ Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) :=
        Real.log_nonneg (by linarith only [hKR0_nn])
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      calc Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2)
          = (Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
        _ ≤ (Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) / Real.log 2) * L :=
            mul_le_mul_of_nonneg_left hL_ge_log2 (by positivity)
        _ = (Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2) * L2 / Real.log 2) * (L * (1 / L2)) := by
            field_simp [(by linarith only [hL2_gt1] : L2 ≠ 0), hlog2_pos.ne']
        _ ≤ C_small * (L * (L3 ^ (3 : ℕ) / L2)) := by
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hcube_ge hL_pos.le) (by positivity)
              (div_nonneg (mul_nonneg hlog_nn (Real.log_nonneg (le_trans (by norm_num) (le_max_left 3 _)))) hlog2_pos.le)
            dsimp only [C_small]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL2_le hlog_nn) hlog2_pos.le
        _ ≤ C_tot * (L * (L3 ^ (3 : ℕ) / L2)) := mul_le_mul_of_nonneg_right hCsm (by positivity)
        _ = C_tot * L * (L3 ^ (3 : ℕ) / L2) := by ring
    calc Real.log (c_nat : ℝ) ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2 := hlogc_le
      _ = Real.exp (Real.log (K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) + 2)) := by
          have hKR0_nn : (0 : ℝ) ≤ K0 * (R0 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
          exact (Real.exp_log (by linarith only [hKR0_nn])).symm
      _ ≤ Real.exp (C_tot * L * (L3 ^ (3 : ℕ) / L2)) := Real.exp_le_exp.mpr hexp_ge
  -- Large `R > R0` (`L2 ≥ 10^40`): set dynamic `ε := 4000000 * (L3^3 / L2)` and kill!
  push Not at hR_small
  have hR_gt_real : R0_real < (R : ℝ) := by
    have h1 : (R0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_small
    have h2 : R0_real ≤ (⌈R0_real⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈R0_real⌉₊ : ℝ) + 1 ≤ (R0 : ℝ) := by exact_mod_cast le_max_right 2 (⌈R0_real⌉₊ + 1)
    linarith only [h1, h2, h3]
  have hL2_ge : (10 : ℝ) ^ 40 ≤ L2 := by
    have h1 : Real.exp (Real.exp ((10 : ℝ) ^ 40)) ≤ (R : ℝ) := le_trans (le_max_right _ _) hR_gt_real.le
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
    have hL_ge3 : 3 ≤ L := le_trans (by
      have := Real.add_one_le_exp ((10 : ℝ) ^ 40); linarith only [this]) h2
    have h3 := Real.log_le_log (Real.exp_pos _) h2; rw [Real.log_exp] at h3
    dsimp only [L2, log2R]; rw [max_eq_right hL_ge3]; exact h3
  have hL_ge_exp40 : Real.exp ((10 : ℝ) ^ 40) ≤ L := by
    have h1 : Real.exp (Real.exp ((10 : ℝ) ^ 40)) ≤ (R : ℝ) := le_trans (le_max_right _ _) hR_gt_real.le
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_ge3 : 3 ≤ L := le_trans (by have := Real.add_one_le_exp ((10 : ℝ) ^ 40); linarith only [this]) hL_ge_exp40
  have hL2_eq : L2 = Real.log L := by dsimp only [L2, log2R, L]; rw [max_eq_right hL_ge3]
  have hL3_eq : L3 = Real.log L2 := by
    dsimp only [L3, log3R]; rw [max_eq_right (by linarith only [hL2_ge] : 3 ≤ L2)]
  have hL3_ge2 : (2 : ℝ) ≤ L3 := by
    have he2 : Real.exp 2 ≤ (10 : ℝ) ^ 40 := by
      have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
      have h2 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le h2 2
      linarith only [h1, h3]
    have h4 := Real.log_le_log (Real.exp_pos 2) (le_trans he2 hL2_ge)
    rwa [Real.log_exp, ← hL3_eq] at h4
  have hL3_le_L2 : L3 ≤ L2 := by
    rw [hL3_eq]; exact le_trans (log_le_half_self_sharp (by linarith only [hL2_ge])) (by linarith only [hL2_ge])
  have hlogc_le_R : Real.log (c_nat : ℝ) ≤ (R : ℝ) := by
    have h1 := hK0 a b c_nat ha hb hcop habc
    have hK0_sq : K0 ^ 2 ≤ (R : ℝ) := by
      have hle : K0 ^ 2 + 1 ≤ R0_real := le_max_left _ _
      linarith only [hle, hR_gt_real]
    have hK0_le : K0 ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := by
      have hroot := Real.rpow_le_rpow (by positivity) hK0_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast K0 2, ← Real.rpow_mul hK0_pos.le] at hroot
      simpa only [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using hroot
    calc Real.log (c_nat : ℝ) ≤ K0 * (R : ℝ) ^ ((1 : ℝ) / 2) := h1
      _ ≤ (R : ℝ) ^ ((1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hK0_le (by positivity)
      _ = (R : ℝ) := by rw [← Real.rpow_add hR_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
  set ε : ℝ := 4000000 * (L3 ^ (3 : ℕ) / L2)
  have hε_pos : 0 < ε := by positivity
  -- Key ratio bound: `L3^3 / L2 ≤ 64 / 10^10`, hence `ε ≤ 0.0256 ≤ 1 / 10`!
  have hε_le : ε ≤ 1 / 10 := by
    have h1 : L3 ≤ 4 * L2 ^ ((1 : ℝ) / 4) := by rw [hL3_eq]; exact log_le_four_rpow_quarter_sharp (by linarith only [hL2_ge])
    have hcube : L3 ^ (3 : ℕ) ≤ 64 * L2 ^ ((3 : ℝ) / 4) := by
      have h := pow_le_pow_left₀ (by linarith only [hL3_gt1]) h1 3
      rw [mul_pow, ← Real.rpow_natCast (L2 ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (by linarith only [hL2_ge])] at h
      norm_num at h; exact h
    have h14 : (10 : ℝ) ^ 10 ≤ L2 ^ ((1 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow (by positivity) hL2_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h10 : ((10 : ℝ) ^ 40) ^ ((1 : ℝ) / 4) = (10 : ℝ) ^ 10 := by
        rw [← Real.rpow_natCast (10 : ℝ) 40, ← Real.rpow_mul (by norm_num),
            show ((40 : ℕ) : ℝ) * ((1 : ℝ) / 4) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [h, h10]
    have hpow : L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4) = L2 := by
      rw [← Real.rpow_add (by linarith only [hL2_ge] : 0 < L2)]; norm_num
    have hrat : L3 ^ (3 : ℕ) / L2 ≤ 64 / (10 : ℝ) ^ 10 := by
      rw [div_le_div_iff₀ (by linarith only [hL2_ge]) (by positivity)]
      calc L3 ^ (3 : ℕ) * (10 : ℝ) ^ 10 ≤ (64 * L2 ^ ((3 : ℝ) / 4)) * L2 ^ ((1 : ℝ) / 4) :=
            mul_le_mul hcube h14 (by positivity) (by positivity)
        _ = 64 * (L2 ^ ((3 : ℝ) / 4) * L2 ^ ((1 : ℝ) / 4)) := by ring
        _ = 64 * L2 := by rw [hpow]
    dsimp only [ε]; linarith only [hrat]
  have hε_ge_4M : 4000000 / L2 ≤ ε := by
    have h1 : 1 ≤ L3 ^ (3 : ℕ) := one_le_pow₀ hL3_gt1.le
    dsimp only [ε]
    have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ L2 by linarith only [hL2_ge])
    linarith only [h2, show 4000000 / L2 = 4000000 * (1 / L2) by ring]
  have hinv_eps_4M : 1 / ε ≤ L2 / 4000000 := by
    rw [div_le_div_iff₀ hε_pos (by norm_num)]
    have h1 := (div_le_iff₀ (by linarith only [hL2_ge] : 0 < L2)).mp hε_ge_4M
    linarith only [h1]
  have hinv_eps_le : 1 / ε ≤ L2 := by linarith only [hinv_eps_4M, hL2_ge]
  -- Core comparison: `exp(2200 * L * L3 / L2) ≤ R^(ε / 100)` trivially since `L3 ≤ L3^3`!
  set E_sub : ℝ := L * L3 / L2
  have hE_le_eps : 2200 * E_sub ≤ (ε / 100) * L := by
    have h1 : L3 ≤ L3 ^ (3 : ℕ) := by
      have hsq : L3 ≤ L3 ^ (2 : ℕ) := by nlinarith only [hL3_gt1]
      nlinarith only [hL3_gt1, hsq]
    have h2 : 2200 * (L3 / L2) ≤ 40000 * (L3 ^ (3 : ℕ) / L2) := by
      have hdiv := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ L2 by linarith only [hL2_ge])
      have hnn : 0 ≤ L3 ^ (3 : ℕ) / L2 := by positivity
      linarith only [hdiv, hnn]
    have h3 := mul_le_mul_of_nonneg_right h2 hL_pos.le
    dsimp only [E_sub, ε]
    linarith only [h3, show 2200 * (L * L3 / L2) = 2200 * (L3 / L2) * L by ring,
      show 4000000 * (L3 ^ (3 : ℕ) / L2) / 100 * L = 40000 * (L3 ^ (3 : ℕ) / L2) * L by ring]
  have hlogM_cube_le : (Real.log (max 2 (Real.log (c_nat : ℝ)) + 2)) ^ 3 ≤ Real.exp (10 * E_sub) := by
    have hmax_le : max 2 (Real.log (c_nat : ℝ)) + 2 ≤ (R : ℝ) ^ (2 : ℕ) := by
      have hRsq : (R : ℝ) + 2 ≤ (R : ℝ) ^ (2 : ℕ) := by nlinarith only [hR_r]
      have h1 : max 2 (Real.log (c_nat : ℝ)) ≤ (R : ℝ) := max_le hR_r hlogc_le_R
      linarith only [h1, hRsq]
    have hlog_le : Real.log (max 2 (Real.log (c_nat : ℝ)) + 2) ≤ 2 * L := by
      have h2 : (2 : ℝ) ≤ max 2 (Real.log (c_nat : ℝ)) := le_max_left 2 _
      have h1 := Real.log_le_log (by linarith only [h2]) hmax_le
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlog_nn : 0 ≤ Real.log (max 2 (Real.log (c_nat : ℝ)) + 2) := by
      have h2 : (2 : ℝ) ≤ max 2 (Real.log (c_nat : ℝ)) := le_max_left 2 _
      exact Real.log_nonneg (by linarith only [h2])
    have hpow := pow_le_pow_left₀ hlog_nn hlog_le 3
    have h8L3 : (2 * L) ^ 3 ≤ Real.exp (10 * E_sub) := by
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_mul (by norm_num) hL_pos.ne']
      push_cast; rw [← hL2_eq]
      have hL2_le_E : L2 ≤ E_sub := by
        have hsq : L2 ≤ Real.sqrt L := by rw [hL2_eq]; exact log_le_sqrt_self_sharp hL_pos
        have h1 : L2 * L2 ≤ L := by
          have h := mul_le_mul hsq hsq (by linarith only [hL2_gt1]) (Real.sqrt_nonneg L)
          rwa [Real.mul_self_sqrt hL_pos.le] at h
        have h2 : L2 ≤ L / L2 := (le_div_iff₀ (by linarith only [hL2_gt1])).mpr h1
        have h3 : L / L2 ≤ E_sub := by
          have := mul_le_mul_of_nonneg_left hL3_gt1.le (show (0 : ℝ) ≤ L / L2 by positivity)
          linarith only [this, show L / L2 * L3 = E_sub by dsimp only [E_sub]; ring]
        exact le_trans h2 h3
      linarith only [log_two_lt_one_sharp, hL2_le_E, hL2_gt1]
    exact le_trans hpow h8L3
  have hexp_le_R100 : Real.exp (2200 * E_sub) ≤ (R : ℝ) ^ (ε / 100) := by
    rw [Real.rpow_def_of_pos hR_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hE_le_eps])
  -- Prove contradiction if `Real.log c > exp(C_tot * L * (L3^3 / L2))`!
  by_contra hnot; push Not at hnot
  set H : ℝ := Real.log (c_nat : ℝ)
  have hH_big : (R : ℝ) ^ ε < H := by
    have hRε : (R : ℝ) ^ ε ≤ Real.exp (C_tot * L * (L3 ^ (3 : ℕ) / L2)) := by
      rw [Real.rpow_def_of_pos hR_pos]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [ε]
      have hnn : 0 ≤ L * (L3 ^ (3 : ℕ) / L2) := by positivity
      nlinarith only [hC_ge4M, hnn]
    exact lt_of_le_of_lt hRε hnot
  have hH_pos : 0 < H := lt_trans (Real.rpow_pos_of_pos hR_pos _) hH_big
  have hcop_ac : a.Coprime c_nat := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : b.Coprime c_nat := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hgap_ab : H - Real.log (a : ℝ) ≤ (R : ℝ) ^ (ε / 16) ∧ H - Real.log (b : ℝ) ≤ (R : ℝ) ^ (ε / 16) := by
    have hR100_16 : (R : ℝ) ^ (ε / 100) ≤ (R : ℝ) ^ (ε / 16) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
    have hE_pos : 0 < E_sub := by dsimp only [E_sub]; positivity
    have hgap_of_le : ∀ {u v : ℕ}, 1 ≤ u → 1 ≤ v → u ≤ v → u.Coprime v → u + v = c_nat →
        rad (v * c_nat) ≤ R → H - Real.log (u : ℝ) ≤ (R : ℝ) ^ (ε / 16) ∧ H - Real.log (v : ℝ) ≤ (R : ℝ) ^ (ε / 16) := by
      intro u v hu hv huv hcop_uv huvc hrad_vc
      have h1 := c_exp_arch_gap_subpoly hu hv huv hcop_uv huvc hL_ge3 hrad_vc
      have h2 : H - Real.log (u : ℝ) ≤ Real.exp (2110 * E_sub) := by
        calc H - Real.log (u : ℝ)
            ≤ Real.exp (2100 * E_sub) * (Real.log (max 2 H + 2)) ^ 3 := h1
          _ ≤ Real.exp (2100 * E_sub) * Real.exp (10 * E_sub) := mul_le_mul_of_nonneg_left hlogM_cube_le (Real.exp_pos _).le
          _ = Real.exp (2110 * E_sub) := by rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (2110 * E_sub) ≤ (R : ℝ) ^ (ε / 16) :=
        le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) (le_trans hexp_le_R100 hR100_16)
      have hu_le_v : Real.log (u : ℝ) ≤ Real.log (v : ℝ) := Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huv)
      exact ⟨le_trans h2 h3, by linarith only [h2, h3, hu_le_v]⟩
    rcases le_total a b with hab | hba
    · exact hgap_of_le ha hb hab hcop habc
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨a, by ring⟩ (by positivity))))
    · have h := hgap_of_le hb ha hba hcop.symm (by omega)
        (Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono ⟨b, by ring⟩ (by positivity))))
      exact ⟨h.2, h.1⟩
  have hgap_a' : H - Real.log (a : ℝ) ≤ (R : ℝ) ^ (ε / 16) := hgap_ab.1
  have hgap_b' : H - Real.log (b : ℝ) ≤ (R : ℝ) ^ (ε / 16) := hgap_ab.2
  have hgap_c' : H - Real.log (c_nat : ℝ) ≤ (R : ℝ) ^ (ε / 16) := by rw [sub_self]; positivity
  have hsmooth : ∑ q ∈ (a * b * c_nat).primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ (R : ℝ) ^ (ε / 8)),
      ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) ≤ (R : ℝ) ^ (ε / 4) := by
    have h1 := c_exp_smooth_part_subpoly ha hb hcop habc hL_ge3 (show (0 : ℝ) ≤ (R : ℝ) ^ (ε / 8) by positivity)
    have hE_pos : 0 < E_sub := by dsimp only [E_sub]; positivity
    calc _ ≤ Real.exp (2110 * E_sub) * (R : ℝ) ^ (ε / 8) * Real.exp (10 * E_sub) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hlogM_cube_le (by positivity))
      _ = Real.exp (2120 * E_sub) * (R : ℝ) ^ (ε / 8) := by
          rw [show Real.exp (2110 * E_sub) * (R : ℝ) ^ (ε / 8) * Real.exp (10 * E_sub) =
              (Real.exp (2110 * E_sub) * Real.exp (10 * E_sub)) * (R : ℝ) ^ (ε / 8) by ring,
              ← Real.exp_add, show 2110 * E_sub + 10 * E_sub = 2120 * E_sub by ring]
      _ ≤ (R : ℝ) ^ (ε / 100) * (R : ℝ) ^ (ε / 8) :=
          mul_le_mul_of_nonneg_right (le_trans (Real.exp_le_exp.mpr (by linarith only [hE_pos])) hexp_le_R100) (by positivity)
      _ ≤ (R : ℝ) ^ (ε / 4) := by
          rw [← Real.rpow_add hR_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
  set P_big : Finset ℕ := (a * b * c_nat).primeFactors.filter (fun q : ℕ => (R : ℝ) ^ (ε / 8) < (q : ℝ))
  let γ_fn : ℕ → ℝ := fun q => (((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H
  have hεL_ge : 1000 * L ^ ((3 : ℝ) / 4) ≤ ε * L := by
    have hL2_le : L2 ≤ 4 * L ^ ((1 : ℝ) / 4) := by rw [hL2_eq]; exact log_le_four_rpow_quarter_sharp hL_pos
    have hpow_split : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have h1 : 1000000 * L ^ ((3 : ℝ) / 4) ≤ (4000000 / L2) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hL2_ge] : 0 < L2)]
      calc 1000000 * L ^ ((3 : ℝ) / 4) * L2
          ≤ 1000000 * L ^ ((3 : ℝ) / 4) * (4 * L ^ ((1 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hL2_le (by positivity)
        _ = 4000000 * (L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4)) := by ring
        _ = 4000000 * L := by rw [hpow_split]
    have h2 : (4000000 / L2) * L ≤ ε * L := mul_le_mul_of_nonneg_right hε_ge_4M hL_pos.le
    have hnn : 0 ≤ L ^ ((3 : ℝ) / 4) := by positivity
    linarith only [h1, h2, hnn]
  have hsum_Pbig_ge : (5 : ℝ) / 2 ≤ ∑ q ∈ P_big, γ_fn q := by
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
    have herr : 2 * (R : ℝ) ^ (ε / 16) + (R : ℝ) ^ (ε / 4) ≤ (1 / 2) * H := by
      have h1 : (R : ℝ) ^ (ε / 16) ≤ (R : ℝ) ^ (ε / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_r]) (by linarith only [hε_pos])
      have h6_le : (6 : ℝ) ≤ (R : ℝ) ^ (3 * ε / 4) := by
        rw [Real.rpow_def_of_pos hR_pos]
        have h34 : (6 : ℝ) ≤ (3 / 4) * (ε * L) := by
          have hL34 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
          linarith only [hεL_ge, hL34]
        have h34' : (6 : ℝ) ≤ L * (3 * ε / 4) + 1 := by
          rw [show L * (3 * ε / 4) = (3 / 4) * (ε * L) by ring]; linarith only [h34]
        exact le_trans h34' (Real.add_one_le_exp (L * (3 * ε / 4)))
      have hpow : (R : ℝ) ^ (3 * ε / 4) * (R : ℝ) ^ (ε / 4) = (R : ℝ) ^ ε := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      calc 2 * (R : ℝ) ^ (ε / 16) + (R : ℝ) ^ (ε / 4)
          ≤ (1 / 2) * (6 * (R : ℝ) ^ (ε / 4)) := by linarith only [h1]
        _ ≤ (1 / 2) * ((R : ℝ) ^ (3 * ε / 4) * (R : ℝ) ^ (ε / 4)) := by
            nlinarith only [h6_le, Real.rpow_pos_of_pos hR_pos (ε / 4)]
        _ = (1 / 2) * (R : ℝ) ^ ε := by rw [hpow]
        _ ≤ (1 / 2) * H := by linarith only [hH_big]
    have hsum_H : ((5 : ℝ) / 2) * H ≤ ∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ) := by
      linarith only [hlog_abc, hsum_all, hgap_a', hgap_b', hsmooth, herr]
    have hdiv : ∑ q ∈ P_big, γ_fn q = (∑ q ∈ P_big, ((a * b * c_nat).factorization q : ℝ) * Real.log (q : ℝ)) / H := by
      dsimp only [γ_fn]; rw [Finset.sum_div]
    rw [hdiv, le_div_iff₀ hH_pos]; exact hsum_H
  have hex_weighted : ∃ p ∈ P_big, Real.log (p : ℝ) / L ≤ (2 / 5) * γ_fn p := by
    by_contra hnone; push Not at hnone
    have hsum_x_le : ∑ q ∈ P_big, (Real.log (q : ℝ) / L) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hL_pos]
      have hpos_q : ∀ q ∈ P_big, (q : ℝ) ≠ 0 := fun q hq =>
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne'
      rw [← Real.log_prod hpos_q]
      have hprod_le : ∏ q ∈ P_big, q ≤ R :=
        Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      exact Real.log_le_log (Finset.prod_pos fun q hq =>
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos)
        (by rw [← Nat.cast_prod]; exact_mod_cast hprod_le)
    have hPbig_ne : P_big.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_Pbig_ge; linarith only [hsum_Pbig_ge]
    have hstrict : ∑ q ∈ P_big, ((2 / 5) * γ_fn q) < ∑ q ∈ P_big, (Real.log (q : ℝ) / L) :=
      Finset.sum_lt_sum_of_nonempty hPbig_ne hnone
    rw [← Finset.mul_sum] at hstrict
    linarith only [hsum_Pbig_ge, hstrict, hsum_x_le]
  obtain ⟨p, hp_big_mem, hp_wt⟩ := hex_weighted
  have hp_pf : p ∈ (a * b * c_nat).primeFactors := (Finset.mem_filter.mp hp_big_mem).1
  have hp_big : (R : ℝ) ^ (ε / 8) < (p : ℝ) := (Finset.mem_filter.mp hp_big_mem).2
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  set γ_p : ℝ := γ_fn p
  have hγp_le1 : γ_p ≤ 1 := by
    dsimp only [γ_p, γ_fn]; rw [div_le_one hH_pos]
    have hpdvd : p ∣ a * b * c_nat := Nat.dvd_of_mem_primeFactors hp_pf
    rcases hp_pr.dvd_mul.mp hpdvd with hab_d | hc_d
    · rcases hp_pr.dvd_mul.mp hab_d with ha_d | hb_d
      · have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd ha_d h)
        have hnc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd ha_d h)
        have heq : (a * b * c_nat).factorization p = a.factorization p := by
          rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hnb, Nat.factorization_eq_zero_of_not_dvd hnc]
        rw [heq]
        have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
          (by exact_mod_cast Nat.le_of_dvd ha (Nat.ordProj_dvd a p) : (p : ℝ) ^ a.factorization p ≤ (a : ℝ))
        rw [Real.log_pow] at h1
        exact le_trans h1 (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat)))
      · have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hb_d)
        have hnc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hb_d h)
        have heq : (a * b * c_nat).factorization p = b.factorization p := by
          rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
          simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnc]
        rw [heq]
        have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
          (by exact_mod_cast Nat.le_of_dvd hb (Nat.ordProj_dvd b p) : (p : ℝ) ^ b.factorization p ≤ (b : ℝ))
        rw [Real.log_pow] at h1
        exact le_trans h1 (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat)))
    · have hna : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hc_d)
      have hnb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hc_d)
      have heq : (a * b * c_nat).factorization p = c_nat.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
      rw [heq]
      have h1 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _)
        (by exact_mod_cast Nat.le_of_dvd hc1 (Nat.ordProj_dvd c_nat p) : (p : ℝ) ^ c_nat.factorization p ≤ (c_nat : ℝ))
      rwa [Real.log_pow] at h1
  have hγp_ge : (5 / 16) * ε ≤ γ_p := by
    have hlogp_ge : (ε / 8) * L ≤ Real.log (p : ℝ) := by
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hR_pos _) hp_big
      rw [Real.log_rpow hR_pos] at h1; exact h1.le
    have h1 : ε / 8 ≤ Real.log (p : ℝ) / L := (le_div_iff₀ hL_pos).mpr hlogp_ge
    linarith only [le_trans h1 hp_wt]
  have hγp_pos : 0 < γ_p := lt_of_lt_of_le (by positivity) hγp_ge
  set τ : ℝ := min (1 / 2) (ε / (2 * γ_p))
  have hτ_le_half : τ ≤ 1 / 2 := min_le_left _ _
  have hτ_ge_eps2 : ε / 2 ≤ τ := le_min (by linarith only [hε_le])
    (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hγp_le1, hε_pos])
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge_eps2
  set δ : ℝ := (τ / 5) * γ_p
  set k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / ε⌉₊ + 1))
  set K_step : ℕ := ⌈40 * (k_sc : ℝ) / τ⌉₊
  set η : ℝ := τ / 80
  set M_bud : ℝ := (τ * γ_p) / 200
  set m_blk : ℕ := 128 * K_step
  set r : ℕ := k_sc * m_blk
  set N_buck : ℕ := 2 ^ k_sc * m_blk
  set M_fejer : ℕ := 32 * N_buck ^ 2
  set B_const : ℕ := max 1 (⌈64 / (ε * M_bud)⌉₊ + 1)
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 32 * (K_step : ℝ) / (ε * γ_p)
  set C_pig : ℝ := 64 * (B_const : ℝ) ^ (⌈8 / ε⌉₊) + 10
  set C_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX)
  -- Sharp bounds on `k_sc`, `2^k_sc`, `K_step`, `m_blk`, `r`, `N_buck`, and `C_NK`!
  have hn_sc_gt1 : 1 < ⌈256 / ε⌉₊ + 1 := by
    have h1 : 1 ≤ ⌈256 / ε⌉₊ := by
      have : (1 : ℝ) ≤ 256 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
      exact_mod_cast le_trans this (Nat.le_ceil _)
    omega
  have hk_eq_clog : k_sc = Nat.clog 2 (⌈256 / ε⌉₊ + 1) :=
    max_eq_right (Nat.clog_pos (by norm_num) hn_sc_gt1)
  have hk_pos : 1 ≤ k_sc := le_max_left _ _
  have h2_pred_lt : (2 : ℝ) ^ (k_sc - 1) < L2 := by
    have hnat : 2 ^ (k_sc - 1) < ⌈256 / ε⌉₊ + 1 := by
      rw [hk_eq_clog]; exact Nat.pow_pred_clog_lt_self 2 hn_sc_gt1
    have hr1 : (2 : ℝ) ^ (k_sc - 1) < (⌈256 / ε⌉₊ : ℝ) + 1 := by exact_mod_cast hnat
    have hceil : (⌈256 / ε⌉₊ : ℝ) ≤ 256 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h256 : 256 / ε + 2 ≤ L2 := by
      have h1 : 256 / ε = 256 * (1 / ε) := by ring
      linarith only [h1, hinv_eps_4M, hL2_ge]
    linarith only [hr1, hceil, h256]
  have hk_le_2L3 : (k_sc : ℝ) ≤ 2 * L3 := by
    have hlog := Real.log_lt_log (by positivity) h2_pred_lt
    rw [Real.log_pow, ← hL3_eq] at hlog
    have hlog2 : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hsub : ((k_sc - 1 : ℕ) : ℝ) = (k_sc : ℝ) - 1 := by rw [Nat.cast_sub hk_pos, Nat.cast_one]
    rw [hsub] at hlog
    have h1k : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
    have h1 : ((k_sc : ℝ) - 1) * (69 / 100) ≤ L3 :=
      le_trans (mul_le_mul_of_nonneg_left hlog2 (by linarith only [h1k])) hlog.le
    linarith only [h1, hL3_ge2]
  have h2k_le_2L2 : (2 : ℝ) ^ k_sc ≤ 2 * L2 := by
    have hpow_eq : (2 : ℝ) ^ k_sc = 2 * (2 : ℝ) ^ (k_sc - 1) := by
      conv_lhs => rw [show k_sc = (k_sc - 1) + 1 by omega]
      rw [pow_succ]; ring
    linarith only [hpow_eq, h2_pred_lt]
  have hK_le : (K_step : ℝ) ≤ 82 * (k_sc : ℝ) / ε := by
    have h1 : (K_step : ℝ) ≤ 40 * (k_sc : ℝ) / τ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hk1 : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
    have h2 : (1 : ℝ) ≤ (k_sc : ℝ) / τ := (one_le_div hτ_pos).mpr (by linarith only [hτ_le_half, hk1])
    have h3 : 41 * (k_sc : ℝ) / τ ≤ 82 * (k_sc : ℝ) / ε := by
      rw [show 82 * (k_sc : ℝ) / ε = 41 * (k_sc : ℝ) / (ε / 2) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hτ_ge_eps2
    linarith only [h1, h2, h3, show 40 * (k_sc : ℝ) / τ + (k_sc : ℝ) / τ = 41 * (k_sc : ℝ) / τ by ring]
  have hmblk_le : (m_blk : ℝ) ≤ 11000 * (k_sc : ℝ) / ε := by
    dsimp only [m_blk]; push_cast
    have h1 := mul_le_mul_of_nonneg_left hK_le (by norm_num : (0 : ℝ) ≤ 128)
    have hnn : 0 ≤ (k_sc : ℝ) / ε := by positivity
    linarith only [h1, hnn, show 128 * (82 * (k_sc : ℝ) / ε) = 10496 * ((k_sc : ℝ) / ε) by ring,
      show 11000 * (k_sc : ℝ) / ε = 11000 * ((k_sc : ℝ) / ε) by ring]
  have hr_le : (r : ℝ) ≤ 44000 * L3 ^ (2 : ℕ) / ε := by
    have hr1 : (r : ℝ) ≤ (k_sc : ℝ) * (11000 * (k_sc : ℝ) / ε) := by
      dsimp only [r]; push_cast; exact mul_le_mul_of_nonneg_left hmblk_le (Nat.cast_nonneg _)
    have hksq : (k_sc : ℝ) ^ 2 ≤ 4 * L3 ^ (2 : ℕ) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le_2L3 2
      linarith only [h, show (2 * L3) ^ 2 = 4 * L3 ^ (2 : ℕ) by ring]
    have hr2 : (k_sc : ℝ) * (11000 * (k_sc : ℝ) / ε) = 11000 * (k_sc : ℝ) ^ 2 / ε := by ring
    have hr3 : 11000 * (k_sc : ℝ) ^ 2 / ε ≤ 11000 * (4 * L3 ^ (2 : ℕ)) / ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hksq (by norm_num)) hε_pos.le
    linarith only [hr1, hr2, hr3, show 11000 * (4 * L3 ^ (2 : ℕ)) / ε = 44000 * L3 ^ (2 : ℕ) / ε by ring]
  have hCNK_le : C_NK ≤ 2 * L ^ ((1 : ℝ) / 10) := by
    have hbase_le : 16 * (r : ℝ) / η ≤ L2 ^ (4 : ℕ) := by
      have hη_ge : ε / 160 ≤ η := by dsimp only [η]; linarith only [hτ_ge_eps2]
      have h1 : 16 * (r : ℝ) / η ≤ 112640000 * L3 ^ (2 : ℕ) * (1 / ε) ^ 2 := by
        calc 16 * (r : ℝ) / η
            ≤ 16 * (44000 * L3 ^ (2 : ℕ) / ε) / (ε / 160) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hr_le (by norm_num)) (by positivity) hη_ge
          _ = 112640000 * L3 ^ (2 : ℕ) * (1 / ε) ^ 2 := by field_simp [hε_pos.ne']; ring
      have h2 : L3 ^ (2 : ℕ) ≤ L2 ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hL3_le_L2 2
      have h3 : (1 / ε) ^ 2 ≤ (L2 / 4000000) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_eps_4M 2
      calc 16 * (r : ℝ) / η
          ≤ 112640000 * L3 ^ (2 : ℕ) * (1 / ε) ^ 2 := h1
        _ ≤ 112640000 * L2 ^ (2 : ℕ) * (L2 / 4000000) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3 (by positivity) (by positivity)
        _ ≤ L2 ^ (4 : ℕ) := by
            have hnn : 0 ≤ L2 ^ (4 : ℕ) := by positivity
            linarith only [hnn, show 112640000 * L2 ^ (2 : ℕ) * (L2 / 4000000) ^ 2 = (112640000 / 16000000000000 : ℝ) * L2 ^ (4 : ℕ) by ring]
    have hbase_pos : 0 < 16 * (r : ℝ) / η := by
      have hr_p : (0 : ℝ) < (r : ℝ) := by
        have hK1 : 1 ≤ K_step := by
          have hk1 : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
          have h1 : (1 : ℝ) ≤ 40 * (k_sc : ℝ) / τ := by rw [le_div_iff₀ hτ_pos]; nlinarith only [hτ_le_half, hk1, hτ_pos]
          have h2 : (1 : ℝ) ≤ (K_step : ℝ) := le_trans h1 (Nat.le_ceil _)
          exact_mod_cast h2
        exact_mod_cast (by dsimp only [r, m_blk]; nlinarith only [hk_pos, hK1] : 1 ≤ r)
      dsimp only [η]; positivity
    have hlog_base : Real.log (16 * (r : ℝ) / η) ≤ 4 * L3 := by
      have h1 := Real.log_le_log hbase_pos hbase_le
      rw [Real.log_pow, Nat.cast_ofNat, ← hL3_eq] at h1; exact h1
    have hpow_le : (16 * (r : ℝ) / η) ^ r ≤ L ^ ((1 : ℝ) / 10) := by
      rw [← Real.log_le_log_iff (pow_pos hbase_pos r) (Real.rpow_pos_of_pos hL_pos _),
          Real.log_pow, Real.log_rpow hL_pos, ← hL2_eq]
      have hr_L2 : (r : ℝ) ≤ (11 / 1000) * (L2 / L3) := by
        calc (r : ℝ) ≤ 44000 * L3 ^ (2 : ℕ) / ε := hr_le
          _ = (11 / 1000) * (L2 / L3) := by
              dsimp only [ε]; field_simp [(by linarith only [hL2_ge] : L2 ≠ 0), (by linarith only [hL3_gt1] : L3 ≠ 0)]; ring
      calc (r : ℝ) * Real.log (16 * (r : ℝ) / η)
          ≤ ((11 / 1000) * (L2 / L3)) * (4 * L3) := by
            by_cases hln : 0 ≤ Real.log (16 * (r : ℝ) / η)
            · exact mul_le_mul hr_L2 hlog_base hln (by positivity)
            · push Not at hln
              exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) hln.le) (by positivity)
        _ = (44 / 1000) * L2 := by field_simp [(by linarith only [hL3_gt1] : L3 ≠ 0)]; ring
        _ ≤ (1 / 10) * L2 := by linarith only [hL2_ge]
    have hL10_ge1 : (1 : ℝ) ≤ L ^ ((1 : ℝ) / 10) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
    dsimp only [C_NK]; linarith only [hpow_le, hL10_ge1]
  have hL2_le_L10 : L2 ≤ L ^ ((1 : ℝ) / 10) := by
    have h2 : Real.log (L ^ ((1 : ℝ) / 20)) ≤ L ^ ((1 : ℝ) / 20) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos _)) (by linarith)
    rw [Real.log_rpow hL_pos, ← hL2_eq] at h2
    have h20 : (20 : ℝ) ≤ L ^ ((1 : ℝ) / 20) := by
      have hL20 : (20 : ℝ) ^ 20 ≤ L := by
        have h3 : (20 : ℝ) ^ 20 ≤ Real.exp ((10 : ℝ) ^ 40) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 40) 2
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          norm_num at hsum ⊢
          linarith only [hsum]
        exact le_trans h3 hL_ge_exp40
      have h4 := Real.rpow_le_rpow (by positivity) hL20 (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast (20 : ℝ) 20, ← Real.rpow_mul (by norm_num),
          show ((20 : ℕ) : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one] at h4
      exact h4
    calc L2 ≤ 20 * L ^ ((1 : ℝ) / 20) := by linarith only [h2]
      _ ≤ L ^ ((1 : ℝ) / 20) * L ^ ((1 : ℝ) / 20) := mul_le_mul_of_nonneg_right h20 (by positivity)
      _ = L ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_add hL_pos]; norm_num
  have hMbud_ge : ε ^ 2 / 6400 ≤ M_bud := by dsimp only [M_bud]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
  have hδ_ge : ε ^ 2 / 32 ≤ δ := by dsimp only [δ]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
  have hL_pow_le_R : ∀ (c_exp : ℝ), 0 < c_exp → (1 : ℝ) / 100 ≤ c_exp →
      L ^ (30 : ℕ) ≤ (R : ℝ) ^ (c_exp * ε) := fun c_exp _hc_pos hc_ge => by
    rw [← Real.log_le_log_iff (pow_pos hL_pos 30) (Real.rpow_pos_of_pos hR_pos _),
        Real.log_pow, Nat.cast_ofNat, ← hL2_eq, Real.log_rpow hR_pos]
    have hL34_ge : 30 * L2 ≤ (1 / 100) * (1000 * L ^ ((3 : ℝ) / 4)) := by
      have h1 : L2 ≤ L ^ ((1 : ℝ) / 10) := hL2_le_L10
      have h2 : L ^ ((1 : ℝ) / 10) * 3 ≤ L ^ ((3 : ℝ) / 4) := by
        have h3 : (3 : ℝ) ≤ L ^ ((13 : ℝ) / 20) := by
          have hL1 : (3 : ℝ) ≤ L ^ ((1 : ℝ) / 10) := le_trans (by linarith only [hL2_ge]) hL2_le_L10
          have hmono : L ^ ((1 : ℝ) / 10) ≤ L ^ ((13 : ℝ) / 20) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
          exact le_trans hL1 hmono
        have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 10))
        rw [← Real.rpow_add hL_pos, show (1 : ℝ) / 10 + 13 / 20 = 3 / 4 by norm_num] at hmul
        linarith only [hmul]
      nlinarith only [h1, h2]
    have h3 : (1 / 100) * (ε * L) ≤ (c_exp * ε) * L := by
      have hnn : 0 ≤ ε * L := by positivity
      nlinarith only [hc_ge, hnn]
    linarith only [hL34_ge, hεL_ge, h3]
  -- Assemble all 10 thresholds!
  have h10_thresh :
      max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ Real.log (R : ℝ) ∧
      30 / M_bud ≤ (R : ℝ) ^ (ε / 12) ∧
      (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) ∧
      (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) / M_bud ≤ (R : ℝ) ^ ε ∧
      (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * Real.log (R : ℝ) ≤ (R : ℝ) ^ ε ∧
      (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) ∧
      C_pig ≤ (R : ℝ) ^ (ε / 30) ∧
      (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * Real.log (R : ℝ) ≤ (R : ℝ) ^ (ε / 6) ∧
      C_fejer * (Real.log (R : ℝ)) ^ 2 < (R : ℝ) ^ (ε / 10) ∧
      H ≤ (R : ℝ) := by
    have hL_ge_L2 : L2 ≤ L := le_trans hL2_le_L10 (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 1)) (by rw [Real.rpow_one]))
    have hinv_eps_L10 : 1 / ε ≤ L ^ ((1 : ℝ) / 10) := le_trans hinv_eps_le hL2_le_L10
    have h10_40_le_L10 : (10 : ℝ) ^ 40 ≤ L ^ ((1 : ℝ) / 10) := le_trans hL2_ge hL2_le_L10
    have hinv_Mbud : 1 / M_bud ≤ L := by
      have h1 : 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := by
        rw [div_le_iff₀ (by dsimp only [M_bud]; positivity)]
        have h2 : 6400 * (1 / ε) ^ 2 * (ε ^ 2 / 6400) = 1 := by field_simp [hε_pos.ne']
        have h3 := mul_le_mul_of_nonneg_left hMbud_ge (show (0 : ℝ) ≤ 6400 * (1 / ε) ^ 2 by positivity)
        linarith only [h2, h3]
      calc 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := h1
        _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 2 :=
            mul_le_mul (by linarith only [h10_40_le_L10]) (pow_le_pow_left₀ (by positivity) hinv_eps_L10 2) (by positivity) (by positivity)
        _ = L ^ ((3 : ℝ) / 10) := by
            rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hmblk_le_L2sq : (m_blk : ℝ) ≤ L2 ^ (2 : ℕ) := by
      calc (m_blk : ℝ) ≤ 11000 * (k_sc : ℝ) / ε := hmblk_le
        _ ≤ 11000 * (2 * L2) * (L2 / 4000000) := by
            rw [show 11000 * (k_sc : ℝ) / ε = 11000 * (k_sc : ℝ) * (1 / ε) by ring]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (le_trans hk_le_2L3 (by linarith only [hL3_le_L2])) (by norm_num))
              hinv_eps_4M (by positivity) (by positivity)
        _ ≤ L2 ^ (2 : ℕ) := by
            have hnn : 0 ≤ L2 ^ (2 : ℕ) := by positivity
            linarith only [hnn, show 11000 * (2 * L2) * (L2 / 4000000) = (22000 / 4000000 : ℝ) * L2 ^ (2 : ℕ) by ring]
    have hNbuck_L : (N_buck : ℝ) ≤ L := by
      have h1 : (N_buck : ℝ) ≤ 2 * L2 ^ (3 : ℕ) := by
        dsimp only [N_buck]; push_cast
        calc (2 : ℝ) ^ k_sc * (m_blk : ℝ) ≤ (2 * L2) * L2 ^ (2 : ℕ) :=
              mul_le_mul h2k_le_2L2 hmblk_le_L2sq (Nat.cast_nonneg _) (by positivity)
          _ = 2 * L2 ^ (3 : ℕ) := by ring
      calc (N_buck : ℝ) ≤ 2 * L2 ^ (3 : ℕ) := h1
        _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ (3 : ℕ) :=
            mul_le_mul (by linarith only [h10_40_le_L10]) (pow_le_pow_left₀ (by positivity) hL2_le_L10 3) (by positivity) (by positivity)
        _ = L ^ ((2 : ℝ) / 5) := by
            rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 3, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hr_L : (r : ℝ) ≤ L := by
      have hr_le_N : r ≤ N_buck := Nat.mul_le_mul_right m_blk (Nat.lt_two_pow_self.le)
      exact le_trans (by exact_mod_cast hr_le_N) hNbuck_L
    have hK_L : (K_step : ℝ) ≤ L := by
      have hK_le_r : K_step ≤ r := by
        have h1 : K_step ≤ m_blk := by dsimp only [m_blk]; omega
        calc K_step ≤ m_blk := h1
          _ = 1 * m_blk := (one_mul _).symm
          _ ≤ k_sc * m_blk := Nat.mul_le_mul_right m_blk hk_pos
      exact le_trans (by exact_mod_cast hK_le_r) hr_L
    have h1 : max (1000 / ε) (C_NK * 16 / (ε * M_bud)) ≤ L := by
      refine max_le (by
        have h1000 : 1000 / ε = 1000 * (1 / ε) := by ring
        linarith only [h1000, hinv_eps_4M, hL_ge_L2, hL2_ge]) ?_
      have hM : 1 / M_bud ≤ 6400 * (L ^ ((1 : ℝ) / 10)) ^ 2 := by
        have h1' : 1 / M_bud ≤ 6400 * (1 / ε) ^ 2 := by
          rw [div_le_iff₀ (by dsimp only [M_bud]; positivity)]
          have h2' : 6400 * (1 / ε) ^ 2 * (ε ^ 2 / 6400) = 1 := by field_simp [hε_pos.ne']
          have h3' := mul_le_mul_of_nonneg_left hMbud_ge (show (0 : ℝ) ≤ 6400 * (1 / ε) ^ 2 by positivity)
          linarith only [h2', h3']
        exact le_trans h1' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv_eps_L10 2) (by norm_num))
      calc C_NK * 16 / (ε * M_bud)
          = C_NK * 16 * (1 / ε) * (1 / M_bud) := by ring
        _ ≤ (2 * L ^ ((1 : ℝ) / 10)) * 16 * L ^ ((1 : ℝ) / 10) * (6400 * (L ^ ((1 : ℝ) / 10)) ^ 2) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hCNK_le (by norm_num)) hinv_eps_L10 (by positivity) (by positivity))
              hM (by dsimp only [M_bud]; positivity) (by positivity)
        _ = 204800 * (L ^ ((1 : ℝ) / 10)) ^ 4 := by ring
        _ ≤ L ^ ((1 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10)) ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [h10_40_le_L10]) (by positivity)
        _ = L ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 4, ← Real.rpow_mul hL_pos.le, ← Real.rpow_add hL_pos]; norm_num
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
        _ = L := Real.rpow_one L
    have hL_le_L30 : ∀ k : ℕ, k ≤ 30 → L ^ k ≤ L ^ (30 : ℕ) := fun k hk => pow_le_pow_right₀ (by linarith only [hL_ge3]) hk
    have h2 : 30 / M_bud ≤ (R : ℝ) ^ (ε / 12) := by
      have hle : 30 / M_bud ≤ L ^ (30 : ℕ) := by
        calc 30 / M_bud = 30 * (1 / M_bud) := by ring
          _ ≤ L * L := mul_le_mul (by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]) hinv_Mbud (by dsimp only [M_bud]; positivity) hL_pos.le
          _ = L ^ 2 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 2 (by omega)
      exact le_trans hle (by simpa only [show (1 / 12 : ℝ) * ε = ε / 12 by ring] using hL_pow_le_R (1 / 12) (by norm_num) (by norm_num))
    have h3 : (16 / ε + 3) / M_bud ≤ (R : ℝ) ^ (ε / 4) := by
      have hle : (16 / ε + 3) / M_bud ≤ L ^ (30 : ℕ) := by
        have h16 : 16 / ε + 3 ≤ L ^ 2 := by
          have : 16 * (1 / ε) + 3 ≤ 19 * L := by
            have := le_trans hinv_eps_le hL_ge_L2; linarith only [this, hL_ge3]
          have h19 : (19 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          nlinarith only [this, h19, hL_pos, show 16 / ε = 16 * (1 / ε) by ring]
        calc (16 / ε + 3) / M_bud = (16 / ε + 3) * (1 / M_bud) := by ring
          _ ≤ L ^ 2 * L := mul_le_mul h16 hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
          _ = L ^ 3 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 3 (by omega)
      exact le_trans hle (by simpa only [show (1 / 4 : ℝ) * ε = ε / 4 by ring] using hL_pow_le_R (1 / 4) (by norm_num) (by norm_num))
    have h4 : (2 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud ≤ (R : ℝ) ^ ε := by
      have hle : (2 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud ≤ L ^ (30 : ℕ) := by
        have hCNK_L : C_NK ≤ 2 * L := le_trans hCNK_le (mul_le_mul_of_nonneg_left (le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 1)) (by rw [Real.rpow_one])) (by norm_num))
        have hfac : 2 * C_NK * ((r : ℝ) + 2) + 2 ≤ 10 * L ^ 2 := by
          have hr2 : (r : ℝ) + 2 ≤ 2 * L := by linarith only [hr_L, hL_ge3]
          nlinarith only [hCNK_L, hr2, hL_ge3]
        calc (2 * C_NK * ((r : ℝ) + 2) + 2) * L / M_bud
            = (2 * C_NK * ((r : ℝ) + 2) + 2) * L * (1 / M_bud) := by ring
          _ ≤ (10 * L ^ 2) * L * L := mul_le_mul (mul_le_mul_of_nonneg_right hfac hL_pos.le) hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
          _ ≤ L * L ^ 2 * L * L := by
              have h10L : (10 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
              nlinarith only [h10L, pow_pos hL_pos 4, show (10 * L ^ 2) * L * L = 10 * L ^ 4 by ring, show L * L ^ 2 * L * L = L * L ^ 4 by ring]
          _ = L ^ 5 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 5 (by omega)
      exact le_trans hle (by simpa only [one_mul] using hL_pow_le_R 1 (by norm_num) (by norm_num))
    have h5 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L ≤ (R : ℝ) ^ ε := by
      have hle : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L ≤ L ^ (30 : ℕ) := by
        have hinv_ηγ : 1 / (η * γ_p) ≤ 1000 * L ^ 2 := by
          have h1 : ε ^ 2 / 600 ≤ η * γ_p := by dsimp only [η]; nlinarith only [hτ_ge_eps2, hγp_ge, hε_pos]
          rw [div_le_iff₀ (by dsimp only [η]; positivity)]
          have h2 : 1000 * L ^ 2 * (ε ^ 2 / 600) ≥ 1 := by
            have hL_ge_inve : 1 / ε ≤ L := le_trans hinv_eps_le hL_ge_L2
            have hL2e2 : 1 ≤ L ^ 2 * ε ^ 2 := by
              have hsq := pow_le_pow_left₀ (by positivity) hL_ge_inve 2
              have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
              have hsimp : (1 / ε) ^ 2 * ε ^ 2 = 1 := by field_simp [hε_pos.ne']
              linarith only [hm, hsimp]
            nlinarith only [hL2e2]
          nlinarith only [h1, h2, pow_pos hL_pos 2]
        have h107 : (10 : ℝ) ^ 7 ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
        have h1000L : (1000 : ℝ) ≤ L := by linarith only [h107]
        calc (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / (η * γ_p)) * L
            = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) * (1 / (η * γ_p)) * L := by ring
          _ ≤ L * L * L * (L * L ^ 2) * L := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul h107 hK_L (Nat.cast_nonneg _) hL_pos.le)
                hr_L (Nat.cast_nonneg _) (by positivity)) (le_trans hinv_ηγ (mul_le_mul_of_nonneg_right h1000L (by positivity)))
                (by dsimp only [η]; positivity) (by positivity)) hL_pos.le
          _ = L ^ 7 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 7 (by omega)
      exact le_trans hle (by simpa only [one_mul] using hL_pow_le_R 1 (by norm_num) (by norm_num))
    have h6 : (8 : ℝ) ≤ (R : ℝ) ^ (ε ^ 2 / 16) := by
      rw [Real.rpow_def_of_pos hR_pos]
      have hε2L : (8 : ℝ) ≤ L * (ε ^ 2 / 16) := by
        have h1 : 16 / L2 ^ (2 : ℕ) ≤ ε ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hε_ge_4M 2
          rw [div_pow] at hsq
          have h16 : (16 : ℝ) / L2 ^ (2 : ℕ) ≤ (4000000 : ℝ) ^ 2 / L2 ^ (2 : ℕ) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith only [hsq, h16]
        have hL2sq_le : L2 ^ (2 : ℕ) ≤ L ^ ((1 : ℝ) / 5) := by
          have hsq := pow_le_pow_left₀ (by positivity) hL2_le_L10 2
          rwa [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le,
              show ((1 : ℝ) / 10) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num] at hsq
        have h2 : L ^ ((4 : ℝ) / 5) ≤ L / L2 ^ (2 : ℕ) := by
          rw [le_div_iff₀ (by positivity)]
          calc L ^ ((4 : ℝ) / 5) * L2 ^ (2 : ℕ)
              ≤ L ^ ((4 : ℝ) / 5) * L ^ ((1 : ℝ) / 5) := mul_le_mul_of_nonneg_left hL2sq_le (by positivity)
            _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
        have h3 : (8 : ℝ) ≤ L ^ ((4 : ℝ) / 5) := by
          have hmono := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 4 / 5)
          linarith only [hmono, h10_40_le_L10]
        have h4 : L * (16 / L2 ^ (2 : ℕ) / 16) ≤ L * (ε ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by norm_num)) hL_pos.le
        linarith only [h2, h3, h4, show L * (16 / L2 ^ (2 : ℕ) / 16) = L / L2 ^ (2 : ℕ) by ring]
      exact le_trans hε2L (le_trans (by linarith) (Real.add_one_le_exp _))
    have h7 : C_pig ≤ (R : ℝ) ^ (ε / 30) := by
      have hB_le : (B_const : ℝ) ≤ L ^ 2 := by
        have h64 : 64 / (ε * M_bud) + 2 ≤ L ^ 2 := by
          have h1 : 64 / (ε * M_bud) = 64 * (1 / ε) * (1 / M_bud) := by ring
          have h64_le : 64 * (1 / ε) ≤ L ^ ((1 : ℝ) / 5) := by
            calc 64 * (1 / ε) ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
                  mul_le_mul (by linarith only [h10_40_le_L10]) hinv_eps_L10 (by positivity) (by positivity)
              _ = L ^ ((1 : ℝ) / 5) := by rw [← Real.rpow_add hL_pos]; norm_num
          have h2 : 64 * (1 / ε) * (1 / M_bud) ≤ (1 / 2) * L ^ 2 := by
            have hL15 : L ^ ((1 : ℝ) / 5) ≤ (1 / 2) * L := by
              have h3 : (2 : ℝ) ≤ L ^ ((4 : ℝ) / 5) := by
                have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num : (1 : ℝ) / 10 ≤ 4 / 5)
                linarith only [this, h10_40_le_L10]
              have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hL_pos.le ((1 : ℝ) / 5))
              rw [← Real.rpow_add hL_pos, show (1 : ℝ) / 5 + 4 / 5 = 1 by norm_num, Real.rpow_one] at h4
              linarith only [h4]
            calc 64 * (1 / ε) * (1 / M_bud) ≤ ((1 / 2) * L) * L := mul_le_mul (le_trans h64_le hL15) hinv_Mbud (by dsimp only [M_bud]; positivity) (by positivity)
              _ = (1 / 2) * L ^ 2 := by ring
          nlinarith only [h1, h2, hL_ge3]
        rcases max_choice 1 (⌈64 / (ε * M_bud)⌉₊ + 1) with h | h
        · rw [show B_const = 1 from h]; push_cast; nlinarith only [hL_ge3]
        · rw [show B_const = ⌈64 / (ε * M_bud)⌉₊ + 1 from h]; push_cast
          have hcl := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 64 / (ε * M_bud) by dsimp only [M_bud]; positivity)).le
          linarith only [hcl, h64]
      have hceil_le : ((⌈8 / ε⌉₊ : ℕ) : ℝ) ≤ 9 / ε := by
        have h1 := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 / ε by positivity)).le
        have h2 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr (by linarith only [hε_le])
        linarith only [h1, h2, show 8 / ε + 1 / ε = 9 / ε by ring]
      have hlog_Cpig : Real.log C_pig ≤ (ε / 30) * L := by
        have hB1 : (1 : ℝ) ≤ (B_const : ℝ) ^ (⌈8 / ε⌉₊) := one_le_pow₀ (by exact_mod_cast le_max_left 1 _)
        have hC_le : C_pig ≤ 74 * (L ^ 2) ^ (⌈8 / ε⌉₊) := by
          dsimp only [C_pig]
          have hpow := pow_le_pow_left₀ (Nat.cast_nonneg B_const) hB_le (⌈8 / ε⌉₊)
          linarith only [hB1, hpow]
        have h1 := Real.log_le_log (by dsimp only [C_pig]; positivity) hC_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_ofNat, ← hL2_eq] at h1
        have hlog74 : Real.log 74 ≤ 5 := by
          have he27 : (2.7 : ℝ) ≤ Real.exp 1 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
            simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith only [h]
          have h5' : (74 : ℝ) ≤ Real.exp 5 := by
            calc (74 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
              _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he27 5
              _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
          have := Real.log_le_log (by norm_num) h5'; rwa [Real.log_exp] at this
        have hprod : (⌈8 / ε⌉₊ : ℝ) * (2 * L2) ≤ 18 * L2 ^ 2 := by
          calc (⌈8 / ε⌉₊ : ℝ) * (2 * L2) ≤ (9 / ε) * (2 * L2) := mul_le_mul_of_nonneg_right hceil_le (by positivity)
            _ = 18 * (1 / ε) * L2 := by ring
            _ ≤ 18 * L2 * L2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_eps_le (by norm_num)) (by positivity)
            _ = 18 * L2 ^ 2 := by ring
        have h18 : 5 + 18 * L2 ^ 2 ≤ (1 / 30) * (1000 * L ^ ((3 : ℝ) / 4)) := by
          have hL2sq : L2 ^ 2 ≤ L ^ ((1 : ℝ) / 5) := by
            have hsq := pow_le_pow_left₀ (by positivity) hL2_le_L10 2
            rwa [← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 2, ← Real.rpow_mul hL_pos.le,
                show ((1 : ℝ) / 10) * ((2 : ℕ) : ℝ) = 1 / 5 by norm_num] at hsq
          have hmono : L ^ ((1 : ℝ) / 5) ≤ L ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge3]) (by norm_num)
          have hL34_ge1 : (1 : ℝ) ≤ L ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith only [hL_ge3]) (by norm_num)
          linarith only [hL2sq, hmono, hL34_ge1]
        linarith only [h1, hlog74, hprod, h18, hεL_ge]
      rw [Real.rpow_def_of_pos hR_pos]
      calc C_pig = Real.exp (Real.log C_pig) := (Real.exp_log (by dsimp only [C_pig]; positivity)).symm
        _ ≤ Real.exp (L * (ε / 30)) := Real.exp_le_exp.mpr (by linarith only [hlog_Cpig])
    have h8 : (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L ≤ (R : ℝ) ^ (ε / 6) := by
      have hle : (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L ≤ L ^ (30 : ℕ) := by
        have hMf : (M_fejer : ℝ) ≤ 32 * L ^ 2 := by
          dsimp only [M_fejer]; push_cast
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hNbuck_L 2) (by norm_num)
        have h16δ : 16 / (ε * δ) ≤ L ^ 4 := by
          have h1 : 16 / (ε * δ) ≤ 512 * (1 / ε) ^ 3 := by
            rw [div_le_iff₀ (by dsimp only [δ]; positivity)]
            have h2 : 512 * (1 / ε) ^ 3 * (ε * (ε ^ 2 / 32)) = 16 := by field_simp [hε_pos.ne']; ring
            have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_ge hε_pos.le) (show (0 : ℝ) ≤ 512 * (1 / ε) ^ 3 by positivity)
            linarith only [h2, h3]
          calc 16 / (ε * δ) ≤ 512 * (1 / ε) ^ 3 := h1
            _ ≤ L * L ^ 3 := mul_le_mul (by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)])
                (pow_le_pow_left₀ (by positivity) (le_trans hinv_eps_le hL_ge_L2) 3) (by positivity) hL_pos.le
            _ = L ^ 4 := by ring
        have hbr : 2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1 ≤ L ^ 5 := by
          have hL4 : 64 * L ^ 2 + 1 ≤ L ^ 4 := by
            have h65 : (65 : ℝ) ≤ L ^ 2 := by
              have h1e := Real.add_one_le_exp ((10 : ℝ) ^ 40)
              nlinarith only [hL_ge_exp40, h1e, hL_ge3]
            nlinarith only [h65, pow_pos hL_pos 2, hL_ge3]
          have h2L4 : 2 * L ^ 4 ≤ L ^ 5 := by nlinarith only [hL_ge3, pow_pos hL_pos 4]
          linarith only [hMf, h16δ, hL4, h2L4]
        have h8e : 8 / ε ≤ L ^ 2 := by
          have : 8 / ε = 8 * (1 / ε) := by ring
          have h8L : (8 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          rw [this]; calc 8 * (1 / ε) ≤ L * L := mul_le_mul h8L (le_trans hinv_eps_le hL_ge_L2) (by positivity) hL_pos.le
            _ = L ^ 2 := by ring
        calc (2 * (M_fejer : ℝ) + 16 / (ε * δ) + 1) * (8 / ε) * L
            ≤ L ^ 5 * L ^ 2 * L := mul_le_mul_of_nonneg_right (mul_le_mul hbr h8e (by positivity) (by positivity)) hL_pos.le
          _ = L ^ 8 := by ring
          _ ≤ L ^ (30 : ℕ) := hL_le_L30 8 (by omega)
      exact le_trans hle (by simpa only [show (1 / 6 : ℝ) * ε = ε / 6 by ring] using hL_pow_le_R (1 / 6) (by norm_num) (by norm_num))
    have h9 : C_fejer * L ^ 2 < (R : ℝ) ^ (ε / 10) := by
      have hle : C_fejer * L ^ 2 < L ^ (30 : ℕ) := by
        have hMf : (M_fejer : ℝ) ≤ L ^ 3 := by
          dsimp only [M_fejer]; push_cast
          have h32L : (32 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          calc 32 * (N_buck : ℝ) ^ 2 ≤ L * L ^ 2 := mul_le_mul h32L (pow_le_pow_left₀ (Nat.cast_nonneg _) hNbuck_L 2) (by positivity) hL_pos.le
            _ = L ^ 3 := by ring
        have hCeX : C_eX ≤ L ^ 4 := by
          have h1 : C_eX ≤ 110 * (K_step : ℝ) * (1 / ε) ^ 2 := by
            dsimp only [C_eX]
            rw [div_le_iff₀ (by positivity)]
            have h2 : 110 * (K_step : ℝ) * (1 / ε) ^ 2 * (ε * ((5 / 16) * ε)) = (550 / 16) * (K_step : ℝ) := by field_simp [hε_pos.ne']; ring
            have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγp_ge hε_pos.le) (show (0 : ℝ) ≤ 110 * (K_step : ℝ) * (1 / ε) ^ 2 by positivity)
            have hKnn : (0 : ℝ) ≤ (K_step : ℝ) := Nat.cast_nonneg K_step
            linarith only [h2, h3, hKnn]
          have h110L : (110 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          calc C_eX ≤ 110 * (K_step : ℝ) * (1 / ε) ^ 2 := h1
            _ ≤ L * L * L ^ 2 := mul_le_mul (mul_le_mul h110L hK_L (Nat.cast_nonneg _) hL_pos.le)
                (pow_le_pow_left₀ (by positivity) (le_trans hinv_eps_le hL_ge_L2) 2) (by positivity) (by positivity)
            _ = L ^ 4 := by ring
        have h12 : 1 + 12 * C_eX ≤ L ^ 5 := by
          have h13 : (13 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
          have h1L : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL_ge3])
          have h13L : 13 * L ^ 4 ≤ L ^ 5 := by nlinarith only [h13, pow_pos hL_pos 4]
          linarith only [hCeX, h1L, h13L]
        have h64L : (64 : ℝ) ≤ L := by linarith only [hL_ge_exp40, Real.add_one_le_exp ((10 : ℝ) ^ 40)]
        have hCf_le : C_fejer * L ^ 2 ≤ L ^ 14 := by
          dsimp only [C_fejer]
          calc 64 * (M_fejer : ℝ) ^ 2 * (1 + 12 * C_eX) * L ^ 2
              ≤ L * (L ^ 3) ^ 2 * L ^ 5 * L ^ 2 := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul h64L
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) hMf 2) (by positivity) hL_pos.le) h12 (by dsimp only [C_eX]; positivity) (by positivity)) (by positivity)
            _ = L ^ 14 := by ring
        have hlt : L ^ 14 < L ^ (30 : ℕ) := pow_lt_pow_right₀ (by linarith only [hL_ge3]) (by omega)
        exact lt_of_le_of_lt hCf_le hlt
      exact lt_of_lt_of_le hle (by simpa only [show (1 / 10 : ℝ) * ε = ε / 10 by ring] using hL_pow_le_R (1 / 10) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hlogc_le_R⟩
  -- Dispatch `p` to whichever of `a`, `b`, `c_nat` it divides!
  have hlog_a_le : Real.log (a : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast (by omega : a ≤ c_nat))
  have hlog_b_le : Real.log (b : ℝ) ≤ H := Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast (by omega : b ≤ c_nat))
  have hp_dvd_abc : p ∣ a * b * c_nat := Nat.dvd_of_mem_primeFactors hp_pf
  rcases hp_pr.dvd_mul.mp hp_dvd_abc with hp_ab | hp_c
  · rcases hp_pr.dvd_mul.mp hp_ab with hp_a | hp_b
    · have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_a h)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd hp_a h)
      have hfact_eq : (a * b * c_nat).factorization p = a.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_nb, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_p = ((a.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * b * a = a * b * c_nat := by ring
      exact kill_at_weighted_prime_sharp hc1 hb ha hcop_bc.symm hcop_ac.symm hcop.symm
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos
        le_rfl hlog_b_le hlog_a_le hgap_c' hgap_b' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_a, by omega⟩) hp_big (by rwa [← hγ_eq]) hH_big hR_r
        (by rw [← hγ_eq]; exact h10_thresh)
    · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd h hp_b)
      have hp_nc : ¬ p ∣ c_nat := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd hp_b h)
      have hfact_eq : (a * b * c_nat).factorization p = b.factorization p := by
        rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
        simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nc]
      have hγ_eq : γ_p = ((b.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
      have hmul_eq : c_nat * a * b = a * b * c_nat := by ring
      exact kill_at_weighted_prime_sharp hc1 ha hb hcop_ac.symm hcop_bc.symm hcop
        (Or.inr (by omega)) (by rw [hmul_eq]) hε_pos hε_le hH_pos
        le_rfl hlog_a_le hlog_b_le hgap_c' hgap_a' (by rwa [hmul_eq])
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_b, by omega⟩) hp_big (by rwa [← hγ_eq]) hH_big hR_r
        (by rw [← hγ_eq]; exact h10_thresh)
  · have hp_na : ¬ p ∣ a := fun h => hp_pr.not_dvd_one (hcop_ac ▸ Nat.dvd_gcd h hp_c)
    have hp_nb : ¬ p ∣ b := fun h => hp_pr.not_dvd_one (hcop_bc ▸ Nat.dvd_gcd h hp_c)
    have hfact_eq : (a * b * c_nat).factorization p = c_nat.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_mul (by omega) (by omega)]
      simp [Nat.factorization_eq_zero_of_not_dvd hp_na, Nat.factorization_eq_zero_of_not_dvd hp_nb]
    have hγ_eq : γ_p = ((c_nat.factorization p : ℝ) * Real.log (p : ℝ)) / H := by dsimp only [γ_p, γ_fn]; rw [hfact_eq]
    exact kill_at_weighted_prime_sharp ha hb hc1 hcop hcop_ac hcop_bc
      (Or.inl habc) rfl hε_pos hε_le hH_pos
      hlog_a_le hlog_b_le le_rfl hgap_a' hgap_b' hsmooth
      (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_c, by omega⟩) hp_big (by rwa [← hγ_eq]) hH_big hR_r
      (by rw [← hγ_eq]; exact h10_thresh)

/-- **주 정리 62.2 (`unconditional_global_sharp_subpolynomial_frey_szpiro` — 첨예 부다항식 Frey–Szpiro 정리!!)**:
절대 상수 $C > 0$가 존재하여, 모든 서로소 $a + b = c$의 Frey 타원곡선에서
$$\log \max(|\Delta(E_{a,b})|, |c_4(E_{a,b})|^3) \le
  \exp\!\left(C \cdot \frac{\log N \cdot (\log_3 N)^3}{\log_2 N}\right)$$
($N = \operatorname{rad}(\Delta(E_{a,b}))$)이 성립한다! -/
theorem unconditional_global_sharp_subpolynomial_frey_szpiro :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b c : ℕ), 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let N : ℝ := (rad (freyCurve a b).Δ.natAbs : ℝ)
        Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ))) ≤
          Real.exp (C * Real.log N * ((log3R N) ^ (3 : ℕ) / log2R N)) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := unconditional_global_sharp_subpolynomial_abc
  refine ⟨C0 + 10, by linarith only [hC0_pos], ?_⟩
  intro a b c ha hb hcop habc N
  have hmain := hC0 a b c ha hb hcop habc
  have hN_eq : N = (rad (a * b * c) : ℝ) := by dsimp only [N]; rw [freyCurve_rad_Δ_eq ha hb hcop habc]
  rw [hN_eq]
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
  set X_R : ℝ := Real.log (R : ℝ) * ((log3R (R : ℝ)) ^ (3 : ℕ) / log2R (R : ℝ))
  have hXR_ge : (1 : ℝ) / 2 ≤ X_R := by
    set L : ℝ := Real.log (R : ℝ)
    set L2 : ℝ := log2R (R : ℝ)
    set L3 : ℝ := log3R (R : ℝ)
    have hL69 : (69 : ℝ) / 100 ≤ L := by
      have h1 := Real.log_two_gt_d9
      have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hR_r
      linarith only [h1, h2]
    have hL2_gt1 : 1 < L2 := log2R_gt_one_sharp (R : ℝ)
    have hL3_gt1 : 1 < L3 := log3R_gt_one_sharp (R : ℝ)
    have hL2_le_2L : L2 ≤ 2 * L := by
      dsimp only [L2, log2R]
      by_cases h : L ≤ 3
      · rw [max_eq_left h]
        have hlog3_le : Real.log 3 ≤ 1.15 := by
          have he : (3 : ℝ) ≤ Real.exp (1.15 : ℝ) := by
            have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.15) 5
            simp [Finset.sum_range_succ, Nat.factorial] at h1; norm_num at h1; linarith only [h1]
          have := Real.log_le_log (by norm_num) he; rwa [Real.log_exp] at this
        linarith only [hlog3_le, hL69]
      · push Not at h; rw [max_eq_right h.le]; exact le_trans (log_le_half_self_sharp (by linarith only [h])) (by linarith only [h])
    dsimp only [X_R]
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hL2_gt1])]
    have h1 : (1 : ℝ) ≤ L3 ^ (3 : ℕ) := one_le_pow₀ hL3_gt1.le
    nlinarith only [hL2_le_2L, h1, hL69]
  have h20_le : 20 ≤ Real.exp (10 * X_R) := by
    have h1 : (5 : ℝ) ≤ 10 * X_R := by linarith only [hXR_ge]
    have h2 : (20 : ℝ) ≤ Real.exp (5 : ℝ) := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h3; norm_num at h3; linarith only [h3]
    exact le_trans h2 (Real.exp_le_exp.mpr h1)
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (C0 * X_R) := Real.one_le_exp (by nlinarith only [hC0_pos, hXR_ge])
  have hmain' : Real.log (c : ℝ) ≤ Real.exp (C0 * X_R) := by
    simpa only [X_R, mul_assoc] using hmain
  calc Real.log (max ((freyCurve a b).Δ.natAbs : ℝ) (((freyCurve a b).c₄.natAbs : ℝ) ^ (3 : ℕ)))
      ≤ 14 + 6 * Real.log (c : ℝ) := by linarith only [hlog_max, hlog110k]
    _ ≤ 14 + 6 * Real.exp (C0 * X_R) := by linarith only [hmain']
    _ ≤ 20 * Real.exp (C0 * X_R) := by linarith only [h1_le_exp]
    _ ≤ Real.exp (10 * X_R) * Real.exp (C0 * X_R) := mul_le_mul_of_nonneg_right h20_le (Real.exp_pos _).le
    _ = Real.exp ((C0 + 10) * Real.log (R : ℝ) * ((log3R (R : ℝ)) ^ (3 : ℕ) / log2R (R : ℝ))) := by
        rw [← Real.exp_add]; congr 1; dsimp only [X_R]; ring

end SharpSubpolynomialAbc

end AbcResearch
