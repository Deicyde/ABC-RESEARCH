import AbcResearch.AbcBounds.SubpolynomialMinimaxPStarAbcAndCompositeRadicalShearedEngine

/-!
# 모듈 112: 합성 근기 이진-버킷 전단 행렬식 엔진 및 제3항 무제한 소인수 `abc` 정리

모듈 109 제1부에서 구축한 **합성 근기 동시 전단 행렬식 정리**
(`det_rect_sheared_r_composite_radical_val_ge`, `composite_radical_det_num_dvd`,
`exists_dyadic_valuation_bucket_composite_weight`)를
**합성 무제곱 법 $M_S = \prod_{p \in S} p$ 위의 충돌 파이버(`exists_composite_collision_fiber_subexp`)**와
**합성 근기 전단 모순 엔진(`composite_sheared_r_dim_contradiction_given_tuple`)**으로 완전 확장한다!

## 왜 단일-소수 방법을 본질적으로 돌파하는가?
- 모듈 93, 94, 95, 111의 모든 단일-소수 $p$-진/전단 정리는 $k = |S_{>T}(a b c)| = |S_{>T}(x y)| + |S_{>T}(z)|$에
  지수적으로 의존했다 ($\exp(3000 k \log_2 R)$). 따라서 $z$가 $w^2$ 또는 $w^r$처럼
  고지수 소인수를 **무제한으로 많이** ($\omega_{>T}(z) \to \infty$) 포함하면 완전히 무력화되었다.
- 본 모듈의 **합성 근기 이진-버킷 전단 엔진**은:
  1. $z$의 고지수 소인수 집합 $S_{>T}(z)$를 이진 지수 버킷 $S_j = \{p \mid z : 2^j \le v_p(z) < 2^{j+1}\}$로 분할하여
     합성 무제곱 법 $M_j = \prod_{p \in S_j} p$에서 공통 지수 $m = 2^j$로 **동시에** 전단한다;
  2. 이진 버킷 비중 $\gamma = \frac{2^j \log M_j}{H} \ge \frac{5}{16(\log_2 H + 2)}$가
     **$|S_{>T}(z)|$와 $\omega(z)$에 완전히 무관**하다;
  3. 소인수 합-곱 부등식 $\sum_{p \in S_0} p \le \prod_{p \in S_0} p$를 통해
     작은 $M_j$ 분기에서도 모듈 109의 `bundled_padic_single_prime_bound`를 $S_j$ 전체에 합산하여
     **$|S_{>T}(z)|$에 완전히 무관한** $M_j$-선형 상계를 얻는다;
  4. 결과적으로 $(x, y)$의 고지수 소인수 개수 $k_{xy} = |S_{>T}(x y)|$에만 의존하고
     제3항 $z$의 소인수 개수 $|S_{>T}(z)|, \omega(z)$에는 **전혀 의존하지 않는**
     부다항식-$M_z$ `abc` 정리(`unconditional_composite_radical_unbounded_third_term_abc`)를
     **완전히 무조건적으로** (`sorry`, `admit`, 커스텀 `axiom` 0개) 증명한다!
-/

namespace AbcResearch

open Nat Finset Matrix
open scoped Classical

section CompositeRadicalShearedAbc

/-! ## 제1부: 소수 합-곱 부등식 및 합성 근기 묶음 $p$-진 Baker 합산 상계 -/

/-- **보조정리 112.1a (`finset_sum_le_prod_of_ge_two`)**:
모든 원소가 $\ge 2$인 임의의 유한 자연수 집합 $S$에 대해 $\sum_{p \in S} p \le \prod_{p \in S} p$이다! -/
theorem finset_sum_le_prod_of_ge_two (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (∑ p ∈ S, p) ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha2 : 2 ≤ a := hS a (Finset.mem_insert_self a s)
    have hs2 : ∀ p ∈ s, 2 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hih := ih hs2
    by_cases hse : s = ∅
    · subst hse; simp
    · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hse
      obtain ⟨q, hq⟩ := hsne
      have hprod2 : 2 ≤ ∏ p ∈ s, p := by
        have hq2 : 2 ≤ q := hs2 q hq
        have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => by have := hs2 p hp; omega
        exact le_trans hq2 (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hq))
      nlinarith only [ha2, hih, hprod2]

/-- **정리 112.1b (`bundled_padic_composite_radical_bound` — 제3항 $|S_0|$ 무관 합성 근기 $p$-진 Baker 상계)**:
서로소 세 수 $x, y, z \ge 1$ ($z - y = x$ 또는 $z + y = x$)와 $x$의 임의의 소인수 부분집합
$S_0 \subseteq x.\mathrm{primeFactors}$에 대해, $M_0 := \prod_{p \in S_0} p$라 두면
$|S_0|$에 **전혀 의존하지 않고** (오직 $k_{yz} = |S_{>T}(y z)|$에만 의존!):
$$\sum_{p \in S_0} v_p(x) \log p \;\le\;
  M_0 \cdot T^2 (\log(T + 2) + 2)^3 \cdot
  \exp\!\Bigl(1150 (k_{yz} + 1)\bigl(\log(k_{yz} + 2) + \log(\log R + 2)\bigr)\Bigr) \cdot
  \bigl(\log(\log(\max(y, z)) + 2) + 2\bigr)^3.$$ -/
theorem bundled_padic_composite_radical_bound
    {x y z T : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z)
    (hrel : (z : ℤ) - (y : ℤ) = (x : ℤ) ∨ (z : ℤ) + (y : ℤ) = (x : ℤ))
    (hT : 1 ≤ T)
    (S₀ : Finset ℕ) (hS₀ : S₀ ⊆ x.primeFactors) :
    let R : ℕ := rad (x * y * z)
    let k : ℕ := (largeValPrimes (y * z) T).card
    (∑ p ∈ S₀, (x.factorization p : ℝ) * Real.log (p : ℝ)) ≤
      ((∏ p ∈ S₀, p : ℕ) : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
        Real.exp (1150 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) *
        (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
  intro R k
  set C : ℝ := (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
    Real.exp (1150 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) *
    (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ)
  have hC_nn : 0 ≤ C := by
    have hT0 : 0 ≤ Real.log ((T : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
    have hm1 : (1 : ℝ) ≤ max (y : ℝ) (z : ℝ) := le_trans (by exact_mod_cast hy) (le_max_left _ _)
    have hm0 : 0 ≤ Real.log (max (y : ℝ) (z : ℝ)) := Real.log_nonneg hm1
    have hlm0 : 0 ≤ Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) := Real.log_nonneg (by linarith)
    dsimp only [C]; positivity
  have hterm : ∀ p ∈ S₀, (x.factorization p : ℝ) * Real.log (p : ℝ) ≤ (p : ℝ) * C := fun p hp => by
    have hpx : p ∈ x.primeFactors := hS₀ hp
    have h1 := bundled_padic_single_prime_bound hx hy hz hxy hxz hyz hrel hT
      (Nat.prime_of_mem_primeFactors hpx) (Nat.dvd_of_mem_primeFactors hpx)
    dsimp only [C]; linarith only [h1, show (p : ℝ) * ((T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
      Real.exp (1150 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) *
      (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ)) =
      (p : ℝ) * (T : ℝ) ^ (2 : ℕ) * (Real.log ((T : ℝ) + 2) + 2) ^ (3 : ℕ) *
      Real.exp (1150 * (((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) + Real.log (Real.log (R : ℝ) + 2)))) *
      (Real.log (Real.log (max (y : ℝ) (z : ℝ)) + 2) + 2) ^ (3 : ℕ) by ring]
  have hsum_le : (∑ p ∈ S₀, p) ≤ ∏ p ∈ S₀, p :=
    finset_sum_le_prod_of_ge_two S₀ fun p hp => (Nat.prime_of_mem_primeFactors (hS₀ hp)).two_le
  have hsum_r : (∑ p ∈ S₀, (p : ℝ)) ≤ ((∏ p ∈ S₀, p : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hsum_le
  calc (∑ p ∈ S₀, (x.factorization p : ℝ) * Real.log (p : ℝ))
      ≤ ∑ p ∈ S₀, (p : ℝ) * C := Finset.sum_le_sum hterm
    _ = (∑ p ∈ S₀, (p : ℝ)) * C := (Finset.sum_mul S₀ _ C).symm
    _ ≤ ((∏ p ∈ S₀, p : ℕ) : ℝ) * C := mul_le_mul_of_nonneg_right hsum_r hC_nn
    _ = _ := by dsimp only [C]; ring

/-! ## 제2부: 합성 무제곱 법 $M_S = \prod_{p \in S} p$ 위의 충돌 파이버 정리 -/

set_option maxHeartbeats 800000 in
/-- **정리 112.2a (`exists_composite_collision_fiber_subexp` — 합성 무제곱 법 $M_S$ 위의 충돌 파이버)**:
임의의 비공 유한 소수 집합 $S_{\mathrm{mod}}$와 합성 무제곱 법 $M_S := \prod_{p \in S_{\mathrm{mod}}} p$에 대해,
$q_k \notin S_{\mathrm{mod}}$인 소수들 $q_0, \dots, q_{s-1}$과 구간 $[Q/16+1, Q]$ ($Q < M_S$) 안의
$S_{\mathrm{mod}} \cup \{q_0\}$과 서로소인 소수 승수 집합 $D_{\mathrm{set}}$을 이용해,
$(\mathbb{Z}/M_S\mathbb{Z})^\times \times (\mathrm{Fin}(s-1) \to \mathrm{Fin}\,B)$ 비둘기집으로
크기 $\ge N_{\mathrm{fib}}$인 차이 집합 $H \subseteq [1, U_{\mathrm{cnt}}]$를 추출한다.
모든 $h \in H$와 **모든 $p \in S_{\mathrm{mod}}$에서 동시에**
$\beta_h \ne 0, 1$ 및 `QValGe p 0 β_h`, `QValGe p 0 β_h⁻¹`, `QValGe p 1 (β_h - 1)`이 성립한다! -/
theorem exists_composite_collision_fiber_subexp
    {s U_cnt B Q N_fib : ℕ} (hs : 1 ≤ s)
    (S_mod : Finset ℕ) (hS_ne : S_mod.Nonempty) (hS_pr : ∀ p ∈ S_mod, p.Prime)
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    (hq_prime : ∀ k, (q k).Prime)
    (hq_inj : Function.Injective q)
    (hq_not_S : ∀ k, q k ∉ S_mod)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (he_pos : ∀ k, 1 ≤ e k)
    (hB_pos : 1 ≤ B) (hQ_ge16 : 16 ≤ Q)
    (hQ_lt_MS : Q < ∏ p ∈ S_mod, p) (hN_pos : 1 ≤ N_fib)
    (hpigeon :
      let M_S : ℕ := ∏ p ∈ S_mod, p
      let D_set : Finset ℕ := (primesInBand (Q / 16 + 1) Q).filter (fun d => d ∉ S_mod ∧ d ≠ q ⟨0, hs⟩)
      N_fib * (M_S * B ^ (s - 1)) < U_cnt * D_set.card) :
    ∃ (H : Finset ℕ) (d₀ : ℕ) (v : ℕ → Fin s → ℤ) (d : ℕ → ℕ),
      H.Nonempty ∧
      N_fib ≤ H.card ∧
      (∀ h ∈ H, 1 ≤ h ∧ h ≤ U_cnt) ∧
      1 ≤ d₀ ∧ d₀ ≤ Q ∧
      (∀ h ∈ H, 1 ≤ d h ∧ d h ≤ Q) ∧
      (∀ h ∈ H, v h ⟨0, hs⟩ = (h : ℤ)) ∧
      (∀ h ∈ H, ∀ k : Fin s,
        |(v h k : ℝ) - ((h : ℝ) / (e ⟨0, hs⟩ : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ)) ∧
      (∀ h ∈ H,
        let β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ k * v h k)) * (d h : ℚ) / (d₀ : ℚ)
        β ≠ 0 ∧ β ≠ 1 ∧
        ∀ p ∈ S_mod, QValGe p 0 β ∧ QValGe p 0 β⁻¹ ∧ QValGe p 1 (β - 1)) := by
  set M_S : ℕ := ∏ p ∈ S_mod, p
  have hMS_pos : 0 < M_S := Finset.prod_pos fun p hp => (hS_pr p hp).pos
  haveI : NeZero M_S := ⟨hMS_pos.ne'⟩
  set k0 : Fin s := ⟨0, hs⟩
  set e0 : ℕ := e k0
  have he0_pos : 0 < e0 := he_pos k0
  let u_fn : ℕ → Fin s → ℕ := fun u0 k => (u0 * e k) / e0
  have hu_fn_0 : ∀ u0 : ℕ, u_fn u0 k0 = u0 := fun u0 => Nat.mul_div_cancel u0 he0_pos
  set D_set : Finset ℕ := (primesInBand (Q / 16 + 1) Q).filter (fun d => d ∉ S_mod ∧ d ≠ q k0)
  set Dom : Finset (ℕ × ℕ) := Finset.range U_cnt ×ˢ D_set
  have hq_cop_MS : ∀ k : Fin s, (q k).Coprime M_S := fun k => by
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hne : q k ≠ p := fun h => hq_not_S k (h ▸ hp)
    exact (Nat.coprime_primes (hq_prime k) (hS_pr p hp)).mpr hne
  have hq_unit : ∀ k : Fin s, IsUnit (q k : ZMod M_S) := fun k =>
    (ZMod.isUnit_iff_coprime (q k) M_S).mpr (hq_cop_MS k)
  have hd_pr : ∀ d ∈ D_set, d.Prime := fun d hd =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
  have hd_cop_MS : ∀ d ∈ D_set, d.Coprime M_S := fun d hd => by
    have hd_not : d ∉ S_mod := (Finset.mem_filter.mp hd).2.1
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hne : d ≠ p := fun h => hd_not (h ▸ hp)
    exact (Nat.coprime_primes (hd_pr d hd) (hS_pr p hp)).mpr hne
  have hd_unit : ∀ d ∈ D_set, IsUnit (d : ZMod M_S) := fun d hd =>
    (ZMod.isUnit_iff_coprime d M_S).mpr (hd_cop_MS d hd)
  have hd_Icc : ∀ d ∈ D_set, 1 ≤ d ∧ d ≤ Q := fun d hd => by
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    exact ⟨by omega, h1.2⟩
  let resUnit : (x : ℕ × ℕ) → x ∈ Dom → (ZMod M_S)ˣ := fun x hx =>
    (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn x.1 k : ℤ))) *
      (hd_unit x.2 (Finset.mem_product.mp hx).2).unit
  let buckMap : ℕ → (Fin (s - 1) → Fin B) := fun t j =>
    ⟨(B * ((t * e ⟨j.1 + 1, by omega⟩) % e0)) / e0, by
      have hmod : (t * e ⟨j.1 + 1, by omega⟩) % e0 < e0 := Nat.mod_lt _ he0_pos
      exact (Nat.div_lt_iff_lt_mul he0_pos).mpr (Nat.mul_lt_mul_of_pos_left hmod hB_pos)⟩
  let f : ℕ × ℕ → (ZMod M_S)ˣ × (Fin (s - 1) → Fin B) := fun x =>
    if hx : x ∈ Dom then (resUnit x hx, buckMap x.1)
    else (1, fun _ => ⟨0, hB_pos⟩)
  set Cod : Finset ((ZMod M_S)ˣ × (Fin (s - 1) → Fin B)) := Finset.univ
  have hcod_card_le : Cod.card ≤ M_S * B ^ (s - 1) := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.totient_le M_S)
  have hdom_gt : Cod.card * N_fib < Dom.card := by
    rw [Finset.card_product, Finset.card_range]
    calc Cod.card * N_fib ≤ (M_S * B ^ (s - 1)) * N_fib := Nat.mul_le_mul_right N_fib hcod_card_le
      _ = N_fib * (M_S * B ^ (s - 1)) := Nat.mul_comm _ _
      _ < U_cnt * D_set.card := hpigeon
  obtain ⟨y_fib, _, hy_big⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f := f) (fun _ _ => Finset.mem_univ _) hdom_gt
  set F : Finset (ℕ × ℕ) := Dom.filter (fun x => f x = y_fib)
  have hF_card : N_fib < F.card := hy_big
  have hF_sub : F ⊆ Dom := Finset.filter_subset _ _
  have hF_eq : ∀ x₁ (hx₁ : x₁ ∈ F), ∀ x₂ (hx₂ : x₂ ∈ F),
      resUnit x₁ (hF_sub hx₁) = resUnit x₂ (hF_sub hx₂) ∧ buckMap x₁.1 = buckMap x₂.1 := fun x₁ hx₁ x₂ hx₂ => by
    have h1 : f x₁ = f x₂ := (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
    have hd1 : x₁ ∈ Dom := hF_sub hx₁
    have hd2 : x₂ ∈ Dom := hF_sub hx₂
    dsimp only [f] at h1
    simp only [hd1, hd2, ↓reduceDIte] at h1
    exact Prod.mk.inj h1
  have hfst_inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ hfst
    have hres := (hF_eq x₁ hx₁ x₂ hx₂).1
    have hd1 : x₁.2 ∈ D_set := (Finset.mem_product.mp (hF_sub hx₁)).2
    have hd2 : x₂.2 ∈ D_set := (Finset.mem_product.mp (hF_sub hx₂)).2
    have hres_eq : (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn x₁.1 k : ℤ))) * (hd_unit x₁.2 hd1).unit =
        (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn x₂.1 k : ℤ))) * (hd_unit x₂.2 hd2).unit := hres
    have hprod_eq : (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn x₁.1 k : ℤ))) =
        (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn x₂.1 k : ℤ))) := by rw [hfst]
    have hmul_eq : (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn x₂.1 k : ℤ))) * (hd_unit x₁.2 hd1).unit =
        (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn x₂.1 k : ℤ))) * (hd_unit x₂.2 hd2).unit := by
      rw [hprod_eq] at hres_eq; exact hres_eq
    have hdu : (hd_unit x₁.2 hd1).unit = (hd_unit x₂.2 hd2).unit := mul_left_cancel hmul_eq
    have hd_mod : (x₁.2 : ZMod M_S) = (x₂.2 : ZMod M_S) := by
      have := congrArg Units.val hdu
      rwa [(hd_unit x₁.2 hd1).unit_spec, (hd_unit x₂.2 hd2).unit_spec] at this
    have hd_eq : x₁.2 = x₂.2 := by
      have h1 : x₁.2 % M_S = x₂.2 % M_S := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val hd_mod
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (hd_Icc x₁.2 hd1).2 hQ_lt_MS),
          Nat.mod_eq_of_lt (lt_of_le_of_lt (hd_Icc x₂.2 hd2).2 hQ_lt_MS)] at h1
      exact h1
    exact Prod.ext hfst hd_eq
  set S_t : Finset ℕ := F.image Prod.fst
  have hSt_card : N_fib < S_t.card := by rw [Finset.card_image_of_injOn hfst_inj]; exact hF_card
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
  have hd_D : ∀ h ∈ H, d_fn h ∈ D_set := fun h hh => (Finset.mem_product.mp (hF_sub (hd_fn_F h hh))).2
  have hv_k0 : ∀ h ∈ H, v_fn h k0 = (h : ℤ) := fun h _ => by
    dsimp only [v_fn]; rw [hu_fn_0, hu_fn_0]; push_cast; ring
  refine ⟨H, d₀, v_fn, d_fn, hH_ne, hH_card,
    fun h hh => ⟨(hH_mem_St h hh).2.1, (hH_mem_St h hh).2.2⟩,
    (hd_Icc d₀ hd0_D).1, (hd_Icc d₀ hd0_D).2,
    fun h hh => hd_Icc (d_fn h) (hd_D h hh),
    hv_k0, ?_, ?_⟩
  · -- Bucket error `≤ 1 / B`:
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
        dsimp only [buckMap] at h1; rwa [hjk] at h1
      set m1 := ((n₀ + h) * e k) % e0
      set m0 := (n₀ * e k) % e0
      have hm_diff : |(m1 : ℝ) - (m0 : ℝ)| ≤ (e0 : ℝ) / (B : ℝ) := by
        set r_b := (B * m1) / e0
        have hr1_lo : r_b * e0 ≤ B * m1 := by dsimp only [r_b]; rw [Nat.mul_comm]; exact Nat.mul_div_le (B * m1) e0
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
        · have hsub : (m0 : ℝ) - (m1 : ℝ) ≤ (e0 : ℝ) / (B : ℝ) := by rw [le_div_iff₀ hB_r]; nlinarith only [h1, h4, hB_r]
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
  · -- Simultaneous `β ≠ 0, β ≠ 1`, and `∀ p ∈ S_mod, QValGe p 0 β ∧ QValGe p 0 β⁻¹ ∧ QValGe p 1 (β - 1)`!
    intro h hh
    dsimp only
    set β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ k * v_fn h k)) * (d_fn h : ℚ) / (d₀ : ℚ)
    have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_prime k).ne_zero
    have hd0_pos : 0 < d₀ := (hd_Icc d₀ hd0_D).1
    have hdh_pos : 0 < d_fn h := (hd_Icc (d_fn h) (hd_D h hh)).1
    have hd0_ne0 : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0_pos.ne'
    have hdh_ne0 : (d_fn h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdh_pos.ne'
    have hβ_ne0 : β ≠ 0 :=
      div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_ne0 k)) hdh_ne0) hd0_ne0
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
        push_cast; rw [← Finset.prod_div_distrib]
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
        have hq_eq : (numN : ℚ) = (denN : ℚ) := by rw [hβ_eq_frac] at hβ1; exact (div_eq_one_iff_eq hden_ne).mp hβ1
        exact_mod_cast hq_eq
      have hv0_pos : 0 < v_fn h k0 := by rw [hv_k0 h hh]; have := (hH_mem_St h hh).2.1; omega
      have hσ_ne : σ k0 ≠ 0 := by rcases hσ k0 with h1 | h1 <;> rw [h1] <;> norm_num
      have heff_ne0 : e_eff k0 ≠ 0 := mul_ne_zero hσ_ne (by omega)
      have hq0_pr : (q k0).Prime := hq_prime k0
      have hnot_dvd_d0 : ¬ q k0 ∣ d₀ := fun hdvd =>
        (Finset.mem_filter.mp hd0_D).2.2 ((Nat.prime_dvd_prime_iff_eq hq0_pr (hd_pr d₀ hd0_D)).mp hdvd).symm
      have hnot_dvd_dh : ¬ q k0 ∣ d_fn h := fun hdvd =>
        (Finset.mem_filter.mp (hd_D h hh)).2.2 ((Nat.prime_dvd_prime_iff_eq hq0_pr (hd_pr (d_fn h) (hd_D h hh))).mp hdvd).symm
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
        subst hk_eq; rw [hex0, pow_zero] at hpk; exact hq0_pr.not_dvd_one hpk
      by_cases hpos : 0 < e_eff k0
      · have hdvd_num : q k0 ∣ numN := dvd_mul_of_dvd_left
          (dvd_trans (dvd_pow_self (q k0) (by omega))
            (Finset.dvd_prod_of_mem (fun k => (q k) ^ (e_eff k).toNat) (Finset.mem_univ k0))) _
        rw [hnum_eq_den] at hdvd_num
        rcases hq0_pr.dvd_mul.mp hdvd_num with hprod_d | hd0_d
        · exact hnot_dvd_prod_of_zero (fun k => (-e_eff k).toNat) (Int.toNat_of_nonpos (by omega)) hprod_d
        · exact hnot_dvd_d0 hd0_d
      · have hneg : 0 < -e_eff k0 := by omega
        have hdvd_den : q k0 ∣ denN := dvd_mul_of_dvd_left
          (dvd_trans (dvd_pow_self (q k0) (by omega))
            (Finset.dvd_prod_of_mem (fun k => (q k) ^ (-e_eff k).toNat) (Finset.mem_univ k0))) _
        rw [← hnum_eq_den] at hdvd_den
        rcases hq0_pr.dvd_mul.mp hdvd_den with hprod_d | hdh_d
        · exact hnot_dvd_prod_of_zero (fun k => (e_eff k).toNat) (Int.toNat_of_nonpos (by omega)) hprod_d
        · exact hnot_dvd_dh hdh_d
    -- Global congruence `(numN : ZMod M_S) = (denN : ZMod M_S)` from `resUnit` collision!
    have hmod_MS : (numN : ZMod M_S) = (denN : ZMod M_S) := by
      have hres_eq : resUnit (n₀ + h, d_fn h) (hF_sub (hd_fn_F h hh)) = resUnit (n₀, d₀) (hF_sub hd0_F) :=
        (hF_eq (n₀ + h, d_fn h) (hd_fn_F h hh) (n₀, d₀) hd0_F).1
      have hprod_unit :
          (∏ k : Fin s, (hq_unit k).unit ^ (e_eff k)) * (hd_unit (d_fn h) (hd_D h hh)).unit =
          (hd_unit d₀ hd0_D).unit := by
        have hstep : ∏ k : Fin s, (hq_unit k).unit ^ (e_eff k) =
            (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn (n₀ + h) k : ℤ))) *
            (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn n₀ k : ℤ)))⁻¹ := by
          rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => by
            dsimp only [e_eff, v_fn]; rw [mul_sub, _root_.zpow_sub]
        rw [hstep, mul_right_comm]
        have hres' : (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn (n₀ + h) k : ℤ))) * (hd_unit (d_fn h) (hd_D h hh)).unit =
            (∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn n₀ k : ℤ))) * (hd_unit d₀ hd0_D).unit := hres_eq
        rw [hres', mul_comm ((∏ k : Fin s, (hq_unit k).unit ^ (σ k * (u_fn n₀ k : ℤ)))) _, mul_assoc, mul_inv_cancel, mul_one]
      have hprod_val : (∏ k : Fin s, (((hq_unit k).unit ^ (e_eff k) : (ZMod M_S)ˣ) : ZMod M_S)) * (d_fn h : ZMod M_S) = (d₀ : ZMod M_S) := by
        have h1 := congrArg (Units.coeHom (ZMod M_S)) hprod_unit
        rw [map_mul, map_prod] at h1
        change (∏ k : Fin s, (((hq_unit k).unit ^ (e_eff k) : (ZMod M_S)ˣ) : ZMod M_S)) *
          ((hd_unit (d_fn h) (hd_D h hh)).unit : ZMod M_S) = ((hd_unit d₀ hd0_D).unit : ZMod M_S) at h1
        rwa [(hd_unit (d_fn h) (hd_D h hh)).unit_spec, (hd_unit d₀ hd0_D).unit_spec] at h1
      have hnum_den :
          (∏ k : Fin s, (((hq_unit k).unit ^ (e_eff k) : (ZMod M_S)ˣ) : ZMod M_S)) *
          (∏ k : Fin s, (q k : ZMod M_S) ^ (-e_eff k).toNat) =
          ∏ k : Fin s, (q k : ZMod M_S) ^ (e_eff k).toNat := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hu_eq : ((hq_unit k).unit : ZMod M_S) = (q k : ZMod M_S) := (hq_unit k).unit_spec
        have hp_pow : ∀ n : ℕ, (((hq_unit k).unit ^ n : (ZMod M_S)ˣ) : ZMod M_S) = (q k : ZMod M_S) ^ n := fun n => by
          rw [Units.val_pow_eq_pow_val, hu_eq]
        by_cases hnn : 0 ≤ e_eff k
        · have h1 : (-e_eff k).toNat = 0 := Int.toNat_of_nonpos (by omega)
          rw [h1, pow_zero, mul_one, ← hp_pow]
          congr 1; rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
        · have h1 : (e_eff k).toNat = 0 := Int.toNat_of_nonpos (by omega)
          rw [h1, pow_zero, ← hp_pow, ← Units.val_mul]
          have hmul1 : (hq_unit k).unit ^ (e_eff k) * (hq_unit k).unit ^ (-e_eff k).toNat = 1 := by
            rw [← zpow_natCast, ← _root_.zpow_add, Int.toNat_of_nonneg (by omega), add_neg_cancel, zpow_zero]
          rw [hmul1, Units.val_one]
      dsimp only [numN, denN]; push_cast
      calc (∏ k : Fin s, (q k : ZMod M_S) ^ (e_eff k).toNat) * (d_fn h : ZMod M_S)
          = (∏ k : Fin s, (((hq_unit k).unit ^ (e_eff k) : (ZMod M_S)ˣ) : ZMod M_S)) *
              (∏ k : Fin s, (q k : ZMod M_S) ^ (-e_eff k).toNat) * (d_fn h : ZMod M_S) := by rw [hnum_den]
        _ = (∏ k : Fin s, (q k : ZMod M_S) ^ (-e_eff k).toNat) *
              ((∏ k : Fin s, (((hq_unit k).unit ^ (e_eff k) : (ZMod M_S)ˣ) : ZMod M_S)) * (d_fn h : ZMod M_S)) := by ring
        _ = (∏ k : Fin s, (q k : ZMod M_S) ^ (-e_eff k).toNat) * (d₀ : ZMod M_S) := by rw [hprod_val]
    refine ⟨hβ_ne0, hβ_ne1, fun p hpS => ?_⟩
    have hp : p.Prime := hS_pr p hpS
    have hp_dvd_MS : p ∣ M_S := Finset.dvd_prod_of_mem id hpS
    have hp_ndvd_q : ∀ k : Fin s, ¬ p ∣ q k := fun k hd =>
      hq_not_S k (((Nat.prime_dvd_prime_iff_eq hp (hq_prime k)).mp hd) ▸ hpS)
    have hp_ndvd_d : ∀ d' ∈ D_set, ¬ p ∣ d' := fun d' hd' hd =>
      (Finset.mem_filter.mp hd').2.1 (((Nat.prime_dvd_prime_iff_eq hp (hd_pr d' hd')).mp hd) ▸ hpS)
    have hq_qval : ∀ k : Fin s, ∀ z : ℤ, QValGe p 0 ((q k : ℚ) ^ z) := fun k z =>
      QValGe_zpow_zero hp (QValGe_nat p hp (q k))
        ⟨1, q k, hp_ndvd_q k, (hq_prime k).pos, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩ z
    have hd_qinv : ∀ d' ∈ D_set, QValGe p 0 ((d' : ℚ)⁻¹) := fun d' hd' =>
      ⟨1, d', hp_ndvd_d d' hd', (hd_Icc d' hd').1, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩
    have hβ_q0 : QValGe p 0 β := by
      dsimp only [β]; rw [div_eq_mul_inv]
      have hprod0 : QValGe p 0 (∏ k : Fin s, (q k : ℚ) ^ (σ k * v_fn h k)) := by
        simpa using QValGe_finset_prod hp Finset.univ (fun _ => 0) _ (fun k _ => hq_qval k _)
      simpa using QValGe_mul hp (QValGe_mul hp hprod0 (QValGe_nat p hp (d_fn h))) (hd_qinv d₀ hd0_D)
    have hβinv_q0 : QValGe p 0 β⁻¹ := by
      dsimp only [β]; rw [inv_div, div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib]
      have hprod0 : QValGe p 0 (∏ k : Fin s, ((q k : ℚ) ^ (σ k * v_fn h k))⁻¹) := by
        have h1 : (∏ k : Fin s, ((q k : ℚ) ^ (σ k * v_fn h k))⁻¹) =
            ∏ k : Fin s, (q k : ℚ) ^ (-(σ k * v_fn h k)) :=
          Finset.prod_congr rfl fun k _ => (_root_.zpow_neg _ _).symm
        rw [h1]
        simpa only [Finset.sum_const_zero] using QValGe_finset_prod hp Finset.univ (fun _ => 0) _ (fun k _ => hq_qval k _)
      simpa using QValGe_mul hp (QValGe_nat p hp d₀) (QValGe_mul hp hprod0 (hd_qinv (d_fn h) (hd_D h hh)))
    have hβ_q1 : QValGe p 1 (β - 1) := by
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
          exact hp_ndvd_q k (hp.dvd_of_dvd_pow hpk)
        · exact hp_ndvd_d d₀ hd0_D hd0_d
      have hmod_p : (numN : ZMod p) = (denN : ZMod p) := by
        have hcast := congrArg (ZMod.castHom hp_dvd_MS (ZMod p)) hmod_MS
        simpa only [map_natCast] using hcast
      have hp_dvd_sub : (p : ℤ) ∣ ((numN : ℤ) - (denN : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast; exact sub_eq_zero.mpr hmod_p
      rcases hp_dvd_sub with ⟨q_diff, hq_diff⟩
      refine ⟨q_diff, denN, hdenN_not_dvd, hdenN_pos, ?_⟩
      rw [hβ_eq_frac]
      have hden_ne : (denN : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenN_pos.ne'
      have hdiff_q : (numN : ℚ) - (denN : ℚ) = (p : ℚ) * (q_diff : ℚ) := by exact_mod_cast hq_diff
      rw [pow_one, div_sub_one hden_ne, hdiff_q]
    exact ⟨hβ_q0, hβinv_q0, hβ_q1⟩

set_option maxHeartbeats 1200000 in
/-- **정리 112.2b (`composite_sheared_r_dim_contradiction_given_tuple` — 합성 근기 `r`-튜플 전단 모순 엔진)**:
`SubexponentialAbc.sheared_r_dim_contradiction_given_tuple`를 단일 소수 $p$에서
**임의의 비공 유한 소수 집합 $S_{\mathrm{mod}}$의 합성 무제곱 법 $M_S = \prod_{p \in S_{\mathrm{mod}}} p$**로
무손실 확장한다! 모듈 109의 `det_rect_sheared_r_composite_radical_val_ge`와
`composite_radical_det_num_dvd`를 통해 하계가 $(K_1 m) \log M_S$로 도약한다! -/
theorem composite_sheared_r_dim_contradiction_given_tuple
    {r s m D₁ L U_cnt B Q a₀ b₀ d₀ : ℕ} {s_α : ℤ} {δ : ℝ}
    (S_mod : Finset ℕ) (hS_ne : S_mod.Nonempty) (hS_pr : ∀ p ∈ S_mod, p.Prime)
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    {h : Fin r → ℕ} {v : Fin r → Fin s → ℤ} {d : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hq_prime : ∀ k, (q k).Prime) (hq_not_S : ∀ k, q k ∉ S_mod)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (he_pos : ∀ k, 1 ≤ e k)
    (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀)
    (hS_a0 : ∀ p ∈ S_mod, ¬ p ∣ a₀) (hS_b0 : ∀ p ∈ S_mod, ¬ p ∣ b₀)
    (hs_α : s_α = 1 ∨ s_α = -1)
    (hm : 1 ≤ m) (hD1 : 1 ≤ D₁) (hL_ge2 : 2 ≤ L)
    (hB_pos : 1 ≤ B) (hQ_ge2 : 2 ≤ Q)
    (hd0_lo : 1 ≤ d₀) (hd0_hi : d₀ ≤ Q)
    (hd_Icc : ∀ t : Fin r, 1 ≤ d t ∧ d t ≤ Q)
    (hh_pos : ∀ t : Fin r, 1 ≤ h t) (hh_le : ∀ t : Fin r, h t ≤ U_cnt)
    (hbuck : ∀ (t : Fin r) (k : Fin s),
      |(v t k : ℝ) - ((h t : ℝ) / (e ⟨0, hs⟩ : ℝ)) * (e k : ℝ)| ≤ 1 / (B : ℝ))
    (hβ_props : ∀ t : Fin r,
      let β : ℚ := (∏ k : Fin s, (q k : ℚ) ^ (σ k * v t k)) * (d t : ℚ) / (d₀ : ℚ)
      β ≠ 0 ∧ β ≠ 1 ∧ ∀ p ∈ S_mod, QValGe p 0 β ∧ QValGe p 0 β⁻¹ ∧ QValGe p 1 (β - 1))
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hpoly_zf :
      let ξ : Fin r → ℝ := fun t => (h t : ℝ) / (e ⟨0, hs⟩ : ℝ)
      ∀ P : MvPolynomial (Fin r) ℚ, P ≠ 0 → P.totalDegree < (m + D₁) + D₁ →
        ∃ j ∈ simplexR r (L - 1),
          Int.fract (∑ t : Fin r, ξ t * (j t : ℝ)) ≤ δ - ξ ⟨0, hr⟩ ∧
          MvPolynomial.eval (fun t => (j t : ℚ)) P ≠ 0)
    (hα_cong : ∀ p ∈ S_mod, QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) - 1))
    (hcontra :
      let D₀ : ℕ := m + D₁
      let K₀ : ℕ := (simplexR r D₀).card
      let K₁ : ℕ := (simplexR r D₁).card
      let N : ℕ := K₀ + K₁
      let M_S : ℕ := ∏ p ∈ S_mod, p
      let ξ_max : ℝ := (U_cnt : ℝ) / (e ⟨0, hs⟩ : ℝ)
      let W_pos : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = 1), (e k : ℝ) * Real.log (q k : ℝ)
      let W_neg : ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ k = -1), (e k : ℝ) * Real.log (q k : ℝ)
      let W_all : ℝ := ∑ k : Fin s, Real.log (q k : ℝ)
      let α_r : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)))
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (L : ℝ) * Real.log 2 +
      (K₁ : ℝ) * ((ξ_max * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        δ * max W_pos W_neg + δ * |Real.log α_r| + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
        (2 * (L : ℝ) / (B : ℝ) + 1) * W_all + (L : ℝ) * Real.log (Q : ℝ)) <
      (K₁ : ℝ) * (m : ℝ) * Real.log (M_S : ℝ)) :
    False := by
  set k0 : Fin s := ⟨0, hs⟩
  set t0 : Fin r := ⟨0, hr⟩
  set D₀ : ℕ := m + D₁
  set K₀ : ℕ := (simplexR r D₀).card
  set K₁ : ℕ := (simplexR r D₁).card
  set N : ℕ := K₀ + K₁
  set M_S : ℕ := ∏ p ∈ S_mod, p
  have hMS_pos : 0 < M_S := Finset.prod_pos fun p hp => (hS_pr p hp).pos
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
  have hα_0 : ∀ p ∈ S_mod, QValGe p 0 α := fun p hpS => by
    have hp := hS_pr p hpS
    have hp_ndvd_q : ∀ k : Fin s, ¬ p ∣ q k := fun k hd =>
      hq_not_S k (((Nat.prime_dvd_prime_iff_eq hp (hq_prime k)).mp hd) ▸ hpS)
    have hQ0_prod : QValGe p 0 (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) := by
      have hq_z : ∀ k : Fin s, QValGe p 0 ((q k : ℚ) ^ (σ k * (e k : ℤ))) := fun k =>
        QValGe_zpow_zero hp (QValGe_nat p hp (q k))
          ⟨1, q k, hp_ndvd_q k, (hq_prime k).pos, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩ _
      simpa using QValGe_finset_prod hp Finset.univ (fun _ => 0) _ (fun k _ => hq_z k)
    dsimp only [α]; rw [div_eq_mul_inv]
    have h1 : QValGe p 0 ((s_α : ℚ) * (a₀ : ℚ)) := by
      simpa using QValGe_mul hp (QValGe_int p hp s_α) (QValGe_nat p hp a₀)
    have h2 : QValGe p 0 (b₀ : ℚ)⁻¹ :=
      ⟨1, b₀, hS_b0 p hpS, by omega, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩
    simpa using QValGe_mul hp (QValGe_mul hp h1 h2) hQ0_prod
  have hα_inv0 : ∀ p ∈ S_mod, QValGe p 0 α⁻¹ := fun p hpS => by
    have hp := hS_pr p hpS
    have hp_ndvd_q : ∀ k : Fin s, ¬ p ∣ q k := fun k hd =>
      hq_not_S k (((Nat.prime_dvd_prime_iff_eq hp (hq_prime k)).mp hd) ▸ hpS)
    dsimp only [α]
    rw [mul_inv, div_eq_mul_inv, mul_inv, inv_inv, ← Finset.prod_inv_distrib]
    have hprod_inv : QValGe p 0 (∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹) := by
      have heq : (∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹) =
          ∏ k : Fin s, (q k : ℚ) ^ (-(σ k * (e k : ℤ))) :=
        Finset.prod_congr rfl fun k _ => (_root_.zpow_neg _ _).symm
      rw [heq]
      have hq_z : ∀ k : Fin s, QValGe p 0 ((q k : ℚ) ^ (-(σ k * (e k : ℤ)))) := fun k =>
        QValGe_zpow_zero hp (QValGe_nat p hp (q k))
          ⟨1, q k, hp_ndvd_q k, (hq_prime k).pos, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩ _
      simpa using QValGe_finset_prod hp Finset.univ (fun _ => 0) _ (fun k _ => hq_z k)
    have hs_inv : QValGe p 0 (s_α : ℚ)⁻¹ := by
      rcases hs_α with rfl | rfl
      · simpa using QValGe_nat p hp 1
      · simpa using QValGe_int p hp (-1)
    have ha_inv : QValGe p 0 (a₀ : ℚ)⁻¹ :=
      ⟨1, a₀, hS_a0 p hpS, by omega, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩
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
  -- Step 2: Simultaneous composite-radical `QValGe p (K₁ * m) M.det` across ALL `p ∈ S_mod`!
  have hM_qval : ∀ p ∈ S_mod, QValGe p (K₁ * m) M.det :=
    det_rect_sheared_r_composite_radical_val_ge S_mod hS_pr (by omega : m + D₁ ≤ D₀) hα_ne0 hα_0 hα_inv0 hα_cong
      (fun p hpS t => ((hβ_props t).2.2 p hpS).2.2) i T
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
  -- Composite-radical divisibility `M_S ^ (K₁ * m) ∣ M_int.det.natAbs` via Module 109!
  have hMS_dvd_det : M_S ^ (K₁ * m) ∣ M_int.det.natAbs := by
    dsimp only [M_S]
    rw [← Finset.prod_pow]
    have hall : ∀ T' : Finset ℕ, T' ⊆ S_mod → (∏ p ∈ T', p ^ (K₁ * m)) ∣ M_int.det.natAbs := by
      intro T'
      induction T' using Finset.induction_on with
      | empty => intro _; simp
      | @insert q s hq ih =>
        intro hsub
        rw [Finset.prod_insert hq]
        have hqS : q ∈ S_mod := hsub (Finset.mem_insert_self q s)
        have hsS : s ⊆ S_mod := Finset.Subset.trans (Finset.subset_insert q s) hsub
        have hcop : Nat.Coprime (q ^ (K₁ * m)) (∏ p ∈ s, p ^ (K₁ * m)) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          have hne : q ≠ p := fun h => hq (h ▸ hp)
          exact ((Nat.coprime_primes (hS_pr q hqS) (hS_pr p (hsS hp))).mpr hne).pow _ _
        have hq_pr := hS_pr q hqS
        have hq_det : QValGe q (K₁ * m) (M_int.det : ℚ) := by
          rw [hMint_det]
          have hD_q0 : QValGe q 0 ((D_bot : ℚ) ^ K₁) := by simpa using QValGe_pow hq_pr (QValGe_nat q hq_pr D_bot) K₁
          simpa using QValGe_mul hq_pr hD_q0 (hM_qval q hqS)
        have hdvd_z : ((q ^ (K₁ * m) : ℕ) : ℤ) ∣ M_int.det := by simpa using int_dvd_of_QValGe hq_pr hq_det
        exact hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hdvd_z) (ih hsS)
    exact hall S_mod (Finset.Subset.refl S_mod)
  have hlow_log : (K₁ : ℝ) * (m : ℝ) * Real.log (M_S : ℝ) ≤ Real.log |(M_int.det : ℝ)| := by
    have hle : M_S ^ (K₁ * m) ≤ M_int.det.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hMint_ne0) hMS_dvd_det
    have hle_r : ((M_S : ℝ) ^ (K₁ * m)) ≤ |(M_int.det : ℝ)| := by
      have hna : ((M_int.det.natAbs : ℕ) : ℝ) = |(M_int.det : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← hna]; exact_mod_cast hle
    have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hMS_pos) _) hle_r
    rw [Real.log_pow, Nat.cast_mul] at h1; exact h1
  -- Archimedean upper bound on `|M_int.det|` (identical to single-prime engine):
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
              Finset.prod_le_prod₀ (fun t _ => Nat.cast_nonneg _) (fun t _ => by
                have hnat : (T col t).choose (k t) ≤ 2 ^ (T col t) := by
                  by_cases hle : k t ≤ T col t
                  · calc (T col t).choose (k t)
                        ≤ ∑ i ∈ Finset.range (T col t + 1), (T col t).choose i :=
                          Finset.single_le_sum (f := fun i => (T col t).choose i) (fun _ _ => Nat.zero_le _)
                            (Finset.mem_range.mpr (by omega))
                      _ = 2 ^ (T col t) := Nat.sum_range_choose (T col t)
                  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
                exact_mod_cast hnat)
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
    have hfac : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
      by_cases hN : N = 0
      · rw [hN]; simp
      have hle : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
      have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
        (by exact_mod_cast hle : (N.factorial : ℝ) ≤ (N : ℝ) ^ N)
      rwa [Real.log_pow] at h2
    linarith only [h1, hfac]
  linarith only [hlow_log, hup_log, hcontra]

set_option maxHeartbeats 1600000 in
/-- **정리 112.2c (`composite_bundled_multiscale_sheared_kill` — 합성 근기 이진-버킷 다중스케일 전단 모순 엔진)**:
임의의 서로소 세 수 $x, y, z \ge 1$ ($x + y = z$ 또는 $y + z = x$)와
$z$의 비공 소인수 버킷 $S_{\mathrm{mod}} \subseteq z.\mathrm{primeFactors}$
(공통 지수 하계 $m \le v_p(z)$ for all $p \in S_{\mathrm{mod}}$, 합성 무제곱 법 $M_S = \prod_{p \in S_{\mathrm{mod}}} p$)에 대해,
$M_S > M_{\mathrm{top}}^{\varepsilon/2}$ 및 버킷 비중 $\gamma = \frac{m \log M_S}{H} \in (0, 1]$ 조건 아래,
`exists_composite_collision_fiber_subexp` + `exists_prime_hit_all_buckets` + `multiscale_cascading_lucas_zero_free` +
`composite_sheared_r_dim_contradiction_given_tuple`를 하나로 융합하여 **$|S_{\mathrm{mod}}|$와 $\omega(z)$에 완전히 무관한**
무조건적 모순(`False`)을 도출한다! -/
theorem composite_bundled_multiscale_sheared_kill
    {x y z T k_tot M_top m : ℕ} {ε H : ℝ}
    (S_mod : Finset ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (hT : 1 ≤ T) (hk_tot : 1 ≤ k_tot) (hM_top : 2 ≤ M_top)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hH_pos : 0 < H) (hH_le_R : H ≤ (rad (x * y * z) : ℝ))
    (hx_le_H : Real.log (x : ℝ) ≤ H) (hy_le_H : Real.log (y : ℝ) ≤ H)
    (hxy_sum : (3 / 4 : ℝ) * H ≤ Real.log (x : ℝ) + Real.log (y : ℝ))
    (hS_ne : S_mod.Nonempty) (hS_sub : S_mod ⊆ z.primeFactors)
    (hm_pos : 1 ≤ m) (hm_le_val : ∀ p ∈ S_mod, m ≤ z.factorization p)
    (hMS_le_top : (∏ p ∈ S_mod, p) ≤ M_top)
    (hMS_big : (M_top : ℝ) ^ (ε / 2) < ((∏ p ∈ S_mod, p : ℕ) : ℝ))
    (hs_le : (largeValPrimes (x * y) T).card ≤ k_tot)
    (hγ_pos : 0 < (m : ℝ) * Real.log ((∏ p ∈ S_mod, p : ℕ) : ℝ) / H)
    (hγ_le1 : (m : ℝ) * Real.log ((∏ p ∈ S_mod, p : ℕ) : ℝ) / H ≤ 1)
    (hM_eps2 : (10 ^ 7 : ℝ) ≤ (M_top : ℝ) ^ (ε ^ 2 / 2))
    (hC_NK_logM :
      let M_S : ℕ := ∏ p ∈ S_mod, p
      let γ : ℝ := (m : ℝ) * Real.log (M_S : ℝ) / H
      let δ : ℝ := (ε / 10) * γ
      let η : ℝ := ε / 80
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
      let m_blk : ℕ := 128 * K_step
      let r : ℕ := k_sc * m_blk
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      C_NK * 4 / (ε * Real.log (M_top : ℝ)) ≤ ε / 200)
    (hH_big1 :
      let R : ℕ := rad (x * y * z)
      let M_S : ℕ := ∏ p ∈ S_mod, p
      let γ : ℝ := (m : ℝ) * Real.log (M_S : ℝ) / H
      let δ : ℝ := (ε / 10) * γ
      let M_bud : ℝ := (ε * γ) / 200
      let η : ℝ := ε / 80
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
      let m_blk : ℕ := 128 * K_step
      let r : ℕ := k_sc * m_blk
      let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
      (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * H)
    (hH_big2 :
      let M_S : ℕ := ∏ p ∈ S_mod, p
      let γ : ℝ := (m : ℝ) * Real.log (M_S : ℝ) / H
      let δ : ℝ := (ε / 10) * γ
      let η : ℝ := ε / 80
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
      let m_blk : ℕ := 128 * K_step
      let r : ℕ := k_sc * m_blk
      10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (M_top : ℝ) / γ ≤ H)
    (hH_big3 :
      let R : ℕ := rad (x * y * z)
      let M_S : ℕ := ∏ p ∈ S_mod, p
      let γ : ℝ := (m : ℝ) * Real.log (M_S : ℝ) / H
      let δ : ℝ := (ε / 10) * γ
      let M_bud : ℝ := (ε * γ) / 200
      let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
      let K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
      let m_blk : ℕ := 128 * K_step
      let N_buck : ℕ := 2 ^ k_sc * m_blk
      let M_fejer : ℕ := 32 * N_buck ^ 2
      let C_eX : ℝ := 8 * (K_step : ℝ) * Real.log (M_top : ℝ) / γ
      let B_const : ℕ := ⌈1600 * Real.log (R : ℝ) / (ε ^ 2 * Real.log (M_top : ℝ))⌉₊ + 2
      let A_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
      let W_fejer : ℝ := 20 + 2 * ε * Real.log (M_top : ℝ) + (k_tot : ℝ) * Real.log (B_const : ℝ)
      let N_fib : ℕ := ⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ + 100
      let U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot⌉₊ + 2
      max (8 * (T : ℝ) * Real.log (R : ℝ))
          ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ)) +
        ((U_cnt : ℝ) * (16 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (M_top : ℝ))) +
          4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud < H) : False := by
  classical
  set R : ℕ := rad (x * y * z)
  set M_S : ℕ := ∏ p ∈ S_mod, p
  have hS_pr : ∀ p ∈ S_mod, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
  have hMS_ge2 : 2 ≤ M_S := by
    obtain ⟨p0, hp0⟩ := hS_ne
    have hpos : 0 < M_S := Finset.prod_pos fun p hp => (hS_pr p hp).pos
    exact le_trans (hS_pr p0 hp0).two_le (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hp0))
  have hMS_pos : 0 < M_S := by omega
  have hMS_r2 : (2 : ℝ) ≤ (M_S : ℝ) := by exact_mod_cast hMS_ge2
  have hMS_rpos : (0 : ℝ) < (M_S : ℝ) := by linarith only [hMS_r2]
  have hMtop_r2 : (2 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast hM_top
  have hMtop_pos : (0 : ℝ) < (M_top : ℝ) := by linarith only [hMtop_r2]
  have hR_ge2 : 2 ≤ R := by
    obtain ⟨p0, hp0⟩ := hS_ne
    have hp0_pr := hS_pr p0 hp0
    have hp0_R : p0 ∣ R := Finset.dvd_prod_of_mem id
      (Nat.mem_primeFactors.mpr ⟨hp0_pr, dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (hS_sub hp0)) (x * y), by positivity⟩)
    exact le_trans hp0_pr.two_le (Nat.le_of_dvd (rad_pos _) hp0_R)
  have hR_r2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r2]
  have hlogMtop_pos : (1 / 2 : ℝ) < Real.log (M_top : ℝ) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hMtop_r2
    linarith [Real.log_two_gt_d9]
  have hlogR_pos : (1 / 2 : ℝ) < Real.log (R : ℝ) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hR_r2
    linarith [Real.log_two_gt_d9]
  have hlogMS_pos : (1 / 2 : ℝ) < Real.log (M_S : ℝ) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hMS_r2
    linarith [Real.log_two_gt_d9]
  have hlogMS_le_top : Real.log (M_S : ℝ) ≤ Real.log (M_top : ℝ) :=
    Real.log_le_log hMS_rpos (by exact_mod_cast hMS_le_top)
  have hlogMS_ge_top : (ε / 2) * Real.log (M_top : ℝ) ≤ Real.log (M_S : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hMtop_pos _) hMS_big
    rw [Real.log_rpow hMtop_pos] at h1; exact h1.le
  set γ : ℝ := (m : ℝ) * Real.log (M_S : ℝ) / H
  set δ : ℝ := (ε / 10) * γ
  set M_bud : ℝ := (ε * γ) / 200
  set η : ℝ := ε / 80
  set k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
  set K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
  set m_blk : ℕ := 128 * K_step
  set r : ℕ := k_sc * m_blk
  set N_buck : ℕ := 2 ^ k_sc * m_blk
  set M_fejer : ℕ := 32 * N_buck ^ 2
  set C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
  set C_eX : ℝ := 8 * (K_step : ℝ) * Real.log (M_top : ℝ) / γ
  set B_const : ℕ := ⌈1600 * Real.log (R : ℝ) / (ε ^ 2 * Real.log (M_top : ℝ))⌉₊ + 2
  set A_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
  set W_fejer : ℝ := 20 + 2 * ε * Real.log (M_top : ℝ) + (k_tot : ℝ) * Real.log (B_const : ℝ)
  set N_fib : ℕ := ⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ + 100
  set U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot⌉₊ + 2
  change C_NK * 4 / (ε * Real.log (M_top : ℝ)) ≤ ε / 200 at hC_NK_logM
  change (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) ≤ M_bud * H at hH_big1
  change 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (M_top : ℝ) / γ ≤ H at hH_big2
  change max (8 * (T : ℝ) * Real.log (R : ℝ))
      ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ)) +
    ((U_cnt : ℝ) * (16 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (M_top : ℝ))) +
      4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud < H at hH_big3
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; nlinarith only [hε_pos, hε_le, hγ_pos, hγ_le1]
  have hMbud_pos : 0 < M_bud := by positivity
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 800 := by dsimp only [η]; linarith only [hε_le]
  have hk_pos : 1 ≤ k_sc := le_max_left _ _
  have hK_ge_real : 40 * (k_sc : ℝ) / ε ≤ (K_step : ℝ) := Nat.le_ceil _
  have hK_ge400 : (400 : ℝ) ≤ (K_step : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k_sc : ℝ) := by exact_mod_cast hk_pos
    have h1 : (400 : ℝ) ≤ 40 * (k_sc : ℝ) / ε := by
      rw [le_div_iff₀ hε_pos]; nlinarith only [hε_le, hk1, hε_pos]
    exact le_trans h1 hK_ge_real
  have hK_pos : 1 ≤ K_step := by
    have : (1 : ℝ) ≤ (K_step : ℝ) := by linarith only [hK_ge400]
    exact_mod_cast this
  have hmblk_pos : 1 ≤ m_blk := by dsimp only [m_blk]; omega
  have hr_ge1 : 1 ≤ r := by dsimp only [r]; nlinarith only [hk_pos, hmblk_pos]
  have hr_rpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_ge1
  have hNbuck_ge2 : 2 ≤ N_buck := by
    have h2k : 2 ≤ 2 ^ k_sc := Nat.le_self_pow (by omega) 2
    dsimp only [N_buck]; nlinarith only [h2k, hmblk_pos]
  have hB_ge2 : 2 ≤ B_const := by dsimp only [B_const]; omega
  have hB_pos : 1 ≤ B_const := by omega
  have hCNK_ge1 : 1 ≤ C_NK := by
    dsimp only [C_NK]
    linarith [pow_nonneg (show (0 : ℝ) ≤ 16 * (r : ℝ) / η by positivity) r]
  have hNfib_ge100 : 100 ≤ N_fib := by dsimp only [N_fib]; omega
  have hNfib_pos : 1 ≤ N_fib := by omega
  -- Basic bounds on `m`:
  have hm_ge_raw : γ * H / Real.log (M_top : ℝ) ≤ (m : ℝ) := by
    have h1 : γ * H = (m : ℝ) * Real.log (M_S : ℝ) := by dsimp only [γ]; field_simp [hH_pos.ne']
    rw [div_le_iff₀ (by linarith only [hlogMtop_pos])]
    exact le_trans h1.le (mul_le_mul_of_nonneg_left hlogMS_le_top (Nat.cast_nonneg m))
  have hm_le_raw : (m : ℝ) ≤ (2 * γ / (ε * Real.log (M_top : ℝ))) * H := by
    have h1 : (m : ℝ) * ((ε / 2) * Real.log (M_top : ℝ)) ≤ γ * H := by
      have hmp : (m : ℝ) * Real.log (M_S : ℝ) = γ * H := by dsimp only [γ]; field_simp [hH_pos.ne']
      exact le_trans (mul_le_mul_of_nonneg_left hlogMS_ge_top (Nat.cast_nonneg m)) hmp.le
    have hden_pos : 0 < (ε / 2) * Real.log (M_top : ℝ) := by positivity
    have h2 : (m : ℝ) ≤ (γ * H) / ((ε / 2) * Real.log (M_top : ℝ)) := (le_div_iff₀ hden_pos).mpr h1
    have h3 : (γ * H) / ((ε / 2) * Real.log (M_top : ℝ)) = (2 * γ / (ε * Real.log (M_top : ℝ))) * H := by
      field_simp [hε_pos.ne', (by linarith only [hlogMtop_pos] : Real.log (M_top : ℝ) ≠ 0)]
    linarith only [h2, h3]
  have hm_big : 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η ≤ (m : ℝ) := by
    have hlogM_p : 0 < Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
    have h1 : (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) * Real.log (M_top : ℝ) ≤ γ * H := by
      have hmul := mul_le_mul_of_nonneg_left hH_big2 hγ_pos.le
      have hsimp : γ * (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (M_top : ℝ) / γ) =
          (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) * Real.log (M_top : ℝ) := by field_simp [hγ_pos.ne']
      linarith only [hmul, hsimp]
    exact le_trans ((le_div_iff₀ hlogM_p).mpr h1) hm_ge_raw
  -- Split `x, y` at threshold `T` (high-valuation primes `Px`, `Py`, `Pxy = largeValPrimes (x*y) T`):
  set Px : Finset ℕ := largeValPrimes x T
  set Py : Finset ℕ := largeValPrimes y T
  have hdisj_xy : Disjoint x.primeFactors y.primeFactors := by
    rw [Finset.disjoint_left]; intro q hqx hqy
    exact (Nat.prime_of_mem_primeFactors hqx).not_dvd_one
      (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqx) (Nat.dvd_of_mem_primeFactors hqy))
  have hdisj_Pxy : Disjoint Px Py := hdisj_xy.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  set Pxy : Finset ℕ := Px ∪ Py
  have hPxy_eq : Pxy = largeValPrimes (x * y) T := by
    ext q
    simp only [Pxy, Px, Py, largeValPrimes, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hqx, hvx⟩ | ⟨hqy, hvy⟩)
      · have hqy : y.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (Nat.prime_of_mem_primeFactors hqx).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqx) hd)
        refine ⟨Nat.primeFactors_mono (dvd_mul_right x y) (by positivity) hqx, ?_⟩
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqy, add_zero]; exact hvx
      · have hqx : x.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            (Nat.prime_of_mem_primeFactors hqy).not_dvd_one
              (hcop_xy ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hqy))
        refine ⟨Nat.primeFactors_mono (dvd_mul_left y x) (by positivity) hqy, ?_⟩
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hqx, zero_add]; exact hvy
    · rintro ⟨hqxy, hvxy⟩
      have hq_pr := Nat.prime_of_mem_primeFactors hqxy
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply] at hvxy
      rcases hq_pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hqxy) with hdx | hdy
      · have hqy : y.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd => hq_pr.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hdx hd)
        left; exact ⟨Nat.mem_primeFactors.mpr ⟨hq_pr, hdx, by omega⟩, by omega⟩
      · have hqx : x.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd => hq_pr.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hd hdy)
        right; exact ⟨Nat.mem_primeFactors.mpr ⟨hq_pr, hdy, by omega⟩, by omega⟩
  set a₀ : ℕ := ∏ q ∈ x.primeFactors.filter (fun q => x.factorization q ≤ T), q ^ x.factorization q
  set b₀ : ℕ := ∏ q ∈ y.primeFactors.filter (fun q => y.factorization q ≤ T), q ^ y.factorization q
  have ha0_pos : 1 ≤ a₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hb0_pos : 1 ≤ b₀ := Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _).ne'
  have hx_fact : a₀ * (∏ q ∈ Px, q ^ x.factorization q) = x := by
    dsimp only [a₀, Px, largeValPrimes]
    have hnot : x.primeFactors.filter (fun q => T < x.factorization q) =
        x.primeFactors.filter (fun q => ¬ x.factorization q ≤ T) := by
      ext q; simp only [Finset.mem_filter, not_le]
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  have hy_fact : b₀ * (∏ q ∈ Py, q ^ y.factorization q) = y := by
    dsimp only [b₀, Py, largeValPrimes]
    have hnot : y.primeFactors.filter (fun q => T < y.factorization q) =
        y.primeFactors.filter (fun q => ¬ y.factorization q ≤ T) := by
      ext q; simp only [Finset.mem_filter, not_le]
    rw [hnot, Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  have hS_ndvd_x : ∀ p ∈ S_mod, ¬ p ∣ x := fun p hpS hd =>
    (hS_pr p hpS).not_dvd_one (hcop_xz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (hS_sub hpS)))
  have hS_ndvd_y : ∀ p ∈ S_mod, ¬ p ∣ y := fun p hpS hd =>
    (hS_pr p hpS).not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (hS_sub hpS)))
  have hS_ndvd_a0 : ∀ p ∈ S_mod, ¬ p ∣ a₀ := fun p hpS hd => hS_ndvd_x p hpS (dvd_trans hd ⟨_, hx_fact.symm⟩)
  have hS_ndvd_b0 : ∀ p ∈ S_mod, ¬ p ∣ b₀ := fun p hpS hd => hS_ndvd_y p hpS (dvd_trans hd ⟨_, hy_fact.symm⟩)
  have ha0_le_RT : a₀ ≤ R ^ T := by
    have h1 : a₀ ≤ (∏ q ∈ x.primeFactors.filter (fun q => x.factorization q ≤ T), q) ^ T := by
      rw [← Finset.prod_pow]; dsimp only [a₀]
      exact Finset.prod_le_prod' fun q hq =>
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos (Finset.mem_filter.mp hq).2
    have h2 : (∏ q ∈ x.primeFactors.filter (fun q => x.factorization q ≤ T), q) ≤ R := by
      refine Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id fun q hq => ?_)
      exact Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1
    exact le_trans h1 (Nat.pow_le_pow_left h2 T)
  have hb0_le_RT : b₀ ≤ R ^ T := by
    have h1 : b₀ ≤ (∏ q ∈ y.primeFactors.filter (fun q => y.factorization q ≤ T), q) ^ T := by
      rw [← Finset.prod_pow]; dsimp only [b₀]
      exact Finset.prod_le_prod' fun q hq =>
        Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos (Finset.mem_filter.mp hq).2
    have h2 : (∏ q ∈ y.primeFactors.filter (fun q => y.factorization q ≤ T), q) ≤ R := by
      refine Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id fun q hq => ?_)
      exact Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1
    exact le_trans h1 (Nat.pow_le_pow_left h2 T)
  have hlog_a0b0_le : Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ 2 * (T : ℝ) * Real.log (R : ℝ) := by
    have ha0_r : Real.log (a₀ : ℝ) ≤ (T : ℝ) * Real.log (R : ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast ha0_pos) (by exact_mod_cast ha0_le_RT : (a₀ : ℝ) ≤ (R : ℝ) ^ T)
      rwa [Real.log_pow] at h
    have hb0_r : Real.log (b₀ : ℝ) ≤ (T : ℝ) * Real.log (R : ℝ) := by
      have h := Real.log_le_log (by exact_mod_cast hb0_pos) (by exact_mod_cast hb0_le_RT : (b₀ : ℝ) ≤ (R : ℝ) ^ T)
      rwa [Real.log_pow] at h
    rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0))]
    linarith only [ha0_r, hb0_r]
  have hPxy_prod_le : ∏ q ∈ Pxy, q ≤ R := by
    have hsub : Pxy ⊆ (x * y * z).primeFactors := Finset.union_subset
      (fun q hq => Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
      (fun q hq => Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
    exact Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  have h8TR_lt_H : 8 * (T : ℝ) * Real.log (R : ℝ) < H := by
    have hpos_tail : 0 ≤ ((U_cnt : ℝ) * (16 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (M_top : ℝ))) +
        4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud := by
      have hlogM_nn : 0 ≤ Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := by linarith only [hlogR_pos]
      positivity
    have hmax := le_max_left (8 * (T : ℝ) * Real.log (R : ℝ))
      ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ))
    linarith only [hH_big3, hmax, hpos_tail]
  have hPxy_sum_big : (1 / 2 : ℝ) * H ≤ ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) := by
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
    linarith only [hlog_xy, hxy_sum, hlog_a0b0_le, h8TR_lt_H, hH_pos]
  have hPxy_ne : Pxy.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hPxy_sum_big; linarith only [hPxy_sum_big, hH_pos]
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    Finset.exists_max_image Pxy (fun q => ((x * y).factorization q : ℝ) * Real.log (q : ℝ)) hPxy_ne
  set s : ℕ := Pxy.card
  have hs_pos : 1 ≤ s := Finset.card_pos.mpr hPxy_ne
  have hs_le_ktot : s ≤ k_tot := by rw [← hPxy_eq] at hs_le; exact hs_le
  have hq₀_big : H / (2 * (k_tot : ℝ)) ≤ ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) := by
    have hsum_le : ∑ q ∈ Pxy, ((x * y).factorization q : ℝ) * Real.log (q : ℝ) ≤
        (s : ℝ) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) := by
      calc _ ≤ ∑ _q ∈ Pxy, (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) :=
            Finset.sum_le_sum fun q hq => hq₀_max q hq
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hq0_pr : q₀.Prime := by
      rcases Finset.mem_union.mp hq₀_mem with h | h <;> exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
    have hq0_nn : 0 ≤ ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hq0_pr.one_lt.le))
    have hs_r : (s : ℝ) ≤ (k_tot : ℝ) := by exact_mod_cast hs_le_ktot
    have hmul : (1 / 2 : ℝ) * H ≤ (k_tot : ℝ) * (((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ)) :=
      le_trans hPxy_sum_big (le_trans hsum_le (mul_le_mul_of_nonneg_right hs_r hq0_nn))
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k_tot : ℝ))).mpr (by linarith only [hmul])
  -- Enumerate `Pxy` with `q_fn 0 = q₀`:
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
  have hq_not_S : ∀ k : Fin s, q_fn k ∉ S_mod := fun k hmem => by
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact hS_ndvd_x (q_fn k) hmem (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
    · exact hS_ndvd_y (q_fn k) hmem (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  let σ_fn : Fin s → ℤ := fun k => if q_fn k ∈ Px then 1 else -1
  have hσ_fn : ∀ k : Fin s, σ_fn k = 1 ∨ σ_fn k = -1 := fun k => by dsimp only [σ_fn]; split_ifs <;> simp
  let e_fn : Fin s → ℕ := fun k => (x * y).factorization (q_fn k)
  have he_pos : ∀ k : Fin s, 1 ≤ e_fn k := fun k => by
    dsimp only [e_fn]
    refine Nat.Prime.factorization_pos_of_dvd (hq_prime k) (by positivity) ?_
    rcases Finset.mem_union.mp (hq_mem k) with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) y
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1) x
  have hlog_q0_le : Real.log (q₀ : ℝ) ≤ Real.log (R : ℝ) := by
    have hq0_dvd : q₀ ∣ R := by
      have h1 : q₀ ∣ ∏ q ∈ Pxy, q := Finset.dvd_prod_of_mem id hq₀_mem
      have hsub : Pxy ⊆ (x * y * z).primeFactors := Finset.union_subset
        (fun q hq => Nat.primeFactors_mono ⟨y * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
        (fun q hq => Nat.primeFactors_mono ⟨x * z, by ring⟩ (by positivity) (Finset.mem_filter.mp hq).1)
      exact dvd_trans h1 (Finset.prod_dvd_prod_of_subset _ _ id hsub)
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    exact Real.log_le_log (by exact_mod_cast hq0p.pos) (by exact_mod_cast Nat.le_of_dvd (rad_pos _) hq0_dvd)
  set e₀ : ℕ := e_fn ⟨0, hs_pos⟩
  have he0_pos : 1 ≤ e₀ := he_pos ⟨0, hs_pos⟩
  have he0_big : H / (2 * (k_tot : ℝ) * Real.log (R : ℝ)) ≤ (e₀ : ℝ) := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    have hlogR_p : 0 < Real.log (R : ℝ) := by linarith only [hlogR_pos]
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    rw [he0_eq, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k_tot : ℝ) * Real.log (R : ℝ))]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k_tot : ℝ))).mp hq₀_big
    have h2 : ((x * y).factorization q₀ : ℝ) * Real.log (q₀ : ℝ) ≤
        ((x * y).factorization q₀ : ℝ) * Real.log (R : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_q0_le (Nat.cast_nonneg _)
    nlinarith only [h1, h2, hkt_p]
  have he0_le : (e₀ : ℝ) ≤ 4 * H := by
    have he0_eq : e₀ = (x * y).factorization q₀ := by dsimp only [e₀, e_fn]; rw [hq0_eq]
    have hq0p : q₀.Prime := hq0_eq ▸ hq_prime ⟨0, hs_pos⟩
    have hpow_le : q₀ ^ e₀ ≤ x * y := by
      rw [he0_eq]; exact Nat.le_of_dvd (by positivity) (Nat.ordProj_dvd (x * y) q₀)
    have hlog_le : (e₀ : ℝ) * Real.log (q₀ : ℝ) ≤ 2 * H := by
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hq0p.pos) e₀)
        (by exact_mod_cast hpow_le : (q₀ : ℝ) ^ e₀ ≤ ((x * y : ℕ) : ℝ))
      rw [Real.log_pow, Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))] at h1
      linarith only [h1, hx_le_H, hy_le_H]
    have hlog_q0_ge : (1 / 2 : ℝ) ≤ Real.log (q₀ : ℝ) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hq0p.two_le : (2 : ℝ) ≤ (q₀ : ℝ))
      linarith [Real.log_two_gt_d9]
    nlinarith only [hlog_le, hlog_q0_ge, Nat.cast_nonneg (α := ℝ) e₀]
  -- Simplex degrees `D₁, D₀, D_tot` and band `X`:
  set D₁ : ℕ := max 1 ⌈η * (m : ℝ) / 4⌉₊
  have hD1_pos : 1 ≤ D₁ := le_max_left _ _
  set D₀ : ℕ := m + D₁
  set D_tot : ℕ := D₀ + D₁
  have hD1_ge_2r : 2 * (r : ℝ) ≤ (D₁ : ℝ) := by
    have h1 : η * (m : ℝ) / 4 ≤ (D₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 ⌈η * (m : ℝ) / 4⌉₊)
    have h2 : 250 * (r : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      nlinarith only [hm1, hsimp, hK_ge400, hr_rpos]
    linarith only [h1, h2, hr_rpos]
  have hD1_le : (D₁ : ℝ) ≤ η * (m : ℝ) / 2 := by
    have h2 : (1 : ℝ) ≤ η * (m : ℝ) / 4 := by
      have hm1 := mul_le_mul_of_nonneg_left hm_big hη_pos.le
      have hsimp : η * (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η) = 10 ^ 7 * (K_step : ℝ) * (r : ℝ) := by field_simp [hη_pos.ne']
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      nlinarith only [hm1, hsimp, hK_ge400, hr1]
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
          rw [le_div_iff₀ hη_pos]; nlinarith only [hK_ge400, hr1, hη_pos, hη_le]
        exact le_trans hmul hm_big
      have hle : (m : ℝ) ≤ (D_tot : ℝ) := by
        dsimp only [D_tot, D₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) D₁]
      exact le_trans hm1 hle
    have hnat : 10 ^ 6 * K_step ≤ D_tot := by exact_mod_cast hDtot_ge
    exact (Nat.le_div_iff_mul_le (by omega : 0 < K_step)).mpr hnat
  have hX_ge_div2K : (γ / (2 * (K_step : ℝ) * Real.log (M_top : ℝ))) * H ≤ (X : ℝ) := by
    have hdiv_add : D_tot ≤ K_step * X + K_step := by
      have h1 := Nat.div_add_mod D_tot K_step
      have h2 := Nat.mod_lt D_tot (by omega : 0 < K_step)
      change K_step * X + D_tot % K_step = D_tot at h1; omega
    have hr1 : (D_tot : ℝ) ≤ (K_step : ℝ) * (X : ℝ) + (K_step : ℝ) := by exact_mod_cast hdiv_add
    have hK_le : (K_step : ℝ) ≤ (K_step : ℝ) * (X : ℝ) := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      nlinarith only [hK_ge400, hX1]
    have hD_le_2KX : (D_tot : ℝ) ≤ 2 * (K_step : ℝ) * (X : ℝ) := by linarith only [hr1, hK_le]
    have hm_le_D : (m : ℝ) ≤ (D_tot : ℝ) := by
      dsimp only [D_tot, D₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) D₁]
    have h1 : γ * H / Real.log (M_top : ℝ) ≤ 2 * (K_step : ℝ) * (X : ℝ) :=
      le_trans hm_ge_raw (le_trans hm_le_D hD_le_2KX)
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * (K_step : ℝ))
    have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge400]
    have hlogM_ne : Real.log (M_top : ℝ) ≠ 0 := by linarith only [hlogMtop_pos]
    have hsimp1 : (2 * (K_step : ℝ) * (X : ℝ)) / (2 * (K_step : ℝ)) = (X : ℝ) := by field_simp [hK_ne]
    have hsimp2 : (γ * H / Real.log (M_top : ℝ)) / (2 * (K_step : ℝ)) =
        (γ / (2 * (K_step : ℝ) * Real.log (M_top : ℝ))) * H := by field_simp [hK_ne, hlogM_ne]
    linarith only [h2, hsimp1, hsimp2]
  have he0_le_CeX : (e₀ : ℝ) ≤ C_eX * (X : ℝ) := by
    have hC_nn : 0 ≤ C_eX := by
      have hlogM_nn : 0 ≤ Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
      dsimp only [C_eX]; positivity
    have h1 := mul_le_mul_of_nonneg_left hX_ge_div2K hC_nn
    have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge400]
    have hlogM_ne : Real.log (M_top : ℝ) ≠ 0 := by linarith only [hlogMtop_pos]
    have hsimp : C_eX * ((γ / (2 * (K_step : ℝ) * Real.log (M_top : ℝ))) * H) = 4 * H := by
      dsimp only [C_eX]; field_simp [hK_ne, hlogM_ne, hγ_pos.ne']; ring
    linarith only [he0_le, h1, hsimp]
  -- Set `Q = ⌊M_S^(1 - ε)⌋₊` and prove `D_set.card ≥ M_S^(1-ε) / (16 * log M_S)` & `hpigeon`!
  set Q : ℕ := ⌊(M_S : ℝ) ^ (1 - ε)⌋₊
  have hMS_pow_eps : (10 ^ 7 : ℝ) ≤ (M_S : ℝ) ^ ε := by
    have h1 : (M_top : ℝ) ^ (ε ^ 2 / 2) = ((M_top : ℝ) ^ (ε / 2)) ^ ε := by
      rw [← Real.rpow_mul hMtop_pos.le]; congr 1; ring
    have h2 : ((M_top : ℝ) ^ (ε / 2)) ^ ε ≤ (M_S : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) hMS_big.le hε_pos.le
    linarith only [hM_eps2, h1, h2]
  have hMS_pow_main : (10 ^ 7 : ℝ) ≤ (M_S : ℝ) ^ (1 - ε) := by
    have h1 : (M_S : ℝ) ^ ε ≤ (M_S : ℝ) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hMS_r2]) (by linarith only [hε_le])
    exact le_trans hMS_pow_eps h1
  have hQ_ge_1e6 : 10 ^ 6 ≤ Q := by
    have h1 : (10 ^ 6 : ℝ) ≤ (M_S : ℝ) ^ (1 - ε) - 1 := by linarith only [hMS_pow_main]
    have h2 : (M_S : ℝ) ^ (1 - ε) - 1 < (Q : ℝ) := by
      have := Nat.lt_floor_add_one ((M_S : ℝ) ^ (1 - ε)); linarith only [this]
    exact_mod_cast (lt_of_le_of_lt h1 h2).le
  have hQ_ge16 : 16 ≤ Q := by omega
  have hQ_ge2 : 2 ≤ Q := by omega
  have hQ_le_rpow : (Q : ℝ) ≤ (M_S : ℝ) ^ (1 - ε) := Nat.floor_le (by positivity)
  have hQ_ge_half : (M_S : ℝ) ^ (1 - ε) / 2 ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((M_S : ℝ) ^ (1 - ε)); linarith only [hlt, hMS_pow_main]
  have hQ_lt_MS : Q < M_S := by
    have hprod : (M_S : ℝ) ^ (1 - ε) * (M_S : ℝ) ^ ε = (M_S : ℝ) := by rw [← Real.rpow_add hMS_rpos]; simp
    exact_mod_cast (by nlinarith only [hQ_le_rpow, hprod, hMS_pow_eps, hMS_pow_main] : (Q : ℝ) < (M_S : ℝ))
  have hlogQ_le : Real.log (Q : ℝ) ≤ (1 - ε) * Real.log (M_S : ℝ) := by
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ_le_rpow
    rwa [Real.log_rpow hMS_rpos] at h1
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlogQ_le_MS : Real.log (Q : ℝ) ≤ Real.log (M_S : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQ_lt_MS.le)
  have hlogMtop_le_eps : Real.log (M_top : ℝ) ≤ (M_top : ℝ) ^ ε := by
    set x_e : ℝ := (ε / 2) * Real.log (M_top : ℝ)
    have hxe_gt : 2 / ε ≤ x_e := by
      have hlog8 : Real.log (8 : ℝ) ≤ (ε ^ 2 / 2) * Real.log (M_top : ℝ) := by
        have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 8) (le_trans (by norm_num : (8 : ℝ) ≤ 10 ^ 7) hM_eps2)
        rwa [Real.log_rpow hMtop_pos] at h1
      have h2_le : (2 : ℝ) ≤ Real.log (8 : ℝ) := by
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [h8, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
      rw [div_le_iff₀ hε_pos]; dsimp only [x_e]; nlinarith only [hlog8, h2_le]
    have hxe_le_rpow : x_e ≤ (M_top : ℝ) ^ (ε / 2) := by
      rw [Real.rpow_def_of_pos hMtop_pos, mul_comm (Real.log (M_top : ℝ)) (ε / 2)]
      have := Real.add_one_le_exp x_e; linarith only [this]
    have hxe_nn : 0 ≤ x_e := by dsimp only [x_e]; positivity
    have hprod : Real.log (M_top : ℝ) = (2 / ε) * x_e := by dsimp only [x_e]; field_simp [hε_pos.ne']
    rw [hprod]
    calc (2 / ε) * x_e ≤ x_e * x_e := mul_le_mul_of_nonneg_right hxe_gt hxe_nn
      _ ≤ (M_top : ℝ) ^ (ε / 2) * (M_top : ℝ) ^ (ε / 2) :=
          mul_le_mul hxe_le_rpow hxe_le_rpow hxe_nn (Real.rpow_nonneg hMtop_pos.le _)
      _ = (M_top : ℝ) ^ ε := by rw [← Real.rpow_add hMtop_pos]; congr 1; ring
  -- Lower bound `D_set.card ≥ M_S^(1 - ε) / (16 * log M_S)`:
  set D_set : Finset ℕ := (primesInBand (Q / 16 + 1) Q).filter (fun d => d ∉ S_mod ∧ d ≠ q_fn ⟨0, hs_pos⟩)
  have hD_card_ge : (M_S : ℝ) ^ (1 - ε) / (16 * Real.log (M_S : ℝ)) ≤ (D_set.card : ℝ) := by
    have hband := card_primes_in_band_ge hQ_ge_1e6
    have hsub_union : primesInBand (Q / 16 + 1) Q ⊆ D_set ∪ (S_mod ∪ {q_fn ⟨0, hs_pos⟩}) := by
      intro d hd
      by_cases h1 : d ∉ S_mod ∧ d ≠ q_fn ⟨0, hs_pos⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h1⟩)
      · rw [not_and_or, not_not, not_not] at h1
        refine Finset.mem_union_right _ ?_
        rcases h1 with hS | hq
        · exact Finset.mem_union_left _ hS
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hq)
    have hcard_nat : (primesInBand (Q / 16 + 1) Q).card ≤ D_set.card + S_mod.card + 1 := by
      have h1 := Finset.card_le_card hsub_union
      have h2 := Finset.card_union_le D_set (S_mod ∪ {q_fn ⟨0, hs_pos⟩})
      have h3 := Finset.card_union_le S_mod {q_fn ⟨0, hs_pos⟩}
      rw [Finset.card_singleton] at h3; omega
    have hS_card_le : (S_mod.card : ℝ) ≤ 2 * Real.log (M_S : ℝ) := by
      have h2pow : 2 ^ S_mod.card ≤ M_S := by
        calc 2 ^ S_mod.card = ∏ _p ∈ S_mod, 2 := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ S_mod, p := Finset.prod_le_prod' fun p hp => (hS_pr p hp).two_le
      have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) (by exact_mod_cast h2pow : (2 : ℝ) ^ S_mod.card ≤ (M_S : ℝ))
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) S_mod.card]
    have hlogMS_ge2 : (2 : ℝ) ≤ Real.log (M_S : ℝ) := by
      have hMS_ge8 : (8 : ℝ) ≤ (M_S : ℝ) := le_trans (by linarith only [hMS_pow_eps] : (8 : ℝ) ≤ (M_S : ℝ) ^ ε)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hMS_r2]) (by linarith only [hε_le] : ε ≤ 1) |>.trans (by rw [Real.rpow_one]))
      have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hMS_ge8
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
    have hlogMS_le_8 : Real.log (M_S : ℝ) ≤ 8 * (M_S : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : Real.log ((M_S : ℝ) ^ (1 / 8 : ℝ)) ≤ (M_S : ℝ) ^ (1 / 8 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hMS_rpos _)
      rw [Real.log_rpow hMS_rpos] at h1; linarith only [h1]
    have hMS_qtr : (10 ^ 7 : ℝ) ≤ (M_S : ℝ) ^ (1 / 4 : ℝ) :=
      le_trans hMS_pow_eps (Real.rpow_le_rpow_of_exponent_le (by linarith only [hMS_r2]) (by linarith only [hε_le]))
    have hrem_le : (S_mod.card : ℝ) + 1 ≤ (Q : ℝ) / (8 * Real.log (Q : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : ((S_mod.card : ℝ) + 1) * (8 * Real.log (Q : ℝ)) ≤ 24 * (Real.log (M_S : ℝ)) ^ (2 : ℕ) := by
        have ha : (S_mod.card : ℝ) + 1 ≤ 3 * Real.log (M_S : ℝ) := by linarith only [hS_card_le, hlogMS_ge2]
        have hb : 8 * Real.log (Q : ℝ) ≤ 8 * Real.log (M_S : ℝ) := by linarith only [hlogQ_le_MS]
        have hmul := mul_le_mul ha hb (by positivity) (by linarith only [hlogMS_ge2])
        linarith only [hmul, show 3 * Real.log (M_S : ℝ) * (8 * Real.log (M_S : ℝ)) = 24 * (Real.log (M_S : ℝ)) ^ (2 : ℕ) by ring]
      have h2 : 24 * (Real.log (M_S : ℝ)) ^ (2 : ℕ) ≤ 1536 * (M_S : ℝ) ^ (1 / 4 : ℝ) := by
        have hsq := pow_le_pow_left₀ (by linarith only [hlogMS_ge2]) hlogMS_le_8 2
        rw [mul_pow, ← Real.rpow_natCast ((M_S : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hMS_rpos.le] at hsq
        norm_num at hsq; linarith only [hsq]
      have h3 : 1536 * (M_S : ℝ) ^ (1 / 4 : ℝ) ≤ (M_S : ℝ) ^ (1 / 2 : ℝ) / 2 := by
        have hhalf : (M_S : ℝ) ^ (1 / 2 : ℝ) = (M_S : ℝ) ^ (1 / 4 : ℝ) * (M_S : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hMS_rpos]; norm_num
        rw [hhalf]; nlinarith only [hMS_qtr]
      have h4 : (M_S : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (M_S : ℝ) ^ (1 - ε) / 2 :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith only [hMS_r2]) (by linarith only [hε_le])) (by norm_num)
      linarith only [h1, h2, h3, h4, hQ_ge_half]
    have hcard_r : ((primesInBand (Q / 16 + 1) Q).card : ℝ) ≤ (D_set.card : ℝ) + ((S_mod.card : ℝ) + 1) := by
      have : ((primesInBand (Q / 16 + 1) Q).card : ℝ) ≤ ((D_set.card + S_mod.card + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      push_cast at this; linarith only [this]
    have hD_ge_Q8 : (Q : ℝ) / (8 * Real.log (Q : ℝ)) ≤ (D_set.card : ℝ) := by
      have hsplit : (Q : ℝ) / (4 * Real.log (Q : ℝ)) = 2 * ((Q : ℝ) / (8 * Real.log (Q : ℝ))) := by ring
      linarith only [hband, hcard_r, hrem_le, hsplit]
    have hQ8_ge : (M_S : ℝ) ^ (1 - ε) / (16 * Real.log (M_S : ℝ)) ≤ (Q : ℝ) / (8 * Real.log (Q : ℝ)) := by
      calc (M_S : ℝ) ^ (1 - ε) / (16 * Real.log (M_S : ℝ))
          = ((M_S : ℝ) ^ (1 - ε) / 2) / (8 * Real.log (M_S : ℝ)) := by ring
        _ ≤ (Q : ℝ) / (8 * Real.log (M_S : ℝ)) := div_le_div_of_nonneg_right hQ_ge_half (by positivity)
        _ ≤ (Q : ℝ) / (8 * Real.log (Q : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg Q) (by positivity) (by linarith only [hlogQ_le_MS])
    exact le_trans hQ8_ge hD_ge_Q8
  have hpigeon : N_fib * (M_S * B_const ^ (s - 1)) < U_cnt * D_set.card := by
    have hMS_eps_le : (M_S : ℝ) ^ ε ≤ (M_top : ℝ) ^ ε :=
      Real.rpow_le_rpow hMS_rpos.le (by exact_mod_cast hMS_le_top) hε_pos.le
    have hlogMS_le_rpow : Real.log (M_S : ℝ) ≤ (M_top : ℝ) ^ ε := le_trans hlogMS_le_top hlogMtop_le_eps
    have hprod_le : (M_S : ℝ) ^ ε * Real.log (M_S : ℝ) ≤ (M_top : ℝ) ^ (2 * ε) := by
      calc (M_S : ℝ) ^ ε * Real.log (M_S : ℝ)
          ≤ (M_top : ℝ) ^ ε * (M_top : ℝ) ^ ε :=
            mul_le_mul hMS_eps_le hlogMS_le_rpow (by linarith only [hlogMS_pos]) (Real.rpow_nonneg hMtop_pos.le _)
        _ = (M_top : ℝ) ^ (2 * ε) := by rw [← Real.rpow_add hMtop_pos]; congr 1; ring
    have hMS_le : (M_S : ℝ) ≤ 16 * (D_set.card : ℝ) * (M_top : ℝ) ^ (2 * ε) := by
      have h1 := (div_le_iff₀ (by positivity : 0 < 16 * Real.log (M_S : ℝ))).mp hD_card_ge
      have h2 : (M_S : ℝ) = (M_S : ℝ) ^ (1 - ε) * (M_S : ℝ) ^ ε := by rw [← Real.rpow_add hMS_rpos, sub_add_cancel, Real.rpow_one]
      calc (M_S : ℝ) = (M_S : ℝ) ^ (1 - ε) * (M_S : ℝ) ^ ε := h2
        _ ≤ ((D_set.card : ℝ) * (16 * Real.log (M_S : ℝ))) * (M_S : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hMS_rpos.le _)
        _ = 16 * (D_set.card : ℝ) * ((M_S : ℝ) ^ ε * Real.log (M_S : ℝ)) := by ring
        _ ≤ 16 * (D_set.card : ℝ) * (M_top : ℝ) ^ (2 * ε) :=
            mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hB_mono : (B_const : ℝ) ^ (s - 1) ≤ (B_const : ℝ) ^ k_tot :=
      pow_le_pow_right₀ (by exact_mod_cast hB_pos) (by omega)
    have hU_gt : 32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot < (U_cnt : ℝ) := by
      dsimp only [U_cnt]; push_cast
      have := Nat.le_ceil (32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot)
      linarith only [this]
    have hD_rpos : (0 : ℝ) < (D_set.card : ℝ) := lt_of_lt_of_le (by positivity) hD_card_ge
    have hr_lt : ((N_fib * (M_S * B_const ^ (s - 1)) : ℕ) : ℝ) < ((U_cnt * D_set.card : ℕ) : ℝ) := by
      push_cast
      calc (N_fib : ℝ) * ((M_S : ℝ) * (B_const : ℝ) ^ (s - 1))
          ≤ (N_fib : ℝ) * ((16 * (D_set.card : ℝ) * (M_top : ℝ) ^ (2 * ε)) * (B_const : ℝ) ^ k_tot) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hMS_le hB_mono (by positivity) (by positivity)) (Nat.cast_nonneg _)
        _ = (16 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot) * (D_set.card : ℝ) := by ring
        _ ≤ (32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot) * (D_set.card : ℝ) := by
            have hnn : 0 ≤ (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot * (D_set.card : ℝ) := by positivity
            linarith only [hnn]
        _ < (U_cnt : ℝ) * (D_set.card : ℝ) := mul_lt_mul_of_pos_right hU_gt hD_rpos
    exact_mod_cast hr_lt
  obtain ⟨H_fib, d₀, v_fib, d_fib, hHfib_ne, hHfib_card, hHfib_sub, hd0_lo, hd0_hi, hd_Icc_fib,
      _hv_k0_fib, hbuck_fib, hβ_fib⟩ :=
    exists_composite_collision_fiber_subexp hs_pos S_mod hS_ne hS_pr hq_prime hq_inj hq_not_S hσ_fn he_pos
      hB_pos hQ_ge16 hQ_lt_MS hNfib_pos hpigeon
  -- Verify `hMU_lt` and `hξ_max_le_δhalf` from `hH_big3`:
  have hmain_U_lt : (4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ) < H := by
    have hpos_tail : 0 ≤ ((U_cnt : ℝ) * (16 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (M_top : ℝ))) +
        4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud := by
      have hlogM_nn : 0 ≤ Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
      have hlogR_nn : 0 ≤ Real.log (R : ℝ) := by linarith only [hlogR_pos]
      positivity
    have hmax := le_max_right (8 * (T : ℝ) * Real.log (R : ℝ))
      ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ))
    linarith only [hH_big3, hmax, hpos_tail]
  have hMU_lt : 2 * M_fejer * U_cnt < e₀ := by
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    have hlogR_p : 0 < Real.log (R : ℝ) := by linarith only [hlogR_pos]
    have h1 : (2 * (M_fejer : ℝ)) * (U_cnt : ℝ) * (2 * (k_tot : ℝ) * Real.log (R : ℝ)) < H := by
      have hnn : 0 ≤ (8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ) := by positivity
      linarith only [hmain_U_lt, hnn]
    have h2 : (2 * (M_fejer : ℝ)) * (U_cnt : ℝ) < H / (2 * (k_tot : ℝ) * Real.log (R : ℝ)) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k_tot : ℝ) * Real.log (R : ℝ))).mpr h1
    have h3 : ((2 * M_fejer * U_cnt : ℕ) : ℝ) < (e₀ : ℝ) := by
      push_cast; exact lt_of_lt_of_le h2 he0_big
    exact_mod_cast h3
  have hξ_max_le_δhalf : (U_cnt : ℝ) / (e₀ : ℝ) ≤ δ / 2 := by
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    have hlogR_p : 0 < Real.log (R : ℝ) := by linarith only [hlogR_pos]
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    have h1 : (4 / δ) * (U_cnt : ℝ) * (2 * (k_tot : ℝ) * Real.log (R : ℝ)) < H := by
      have hnn : 0 ≤ (4 * (M_fejer : ℝ) + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ) := by positivity
      have hrew : (4 / δ) * (U_cnt : ℝ) * (2 * (k_tot : ℝ) * Real.log (R : ℝ)) =
          (8 / δ) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ) := by ring
      linarith only [hmain_U_lt, hnn, hrew]
    have h2 : (4 / δ) * (U_cnt : ℝ) < (e₀ : ℝ) :=
      lt_of_lt_of_le ((lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k_tot : ℝ) * Real.log (R : ℝ))).mpr h1) he0_big
    rw [div_le_iff₀ he0_rpos]
    have h3 := mul_lt_mul_of_pos_left h2 hδ_pos
    have hsimp : δ * ((4 / δ) * (U_cnt : ℝ)) = 4 * (U_cnt : ℝ) := by field_simp [hδ_pos.ne']
    have hU_nn : (0 : ℝ) ≤ (U_cnt : ℝ) := Nat.cast_nonneg U_cnt
    linarith only [h3, hsimp, hU_nn]
  -- Verify `hN_big_fejer` automatically from our choice of `N_fib`!
  have hN_big_fejer :
      64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ) <
      (H_fib.card : ℝ) * (X : ℝ) := by
    have hA_ge1 : (1 : ℝ) ≤ A_fejer := by
      have hM_ge32 : (32 : ℝ) ≤ (M_fejer : ℝ) := by
        have h1 : 32 ≤ M_fejer := by dsimp only [M_fejer]; nlinarith only [hNbuck_ge2]
        exact_mod_cast h1
      have hC_nn : 0 ≤ C_eX := by
        have hlogM_nn : 0 ≤ Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
        dsimp only [C_eX]; positivity
      dsimp only [A_fejer]
      have h3R : (1 : ℝ) ≤ 3 * Real.log (R : ℝ) := by linarith only [hlogR_pos]
      have h14 : (1 : ℝ) ≤ 1 + 4 * C_eX := by linarith only [hC_nn]
      have hsq : (1024 : ℝ) ≤ (M_fejer : ℝ) ^ 2 := by nlinarith only [hM_ge32]
      have hmid : (1024 : ℝ) ≤ (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) := by nlinarith only [hsq, h14]
      nlinarith only [hmid, h3R]
    have hW_ge20 : (20 : ℝ) ≤ W_fejer := by
      have hlogB_nn : 0 ≤ Real.log (B_const : ℝ) := Real.log_nonneg (by exact_mod_cast hB_pos)
      have hlogM_nn : 0 ≤ Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
      dsimp only [W_fejer]
      have h1 : 0 ≤ 2 * ε * Real.log (M_top : ℝ) := by positivity
      have h2 : 0 ≤ (k_tot : ℝ) * Real.log (B_const : ℝ) := mul_nonneg (Nat.cast_nonneg _) hlogB_nn
      linarith only [h1, h2]
    have hAW_ge20 : (20 : ℝ) ≤ A_fejer * W_fejer := by nlinarith only [hA_ge1, hW_ge20]
    have hAW_pos : 0 < A_fejer * W_fejer := by linarith only [hAW_ge20]
    have hNfib_le : (N_fib : ℝ) ≤ 32 * (A_fejer * W_fejer) ^ 2 := by
      dsimp only [N_fib]; push_cast
      have hceil : (⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ : ℝ) ≤ 16 * (A_fejer * W_fejer) ^ 2 + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hsq : (400 : ℝ) ≤ (A_fejer * W_fejer) ^ 2 := by nlinarith only [hAW_ge20]
      linarith only [hceil, hsq]
    have hU_le_prod : (U_cnt : ℝ) ≤ 2048 * (A_fejer * W_fejer) ^ 2 * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot := by
      have hU_ceil : (U_cnt : ℝ) ≤ 32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot + 3 := by
        dsimp only [U_cnt]; push_cast
        have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot by positivity)).le
        linarith only [this]
      have hM_ge1 : (1 : ℝ) ≤ (M_top : ℝ) ^ (2 * ε) := Real.one_le_rpow (by linarith only [hMtop_r2]) (by positivity)
      have hB_ge1 : (1 : ℝ) ≤ (B_const : ℝ) ^ k_tot := one_le_pow₀ (by exact_mod_cast hB_pos)
      have hN_ge100 : (100 : ℝ) ≤ (N_fib : ℝ) := by exact_mod_cast hNfib_ge100
      have hMB_ge1 : (1 : ℝ) ≤ (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot := by nlinarith only [hM_ge1, hB_ge1]
      have h3_le : (3 : ℝ) ≤ 32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot := by nlinarith only [hN_ge100, hMB_ge1]
      have hU_64 : (U_cnt : ℝ) ≤ 64 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot := by linarith only [hU_ceil, h3_le]
      calc (U_cnt : ℝ) ≤ 64 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot := hU_64
        _ ≤ 64 * (32 * (A_fejer * W_fejer) ^ 2) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot := by
            have hnn : 0 ≤ (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot := by positivity
            nlinarith only [hNfib_le, hnn]
        _ = 2048 * (A_fejer * W_fejer) ^ 2 * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot := by ring
    have hH_le_U : H_fib.card ≤ U_cnt := by
      have hsub : H_fib ⊆ Finset.Icc 1 U_cnt := fun h hh => Finset.mem_Icc.mpr (hHfib_sub h hh)
      calc H_fib.card ≤ (Finset.Icc 1 U_cnt).card := Finset.card_le_card hsub
        _ = U_cnt := by rw [Nat.card_Icc]; omega
    have h2logH_le : 2 + Real.log (H_fib.card : ℝ) ≤ 3 * (A_fejer * W_fejer) := by
      have hH_pos_r : (0 : ℝ) < (H_fib.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hHfib_ne
      have hlogH_le_U : Real.log (H_fib.card : ℝ) ≤ Real.log (2048 * (A_fejer * W_fejer) ^ 2 * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot) :=
        Real.log_le_log hH_pos_r (le_trans (by exact_mod_cast hH_le_U) hU_le_prod)
      have hB_rpos : (0 : ℝ) < (B_const : ℝ) := by exact_mod_cast hB_pos
      rw [Real.log_mul (by positivity) (pow_pos hB_rpos _).ne',
          Real.log_mul (by positivity) (Real.rpow_pos_of_pos hMtop_pos _).ne',
          Real.log_mul (by norm_num) (pow_pos hAW_pos 2).ne',
          Real.log_pow, Real.log_rpow hMtop_pos, Real.log_pow] at hlogH_le_U
      have hlog2048 : Real.log (2048 : ℝ) ≤ 8 := by
        have h211 : (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) := by norm_num
        rw [h211, Real.log_pow]; push_cast
        have := Real.log_two_lt_d9; linarith
      have hlogAW : Real.log (A_fejer * W_fejer) ≤ A_fejer * W_fejer - 1 :=
        Real.log_le_sub_one_of_pos hAW_pos
      have hW_le_AW : W_fejer ≤ A_fejer * W_fejer := by nlinarith only [hA_ge1, hW_ge20]
      dsimp only [W_fejer] at hW_le_AW
      push_cast at hlogH_le_U
      linarith only [hlogH_le_U, hlog2048, hlogAW, hW_le_AW]
    have hlogX_le : Real.log (X : ℝ) ≤ 3 * Real.log (R : ℝ) := by
      have hX_le_D : (X : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast Nat.div_le_self D_tot K_step
      have hD_le_2m : (D_tot : ℝ) ≤ 2 * (m : ℝ) := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith only [hDtot_le, hη_le, hm_nn]
      have hm_le_2H : (m : ℝ) ≤ 2 * H := by
        have h1 : (m : ℝ) * Real.log (M_S : ℝ) ≤ H := (div_le_one hH_pos).mp hγ_le1
        nlinarith only [h1, hlogMS_pos, Nat.cast_nonneg (α := ℝ) m]
      have hX_le_R3 : (X : ℝ) ≤ (R : ℝ) ^ (3 : ℕ) := by
        have hR2 : (4 : ℝ) ≤ (R : ℝ) ^ (2 : ℕ) := by nlinarith only [hR_r2]
        have h4R : 4 * (R : ℝ) ≤ (R : ℝ) ^ (3 : ℕ) := by
          rw [show (R : ℝ) ^ (3 : ℕ) = (R : ℝ) ^ (2 : ℕ) * (R : ℝ) by ring]
          nlinarith only [hR2, hR_r2]
        linarith only [hX_le_D, hD_le_2m, hm_le_2H, hH_le_R, h4R]
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) hX_le_R3
      rwa [Real.log_pow] at h1
    have hX_rpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have h2logH_ge1 : (1 : ℝ) ≤ 2 + Real.log (H_fib.card : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (H_fib.card : ℝ) by exact_mod_cast Finset.card_pos.mpr hHfib_ne)
      linarith only [this]
    have hinner : (X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ)) ≤
        (1 + 4 * C_eX) * (2 + Real.log (H_fib.card : ℝ)) * (X : ℝ) := by
      have h1 : 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ)) ≤
          4 * (C_eX * (X : ℝ)) * (2 + Real.log (H_fib.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he0_le_CeX (by norm_num)) (by linarith only [h2logH_ge1])
      have h2 : (X : ℝ) ≤ (2 + Real.log (H_fib.card : ℝ)) * (X : ℝ) := by nlinarith only [h2logH_ge1, hX_rpos]
      linarith only [h1, h2]
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hH_ge_N : (N_fib : ℝ) ≤ (H_fib.card : ℝ) := by exact_mod_cast hHfib_card
    have hN_gt : 3 * A_fejer ^ 2 * W_fejer < (N_fib : ℝ) := by
      have h1 : 16 * (A_fejer * W_fejer) ^ 2 < (N_fib : ℝ) := by
        dsimp only [N_fib]; push_cast
        have := Nat.le_ceil (16 * (A_fejer * W_fejer) ^ 2); linarith only [this]
      have h2 : 3 * A_fejer ^ 2 * W_fejer ≤ 16 * (A_fejer * W_fejer) ^ 2 := by
        have hsq : 0 ≤ A_fejer ^ 2 := sq_nonneg A_fejer
        nlinarith only [hW_ge20, hsq]
      linarith only [h1, h2]
    calc 64 * (M_fejer : ℝ) ^ 2 * ((X : ℝ) + 4 * (e₀ : ℝ) * (2 + Real.log (H_fib.card : ℝ))) * Real.log (X : ℝ)
        ≤ 64 * (M_fejer : ℝ) ^ 2 * ((1 + 4 * C_eX) * (2 + Real.log (H_fib.card : ℝ)) * (X : ℝ)) * (3 * Real.log (R : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hinner (by positivity)) hlogX_le hlogX_nn ?_
          have hC_nn : 0 ≤ C_eX := by
            have hlogM_nn : 0 ≤ Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
            dsimp only [C_eX]; positivity
          have : 0 ≤ (1 + 4 * C_eX) * (2 + Real.log (H_fib.card : ℝ)) * (X : ℝ) := by
            have h1 : 0 ≤ 1 + 4 * C_eX := by linarith only [hC_nn]
            have h2 : 0 ≤ 2 + Real.log (H_fib.card : ℝ) := by linarith only [h2logH_ge1]
            positivity
          positivity
      _ = A_fejer * (2 + Real.log (H_fib.card : ℝ)) * (X : ℝ) := by dsimp only [A_fejer]; ring
      _ ≤ (A_fejer * (3 * (A_fejer * W_fejer))) * (X : ℝ) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2logH_le (by linarith only [hA_ge1])) hX_rpos.le
      _ = (3 * A_fejer ^ 2 * W_fejer) * (X : ℝ) := by ring
      _ < (N_fib : ℝ) * (X : ℝ) := mul_lt_mul_of_pos_right hN_gt hX_rpos
      _ ≤ (H_fib.card : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hH_ge_N hX_rpos.le
  -- Hit all `N_buck = 2^k_sc * m_blk` buckets via Fejér and apply Multi-Scale Cascading Lucas!
  obtain ⟨q_aux, hqaux_mem, hqaux_hit⟩ :=
    exists_prime_hit_all_buckets hNbuck_ge2 he0_pos hX_ge_1e6 H_fib hHfib_ne hHfib_sub hMU_lt hN_big_fejer
  have hqaux_pr : q_aux.Prime := (Finset.mem_filter.mp hqaux_mem).2
  have hqaux_Icc : X / 16 + 1 ≤ q_aux ∧ q_aux ≤ X := Finset.mem_Icc.mp (Finset.mem_filter.mp hqaux_mem).1
  choose h_buck hh_buck_mem hh_buck_lo hh_buck_hi using hqaux_hit
  let pickBuck : Fin (k_sc * m_blk) → Fin N_buck := fun idx =>
    ⟨2 ^ (k_sc - idx.val / m_blk) * (idx.val % m_blk), by
      have hdiv : idx.val / m_blk < k_sc :=
        (Nat.div_lt_iff_lt_mul (by omega : 0 < m_blk)).mpr (by simpa only [mul_comm] using idx.isLt)
      have hmod : idx.val % m_blk < m_blk := Nat.mod_lt idx.val (by omega)
      have hpow_le : 2 ^ (k_sc - idx.val / m_blk) ≤ 2 ^ k_sc := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      have hpow_pos : 0 < 2 ^ (k_sc - idx.val / m_blk) := Nat.pos_of_ne_zero (by positivity)
      calc 2 ^ (k_sc - idx.val / m_blk) * (idx.val % m_blk)
          < 2 ^ (k_sc - idx.val / m_blk) * m_blk := Nat.mul_lt_mul_of_pos_left hmod hpow_pos
        _ ≤ 2 ^ k_sc * m_blk := Nat.mul_le_mul_right m_blk hpow_le⟩
  have hpick_blk : ∀ (i : Fin k_sc) (t : Fin m_blk) (hlt : i.val * m_blk + t.val < k_sc * m_blk),
      (pickBuck ⟨i.val * m_blk + t.val, hlt⟩).val = 2 ^ (k_sc - i.val) * t.val := fun i t hlt => by
    dsimp only [pickBuck]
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
      have hK_ne : (K_step : ℝ) ≠ 0 := by linarith only [hK_ge400]
      have h2_ne : (2 : ℝ) ^ i.val ≠ 0 := by positivity
      calc (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ i
          ≤ (16 * (K_step : ℝ)) * (2 / ((2 : ℝ) ^ i.val * (m_blk : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiv_r (by dsimp only [Δ]; positivity)
        _ = 1 / (4 * (2 : ℝ) ^ i.val) := by
            dsimp only [m_blk]; push_cast; field_simp [hK_ne, h2_ne]; ring
    have h2k_gt : 256 / δ < (2 : ℝ) ^ k_sc := by
      have h1 : ⌈256 / δ⌉₊ + 1 ≤ 2 ^ Nat.clog 2 (⌈256 / δ⌉₊ + 1) := Nat.le_pow_clog (by norm_num) _
      have h2 : 2 ^ Nat.clog 2 (⌈256 / δ⌉₊ + 1) ≤ 2 ^ k_sc :=
        Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _)
      have h3 : (⌈256 / δ⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ k_sc := by exact_mod_cast le_trans h1 h2
      have h4 : 256 / δ ≤ (⌈256 / δ⌉₊ : ℝ) := Nat.le_ceil _
      linarith only [h3, h4]
    have hstep_last : (((D_tot - 1) / q_aux + 1 : ℕ) : ℝ) * Δ ⟨k_sc - 1, by omega⟩ ≤ δ' / 2 := by
      have h1 := hstep_gen ⟨k_sc - 1, by omega⟩
      dsimp only at h1
      have hpow_eq : (2 : ℝ) ^ k_sc = 2 * (2 : ℝ) ^ (k_sc - 1) := by
        conv_lhs => rw [show k_sc = (k_sc - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h2 : 1 / (4 * (2 : ℝ) ^ (k_sc - 1)) ≤ δ / 512 := by
        rw [show 4 * (2 : ℝ) ^ (k_sc - 1) = 2 * (2 : ℝ) ^ k_sc by linarith only [hpow_eq],
            div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_lt_iff₀ hδ_pos).mp h2k_gt
        linarith only [this]
      linarith only [h1, h2, hδ'_ge, hδ_pos]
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
    let mkIdx : Fin k_sc → Fin m_blk → Fin (k_sc * m_blk) := fun i t =>
      ⟨i.val * m_blk + t.val, by
        have h1 : i.val + 1 ≤ k_sc := i.isLt
        have h2 : i.val * m_blk + m_blk = (i.val + 1) * m_blk := by ring
        have h3 : (i.val + 1) * m_blk ≤ k_sc * m_blk := Nat.mul_le_mul_right m_blk h1
        omega⟩
    refine multiscale_cascading_lucas_zero_free hk_pos hmblk_pos (by dsimp only [D_tot, D₀]; omega : 1 ≤ D_tot) hqaux_pr
      ξ δ' hδ'_pos hδ'_lt1 ρ Δ (by dsimp only [ρ]; norm_num) (fun i => by dsimp only [Δ]; positivity)
      hstep_last hstep_link ?_ ?_ ?_ ?_ P hP0 hPdeg
    · intro i
      change Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨0, hmblk_pos⟩)) ≤ Δ i
      rw [hqξ_eq]
      have hhi := hh_buck_hi (pickBuck (mkIdx i ⟨0, hmblk_pos⟩))
      have hpb : (pickBuck (mkIdx i ⟨0, hmblk_pos⟩)).val = 2 ^ (k_sc - i.val) * 0 :=
        hpick_blk i ⟨0, hmblk_pos⟩ _
      rw [hpb] at hhi
      simp only [mul_zero, Nat.cast_zero, zero_add] at hhi
      have h2i_le : (2 : ℝ) ^ i.val ≤ (2 : ℝ) ^ k_sc :=
        pow_le_pow_right₀ (by norm_num) (by omega : i.val ≤ k_sc)
      have h1 : 1 / (N_buck : ℝ) ≤ 2 / ((2 : ℝ) ^ i.val * (m_blk : ℝ)) := by
        rw [hNbuck_cast, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_rpos : (0 : ℝ) < (m_blk : ℝ) := by exact_mod_cast hmblk_pos
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k_sc := by positivity
        nlinarith only [h2i_le, hm_rpos, h2k_pos]
      exact le_trans hhi.le h1
    · intro i t ht
      change Int.fract ((q_aux : ℝ) * ξ (mkIdx i t)) ≤ Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨t.val + 1, ht⟩))
      rw [hqξ_eq, hqξ_eq]
      have hhi := hh_buck_hi (pickBuck (mkIdx i t))
      have hlo := hh_buck_lo (pickBuck (mkIdx i ⟨t.val + 1, ht⟩))
      have hpb1 : (pickBuck (mkIdx i t)).val = 2 ^ (k_sc - i.val) * t.val := hpick_blk i t _
      have hpb2 : (pickBuck (mkIdx i ⟨t.val + 1, ht⟩)).val = 2 ^ (k_sc - i.val) * (t.val + 1) :=
        hpick_blk i ⟨t.val + 1, ht⟩ _
      rw [hpb1] at hhi; rw [hpb2] at hlo
      have hle_num : ((2 ^ (k_sc - i.val) * t.val : ℕ) : ℝ) + 1 ≤ ((2 ^ (k_sc - i.val) * (t.val + 1) : ℕ) : ℝ) := by
        have h1 : 1 ≤ 2 ^ (k_sc - i.val) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 2 ^ (k_sc - i.val) * t.val + 1 ≤ 2 ^ (k_sc - i.val) * (t.val + 1) := by
          rw [mul_add, mul_one]; omega
        exact_mod_cast h2
      have hdiv := div_le_div_of_nonneg_right hle_num (Nat.cast_nonneg N_buck)
      linarith only [hhi, hlo, hdiv]
    · intro i t ht
      change Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨t.val + 1, ht⟩)) - Int.fract ((q_aux : ℝ) * ξ (mkIdx i t)) ≤ Δ i
      rw [hqξ_eq, hqξ_eq]
      have hlo := hh_buck_lo (pickBuck (mkIdx i t))
      have hhi := hh_buck_hi (pickBuck (mkIdx i ⟨t.val + 1, ht⟩))
      have hpb1 : (pickBuck (mkIdx i t)).val = 2 ^ (k_sc - i.val) * t.val := hpick_blk i t _
      have hpb2 : (pickBuck (mkIdx i ⟨t.val + 1, ht⟩)).val = 2 ^ (k_sc - i.val) * (t.val + 1) :=
        hpick_blk i ⟨t.val + 1, ht⟩ _
      rw [hpb1] at hlo; rw [hpb2] at hhi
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
    · intro i
      change ρ i - Δ i ≤ Int.fract ((q_aux : ℝ) * ξ (mkIdx i ⟨m_blk - 1, by omega⟩))
      rw [hqξ_eq]
      have hlo := hh_buck_lo (pickBuck (mkIdx i ⟨m_blk - 1, by omega⟩))
      have hpb : (pickBuck (mkIdx i ⟨m_blk - 1, by omega⟩)).val = 2 ^ (k_sc - i.val) * (m_blk - 1) :=
        hpick_blk i ⟨m_blk - 1, by omega⟩ _
      rw [hpb] at hlo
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
  -- Assemble the `ℚ`-ratio `α` and its simultaneous `∀ p ∈ S_mod, QValGe p m (α - 1)`:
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
  have hα_cong : ∀ p ∈ S_mod, QValGe p m
      ((s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) - 1) := fun p hpS => by
    rw [hα_val_eq]
    have hpm_dvd_z : p ^ m ∣ z := dvd_trans (pow_dvd_pow p (hm_le_val p hpS)) (Nat.ordProj_dvd z p)
    rcases hpm_dvd_z with ⟨z_q, hz_q⟩
    have hy_ne0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases hrel with hxy_z | hyz_x
    · have hs_eq : s_α = -1 := by dsimp only [s_α]; simp [hxy_z]
      refine ⟨-(z_q : ℤ), y, hS_ndvd_y p hpS, by omega, ?_⟩
      rw [hs_eq]; push_cast
      have hnum : -(x : ℚ) - (y : ℚ) = -(z : ℚ) := by exact_mod_cast (by omega : -(x : ℤ) - (y : ℤ) = -(z : ℤ))
      have hz_cast : (z : ℚ) = (p : ℚ) ^ m * (z_q : ℚ) := by exact_mod_cast hz_q
      field_simp [hy_ne0]; linarith only [hnum, hz_cast]
    · have hne : ¬ (x + y = z) := by omega
      have hs_eq : s_α = 1 := by dsimp only [s_α]; simp [hne]
      refine ⟨(z_q : ℤ), y, hS_ndvd_y p hpS, by omega, ?_⟩
      rw [hs_eq]; push_cast
      have hnum : (x : ℚ) - (y : ℚ) = (z : ℚ) := by exact_mod_cast (by omega : (x : ℤ) - (y : ℤ) = (z : ℤ))
      have hz_cast : (z : ℚ) = (p : ℚ) ^ m * (z_q : ℚ) := by exact_mod_cast hz_q
      field_simp [hy_ne0]; linarith only [hnum, hz_cast]
  -- Feed into `composite_sheared_r_dim_contradiction_given_tuple` and close the balance sheet!
  refine composite_sheared_r_dim_contradiction_given_tuple S_mod hS_ne hS_pr hr_ge1 hs_pos
    hq_prime hq_not_S hσ_fn he_pos ha0_pos hb0_pos hS_ndvd_a0 hS_ndvd_b0 hs_α hm_pos hD1_pos hL_ge2 hB_pos hQ_ge2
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
  have hL_le_sharp : (L : ℝ) ≤ (1 + ε / 20) * (m : ℝ) := by
    have hq_le_DK : (q_aux : ℝ) ≤ (D_tot : ℝ) / (K_step : ℝ) := by
      have h1 : q_aux ≤ D_tot / K_step := hqaux_Icc.2
      have h2 : K_step * q_aux ≤ D_tot := le_trans (Nat.mul_le_mul_left K_step h1) (Nat.mul_div_le D_tot K_step)
      rw [le_div_iff₀ (by exact_mod_cast hK_pos : (0 : ℝ) < (K_step : ℝ))]
      have h3 : (K_step : ℝ) * (q_aux : ℝ) ≤ (D_tot : ℝ) := by exact_mod_cast h2
      linarith only [h3]
    have hkq_le_eps : (k_sc : ℝ) * (q_aux : ℝ) ≤ (ε / 40) * (D_tot : ℝ) := by
      have hk_rpos : (0 : ℝ) < (k_sc : ℝ) := by exact_mod_cast hk_pos
      calc (k_sc : ℝ) * (q_aux : ℝ)
          ≤ (k_sc : ℝ) * ((D_tot : ℝ) / (K_step : ℝ)) := mul_le_mul_of_nonneg_left hq_le_DK hk_rpos.le
        _ ≤ (k_sc : ℝ) * ((D_tot : ℝ) / (40 * (k_sc : ℝ) / ε)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hK_ge_real) hk_rpos.le
        _ = (ε / 40) * (D_tot : ℝ) := by field_simp [hε_pos.ne', hk_rpos.ne']
    have h1_le_m : (1 : ℝ) ≤ (ε / 100) * (m : ℝ) := by
      have hm1 : 100 / ε ≤ (m : ℝ) := by
        have h100 : 100 / ε ≤ 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η := by
          rw [div_le_div_iff₀ hε_pos hη_pos]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
          have hKr : (400 : ℝ) ≤ (K_step : ℝ) * (r : ℝ) := by nlinarith only [hK_ge400, hr1]
          dsimp only [η]; nlinarith only [hKr, hε_pos]
        exact le_trans h100 hm_big
      have h2 := mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ ε / 100 by positivity)
      have h3 : (ε / 100) * (100 / ε) = 1 := by field_simp [hε_pos.ne']
      linarith only [h2, h3]
    have hL_r : (L : ℝ) = (D_tot : ℝ) + (k_sc : ℝ) * (q_aux : ℝ) + 1 := by dsimp only [L]; push_cast; ring
    have hD_prod : (1 + ε / 40) * (1 + η) ≤ 1 + 4 * ε / 100 := by
      dsimp only [η]; nlinarith only [hε_pos, hε_le]
    calc (L : ℝ) = (D_tot : ℝ) + (k_sc : ℝ) * (q_aux : ℝ) + 1 := hL_r
      _ ≤ (1 + ε / 40) * (D_tot : ℝ) + (ε / 100) * (m : ℝ) := by linarith only [hkq_le_eps, h1_le_m]
      _ ≤ (1 + ε / 40) * ((1 + η) * (m : ℝ)) + (ε / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hDtot_le (show (0 : ℝ) ≤ 1 + ε / 40 by positivity)]
      _ ≤ (1 + 4 * ε / 100) * (m : ℝ) + (ε / 100) * (m : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hD_prod (Nat.cast_nonneg (α := ℝ) m)]
      _ = (1 + ε / 20) * (m : ℝ) := by ring
  have hL_le_2m : (L : ℝ) ≤ 2 * (m : ℝ) := by
    have : 1 + ε / 20 ≤ 2 := by linarith only [hε_le]
    exact le_trans hL_le_sharp (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg m))
  have hL_le_H : (L : ℝ) ≤ (4 * γ / (ε * Real.log (M_top : ℝ))) * H := by
    have h1 := le_trans hL_le_2m (mul_le_mul_of_nonneg_left hm_le_raw (by norm_num))
    have h2 : 2 * (2 * γ / (ε * Real.log (M_top : ℝ)) * H) = (4 * γ / (ε * Real.log (M_top : ℝ))) * H := by ring
    linarith only [h1, h2]
  have hNK1_le : (N : ℝ) / (K₁ : ℝ) ≤ C_NK := by
    have hD0_le : (D₀ : ℝ) ≤ 2 * (m : ℝ) := by
      dsimp only [D₀]; push_cast
      nlinarith only [hD1_le, hη_le, Nat.cast_nonneg (α := ℝ) m]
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
  rw [show (K₁ : ℝ) * (m : ℝ) * Real.log (M_S : ℝ) = (K₁ : ℝ) * (γ * H) by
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
  have hmargin : 10 * M_bud * H ≤ (γ - 2 * δ) * H - (L : ℝ) * Real.log (Q : ℝ) := by
    have hmp_eq : (m : ℝ) * Real.log (M_S : ℝ) = γ * H := by dsimp only [γ]; field_simp [hH_pos.ne']
    have hLlogQ_le : (L : ℝ) * Real.log (Q : ℝ) ≤ (1 + ε / 20) * (1 - ε) * (γ * H) := by
      calc (L : ℝ) * Real.log (Q : ℝ)
          ≤ ((1 + ε / 20) * (m : ℝ)) * ((1 - ε) * Real.log (M_S : ℝ)) :=
            mul_le_mul hL_le_sharp hlogQ_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q))) (by positivity)
        _ = (1 + ε / 20) * (1 - ε) * ((m : ℝ) * Real.log (M_S : ℝ)) := by ring
        _ = (1 + ε / 20) * (1 - ε) * (γ * H) := by rw [hmp_eq]
    have hcoeff : 10 * M_bud ≤ (1 - ε / 5 - (1 + ε / 20) * (1 - ε)) * γ := by
      have h1 : (3 / 4 : ℝ) * ε ≤ 1 - ε / 5 - (1 + ε / 20) * (1 - ε) := by nlinarith only [hε_pos]
      dsimp only [M_bud]; nlinarith only [h1, hε_pos, hγ_pos]
    have h1 := mul_le_mul_of_nonneg_right hcoeff hH_pos.le
    dsimp only [δ]; nlinarith only [h1, hLlogQ_le, hH_pos, hγ_pos]
  have herr1 : ((N : ℝ) / (K₁ : ℝ)) * Real.log (N : ℝ) ≤ M_bud * H := by
    have hlogN_le : Real.log (N : ℝ) ≤ (2 * (r : ℝ) + 2) * Real.log (R : ℝ) := by
      have hN_le2 : (N : ℝ) ≤ (R : ℝ) ^ (2 * r + 2) := by
        have hD1m_r : (D₁ : ℝ) ≤ (m : ℝ) := by
          nlinarith only [hD1_le, hη_le, Nat.cast_nonneg (α := ℝ) m]
        have hD1m : D₁ ≤ m := by exact_mod_cast hD1m_r
        have hK0_le : K₀ ≤ (2 * m) ^ r := le_trans (card_simplexR_le_pow r D₀) (Nat.pow_le_pow_left (by dsimp only [D₀]; omega) r)
        have hK1_le : K₁ ≤ (2 * m) ^ r := le_trans (card_simplexR_le_pow r D₁) (Nat.pow_le_pow_left (by omega) r)
        have hN_r : (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := by exact_mod_cast (by dsimp only [N]; omega : N ≤ 2 * (2 * m) ^ r)
        have h2m_le : 2 * (m : ℝ) ≤ (R : ℝ) ^ 2 := by
          have hMS_ge8 : (8 : ℝ) ≤ (M_S : ℝ) := le_trans (by linarith only [hMS_pow_eps] : (8 : ℝ) ≤ (M_S : ℝ) ^ ε)
            (Real.rpow_le_rpow_of_exponent_le (by linarith only [hMS_r2]) (by linarith only [hε_le] : ε ≤ 1) |>.trans (by rw [Real.rpow_one]))
          have hlogMS_ge2 : (2 : ℝ) ≤ Real.log (M_S : ℝ) := by
            have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hMS_ge8
            have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            rw [h8, Real.log_pow] at h1; push_cast at h1
            have := Real.log_two_gt_d9; linarith
          have hm_le_R : (m : ℝ) ≤ (R : ℝ) := by
            have h1 : (m : ℝ) * Real.log (M_S : ℝ) ≤ H := (div_le_one hH_pos).mp hγ_le1
            nlinarith only [h1, hlogMS_ge2, hH_le_R, Nat.cast_nonneg (α := ℝ) m]
          nlinarith only [hm_le_R, hR_r2]
        calc (N : ℝ) ≤ 2 * (2 * (m : ℝ)) ^ r := hN_r
          _ ≤ (R : ℝ) * ((R : ℝ) ^ 2) ^ r :=
              mul_le_mul hR_r2 (pow_le_pow_left₀ (by positivity) h2m_le r) (by positivity) hR_pos.le
          _ = (R : ℝ) ^ (2 * r + 1) := by rw [← pow_mul]; ring
          _ ≤ (R : ℝ) ^ (2 * r + 2) := pow_le_pow_right₀ (by linarith only [hR_r2]) (by omega)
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
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right this (by linarith only [hlogR_pos])
      _ ≤ M_bud * H := hH_big1
  have herr2 : ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2 ≤ M_bud * H := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    calc ((N : ℝ) / (K₁ : ℝ)) * (L : ℝ) * Real.log 2
        ≤ C_NK * ((4 * γ / (ε * Real.log (M_top : ℝ))) * H) * 1 := by
          refine mul_le_mul ?_ hlog2_le1 (Real.log_nonneg (by norm_num)) (by positivity)
          exact mul_le_mul hNK1_le hL_le_H (Nat.cast_nonneg L) (by linarith only [hCNK_ge1])
      _ = (C_NK * 4 / (ε * Real.log (M_top : ℝ))) * (γ * H) := by ring
      _ ≤ (ε / 200) * (γ * H) := mul_le_mul_of_nonneg_right hC_NK_logM (by positivity)
      _ = M_bud * H := by dsimp only [M_bud]; ring
  have herr3 : (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) +
      δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ M_bud * H := by
    have hlog_a0b0_nn : 0 ≤ Real.log ((a₀ : ℝ) * (b₀ : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by nlinarith only [ha0_pos, hb0_pos] : 1 ≤ a₀ * b₀))
    have hL_div_e0 : (L : ℝ) / (e₀ : ℝ) ≤ 8 * (k_tot : ℝ) * Real.log (R : ℝ) / (ε * Real.log (M_top : ℝ)) := by
      have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
      have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
      have hlogR_p : 0 < Real.log (R : ℝ) := by linarith only [hlogR_pos]
      have hlogM_p : 0 < Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
      rw [div_le_iff₀ he0_rpos]
      have h1 : (L : ℝ) ≤ (4 / (ε * Real.log (M_top : ℝ))) * H := by
        have hγ1 : 4 * γ / (ε * Real.log (M_top : ℝ)) ≤ 4 / (ε * Real.log (M_top : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith only [hγ_le1]) (by positivity)
        exact le_trans hL_le_H (mul_le_mul_of_nonneg_right hγ1 hH_pos.le)
      have h2 := mul_le_mul_of_nonneg_left he0_big
        (show (0 : ℝ) ≤ 8 * (k_tot : ℝ) * Real.log (R : ℝ) / (ε * Real.log (M_top : ℝ)) by positivity)
      have hsimp : (8 * (k_tot : ℝ) * Real.log (R : ℝ) / (ε * Real.log (M_top : ℝ))) *
          (H / (2 * (k_tot : ℝ) * Real.log (R : ℝ))) = (4 / (ε * Real.log (M_top : ℝ))) * H := by
        field_simp [hkt_p.ne', hlogR_p.ne', hε_pos.ne', hlogM_p.ne']; ring
      linarith only [h1, h2, hsimp]
    have hcoeff_le : ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + (1 + δ) ≤
        (U_cnt : ℝ) * (8 * (k_tot : ℝ) * Real.log (R : ℝ) / (ε * Real.log (M_top : ℝ))) + 2 := by
      have h1 : ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) = (U_cnt : ℝ) * ((L : ℝ) / (e₀ : ℝ)) := by ring
      have h2 := mul_le_mul_of_nonneg_left hL_div_e0 (Nat.cast_nonneg (α := ℝ) U_cnt)
      linarith only [h1, h2, hδ_lt1]
    have htail_lt : ((U_cnt : ℝ) * (16 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (M_top : ℝ))) +
        4 * (T : ℝ) * Real.log (R : ℝ)) / M_bud < H := by
      have hmax_nn : 0 ≤ max (8 * (T : ℝ) * Real.log (R : ℝ))
          ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * Real.log (R : ℝ)) :=
        le_trans (by
          have hlogR_nn : 0 ≤ Real.log (R : ℝ) := by linarith only [hlogR_pos]
          positivity) (le_max_left _ _)
      linarith only [hH_big3, hmax_nn]
    have htail_mul := (div_lt_iff₀ hMbud_pos).mp htail_lt
    calc (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
        = (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + (1 + δ)) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
      _ ≤ ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * Real.log (R : ℝ) / (ε * Real.log (M_top : ℝ))) + 2) *
          (2 * (T : ℝ) * Real.log (R : ℝ)) :=
          mul_le_mul hcoeff_le hlog_a0b0_le hlog_a0b0_nn (by
            have hlogR_nn : 0 ≤ Real.log (R : ℝ) := by linarith only [hlogR_pos]
            have hlogM_nn : 0 ≤ Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
            positivity)
      _ = (U_cnt : ℝ) * (16 * (k_tot : ℝ) * (T : ℝ) * (Real.log (R : ℝ)) ^ 2 / (ε * Real.log (M_top : ℝ))) +
          4 * (T : ℝ) * Real.log (R : ℝ) := by ring
      _ ≤ M_bud * H := by linarith only [htail_mul]
  have herr4 : δ * |Real.log ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))))| ≤ δ * H := by
    have hα_r_eq : (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ))) = (x : ℝ) / (y : ℝ) := by
      have hq_cast := congrArg (Rat.cast : ℚ → ℝ) hα_val_eq
      push_cast at hq_cast
      have hs_ne : (s_α : ℝ) ≠ 0 := by rcases hs_α with h | h <;> rw [h] <;> norm_num
      have h1 : (s_α : ℝ) * ((a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q_fn k : ℝ) ^ (σ_fn k * (e_fn k : ℤ)))) =
          (s_α : ℝ) * ((x : ℝ) / (y : ℝ)) := by linear_combination hq_cast
      exact mul_left_cancel₀ hs_ne h1
    rw [hα_r_eq, Real.log_div (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))]
    have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
    have hlogy_nn : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast hy)
    have habs_le : |Real.log (x : ℝ) - Real.log (y : ℝ)| ≤ H := by
      rw [abs_le]; constructor <;> linarith only [hlogx_nn, hlogy_nn, hx_le_H, hy_le_H]
    exact mul_le_mul_of_nonneg_left habs_le hδ_pos.le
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
    have hB_big : 1600 * Real.log (R : ℝ) / (ε ^ 2 * Real.log (M_top : ℝ)) ≤ (B_const : ℝ) := by
      dsimp only [B_const]; push_cast
      have := Nat.le_ceil (1600 * Real.log (R : ℝ) / (ε ^ 2 * Real.log (M_top : ℝ)))
      linarith only [this]
    have hterm1 : (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ M_bud * H := by
      have hB_rpos : (0 : ℝ) < (B_const : ℝ) := by exact_mod_cast hB_pos
      have hlogM_p : 0 < Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
      have hlogR_p : 0 < Real.log (R : ℝ) := by linarith only [hlogR_pos]
      calc (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ))
          ≤ (2 * ((4 * γ / (ε * Real.log (M_top : ℝ))) * H) / (B_const : ℝ)) * Real.log (R : ℝ) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le_H (by norm_num)) hB_rpos.le)
              hWall_le hWall_nn (by positivity)
        _ = (8 * Real.log (R : ℝ) / (ε * Real.log (M_top : ℝ) * (B_const : ℝ))) * (γ * H) := by ring
        _ ≤ (ε / 200) * (γ * H) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            have h1 := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * Real.log (M_top : ℝ))).mp hB_big
            have hrew : (ε / 200) * (ε * Real.log (M_top : ℝ) * (B_const : ℝ)) =
                ((B_const : ℝ) * (ε ^ 2 * Real.log (M_top : ℝ))) / 200 := by ring
            linarith only [h1, hrew]
        _ = M_bud * H := by dsimp only [M_bud]; ring
    have hterm2 : Real.log (R : ℝ) ≤ M_bud * H := by
      have h1 : Real.log (R : ℝ) ≤ (2 * C_NK * ((r : ℝ) + 2) + 2) * Real.log (R : ℝ) := by
        have : 1 ≤ 2 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1, hr_rpos]
        nlinarith only [this, hlogR_pos]
      exact le_trans h1 hH_big1
    linarith only [hterm1, hterm2, hWall_le]
  have hδW_le : δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
      (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ δ * H :=
    mul_le_mul_of_nonneg_left hmaxW_le hδ_pos.le
  nlinarith only [hδW_le, hmargin, herr1, herr2, herr3, herr4, herr5, hMbud_pos, hH_pos]

end CompositeRadicalShearedAbc

end AbcResearch
