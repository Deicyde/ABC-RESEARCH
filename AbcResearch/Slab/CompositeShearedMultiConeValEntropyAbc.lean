import AbcResearch.Slab.CompositeRadicalDyadicUnboundedThirdTermAbcTheorems
import AbcResearch.Slab.ValuationEntropyMultiConePastenBreakthroughAbc

/-!
# 모듈 126: 합성-기저 전단 행렬식 × 다중-광선 유리원뿔 × 부치 엔트로피 무제한 제3항 `abc` 돌파
# (`CompositeShearedMultiConeValEntropyAbc`)

모듈 112–113의 **합성 근기 이진-버킷 전단 행렬식 엔진**(`CompositeRadicalDyadicShearedAbcUnboundedThirdTerm`,
`CompositeRadicalDyadicUnboundedThirdTermAbcTheorems`)을
모듈 124–125의 **다중-광선 유리원뿔 + 잔여 부치 엔트로피 기저**(`MultiConeArbitrarySplitAndArchimedeanBridgeAbc`,
`ValuationEntropyMultiConePastenBreakthroughAbc`)와 **단일 통합 정리로 완전 융합**한다!

## 핵심 구조 (`sorry`, `admit`, 커스텀 `axiom` 0개):
1. **제1부 (`exists_composite_base_collision_fiber_subexp`, `composite_base_sheared_r_dim_contradiction_given_tuple`)**:
   모듈 112의 충돌 파이버 및 $r$-차원 합성 근기 전단 모순 엔진을 소수 기저에서
   **임의의 쌍별 서로소 합성 기저 $q_k \ge 2$**로 무손실 일반화한다 (`hq_prime`·Kummer 이론 완전 불필요!).
2. **제2부 (`composite_base_general_multiscale_sheared_kill`, `exists_multiCone_composite_base_factorization`, `composite_base_multiCone_multiscale_sheared_kill`)**:
   $D = 1$ 다중-광선 유리원뿔 분해에서 생성되는 합성 광선 기저 $U_{x,i}, U_{y,i}$ 및 잔여 소인수를 결합하여:
   - 기저 개수 $s \le 2K + k_{\mathrm{gt}}$ (단 $N=0$일 때 $s \le k_{\mathrm{gt}}$),
   - 전체 로그 합 $W_{\mathrm{all}} = \sum \log q_k \le (N + 1) \log \operatorname{rad}(x y)$ (**$K$에 완전 무관, $z$에도 완전 무관!**),
   - 합성-기저 다중스케일 전단 소멸 정리 도출!
3. **제3부 (모듈 125 융합)**:
   - **주정리 126.4**: 무조건적 합성-전단 다중-원뿔 부치-엔트로피 무제한 제3항 `abc` 정리 (`D = 1`, `exp(D)` 손실 0!).
   - **주정리 126.5**: 임의의 무제곱 계수 + 무제한 제3항 근기($\omega(w) \to \infty$)를 가진 일반화 다중-거듭제곱 Fermat–Catalan 정리
     $A_0 u_{\mathrm{sq}} \prod x_i^{p_i} + B_0 v_{\mathrm{sq}} \prod y_j^{q_j} = d w^2$에 대한
     $W^{o(1)} \cdot \operatorname{PolyLog}_{K_1, K_2, N}(A_0 B_0 u_{\mathrm{sq}} v_{\mathrm{sq}} d, \operatorname{rad}(x y))$ 상계!
-/

namespace AbcResearch

open Nat Finset Matrix BigOperators
open scoped Classical

section CompositeBaseShearedEngine

/-! ## 제1부: 임의의 합성 기저 $q_k \ge 2$ 위 합성 무제곱 법 $M_S$ 충돌 파이버 및 $r$-차원 전단 모순 엔진 -/

set_option maxHeartbeats 800000 in
/-- **정리 126.1 (`exists_composite_base_collision_fiber_subexp` — 합성 기저 충돌 파이버)**:
모듈 112의 `exists_composite_collision_fiber_subexp`를 소수 기저 $q_k$에서
**임의의 합성 기저 $q_k \ge 2$** ($(q_k, M_S) = 1$, $q_0$은 $q_k$ ($k \ne 0$)와 서로소, 소수 인자 $p_0 \mid q_0$)로
완전 일반화한다! Kummer 이론이나 원시성 가정은 전혀 불필요하다. -/
theorem exists_composite_base_collision_fiber_subexp
    {s U_cnt B Q N_fib p₀ : ℕ} (hs : 1 ≤ s)
    (S_mod : Finset ℕ) (_hS_ne : S_mod.Nonempty) (hS_pr : ∀ p ∈ S_mod, p.Prime)
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    (hq_ge2 : ∀ k, 2 ≤ q k)
    (hq_cop_MS : ∀ k, (q k).Coprime (∏ p ∈ S_mod, p))
    (hq0_cop : ∀ k, k ≠ ⟨0, hs⟩ → (q ⟨0, hs⟩).Coprime (q k))
    (hp0_prime : p₀.Prime) (hp0_dvd : p₀ ∣ q ⟨0, hs⟩)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (he_pos : ∀ k, 1 ≤ e k)
    (hB_pos : 1 ≤ B) (hQ_ge16 : 16 ≤ Q)
    (hQ_lt_MS : Q < ∏ p ∈ S_mod, p) (hN_pos : 1 ≤ N_fib)
    (hpigeon :
      let M_S : ℕ := ∏ p ∈ S_mod, p
      let D_set : Finset ℕ := (primesInBand (Q / 16 + 1) Q).filter (fun d => d ∉ S_mod ∧ d ≠ p₀)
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
  have : NeZero M_S := ⟨hMS_pos.ne'⟩
  set k0 : Fin s := ⟨0, hs⟩
  set e0 : ℕ := e k0
  have he0_pos : 0 < e0 := he_pos k0
  let u_fn : ℕ → Fin s → ℕ := fun u0 k => (u0 * e k) / e0
  have hu_fn_0 : ∀ u0 : ℕ, u_fn u0 k0 = u0 := fun u0 => Nat.mul_div_cancel u0 he0_pos
  set D_set : Finset ℕ := (primesInBand (Q / 16 + 1) Q).filter (fun d => d ∉ S_mod ∧ d ≠ p₀)
  set Dom : Finset (ℕ × ℕ) := Finset.range U_cnt ×ˢ D_set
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
    dsimp only [d_fn]; simp only [hh, ↓reduceDIte]; exact Classical.choose_spec (hex_d (n₀ + h) (hH_mem_St h hh).1)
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
          linarith only [hr']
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
    have hq_pos : ∀ k : Fin s, 0 < q k := fun k => by have := hq_ge2 k; omega
    have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_pos k).ne'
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
      Nat.mul_pos (Finset.prod_pos fun k _ => pow_pos (hq_pos k) _) hd0_pos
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
      have hnot_dvd_d0 : ¬ p₀ ∣ d₀ := fun hdvd =>
        (Finset.mem_filter.mp hd0_D).2.2 ((Nat.prime_dvd_prime_iff_eq hp0_prime (hd_pr d₀ hd0_D)).mp hdvd).symm
      have hnot_dvd_dh : ¬ p₀ ∣ d_fn h := fun hdvd =>
        (Finset.mem_filter.mp (hd_D h hh)).2.2 ((Nat.prime_dvd_prime_iff_eq hp0_prime (hd_pr (d_fn h) (hd_D h hh))).mp hdvd).symm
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
          ¬ p₀ ∣ ∏ k : Fin s, (q k) ^ (ex k) := fun ex hex0 hdvd => by
        obtain ⟨k, _, hpk⟩ := hprime_dvd_prod hp0_prime Finset.univ _ hdvd
        have hpk' := hp0_prime.dvd_of_dvd_pow hpk
        by_cases hk : k = k0
        · subst hk; rw [hex0, pow_zero] at hpk; exact hp0_prime.not_dvd_one hpk
        · exact hp0_prime.not_dvd_one ((hq0_cop k hk) ▸ Nat.dvd_gcd hp0_dvd hpk')
      by_cases hpos : 0 < e_eff k0
      · have hdvd_num : p₀ ∣ numN := dvd_mul_of_dvd_left
          (dvd_trans (dvd_trans hp0_dvd (dvd_pow_self (q k0) (by omega)))
            (Finset.dvd_prod_of_mem (fun k => (q k) ^ (e_eff k).toNat) (Finset.mem_univ k0))) _
        rw [hnum_eq_den] at hdvd_num
        rcases hp0_prime.dvd_mul.mp hdvd_num with hprod_d | hd0_d
        · exact hnot_dvd_prod_of_zero (fun k => (-e_eff k).toNat) (Int.toNat_of_nonpos (by omega)) hprod_d
        · exact hnot_dvd_d0 hd0_d
      · have hneg : 0 < -e_eff k0 := by omega
        have hdvd_den : p₀ ∣ denN := dvd_mul_of_dvd_left
          (dvd_trans (dvd_trans hp0_dvd (dvd_pow_self (q k0) (by omega)))
            (Finset.dvd_prod_of_mem (fun k => (q k) ^ (-e_eff k).toNat) (Finset.mem_univ k0))) _
        rw [← hnum_eq_den] at hdvd_den
        rcases hp0_prime.dvd_mul.mp hdvd_den with hprod_d | hdh_d
        · exact hnot_dvd_prod_of_zero (fun k => (e_eff k).toNat) (Int.toNat_of_nonpos (by omega)) hprod_d
        · exact hnot_dvd_dh hdh_d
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
      hp.not_dvd_one ((hq_cop_MS k) ▸ Nat.dvd_gcd hd hp_dvd_MS)
    have hp_ndvd_d : ∀ d' ∈ D_set, ¬ p ∣ d' := fun d' hd' hd =>
      (Finset.mem_filter.mp hd').2.1 (((Nat.prime_dvd_prime_iff_eq hp (hd_pr d' hd')).mp hd) ▸ hpS)
    have hq_qval : ∀ k : Fin s, ∀ z : ℤ, QValGe p 0 ((q k : ℚ) ^ z) := fun k z =>
      QValGe_zpow_zero hp (QValGe_nat p hp (q k))
        ⟨1, q k, hp_ndvd_q k, hq_pos k, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩ z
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
/-- **정리 126.2 (`composite_base_sheared_r_dim_contradiction_given_tuple` — 합성 기저 `r`-차원 전단 모순 엔진)**:
모듈 112의 `composite_sheared_r_dim_contradiction_given_tuple`를 임의의 합성 기저 $q_k \ge 2$
($\forall p \in S_{\mathrm{mod}},\, p \nmid q_k$)로 완전 일반화한다! -/
theorem composite_base_sheared_r_dim_contradiction_given_tuple
    {r s m D₁ L U_cnt B Q a₀ b₀ d₀ : ℕ} {s_α : ℤ} {δ : ℝ}
    (S_mod : Finset ℕ) (_hS_ne : S_mod.Nonempty) (hS_pr : ∀ p ∈ S_mod, p.Prime)
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    {h : Fin r → ℕ} {v : Fin r → Fin s → ℤ} {d : Fin r → ℕ}
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hq_ge2 : ∀ k, 2 ≤ q k) (hq_ndvd_S : ∀ k, ∀ p ∈ S_mod, ¬ p ∣ q k)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (he_pos : ∀ k, 1 ≤ e k)
    (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀)
    (hS_a0 : ∀ p ∈ S_mod, ¬ p ∣ a₀) (hS_b0 : ∀ p ∈ S_mod, ¬ p ∣ b₀)
    (hs_α : s_α = 1 ∨ s_α = -1)
    (_hm : 1 ≤ m) (_hD1 : 1 ≤ D₁) (hL_ge2 : 2 ≤ L)
    (hB_pos : 1 ≤ B) (_hQ_ge2 : 2 ≤ Q)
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
  have hq_pos : ∀ k : Fin s, 0 < q k := fun k => by have := hq_ge2 k; omega
  set α : ℚ := (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ)))
  let β : Fin r → ℚ := fun t => (∏ k : Fin s, (q k : ℚ) ^ (σ k * v t k)) * (d t : ℚ) / (d₀ : ℚ)
  have hd0_pos : 0 < d₀ := by omega
  have hd_pos : ∀ t : Fin r, 0 < d t := fun t => by have := (hd_Icc t).1; omega
  have hq_ne0 : ∀ k : Fin s, (q k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hq_pos k).ne'
  have ha0_ne0 : (a₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0_ne0 : (b₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsα_ne0 : (s_α : ℚ) ≠ 0 := by rcases hs_α with rfl | rfl <;> norm_num
  have hα_ne0 : α ≠ 0 := by
    dsimp only [α]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hsα_ne0 ha0_ne0) hb0_ne0)
      (Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hq_ne0 k))
  have hα_0 : ∀ p ∈ S_mod, QValGe p 0 α := fun p hpS => by
    have hp := hS_pr p hpS
    have hQ0_prod : QValGe p 0 (∏ k : Fin s, (q k : ℚ) ^ (σ k * (e k : ℤ))) := by
      have hq_z : ∀ k : Fin s, QValGe p 0 ((q k : ℚ) ^ (σ k * (e k : ℤ))) := fun k =>
        QValGe_zpow_zero hp (QValGe_nat p hp (q k))
          ⟨1, q k, hq_ndvd_S k p hpS, hq_pos k, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩ _
      simpa using QValGe_finset_prod hp Finset.univ (fun _ => 0) _ (fun k _ => hq_z k)
    dsimp only [α]; rw [div_eq_mul_inv]
    have h1 : QValGe p 0 ((s_α : ℚ) * (a₀ : ℚ)) := by
      simpa using QValGe_mul hp (QValGe_int p hp s_α) (QValGe_nat p hp a₀)
    have h2 : QValGe p 0 (b₀ : ℚ)⁻¹ :=
      ⟨1, b₀, hS_b0 p hpS, by omega, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩
    simpa using QValGe_mul hp (QValGe_mul hp h1 h2) hQ0_prod
  have hα_inv0 : ∀ p ∈ S_mod, QValGe p 0 α⁻¹ := fun p hpS => by
    have hp := hS_pr p hpS
    dsimp only [α]
    rw [mul_inv, div_eq_mul_inv, mul_inv, inv_inv, ← Finset.prod_inv_distrib]
    have hprod_inv : QValGe p 0 (∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹) := by
      have heq : (∏ k : Fin s, ((q k : ℚ) ^ (σ k * (e k : ℤ)))⁻¹) =
          ∏ k : Fin s, (q k : ℚ) ^ (-(σ k * (e k : ℤ))) :=
        Finset.prod_congr rfl fun k _ => (_root_.zpow_neg _ _).symm
      rw [heq]
      have hq_z : ∀ k : Fin s, QValGe p 0 ((q k : ℚ) ^ (-(σ k * (e k : ℤ)))) := fun k =>
        QValGe_zpow_zero hp (QValGe_nat p hp (q k))
          ⟨1, q k, hq_ndvd_S k p hpS, hq_pos k, by simp only [pow_zero, one_mul, Int.cast_one, one_div]⟩ _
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
      (Finset.prod_pos fun k _ => pow_pos (hq_pos k) _))
      (Finset.prod_pos fun k _ => pow_pos (hq_pos k) _)) (pow_pos hd0_pos _)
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
  set W_pos : ℝ := ∑ k ∈ posS, (e k : ℝ) * Real.log (q k : ℝ)
  set W_neg : ℝ := ∑ k ∈ negS, (e k : ℝ) * Real.log (q k : ℝ)
  set W_all : ℝ := ∑ k : Fin s, Real.log (q k : ℝ)
  set α_r : ℝ := (a₀ : ℝ) / (b₀ : ℝ) * (∏ k : Fin s, (q k : ℝ) ^ (σ k * (e k : ℤ)))
  have hα_r_pos : 0 < α_r :=
    mul_pos (div_pos (by exact_mod_cast ha₀) (by exact_mod_cast hb₀))
      (Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast hq_pos k) _)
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
      Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast hq_pos k) _
    have hprod_q_v_pos : ∀ t : Fin r, 0 < ∏ k : Fin s, (q k : ℝ) ^ (σ k * v t k) := fun t =>
      Finset.prod_pos fun k _ => zpow_pos (by exact_mod_cast hq_pos k) _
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
        have h2 : (0 : ℝ) < ∏ k ∈ posS, (q k : ℝ) ^ E_pos := Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast hq_pos k) _
        have h3 : (0 : ℝ) < ∏ k ∈ negS, (q k : ℝ) ^ E_neg k := Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast hq_pos k) _
        have h4 : (0 : ℝ) < (d₀ : ℝ) ^ L := pow_pos (by exact_mod_cast hd0_pos) _
        rw [Real.log_mul (mul_pos (mul_pos h1 h2) h3).ne' h4.ne',
            Real.log_mul (mul_pos h1 h2).ne' h3.ne',
            Real.log_mul h1.ne' h2.ne', Real.log_pow, Real.log_pow,
            Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast hq_pos k) _).ne'),
            Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast hq_pos k) _).ne')]
        simp only [Real.log_pow]
      have hlogα : Real.log α_r =
          Real.log (a₀ : ℝ) - Real.log (b₀ : ℝ) + ∑ k : Fin s, (σ k : ℝ) * (e k : ℝ) * Real.log (q k : ℝ) := by
        dsimp only [α_r]
        rw [Real.log_mul (div_pos (by exact_mod_cast ha₀) (by exact_mod_cast hb₀)).ne' hprod_q_e_pos.ne',
            Real.log_div (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast hq_pos k) _).ne')]
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [Real.log_zpow]; push_cast; ring
      have hlogβ : ∀ t : Fin r, Real.log ((β_r t) ^ (j t)) =
          (j t : ℝ) * (∑ k : Fin s, (σ k : ℝ) * (v t k : ℝ) * Real.log (q k : ℝ)) +
          (j t : ℝ) * Real.log (d t : ℝ) - (j t : ℝ) * Real.log (d₀ : ℝ) := fun t => by
        rw [Real.log_pow]; dsimp only [β_r]
        rw [Real.log_div (mul_pos (hprod_q_v_pos t) (by exact_mod_cast hd_pos t)).ne' (by exact_mod_cast hd0_pos.ne'),
            Real.log_mul (hprod_q_v_pos t).ne' (by exact_mod_cast (hd_pos t).ne'),
            Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast hq_pos k) _).ne')]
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
      Real.log_nonneg (by have := hq_ge2 k; exact_mod_cast (by omega : 1 ≤ q k))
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
              Real.log_prod (fun k _ => (zpow_pos (by exact_mod_cast hq_pos k) _).ne')]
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
      refine Finset.sum_congr rfl fun σp _ => by simp [Units.smul_def]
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

end CompositeBaseShearedEngine

section CompositeBaseMultiConeKill

/-! ## 제2부: 임의의 합성-기저 다중스케일 전단 소멸 엔진 및 `D = 1` 다중-광선 합성 기저 추출 -/

set_option maxHeartbeats 1600000 in
/-- **정리 126.3a (`composite_base_general_multiscale_sheared_kill`)**:
임의의 쌍별 서로소 합성 기저 $q_k \ge 2$ ($k \in \mathrm{Fin}\,s$, $s \le k_{\mathrm{tot}}$,
$\sum_k \log q_k \le W_{\mathrm{ub}}$)와 소형부 $(a_0, b_0)$ ($\log(a_0 b_0) \le L_{ab}$)를 통한
$x, y$ 분해에 대해, 합성 무제곱 법 $M_S = \prod_{p \in S_{\mathrm{mod}}} p$ 위의
다중-스케일 전단 모순 엔진을 실행한다! -/
theorem composite_base_general_multiscale_sheared_kill
    {x y z a₀ b₀ s k_tot M_top m : ℕ} {ε H L_ab W_ub : ℝ}
    (S_mod : Finset ℕ)
    {q e : Fin s → ℕ} {σ : Fin s → ℤ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (_hcop_xy : x.Coprime y) (_hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (ha0_pos : 1 ≤ a₀) (hb0_pos : 1 ≤ b₀)
    (hS_a0 : ∀ p ∈ S_mod, ¬ p ∣ a₀) (hS_b0 : ∀ p ∈ S_mod, ¬ p ∣ b₀)
    (hLab_nn : 0 ≤ L_ab) (hlog_a0b0 : Real.log ((a₀ : ℝ) * (b₀ : ℝ)) ≤ L_ab)
    (hWub_pos : (1 / 2 : ℝ) < W_ub) (hWall_le : ∑ k : Fin s, Real.log (q k : ℝ) ≤ W_ub)
    (hs_le : s ≤ k_tot) (hk_tot : 1 ≤ k_tot) (hM_top : 2 ≤ M_top)
    (hq_ge2 : ∀ k, 2 ≤ q k)
    (hq_cop : ∀ k₁ k₂, k₁ ≠ k₂ → (q k₁).Coprime (q k₂))
    (hq_cop_MS : ∀ k, (q k).Coprime (∏ p ∈ S_mod, p))
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1)
    (he_pos : ∀ k, 1 ≤ e k)
    (hx_fact : x = a₀ * ∏ k ∈ Finset.univ.filter (fun k : Fin s => σ k = 1), (q k) ^ (e k))
    (hy_fact : y = b₀ * ∏ k ∈ Finset.univ.filter (fun k : Fin s => σ k = -1), (q k) ^ (e k))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hH_pos : 0 < H) (hH_le_R : H ≤ (rad (x * y * z) : ℝ))
    (hx_le_H : Real.log (x : ℝ) ≤ H) (hy_le_H : Real.log (y : ℝ) ≤ H)
    (hxy_sum : (3 / 4 : ℝ) * H ≤ Real.log (x : ℝ) + Real.log (y : ℝ))
    (hS_ne : S_mod.Nonempty) (hS_sub : S_mod ⊆ z.primeFactors)
    (hm_pos : 1 ≤ m) (hm_le_val : ∀ p ∈ S_mod, m ≤ z.factorization p)
    (hMS_le_top : (∏ p ∈ S_mod, p) ≤ M_top)
    (hMS_big : (M_top : ℝ) ^ (ε / 2) < ((∏ p ∈ S_mod, p : ℕ) : ℝ))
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
      (2 * C_NK * ((r : ℝ) + 2) + 2) * max (Real.log (R : ℝ)) W_ub ≤ M_bud * H)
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
      let B_const : ℕ := ⌈1600 * W_ub / (ε ^ 2 * Real.log (M_top : ℝ))⌉₊ + 2
      let A_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
      let W_fejer : ℝ := 20 + 2 * ε * Real.log (M_top : ℝ) + (k_tot : ℝ) * Real.log (B_const : ℝ)
      let N_fib : ℕ := ⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ + 100
      let U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot⌉₊ + 2
      max (4 * L_ab)
          ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub) +
        ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ))) + 2) * L_ab / M_bud < H) :
    False := by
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
  set B_const : ℕ := ⌈1600 * W_ub / (ε ^ 2 * Real.log (M_top : ℝ))⌉₊ + 2
  set A_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
  set W_fejer : ℝ := 20 + 2 * ε * Real.log (M_top : ℝ) + (k_tot : ℝ) * Real.log (B_const : ℝ)
  set N_fib : ℕ := ⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ + 100
  set U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot⌉₊ + 2
  change C_NK * 4 / (ε * Real.log (M_top : ℝ)) ≤ ε / 200 at hC_NK_logM
  change (2 * C_NK * ((r : ℝ) + 2) + 2) * max (Real.log (R : ℝ)) W_ub ≤ M_bud * H at hH_big1
  change 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (M_top : ℝ) / γ ≤ H at hH_big2
  change max (4 * L_ab)
      ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub) +
    ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ))) + 2) * L_ab / M_bud < H at hH_big3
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
  have hq_pos : ∀ k : Fin s, 0 < q k := fun k => by have := hq_ge2 k; omega
  have h4Lab_lt_H : 4 * L_ab < H := by
    have hpos_tail : 0 ≤ ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ))) + 2) * L_ab / M_bud := by
      have hlogM_nn : 0 ≤ Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
      have hWub_nn : 0 ≤ W_ub := by linarith only [hWub_pos]
      positivity
    have hmax := le_max_left (4 * L_ab) ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub)
    linarith only [hH_big3, hmax, hpos_tail]
  -- Total log weight of the composite bases `∑ k, e_k * log q_k ≥ (1/2) * H`, hence `s ≥ 1`!
  have hsum_e_logq : (1 / 2 : ℝ) * H ≤ ∑ k : Fin s, (e k : ℝ) * Real.log (q k : ℝ) := by
    set posS : Finset (Fin s) := Finset.univ.filter (fun k : Fin s => σ k = 1)
    set negS : Finset (Fin s) := Finset.univ.filter (fun k : Fin s => σ k = -1)
    have hdisj : Disjoint posS negS := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : posS ∪ negS = Finset.univ := by
      ext k; simp only [posS, negS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hσ k
    have hlogx : Real.log (x : ℝ) = Real.log (a₀ : ℝ) + ∑ k ∈ posS, (e k : ℝ) * Real.log (q k : ℝ) := by
      conv_lhs => rw [hx_fact]
      push_cast
      rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0))
            (Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast hq_pos k) _).ne',
          Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast hq_pos k) _).ne')]
      congr 1; refine Finset.sum_congr rfl fun k _ => Real.log_pow _ _
    have hlogy : Real.log (y : ℝ) = Real.log (b₀ : ℝ) + ∑ k ∈ negS, (e k : ℝ) * Real.log (q k : ℝ) := by
      conv_lhs => rw [hy_fact]
      push_cast
      rw [Real.log_mul (by exact_mod_cast (by omega : b₀ ≠ 0))
            (Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast hq_pos k) _).ne',
          Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast hq_pos k) _).ne')]
      congr 1; refine Finset.sum_congr rfl fun k _ => Real.log_pow _ _
    have hlog_xy : Real.log (x : ℝ) + Real.log (y : ℝ) =
        Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + ∑ k : Fin s, (e k : ℝ) * Real.log (q k : ℝ) := by
      rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0)) (by exact_mod_cast (by omega : b₀ ≠ 0)),
          hlogx, hlogy, ← hunion, Finset.sum_union hdisj]; ring
    linarith only [hlog_xy, hxy_sum, hlog_a0b0, h4Lab_lt_H, hH_pos]
  have hs_pos : 1 ≤ s := by
    by_contra hs0; push Not at hs0
    have hs_eq0 : s = 0 := by omega
    subst hs_eq0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum_e_logq
    linarith only [hsum_e_logq, hH_pos]
  have huniv_ne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
  obtain ⟨k_dom, _, hk_dom_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin s)) (fun k => (e k : ℝ) * Real.log (q k : ℝ)) huniv_ne
  -- Swap index `0` with `k_dom` so the dominant base sits at `k0 = ⟨0, hs_pos⟩`!
  let π : Fin s ≃ Fin s := Equiv.swap ⟨0, hs_pos⟩ k_dom
  let q_fn : Fin s → ℕ := fun k => q (π k)
  let e_fn : Fin s → ℕ := fun k => e (π k)
  let σ_fn : Fin s → ℤ := fun k => σ (π k)
  have hq_fn_ge2 : ∀ k, 2 ≤ q_fn k := fun k => hq_ge2 (π k)
  have hq_fn_pos : ∀ k, 0 < q_fn k := fun k => hq_pos (π k)
  have hq_fn_cop : ∀ k₁ k₂, k₁ ≠ k₂ → (q_fn k₁).Coprime (q_fn k₂) := fun k₁ k₂ h =>
    hq_cop (π k₁) (π k₂) (fun heq => h (π.injective heq))
  have hq_fn_cop_MS : ∀ k, (q_fn k).Coprime M_S := fun k => hq_cop_MS (π k)
  have hσ_fn : ∀ k, σ_fn k = 1 ∨ σ_fn k = -1 := fun k => hσ (π k)
  have he_fn_pos : ∀ k, 1 ≤ e_fn k := fun k => he_pos (π k)
  have hWall_fn : ∑ k : Fin s, Real.log (q_fn k : ℝ) ≤ W_ub := by
    dsimp only [q_fn]; rw [Equiv.sum_comp π (fun k => Real.log (q k : ℝ))]; exact hWall_le
  have hx_fact_fn : x = a₀ * ∏ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (q_fn k) ^ (e_fn k) := by
    rw [hx_fact]; congr 1
    refine (Finset.prod_equiv π (by intro k; simp [σ_fn]) (fun k _ => rfl)).symm
  have hy_fact_fn : y = b₀ * ∏ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (q_fn k) ^ (e_fn k) := by
    rw [hy_fact]; congr 1
    refine (Finset.prod_equiv π (by intro k; simp [σ_fn]) (fun k _ => rfl)).symm
  set k0 : Fin s := ⟨0, hs_pos⟩
  have hπ0 : π k0 = k_dom := Equiv.swap_apply_left k0 k_dom
  set e₀ : ℕ := e_fn k0
  have he0_pos : 1 ≤ e₀ := he_fn_pos k0
  have hq0_big : H / (2 * (k_tot : ℝ)) ≤ (e₀ : ℝ) * Real.log (q_fn k0 : ℝ) := by
    have hsum_le : ∑ k : Fin s, (e k : ℝ) * Real.log (q k : ℝ) ≤
        (s : ℝ) * ((e k_dom : ℝ) * Real.log (q k_dom : ℝ)) := by
      calc _ ≤ ∑ _k : Fin s, ((e k_dom : ℝ) * Real.log (q k_dom : ℝ)) :=
            Finset.sum_le_sum fun k _ => hk_dom_max k (Finset.mem_univ k)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdom_nn : 0 ≤ (e k_dom : ℝ) * Real.log (q k_dom : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have := hq_ge2 k_dom; exact_mod_cast (by omega : 1 ≤ q k_dom)))
    have hs_r : (s : ℝ) ≤ (k_tot : ℝ) := by exact_mod_cast hs_le
    have hmul : (1 / 2 : ℝ) * H ≤ (k_tot : ℝ) * ((e k_dom : ℝ) * Real.log (q k_dom : ℝ)) :=
      le_trans hsum_e_logq (le_trans hsum_le (mul_le_mul_of_nonneg_right hs_r hdom_nn))
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    have hdom_eq : (e₀ : ℝ) * Real.log (q_fn k0 : ℝ) = (e k_dom : ℝ) * Real.log (q k_dom : ℝ) := by
      dsimp only [e₀, e_fn, q_fn]; rw [hπ0]
    rw [hdom_eq]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k_tot : ℝ))).mpr (by linarith only [hmul])
  have hlog_q0_le : Real.log (q_fn k0 : ℝ) ≤ W_ub := by
    have h1 : Real.log (q_fn k0 : ℝ) ≤ ∑ k : Fin s, Real.log (q_fn k : ℝ) :=
      Finset.single_le_sum (fun k _ => Real.log_nonneg (by have := hq_fn_ge2 k; exact_mod_cast (by omega : 1 ≤ q_fn k)))
        (Finset.mem_univ k0)
    exact le_trans h1 hWall_fn
  have he0_big : H / (2 * (k_tot : ℝ) * W_ub) ≤ (e₀ : ℝ) := by
    have hW_p : 0 < W_ub := by linarith only [hWub_pos]
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k_tot : ℝ) * W_ub)]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (k_tot : ℝ))).mp hq0_big
    have h2 : (e₀ : ℝ) * Real.log (q_fn k0 : ℝ) ≤ (e₀ : ℝ) * W_ub :=
      mul_le_mul_of_nonneg_left hlog_q0_le (Nat.cast_nonneg _)
    nlinarith only [h1, h2, hkt_p]
  have he0_le : (e₀ : ℝ) ≤ 4 * H := by
    have hpow_le : (q_fn k0) ^ e₀ ≤ x * y := by
      rcases hσ_fn k0 with h1 | h1
      · have hdvd : (q_fn k0) ^ e₀ ∣ x := by
          rw [hx_fact_fn]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun k => (q_fn k) ^ (e_fn k))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k0, h1⟩)) a₀
        exact Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_left hdvd y)
      · have hdvd : (q_fn k0) ^ e₀ ∣ y := by
          rw [hy_fact_fn]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun k => (q_fn k) ^ (e_fn k))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k0, h1⟩)) b₀
        exact Nat.le_of_dvd (by positivity) (dvd_mul_of_dvd_right hdvd x)
    have hlog_le : (e₀ : ℝ) * Real.log (q_fn k0 : ℝ) ≤ 2 * H := by
      have h1 := Real.log_le_log (pow_pos (by exact_mod_cast hq_fn_pos k0) e₀)
        (by exact_mod_cast hpow_le : (q_fn k0 : ℝ) ^ e₀ ≤ ((x * y : ℕ) : ℝ))
      rw [Real.log_pow, Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : x ≠ 0)) (by exact_mod_cast (by omega : y ≠ 0))] at h1
      linarith only [h1, hx_le_H, hy_le_H]
    have hlog_q0_ge : (1 / 2 : ℝ) ≤ Real.log (q_fn k0 : ℝ) := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hq_fn_ge2 k0 : (2 : ℝ) ≤ (q_fn k0 : ℝ))
      linarith [Real.log_two_gt_d9]
    nlinarith only [hlog_le, hlog_q0_ge, Nat.cast_nonneg (α := ℝ) e₀]
  -- Pick a prime divisor `p₀ ∣ q_fn k0` for the composite-base collision fiber!
  obtain ⟨p₀, hp0_prime, hp0_dvd⟩ := Nat.exists_prime_and_dvd (by have := hq_fn_ge2 k0; omega : q_fn k0 ≠ 1)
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
  set D_set : Finset ℕ := (primesInBand (Q / 16 + 1) Q).filter (fun d => d ∉ S_mod ∧ d ≠ p₀)
  have hD_card_ge : (M_S : ℝ) ^ (1 - ε) / (16 * Real.log (M_S : ℝ)) ≤ (D_set.card : ℝ) := by
    have hband := card_primes_in_band_ge hQ_ge_1e6
    have hsub_union : primesInBand (Q / 16 + 1) Q ⊆ D_set ∪ (S_mod ∪ {p₀}) := by
      intro d hd
      by_cases h1 : d ∉ S_mod ∧ d ≠ p₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, h1⟩)
      · rw [not_and_or, not_not, not_not] at h1
        refine Finset.mem_union_right _ ?_
        rcases h1 with hS | hq
        · exact Finset.mem_union_left _ hS
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hq)
    have hcard_nat : (primesInBand (Q / 16 + 1) Q).card ≤ D_set.card + S_mod.card + 1 := by
      have h1 := Finset.card_le_card hsub_union
      have h2 := Finset.card_union_le D_set (S_mod ∪ {p₀})
      have h3 := Finset.card_union_le S_mod {p₀}
      rw [Finset.card_singleton] at h3; omega
    have hS_card_le : (S_mod.card : ℝ) ≤ 2 * Real.log (M_S : ℝ) := by
      have h2pow : 2 ^ S_mod.card ≤ M_S := by
        calc 2 ^ S_mod.card = ∏ _p ∈ S_mod, 2 := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ S_mod, p := Finset.prod_le_prod fun p hp => (hS_pr p hp).two_le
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
    exists_composite_base_collision_fiber_subexp hs_pos S_mod hS_ne hS_pr hq_fn_ge2 hq_fn_cop_MS
      (fun k hk => hq_fn_cop k0 k hk.symm) hp0_prime hp0_dvd hσ_fn he_fn_pos
      hB_pos hQ_ge16 hQ_lt_MS hNfib_pos hpigeon
  have hmain_U_lt : (4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub < H := by
    have hpos_tail : 0 ≤ ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ))) + 2) * L_ab / M_bud := by
      have hlogM_nn : 0 ≤ Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
      have hWub_nn : 0 ≤ W_ub := by linarith only [hWub_pos]
      positivity
    have hmax := le_max_right (4 * L_ab) ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub)
    linarith only [hH_big3, hmax, hpos_tail]
  have hMU_lt : 2 * M_fejer * U_cnt < e₀ := by
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    have hW_p : 0 < W_ub := by linarith only [hWub_pos]
    have h1 : (2 * (M_fejer : ℝ)) * (U_cnt : ℝ) * (2 * (k_tot : ℝ) * W_ub) < H := by
      have hnn : 0 ≤ (8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub := by positivity
      linarith only [hmain_U_lt, hnn]
    have h2 : (2 * (M_fejer : ℝ)) * (U_cnt : ℝ) < H / (2 * (k_tot : ℝ) * W_ub) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k_tot : ℝ) * W_ub)).mpr h1
    have h3 : ((2 * M_fejer * U_cnt : ℕ) : ℝ) < (e₀ : ℝ) := by
      push_cast; exact lt_of_lt_of_le h2 he0_big
    exact_mod_cast h3
  have hξ_max_le_δhalf : (U_cnt : ℝ) / (e₀ : ℝ) ≤ δ / 2 := by
    have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
    have hW_p : 0 < W_ub := by linarith only [hWub_pos]
    have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
    have h1 : (4 / δ) * (U_cnt : ℝ) * (2 * (k_tot : ℝ) * W_ub) < H := by
      have hnn : 0 ≤ (4 * (M_fejer : ℝ) + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub := by positivity
      have hrew : (4 / δ) * (U_cnt : ℝ) * (2 * (k_tot : ℝ) * W_ub) =
          (8 / δ) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub := by ring
      linarith only [hmain_U_lt, hnn, hrew]
    have h2 : (4 / δ) * (U_cnt : ℝ) < (e₀ : ℝ) :=
      lt_of_lt_of_le ((lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k_tot : ℝ) * W_ub)).mpr h1) he0_big
    rw [div_le_iff₀ he0_rpos]
    have h3 := mul_lt_mul_of_pos_left h2 hδ_pos
    have hsimp : δ * ((4 / δ) * (U_cnt : ℝ)) = 4 * (U_cnt : ℝ) := by field_simp [hδ_pos.ne']
    have hU_nn : (0 : ℝ) ≤ (U_cnt : ℝ) := Nat.cast_nonneg U_cnt
    linarith only [h3, hsimp, hU_nn]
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
      _ ≤ (A_fejer * (3 * (A_fejer * W_fejer))) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2logH_le (by linarith only [hA_ge1])) hX_rpos.le
      _ = (3 * A_fejer ^ 2 * W_fejer) * (X : ℝ) := by ring
      _ < (N_fib : ℝ) * (X : ℝ) := mul_lt_mul_of_pos_right hN_gt hX_rpos
      _ ≤ (H_fib.card : ℝ) * (X : ℝ) := mul_le_mul_of_nonneg_right hH_ge_N hX_rpos.le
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
  have hS_ndvd_y : ∀ p ∈ S_mod, ¬ p ∣ y := fun p hpS hd =>
    (hS_pr p hpS).not_dvd_one (hcop_yz ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors (hS_sub hpS)))
  have hα_val_eq :
      (s_α : ℚ) * (a₀ : ℚ) / (b₀ : ℚ) * (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
      (s_α : ℚ) * ((x : ℚ) / (y : ℚ)) := by
    have hprod_split : (∏ k : Fin s, (q_fn k : ℚ) ^ (σ_fn k * (e_fn k : ℤ))) =
        ((∏ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (q_fn k) ^ (e_fn k) : ℕ) : ℚ) /
        ((∏ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (q_fn k) ^ (e_fn k) : ℕ) : ℚ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin s => σ_fn k = 1)]
      have hcompl : Finset.univ.filter (fun k : Fin s => ¬ σ_fn k = 1) =
          Finset.univ.filter (fun k : Fin s => σ_fn k = -1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hσ_fn k with h | h <;> rw [h] <;> simp
      rw [hcompl, div_eq_mul_inv]
      congr 1
      · rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun k hk => ?_
        have h1 : σ_fn k = 1 := (Finset.mem_filter.mp hk).2
        rw [h1, one_mul, zpow_natCast, Nat.cast_pow]
      · rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have h1 : σ_fn k = -1 := (Finset.mem_filter.mp hk).2
        rw [h1, neg_one_mul, _root_.zpow_neg, zpow_natCast, Nat.cast_pow]
    rw [hprod_split]
    have hx_q : (x : ℚ) = (a₀ : ℚ) * ((∏ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (q_fn k) ^ (e_fn k) : ℕ) : ℚ) := by
      exact_mod_cast hx_fact_fn
    have hy_q : (y : ℚ) = (b₀ : ℚ) * ((∏ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (q_fn k) ^ (e_fn k) : ℕ) : ℚ) := by
      exact_mod_cast hy_fact_fn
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
  have hq_ndvd_S : ∀ k, ∀ p ∈ S_mod, ¬ p ∣ q_fn k := fun k p hpS hd =>
    (hS_pr p hpS).not_dvd_one ((hq_fn_cop_MS k) ▸ Nat.dvd_gcd hd (Finset.dvd_prod_of_mem id hpS))
  -- Feed into `composite_base_sheared_r_dim_contradiction_given_tuple` and close the balance sheet!
  refine composite_base_sheared_r_dim_contradiction_given_tuple S_mod hS_ne hS_pr hr_ge1 hs_pos
    hq_fn_ge2 hq_ndvd_S hσ_fn he_fn_pos ha0_pos hb0_pos hS_a0 hS_b0 hs_α hm_pos hD1_pos hL_ge2 hB_pos hQ_ge2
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
        have hlogx : Real.log (x : ℝ) = Real.log (a₀ : ℝ) + ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ) := by
          conv_lhs => rw [hx_fact_fn]
          push_cast
          rw [Real.log_mul (by exact_mod_cast (by omega : a₀ ≠ 0))
                (Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast hq_fn_pos k) _).ne',
              Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast hq_fn_pos k) _).ne')]
          congr 1; refine Finset.sum_congr rfl fun k _ => Real.log_pow _ _
        have ha0_nn : 0 ≤ Real.log (a₀ : ℝ) := Real.log_nonneg (by exact_mod_cast ha0_pos)
        linarith only [hlogx, ha0_nn]
      exact le_trans hle_x hx_le_H
    · have hle_y : (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ Real.log (y : ℝ) := by
        have hlogy : Real.log (y : ℝ) = Real.log (b₀ : ℝ) + ∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ) := by
          conv_lhs => rw [hy_fact_fn]
          push_cast
          rw [Real.log_mul (by exact_mod_cast (by omega : b₀ ≠ 0))
                (Finset.prod_pos fun k _ => pow_pos (by exact_mod_cast hq_fn_pos k) _).ne',
              Real.log_prod (fun k _ => (pow_pos (by exact_mod_cast hq_fn_pos k) _).ne')]
          congr 1; refine Finset.sum_congr rfl fun k _ => Real.log_pow _ _
        have hb0_nn : 0 ≤ Real.log (b₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hb0_pos)
        linarith only [hlogy, hb0_nn]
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
      _ ≤ (2 * C_NK * ((r : ℝ) + 2) + 2) * max (Real.log (R : ℝ)) W_ub :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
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
    have hL_div_e0 : (L : ℝ) / (e₀ : ℝ) ≤ 8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ)) := by
      have he0_rpos : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast he0_pos
      have hkt_p : (0 : ℝ) < (k_tot : ℝ) := by exact_mod_cast hk_tot
      have hW_p : 0 < W_ub := by linarith only [hWub_pos]
      have hlogM_p : 0 < Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
      rw [div_le_iff₀ he0_rpos]
      have h1 : (L : ℝ) ≤ (4 / (ε * Real.log (M_top : ℝ))) * H := by
        have hγ1 : 4 * γ / (ε * Real.log (M_top : ℝ)) ≤ 4 / (ε * Real.log (M_top : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith only [hγ_le1]) (by positivity)
        exact le_trans hL_le_H (mul_le_mul_of_nonneg_right hγ1 hH_pos.le)
      have h2 := mul_le_mul_of_nonneg_left he0_big
        (show (0 : ℝ) ≤ 8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ)) by positivity)
      have hsimp : (8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ))) *
          (H / (2 * (k_tot : ℝ) * W_ub)) = (4 / (ε * Real.log (M_top : ℝ))) * H := by
        field_simp [hkt_p.ne', hW_p.ne', hε_pos.ne', hlogM_p.ne']; ring
      linarith only [h1, h2, hsimp]
    have hcoeff_le : ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + (1 + δ) ≤
        (U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ))) + 2 := by
      have h1 : ((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) = (U_cnt : ℝ) * ((L : ℝ) / (e₀ : ℝ)) := by ring
      have h2 := mul_le_mul_of_nonneg_left hL_div_e0 (Nat.cast_nonneg (α := ℝ) U_cnt)
      linarith only [h1, h2, hδ_lt1]
    have htail_lt : ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ))) + 2) * L_ab / M_bud < H := by
      have hmax_nn : 0 ≤ max (4 * L_ab)
          ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub) :=
        le_trans (by positivity) (le_max_left _ _)
      linarith only [hH_big3, hmax_nn]
    have htail_mul := (div_lt_iff₀ hMbud_pos).mp htail_lt
    calc (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + 1) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) + δ * Real.log ((a₀ : ℝ) * (b₀ : ℝ))
        = (((U_cnt : ℝ) / (e₀ : ℝ)) * (L : ℝ) + (1 + δ)) * Real.log ((a₀ : ℝ) * (b₀ : ℝ)) := by ring
      _ ≤ ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ))) + 2) * L_ab :=
          mul_le_mul hcoeff_le hlog_a0b0 hlog_a0b0_nn (by
            have hW_nn : 0 ≤ W_ub := by linarith only [hWub_pos]
            have hlogM_nn : 0 ≤ Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
            positivity)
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
    have hWall_nn : 0 ≤ ∑ k : Fin s, Real.log (q_fn k : ℝ) :=
      Finset.sum_nonneg fun k _ => Real.log_nonneg (by have := hq_fn_ge2 k; exact_mod_cast (by omega : 1 ≤ q_fn k))
    have hB_big : 1600 * W_ub / (ε ^ 2 * Real.log (M_top : ℝ)) ≤ (B_const : ℝ) := by
      dsimp only [B_const]; push_cast
      have := Nat.le_ceil (1600 * W_ub / (ε ^ 2 * Real.log (M_top : ℝ)))
      linarith only [this]
    have hterm1 : (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ)) ≤ M_bud * H := by
      have hB_rpos : (0 : ℝ) < (B_const : ℝ) := by exact_mod_cast hB_pos
      have hlogM_p : 0 < Real.log (M_top : ℝ) := by linarith only [hlogMtop_pos]
      have hW_p : 0 < W_ub := by linarith only [hWub_pos]
      calc (2 * (L : ℝ) / (B_const : ℝ)) * (∑ k : Fin s, Real.log (q_fn k : ℝ))
          ≤ (2 * ((4 * γ / (ε * Real.log (M_top : ℝ))) * H) / (B_const : ℝ)) * W_ub :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le_H (by norm_num)) hB_rpos.le)
              hWall_fn hWall_nn (by positivity)
        _ = (8 * W_ub / (ε * Real.log (M_top : ℝ) * (B_const : ℝ))) * (γ * H) := by ring
        _ ≤ (ε / 200) * (γ * H) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (by positivity)]
            have h1 := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * Real.log (M_top : ℝ))).mp hB_big
            have hrew : (ε / 200) * (ε * Real.log (M_top : ℝ) * (B_const : ℝ)) =
                ((B_const : ℝ) * (ε ^ 2 * Real.log (M_top : ℝ))) / 200 := by ring
            linarith only [h1, hrew]
        _ = M_bud * H := by dsimp only [M_bud]; ring
    have hterm2 : W_ub ≤ M_bud * H := by
      have h1 : W_ub ≤ (2 * C_NK * ((r : ℝ) + 2) + 2) * W_ub := by
        have : 1 ≤ 2 * C_NK * ((r : ℝ) + 2) + 2 := by nlinarith only [hCNK_ge1, hr_rpos]
        nlinarith only [this, hWub_pos]
      have h2 : (2 * C_NK * ((r : ℝ) + 2) + 2) * W_ub ≤ (2 * C_NK * ((r : ℝ) + 2) + 2) * max (Real.log (R : ℝ)) W_ub :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      exact le_trans (le_trans h1 h2) hH_big1
    linarith only [hterm1, hterm2, hWall_fn]
  have hδW_le : δ * max (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = 1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ))
      (∑ k ∈ Finset.univ.filter (fun k : Fin s => σ_fn k = -1), (e_fn k : ℝ) * Real.log (q_fn k : ℝ)) ≤ δ * H :=
    mul_le_mul_of_nonneg_left hmaxW_le hδ_pos.le
  nlinarith only [hδW_le, hmargin, herr1, herr2, herr3, herr4, herr5, hMbud_pos, hH_pos]

/-! ### `D = 1` 다중-광선 합성 기저 추출 (`exists_multiCone_composite_base_factorization`) -/

/-- 보조정리: 서로소인 두 자연수 `x, y ≥ 1`에 대해 `coneSmallPart S x * coneSmallPart S y = coneSmallPart S (x * y)`. -/
private lemma coneSmallPart_mul_of_coprime_m126 (S : Finset ℕ) {x y : ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : x.Coprime y) :
    coneSmallPart S x * coneSmallPart S y = coneSmallPart S (x * y) := by
  unfold coneSmallPart
  have hdisj : Disjoint (x.primeFactors.filter (· ∈ S)) (y.primeFactors.filter (· ∈ S)) :=
    (primeFactors_disjoint_of_coprime hcop).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hunion : (x * y).primeFactors.filter (· ∈ S) =
      (x.primeFactors.filter (· ∈ S)) ∪ (y.primeFactors.filter (· ∈ S)) := by
    rw [hcop.primeFactors_mul, Finset.filter_union]
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpx := (Finset.mem_filter.mp hp).1
    have hpr := Nat.prime_of_mem_primeFactors hpx
    have hny : ¬ p ∣ y := fun hd => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpx) hd)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hny, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpy := (Finset.mem_filter.mp hp).1
    have hpr := Nat.prime_of_mem_primeFactors hpy
    have hnx : ¬ p ∣ x := fun hd => hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hpy))
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnx, zero_add]

/-- 보조정리 (`D = 1`): 임의의 `m ≥ 1`에 대해 `m`이 `coneSmallPart` × 광선 거듭제곱 × 잔여 소인수 거듭제곱으로 정확히 분해된다! -/
private lemma multiCone_exact_decomp_D1 (S_sm : Finset ℕ) (N : ℕ) {K : ℕ} (e : Fin K → ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    m = coneSmallPart S_sm m *
      (∏ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ multiConeRayBase S_sm 1 N e m i),
        (multiConeRayBase S_sm 1 N e m i) ^ (e i)) *
      (∏ p ∈ multiConeRemPrimes S_sm 1 N e m, p ^ m.factorization p) := by
  have h1 : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := (Nat.prod_factorization_pow_eq_self (by omega)).symm
  set P_sm := m.primeFactors.filter (· ∈ S_sm)
  set P_mc := multiConePrimes S_sm 1 N e m
  set P_rm := multiConeRemPrimes S_sm 1 N e m
  have hd_sm_mc : Disjoint P_sm P_mc := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hd_sm_rm : Disjoint P_sm P_rm := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hd_mc_rm : Disjoint P_mc P_rm := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hcov : m.primeFactors = (P_sm ∪ P_mc) ∪ P_rm := by
    ext p
    simp only [Finset.mem_union, P_sm, P_mc, P_rm, multiConePrimes, multiConeRemPrimes, Finset.mem_filter]
    by_cases hpf : p ∈ m.primeFactors
    · by_cases hsm : p ∈ S_sm
      · simp [hpf, hsm]
      · by_cases hmc : inMultiRatCone 1 N e m p <;> simp [hpf, hsm, hmc]
    · simp [hpf]
  have hprod_mc : ∏ p ∈ P_mc, p ^ m.factorization p =
      ∏ i ∈ Finset.univ.filter (fun i : Fin K => 2 ≤ multiConeRayBase S_sm 1 N e m i),
        (multiConeRayBase S_sm 1 N e m i) ^ (e i) := by
    dsimp only [P_mc]; rw [multiConePrimes_eq_biUnion]
    rw [Finset.prod_biUnion (fun i _ j _ hij => multiConeRay_disjoint hij)]
    have hpow_each : ∀ i : Fin K, ∏ p ∈ multiConeRay S_sm 1 N e m i, p ^ m.factorization p =
        (multiConeRayBase S_sm 1 N e m i) ^ (e i) := fun i => by
      have h := multiConeRayBase_pow_e (S_small := S_sm) (D := 1) (N := N) (e := e) (m := m) i
      rw [pow_one] at h; exact h.symm
    simp_rw [hpow_each]
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hlt2 : ¬ 2 ≤ multiConeRayBase S_sm 1 N e m i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hpos := multiConeRayBase_pos S_sm 1 N e m i
    have heq1 : multiConeRayBase S_sm 1 N e m i = 1 := by omega
    rw [heq1, one_pow]
  conv_lhs => rw [h1, hcov]
  rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd_sm_rm, hd_mc_rm⟩),
      Finset.prod_union hd_sm_mc, hprod_mc]
  rfl

/-- **정리 126.3b (`exists_multiCone_composite_base_factorization`)**:
`D = 1` 다중-광선 유리원뿔 분해로부터 쌍별 서로소 합성 기저 $q_k \ge 2$ ($k \in \mathrm{Fin}\,s$),
지수 $e_k \ge 1$, 부호 $\sigma_k \in \{\pm 1\}$을 직접 추출한다!
- 기저 개수 $s \le (\text{if } N = 0 \text{ then } 0 \text{ else } 2K) + |S_{\mathrm{rem}}(x y)|$,
- 전체 로그 합 $\sum_k \log q_k \le (N + 1) \log \operatorname{rad}(x y)$ (**$K$와 $z$에 완전 무관!**). -/
theorem exists_multiCone_composite_base_factorization
    {x y z N K : ℕ} (S_sm S_mod : Finset ℕ) (e : Fin K → ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop_xy : x.Coprime y)
    (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hS_sub : S_mod ⊆ z.primeFactors) :
    ∃ (s : ℕ) (q eb : Fin s → ℕ) (σ : Fin s → ℤ),
      s ≤ (if N = 0 then 0 else 2 * K) + (multiConeRemPrimes S_sm 1 N e (x * y)).card ∧
      (∀ k, 2 ≤ q k) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → (q k₁).Coprime (q k₂)) ∧
      (∀ k, (q k).Coprime (∏ p ∈ S_mod, p)) ∧
      (∀ k, σ k = 1 ∨ σ k = -1) ∧
      (∀ k, 1 ≤ eb k) ∧
      x = coneSmallPart S_sm x * ∏ k ∈ Finset.univ.filter (fun k : Fin s => σ k = 1), (q k) ^ (eb k) ∧
      y = coneSmallPart S_sm y * ∏ k ∈ Finset.univ.filter (fun k : Fin s => σ k = -1), (q k) ^ (eb k) ∧
      ∑ k : Fin s, Real.log (q k : ℝ) ≤ ((N : ℝ) + 1) * Real.log (rad (x * y) : ℝ) := by
  set Ix : Finset (Fin K) := Finset.univ.filter (fun i : Fin K => 2 ≤ multiConeRayBase S_sm 1 N e x i)
  set Iy : Finset (Fin K) := Finset.univ.filter (fun i : Fin K => 2 ≤ multiConeRayBase S_sm 1 N e y i)
  set Rx : Finset ℕ := multiConeRemPrimes S_sm 1 N e x
  set Ry : Finset ℕ := multiConeRemPrimes S_sm 1 N e y
  let T_idx := ({i // i ∈ Ix} ⊕ {j // j ∈ Iy}) ⊕ ({p // p ∈ Rx} ⊕ {p // p ∈ Ry})
  set s : ℕ := Fintype.card T_idx
  let eqv : Fin s ≃ T_idx := (Fintype.equivFin T_idx).symm
  let q_T : T_idx → ℕ := fun t => match t with
    | Sum.inl (Sum.inl i) => multiConeRayBase S_sm 1 N e x i.1
    | Sum.inl (Sum.inr j) => multiConeRayBase S_sm 1 N e y j.1
    | Sum.inr (Sum.inl p) => p.1
    | Sum.inr (Sum.inr p) => p.1
  let e_T : T_idx → ℕ := fun t => match t with
    | Sum.inl (Sum.inl i) => e i.1
    | Sum.inl (Sum.inr j) => e j.1
    | Sum.inr (Sum.inl p) => x.factorization p.1
    | Sum.inr (Sum.inr p) => y.factorization p.1
  let σ_T : T_idx → ℤ := fun t => match t with
    | Sum.inl (Sum.inl _) => 1
    | Sum.inl (Sum.inr _) => -1
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr _) => -1
  let q : Fin s → ℕ := fun k => q_T (eqv k)
  let eb : Fin s → ℕ := fun k => e_T (eqv k)
  let σ : Fin s → ℤ := fun k => σ_T (eqv k)
  have hS_pr : ∀ p ∈ S_mod, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
  -- Helper: when `N = 0`, `Ix` and `Iy` are empty!
  have hN0_empty : N = 0 → Ix = ∅ ∧ Iy = ∅ := fun hN0 => by
    subst hN0
    have hray0 : ∀ (m : ℕ) (i : Fin K), multiConeRay S_sm 1 0 e m i = ∅ := fun m i => by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      rcases multiConeRay_inRatCone hp with ⟨_, j, hj1, hj0, _⟩; omega
    constructor <;> (rw [Finset.eq_empty_iff_forall_notMem]; intro i hi)
    · have h2 := (Finset.mem_filter.mp hi).2
      have h1 : multiConeRayBase S_sm 1 0 e x i = 1 := by unfold multiConeRayBase; rw [hray0 x i, Finset.prod_empty]
      omega
    · have h2 := (Finset.mem_filter.mp hi).2
      have h1 : multiConeRayBase S_sm 1 0 e y i = 1 := by unfold multiConeRayBase; rw [hray0 y i, Finset.prod_empty]
      omega
  have hdisj_RxRy : Disjoint Rx Ry :=
    (primeFactors_disjoint_of_coprime hcop_xy).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hRxRy_card : Rx.card + Ry.card = (multiConeRemPrimes S_sm 1 N e (x * y)).card := by
    rw [multiConeRemPrimes_mul_of_coprime hx hy hcop_xy, Finset.card_union_of_disjoint hdisj_RxRy]
  have hs_le : s ≤ (if N = 0 then 0 else 2 * K) + (multiConeRemPrimes S_sm 1 N e (x * y)).card := by
    have hs_eq : s = Ix.card + Iy.card + (Rx.card + Ry.card) := by
      dsimp only [s, T_idx]
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
          Fintype.card_coe, Fintype.card_coe]
    rw [hs_eq, hRxRy_card]
    split_ifs with hN0
    · obtain ⟨hIx0, hIy0⟩ := hN0_empty hN0; rw [hIx0, hIy0]; simp
    · have hIxK : Ix.card ≤ K := le_trans (Finset.card_filter_le _ _) (by simp)
      have hIyK : Iy.card ≤ K := le_trans (Finset.card_filter_le _ _) (by simp)
      omega
  have hq_T_ge2 : ∀ t : T_idx, 2 ≤ q_T t := fun t => by
    rcases t with (i | j) | (p | p)
    · exact (Finset.mem_filter.mp i.2).2
    · exact (Finset.mem_filter.mp j.2).2
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1).two_le
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1).two_le
  have hq_T_cop : ∀ t₁ t₂ : T_idx, t₁ ≠ t₂ → (q_T t₁).Coprime (q_T t₂) := by
    have hcop_rx_ry : ∀ i j : Fin K, (multiConeRayBase S_sm 1 N e x i).Coprime (multiConeRayBase S_sm 1 N e y j) := fun i j => by
      refine coprime_of_primeFactors_disjoint (multiConeRayBase_pos _ _ _ _ _ _) (multiConeRayBase_pos _ _ _ _ _ _) ?_
      rw [Finset.disjoint_left]; intro p h1 h2
      exact Finset.disjoint_left.mp (primeFactors_disjoint_of_coprime hcop_xy)
        (Finset.mem_filter.mp (multiConeRayBase_primeFactors_sub h1)).1
        (Finset.mem_filter.mp (multiConeRayBase_primeFactors_sub h2)).1
    have hcop_ray_rem_same : ∀ (m : ℕ) (i : Fin K) (p : ℕ), p ∈ multiConeRemPrimes S_sm 1 N e m →
        (multiConeRayBase S_sm 1 N e m i).Coprime p := fun m i p hp => by
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      refine (hpr.coprime_iff_not_dvd.mpr fun hd => ?_).symm
      have hpm := multiConeRayBase_primeFactors_sub (Nat.mem_primeFactors.mpr
        ⟨hpr, hd, by have := multiConeRayBase_pos S_sm 1 N e m i; omega⟩)
      exact (Finset.mem_filter.mp hp).2.2 ⟨i, multiConeRay_inRatCone hpm⟩
    have hcop_ray_rem_other : ∀ {u v : ℕ}, 1 ≤ v → u.Coprime v → ∀ (i : Fin K) (p : ℕ),
        p ∈ multiConeRemPrimes S_sm 1 N e v → (multiConeRayBase S_sm 1 N e u i).Coprime p := fun hv huv i p hp =>
      (multiConeRayBase_coprime_of_coprime hv huv i).coprime_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    intro t₁ t₂ hne
    rcases t₁ with (i₁ | j₁) | (p₁ | p₁) <;> rcases t₂ with (i₂ | j₂) | (p₂ | p₂)
    · exact multiConeRayBase_coprime_of_ne (fun h => hne (by congr 1; congr 1; exact Subtype.ext h))
    · exact hcop_rx_ry i₁.1 j₂.1
    · exact hcop_ray_rem_same x i₁.1 p₂.1 p₂.2
    · exact hcop_ray_rem_other hy hcop_xy i₁.1 p₂.1 p₂.2
    · exact (hcop_rx_ry i₂.1 j₁.1).symm
    · exact multiConeRayBase_coprime_of_ne (fun h => hne (by congr 1; congr 1; exact Subtype.ext h))
    · exact hcop_ray_rem_other hx hcop_xy.symm j₁.1 p₂.1 p₂.2
    · exact hcop_ray_rem_same y j₁.1 p₂.1 p₂.2
    · exact (hcop_ray_rem_same x i₂.1 p₁.1 p₁.2).symm
    · exact (hcop_ray_rem_other hx hcop_xy.symm j₂.1 p₁.1 p₁.2).symm
    · exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p₁.2).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p₂.2).1)).mpr (fun h => hne (by congr 1; congr 1; exact Subtype.ext h))
    · have hp_ne : p₁.1 ≠ p₂.1 := fun h => Finset.disjoint_left.mp hdisj_RxRy p₁.2 (h ▸ p₂.2)
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p₁.2).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p₂.2).1)).mpr hp_ne
    · exact (hcop_ray_rem_other hy hcop_xy i₂.1 p₁.1 p₁.2).symm
    · exact (hcop_ray_rem_same y j₂.1 p₁.1 p₁.2).symm
    · have hp_ne : p₁.1 ≠ p₂.1 := fun h => Finset.disjoint_right.mp hdisj_RxRy p₁.2 (h ▸ p₂.2)
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p₁.2).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p₂.2).1)).mpr hp_ne
    · exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p₁.2).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p₂.2).1)).mpr (fun h => hne (by congr 1; congr 1; exact Subtype.ext h))
  have hq_T_cop_MS : ∀ t : T_idx, (q_T t).Coprime (∏ p ∈ S_mod, p) := fun t => by
    refine Nat.Coprime.prod_right fun p hpS => ?_
    have hpr := hS_pr p hpS
    have hpz : p ∣ z := Nat.dvd_of_mem_primeFactors (hS_sub hpS)
    refine (hpr.coprime_iff_not_dvd.mpr fun hd => ?_).symm
    rcases t with (i | j) | (q' | q')
    · have hpm := multiConeRayBase_primeFactors_sub (Nat.mem_primeFactors.mpr
        ⟨hpr, hd, by have := multiConeRayBase_pos S_sm 1 N e x i.1; omega⟩)
      exact hpr.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpm).1) hpz)
    · have hpm := multiConeRayBase_primeFactors_sub (Nat.mem_primeFactors.mpr
        ⟨hpr, hd, by have := multiConeRayBase_pos S_sm 1 N e y j.1; omega⟩)
      exact hpr.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpm).1) hpz)
    · have hqpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp q'.2).1
      have hpeq := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hd
      exact hpr.not_dvd_one (hcop_xz ▸ Nat.dvd_gcd (hpeq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp q'.2).1) hpz)
    · have hqpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp q'.2).1
      have hpeq := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hd
      exact hpr.not_dvd_one (hcop_yz ▸ Nat.dvd_gcd (hpeq ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp q'.2).1) hpz)
  have he_T_pos : ∀ t : T_idx, 1 ≤ e_T t := fun t => by
    rcases t with (i | j) | (p | p)
    · have hge2 : 2 ≤ multiConeRayBase S_sm 1 N e x i.1 := (Finset.mem_filter.mp i.2).2
      have hne : (multiConeRay S_sm 1 N e x i.1).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have h1 : multiConeRayBase S_sm 1 N e x i.1 = 1 := by unfold multiConeRayBase; rw [he, Finset.prod_empty]
        omega
      obtain ⟨p, hp⟩ := hne
      exact (multiConeRay_inRatCone hp).1
    · have hge2 : 2 ≤ multiConeRayBase S_sm 1 N e y j.1 := (Finset.mem_filter.mp j.2).2
      have hne : (multiConeRay S_sm 1 N e y j.1).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        have h1 : multiConeRayBase S_sm 1 N e y j.1 = 1 := by unfold multiConeRayBase; rw [he, Finset.prod_empty]
        omega
      obtain ⟨p, hp⟩ := hne
      exact (multiConeRay_inRatCone hp).1
    · have hne : x.factorization p.1 ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization x ▸ (Finset.mem_filter.mp p.2).1)
      dsimp only [e_T]; omega
    · have hne : y.factorization p.1 ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization y ▸ (Finset.mem_filter.mp p.2).1)
      dsimp only [e_T]; omega
  have hσ_T : ∀ t : T_idx, σ_T t = 1 ∨ σ_T t = -1 := fun t => by rcases t with (_ | _) | (_ | _) <;> simp [σ_T]
  -- Exact factorizations of `x` and `y`:
  have hx_eq : x = coneSmallPart S_sm x * ∏ k ∈ Finset.univ.filter (fun k : Fin s => σ k = 1), (q k) ^ (eb k) := by
    have hdecomp := multiCone_exact_decomp_D1 S_sm N e hx
    rw [mul_assoc] at hdecomp
    conv_lhs => rw [hdecomp]
    congr 1
    have hprod_eq : ∏ k ∈ Finset.univ.filter (fun k : Fin s => σ k = 1), (q k) ^ (eb k) =
        ∏ t : T_idx, if σ_T t = 1 then (q_T t) ^ (e_T t) else 1 := by
      rw [Finset.prod_filter]
      exact Equiv.prod_comp eqv (fun t => if σ_T t = 1 then (q_T t) ^ (e_T t) else 1)
    rw [hprod_eq, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [σ_T, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, Finset.prod_const_one, mul_one, q_T, e_T]
    rw [Finset.prod_coe_sort Ix (fun i => (multiConeRayBase S_sm 1 N e x i) ^ (e i)),
        Finset.prod_coe_sort Rx (fun p => p ^ x.factorization p)]
  have hy_eq : y = coneSmallPart S_sm y * ∏ k ∈ Finset.univ.filter (fun k : Fin s => σ k = -1), (q k) ^ (eb k) := by
    have hdecomp := multiCone_exact_decomp_D1 S_sm N e hy
    rw [mul_assoc] at hdecomp
    conv_lhs => rw [hdecomp]
    congr 1
    have hprod_eq : ∏ k ∈ Finset.univ.filter (fun k : Fin s => σ k = -1), (q k) ^ (eb k) =
        ∏ t : T_idx, if σ_T t = -1 then (q_T t) ^ (e_T t) else 1 := by
      rw [Finset.prod_filter]
      exact Equiv.prod_comp eqv (fun t => if σ_T t = -1 then (q_T t) ^ (e_T t) else 1)
    rw [hprod_eq, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [σ_T, ↓reduceIte, show (1 : ℤ) ≠ -1 by decide, Finset.prod_const_one, one_mul, q_T, e_T]
    rw [Finset.prod_coe_sort Iy (fun j => (multiConeRayBase S_sm 1 N e y j) ^ (e j)),
        Finset.prod_coe_sort Ry (fun p => p ^ y.factorization p)]
  -- Crucial K-independent bound: `∑ k, log(q k) ≤ (N + 1) * log(rad(x * y))`!
  have hWall_le : ∑ k : Fin s, Real.log (q k : ℝ) ≤ ((N : ℝ) + 1) * Real.log (rad (x * y) : ℝ) := by
    have hsum_T : ∑ k : Fin s, Real.log (q k : ℝ) = ∑ t : T_idx, Real.log (q_T t : ℝ) :=
      Equiv.sum_comp eqv (fun t => Real.log (q_T t : ℝ))
    rw [hsum_T, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [q_T]
    rw [Finset.sum_coe_sort Ix (fun i => Real.log (multiConeRayBase S_sm 1 N e x i : ℝ)),
        Finset.sum_coe_sort Iy (fun j => Real.log (multiConeRayBase S_sm 1 N e y j : ℝ)),
        Finset.sum_coe_sort Rx (fun p => Real.log (p : ℝ)),
        Finset.sum_coe_sort Ry (fun p => Real.log (p : ℝ))]
    -- For any `m`, `∑ i ∈ I, log(U_i) ≤ N * ∑ p ∈ multiConePrimes m, log p`!
    have hray_sum_le : ∀ (m : ℕ) (I : Finset (Fin K)),
        ∑ i ∈ I, Real.log (multiConeRayBase S_sm 1 N e m i : ℝ) ≤
          (N : ℝ) * ∑ p ∈ multiConePrimes S_sm 1 N e m, Real.log (p : ℝ) := fun m I => by
      have hterm : ∀ i : Fin K, Real.log (multiConeRayBase S_sm 1 N e m i : ℝ) ≤
          (N : ℝ) * ∑ p ∈ multiConeRay S_sm 1 N e m i, Real.log (p : ℝ) := fun i => by
        unfold multiConeRayBase
        rw [Nat.cast_prod, Real.log_prod]
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Nat.cast_pow, Real.log_pow]
          rcases multiConeRay_inRatCone hp with ⟨he0, j, _, hjN, hmul⟩
          rw [hmul, Nat.mul_div_cancel j (by omega)]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjN)
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le))
        · intro p hp
          exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
      calc ∑ i ∈ I, Real.log (multiConeRayBase S_sm 1 N e m i : ℝ)
          ≤ ∑ i : Fin K, Real.log (multiConeRayBase S_sm 1 N e m i : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ =>
              Real.log_nonneg (by exact_mod_cast multiConeRayBase_pos S_sm 1 N e m i)
        _ ≤ ∑ i : Fin K, (N : ℝ) * ∑ p ∈ multiConeRay S_sm 1 N e m i, Real.log (p : ℝ) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (N : ℝ) * ∑ i : Fin K, ∑ p ∈ multiConeRay S_sm 1 N e m i, Real.log (p : ℝ) := by rw [← Finset.mul_sum]
        _ = (N : ℝ) * ∑ p ∈ multiConePrimes S_sm 1 N e m, Real.log (p : ℝ) := by
            congr 1; rw [multiConePrimes_eq_biUnion, Finset.sum_biUnion (fun i _ j _ hij => multiConeRay_disjoint hij)]
    have hlog_sub : ∀ (m : ℕ) (A : Finset ℕ), A ⊆ m.primeFactors →
        ∑ p ∈ A, Real.log (p : ℝ) ≤ ∑ p ∈ m.primeFactors, Real.log (p : ℝ) := fun m A hsub =>
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    have hmx_le : (∑ i ∈ Ix, Real.log (multiConeRayBase S_sm 1 N e x i : ℝ)) +
        (∑ p ∈ Rx, Real.log (p : ℝ)) ≤ ((N : ℝ) + 1) * ∑ p ∈ x.primeFactors, Real.log (p : ℝ) := by
      have h1 := hray_sum_le x Ix
      have h2 := mul_le_mul_of_nonneg_left (hlog_sub x (multiConePrimes S_sm 1 N e x) (Finset.filter_subset _ _)) (Nat.cast_nonneg N)
      have h3 := hlog_sub x Rx (Finset.filter_subset _ _)
      linarith only [h1, h2, h3]
    have hmy_le : (∑ j ∈ Iy, Real.log (multiConeRayBase S_sm 1 N e y j : ℝ)) +
        (∑ p ∈ Ry, Real.log (p : ℝ)) ≤ ((N : ℝ) + 1) * ∑ p ∈ y.primeFactors, Real.log (p : ℝ) := by
      have h1 := hray_sum_le y Iy
      have h2 := mul_le_mul_of_nonneg_left (hlog_sub y (multiConePrimes S_sm 1 N e y) (Finset.filter_subset _ _)) (Nat.cast_nonneg N)
      have h3 := hlog_sub y Ry (Finset.filter_subset _ _)
      linarith only [h1, h2, h3]
    have hrad_eq : Real.log (rad (x * y) : ℝ) =
        (∑ p ∈ x.primeFactors, Real.log (p : ℝ)) + (∑ p ∈ y.primeFactors, Real.log (p : ℝ)) := by
      unfold rad
      rw [hcop_xy.primeFactors_mul, Finset.prod_union (primeFactors_disjoint_of_coprime hcop_xy),
          Nat.cast_mul, Real.log_mul
            (by exact_mod_cast (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne')
            (by exact_mod_cast (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne'),
          Nat.cast_prod, Nat.cast_prod,
          Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
          Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    rw [hrad_eq]; linarith only [hmx_le, hmy_le]
  exact ⟨s, q, eb, σ, hs_le, fun k => hq_T_ge2 (eqv k),
    fun k₁ k₂ h => hq_T_cop (eqv k₁) (eqv k₂) (fun heq => h (eqv.injective heq)),
    fun k => hq_T_cop_MS (eqv k), fun k => hσ_T (eqv k), fun k => he_T_pos (eqv k),
    hx_eq, hy_eq, hWall_le⟩

/-- **정리 126.3 (`composite_base_multiCone_multiscale_sheared_kill`)**:
`D = 1` 다중-광선 유리원뿔 분해 + 합성 무제곱 법 $M_S$ 다중-스케일 전단 소멸 정리!
`W_ub = ((N : ℝ) + 1) * Real.log (rad (x * y) : ℝ)`와 `k_tot ≥ (if N = 0 then 0 else 2 * K) + |S_rem|`만으로
무조건 모순(`False`)을 도출한다 (`K`에 대한 `W_ub` 손실 0, `z`에 대한 `W_ub` 손실 0!). -/
theorem composite_base_multiCone_multiscale_sheared_kill
    {x y z N K k_tot M_top m : ℕ} {ε H L_ab W_ub : ℝ}
    (S_sm S_mod : Finset ℕ) (e : Fin K → ℕ)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (hLab_nn : 0 ≤ L_ab) (hlog_sm : Real.log (coneSmallPart S_sm (x * y) : ℝ) ≤ L_ab)
    (hWub_pos : (1 / 2 : ℝ) < W_ub)
    (hWub_ge : ((N : ℝ) + 1) * Real.log (rad (x * y) : ℝ) ≤ W_ub)
    (hktot_ge : (if N = 0 then 0 else 2 * K) + (multiConeRemPrimes S_sm 1 N e (x * y)).card ≤ k_tot)
    (hk_tot : 1 ≤ k_tot) (hM_top : 2 ≤ M_top)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hH_pos : 0 < H) (hH_le_R : H ≤ (rad (x * y * z) : ℝ))
    (hx_le_H : Real.log (x : ℝ) ≤ H) (hy_le_H : Real.log (y : ℝ) ≤ H)
    (hxy_sum : (3 / 4 : ℝ) * H ≤ Real.log (x : ℝ) + Real.log (y : ℝ))
    (hS_ne : S_mod.Nonempty) (hS_sub : S_mod ⊆ z.primeFactors)
    (hm_pos : 1 ≤ m) (hm_le_val : ∀ p ∈ S_mod, m ≤ z.factorization p)
    (hMS_le_top : (∏ p ∈ S_mod, p) ≤ M_top)
    (hMS_big : (M_top : ℝ) ^ (ε / 2) < ((∏ p ∈ S_mod, p : ℕ) : ℝ))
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
      (2 * C_NK * ((r : ℝ) + 2) + 2) * max (Real.log (R : ℝ)) W_ub ≤ M_bud * H)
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
      let B_const : ℕ := ⌈1600 * W_ub / (ε ^ 2 * Real.log (M_top : ℝ))⌉₊ + 2
      let A_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
      let W_fejer : ℝ := 20 + 2 * ε * Real.log (M_top : ℝ) + (k_tot : ℝ) * Real.log (B_const : ℝ)
      let N_fib : ℕ := ⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ + 100
      let U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot⌉₊ + 2
      max (4 * L_ab)
          ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub) +
        ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ))) + 2) * L_ab / M_bud < H) :
    False := by
  obtain ⟨s, q, eb, σ, hs_le, hq_ge2, hq_cop, hq_cop_MS, hσ, heb_pos, hx_fact, hy_fact, hWall⟩ :=
    exists_multiCone_composite_base_factorization S_sm S_mod e hx hy hcop_xy hcop_xz hcop_yz hS_sub
  have ha0_pos : 1 ≤ coneSmallPart S_sm x := coneSmallPart_pos S_sm x
  have hb0_pos : 1 ≤ coneSmallPart S_sm y := coneSmallPart_pos S_sm y
  have hS_a0 : ∀ p ∈ S_mod, ¬ p ∣ coneSmallPart S_sm x := fun p hpS hd =>
    (Nat.prime_of_mem_primeFactors (hS_sub hpS)).not_dvd_one
      (hcop_xz ▸ Nat.dvd_gcd (dvd_trans hd (coneSmallPart_dvd hx)) (Nat.dvd_of_mem_primeFactors (hS_sub hpS)))
  have hS_b0 : ∀ p ∈ S_mod, ¬ p ∣ coneSmallPart S_sm y := fun p hpS hd =>
    (Nat.prime_of_mem_primeFactors (hS_sub hpS)).not_dvd_one
      (hcop_yz ▸ Nat.dvd_gcd (dvd_trans hd (coneSmallPart_dvd hy)) (Nat.dvd_of_mem_primeFactors (hS_sub hpS)))
  have hlog_a0b0 : Real.log ((coneSmallPart S_sm x : ℝ) * (coneSmallPart S_sm y : ℝ)) ≤ L_ab := by
    rw [← Nat.cast_mul, coneSmallPart_mul_of_coprime_m126 S_sm hx hy hcop_xy]
    exact hlog_sm
  exact composite_base_general_multiscale_sheared_kill S_mod hx hy hz hcop_xy hcop_xz hcop_yz hrel
    ha0_pos hb0_pos hS_a0 hS_b0 hLab_nn hlog_a0b0 hWub_pos (le_trans hWall hWub_ge)
    (le_trans hs_le hktot_ge) hk_tot hM_top hq_ge2 hq_cop hq_cop_MS hσ heb_pos hx_fact hy_fact
    hε_pos hε_le hH_pos hH_le_R hx_le_H hy_le_H hxy_sum hS_ne hS_sub hm_pos hm_le_val
    hMS_le_top hMS_big hγ_pos hγ_le1 hM_eps2 hC_NK_logM hH_big1 hH_big2 hH_big3

end CompositeBaseMultiConeKill

/-! ## Section 3: 합성 전단 + 다중-광선 유리원뿔 + 잔여 부치 엔트로피 무제한 제3항 주정리 -/

section CompositeShearedMultiConeValEntropyTheorems

private lemma log_three_ge_one_m126 : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.exp 1 ≤ (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have h1 := Real.log_le_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_ge_half_m126 : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private lemma log_two_le_one_m126 : Real.log 2 ≤ 1 := by
  linarith only [Real.log_two_lt_d9]

private lemma log_add_two_nonneg_m126 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (x + 2) :=
  Real.log_nonneg (by linarith only [hx])

private lemma log_four_le_two_m126 : Real.log (4 : ℝ) ≤ 2 := by
  have h4e : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith only [h1, h2]
  have h := Real.log_le_log (by norm_num) h4e
  rwa [Real.log_exp] at h

private lemma log_three_le_two_m126 : Real.log (3 : ℝ) ≤ 2 :=
  le_trans (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 4)) log_four_le_two_m126

private lemma log_eight_le_three_m126 : Real.log (8 : ℝ) ≤ 3 := by
  have h8e : (8 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h2 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have he1 : 2 ≤ Real.exp 1 := by linarith only [h1]
    have hsq : 4 ≤ Real.exp 1 * Real.exp 1 := by nlinarith only [he1]
    nlinarith only [he1, hsq, h2]
  have h := Real.log_le_log (by norm_num) h8e
  rwa [Real.log_exp] at h

private lemma ten_le_exp_three_m126 : (10 : ℝ) ≤ Real.exp 3 := by
  have he25 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : ((5 / 2 : ℝ)) ^ (3 : ℕ) ≤ (Real.exp 1) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) he25.le 3
  rw [← Real.exp_natCast_mul] at h3; norm_num at h3; linarith only [h3]

private lemma ten_pow_le_exp_three_mul_m126 (n : ℕ) :
    (10 : ℝ) ^ n ≤ Real.exp (3 * (n : ℝ)) := by
  have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) ten_le_exp_three_m126 n
  rw [← Real.exp_natCast_mul] at h1
  simpa only [mul_comm (n : ℝ) (3 : ℝ)] using h1

private lemma cube_div_six_le_exp_m126 {x : ℝ} (hx : 0 ≤ x) : x ^ (3 : ℕ) / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h
  have hx2 : 0 ≤ x ^ (2 : ℕ) / 2 := by positivity
  linarith only [h, hx, hx2]

private lemma one_add_cube_le_six_exp_m126 {G : ℝ} (hG : 0 ≤ G) :
    (1 + G) ^ (3 : ℕ) ≤ 6 * Real.exp G := by
  have hsum := Real.sum_le_exp_of_nonneg hG 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
    pow_zero, pow_one, div_one, zero_add] at hsum
  have hG2 : 0 ≤ G ^ (2 : ℕ) := sq_nonneg G
  nlinarith only [hsum, hG, hG2,
    show (1 + G) ^ (3 : ℕ) = 1 + 3 * G + 3 * G ^ (2 : ℕ) + G ^ (3 : ℕ) by ring,
    show G ^ (3 : ℕ) = G ^ 3 by ring]

private lemma log2R_gt_one_m126 (x : ℝ) : 1 < log2R x := by
  unfold log2R
  have h3 : Real.exp 1 < max 3 (Real.log x) :=
    lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this

private lemma log3R_gt_one_m126 (x : ℝ) : 1 < log3R x := by
  unfold log3R
  have h3 : Real.exp 1 < max 3 (log2R x) :=
    lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 3) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this

private lemma log2R_mono_m126 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2R x ≤ log2R y := by
  unfold log2R
  exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
    (max_le_max_left 3 (Real.log_le_log hx hxy))

private lemma log3R_mono_m126 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log3R x ≤ log3R y := by
  unfold log3R
  exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
    (max_le_max_left 3 (log2R_mono_m126 hx hxy))

private lemma log_cube_le_64_rpow_m126 {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ (3 : ℕ) ≤ 64 * x ^ ((3 : ℝ) / 4) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
    have hsub : Real.log (x ^ ((1 : ℝ) / 4)) ≤ x ^ ((1 : ℝ) / 4) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
    rw [Real.log_rpow hx_pos] at hsub; linarith only [hsub]
  have h3 := pow_le_pow_left₀ hlog_nn h1 3
  rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hx_pos.le] at h3
  norm_num at h3 ⊢; exact h3

private lemma log_le_three_rpow_third_m126 {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 3 * t ^ ((1 : ℝ) / 3) := by
  have ht_pos : 0 < t := by linarith only [ht]
  have h1 : Real.log (t ^ ((1 : ℝ) / 3)) ≤ t ^ ((1 : ℝ) / 3) := by
    linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos ((1 : ℝ) / 3))]
  rw [Real.log_rpow ht_pos] at h1
  linarith only [h1]

private lemma exists_const_B200_m126 :
    ∃ B : ℝ, B = (2 : ℝ) ^ (200 : ℕ) ∧ 1 ≤ B ∧ B ≤ (10 : ℝ) ^ (80 : ℕ) ∧ Real.log B ≤ 200 := by
  refine ⟨(2 : ℝ) ^ (200 : ℕ), rfl, ?_, ?_, ?_⟩
  · have h : (2 : ℝ) ^ (200 : ℕ) = ((2 : ℝ) ^ (20 : ℕ)) ^ (10 : ℕ) := by rw [← pow_mul]
    rw [h]; exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  · have h1 : (2 : ℝ) ^ (200 : ℕ) = ((2 : ℝ) ^ (10 : ℕ)) ^ (20 : ℕ) := by rw [← pow_mul]
    have h2 : (10 : ℝ) ^ (80 : ℕ) = ((10 : ℝ) ^ (4 : ℕ)) ^ (20 : ℕ) := by rw [← pow_mul]
    rw [h1, h2]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 20
  · rw [Real.log_pow]; push_cast; linarith only [log_two_le_one_m126]

private lemma exists_const_C0_m126 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ (10 : ℝ) ^ (180 : ℕ) ≤ C₀ ∧ Real.log C₀ ≤ 540 := by
  refine ⟨(10 : ℝ) ^ (180 : ℕ), by positivity, le_rfl, ?_⟩
  have h1 := ten_pow_le_exp_three_mul_m126 180
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_exp] at h2
  push_cast at h2; linarith only [h2]

private lemma B_const_pow_le_multiConeWeight_m126 {K N R_xy B : ℕ}
    (hN : 1 ≤ N)
    (hB : (B : ℝ) ≤ 1603 * ((N : ℝ) + 1) * Real.log ((R_xy : ℝ) + 2)) :
    (B : ℝ) ^ (2 * K + 1) ≤ multiConeWeight K N R_xy := by
  unfold multiConeWeight
  have hL_nn : 0 ≤ Real.log ((R_xy : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg R_xy)
  have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * N)
  have hB_le : (B : ℝ) ≤ 3206 * ((N : ℝ) * Real.log ((R_xy : ℝ) + 2) + 2) := by
    have h1 : 1603 * ((N : ℝ) + 1) * Real.log ((R_xy : ℝ) + 2) ≤
        3206 * ((N : ℝ) * Real.log ((R_xy : ℝ) + 2)) := by
      have hm := mul_le_mul_of_nonneg_right hN1 hL_nn
      nlinarith only [hm]
    linarith only [hB, h1]
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le (2 * K + 1)
  rw [mul_pow] at hpow
  have h3206 : (3206 : ℝ) ^ (2 * K + 1) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K + 60) := by
    have h1 : (3206 : ℝ) ^ (2 * K + 1) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (2 * K + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * K + 1)
    exact le_trans h1 (pow_le_pow_right₀ (by norm_num) (by omega))
  have hlogK_ge1 : (1 : ℝ) ≤ (Real.log (4 * (K : ℝ) + 6)) ^ (16 * K + 16) :=
    one_le_pow₀ (le_trans log_three_ge_one_m126
      (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) K])))
  have hpre : (3206 : ℝ) ^ (2 * K + 1) ≤
      ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K + 60) * (Real.log (4 * (K : ℝ) + 6)) ^ (16 * K + 16) :=
    le_trans h3206 (le_mul_of_one_le_right (by positivity) hlogK_ge1)
  exact le_trans hpow (mul_le_mul_of_nonneg_right hpre (pow_nonneg (by positivity) _))

attribute [local irreducible] multiConeWeight

private lemma universal_log_cube_bootstrap_m126 {H A C₁ C₂ : ℝ}
    (hA : 1 ≤ A) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hbd : H ≤ A * (Real.log (C₁ * H + 2) + C₂) ^ (3 : ℕ)) :
    H ≤ (2 : ℝ) ^ (20 : ℕ) * A * (Real.log (C₁ * A + 2) + C₂) ^ (3 : ℕ) := by
  set U : ℝ := Real.log (C₁ * A + 2) + C₂
  have hCA_ge1 : 1 ≤ C₁ * A := by nlinarith only [hA, hC₁]
  have hlogCA_ge1 : 1 ≤ Real.log (C₁ * A + 2) :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by linarith only [hCA_ge1]))
  have hU_ge2 : 2 ≤ U := by dsimp only [U]; linarith only [hlogCA_ge1, hC₂]
  have hU_pos : 0 < U := by linarith only [hU_ge2]
  set H₀ : ℝ := (2 : ℝ) ^ (20 : ℕ) * A * U ^ (3 : ℕ)
  have hH₀_pos : 0 < H₀ := by positivity
  by_contra hgt
  push Not at hgt
  set t : ℝ := H / H₀
  have ht_gt1 : 1 < t := (one_lt_div hH₀_pos).mpr hgt
  have ht_pos : 0 < t := by linarith only [ht_gt1]
  have hH_eq : H = t * H₀ := by dsimp only [t]; field_simp [hH₀_pos.ne']
  have harg_le : C₁ * H + 2 ≤ t * ((2 : ℝ) ^ (21 : ℕ) * (C₁ * A + 2) * U ^ (3 : ℕ)) := by
    rw [hH_eq]
    have hU3_ge8 : 8 ≤ U ^ (3 : ℕ) := by
      have : (2 : ℝ) ^ (3 : ℕ) ≤ U ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hU_ge2 3
      norm_num at this; exact this
    have h2 : 2 ≤ t * ((2 : ℝ) ^ (20 : ℕ) * (C₁ * A + 2) * U ^ (3 : ℕ)) := by
      have hsub : (2 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) * (C₁ * A + 2) * U ^ (3 : ℕ) := by
        have h220 : (2 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
        nlinarith only [h220, hCA_ge1, hU3_ge8]
      nlinarith only [ht_gt1, hsub]
    have hmain : C₁ * (t * H₀) = t * ((2 : ℝ) ^ (20 : ℕ) * (C₁ * A) * U ^ (3 : ℕ)) := by dsimp only [H₀]; ring
    have h21 : (2 : ℝ) ^ (21 : ℕ) = 2 * (2 : ℝ) ^ (20 : ℕ) := by norm_num
    rw [hmain, h21]
    have hnonneg : 0 ≤ t * ((2 : ℝ) ^ (20 : ℕ) * U ^ (3 : ℕ)) := by positivity
    nlinarith only [h2, hnonneg]
  have hlog_le : Real.log (C₁ * H + 2) + C₂ ≤ (Real.log t + 15) * U := by
    have hpos1 : 0 < C₁ * H + 2 := by
      have : 0 < C₁ * H := mul_pos (by linarith only [hC₁]) (lt_trans hH₀_pos hgt)
      linarith only [this]
    have h1 := Real.log_le_log hpos1 harg_le
    rw [Real.log_mul ht_pos.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have hlogU : Real.log U ≤ U := by linarith only [Real.log_le_sub_one_of_pos hU_pos]
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht_gt1.le
    have hsum : Real.log (C₁ * H + 2) + C₂ ≤ Real.log t + 21 + 4 * U := by
      dsimp only [U] at hlogU ⊢
      linarith only [h1, hlogU, log_two_le_one_m126]
    nlinarith only [hsum, hU_ge2, hlogt_nn]
  have ht13_ge1 : 1 ≤ t ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht_gt1.le (by norm_num)
  have hbase_le : Real.log t + 15 ≤ 18 * t ^ ((1 : ℝ) / 3) := by
    have h := log_le_three_rpow_third_m126 ht_gt1.le
    linarith only [h, ht13_ge1]
  have hlog_nn : 0 ≤ Real.log (C₁ * H + 2) + C₂ := by
    have hpos1 : 1 ≤ C₁ * H + 2 := by
      have : 0 < C₁ * H := mul_pos (by linarith only [hC₁]) (lt_trans hH₀_pos hgt)
      linarith only [this]
    have := Real.log_nonneg hpos1; linarith only [this, hC₂]
  have hcube : (Real.log (C₁ * H + 2) + C₂) ^ (3 : ℕ) ≤ 18 ^ (3 : ℕ) * t * U ^ (3 : ℕ) := by
    have h1 : Real.log (C₁ * H + 2) + C₂ ≤ (18 * t ^ ((1 : ℝ) / 3)) * U :=
      le_trans hlog_le (mul_le_mul_of_nonneg_right hbase_le hU_pos.le)
    have h2 := pow_le_pow_left₀ hlog_nn h1 3
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul ht_pos.le] at h2
    norm_num at h2; linarith only [h2]
  have hcontra : H ≤ 18 ^ (3 : ℕ) * (t * A * U ^ (3 : ℕ)) := by
    have h1 := le_trans hbd (mul_le_mul_of_nonneg_left hcube (by linarith only [hA]))
    have hre : A * (18 ^ (3 : ℕ) * t * U ^ (3 : ℕ)) = 18 ^ (3 : ℕ) * (t * A * U ^ (3 : ℕ)) := by ring
    rwa [hre] at h1
  rw [hH_eq] at hcontra
  have hAU : 0 < t * A * U ^ (3 : ℕ) := by positivity
  have hbig : 18 ^ (3 : ℕ) * (t * A * U ^ (3 : ℕ)) < (2 : ℝ) ^ (20 : ℕ) * (t * A * U ^ (3 : ℕ)) :=
    mul_lt_mul_of_pos_right (by norm_num) hAU
  have hH₀_rw : t * H₀ = (2 : ℝ) ^ (20 : ℕ) * (t * A * U ^ (3 : ℕ)) := by dsimp only [H₀]; ring
  linarith only [hcontra, hbig, hH₀_rw]

private lemma large_M_exp_dominance_m126 {M : ℕ} {ε : ℝ}
    (hL2M : (10 : ℝ) ^ 15 ≤ log2R ((M : ℝ) + 2))
    (hε_ge : (10 : ℝ) ^ 8 / log2R ((M : ℝ) + 2) ≤ ε) :
    2 ≤ M ∧
    Real.exp (log2R ((M : ℝ) + 2)) / 2 ≤ Real.log (M : ℝ) ∧
    Real.log (M : ℝ) ≤ Real.exp (log2R ((M : ℝ) + 2)) ∧
    (Real.log (M : ℝ)) ^ (10 : ℕ) ≤ (M : ℝ) ^ (ε / 20) ∧
    (10 : ℝ) ^ 7 ≤ (M : ℝ) ^ (ε ^ 2 / 2) ∧
    (1 : ℝ) ≤ ε ^ 2 * Real.log (M : ℝ) := by
  set L2M : ℝ := log2R ((M : ℝ) + 2)
  have hL2M_pos : 0 < L2M := by linarith only [hL2M]
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_ge
  have hL1M_ge3 : 3 ≤ Real.log ((M : ℝ) + 2) := by
    by_contra hlt; push Not at hlt
    have h1 : L2M = Real.log 3 := by dsimp only [L2M, log2R]; rw [max_eq_left hlt.le]
    linarith only [hL2M, h1, log_three_le_two_m126]
  have hL2M_eq : L2M = Real.log (Real.log ((M : ℝ) + 2)) := by
    dsimp only [L2M, log2R]; rw [max_eq_right hL1M_ge3]
  have hexp_L2M : Real.exp L2M = Real.log ((M : ℝ) + 2) := by
    rw [hL2M_eq, Real.exp_log (by linarith only [hL1M_ge3])]
  have hL2M_cube : L2M ^ (3 : ℕ) / 6 ≤ Real.exp L2M := cube_div_six_le_exp_m126 hL2M_pos.le
  have hL2M_sq : (10 : ℝ) ^ 30 ≤ L2M ^ (2 : ℕ) := by nlinarith only [hL2M]
  have hL2M_cb : (10 : ℝ) ^ 45 ≤ L2M ^ (3 : ℕ) := by
    rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]; nlinarith only [hL2M_sq, hL2M]
  have hexp_huge : (10 : ℝ) ^ 44 ≤ Real.exp L2M := by linarith only [hL2M_cube, hL2M_cb]
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt; push Not at hlt
    have hM3 : (M : ℝ) + 2 ≤ 3 := by exact_mod_cast (by omega : M + 2 ≤ 3)
    have hlog3 : Real.log ((M : ℝ) + 2) ≤ 2 :=
      le_trans (Real.log_le_log (by positivity) hM3) log_three_le_two_m126
    linarith only [hexp_L2M, hexp_huge, hlog3]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_r2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
  have hlogM_le : Real.log (M : ℝ) ≤ Real.exp L2M := by
    rw [hexp_L2M]; exact Real.log_le_log hM_pos (by linarith)
  have hlogM_ge : Real.exp L2M / 2 ≤ Real.log (M : ℝ) := by
    have hM2 : (M : ℝ) + 2 ≤ 2 * (M : ℝ) := by linarith only [hM_r2]
    have h1 : Real.log ((M : ℝ) + 2) ≤ Real.log (2 * (M : ℝ)) := Real.log_le_log (by positivity) hM2
    rw [Real.log_mul (by norm_num) hM_pos.ne'] at h1
    linarith only [hexp_L2M, hexp_huge, h1, log_two_le_one_m126]
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hexp_huge, hlogM_ge]
  have hpow10 : (Real.log (M : ℝ)) ^ (10 : ℕ) ≤ (M : ℝ) ^ (ε / 20) := by
    rw [Real.rpow_def_of_pos hM_pos, ← Real.exp_log (pow_pos hlogM_pos 10)]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_pow]; push_cast
    have hlog_logM : Real.log (Real.log (M : ℝ)) ≤ L2M := by
      have h1 := Real.log_le_log hlogM_pos hlogM_le
      rwa [Real.log_exp] at h1
    have hprod_ge : (10 : ℝ) ^ 6 * L2M ≤ ε * Real.log (M : ℝ) := by
      have h1 : (10 : ℝ) ^ 8 / L2M * (Real.exp L2M / 2) ≤ ε * Real.log (M : ℝ) :=
        mul_le_mul hε_ge hlogM_ge (by positivity) hε_pos.le
      have h2 : (10 : ℝ) ^ 6 * L2M ≤ (10 : ℝ) ^ 8 / L2M * (Real.exp L2M / 2) := by
        rw [show (10 : ℝ) ^ 8 / L2M * (Real.exp L2M / 2) = ((10 : ℝ) ^ 8 * Real.exp L2M) / (2 * L2M) by ring,
            le_div_iff₀ (by positivity)]
        have hL2M_sq' : L2M ^ (2 : ℕ) ≤ 6 * Real.exp L2M := by
          have h1' : L2M ^ (2 : ℕ) ≤ L2M ^ (3 : ℕ) := by
            rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]
            exact le_mul_of_one_le_right (by positivity) (by linarith only [hL2M])
          linarith only [hL2M_cube, h1']
        nlinarith only [hL2M_sq']
      linarith only [h1, h2]
    nlinarith only [hlog_logM, hprod_ge, hL2M_pos]
  have heps2_logM : (10 : ℝ) ^ 10 ≤ ε ^ 2 * Real.log (M : ℝ) := by
    have hε2 : ((10 : ℝ) ^ 8 / L2M) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hε_ge 2
    have h1 : ((10 : ℝ) ^ 8 / L2M) ^ 2 * (Real.exp L2M / 2) ≤ ε ^ 2 * Real.log (M : ℝ) :=
      mul_le_mul hε2 hlogM_ge (by positivity) (by positivity)
    have h2 : (10 : ℝ) ^ 10 ≤ ((10 : ℝ) ^ 8 / L2M) ^ 2 * (Real.exp L2M / 2) := by
      rw [div_pow, show ((10 : ℝ) ^ 8) ^ 2 / L2M ^ 2 * (Real.exp L2M / 2) =
            ((10 : ℝ) ^ 16 * Real.exp L2M) / (2 * L2M ^ 2) by ring,
          le_div_iff₀ (by positivity)]
      have hcb : L2M ^ (2 : ℕ) * (10 : ℝ) ^ 15 ≤ L2M ^ (3 : ℕ) := by
        rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]
        exact mul_le_mul_of_nonneg_left hL2M (by positivity)
      have hexp_ge : L2M ^ (2 : ℕ) * (10 : ℝ) ^ 14 ≤ Real.exp L2M := by
        have h1' : L2M ^ (2 : ℕ) * (10 : ℝ) ^ 14 ≤ L2M ^ (3 : ℕ) / 6 := by nlinarith only [hcb, hL2M_sq]
        linarith only [hL2M_cube, h1']
      nlinarith only [hexp_ge, hL2M_sq]
    linarith only [h1, h2]
  have hM_eps2 : (10 : ℝ) ^ 7 ≤ (M : ℝ) ^ (ε ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos hM_pos]
    have hlog7 : Real.log ((10 : ℝ) ^ 7) ≤ 21 := by
      have h1 : (10 : ℝ) ^ 7 ≤ Real.exp 21 := by
        simpa only [show 3 * ((7 : ℕ) : ℝ) = 21 by norm_num] using ten_pow_le_exp_three_mul_m126 7
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_exp] at h2
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (10 : ℝ) ^ 7)]
    apply Real.exp_le_exp.mpr
    have heq : Real.log (M : ℝ) * (ε ^ 2 / 2) = (ε ^ 2 * Real.log (M : ℝ)) / 2 := by ring
    have h100 : (100 : ℝ) ≤ ε ^ 2 * Real.log (M : ℝ) := by
      have : (100 : ℝ) ≤ (10 : ℝ) ^ 10 := by norm_num
      linarith only [this, heps2_logM]
    rw [heq]; exact le_trans hlog7 (by linarith only [h100])
  exact ⟨hM_ge2, hlogM_ge, hlogM_le, hpow10, hM_eps2, by linarith only [heps2_logM]⟩

private lemma multiConeRemRad_le_rad_m126 (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) :
    multiConeRemRad S_small D N e m ≤ rad m := by
  unfold multiConeRemRad rad multiConeRemPrimes
  exact Nat.le_of_dvd (rad_pos m) (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))

private lemma multiConeRemPrimes_union_le_eq_gt_m126 (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m T : ℕ) :
    let S_rem := multiConeRemPrimes S_small D N e m
    let S_le := S_rem.filter (fun p => m.factorization p ≤ T)
    let S_gt := S_rem.filter (fun p => T < m.factorization p)
    multiConeRemPrimes (S_small ∪ S_le) D N e m = S_gt := by
  intro S_rem S_le S_gt
  ext p
  simp only [multiConeRemPrimes, S_rem, S_le, S_gt, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hpf, hnot_u, hnot_c⟩
    have hnot_sm : p ∉ S_small := fun h => hnot_u (Or.inl h)
    refine ⟨⟨hpf, hnot_sm, hnot_c⟩, ?_⟩
    by_contra hle; push Not at hle
    exact hnot_u (Or.inr ⟨⟨hpf, hnot_sm, hnot_c⟩, hle⟩)
  · rintro ⟨⟨hpf, hnot_sm, hnot_c⟩, hgt⟩
    refine ⟨hpf, ?_, hnot_c⟩
    rintro (h | ⟨_, hle⟩)
    · exact hnot_sm h
    · omega

private lemma coneSmallPart_union_le_mul_pow_m126 (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m T : ℕ) :
    let S_rem := multiConeRemPrimes S_small D N e m
    let S_le := S_rem.filter (fun p => m.factorization p ≤ T)
    coneSmallPart (S_small ∪ S_le) m ≤
      coneSmallPart S_small m * (multiConeRemRad S_small D N e m) ^ T := by
  intro S_rem S_le
  unfold coneSmallPart
  have hfilt : m.primeFactors.filter (· ∈ S_small ∪ S_le) =
      (m.primeFactors.filter (· ∈ S_small)) ∪ S_le := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, S_le, S_rem, multiConeRemPrimes]
    tauto
  have hdisj : Disjoint (m.primeFactors.filter (· ∈ S_small)) S_le := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.1 (Finset.mem_filter.mp hp1).2
  rw [hfilt, Finset.prod_union hdisj]
  refine Nat.mul_le_mul_left _ ?_
  have h1 : ∏ p ∈ S_le, p ^ (m.factorization p) ≤ ∏ p ∈ S_le, p ^ T :=
    Finset.prod_le_prod fun p hp =>
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).pos
        (Finset.mem_filter.mp hp).2
  rw [Finset.prod_pow] at h1
  have hsub : S_le ⊆ S_rem := Finset.filter_subset _ _
  have hprod_le : ∏ p ∈ S_le, p ≤ multiConeRemRad S_small D N e m := by
    unfold multiConeRemRad
    have hpos : 0 < ∏ p ∈ S_rem, p := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    exact Nat.le_of_dvd hpos (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  exact le_trans h1 (Nat.pow_le_pow_left hprod_le T)

private lemma card_gt_mul_log_le_valEntropy_m126 (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m T : ℕ) :
    let S_gt := (multiConeRemPrimes S_small D N e m).filter (fun p => T < m.factorization p)
    (S_gt.card : ℝ) * Real.log ((T : ℝ) + 1) ≤ multiConeValEntropy S_small D N e m := by
  intro S_gt
  have hsub : S_gt ⊆ multiConeRemPrimes S_small D N e m := Finset.filter_subset _ _
  have hterm : ∀ p ∈ S_gt, Real.log ((T : ℝ) + 1) ≤ Real.log ((m.factorization p : ℕ) : ℝ) := fun p hp => by
    have hgt : T + 1 ≤ m.factorization p := (Finset.mem_filter.mp hp).2
    exact Real.log_le_log (by positivity) (by exact_mod_cast hgt)
  have h1 : (S_gt.card : ℝ) * Real.log ((T : ℝ) + 1) ≤ ∑ p ∈ S_gt, Real.log ((m.factorization p : ℕ) : ℝ) := by
    calc (S_gt.card : ℝ) * Real.log ((T : ℝ) + 1)
        = ∑ _p ∈ S_gt, Real.log ((T : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S_gt, Real.log ((m.factorization p : ℕ) : ℝ) := Finset.sum_le_sum hterm
  have h2 : ∑ p ∈ S_gt, Real.log ((m.factorization p : ℕ) : ℝ) ≤ multiConeValEntropy S_small D N e m := by
    unfold multiConeValEntropy
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    have hne : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ (Finset.mem_filter.mp hp).1)
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m.factorization p))
  exact le_trans h1 h2

/-- 임의의 소수 집합 `S ⊆ z.primeFactors` 위에서 모듈 125 `c_exp_padic_per_prime_valEntropy_multiCone_subexp`를
    합산하여 `∑ p ∈ S, v_p(z) * log p`를 `M_S = ∏_{p ∈ S} p`로 일괄 상계하는 보조정리! -/
private lemma sum_padic_valEntropy_multiCone_bound {S_small S : Finset ℕ} {N K x y z : ℕ}
    {e : Fin K → ℕ}
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hcop_xy : x.Coprime y) (hcop_xz : x.Coprime z) (hcop_yz : y.Coprime z)
    (hrel : x + y = z ∨ y + z = x)
    (hS_sub : S ⊆ z.primeFactors) :
    let R_xy : ℕ := rad (x * y)
    let R_rem : ℕ := multiConeRemRad S_small 1 N e (x * y)
    let E_val : ℝ := multiConeValEntropy S_small 1 N e (x * y)
    let M_sm : ℕ := coneSmallPart S_small (x * y)
    let M_S : ℕ := ∏ p ∈ S, p
    let c_max : ℕ := max x (max y z)
    let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
    let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
    let W_mc : ℝ := multiConeWeight K N R_xy
    let G_N : ℝ := Real.sqrt (E_val * (log2R ((R_xy : ℝ) + 2) + Real.log ((N : ℝ) + 2)))
    ∑ p ∈ S, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (2 : ℝ) ^ (200 : ℕ) * (M_S : ℝ) * W_mc * Real.exp (480 * G_N) *
        (L_sm + L_rem) ^ (2 : ℕ) *
        (Real.log ((M_S : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
          Real.log (W_mc + 2) + Real.log (max 2 (Real.log (c_max : ℝ)) + 2) + 4) ^ (3 : ℕ) := by
  intro R_xy R_rem E_val M_sm M_S c_max L_sm L_rem W_mc G_N
  obtain ⟨B200, hB200_eq, hB200_ge1, _, _⟩ := exists_const_B200_m126
  rw [← hB200_eq]
  have hB200_nn : 0 ≤ B200 := by linarith only [hB200_ge1]
  have hE_nn : 0 ≤ E_val := multiConeValEntropy_nonneg S_small 1 N e (x * y)
  have hRrem_le : R_rem ≤ R_xy := multiConeRemRad_le_rad_m126 S_small 1 N e (x * y)
  have hG_le_GN : Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2)) ≤ G_N := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hE_nn)
    have h1 : log2R ((R_rem : ℝ) + 2) ≤ log2R ((R_xy : ℝ) + 2) :=
      log2R_mono_m126 (by positivity) (by exact_mod_cast (by omega : R_rem + 2 ≤ R_xy + 2))
    have h2 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
    linarith only [h1, h2]
  have hMS_pos : 0 < M_S := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hS_sub hp)).pos
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R_xy
  have hLsm_nn : 0 ≤ L_sm := log_add_two_nonneg_m126 (Nat.cast_nonneg M_sm)
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m126 (Nat.cast_nonneg R_rem)
  set U_S : ℝ := Real.log ((M_S : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
    Real.log (W_mc + 2) + Real.log (max 2 (Real.log (c_max : ℝ)) + 2) + 4
  have hC_nn : 0 ≤ B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) * U_S ^ (3 : ℕ) := by
    have hU_nn : 0 ≤ U_S := by
      have a1 : 0 ≤ Real.log ((M_S : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg M_S)
      have a2 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_nn, hLrem_nn])
      have a3 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      have a4 : 0 ≤ Real.log (max 2 (Real.log (c_max : ℝ)) + 2) :=
        Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c_max : ℝ))])
      dsimp only [U_S]; linarith only [a1, a2, a3, a4]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB200_nn (by linarith only [hWmc_ge2]))
      (Real.exp_pos _).le) (sq_nonneg _)) (pow_nonneg hU_nn 3)
  have hterm : ∀ p ∈ S, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (p : ℝ) * (B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) * U_S ^ (3 : ℕ)) := fun p hp => by
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors (hS_sub hp)
    have hpz : p ∣ z := Nat.dvd_of_mem_primeFactors (hS_sub hp)
    have hxM : x ≤ c_max := le_max_left x (max y z)
    have hyM : y ≤ c_max := le_trans (le_max_left y z) (le_max_right x (max y z))
    have hpad : (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
        B200 * (p : ℝ) * W_mc *
          Real.exp (480 * Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))) *
          (L_sm + L_rem) ^ (2 : ℕ) *
          (Real.log ((p : ℝ) + 2) + Real.log ((1 : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
            Real.log (W_mc + 2) + Real.log (max 2 (Real.log (c_max : ℝ)) + 2) + 2) ^ (3 : ℕ) := by
      rw [hB200_eq]
      rcases hrel with hxyz | hyzx
      · simpa only [Nat.cast_one] using
          c_exp_padic_per_prime_valEntropy_multiCone_subexp (S_small := S_small) (D := 1) (N := N) (e := e)
            (R_rem := R_rem) (M_sm := M_sm) (R := R_xy) (M_val := c_max) (E_val := E_val)
            le_rfl hx hy hz hcop_xy hcop_xz hcop_yz (Or.inl hxyz) le_rfl le_rfl le_rfl le_rfl hxM hyM hpr hpz
      · have hcomm : y * x = x * y := mul_comm y x
        simpa only [Nat.cast_one, hcomm] using
          c_exp_padic_per_prime_valEntropy_multiCone_subexp (S_small := S_small) (D := 1) (N := N) (e := e)
            (R_rem := R_rem) (M_sm := M_sm) (R := R_xy) (M_val := c_max) (E_val := E_val)
            le_rfl hy hx hz hcop_xy.symm hcop_yz hcop_xz (Or.inr hyzx)
            (by rw [hcomm]) (by rw [hcomm]) (by rw [hcomm]) (by rw [hcomm]) hyM hxM hpr hpz
    have hp_le_MS : p ≤ M_S := Nat.le_of_dvd hMS_pos (Finset.dvd_prod_of_mem id hp)
    have hlogp_le : Real.log ((p : ℝ) + 2) ≤ Real.log ((M_S : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : p + 2 ≤ M_S + 2))
    have hlog3 : Real.log ((1 : ℝ) + 2) ≤ 2 := by
      rw [show (1 : ℝ) + 2 = 3 by norm_num]; exact log_three_le_two_m126
    have hUp_nn : 0 ≤ Real.log ((p : ℝ) + 2) + Real.log ((1 : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
        Real.log (W_mc + 2) + Real.log (max 2 (Real.log (c_max : ℝ)) + 2) + 2 := by
      have a0 : 0 ≤ Real.log ((p : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg p)
      have a1 : 0 ≤ Real.log ((1 : ℝ) + 2) := Real.log_nonneg (by norm_num)
      have a2 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_nn, hLrem_nn])
      have a3 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      have a4 : 0 ≤ Real.log (max 2 (Real.log (c_max : ℝ)) + 2) :=
        Real.log_nonneg (by linarith only [le_max_left (2 : ℝ) (Real.log (c_max : ℝ))])
      linarith only [a0, a1, a2, a3, a4]
    have hU3 : (Real.log ((p : ℝ) + 2) + Real.log ((1 : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
        Real.log (W_mc + 2) + Real.log (max 2 (Real.log (c_max : ℝ)) + 2) + 2) ^ (3 : ℕ) ≤ U_S ^ (3 : ℕ) :=
      pow_le_pow_left₀ hUp_nn (by dsimp only [U_S]; linarith only [hlogp_le, hlog3]) 3
    have hexp : Real.exp (480 * Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))) ≤ Real.exp (480 * G_N) :=
      Real.exp_le_exp.mpr (by linarith only [hG_le_GN])
    have hm1 := mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hB200_nn (Nat.cast_nonneg p)) (by linarith only [hWmc_ge2]))
    have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (L_sm + L_rem))
    have hm3 := mul_le_mul hm2 hU3 (pow_nonneg hUp_nn 3) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB200_nn (Nat.cast_nonneg p))
      (by linarith only [hWmc_ge2])) (Real.exp_pos _).le) (sq_nonneg (L_sm + L_rem)))
    have hre : B200 * (p : ℝ) * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) * U_S ^ (3 : ℕ) =
        (p : ℝ) * (B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) * U_S ^ (3 : ℕ)) := by ring
    exact le_trans hpad (hre ▸ hm3)
  have hsum_le : ∑ p ∈ S, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (∑ p ∈ S, (p : ℝ)) * (B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) * U_S ^ (3 : ℕ)) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
  have hsum_p_le : ∑ p ∈ S, (p : ℝ) ≤ (M_S : ℝ) := by
    have hnat : ∑ p ∈ S, p ≤ ∏ p ∈ S, p :=
      finset_sum_le_prod_of_ge_two S (fun p hp => (Nat.prime_of_mem_primeFactors (hS_sub hp)).two_le)
    rw [← Nat.cast_sum]; exact_mod_cast hnat
  have hfin := le_trans hsum_le (mul_le_mul_of_nonneg_right hsum_p_le hC_nn)
  have hre : (M_S : ℝ) * (B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) * U_S ^ (3 : ℕ)) =
      B200 * (M_S : ℝ) * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) * U_S ^ (3 : ℕ) := by ring
  exact hre ▸ hfin

set_option maxHeartbeats 1600000 in
/-- **보조정리 (`composite_valEntropy_subcase2b_four_goals`)**:
    Regime 2b (`L2M ≥ 10^15, ε = 10^8 * L3M^3 / L2M ≤ 1/10, γ ≥ (5/128) * ε`)에서
    `composite_base_multiCone_multiscale_sheared_kill` (정리 126.3)의 4가지 전제조건을 모두 검증! -/
private lemma composite_valEntropy_subcase2b_four_goals
    {R R_xy N K k_gt k_tot M_top T_z : ℕ}
    {H γ G_N L_sm L_rem U_poly C₀ : ℝ}
    (hR_ge2 : 2 ≤ R) (hRxy_le_R : R_xy ≤ R) (hRxy_ge1 : 1 ≤ R_xy)
    (hTz : 1 ≤ T_z) (hC₀_ge : (10 : ℝ) ^ (180 : ℕ) ≤ C₀)
    (hktot_ge1 : 1 ≤ k_tot) (hktot_eq : k_tot = max 1 ((if N = 0 then 0 else 2 * K) + k_gt))
    (hM_ge2 : 2 ≤ M_top)
    (hL2M_ge15 : (10 : ℝ) ^ 15 ≤ log2R ((M_top : ℝ) + 2))
    (hε_big : (10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2)) ≤ 1 / 10)
    (hlogM_ge : Real.exp (log2R ((M_top : ℝ) + 2)) / 2 ≤ Real.log (M_top : ℝ))
    (hlogM10_le : (Real.log (M_top : ℝ)) ^ (10 : ℕ) ≤
      (M_top : ℝ) ^ (((10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2))) / 20))
    (heps2_logM : (1 : ℝ) ≤
      ((10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2))) ^ 2 *
        Real.log (M_top : ℝ))
    (hγ_ge : (5 / 128 : ℝ) *
      ((10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2))) ≤ γ)
    (hG_nn : 0 ≤ G_N)
    (hkgt_DN : (k_gt : ℝ) * (log2R ((R_xy : ℝ) + 2) + Real.log ((N : ℝ) + 2)) ≤ G_N)
    (hLsm_ge1 : 1 ≤ L_sm) (hLrem_nn : 0 ≤ L_rem)
    (hUpoly_eq : U_poly = Real.log (multiConeWeight K N R_xy + 2) +
      Real.log (L_sm + Real.log ((R : ℝ) + 2) + 2) +
      Real.log ((T_z : ℝ) + 2) + Real.log ((N : ℝ) + 2) + 2)
    (hH_gt : C₀ * (M_top : ℝ) ^ (20 * ((10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2)))) *
      Real.exp (520 * G_N) * multiConeWeight K N R_xy *
      ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * (Real.log ((R : ℝ) + 2)) ^ (2 : ℕ) *
      (Real.log ((R_xy : ℝ) + 2)) ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) < H) :
    let L_ab : ℝ := 4 * Real.exp G_N * (L_sm + L_rem)
    let W_ub : ℝ := ((N : ℝ) + 1) * Real.log ((R_xy : ℝ) + 2)
    let ε : ℝ := (10 : ℝ) ^ 8 * ((log3R ((M_top : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_top : ℝ) + 2))
    let δ : ℝ := (ε / 10) * γ
    let M_bud : ℝ := (ε * γ) / 200
    let η : ℝ := ε / 80
    let k_sc : ℕ := max 1 (Nat.clog 2 (⌈256 / δ⌉₊ + 1))
    let K_step : ℕ := ⌈40 * (k_sc : ℝ) / ε⌉₊
    let m_blk : ℕ := 128 * K_step
    let r : ℕ := k_sc * m_blk
    let C_NK : ℝ := 1 + (16 * (r : ℝ) / η) ^ r
    let N_buck : ℕ := 2 ^ k_sc * m_blk
    let M_fejer : ℕ := 32 * N_buck ^ 2
    let C_eX : ℝ := 8 * (K_step : ℝ) * Real.log (M_top : ℝ) / γ
    let B_const : ℕ := ⌈1600 * W_ub / (ε ^ 2 * Real.log (M_top : ℝ))⌉₊ + 2
    let A_fejer : ℝ := 64 * (M_fejer : ℝ) ^ 2 * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
    let W_fejer : ℝ := 20 + 2 * ε * Real.log (M_top : ℝ) + (k_tot : ℝ) * Real.log (B_const : ℝ)
    let N_fib : ℕ := ⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ + 100
    let U_cnt : ℕ := ⌈32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot⌉₊ + 2
    (C_NK * 4 / (ε * Real.log (M_top : ℝ)) ≤ ε / 200) ∧
    ((2 * C_NK * ((r : ℝ) + 2) + 2) * max (Real.log (R : ℝ)) W_ub ≤ M_bud * H) ∧
    (10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * Real.log (M_top : ℝ) / γ ≤ H) ∧
    (max (4 * L_ab)
        ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub) +
      ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * Real.log (M_top : ℝ))) + 2) * L_ab / M_bud < H) := by
  intro L_ab W_ub ε δ M_bud η k_sc K_step m_blk r C_NK N_buck M_fejer C_eX B_const A_fejer W_fejer N_fib U_cnt
  set L1R : ℝ := Real.log ((R : ℝ) + 2)
  set L1R_xy : ℝ := Real.log ((R_xy : ℝ) + 2)
  set W_mc : ℝ := multiConeWeight K N R_xy
  set S : ℝ := Real.log (M_top : ℝ)
  set L2M : ℝ := log2R ((M_top : ℝ) + 2)
  set L3M : ℝ := log3R ((M_top : ℝ) + 2)
  set H₀ : ℝ := C₀ * (M_top : ℝ) ^ (20 * ε) * Real.exp (520 * G_N) * W_mc *
    ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ)
  have hH_gt_H₀ : H₀ < H := hH_gt
  have hL1R_ge1 : 1 ≤ L1R :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hL1Rxy_ge1 : 1 ≤ L1R_xy :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_xy + 2)))
  have hL1Rxy_le_L1R : L1R_xy ≤ L1R :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : R_xy + 2 ≤ R + 2))
  have hlogR_le_L1R : Real.log (R : ℝ) ≤ L1R :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by linarith)
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R_xy
  have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hTz1_ge2 : (2 : ℝ) ≤ (T_z : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ T_z + 1)
  have hWub_ge1 : 1 ≤ W_ub := by dsimp only [W_ub]; nlinarith only [hN1_ge1, hL1Rxy_ge1]
  have hUpoly_ge2 : 2 ≤ U_poly := by
    have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_ge1])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
    have a4 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
    rw [hUpoly_eq]; linarith only [a1, a2, a3, a4]
  have hM_pos : (0 : ℝ) < (M_top : ℝ) := by exact_mod_cast (by omega : 0 < M_top)
  have hM_ge1 : (1 : ℝ) ≤ (M_top : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_top)
  have hL2M_pos : 0 < L2M := by linarith only [hL2M_ge15]
  have hL3M_eq : L3M = Real.log L2M := by
    dsimp only [L3M, log3R]; rw [max_eq_right (by linarith only [hL2M_ge15] : 3 ≤ L2M)]
  have hL3M_gt1 : 1 < L3M := log3R_gt_one_m126 _
  have hL3M_pos : 0 < L3M := by linarith only [hL3M_gt1]
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hMbud_pos : 0 < M_bud := by dsimp only [M_bud]; positivity
  have hL2M_le_exp : L2M ≤ Real.exp L2M / 2 := by
    have hcb := cube_div_six_le_exp_m126 hL2M_pos.le
    have hsq : (10 : ℝ) ^ 30 ≤ L2M ^ (2 : ℕ) := by nlinarith only [hL2M_ge15]
    have h3 : 12 * L2M ≤ L2M ^ (3 : ℕ) := by
      rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]; nlinarith only [hsq, hL2M_pos]
    linarith only [hcb, h3]
  have hL2M_le_S : L2M ≤ S := le_trans hL2M_le_exp hlogM_ge
  have hS_ge10 : (10 : ℝ) ^ 10 ≤ S := by linarith only [hL2M_ge15, hL2M_le_S]
  have hS_pos : 0 < S := by linarith only [hS_ge10]
  have hS_ge1 : 1 ≤ S := by linarith only [hS_ge10]
  have hinv_ε_le : 1 / ε ≤ L2M := by
    rw [div_le_iff₀ hε_pos]
    have hD3 : (1 : ℝ) ≤ L3M ^ (3 : ℕ) := one_le_pow₀ hL3M_gt1.le
    have heq : L2M * ε = (10 : ℝ) ^ 8 * L3M ^ (3 : ℕ) := by
      have hε_eq : ε = (10 : ℝ) ^ 8 * (L3M ^ (3 : ℕ) / L2M) := rfl
      rw [hε_eq]; field_simp [hL2M_pos.ne']
    rw [heq]; linarith only [hD3]
  have hL3M_le_L2M : L3M ≤ L2M := by
    rw [hL3M_eq]; linarith [Real.log_le_sub_one_of_pos hL2M_pos]
  have hinv_ε_S : 1 / ε ≤ S := le_trans hinv_ε_le hL2M_le_S
  have hinv_γ : 1 / γ ≤ 26 / ε := by
    rw [div_le_div_iff₀ hγ_pos hε_pos, one_mul]; linarith only [hγ_ge, hε_pos]
  have hinv_γ_S : 1 / γ ≤ 26 * S := by
    have : 26 / ε = 26 * (1 / ε) := by ring
    linarith only [hinv_γ, this, hinv_ε_S]
  have hinv_δ_eps : 1 / δ ≤ 260 / ε ^ 2 := by
    have h1 : 1 / δ = 10 * (1 / ε) * (1 / γ) := by dsimp only [δ]; field_simp [hε_pos.ne', hγ_pos.ne']
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hinv_γ (show (0 : ℝ) ≤ 10 * (1 / ε) by positivity)
    linarith only [h2, show 10 * (1 / ε) * (26 / ε) = 260 / ε ^ 2 by ring]
  have hinv_δ_S2 : 1 / δ ≤ 260 * S ^ (2 : ℕ) := by
    have h1 : 1 / ε ^ 2 ≤ S ^ (2 : ℕ) := by
      rw [show (1 : ℝ) / ε ^ 2 = (1 / ε) ^ (2 : ℕ) by ring]
      exact pow_le_pow_left₀ (by positivity) hinv_ε_S 2
    linarith only [hinv_δ_eps, h1, show 260 / ε ^ 2 = 260 * (1 / ε ^ 2) by ring]
  have hinv_Mbud_S2 : 1 / M_bud ≤ 5200 * S ^ (2 : ℕ) := by
    have h1 : 1 / M_bud = 20 * (1 / δ) := by dsimp only [M_bud, δ]; field_simp [hε_pos.ne', hγ_pos.ne']; ring
    linarith only [h1, hinv_δ_S2]
  -- Bound `k_sc ≤ 30 * L3M`:
  have h256_δ : (⌈256 / δ⌉₊ : ℝ) + 1 ≤ 66562 / ε ^ 2 := by
    have hceil : (⌈256 / δ⌉₊ : ℝ) < 256 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 256 / δ ≤ 66560 / ε ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left hinv_δ_eps (by norm_num : (0 : ℝ) ≤ 256)
      linarith only [ha, show (256 : ℝ) * (1 / δ) = 256 / δ by ring,
        show (256 : ℝ) * (260 / ε ^ 2) = 66560 / ε ^ 2 by ring]
    have h2 : (2 : ℝ) ≤ 2 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : ε ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hε_pos.le hε_big 2
      norm_num at this; linarith only [this]
    have hsum : 66560 / ε ^ 2 + 2 / ε ^ 2 = 66562 / ε ^ 2 := by ring
    linarith only [hceil, h1, h2, hsum]
  have hk_sc_le : (k_sc : ℝ) ≤ 30 * L3M := by
    dsimp only [k_sc]; push_cast
    refine max_le (by linarith only [hL3M_gt1]) ?_
    set N_c : ℕ := ⌈256 / δ⌉₊ + 1
    have hNc_ge2 : 2 ≤ N_c := by
      have h1 : 1 ≤ ⌈256 / δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.ceil_eq_zero.mp h0; linarith only [this, show (0 : ℝ) < 256 / δ by positivity])
      omega
    have hclog_le : (Nat.clog 2 N_c : ℝ) ≤ 2 * Real.log (N_c : ℝ) + 1 := by
      have h1 : 2 ^ (Nat.clog 2 N_c - 1) < N_c := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < N_c)
      have h1r : ((2 : ℝ) ^ (Nat.clog 2 N_c - 1)) < (N_c : ℝ) := by exact_mod_cast h1
      have hlog := Real.log_lt_log (by positivity) h1r
      rw [Real.log_pow] at hlog
      have hpos : 1 ≤ Nat.clog 2 N_c := by
        by_contra h0; push Not at h0
        have heq0 : Nat.clog 2 N_c = 0 := by omega
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) N_c
        rw [heq0] at hle; omega
      have hsub : ((Nat.clog 2 N_c - 1 : ℕ) : ℝ) = (Nat.clog 2 N_c : ℝ) - 1 := by
        rw [Nat.cast_sub hpos]; simp
      rw [hsub] at hlog
      nlinarith only [hlog, log_two_ge_half_m126, show (0 : ℝ) ≤ (Nat.clog 2 N_c : ℝ) - 1 by rw [← hsub]; exact Nat.cast_nonneg _]
    have hNc_r : (N_c : ℝ) ≤ 66562 / ε ^ 2 := by dsimp only [N_c]; push_cast; exact h256_δ
    have hlog_Nc : Real.log (N_c : ℝ) ≤ 14 * L3M := by
      have h1 : Real.log (N_c : ℝ) ≤ Real.log (66562 / ε ^ 2) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < N_c)) hNc_r
      rw [Real.log_div (by norm_num) (by positivity), Real.log_pow] at h1; push_cast at h1
      have hlog66 : Real.log (66562 : ℝ) ≤ 15 := by
        have h5 := ten_pow_le_exp_three_mul_m126 5; norm_num at h5
        have h66 : (66562 : ℝ) ≤ Real.exp 15 := by linarith only [h5]
        have h2 := Real.log_le_log (by norm_num) h66
        rwa [Real.log_exp] at h2
      have hL3M_ge15 : (15 : ℝ) ≤ L3M := by
        rw [hL3M_eq]
        have h15 : Real.exp 15 ≤ (10 : ℝ) ^ 15 := by
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have h3 : (Real.exp 1) ^ (15 : ℕ) ≤ (3 : ℝ) ^ (15 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he3 15
          rw [← Real.exp_natCast_mul] at h3; norm_num at h3; linarith only [h3]
        have := Real.log_le_log (Real.exp_pos 15) (le_trans h15 hL2M_ge15)
        rwa [Real.log_exp] at this
      have hlog_eps : -Real.log ε ≤ L3M := by
        rw [← Real.log_inv, ← one_div, hL3M_eq]
        exact Real.log_le_log (by positivity) hinv_ε_le
      linarith only [h1, hlog66, hL3M_ge15, hlog_eps, hL3M_gt1]
    linarith only [hclog_le, hlog_Nc, hL3M_gt1]
  -- Bounds on `K_step`, `m_blk`, `r`, `C_NK`:
  have hK_step_le : (K_step : ℝ) ≤ 1230 * L3M / ε := by
    have h1 : (K_step : ℝ) < 40 * (k_sc : ℝ) / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 40 * (k_sc : ℝ) / ε ≤ 1200 * L3M / ε :=
      div_le_div_of_nonneg_right (by linarith only [hk_sc_le]) hε_pos.le
    have h3 : (1 : ℝ) ≤ 30 * L3M / ε := by
      rw [le_div_iff₀ hε_pos]; nlinarith only [hL3M_gt1, hε_big]
    have hsum : 1200 * L3M / ε + 30 * L3M / ε = 1230 * L3M / ε := by ring
    linarith only [h1, h2, h3, hsum]
  have hm_blk_le : (m_blk : ℝ) ≤ 157440 * L3M / ε := by
    dsimp only [m_blk]; push_cast
    have := mul_le_mul_of_nonneg_left hK_step_le (by norm_num : (0 : ℝ) ≤ 128)
    linarith only [this, show 128 * (1230 * L3M / ε) = 157440 * L3M / ε by ring]
  have hr_le : (r : ℝ) ≤ 5 * (10 : ℝ) ^ 6 * L3M ^ (2 : ℕ) / ε := by
    dsimp only [r]; push_cast
    have h1 := mul_le_mul hk_sc_le hm_blk_le (Nat.cast_nonneg _) (by positivity)
    have heq : 30 * L3M * (157440 * L3M / ε) = 4723200 * L3M ^ (2 : ℕ) / ε := by ring
    have h2 : 4723200 * L3M ^ (2 : ℕ) / ε ≤ 5 * (10 : ℝ) ^ 6 * L3M ^ (2 : ℕ) / ε :=
      div_le_div_of_nonneg_right (by nlinarith only [hL3M_pos]) hε_pos.le
    linarith only [h1, heq, h2]
  have hCNK_le : C_NK ≤ 2 * Real.exp (L2M / 4) := by
    have hbase_le : 16 * (r : ℝ) / η ≤ L2M ^ (5 : ℕ) := by
      have h1 : 16 * (r : ℝ) / η = 1280 * (r : ℝ) / ε := by dsimp only [η]; field_simp [hε_pos.ne']; ring
      rw [h1]
      have h2 : 1280 * (r : ℝ) / ε ≤ 64 * (10 : ℝ) ^ 8 * L3M ^ (2 : ℕ) / ε ^ 2 := by
        have ha := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by norm_num : (0 : ℝ) ≤ 1280)) hε_pos.le
        have hb : 1280 * (5 * (10 : ℝ) ^ 6 * L3M ^ (2 : ℕ) / ε) / ε = 64 * (10 : ℝ) ^ 8 * L3M ^ (2 : ℕ) / ε ^ 2 := by ring
        linarith only [ha, hb]
      have hD2 : L3M ^ (2 : ℕ) ≤ L2M ^ (2 : ℕ) := pow_le_pow_left₀ hL3M_pos.le hL3M_le_L2M 2
      have hinv2 : (1 / ε) ^ (2 : ℕ) ≤ L2M ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hinv_ε_le 2
      have hprod : L3M ^ (2 : ℕ) / ε ^ 2 ≤ L2M ^ (4 : ℕ) := by
        rw [show L3M ^ (2 : ℕ) / ε ^ 2 = L3M ^ (2 : ℕ) * (1 / ε) ^ (2 : ℕ) by ring]
        have := mul_le_mul hD2 hinv2 (by positivity) (by positivity)
        linarith only [this, show L2M ^ (2 : ℕ) * L2M ^ (2 : ℕ) = L2M ^ (4 : ℕ) by ring]
      have h5 : 64 * (10 : ℝ) ^ 8 * L2M ^ (4 : ℕ) ≤ L2M ^ (5 : ℕ) := by
        rw [show L2M ^ (5 : ℕ) = L2M * L2M ^ (4 : ℕ) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith only [hL2M_ge15]) (by positivity)
      have hstep : 64 * (10 : ℝ) ^ 8 * L3M ^ (2 : ℕ) / ε ^ 2 ≤ 64 * (10 : ℝ) ^ 8 * L2M ^ (4 : ℕ) := by
        have := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 64 * (10 : ℝ) ^ 8)
        linarith only [this, show 64 * (10 : ℝ) ^ 8 * (L3M ^ (2 : ℕ) / ε ^ 2) = 64 * (10 : ℝ) ^ 8 * L3M ^ (2 : ℕ) / ε ^ 2 by ring]
      exact le_trans h2 (le_trans hstep h5)
    have hr_pos : 0 < (r : ℝ) := by
      have hk1 : 1 ≤ k_sc := le_max_left _ _
      have hK1 : 1 ≤ K_step := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.ceil_eq_zero.mp h0; linarith only [this, show (0 : ℝ) < 40 * (k_sc : ℝ) / ε by positivity])
      exact_mod_cast (show 0 < k_sc * (128 * K_step) by positivity)
    have hbase_pos : 0 < 16 * (r : ℝ) / η := by positivity
    have hlog_base : Real.log (16 * (r : ℝ) / η) ≤ 5 * L3M := by
      have h1 : Real.log (16 * (r : ℝ) / η) ≤ Real.log (L2M ^ (5 : ℕ)) := Real.log_le_log hbase_pos hbase_le
      rw [Real.log_pow] at h1; push_cast at h1; rwa [← hL3M_eq] at h1
    have hpow_le : (16 * (r : ℝ) / η) ^ r ≤ Real.exp (L2M / 4) := by
      rw [← Real.exp_log (pow_pos hbase_pos r), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (r : ℝ) * Real.log (16 * (r : ℝ) / η) ≤ (5 * (10 : ℝ) ^ 6 * L3M ^ (2 : ℕ) / ε) * (5 * L3M) := by
        by_cases hln : 0 ≤ Real.log (16 * (r : ℝ) / η)
        · exact mul_le_mul hr_le hlog_base hln (by positivity)
        · push Not at hln
          exact le_trans (mul_nonpos_of_nonneg_of_nonpos hr_pos.le hln.le) (by positivity)
      have heq : (5 * (10 : ℝ) ^ 6 * L3M ^ (2 : ℕ) / ε) * (5 * L3M) = L2M / 4 := by
        have hε_eq : ε = (10 : ℝ) ^ 8 * (L3M ^ (3 : ℕ) / L2M) := rfl
        rw [hε_eq]; field_simp [hL2M_pos.ne', hL3M_pos.ne']; ring
      linarith only [h1, heq]
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (L2M / 4) := Real.one_le_exp (by positivity)
    dsimp only [C_NK]; linarith only [hpow_le, h1_le_exp]
  -- **Goal 1**: `C_NK * 4 / (ε * S) ≤ ε / 200`
  have hgoal1 : C_NK * 4 / (ε * S) ≤ ε / 200 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : C_NK * 4 ≤ 8 * Real.exp (L2M / 4) := by linarith only [hCNK_le]
    have hε_lb : 1 / L2M ≤ ε := by
      rw [div_le_iff₀ hL2M_pos]
      have hD3 : (1 : ℝ) ≤ L3M ^ (3 : ℕ) := one_le_pow₀ hL3M_gt1.le
      have heq : ε * L2M = (10 : ℝ) ^ 8 * L3M ^ (3 : ℕ) := by
        have hε_eq : ε = (10 : ℝ) ^ 8 * (L3M ^ (3 : ℕ) / L2M) := rfl
        rw [hε_eq]; field_simp [hL2M_pos.ne']
      rw [heq]; linarith only [hD3]
    have hε2_lb : 1 / L2M ^ (2 : ℕ) ≤ ε ^ 2 := by
      rw [show (1 : ℝ) / L2M ^ (2 : ℕ) = (1 / L2M) ^ (2 : ℕ) by ring]
      exact pow_le_pow_left₀ (by positivity) hε_lb 2
    have hrhs_lb : Real.exp L2M / (400 * L2M ^ (2 : ℕ)) ≤ (ε / 200) * (ε * S) := by
      have hmul := mul_le_mul hε2_lb hlogM_ge (by positivity) (by positivity)
      have heq1 : (1 / L2M ^ (2 : ℕ)) * (Real.exp L2M / 2) / 200 = Real.exp L2M / (400 * L2M ^ (2 : ℕ)) := by ring
      have heq2 : ε ^ 2 * S / 200 = (ε / 200) * (ε * S) := by ring
      linarith only [hmul, heq1, heq2]
    have hcore : 8 * Real.exp (L2M / 4) ≤ Real.exp L2M / (400 * L2M ^ (2 : ℕ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsplit : Real.exp L2M = Real.exp (L2M / 4) * Real.exp (3 * L2M / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hcb := cube_div_six_le_exp_m126 (show (0 : ℝ) ≤ 3 * L2M / 4 by positivity)
      have hdom : 3200 * L2M ^ (2 : ℕ) ≤ Real.exp (3 * L2M / 4) := by
        have h1' : (3 * L2M / 4) ^ (3 : ℕ) / 6 = (27 / 384) * L2M * L2M ^ (2 : ℕ) := by ring
        have h2' : (3200 : ℝ) ≤ (27 / 384) * L2M := by linarith only [hL2M_ge15]
        have h3' := mul_le_mul_of_nonneg_right h2' (by positivity : (0 : ℝ) ≤ L2M ^ (2 : ℕ))
        linarith only [hcb, h1', h3']
      have := mul_le_mul_of_nonneg_left hdom (Real.exp_pos (L2M / 4)).le
      linarith only [this]
    linarith only [h1, hcore, hrhs_lb]
  -- Crude bounds in `S`:
  have hCNK_le_S : C_NK ≤ S := by
    have h1 : 2 * Real.exp (L2M / 4) ≤ Real.exp L2M / 2 := by
      have hsplit : Real.exp L2M = Real.exp (L2M / 4) * Real.exp (3 * L2M / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have h4 : (4 : ℝ) ≤ Real.exp (3 * L2M / 4) := by
        have := Real.add_one_le_exp (3 * L2M / 4); linarith only [this, hL2M_ge15]
      have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (L2M / 4)).le
      linarith only [this]
    exact le_trans hCNK_le (le_trans h1 hlogM_ge)
  have hK_le_S2 : (K_step : ℝ) ≤ 1230 * S ^ (2 : ℕ) := by
    have h1 : L3M / ε ≤ S ^ (2 : ℕ) := by
      rw [div_eq_mul_one_div, sq]
      exact mul_le_mul (le_trans hL3M_le_L2M hL2M_le_S) hinv_ε_S (by positivity) hS_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1230)
    linarith only [hK_step_le, h2, show 1230 * (L3M / ε) = 1230 * L3M / ε by ring]
  have hr_le_S3 : (r : ℝ) ≤ 5 * (10 : ℝ) ^ 6 * S ^ (3 : ℕ) := by
    have hD2 : L3M ^ (2 : ℕ) ≤ S ^ (2 : ℕ) := pow_le_pow_left₀ hL3M_pos.le (le_trans hL3M_le_L2M hL2M_le_S) 2
    have h1 : L3M ^ (2 : ℕ) / ε ≤ S ^ (3 : ℕ) := by
      rw [div_eq_mul_one_div, show S ^ (3 : ℕ) = S ^ (2 : ℕ) * S by ring]
      exact mul_le_mul hD2 hinv_ε_S (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5 * (10 : ℝ) ^ 6)
    linarith only [hr_le, h2, show 5 * (10 : ℝ) ^ 6 * (L3M ^ (2 : ℕ) / ε) = 5 * (10 : ℝ) ^ 6 * L3M ^ (2 : ℕ) / ε by ring]
  -- Useful lower bound on the common non-`C₀` factors of `H₀`:
  have hLsmLrem_ge1 : 1 ≤ L_sm + L_rem := by linarith only [hLsm_ge1, hLrem_nn]
  have hcommon_ge1 : 1 ≤ Real.exp (520 * G_N) * W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) *
      L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
    have a1 : 1 ≤ Real.exp (520 * G_N) := Real.one_le_exp (by positivity)
    have a2 : 1 ≤ W_mc := by linarith only [hWmc_ge2]
    have a3 : 1 ≤ (T_z : ℝ) + 1 := by linarith only [hTz1_ge2]
    have a4 : 1 ≤ L1R ^ (2 : ℕ) := one_le_pow₀ hL1R_ge1
    have a5 : 1 ≤ L1R_xy ^ (2 : ℕ) := one_le_pow₀ hL1Rxy_ge1
    have a6 : 1 ≤ (L_sm + L_rem) ^ (2 : ℕ) := one_le_pow₀ hLsmLrem_ge1
    have a7 : 1 ≤ U_poly ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hUpoly_ge2])
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le a1 a2) a3) hN1_ge1) a4) a5) a6) a7
  -- **Goal 2**: `(2 * C_NK * (r + 2) + 2) * max (log R) W_ub ≤ M_bud * H`
  have hgoal2 : (2 * C_NK * ((r : ℝ) + 2) + 2) * max (Real.log (R : ℝ)) W_ub ≤ M_bud * H := by
    rw [show M_bud * H = H / (1 / M_bud) by field_simp [hMbud_pos.ne'], le_div_iff₀ (by positivity)]
    have hCNK_r : 2 * C_NK * ((r : ℝ) + 2) + 2 ≤ 2 * (10 : ℝ) ^ 7 * S ^ (4 : ℕ) := by
      have hS3 : (1 : ℝ) ≤ S ^ (3 : ℕ) := one_le_pow₀ hS_ge1
      have hr2 : (r : ℝ) + 2 ≤ 6 * (10 : ℝ) ^ 6 * S ^ (3 : ℕ) := by linarith only [hr_le_S3, hS3]
      have h1 := mul_le_mul hCNK_le_S hr2 (by positivity) hS_pos.le
      have hS4 : (1 : ℝ) ≤ S ^ (4 : ℕ) := one_le_pow₀ hS_ge1
      linarith only [h1, hS4, show S * (6 * (10 : ℝ) ^ 6 * S ^ (3 : ℕ)) = 6 * (10 : ℝ) ^ 6 * S ^ (4 : ℕ) by ring]
    have hmax_le : max (Real.log (R : ℝ)) W_ub ≤ ((N : ℝ) + 1) * L1R := by
      refine max_le ?_ ?_
      · exact le_trans hlogR_le_L1R (le_mul_of_one_le_left (by linarith only [hL1R_ge1]) hN1_ge1)
      · exact mul_le_mul_of_nonneg_left hL1Rxy_le_L1R (by linarith only [hN1_ge1])
    have hLHS : (2 * C_NK * ((r : ℝ) + 2) + 2) * max (Real.log (R : ℝ)) W_ub * (1 / M_bud) ≤
        (10 : ℝ) ^ (12 : ℕ) * S ^ (6 : ℕ) * (((N : ℝ) + 1) * L1R) := by
      have h1 := mul_le_mul hCNK_r hmax_le (le_trans hlogR_nn (le_max_left _ _)) (by positivity)
      have h2 := mul_le_mul h1 hinv_Mbud_S2 (by positivity) (by positivity)
      have h3 : 2 * (10 : ℝ) ^ 7 * 5200 ≤ (10 : ℝ) ^ (12 : ℕ) := by norm_num
      have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ S ^ (6 : ℕ) * (((N : ℝ) + 1) * L1R) by positivity)
      linarith only [h2, h4,
        show (2 * (10 : ℝ) ^ 7 * S ^ (4 : ℕ)) * (((N : ℝ) + 1) * L1R) * (5200 * S ^ (2 : ℕ)) =
          (2 * (10 : ℝ) ^ 7 * 5200) * (S ^ (6 : ℕ) * (((N : ℝ) + 1) * L1R)) by ring]
    have hS6 : S ^ (6 : ℕ) ≤ (M_top : ℝ) ^ (20 * ε) :=
      le_trans (pow_le_pow_right₀ hS_ge1 (by norm_num : 6 ≤ 10))
        (le_trans hlogM10_le (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε_pos])))
    have h12_le_C₀ : (10 : ℝ) ^ (12 : ℕ) ≤ C₀ :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 12 ≤ 180)) hC₀_ge
    have hrest_ge : ((N : ℝ) + 1) * L1R ≤ Real.exp (520 * G_N) * W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) *
        L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
      have ha : 1 ≤ Real.exp (520 * G_N) * W_mc * ((T_z : ℝ) + 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
          (by linarith only [hWmc_ge2])) (by linarith only [hTz1_ge2])
      have hb : 1 ≤ L1R * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          hL1R_ge1 (one_le_pow₀ hL1Rxy_ge1)) (one_le_pow₀ hLsmLrem_ge1)) (one_le_pow₀ (by linarith only [hUpoly_ge2]))
      have hm := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ha hb)
        (show (0 : ℝ) ≤ ((N : ℝ) + 1) * L1R by positivity)
      linarith only [hm,
        show ((N : ℝ) + 1) * L1R * (Real.exp (520 * G_N) * W_mc * ((T_z : ℝ) + 1) *
            (L1R * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ))) =
          Real.exp (520 * G_N) * W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) *
            L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) by ring]
    have hH0_ge : (10 : ℝ) ^ (12 : ℕ) * S ^ (6 : ℕ) * (((N : ℝ) + 1) * L1R) ≤ H₀ := by
      have hm1 := mul_le_mul h12_le_C₀ hS6 (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hrest_ge (by positivity) (by positivity)
      have hre : C₀ * (M_top : ℝ) ^ (20 * ε) * (Real.exp (520 * G_N) * W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) *
          L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ)) = H₀ := by dsimp only [H₀]; ring
      rwa [hre] at hm2
    exact le_trans hLHS (le_trans hH0_ge hH_gt_H₀.le)
  -- **Goal 3**: `10^7 * K_step * r / η * S / γ ≤ H`
  have hgoal3 : 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * S / γ ≤ H := by
    have hrewrite : 10 ^ 7 * (K_step : ℝ) * (r : ℝ) / η * S / γ =
        80 * (10 : ℝ) ^ 7 * (K_step : ℝ) * (r : ℝ) * (1 / ε) * S * (1 / γ) := by
      dsimp only [η]; field_simp [hε_pos.ne', hγ_pos.ne']
    rw [hrewrite]
    have h1 : (K_step : ℝ) * (r : ℝ) ≤ 6150 * (10 : ℝ) ^ 6 * S ^ (5 : ℕ) := by
      have := mul_le_mul hK_le_S2 hr_le_S3 (Nat.cast_nonneg _) (by positivity)
      linarith only [this, show 1230 * S ^ (2 : ℕ) * (5 * (10 : ℝ) ^ 6 * S ^ (3 : ℕ)) = 6150 * (10 : ℝ) ^ 6 * S ^ (5 : ℕ) by ring]
    have h2 : (1 / ε) * S * (1 / γ) ≤ 26 * S ^ (3 : ℕ) := by
      have ha : (1 / ε) * S ≤ S ^ (2 : ℕ) := by rw [sq]; exact mul_le_mul_of_nonneg_right hinv_ε_S hS_pos.le
      have hb := mul_le_mul ha hinv_γ_S (by positivity) (by positivity)
      linarith only [hb, show S ^ (2 : ℕ) * (26 * S) = 26 * S ^ (3 : ℕ) by ring]
    have h3 : 80 * (10 : ℝ) ^ 7 * (K_step : ℝ) * (r : ℝ) * (1 / ε) * S * (1 / γ) ≤
        (10 : ℝ) ^ (21 : ℕ) * S ^ (8 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
        (by positivity : (0 : ℝ) ≤ 80 * (10 : ℝ) ^ 7)
      have hc : (80 * (10 : ℝ) ^ 7 * 6150 * (10 : ℝ) ^ 6 * 26 : ℝ) ≤ (10 : ℝ) ^ (21 : ℕ) := by norm_num
      have hc' := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ S ^ (8 : ℕ))
      linarith only [hmul, hc',
        show 80 * (10 : ℝ) ^ 7 * ((K_step : ℝ) * (r : ℝ) * ((1 / ε) * S * (1 / γ))) =
          80 * (10 : ℝ) ^ 7 * (K_step : ℝ) * (r : ℝ) * (1 / ε) * S * (1 / γ) by ring,
        show 80 * (10 : ℝ) ^ 7 * (6150 * (10 : ℝ) ^ 6 * S ^ (5 : ℕ) * (26 * S ^ (3 : ℕ))) =
          (80 * (10 : ℝ) ^ 7 * 6150 * (10 : ℝ) ^ 6 * 26) * S ^ (8 : ℕ) by ring]
    have hS8 : S ^ (8 : ℕ) ≤ (M_top : ℝ) ^ (20 * ε) :=
      le_trans (pow_le_pow_right₀ hS_ge1 (by norm_num : 8 ≤ 10))
        (le_trans hlogM10_le (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε_pos])))
    have h21_le_C₀ : (10 : ℝ) ^ (21 : ℕ) ≤ C₀ :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 21 ≤ 180)) hC₀_ge
    have hH0_ge : (10 : ℝ) ^ (21 : ℕ) * S ^ (8 : ℕ) ≤ H₀ := by
      have hm1 := mul_le_mul h21_le_C₀ hS8 (by positivity) (by positivity)
      have hm2 := le_mul_of_one_le_right (by positivity : 0 ≤ C₀ * (M_top : ℝ) ^ (20 * ε)) hcommon_ge1
      have hre : C₀ * (M_top : ℝ) ^ (20 * ε) * (Real.exp (520 * G_N) * W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) *
          L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ)) = H₀ := by dsimp only [H₀]; ring
      exact le_trans hm1 (hre ▸ hm2)
    exact le_trans h3 (le_trans hH0_ge hH_gt_H₀.le)
  -- **Goal 4**: Composite-base `B_const^k_tot`, `W_fejer`, `A_fejer`, `N_fib`, `U_cnt` bounds!
  have h2ksc_le : ((2 ^ k_sc : ℕ) : ℝ) ≤ 133124 * S ^ (2 : ℕ) := by
    have h1 : 2 ^ k_sc ≤ 2 * (⌈256 / δ⌉₊ + 1) := by
      dsimp only [k_sc]
      have hceil1 : 1 ≤ ⌈256 / δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.ceil_eq_zero.mp h0; linarith only [this, show (0 : ℝ) < 256 / δ by positivity])
      by_cases hle : 1 ≤ Nat.clog 2 (⌈256 / δ⌉₊ + 1)
      · rw [max_eq_right hle]
        have hlt := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < ⌈256 / δ⌉₊ + 1)
        rw [Nat.pred_eq_sub_one] at hlt
        have : 2 ^ Nat.clog 2 (⌈256 / δ⌉₊ + 1) = 2 * 2 ^ (Nat.clog 2 (⌈256 / δ⌉₊ + 1) - 1) := by
          rw [← _root_.pow_succ', Nat.sub_add_cancel hle]
        omega
      · push Not at hle; rw [max_eq_left (by omega)]; omega
    have h1r : ((2 ^ k_sc : ℕ) : ℝ) ≤ 2 * ((⌈256 / δ⌉₊ : ℝ) + 1) := by exact_mod_cast h1
    have h2 : 1 / ε ^ 2 ≤ S ^ (2 : ℕ) := by
      rw [show (1 : ℝ) / ε ^ 2 = (1 / ε) ^ (2 : ℕ) by ring]
      exact pow_le_pow_left₀ (by positivity) hinv_ε_S 2
    linarith only [h1r, h256_δ, h2, show 66562 / ε ^ 2 = 66562 * (1 / ε ^ 2) by ring]
  have hmblk_S2 : (m_blk : ℝ) ≤ 157440 * S ^ (2 : ℕ) := by
    dsimp only [m_blk]; push_cast; linarith only [hK_le_S2]
  have hNbuck_le : (N_buck : ℝ) ≤ (10 : ℝ) ^ 11 * S ^ (4 : ℕ) := by
    dsimp only [N_buck]; push_cast
    have h2k_cast : (2 : ℝ) ^ k_sc ≤ 133124 * S ^ (2 : ℕ) := by exact_mod_cast h2ksc_le
    have h1 := mul_le_mul h2k_cast hmblk_S2 (Nat.cast_nonneg _) (by positivity)
    have h2 : (133124 * 157440 : ℝ) ≤ (10 : ℝ) ^ 11 := by norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ S ^ (4 : ℕ))
    linarith only [h1, h3, show (133124 * S ^ (2 : ℕ)) * (157440 * S ^ (2 : ℕ)) = (133124 * 157440 : ℝ) * S ^ (4 : ℕ) by ring]
  have hMfejer_le : (M_fejer : ℝ) ≤ (10 : ℝ) ^ 24 * S ^ (8 : ℕ) := by
    dsimp only [M_fejer]; push_cast
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hNbuck_le 2
    have hpos : 0 ≤ S ^ (8 : ℕ) := by positivity
    linarith only [hsq, hpos, show ((10 : ℝ) ^ 11 * S ^ (4 : ℕ)) ^ (2 : ℕ) = (10 : ℝ) ^ 22 * S ^ (8 : ℕ) by ring]
  have hCeX_le : C_eX ≤ 3 * (10 : ℝ) ^ 5 * S ^ (4 : ℕ) := by
    dsimp only [C_eX]; rw [div_eq_mul_one_div]
    have h1 : 8 * (K_step : ℝ) * S ≤ 9840 * S ^ (3 : ℕ) := by
      have := mul_le_mul_of_nonneg_right hK_le_S2 hS_pos.le
      linarith only [this, show 1230 * S ^ (2 : ℕ) * S = 1230 * S ^ (3 : ℕ) by ring]
    have h2 := mul_le_mul h1 hinv_γ_S (by positivity) (by positivity)
    have hpos : 0 ≤ S ^ (4 : ℕ) := by positivity
    linarith only [h2, hpos, show 9840 * S ^ (3 : ℕ) * (26 * S) = 255840 * S ^ (4 : ℕ) by ring]
  have hAfejer_le : A_fejer ≤ 2 * (10 : ℝ) ^ 56 * L1R * S ^ (20 : ℕ) := by
    dsimp only [A_fejer]
    have h14 : 1 + 4 * C_eX ≤ 2 * (10 : ℝ) ^ 6 * S ^ (4 : ℕ) := by
      have hS4 : (1 : ℝ) ≤ S ^ (4 : ℕ) := one_le_pow₀ hS_ge1
      linarith only [hCeX_le, hS4]
    have hMsq : (M_fejer : ℝ) ^ (2 : ℕ) ≤ 25 * (10 : ℝ) ^ 46 * S ^ (16 : ℕ) := by
      have hMf_tight : (M_fejer : ℝ) ≤ 5 * (10 : ℝ) ^ 23 * S ^ (8 : ℕ) := by
        dsimp only [M_fejer]; push_cast
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hNbuck_le 2
        have hpos : 0 ≤ S ^ (8 : ℕ) := by positivity
        linarith only [hsq, hpos, show ((10 : ℝ) ^ 11 * S ^ (4 : ℕ)) ^ (2 : ℕ) = (10 : ℝ) ^ 22 * S ^ (8 : ℕ) by ring]
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hMf_tight 2
      linarith only [this, show (5 * (10 : ℝ) ^ 23 * S ^ (8 : ℕ)) ^ (2 : ℕ) = 25 * (10 : ℝ) ^ 46 * S ^ (16 : ℕ) by ring]
    have h3L : 3 * Real.log (R : ℝ) ≤ 3 * L1R := by linarith only [hlogR_le_L1R]
    have hCeX_nn : 0 ≤ C_eX := by dsimp only [C_eX]; positivity
    have hstep1 := mul_le_mul hMsq h14 (by linarith only [hCeX_nn]) (by positivity)
    have hstep2 := mul_le_mul hstep1 h3L (by linarith only [hlogR_nn]) (by positivity)
    have hstep3 := mul_le_mul_of_nonneg_left hstep2 (by norm_num : (0 : ℝ) ≤ 64)
    have h96 : (9600 * (10 : ℝ) ^ 52) ≤ 2 * (10 : ℝ) ^ 56 := by norm_num
    have h96' := mul_le_mul_of_nonneg_right h96 (by positivity : 0 ≤ L1R * S ^ (20 : ℕ))
    calc 64 * (M_fejer : ℝ) ^ (2 : ℕ) * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))
        = 64 * ((M_fejer : ℝ) ^ (2 : ℕ) * (1 + 4 * C_eX) * (3 * Real.log (R : ℝ))) := by ring
      _ ≤ 64 * ((25 * (10 : ℝ) ^ 46 * S ^ (16 : ℕ)) * (2 * (10 : ℝ) ^ 6 * S ^ (4 : ℕ)) * (3 * L1R)) := hstep3
      _ = (9600 * (10 : ℝ) ^ 52) * (L1R * S ^ (20 : ℕ)) := by ring
      _ ≤ (2 * (10 : ℝ) ^ 56) * (L1R * S ^ (20 : ℕ)) := h96'
      _ = 2 * (10 : ℝ) ^ 56 * L1R * S ^ (20 : ℕ) := by ring
  -- Bound `B_const`, `B_const ^ k_tot`, `k_tot * log B_const`, and `k_tot`:
  have hBconst_le : (B_const : ℝ) ≤ 1603 * W_ub := by
    dsimp only [B_const]; push_cast
    have hceil : (⌈1600 * W_ub / (ε ^ 2 * S)⌉₊ : ℝ) < 1600 * W_ub / (ε ^ 2 * S) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv : 1600 * W_ub / (ε ^ 2 * S) ≤ 1600 * W_ub :=
      div_le_self (by positivity) heps2_logM
    linarith only [hceil, hdiv, hWub_ge1]
  have hB_ge2 : (2 : ℝ) ≤ (B_const : ℝ) := by
    have : 2 ≤ B_const := by dsimp only [B_const]; omega
    exact_mod_cast this
  have hB_pos : (0 : ℝ) < (B_const : ℝ) := by linarith only [hB_ge2]
  set D_N : ℝ := log2R ((R_xy : ℝ) + 2) + Real.log ((N : ℝ) + 2)
  have hL2Rxy_gt1 : 1 < log2R ((R_xy : ℝ) + 2) := log2R_gt_one_m126 _
  have hLN_nn : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
  have hDN_gt1 : 1 < D_N := by dsimp only [D_N]; linarith only [hL2Rxy_gt1, hLN_nn]
  have hDN_le_Upoly : D_N ≤ U_poly := by
    have h1 : log2R ((R_xy : ℝ) + 2) ≤ Real.log (L_sm + L1R + 2) := by
      unfold log2R
      exact Real.log_le_log (by positivity)
        (max_le (by linarith only [hLsm_ge1, hL1R_ge1]) (by linarith only [hL1Rxy_le_L1R, hLsm_ge1]))
    have h2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have h3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
    rw [hUpoly_eq]; dsimp only [D_N]; linarith only [h1, h2, h3]
  have hlogB_le_9DN : Real.log (B_const : ℝ) ≤ 9 * D_N := by
    have harg : (B_const : ℝ) ≤ 1603 * ((N : ℝ) + 2) * max 3 L1R_xy := by
      have h1 : W_ub ≤ ((N : ℝ) + 2) * max 3 L1R_xy :=
        mul_le_mul (by linarith) (le_max_right 3 L1R_xy) (by linarith only [hL1Rxy_ge1]) (by positivity)
      linarith only [hBconst_le, h1]
    have hlog := Real.log_le_log hB_pos harg
    rw [Real.log_mul (by positivity) (lt_of_lt_of_le (by norm_num) (le_max_left 3 L1R_xy)).ne',
        Real.log_mul (by norm_num) (by positivity)] at hlog
    have hlog1603 : Real.log (1603 : ℝ) ≤ 8 := by
      have h1 : (1603 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num
      have he27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h8 := pow_le_pow_left₀ (by norm_num) he27.le 8
      rw [← Real.exp_natCast_mul] at h8; norm_num at h8
      have h2 := Real.log_le_log (by norm_num) (show (1603 : ℝ) ≤ Real.exp 8 by linarith only [h8])
      rwa [Real.log_exp] at h2
    have hmax_eq : Real.log (max 3 L1R_xy) = log2R ((R_xy : ℝ) + 2) := rfl
    rw [hmax_eq] at hlog
    dsimp only [D_N]; linarith only [hlog, hlog1603, hL2Rxy_gt1, hLN_nn]
  have hkgt_logB : (k_gt : ℝ) * Real.log (B_const : ℝ) ≤ 9 * G_N := by
    have h1 := mul_le_mul_of_nonneg_left hlogB_le_9DN (Nat.cast_nonneg (α := ℝ) k_gt)
    linarith only [h1, hkgt_DN]
  have hBkgt_le : (B_const : ℝ) ^ k_gt ≤ Real.exp (9 * G_N) := by
    rw [← Real.exp_log (pow_pos hB_pos k_gt), Real.log_pow]
    exact Real.exp_le_exp.mpr hkgt_logB
  have hBktot_le : (B_const : ℝ) ^ k_tot ≤ 1603 * L1R_xy * W_mc * Real.exp (9 * G_N) := by
    by_cases hN0 : N = 0
    · have hkt_le : k_tot ≤ 1 + k_gt := by rw [hktot_eq]; simp only [hN0, ↓reduceIte]; omega
      have h1 : (B_const : ℝ) ^ k_tot ≤ (B_const : ℝ) ^ (1 + k_gt) := pow_le_pow_right₀ (by linarith only [hB_ge2]) hkt_le
      rw [pow_add, pow_one] at h1
      have hB_N0 : (B_const : ℝ) ≤ 1603 * L1R_xy := by
        have hW0 : W_ub = L1R_xy := by dsimp only [W_ub, L1R_xy]; rw [hN0]; simp
        linarith only [hBconst_le, hW0]
      have h2 := mul_le_mul hB_N0 hBkgt_le (by positivity) (by positivity)
      have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ 1603 * L1R_xy) (by linarith only [hWmc_ge2] : 1 ≤ W_mc)
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (9 * G_N)).le
      exact le_trans h1 (le_trans h2 h4)
    · have hN1 : 1 ≤ N := by omega
      have hkt_le : k_tot ≤ (2 * K + 1) + k_gt := by rw [hktot_eq]; simp only [hN0, ↓reduceIte]; omega
      have h1 : (B_const : ℝ) ^ k_tot ≤ (B_const : ℝ) ^ ((2 * K + 1) + k_gt) :=
        pow_le_pow_right₀ (by linarith only [hB_ge2]) hkt_le
      rw [pow_add] at h1
      have hBpow_Wmc : (B_const : ℝ) ^ (2 * K + 1) ≤ W_mc :=
        B_const_pow_le_multiConeWeight_m126 hN1 (by dsimp only [W_ub] at hBconst_le; linarith only [hBconst_le])
      have h2 := mul_le_mul hBpow_Wmc hBkgt_le (by positivity) (by linarith only [hWmc_ge2])
      have h1603_ge1 : (1 : ℝ) ≤ 1603 * L1R_xy := by nlinarith only [hL1Rxy_ge1]
      have h3 := le_mul_of_one_le_left (by positivity : 0 ≤ W_mc * Real.exp (9 * G_N)) h1603_ge1
      have hre : 1603 * L1R_xy * (W_mc * Real.exp (9 * G_N)) = 1603 * L1R_xy * W_mc * Real.exp (9 * G_N) := by ring
      exact le_trans h1 (le_trans h2 (hre ▸ h3))
  have hktot_logB : (k_tot : ℝ) * Real.log (B_const : ℝ) ≤ 10 * (1 + G_N) * U_poly := by
    have hlogB_nn : 0 ≤ Real.log (B_const : ℝ) := Real.log_nonneg (by linarith only [hB_ge2])
    by_cases hN0 : N = 0
    · have hkt_le : (k_tot : ℝ) ≤ 1 + (k_gt : ℝ) := by
        have : k_tot ≤ 1 + k_gt := by rw [hktot_eq]; simp only [hN0, ↓reduceIte]; omega
        exact_mod_cast this
      have h1 := mul_le_mul_of_nonneg_right hkt_le hlogB_nn
      have h2 : Real.log (B_const : ℝ) ≤ 9 * U_poly := by linarith only [hlogB_le_9DN, hDN_le_Upoly]
      nlinarith only [h1, h2, hkgt_logB, hUpoly_ge2, hG_nn]
    · have hN1 : 1 ≤ N := by omega
      have hkt_le : (k_tot : ℝ) ≤ ((2 * K + 1 : ℕ) : ℝ) + (k_gt : ℝ) := by
        have : k_tot ≤ (2 * K + 1) + k_gt := by rw [hktot_eq]; simp only [hN0, ↓reduceIte]; omega
        exact_mod_cast this
      have h1 := mul_le_mul_of_nonneg_right hkt_le hlogB_nn
      have hBpow_Wmc : (B_const : ℝ) ^ (2 * K + 1) ≤ W_mc :=
        B_const_pow_le_multiConeWeight_m126 hN1 (by dsimp only [W_ub] at hBconst_le; linarith only [hBconst_le])
      have h2K_logB : ((2 * K + 1 : ℕ) : ℝ) * Real.log (B_const : ℝ) ≤ Real.log (W_mc + 2) := by
        have hlog := Real.log_le_log (pow_pos hB_pos (2 * K + 1)) (by linarith only [hBpow_Wmc] : (B_const : ℝ) ^ (2 * K + 1) ≤ W_mc + 2)
        rwa [Real.log_pow] at hlog
      have hlogW_le_U : Real.log (W_mc + 2) ≤ U_poly := by
        have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_ge1])
        have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
        rw [hUpoly_eq]; linarith only [a2, a3, hLN_nn]
      nlinarith only [h1, h2K_logB, hlogW_le_U, hkgt_logB, hUpoly_ge2, hG_nn]
  have hktot_le_GU : (k_tot : ℝ) ≤ (1 + G_N) * U_poly := by
    have hkt_nat : k_tot ≤ 2 * K + 1 + k_gt := by rw [hktot_eq]; split_ifs <;> omega
    have hkt_r : (k_tot : ℝ) ≤ 2 * (K : ℝ) + 1 + (k_gt : ℝ) := by exact_mod_cast hkt_nat
    have h2K_le : 2 * (K : ℝ) ≤ Real.log (W_mc + 2) := by
      have h := log_multiConeWeight_ge_K_terms K N R_xy
      have h2nn : 0 ≤ 2 * (K : ℝ) * Real.log (((N : ℝ) * Real.log ((R_xy : ℝ) + 2) + 2) + 2) := by
        refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
        have : 0 ≤ (N : ℝ) * Real.log ((R_xy : ℝ) + 2) := mul_nonneg (Nat.cast_nonneg N) (by linarith only [hL1Rxy_ge1])
        linarith only [this]
      linarith only [h, h2nn]
    have hkgt_le_G : (k_gt : ℝ) ≤ G_N := by
      have h1 : (k_gt : ℝ) * 1 ≤ (k_gt : ℝ) * D_N := mul_le_mul_of_nonneg_left hDN_gt1.le (Nat.cast_nonneg k_gt)
      linarith only [h1, hkgt_DN]
    have hlogW_le_U : Real.log (W_mc + 2) + 1 ≤ U_poly := by
      have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_ge1])
      have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
      rw [hUpoly_eq]; linarith only [a2, a3, hLN_nn]
    nlinarith only [hkt_r, h2K_le, hkgt_le_G, hlogW_le_U, hUpoly_ge2, hG_nn]
  -- Bounds on `W_fejer`, `N_fib`, `U_cnt`:
  have hWfejer_le : W_fejer ≤ 12 * S * (1 + G_N) * U_poly := by
    dsimp only [W_fejer]
    have h2e : 2 * ε * S ≤ S := by nlinarith only [hε_big, hS_pos]
    have h1GU : 1 ≤ (1 + G_N) * U_poly := by nlinarith only [hG_nn, hUpoly_ge2]
    nlinarith only [h2e, hktot_logB, hS_ge10, h1GU, hG_nn, hUpoly_ge2]
  have hWfejer_nn : 0 ≤ W_fejer := by
    dsimp only [W_fejer]
    have : 0 ≤ Real.log (B_const : ℝ) := Real.log_nonneg (by linarith only [hB_ge2])
    positivity
  have hAfejer_nn : 0 ≤ A_fejer := by
    dsimp only [A_fejer]
    have : 0 ≤ C_eX := by dsimp only [C_eX]; positivity
    positivity
  have hNfib_le : (N_fib : ℝ) ≤ (10 : ℝ) ^ (117 : ℕ) * L1R ^ (2 : ℕ) * S ^ (42 : ℕ) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ) := by
    dsimp only [N_fib]; push_cast
    have hceil : (⌈16 * (A_fejer * W_fejer) ^ 2⌉₊ : ℝ) < 16 * (A_fejer * W_fejer) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hAW : A_fejer * W_fejer ≤ 24 * (10 : ℝ) ^ 56 * L1R * S ^ (21 : ℕ) * (1 + G_N) * U_poly := by
      have h1 := mul_le_mul hAfejer_le hWfejer_le hWfejer_nn (by positivity)
      linarith only [h1, show (2 * (10 : ℝ) ^ 56 * L1R * S ^ (20 : ℕ)) * (12 * S * (1 + G_N) * U_poly) =
        24 * (10 : ℝ) ^ 56 * L1R * S ^ (21 : ℕ) * (1 + G_N) * U_poly by ring]
    have hAW2 := pow_le_pow_left₀ (mul_nonneg hAfejer_nn hWfejer_nn) hAW 2
    have hbase : 1 ≤ L1R ^ (2 : ℕ) * S ^ (42 : ℕ) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hL1R_ge1) (one_le_pow₀ hS_ge1)) (one_le_pow₀ (by linarith only [hG_nn])))
        (one_le_pow₀ (by linarith only [hUpoly_ge2]))
    have h16_aw2 : 16 * (A_fejer * W_fejer) ^ 2 ≤
        (16 * 576 * (10 : ℝ) ^ 112) * (L1R ^ (2 : ℕ) * S ^ (42 : ℕ) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ)) := by
      have h1 := mul_le_mul_of_nonneg_left hAW2 (by norm_num : (0 : ℝ) ≤ 16)
      linarith only [h1, show 16 * (24 * (10 : ℝ) ^ 56 * L1R * S ^ (21 : ℕ) * (1 + G_N) * U_poly) ^ (2 : ℕ) =
        (16 * 576 * (10 : ℝ) ^ 112) * (L1R ^ (2 : ℕ) * S ^ (42 : ℕ) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ)) by ring]
    have hc : (16 * 576 * (10 : ℝ) ^ 112 + 101 : ℝ) ≤ (10 : ℝ) ^ (117 : ℕ) := by
      have h1 : (16 * 576 * (10 : ℝ) ^ 112 + 101 : ℝ) ≤ (10 : ℝ) ^ (5 : ℕ) * (10 : ℝ) ^ (112 : ℕ) := by
        have h112 : (1 : ℝ) ≤ (10 : ℝ) ^ (112 : ℕ) := one_le_pow₀ (by norm_num)
        nlinarith only [h112]
      rwa [← pow_add] at h1
    have hfin := mul_le_mul_of_nonneg_right hc (by linarith only [hbase] : 0 ≤ L1R ^ (2 : ℕ) * S ^ (42 : ℕ) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ))
    linarith only [hceil, h16_aw2, hbase, hfin]
  have hUcnt_le : (U_cnt : ℝ) ≤ (10 : ℝ) ^ (123 : ℕ) * L1R ^ (2 : ℕ) * L1R_xy * S ^ (42 : ℕ) *
      (M_top : ℝ) ^ (2 * ε) * W_mc * Real.exp (9 * G_N) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ) := by
    dsimp only [U_cnt]; push_cast
    have hceil : (⌈32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot⌉₊ : ℝ) <
        32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 := mul_le_mul hNfib_le hBktot_le (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (M_top : ℝ) ^ (2 * ε)))
      (by norm_num : (0 : ℝ) ≤ 32)
    have hbase : 1 ≤ L1R ^ (2 : ℕ) * L1R_xy * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * W_mc *
        Real.exp (9 * G_N) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1R_ge1) hL1Rxy_ge1) (one_le_pow₀ hS_ge1))
          (Real.one_le_rpow hM_ge1 (by positivity))) (by linarith only [hWmc_ge2]))
        (Real.one_le_exp (by positivity))) (one_le_pow₀ (by linarith only [hG_nn])))
        (one_le_pow₀ (by linarith only [hUpoly_ge2]))
    have hc : 32 * 1603 * (10 : ℝ) ^ (117 : ℕ) + 3 ≤ (10 : ℝ) ^ (123 : ℕ) := by
      have h117 : (1 : ℝ) ≤ (10 : ℝ) ^ (117 : ℕ) := one_le_pow₀ (by norm_num)
      have h1' : 32 * 1603 * (10 : ℝ) ^ (117 : ℕ) + 3 ≤ (10 : ℝ) ^ (6 : ℕ) * (10 : ℝ) ^ (117 : ℕ) := by
        nlinarith only [h117]
      rwa [← pow_add] at h1'
    have hfin := mul_le_mul_of_nonneg_right hc (by linarith only [hbase] : 0 ≤ L1R ^ (2 : ℕ) * L1R_xy * S ^ (42 : ℕ) *
      (M_top : ℝ) ^ (2 * ε) * W_mc * Real.exp (9 * G_N) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ))
    linarith only [hceil, h2, hbase, hfin,
      show 32 * ((N_fib : ℝ) * (B_const : ℝ) ^ k_tot * (M_top : ℝ) ^ (2 * ε)) =
        32 * (N_fib : ℝ) * (M_top : ℝ) ^ (2 * ε) * (B_const : ℝ) ^ k_tot by ring,
      show 32 * ((10 : ℝ) ^ (117 : ℕ) * L1R ^ (2 : ℕ) * S ^ (42 : ℕ) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ) *
          (1603 * L1R_xy * W_mc * Real.exp (9 * G_N)) * (M_top : ℝ) ^ (2 * ε)) =
        (32 * 1603 * (10 : ℝ) ^ (117 : ℕ)) * (L1R ^ (2 : ℕ) * L1R_xy * S ^ (42 : ℕ) * (M_top : ℝ) ^ (2 * ε) * W_mc *
          Real.exp (9 * G_N) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ)) by ring]
  -- Now bound the two terms of Goal 4 by `(1/2) * H₀` each!
  have hS50 : S ^ (50 : ℕ) ≤ (M_top : ℝ) ^ (ε / 4) := by
    have h1 := pow_le_pow_left₀ (by positivity) hlogM10_le 5
    rw [← pow_mul, ← Real.rpow_natCast ((M_top : ℝ) ^ (ε / 20)) 5, ← Real.rpow_mul hM_pos.le] at h1
    have hexp : ε / 20 * ((5 : ℕ) : ℝ) = ε / 4 := by push_cast; ring
    rwa [hexp] at h1
  have hM3eps : (M_top : ℝ) ^ (2 * ε) * (M_top : ℝ) ^ (ε / 4) ≤ (M_top : ℝ) ^ (20 * ε) := by
    rw [← Real.rpow_add hM_pos]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith only [hε_pos])
  set Core : ℝ := (M_top : ℝ) ^ (20 * ε) * Real.exp (520 * G_N) * W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) *
    L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ)
  have hCore_nn : 0 ≤ Core := by
    have : 0 ≤ U_poly := by linarith only [hUpoly_ge2]
    have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
    dsimp only [Core]; positivity
  have hH₀_eq : H₀ = C₀ * Core := by dsimp only [H₀, Core]; ring
  have h150_le : (10 : ℝ) ^ (155 : ℕ) ≤ C₀ / 4 := by
    have h1 : (4 : ℝ) * (10 : ℝ) ^ (155 : ℕ) ≤ (10 : ℝ) ^ (25 : ℕ) * (10 : ℝ) ^ (155 : ℕ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [← pow_add, show (25 : ℕ) + 155 = 180 by rfl] at h1; linarith only [h1, hC₀_ge]
  have hterm1a : 4 * L_ab ≤ (10 : ℝ) ^ (155 : ℕ) * Core := by
    have h1 : 4 * L_ab = 16 * (Real.exp G_N * (L_sm + L_rem)) := by dsimp only [L_ab]; ring
    have h2 : Real.exp G_N * (L_sm + L_rem) ≤ Core := by
      have hexp : Real.exp G_N ≤ Real.exp (520 * G_N) := Real.exp_le_exp.mpr (by linarith only [hG_nn])
      have hsq : L_sm + L_rem ≤ (L_sm + L_rem) ^ (2 : ℕ) := le_self_pow₀ hLsmLrem_ge1 (by norm_num)
      have hrest : 1 ≤ (M_top : ℝ) ^ (20 * ε) * W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) *
          L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * U_poly ^ (3 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            (Real.one_le_rpow hM_ge1 (by positivity)) (by linarith only [hWmc_ge2])) (by linarith only [hTz1_ge2]))
            hN1_ge1) (one_le_pow₀ hL1R_ge1)) (one_le_pow₀ hL1Rxy_ge1)) (one_le_pow₀ (by linarith only [hUpoly_ge2]))
      have hm := mul_le_mul hexp hsq (by linarith only [hLsmLrem_ge1]) (Real.exp_pos _).le
      have hm2 := le_mul_of_one_le_left (by positivity : 0 ≤ Real.exp (520 * G_N) * (L_sm + L_rem) ^ (2 : ℕ)) hrest
      have hre : (M_top : ℝ) ^ (20 * ε) * W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) *
          L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * U_poly ^ (3 : ℕ) *
          (Real.exp (520 * G_N) * (L_sm + L_rem) ^ (2 : ℕ)) = Core := by dsimp only [Core]; ring
      exact le_trans hm (hre ▸ hm2)
    have h16 : (16 : ℝ) ≤ (10 : ℝ) ^ (155 : ℕ) := le_trans (by norm_num : (16 : ℝ) ≤ (10 : ℝ) ^ (2 : ℕ))
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
    rw [h1]; exact mul_le_mul h16 h2 (by positivity) (by positivity)
  have hterm1b : (4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub ≤ (10 : ℝ) ^ (155 : ℕ) * Core := by
    have hcoef1 : 4 * (M_fejer : ℝ) + 8 / δ + 2 ≤ 5 * (10 : ℝ) ^ 24 * S ^ (8 : ℕ) := by
      have h8d : 8 / δ ≤ 2080 * S ^ (2 : ℕ) := by rw [show 8 / δ = 8 * (1 / δ) by ring]; linarith only [hinv_δ_S2]
      have hS28 : S ^ (2 : ℕ) ≤ S ^ (8 : ℕ) := pow_le_pow_right₀ hS_ge1 (by norm_num)
      have h18 : (1 : ℝ) ≤ S ^ (8 : ℕ) := one_le_pow₀ hS_ge1
      linarith only [hMfejer_le, h8d, hS28, h18]
    have h1 := mul_le_mul hcoef1 hUcnt_le (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hktot_le_GU (Nat.cast_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith only [hWub_ge1] : 0 ≤ W_ub)
    have hG3 : Real.exp (9 * G_N) * (1 + G_N) ^ (3 : ℕ) ≤ 6 * Real.exp (520 * G_N) := by
      have ha := one_add_cube_le_six_exp_m126 hG_nn
      have hb := mul_le_mul_of_nonneg_left ha (Real.exp_pos (9 * G_N)).le
      have hc : Real.exp (9 * G_N) * Real.exp G_N ≤ Real.exp (520 * G_N) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hG_nn])
      linarith only [hb, hc, show Real.exp (9 * G_N) * (6 * Real.exp G_N) = 6 * (Real.exp (9 * G_N) * Real.exp G_N) by ring]
    have hMS : S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε) ≤ (M_top : ℝ) ^ (20 * ε) := by
      have := mul_le_mul_of_nonneg_right hS50 (by positivity : 0 ≤ (M_top : ℝ) ^ (2 * ε))
      linarith only [this, hM3eps, show (M_top : ℝ) ^ (ε / 4) * (M_top : ℝ) ^ (2 * ε) = (M_top : ℝ) ^ (2 * ε) * (M_top : ℝ) ^ (ε / 4) by ring]
    have hcomb := mul_le_mul hMS hG3 (by positivity) (by positivity)
    have hrest : (W_mc * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * U_poly ^ (3 : ℕ)) ≤
        W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
      have h1' : 1 ≤ ((T_z : ℝ) + 1) * (L_sm + L_rem) ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hTz1_ge2]) (one_le_pow₀ hLsmLrem_ge1)
      have hm := le_mul_of_one_le_right
        (show 0 ≤ W_mc * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * U_poly ^ (3 : ℕ) by
          have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
          have : 0 ≤ U_poly := by linarith only [hUpoly_ge2]
          positivity) h1'
      linarith only [hm,
        show W_mc * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * U_poly ^ (3 : ℕ) *
            (((T_z : ℝ) + 1) * (L_sm + L_rem) ^ (2 : ℕ)) =
          W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) by ring]
    have h4 := mul_le_mul hcomb hrest (by
      have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
      have : 0 ≤ U_poly := by linarith only [hUpoly_ge2]
      positivity) (by positivity)
    have hc : 5 * (10 : ℝ) ^ (24 : ℕ) * (10 : ℝ) ^ (123 : ℕ) * 6 ≤ (10 : ℝ) ^ (155 : ℕ) := by
      have h1' : 5 * (10 : ℝ) ^ (24 : ℕ) * (10 : ℝ) ^ (123 : ℕ) * 6 = 30 * (10 : ℝ) ^ (147 : ℕ) := by
        rw [show (147 : ℕ) = 24 + 123 by rfl, pow_add]; ring
      rw [h1']
      have h2' : (30 : ℝ) * (10 : ℝ) ^ (147 : ℕ) ≤ (10 : ℝ) ^ (8 : ℕ) * (10 : ℝ) ^ (147 : ℕ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      rwa [← pow_add] at h2'
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 5 * (10 : ℝ) ^ (24 : ℕ) * (10 : ℝ) ^ (123 : ℕ))
    have hre1 : (5 * (10 : ℝ) ^ 24 * S ^ (8 : ℕ)) *
        ((10 : ℝ) ^ (123 : ℕ) * L1R ^ (2 : ℕ) * L1R_xy * S ^ (42 : ℕ) *
          (M_top : ℝ) ^ (2 * ε) * W_mc * Real.exp (9 * G_N) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ)) *
        ((1 + G_N) * U_poly) * W_ub =
        (5 * (10 : ℝ) ^ (24 : ℕ) * (10 : ℝ) ^ (123 : ℕ)) *
          ((S ^ (50 : ℕ) * (M_top : ℝ) ^ (2 * ε)) * (Real.exp (9 * G_N) * (1 + G_N) ^ (3 : ℕ)) *
            (W_mc * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * U_poly ^ (3 : ℕ))) := by dsimp only [W_ub]; ring
    have hre2 : (5 * (10 : ℝ) ^ (24 : ℕ) * (10 : ℝ) ^ (123 : ℕ)) *
        ((M_top : ℝ) ^ (20 * ε) * (6 * Real.exp (520 * G_N)) *
          (W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ))) =
        (5 * (10 : ℝ) ^ (24 : ℕ) * (10 : ℝ) ^ (123 : ℕ) * 6) * Core := by dsimp only [Core]; ring
    rw [hre1] at h3
    rw [hre2] at h5
    exact le_trans h3 (le_trans h5 (mul_le_mul_of_nonneg_right hc hCore_nn))
  have hterm2 : ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * S)) + 2) * L_ab / M_bud ≤ (10 : ℝ) ^ (155 : ℕ) * Core := by
    have h1_epsS : 1 ≤ ε * S := by
      have h1 : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_big]
      nlinarith only [heps2_logM, h1, hS_pos]
    have hdiv_le : 8 * (k_tot : ℝ) * W_ub / (ε * S) ≤ 8 * (k_tot : ℝ) * W_ub :=
      div_le_self (by positivity) h1_epsS
    have hU2 : (2 : ℝ) ≤ (U_cnt : ℝ) := by
      have : 2 ≤ U_cnt := by dsimp only [U_cnt]; omega
      exact_mod_cast this
    have hkW_ge1 : 1 ≤ (U_cnt : ℝ) * (k_tot : ℝ) * W_ub := by
      have hk1 : (1 : ℝ) ≤ (k_tot : ℝ) := by exact_mod_cast hktot_ge1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hU2]) hk1) hWub_ge1
    have hbrack : (U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * S)) + 2 ≤ 10 * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub := by
      have h1 := mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg (α := ℝ) U_cnt)
      linarith only [h1, hkW_ge1, show (U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub) = 8 * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub by ring]
    have hLab_nn : 0 ≤ L_ab := by dsimp only [L_ab]; positivity
    have hstep1 : ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * S)) + 2) * L_ab / M_bud ≤
        (10 * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub) * L_ab * (5200 * S ^ (2 : ℕ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hbrack hLab_nn) hinv_Mbud_S2 (by positivity) (by positivity)
    have h1 := mul_le_mul hUcnt_le hktot_le_GU (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ W_ub * L_ab * (5200 * S ^ (2 : ℕ))))
      (by norm_num : (0 : ℝ) ≤ 10)
    have hS44 : S ^ (44 : ℕ) ≤ S ^ (50 : ℕ) := pow_le_pow_right₀ hS_ge1 (by norm_num)
    have hMS : S ^ (44 : ℕ) * (M_top : ℝ) ^ (2 * ε) ≤ (M_top : ℝ) ^ (20 * ε) := by
      have := mul_le_mul_of_nonneg_right (le_trans hS44 hS50) (by positivity : 0 ≤ (M_top : ℝ) ^ (2 * ε))
      linarith only [this, hM3eps, show (M_top : ℝ) ^ (ε / 4) * (M_top : ℝ) ^ (2 * ε) = (M_top : ℝ) ^ (2 * ε) * (M_top : ℝ) ^ (ε / 4) by ring]
    have hG3 : Real.exp (9 * G_N) * Real.exp G_N * (1 + G_N) ^ (3 : ℕ) ≤ 6 * Real.exp (520 * G_N) := by
      have ha := one_add_cube_le_six_exp_m126 hG_nn
      have hb := mul_le_mul_of_nonneg_left ha (mul_nonneg (Real.exp_pos (9 * G_N)).le (Real.exp_pos G_N).le)
      have hc : Real.exp (9 * G_N) * Real.exp G_N * Real.exp G_N ≤ Real.exp (520 * G_N) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hG_nn])
      linarith only [hb, hc, show Real.exp (9 * G_N) * Real.exp G_N * (6 * Real.exp G_N) =
        6 * (Real.exp (9 * G_N) * Real.exp G_N * Real.exp G_N) by ring]
    have hcomb := mul_le_mul hMS hG3 (by positivity) (by positivity)
    have hrest : W_mc * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) * U_poly ^ (3 : ℕ) ≤
        W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
      have h1' : 1 ≤ ((T_z : ℝ) + 1) * (L_sm + L_rem) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hTz1_ge2]) hLsmLrem_ge1
      have hm := le_mul_of_one_le_right
        (show 0 ≤ W_mc * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) * U_poly ^ (3 : ℕ) by
          have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
          have : 0 ≤ U_poly := by linarith only [hUpoly_ge2]
          positivity) h1'
      linarith only [hm,
        show W_mc * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) * U_poly ^ (3 : ℕ) *
            (((T_z : ℝ) + 1) * (L_sm + L_rem)) =
          W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) by ring]
    have h4 := mul_le_mul hcomb hrest (by
      have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
      have : 0 ≤ U_poly := by linarith only [hUpoly_ge2]
      positivity) (by positivity)
    have hc : 10 * 4 * 5200 * (10 : ℝ) ^ (123 : ℕ) * 6 ≤ (10 : ℝ) ^ (155 : ℕ) := by
      have h1' : 10 * 4 * 5200 * (10 : ℝ) ^ (123 : ℕ) * 6 = 1248000 * (10 : ℝ) ^ (123 : ℕ) := by ring
      rw [h1']
      have h2' : (1248000 : ℝ) * (10 : ℝ) ^ (123 : ℕ) ≤ (10 : ℝ) ^ (32 : ℕ) * (10 : ℝ) ^ (123 : ℕ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      rwa [← pow_add] at h2'
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 10 * 4 * 5200 * (10 : ℝ) ^ (123 : ℕ))
    have hre0 : 10 * ((U_cnt : ℝ) * (k_tot : ℝ) * (W_ub * L_ab * (5200 * S ^ (2 : ℕ)))) =
        (10 * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub) * L_ab * (5200 * S ^ (2 : ℕ)) := by ring
    have hre1 : 10 * (((10 : ℝ) ^ (123 : ℕ) * L1R ^ (2 : ℕ) * L1R_xy * S ^ (42 : ℕ) *
        (M_top : ℝ) ^ (2 * ε) * W_mc * Real.exp (9 * G_N) * (1 + G_N) ^ (2 : ℕ) * U_poly ^ (2 : ℕ)) *
        ((1 + G_N) * U_poly) * (W_ub * L_ab * (5200 * S ^ (2 : ℕ)))) =
        (10 * 4 * 5200 * (10 : ℝ) ^ (123 : ℕ)) *
          ((S ^ (44 : ℕ) * (M_top : ℝ) ^ (2 * ε)) * (Real.exp (9 * G_N) * Real.exp G_N * (1 + G_N) ^ (3 : ℕ)) *
            (W_mc * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) * U_poly ^ (3 : ℕ))) := by
      dsimp only [W_ub, L_ab]; ring
    have hre2 : (10 * 4 * 5200 * (10 : ℝ) ^ (123 : ℕ)) *
        ((M_top : ℝ) ^ (20 * ε) * (6 * Real.exp (520 * G_N)) *
          (W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ))) =
        (10 * 4 * 5200 * (10 : ℝ) ^ (123 : ℕ) * 6) * Core := by dsimp only [Core]; ring
    rw [hre0, hre1] at h2
    rw [hre2] at h5
    exact le_trans hstep1 (le_trans h2 (le_trans h5 (mul_le_mul_of_nonneg_right hc hCore_nn)))
  have hgoal4 : max (4 * L_ab) ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub) +
      ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * S)) + 2) * L_ab / M_bud < H := by
    have hmax := max_le hterm1a hterm1b
    have hsum : max (4 * L_ab) ((4 * (M_fejer : ℝ) + 8 / δ + 2) * (U_cnt : ℝ) * (k_tot : ℝ) * W_ub) +
        ((U_cnt : ℝ) * (8 * (k_tot : ℝ) * W_ub / (ε * S)) + 2) * L_ab / M_bud ≤ 2 * (10 : ℝ) ^ (155 : ℕ) * Core := by
      linarith only [hmax, hterm2]
    have hle_H0 : 2 * (10 : ℝ) ^ (155 : ℕ) * Core ≤ H₀ := by
      rw [hH₀_eq]
      have h2 : 2 * (10 : ℝ) ^ (155 : ℕ) ≤ C₀ := by linarith only [h150_le, show (0 : ℝ) ≤ (10 : ℝ) ^ (155 : ℕ) by positivity]
      exact mul_le_mul_of_nonneg_right h2 hCore_nn
    exact lt_of_le_of_lt (le_trans hsum hle_H0) hH_gt_H₀
  exact ⟨hgoal1, hgoal2, hgoal3, hgoal4⟩

private lemma thm126_4_caseA_boot_m126
    {H B200 C₀ W_mc G_N L_sm L_rem U_poly exp_EM Tz1 N1 L1R L1R_xy : ℝ}
    (hB200_ge1 : 1 ≤ B200) (hB200_le_80 : B200 ≤ (10 : ℝ) ^ (80 : ℕ)) (hlogB200 : Real.log B200 ≤ 200)
    (hC₀_pos : 0 < C₀) (hC₀_ge180 : (10 : ℝ) ^ (180 : ℕ) ≤ C₀)
    (hWmc_ge2 : 2 ≤ W_mc) (hGN_nn : 0 ≤ G_N) (hLsmLrem_ge1 : 1 ≤ L_sm + L_rem) (hUpoly_ge2 : 2 ≤ U_poly)
    (hlogWmc_le_U : Real.log (W_mc + 2) ≤ U_poly)
    (hlogLsmLrem_le_U : Real.log (L_sm + L_rem + 2) ≤ U_poly)
    (hrest : 1 ≤ exp_EM * Tz1 * N1 * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ))
    (hH_bd : H ≤ 400 * B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) *
      (Real.log (1 * H + 2) + 2 * U_poly) ^ (3 : ℕ)) :
    H ≤ C₀ * exp_EM * Real.exp (520 * G_N) * W_mc * Tz1 * N1 *
      L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
  set A_a : ℝ := 400 * B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ)
  have hAa_ge2 : 2 ≤ A_a := by
    have h1 : 1 ≤ B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        hB200_ge1 (by linarith only [hWmc_ge2])) (Real.one_le_exp (by positivity))) (one_le_pow₀ hLsmLrem_ge1)
    dsimp only [A_a]; nlinarith only [h1]
  have hboot := universal_log_cube_bootstrap_m126 (by linarith only [hAa_ge2]) le_rfl (by linarith only [hUpoly_ge2]) hH_bd
  have hlogAa : Real.log (1 * A_a + 2) ≤ 480 * G_N + Real.log (W_mc + 2) + 2 * Real.log (L_sm + L_rem + 2) + 215 := by
    rw [one_mul]
    have harg : A_a + 2 ≤ 800 * B200 * Real.exp (480 * G_N) * (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) := by
      have hL2 : (L_sm + L_rem) ^ (2 : ℕ) ≤ (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hLsmLrem_ge1]) (by linarith) 2
      have hWL : W_mc * (L_sm + L_rem) ^ (2 : ℕ) ≤ (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        mul_le_mul (by linarith) hL2 (sq_nonneg _) (by linarith only [hWmc_ge2])
      have hpre1 : 1 ≤ B200 * Real.exp (480 * G_N) := one_le_mul_of_one_le_of_one_le hB200_ge1 (Real.one_le_exp (by positivity))
      have hpre_nn : 0 ≤ B200 * Real.exp (480 * G_N) := by linarith only [hpre1]
      have hrest1 : 1 ≤ (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hWmc_ge2]) (one_le_pow₀ (by linarith only [hLsmLrem_ge1]))
      have hm := mul_le_mul_of_nonneg_left hWL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 400) hpre_nn)
      have hprod1 : 1 ≤ B200 * Real.exp (480 * G_N) * ((W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ)) :=
        one_le_mul_of_one_le_of_one_le hpre1 hrest1
      have hre1 : ∀ (a b c d e : ℝ), a * b * c * d * e = a * (b * d) * (c * e) := fun _ _ _ _ _ => by ring
      have hre2 : ∀ (a b c d e : ℝ), a * b * c * d * e = a * (b * c * (d * e)) := fun _ _ _ _ _ => by ring
      dsimp only [A_a]; rw [hre1, hre2]; linarith only [hm, hprod1]
    have hBpos : 0 < B200 := by linarith only [hB200_ge1]
    have hW2p : 0 < W_mc + 2 := by linarith only [hWmc_ge2]
    have hL2p : 0 < L_sm + L_rem + 2 := by linarith only [hLsmLrem_ge1]
    have hlog := Real.log_le_log (by linarith only [hAa_ge2]) harg
    rw [Real.log_mul (mul_pos (mul_pos (mul_pos (by norm_num) hBpos) (Real.exp_pos _)) hW2p).ne' (pow_pos hL2p 2).ne',
        Real.log_mul (mul_pos (mul_pos (by norm_num) hBpos) (Real.exp_pos _)).ne' hW2p.ne',
        Real.log_mul (mul_pos (by norm_num) hBpos).ne' (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) hBpos.ne', Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    have hlog800 : Real.log (800 : ℝ) ≤ 10 := by
      have h1 : (800 : ℝ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
      have h2 := Real.log_le_log (by norm_num) h1
      rw [Real.log_pow] at h2; push_cast at h2; linarith only [h2, log_two_le_one_m126]
    linarith only [hlog, hlog800, hlogB200]
  have hUC_le : Real.log (1 * A_a + 2) + 2 * U_poly ≤ 250 * (1 + G_N) * U_poly := by
    have h1 : Real.log (1 * A_a + 2) + 2 * U_poly ≤ 480 * G_N + 5 * U_poly + 215 := by
      linarith only [hlogAa, hlogWmc_le_U, hlogLsmLrem_le_U]
    nlinarith only [h1, hUpoly_ge2, hGN_nn]
  have hUC_nn : 0 ≤ Real.log (1 * A_a + 2) + 2 * U_poly := by
    have := Real.log_nonneg (by linarith only [hAa_ge2] : 1 ≤ 1 * A_a + 2)
    linarith only [this, hUpoly_ge2]
  have hUC3 : (Real.log (1 * A_a + 2) + 2 * U_poly) ^ (3 : ℕ) ≤ (250 : ℝ) ^ (3 : ℕ) * 6 * Real.exp G_N * U_poly ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hUC_nn hUC_le 3
    rw [mul_pow, mul_pow] at h1
    have h2 := one_add_cube_le_six_exp_m126 hGN_nn
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (250 : ℝ) ^ (3 : ℕ)))
      (pow_nonneg (by linarith only [hUpoly_ge2] : 0 ≤ U_poly) 3)
    have hre : ∀ (a b c d : ℝ), a * (b * c) * d = a * b * c * d := fun _ _ _ _ => by ring
    rw [hre] at hm
    exact le_trans h1 hm
  have h1 := le_trans hboot (mul_le_mul_of_nonneg_left hUC3 (mul_nonneg (by positivity) (by linarith only [hAa_ge2])))
  have hc : (2 : ℝ) ^ (20 : ℕ) * 400 * B200 * (250 : ℝ) ^ (3 : ℕ) * 6 ≤ C₀ := by
    have ha : (2 : ℝ) ^ (20 : ℕ) * 400 * (250 : ℝ) ^ (3 : ℕ) * 6 ≤ (10 : ℝ) ^ (20 : ℕ) := by norm_num
    have hb := mul_le_mul ha hB200_le_80 (by linarith only [hB200_ge1]) (by positivity)
    rw [← pow_add] at hb
    have hc' : (10 : ℝ) ^ (20 + 80 : ℕ) ≤ C₀ :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 20 + 80 ≤ 180)) hC₀_ge180
    have hre : (2 : ℝ) ^ (20 : ℕ) * 400 * B200 * (250 : ℝ) ^ (3 : ℕ) * 6 =
        ((2 : ℝ) ^ (20 : ℕ) * 400 * (250 : ℝ) ^ (3 : ℕ) * 6) * B200 := by ring
    rw [hre]; exact le_trans hb hc'
  have hexp : Real.exp (480 * G_N) * Real.exp G_N ≤ Real.exp (520 * G_N) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hGN_nn])
  have hm1 := mul_le_mul hc hexp (by positivity) hC₀_pos.le
  have hm2 := mul_le_mul_of_nonneg_right hm1
    (show 0 ≤ W_mc * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) by
      have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
      have : 0 ≤ U_poly := by linarith only [hUpoly_ge2]
      positivity)
  have hm3 := le_mul_of_one_le_right
    (show 0 ≤ C₀ * Real.exp (520 * G_N) * (W_mc * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ)) by
      have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
      have : 0 ≤ U_poly := by linarith only [hUpoly_ge2]
      positivity) hrest
  have hre1 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℝ),
      a1 * (a2 * a3 * a4 * a5 * a6) * (a7 * a8 * a9 * a10) =
      (a1 * a2 * a3 * a7 * a8) * (a5 * a9) * (a4 * a6 * a10) := fun _ _ _ _ _ _ _ _ _ _ => by ring
  have hre2 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℝ),
      a1 * a2 * (a3 * a4 * a5) * (a6 * a7 * a8 * a9 * a10) =
      a1 * a6 * a2 * a3 * a7 * a8 * a9 * a10 * a4 * a5 := fun _ _ _ _ _ _ _ _ _ _ => by ring
  dsimp only [A_a] at h1; rw [hre1] at h1; rw [hre2] at hm3
  exact le_trans h1 (le_trans hm2 hm3)

private lemma thm126_4_regimeB1_boot_m126
    {H B200 C₀ M_z W_mc G_N L_sm L_rem U_poly exp_EM Tz1 N1 L1R L1R_xy : ℝ}
    (hB200_ge1 : 1 ≤ B200) (hB200_le_80 : B200 ≤ (10 : ℝ) ^ (80 : ℕ)) (hlogB200 : Real.log B200 ≤ 200)
    (hC₀_pos : 0 < C₀) (hC₀_ge180 : (10 : ℝ) ^ (180 : ℕ) ≤ C₀)
    (hMz_r2 : 2 ≤ M_z) (hWmc_ge2 : 2 ≤ W_mc) (hGN_nn : 0 ≤ G_N)
    (hLsmLrem_ge1 : 1 ≤ L_sm + L_rem) (hUpoly_ge2 : 2 ≤ U_poly)
    (hlogWmc_le_U : Real.log (W_mc + 2) ≤ U_poly)
    (hlogLsmLrem_le_U : Real.log (L_sm + L_rem + 2) ≤ U_poly)
    (hMz2_le_exp : M_z ^ (2 : ℕ) ≤ exp_EM)
    (hrest : 1 ≤ Tz1 * N1 * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ))
    (hH_bd : H ≤ 2 * B200 * M_z * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) *
      (Real.log (1 * H + 2) + (Real.log (M_z + 2) + 2 * U_poly)) ^ (3 : ℕ)) :
    H ≤ C₀ * exp_EM * Real.exp (520 * G_N) * W_mc * Tz1 * N1 *
      L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
  set A_1 : ℝ := 2 * B200 * M_z * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ)
  set C₂_1 : ℝ := Real.log (M_z + 2) + 2 * U_poly
  have hA1_ge2 : 2 ≤ A_1 := by
    have h1 : 1 ≤ B200 * M_z * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hB200_ge1 (by linarith only [hMz_r2])) (by linarith only [hWmc_ge2]))
        (Real.one_le_exp (by positivity))) (one_le_pow₀ hLsmLrem_ge1)
    dsimp only [A_1]; nlinarith only [h1]
  have hlogMz2_nn : 0 ≤ Real.log (M_z + 2) := log_add_two_nonneg_m126 (by linarith only [hMz_r2])
  have hC21_ge2 : 2 ≤ C₂_1 := by dsimp only [C₂_1]; linarith only [hlogMz2_nn, hUpoly_ge2]
  have hboot := universal_log_cube_bootstrap_m126 (by linarith only [hA1_ge2]) le_rfl (by linarith only [hC21_ge2]) hH_bd
  have hlogA1 : Real.log (1 * A_1 + 2) ≤ 480 * G_N + Real.log (M_z + 2) +
      Real.log (W_mc + 2) + 2 * Real.log (L_sm + L_rem + 2) + 205 := by
    rw [one_mul]
    have harg : A_1 + 2 ≤ 4 * B200 * Real.exp (480 * G_N) * (M_z + 2) * (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) := by
      have hL2 : (L_sm + L_rem) ^ (2 : ℕ) ≤ (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hLsmLrem_ge1]) (by linarith) 2
      have hMWL : M_z * W_mc * (L_sm + L_rem) ^ (2 : ℕ) ≤ (M_z + 2) * (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith only [hWmc_ge2]) (by linarith only [hMz_r2]))
          hL2 (sq_nonneg _) (mul_nonneg (by linarith only [hMz_r2]) (by linarith only [hWmc_ge2]))
      have hpre1 : 1 ≤ B200 * Real.exp (480 * G_N) := one_le_mul_of_one_le_of_one_le hB200_ge1 (Real.one_le_exp (by positivity))
      have hpre_nn : 0 ≤ B200 * Real.exp (480 * G_N) := by linarith only [hpre1]
      have hrest1 : 1 ≤ (M_z + 2) * (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hMz_r2]) (by linarith only [hWmc_ge2]))
          (one_le_pow₀ (by linarith only [hLsmLrem_ge1]))
      have hm := mul_le_mul_of_nonneg_left hMWL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpre_nn)
      have hprod1 := one_le_mul_of_one_le_of_one_le hpre1 hrest1
      have hre1 : ∀ (a b c d e f : ℝ), a * b * c * d * e * f = a * (b * e) * (c * d * f) :=
        fun _ _ _ _ _ _ => by ring
      have hre2 : ∀ (a b c d e f : ℝ), a * b * c * d * e * f = a * (b * c * (d * e * f)) :=
        fun _ _ _ _ _ _ => by ring
      dsimp only [A_1]; rw [hre1, hre2]; linarith only [hm, hprod1]
    have hBpos : 0 < B200 := by linarith only [hB200_ge1]
    have hM2p : 0 < M_z + 2 := by linarith only [hMz_r2]
    have hW2p : 0 < W_mc + 2 := by linarith only [hWmc_ge2]
    have hL2p : 0 < L_sm + L_rem + 2 := by linarith only [hLsmLrem_ge1]
    have hlog := Real.log_le_log (by linarith only [hA1_ge2]) harg
    rw [Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hBpos) (Real.exp_pos _)) hM2p) hW2p).ne' (pow_pos hL2p 2).ne',
        Real.log_mul (mul_pos (mul_pos (mul_pos (by norm_num) hBpos) (Real.exp_pos _)) hM2p).ne' hW2p.ne',
        Real.log_mul (mul_pos (mul_pos (by norm_num) hBpos) (Real.exp_pos _)).ne' hM2p.ne',
        Real.log_mul (mul_pos (by norm_num) hBpos).ne' (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) hBpos.ne', Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    linarith only [hlog, log_four_le_two_m126, hlogB200]
  have hUC_le : Real.log (1 * A_1 + 2) + C₂_1 ≤ 250 * (Real.log (M_z + 2) + 1) * (1 + G_N) * U_poly := by
    have h1 : Real.log (1 * A_1 + 2) + C₂_1 ≤ 2 * Real.log (M_z + 2) + 480 * G_N + 5 * U_poly + 205 := by
      dsimp only [C₂_1]; linarith only [hlogA1, hlogWmc_le_U, hlogLsmLrem_le_U]
    have hGU_ge2 : 2 ≤ (1 + G_N) * U_poly := by nlinarith only [hGN_nn, hUpoly_ge2]
    have hM_ge1 : 1 ≤ Real.log (M_z + 2) + 1 := by linarith only [hlogMz2_nn]
    have hprod : 2 * Real.log (M_z + 2) + 480 * G_N + 5 * U_poly + 205 ≤
        250 * (Real.log (M_z + 2) + 1) * ((1 + G_N) * U_poly) := by
      have ha : 2 * Real.log (M_z + 2) ≤ (Real.log (M_z + 2) + 1) * ((1 + G_N) * U_poly) := by
        nlinarith only [hlogMz2_nn, hGU_ge2]
      have hb : 480 * G_N + 5 * U_poly + 205 ≤ 249 * ((1 + G_N) * U_poly) := by
        nlinarith only [hGN_nn, hUpoly_ge2]
      nlinarith only [ha, hb, hM_ge1, hGU_ge2]
    linarith only [h1, hprod,
      show 250 * (Real.log (M_z + 2) + 1) * (1 + G_N) * U_poly =
        250 * (Real.log (M_z + 2) + 1) * ((1 + G_N) * U_poly) by ring]
  have hUC_nn : 0 ≤ Real.log (1 * A_1 + 2) + C₂_1 := by
    have := Real.log_nonneg (by linarith only [hA1_ge2] : 1 ≤ 1 * A_1 + 2)
    linarith only [this, hC21_ge2]
  have hlogM_cb : (Real.log (M_z + 2) + 1) ^ (3 : ℕ) ≤ 128 * M_z := by
    have hpos : 0 < M_z + 2 := by linarith only [hMz_r2]
    have h1 : Real.log (M_z + 2) + 1 ≤ 4 * (M_z + 2) ^ ((1 : ℝ) / 3) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 3))
      rw [Real.log_rpow hpos] at hsub
      have hpow1 : 1 ≤ (M_z + 2) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith only [hMz_r2]) (by norm_num)
      linarith only [hsub, hpow1]
    have h3 := pow_le_pow_left₀ (by linarith only [hlogMz2_nn]) h1 3
    rw [mul_pow, ← Real.rpow_natCast ((M_z + 2) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hpos.le] at h3
    norm_num at h3
    linarith only [h3, hMz_r2]
  have hUC3 : (Real.log (1 * A_1 + 2) + C₂_1) ^ (3 : ℕ) ≤
      (250 : ℝ) ^ (3 : ℕ) * 128 * 6 * M_z * Real.exp G_N * U_poly ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hUC_nn hUC_le 3
    rw [mul_pow, mul_pow, mul_pow] at h1
    have h2 := mul_le_mul hlogM_cb (one_add_cube_le_six_exp_m126 hGN_nn) (by positivity)
      (mul_nonneg (by norm_num) (by linarith only [hMz_r2]))
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (250 : ℝ) ^ (3 : ℕ)))
      (pow_nonneg (by linarith only [hUpoly_ge2] : 0 ≤ U_poly) 3)
    have hre1 : ∀ (a b c d : ℝ), a * b * c * d = a * (b * c) * d := fun _ _ _ _ => by ring
    have hre2 : ∀ (a b c d e f : ℝ), a * (b * c * (d * e)) * f = a * b * d * c * e * f := fun _ _ _ _ _ _ => by ring
    rw [hre1] at h1; rw [hre2] at hm
    exact le_trans h1 hm
  have h1 := le_trans hboot (mul_le_mul_of_nonneg_left hUC3 (mul_nonneg (by positivity) (by linarith only [hA1_ge2])))
  have hc : (2 : ℝ) ^ (20 : ℕ) * 2 * B200 * (250 : ℝ) ^ (3 : ℕ) * 128 * 6 ≤ C₀ := by
    have ha : (2 : ℝ) ^ (20 : ℕ) * 2 * (250 : ℝ) ^ (3 : ℕ) * 128 * 6 ≤ (10 : ℝ) ^ (20 : ℕ) := by norm_num
    have hb := mul_le_mul ha hB200_le_80 (by linarith only [hB200_ge1]) (by positivity)
    rw [← pow_add] at hb
    have hc' : (10 : ℝ) ^ (20 + 80 : ℕ) ≤ C₀ :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 20 + 80 ≤ 180)) hC₀_ge180
    have hre : (2 : ℝ) ^ (20 : ℕ) * 2 * B200 * (250 : ℝ) ^ (3 : ℕ) * 128 * 6 =
        ((2 : ℝ) ^ (20 : ℕ) * 2 * (250 : ℝ) ^ (3 : ℕ) * 128 * 6) * B200 := by ring
    rw [hre]; exact le_trans hb hc'
  have hexp : Real.exp (480 * G_N) * Real.exp G_N ≤ Real.exp (520 * G_N) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hGN_nn])
  have hexp_EM_nn : 0 ≤ exp_EM := le_trans (sq_nonneg M_z) hMz2_le_exp
  have hm1 := mul_le_mul (mul_le_mul hc hMz2_le_exp (sq_nonneg _) hC₀_pos.le) hexp (by positivity)
    (mul_nonneg hC₀_pos.le hexp_EM_nn)
  have hm2 := mul_le_mul_of_nonneg_right hm1
    (show 0 ≤ W_mc * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) by
      have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
      have : 0 ≤ U_poly := by linarith only [hUpoly_ge2]
      positivity)
  have hm3 := le_mul_of_one_le_right
    (show 0 ≤ C₀ * exp_EM * Real.exp (520 * G_N) * (W_mc * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ)) by
      have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
      have : 0 ≤ U_poly := by linarith only [hUpoly_ge2]
      positivity) hrest
  have hre1 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℝ),
      a1 * (a2 * a3 * a4 * a5 * a6 * a7) * (a8 * a9 * a10 * a4 * a11 * a12) =
      (a1 * a2 * a3 * a8 * a9 * a10) * a4 ^ (2 : ℕ) * (a6 * a11) * (a5 * a7 * a12) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ => by ring
  have hre2 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℝ),
      a1 * a2 * a3 * (a4 * a5 * a6) * (a7 * a8 * a9 * a10) =
      a1 * a2 * a3 * a4 * a7 * a8 * a9 * a10 * a5 * a6 :=
    fun _ _ _ _ _ _ _ _ _ _ => by ring
  dsimp only [A_1] at h1; rw [hre1] at h1; rw [hre2] at hm3
  exact le_trans h1 (le_trans hm2 hm3)

private lemma thm126_4_regimeB2a_boot_m126
    {H B200 C₀ L1R M_z ε W_mc G_N L_sm L_rem U_poly exp_EM Tz1 N1 L1R_xy : ℝ}
    (hB200_ge1 : 1 ≤ B200) (hB200_le_80 : B200 ≤ (10 : ℝ) ^ (80 : ℕ)) (hlogB200 : Real.log B200 ≤ 200)
    (hC₀_pos : 0 < C₀) (hC₀_ge180 : (10 : ℝ) ^ (180 : ℕ) ≤ C₀)
    (hL1R_ge1 : 1 ≤ L1R) (hMz_r2 : 2 ≤ M_z) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10)
    (hWmc_ge2 : 2 ≤ W_mc) (hGN_nn : 0 ≤ G_N)
    (hLsmLrem_ge1 : 1 ≤ L_sm + L_rem) (hUpoly_ge2 : 2 ≤ U_poly)
    (hlogL1R_le_U : Real.log (L1R + 2) ≤ U_poly)
    (hlogWmc_le_U : Real.log (W_mc + 2) ≤ U_poly)
    (hlogLsmLrem_le_U : Real.log (L_sm + L_rem + 2) ≤ U_poly)
    (hS_ge2 : 2 ≤ Real.log M_z)
    (hlogM10_le : (Real.log M_z) ^ (10 : ℕ) ≤ M_z ^ (ε / 20))
    (hM20_le_exp : M_z ^ (20 * ε) ≤ exp_EM)
    (hrest : L1R ≤ Tz1 * N1 * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ))
    (hH_bd : H ≤ 10 * L1R * M_z ^ (ε / 2) * B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) *
      (Real.log (1 * H + 2) + (Real.log (M_z + 2) + 2 * U_poly)) ^ (3 : ℕ)) :
    H ≤ C₀ * exp_EM * Real.exp (520 * G_N) * W_mc * Tz1 * N1 *
      L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
  have hM_pos : 0 < M_z := by linarith only [hMz_r2]
  have hMz_ge1 : 1 ≤ M_z := by linarith only [hMz_r2]
  set A_2a : ℝ := 10 * L1R * M_z ^ (ε / 2) * B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ)
  set C₂_2a : ℝ := Real.log (M_z + 2) + 2 * U_poly
  have hA2a_ge2 : 2 ≤ A_2a := by
    have h1 : 1 ≤ L1R * M_z ^ (ε / 2) * B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1R_ge1
          (Real.one_le_rpow hMz_ge1 (by positivity))) hB200_ge1) (by linarith only [hWmc_ge2]))
        (Real.one_le_exp (by positivity))) (one_le_pow₀ hLsmLrem_ge1)
    dsimp only [A_2a]; nlinarith only [h1]
  have hlogMz2_nn : 0 ≤ Real.log (M_z + 2) := log_add_two_nonneg_m126 hM_pos.le
  have hC2a_ge2 : 2 ≤ C₂_2a := by dsimp only [C₂_2a]; linarith only [hlogMz2_nn, hUpoly_ge2]
  have hboot := universal_log_cube_bootstrap_m126 (by linarith only [hA2a_ge2]) le_rfl (by linarith only [hC2a_ge2]) hH_bd
  have hlogA2a : Real.log (1 * A_2a + 2) ≤ 480 * G_N + Real.log (M_z + 2) + Real.log (L1R + 2) +
      Real.log (W_mc + 2) + 2 * Real.log (L_sm + L_rem + 2) + 210 := by
    rw [one_mul]
    have harg : A_2a + 2 ≤ 20 * B200 * Real.exp (480 * G_N) * (L1R + 2) * (M_z + 2) * (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) := by
      have hMe_le : M_z ^ (ε / 2) ≤ M_z + 2 := by
        have h1 : M_z ^ (ε / 2) ≤ M_z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hMz_ge1 (by linarith only [hε_le])
        rw [Real.rpow_one] at h1; linarith only [h1]
      have hL2 : (L_sm + L_rem) ^ (2 : ℕ) ≤ (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hLsmLrem_ge1]) (by linarith) 2
      have hprod_le : L1R * M_z ^ (ε / 2) * W_mc * (L_sm + L_rem) ^ (2 : ℕ) ≤
          (L1R + 2) * (M_z + 2) * (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        mul_le_mul (mul_le_mul (mul_le_mul (by linarith) hMe_le (by positivity) (by linarith only [hL1R_ge1]))
          (by linarith) (by linarith only [hWmc_ge2]) (mul_nonneg (by linarith only [hL1R_ge1]) (by linarith only [hMz_r2])))
          hL2 (sq_nonneg _) (mul_nonneg (mul_nonneg (by linarith only [hL1R_ge1]) (by linarith only [hMz_r2])) (by linarith only [hWmc_ge2]))
      have hpre1 : 1 ≤ B200 * Real.exp (480 * G_N) := one_le_mul_of_one_le_of_one_le hB200_ge1 (Real.one_le_exp (by positivity))
      have hpre_nn : 0 ≤ B200 * Real.exp (480 * G_N) := by linarith only [hpre1]
      have hrest1 : 1 ≤ (L1R + 2) * (M_z + 2) * (W_mc + 2) * (L_sm + L_rem + 2) ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (by linarith only [hL1R_ge1]) (by linarith only [hMz_r2])) (by linarith only [hWmc_ge2]))
          (one_le_pow₀ (by linarith only [hLsmLrem_ge1]))
      have hm := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hpre_nn)
      have hprod1 := one_le_mul_of_one_le_of_one_le hpre1 hrest1
      have hre1 : ∀ (a b c d e f g : ℝ), a * b * c * d * e * f * g = a * (d * f) * (b * c * e * g) :=
        fun _ _ _ _ _ _ _ => by ring
      have hre2 : ∀ (a b c d e f g : ℝ), a * b * c * d * e * f * g = a * (b * c * (d * e * f * g)) :=
        fun _ _ _ _ _ _ _ => by ring
      dsimp only [A_2a]; rw [hre1, hre2]; linarith only [hm, hprod1]
    have hBpos : 0 < B200 := by linarith only [hB200_ge1]
    have hL1p : 0 < L1R + 2 := by linarith only [hL1R_ge1]
    have hM2p : 0 < M_z + 2 := by linarith only [hMz_r2]
    have hW2p : 0 < W_mc + 2 := by linarith only [hWmc_ge2]
    have hL2p : 0 < L_sm + L_rem + 2 := by linarith only [hLsmLrem_ge1]
    have hlog := Real.log_le_log (by linarith only [hA2a_ge2]) harg
    rw [Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hBpos) (Real.exp_pos _)) hL1p) hM2p) hW2p).ne' (pow_pos hL2p 2).ne',
        Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hBpos) (Real.exp_pos _)) hL1p) hM2p).ne' hW2p.ne',
        Real.log_mul (mul_pos (mul_pos (mul_pos (by norm_num) hBpos) (Real.exp_pos _)) hL1p).ne' hM2p.ne',
        Real.log_mul (mul_pos (mul_pos (by norm_num) hBpos) (Real.exp_pos _)).ne' hL1p.ne',
        Real.log_mul (mul_pos (by norm_num) hBpos).ne' (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) hBpos.ne', Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    have hlog20 : Real.log (20 : ℝ) ≤ 5 := by
      have h1 : (20 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
      have h2 := Real.log_le_log (by norm_num) h1
      rw [Real.log_pow] at h2; push_cast at h2; linarith only [h2, log_two_le_one_m126]
    linarith only [hlog, hlog20, hlogB200]
  have hUC_le : Real.log (1 * A_2a + 2) + C₂_2a ≤ 250 * (Real.log (M_z + 2) + 1) * (1 + G_N) * U_poly := by
    have h1 : Real.log (1 * A_2a + 2) + C₂_2a ≤ 2 * Real.log (M_z + 2) + 480 * G_N + 6 * U_poly + 210 := by
      dsimp only [C₂_2a]; linarith only [hlogA2a, hlogL1R_le_U, hlogWmc_le_U, hlogLsmLrem_le_U]
    have hGU_ge2 : 2 ≤ (1 + G_N) * U_poly := by nlinarith only [hGN_nn, hUpoly_ge2]
    have hM_ge1 : 1 ≤ Real.log (M_z + 2) + 1 := by linarith only [hlogMz2_nn]
    have hprod : 2 * Real.log (M_z + 2) + 480 * G_N + 6 * U_poly + 210 ≤
        250 * (Real.log (M_z + 2) + 1) * ((1 + G_N) * U_poly) := by
      have ha : 2 * Real.log (M_z + 2) ≤ (Real.log (M_z + 2) + 1) * ((1 + G_N) * U_poly) := by
        nlinarith only [hlogMz2_nn, hGU_ge2]
      have hb : 480 * G_N + 6 * U_poly + 210 ≤ 249 * ((1 + G_N) * U_poly) := by
        nlinarith only [hGN_nn, hUpoly_ge2]
      nlinarith only [ha, hb, hM_ge1, hGU_ge2]
    linarith only [h1, hprod,
      show 250 * (Real.log (M_z + 2) + 1) * (1 + G_N) * U_poly =
        250 * (Real.log (M_z + 2) + 1) * ((1 + G_N) * U_poly) by ring]
  have hUC_nn : 0 ≤ Real.log (1 * A_2a + 2) + C₂_2a := by
    have := Real.log_nonneg (by linarith only [hA2a_ge2] : 1 ≤ 1 * A_2a + 2)
    linarith only [this, hC2a_ge2]
  have hlogM_cb : (Real.log (M_z + 2) + 1) ^ (3 : ℕ) ≤ 8 * M_z ^ (ε / 20) := by
    have hle2 : Real.log (M_z + 2) + 1 ≤ 2 * Real.log M_z := by
      have h1 : Real.log (M_z + 2) ≤ Real.log (2 * M_z) :=
        Real.log_le_log (by linarith only [hMz_r2]) (by linarith only [hMz_r2])
      rw [Real.log_mul (by norm_num) hM_pos.ne'] at h1
      linarith only [h1, log_two_le_one_m126, hS_ge2]
    have h3 := pow_le_pow_left₀ (by linarith only [hlogMz2_nn]) hle2 3
    rw [mul_pow] at h3
    have hS3 : (Real.log M_z) ^ (3 : ℕ) ≤ M_z ^ (ε / 20) :=
      le_trans (pow_le_pow_right₀ (by linarith only [hS_ge2]) (by norm_num : 3 ≤ 10)) hlogM10_le
    norm_num at h3
    linarith only [h3, hS3]
  have hUC3 : (Real.log (1 * A_2a + 2) + C₂_2a) ^ (3 : ℕ) ≤
      (250 : ℝ) ^ (3 : ℕ) * 8 * 6 * M_z ^ (ε / 20) * Real.exp G_N * U_poly ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hUC_nn hUC_le 3
    rw [mul_pow, mul_pow, mul_pow] at h1
    have h2 := mul_le_mul hlogM_cb (one_add_cube_le_six_exp_m126 hGN_nn) (by positivity) (by positivity)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (250 : ℝ) ^ (3 : ℕ)))
      (pow_nonneg (by linarith only [hUpoly_ge2] : 0 ≤ U_poly) 3)
    have hre1 : ∀ (a b c d : ℝ), a * b * c * d = a * (b * c) * d := fun _ _ _ _ => by ring
    have hre2 : ∀ (a b c d e f : ℝ), a * (b * c * (d * e)) * f = a * b * d * c * e * f := fun _ _ _ _ _ _ => by ring
    rw [hre1] at h1; rw [hre2] at hm
    exact le_trans h1 hm
  have h1 := le_trans hboot (mul_le_mul_of_nonneg_left hUC3 (mul_nonneg (by positivity) (by linarith only [hA2a_ge2])))
  have hc : (2 : ℝ) ^ (20 : ℕ) * 10 * B200 * (250 : ℝ) ^ (3 : ℕ) * 8 * 6 ≤ C₀ := by
    have ha : (2 : ℝ) ^ (20 : ℕ) * 10 * (250 : ℝ) ^ (3 : ℕ) * 8 * 6 ≤ (10 : ℝ) ^ (20 : ℕ) := by norm_num
    have hb := mul_le_mul ha hB200_le_80 (by linarith only [hB200_ge1]) (by positivity)
    rw [← pow_add] at hb
    have hc' : (10 : ℝ) ^ (20 + 80 : ℕ) ≤ C₀ :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 20 + 80 ≤ 180)) hC₀_ge180
    have hre : (2 : ℝ) ^ (20 : ℕ) * 10 * B200 * (250 : ℝ) ^ (3 : ℕ) * 8 * 6 =
        ((2 : ℝ) ^ (20 : ℕ) * 10 * (250 : ℝ) ^ (3 : ℕ) * 8 * 6) * B200 := by ring
    rw [hre]; exact le_trans hb hc'
  have hMpow : M_z ^ (ε / 2) * M_z ^ (ε / 20) ≤ exp_EM := by
    rw [← Real.rpow_add hM_pos]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hMz_ge1 (by linarith only [hε_pos])) hM20_le_exp
  have hexp : Real.exp (480 * G_N) * Real.exp G_N ≤ Real.exp (520 * G_N) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hGN_nn])
  have hexp_EM_nn : 0 ≤ exp_EM := le_trans (by positivity) hM20_le_exp
  have hm1 := mul_le_mul (mul_le_mul hc hMpow (by positivity) hC₀_pos.le) hexp (by positivity)
    (mul_nonneg hC₀_pos.le hexp_EM_nn)
  have hm2 := mul_le_mul hm1 hrest (by linarith only [hL1R_ge1]) (by positivity)
  have hm3 := mul_le_mul_of_nonneg_right hm2
    (show 0 ≤ W_mc * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) by
      have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
      have : 0 ≤ U_poly := by linarith only [hUpoly_ge2]
      positivity)
  have hre1 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℝ),
      a1 * (a2 * a3 * a4 * a5 * a6 * a7 * a8) * (a9 * a10 * a11 * a12 * a13 * a14) =
      (a1 * a2 * a5 * a9 * a10 * a11) * (a4 * a12) * (a7 * a13) * a3 * (a6 * a8 * a14) :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by ring
  have hre2 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℝ),
      a1 * a2 * a3 * (a4 * a5 * a6 * a7) * (a8 * a9 * a10) =
      a1 * a2 * a3 * a8 * a4 * a5 * a6 * a7 * a9 * a10 :=
    fun _ _ _ _ _ _ _ _ _ _ => by ring
  dsimp only [A_2a] at h1; rw [hre1] at h1; rw [hre2] at hm3
  exact le_trans h1 hm3

set_option maxHeartbeats 2400000 in
/-- **주정리 126.4 (`unconditional_composite_sheared_multiCone_valEntropy_unbounded_third_term_abc`)**:
**합성 전단 + 다중-광선 유리원뿔 + 잔여 부치 엔트로피 무제한 제3항 `abc` 주정리!**
- `D = 1` 고정 → `exp(D)` 손실 **완전 0**!
- `S_small` 소수 기여 **0**, `K`개 유리원뿔 광선 소수 기여 **0**, 원뿔 바깥 무제곱 소수(`v_p = 1`) 기여 **0**!
- 제3항 `z`의 소인수 개수 `ω(z)`·`|S_{>T_z}(z)|`에 **완전 무관**하며, `M_z = ∏_{p ∈ S_{>T_z}(z)} p`에 대해
  순수 부다항식 `exp(C_M * log(M_z + 2) * log₃(M_z + 2)^3 / log₂(M_z + 2))`!
- `E_val = 0`이면 `G_N = 0`, `exp(520 * G_N) = 1` — `x * y`의 잔여 근기 `R_rem`에 대한 지수항까지 **완전 0**! -/
theorem unconditional_composite_sheared_multiCone_valEntropy_unbounded_third_term_abc :
    ∃ C₀ C_M : ℝ, 0 < C₀ ∧ 0 < C_M ∧
      ∀ {K N x y z T_z : ℕ} (e : Fin K → ℕ) (S_small : Finset ℕ),
        1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ y + z = x) → 1 ≤ T_z →
        let R : ℕ := rad (x * y * z)
        let R_xy : ℕ := rad (x * y)
        let R_rem : ℕ := multiConeRemRad S_small 1 N e (x * y)
        let E_val : ℝ := multiConeValEntropy S_small 1 N e (x * y)
        let M_sm : ℕ := coneSmallPart S_small (x * y)
        let M_z : ℕ := ∏ p ∈ largeValPrimes z T_z, p
        let c_max : ℕ := max x (max y z)
        let L1R : ℝ := Real.log ((R : ℝ) + 2)
        let L1R_xy : ℝ := Real.log ((R_xy : ℝ) + 2)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let G_N : ℝ := Real.sqrt (E_val * (log2R ((R_xy : ℝ) + 2) + Real.log ((N : ℝ) + 2)))
        let W_mc : ℝ := multiConeWeight K N R_xy
        let E_M : ℝ := Real.log ((M_z : ℝ) + 2) *
          ((log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_z : ℝ) + 2))
        let U_poly : ℝ := Real.log (W_mc + 2) + Real.log (L_sm + L1R + 2) +
          Real.log ((T_z : ℝ) + 2) + Real.log ((N : ℝ) + 2) + 2
        Real.log (c_max : ℝ) ≤
          C₀ * Real.exp (C_M * E_M) * Real.exp (520 * G_N) * W_mc *
            ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) *
            (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
  obtain ⟨C_glob, hCglob_pos, hglob⟩ := unconditional_global_sharp_subpolynomial_abc
  obtain ⟨B200, hB200_eq, hB200_ge1, hB200_le_80, hlogB200⟩ := exists_const_B200_m126
  obtain ⟨C₀, hC₀_pos, hC₀_ge180, _⟩ := exists_const_C0_m126
  obtain ⟨L2_thresh, hL2th_eq⟩ :
      ∃ v : ℝ, v = max ((10 : ℝ) ^ 15) (4 * (500 * (C_glob + 1)) ^ (4 : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C_M, hCM_eq⟩ : ∃ v : ℝ, v = max (20 * (10 : ℝ) ^ 8) (2 * L2_thresh) := ⟨_, rfl⟩
  have hL2th_ge15 : (10 : ℝ) ^ 15 ≤ L2_thresh := by rw [hL2th_eq]; exact le_max_left _ _
  have hL2th_geC : 4 * (500 * (C_glob + 1)) ^ (4 : ℕ) ≤ L2_thresh := by rw [hL2th_eq]; exact le_max_right _ _
  have hCM_ge20 : 20 * (10 : ℝ) ^ 8 ≤ C_M := by rw [hCM_eq]; exact le_max_left _ _
  have hCM_ge2L : 2 * L2_thresh ≤ C_M := by rw [hCM_eq]; exact le_max_right _ _
  clear hL2th_eq hCM_eq
  have hCM_pos : 0 < C_M := lt_of_lt_of_le (by positivity) hCM_ge20
  refine ⟨C₀, C_M, hC₀_pos, hCM_pos, ?_⟩
  intro K N x y z T_z e S_small hx hy hz hxy hxz hyz hrel hTz
    R R_xy R_rem E_val M_sm M_z c_max L1R L1R_xy L_sm L_rem G_N W_mc E_M U_poly
  by_contra hnot
  push Not at hnot
  set H : ℝ := Real.log (c_max : ℝ)
  set L2M : ℝ := log2R ((M_z : ℝ) + 2)
  set L3M : ℝ := log3R ((M_z : ℝ) + 2)
  set H_bound : ℝ := C₀ * Real.exp (C_M * E_M) * Real.exp (520 * G_N) * W_mc *
    ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ)
  have hH_gt : H_bound < H := hnot
  clear hnot
  have hxyz_ne : x * y * z ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  -- Basic positivity and monotonicity facts:
  have hc_ge2 : 2 ≤ c_max := by dsimp only [c_max]; omega
  have hc_pos : (0 : ℝ) < (c_max : ℝ) := by exact_mod_cast (by omega : 0 < c_max)
  have hR_ge2 : 2 ≤ R := by
    have hprod_ge2 : 2 ≤ x * y * z := by
      rcases hrel with h1 | h2
      · have : 2 ≤ z := by omega
        calc 2 ≤ z := this
          _ = 1 * 1 * z := by ring
          _ ≤ x * y * z := Nat.mul_le_mul_right z (Nat.mul_le_mul hx hy)
      · have : 2 ≤ x := by omega
        calc 2 ≤ x := this
          _ = x * 1 * 1 := by ring
          _ ≤ x * y * z := Nat.mul_le_mul (Nat.mul_le_mul_left x hy) hz
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : x * y * z ≠ 1)
    have hp_R : p ∣ R := Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, hxyz_ne⟩)
    exact le_trans hp_pr.two_le (Nat.le_of_dvd (rad_pos _) hp_R)
  have hRxy_ge1 : 1 ≤ R_xy := rad_pos (x * y)
  have hRxy_le_R : R_xy ≤ R := by
    dsimp only [R_xy, R, rad]
    exact Nat.le_of_dvd (rad_pos _) (Finset.prod_dvd_prod_of_subset _ _ id
      (Nat.primeFactors_mono (dvd_mul_right (x * y) z) hxyz_ne))
  have hRrem_le_Rxy : R_rem ≤ R_xy := multiConeRemRad_le_rad_m126 S_small 1 N e (x * y)
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (x * y)
  have hE_nn : 0 ≤ E_val := multiConeValEntropy_nonneg S_small 1 N e (x * y)
  have hGN_nn : 0 ≤ G_N := Real.sqrt_nonneg _
  have hL1R_ge1 : 1 ≤ L1R :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R + 2)))
  have hL1Rxy_ge1 : 1 ≤ L1R_xy :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ R_xy + 2)))
  have hL1Rxy_le_L1R : L1R_xy ≤ L1R :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < R_xy + 2)) (by exact_mod_cast (by omega : R_xy + 2 ≤ R + 2))
  have hLsm_ge1 : 1 ≤ L_sm :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m126 (Nat.cast_nonneg R_rem)
  have hLrem_le_L1R : L_rem ≤ L1R :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < R_rem + 2)) (by exact_mod_cast (by omega : R_rem + 2 ≤ R + 2))
  have hLsmLrem_ge1 : 1 ≤ L_sm + L_rem := by linarith only [hLsm_ge1, hLrem_nn]
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N R_xy
  have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hTz1_ge2 : (2 : ℝ) ≤ (T_z : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ T_z + 1)
  have hUpoly_ge2 : 2 ≤ U_poly := by
    have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_ge1])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
    have a4 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
    dsimp only [U_poly]; linarith only [a1, a2, a3, a4]
  have hL2M_gt1 : 1 < L2M := log2R_gt_one_m126 _
  have hL3M_gt1 : 1 < L3M := log3R_gt_one_m126 _
  have hEM_nn : 0 ≤ E_M :=
    mul_nonneg (log_add_two_nonneg_m126 (Nat.cast_nonneg M_z))
      (div_nonneg (pow_nonneg (by linarith only [hL3M_gt1]) 3) (by linarith only [hL2M_gt1]))
  have hexp_EM_ge1 : 1 ≤ Real.exp (C_M * E_M) := Real.one_le_exp (mul_nonneg hCM_pos.le hEM_nn)
  have hHb_ge_C₀ : C₀ ≤ H_bound := by
    have hrest : 1 ≤ Real.exp (C_M * E_M) * Real.exp (520 * G_N) * W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) *
        L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hexp_EM_ge1
            (Real.one_le_exp (by linarith only [hGN_nn]))) (by linarith only [hWmc_ge2])) (by linarith only [hTz1_ge2]))
          hN1_ge1) (one_le_pow₀ hL1R_ge1)) (one_le_pow₀ hL1Rxy_ge1)) (one_le_pow₀ hLsmLrem_ge1))
        (one_le_pow₀ (by linarith only [hUpoly_ge2]))
    have hm := le_mul_of_one_le_right hC₀_pos.le hrest
    have hre : ∀ (a b c d e f g h i j : ℝ),
        a * (b * c * d * e * f * g * h * i * j) = a * b * c * d * e * f * g * h * i * j :=
      fun _ _ _ _ _ _ _ _ _ _ => by ring
    dsimp only [H_bound]; rwa [hre] at hm
  have hH_gt_1000 : (1000 : ℝ) < H := by
    have h1000 : (1000 : ℝ) ≤ C₀ := le_trans (by norm_num : (1000 : ℝ) ≤ (10 : ℝ) ^ (3 : ℕ))
      (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 3 ≤ 180)) hC₀_ge180)
    linarith only [h1000, hHb_ge_C₀, hH_gt]
  have hH_pos : 0 < H := by linarith only [hH_gt_1000]
  have hH_ge2 : 2 ≤ H := by linarith only [hH_gt_1000]
  have hG_le_GN : Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2)) ≤ G_N := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hE_nn)
    have h1 : log2R ((R_rem : ℝ) + 2) ≤ log2R ((R_xy : ℝ) + 2) :=
      log2R_mono_m126 (by exact_mod_cast (by omega : 0 < R_rem + 2)) (by exact_mod_cast (by omega : R_rem + 2 ≤ R_xy + 2))
    have h2 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
    linarith only [h1, h2]
  have hlogLsmLrem_le_U : Real.log (L_sm + L_rem + 2) ≤ U_poly := by
    have h1 : Real.log (L_sm + L_rem + 2) ≤ Real.log (L_sm + L1R + 2) :=
      Real.log_le_log (by linarith only [hLsmLrem_ge1]) (by linarith only [hLrem_le_L1R])
    have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
    have a4 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
    dsimp only [U_poly]; linarith only [h1, a1, a3, a4]
  have hlogWmc_le_U : Real.log (W_mc + 2) ≤ U_poly := by
    have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_ge1])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
    have a4 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
    dsimp only [U_poly]; linarith only [a2, a3, a4]
  have hlogL1R_le_U : Real.log (L1R + 2) ≤ U_poly := by
    have h1 : Real.log (L1R + 2) ≤ Real.log (L_sm + L1R + 2) :=
      Real.log_le_log (by linarith only [hL1R_ge1]) (by linarith only [hLsm_ge1])
    have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
    have a4 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
    dsimp only [U_poly]; linarith only [h1, a1, a3, a4]
  -- **Case A**: `z ≤ c_max ^ (399 / 400)` -> Mod 125 Thm 125.4 (`c_exp_arch_gap_valEntropy_multiCone_subexp`)!
  by_cases hz_small : (z : ℝ) ≤ (c_max : ℝ) ^ ((399 : ℝ) / 400)
  · rcases hrel with hxyz | hyzx
    · have hc_eq : c_max = z := by dsimp only [c_max]; omega
      rw [hc_eq] at hz_small
      have hz2 : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 2 ≤ z)
      have hlt : (z : ℝ) ^ ((399 : ℝ) / 400) < (z : ℝ) := by
        have h1 : (z : ℝ) ^ ((399 : ℝ) / 400) < (z : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hz2]) (by norm_num)
        rwa [Real.rpow_one] at h1
      linarith only [hz_small, hlt]
    · have hc_eq : c_max = x := by dsimp only [c_max]; omega
      have hH_eq : H = Real.log (x : ℝ) := by dsimp only [H]; rw [hc_eq]
      have hlogz_le : Real.log (z : ℝ) ≤ (399 / 400 : ℝ) * H := by
        have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) hz_small
        rwa [Real.log_rpow hc_pos] at h1
      have hgap_lb : H ≤ 400 * (Real.log (x : ℝ) - Real.log (z : ℝ)) := by linarith only [hH_eq, hlogz_le]
      have hcomm : y * x = x * y := mul_comm y x
      have hgap := c_exp_arch_gap_valEntropy_multiCone_subexp (S_small := S_small) (D := 1) (N := N) (e := e)
        (R_rem := R_rem) (M_sm := M_sm) (R := R_xy) (E_val := E_val)
        le_rfl hy hz hyz hyzx (by rw [hcomm]) (by rw [hcomm]) (by rw [hcomm]) (by rw [hcomm])
      dsimp only at hgap
      rw [← hB200_eq, Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num, ← hH_eq, max_eq_right hH_ge2] at hgap
      have hH_bd : H ≤ 400 * B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) *
          (Real.log (1 * H + 2) + 2 * U_poly) ^ (3 : ℕ) := by
        rw [one_mul]
        have hexp : Real.exp (480 * Real.sqrt (E_val * log2R ((R_rem : ℝ) + 2))) ≤ Real.exp (480 * G_N) :=
          Real.exp_le_exp.mpr (by linarith only [hG_le_GN])
        have hU_le : Real.log 3 + Real.log (L_sm + L_rem + 2) + Real.log (W_mc + 2) + Real.log (H + 2) + 2 ≤
            Real.log (H + 2) + 2 * U_poly := by
          have h1 : Real.log (L_sm + L_rem + 2) + Real.log (W_mc + 2) + 2 ≤ U_poly := by
            have h1' : Real.log (L_sm + L_rem + 2) ≤ Real.log (L_sm + L1R + 2) :=
              Real.log_le_log (by linarith only [hLsmLrem_ge1]) (by linarith only [hLrem_le_L1R])
            have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
            have a4 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
            dsimp only [U_poly]; linarith only [h1', a3, a4]
          linarith only [h1, log_three_le_two_m126, hUpoly_ge2]
        have hU_nn : 0 ≤ Real.log 3 + Real.log (L_sm + L_rem + 2) + Real.log (W_mc + 2) + Real.log (H + 2) + 2 := by
          have a1 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsmLrem_ge1])
          have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
          have a3 : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
          linarith only [log_three_ge_one_m126, a1, a2, a3]
        have hU3 := pow_le_pow_left₀ hU_nn hU_le 3
        have hm1 := mul_le_mul_of_nonneg_left hexp (mul_nonneg (by linarith only [hB200_ge1] : 0 ≤ B200) (by linarith only [hWmc_ge2]))
        have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (L_sm + L_rem))
        have hm3 := mul_le_mul hm2 hU3 (pow_nonneg hU_nn 3)
          (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hB200_ge1]) (by linarith only [hWmc_ge2])) (Real.exp_pos _).le) (sq_nonneg _))
        have h400 := mul_le_mul_of_nonneg_left (le_trans hgap hm3) (by norm_num : (0 : ℝ) ≤ 400)
        have hre : ∀ (a b c d e f : ℝ), a * (b * c * d * e * f) = a * b * c * d * e * f :=
          fun _ _ _ _ _ _ => by ring
        rw [← hH_eq] at hgap_lb; rw [hre] at h400; exact le_trans hgap_lb h400
      have hrest : 1 ≤ Real.exp (C_M * E_M) * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hexp_EM_ge1 (by linarith only [hTz1_ge2])) hN1_ge1)
          (one_le_pow₀ hL1R_ge1)) (one_le_pow₀ hL1Rxy_ge1)
      have hH_le_Hb : H ≤ H_bound :=
        thm126_4_caseA_boot_m126 hB200_ge1 hB200_le_80 hlogB200 hC₀_pos hC₀_ge180
          hWmc_ge2 hGN_nn hLsmLrem_ge1 hUpoly_ge2 hlogWmc_le_U hlogLsmLrem_le_U hrest hH_bd
      linarith only [hH_le_Hb, hH_gt]
  -- **Case B**: `z > c_max ^ (399 / 400)`!
  push Not at hz_small
  have hlogz_gt : (399 / 400 : ℝ) * H < Real.log (z : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hc_pos _) hz_small
    rwa [Real.log_rpow hc_pos] at h1
  have hx_le_H : Real.log (x : ℝ) ≤ H :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast (le_max_left x (max y z)))
  have hy_le_H : Real.log (y : ℝ) ≤ H :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < y))
      (by exact_mod_cast (le_trans (le_max_left y z) (le_max_right x (max y z))))
  have hz_le_H : Real.log (z : ℝ) ≤ H :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < z))
      (by exact_mod_cast (le_trans (le_max_right y z) (le_max_right x (max y z))))
  have hxy_sum : (3 / 4 : ℝ) * H ≤ Real.log (x : ℝ) + Real.log (y : ℝ) := by
    rcases hrel with hxyz | hyzx
    · have hc_eq : c_max = z := by dsimp only [c_max]; omega
      have h2m : (c_max : ℝ) ≤ 2 * (max x y : ℝ) := by
        rw [hc_eq]; exact_mod_cast (show z ≤ 2 * max x y by omega)
      have hm_pos : (0 : ℝ) < (max x y : ℝ) := by exact_mod_cast (by omega : 0 < max x y)
      have h1 := Real.log_le_log hc_pos h2m
      rw [Real.log_mul (by norm_num) hm_pos.ne'] at h1
      have hm_le : Real.log (max x y : ℝ) ≤ Real.log (x : ℝ) + Real.log (y : ℝ) := by
        rcases le_total (x : ℝ) (y : ℝ) with hle | hle
        · rw [max_eq_right hle]
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx)]
        · rw [max_eq_left hle]
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy)]
      linarith only [h1, log_two_le_one_m126, hm_le, hH_gt_1000]
    · have hc_eq : c_max = x := by dsimp only [c_max]; omega
      have hlogx : Real.log (x : ℝ) = H := by dsimp only [H]; rw [hc_eq]
      have hlogy : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast hy)
      linarith only [hlogx, hlogy, hH_pos]
  -- Split `log z` into small-valuation part (`≤ T_z * L1R`) and `largeValPrimes z T_z`:
  have hlogz_eq : Real.log (z : ℝ) = ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ) :=
    log_eq_sum_factorization_mul_log hz
  have hsmall_z : ∑ p ∈ z.primeFactors.filter (fun p => z.factorization p ≤ T_z),
      (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ (T_z : ℝ) * L1R := by
    have h1 : ∑ p ∈ z.primeFactors.filter (fun p => z.factorization p ≤ T_z),
        (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ z.primeFactors, (T_z : ℝ) * Real.log (p : ℝ) := by
      calc ∑ p ∈ z.primeFactors.filter (fun p => z.factorization p ≤ T_z),
            (z.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ z.primeFactors.filter (fun p => z.factorization p ≤ T_z),
              (T_z : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_filter.mp hp with ⟨hp_pf, hv_le⟩
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv_le)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp_pf).one_le))
        _ ≤ ∑ p ∈ z.primeFactors, (T_z : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
              mul_nonneg (Nat.cast_nonneg _)
                (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    have h2 : ∑ p ∈ z.primeFactors, Real.log (p : ℝ) ≤ L1R := by
      rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
          ← Nat.cast_prod]
      refine Real.log_le_log (by exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) ?_
      have hdvd : (∏ p ∈ z.primeFactors, p) ∣ R := by
        dsimp only [R, rad]
        exact Finset.prod_dvd_prod_of_subset _ _ id
          (Nat.primeFactors_mono (by exact ⟨x * y, by ring⟩) hxyz_ne)
      exact_mod_cast (le_trans (Nat.le_of_dvd (rad_pos _) hdvd) (by omega : R ≤ R + 2))
    rw [← Finset.mul_sum] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg T_z))
  have hTz_L1R_small : (T_z : ℝ) * L1R ≤ (1 / 100 : ℝ) * H := by
    have h100 : 100 * ((T_z : ℝ) * L1R) ≤ H_bound := by
      have h100_le_C₀ : (100 : ℝ) ≤ C₀ :=
        le_trans (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ (2 : ℕ))
          (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 180)) hC₀_ge180)
      have hTz_le : (T_z : ℝ) ≤ (T_z : ℝ) + 1 := by linarith
      have hL1R_le2 : L1R ≤ L1R ^ (2 : ℕ) := le_self_pow₀ hL1R_ge1 (by norm_num)
      have hrest : 1 ≤ Real.exp (C_M * E_M) * Real.exp (520 * G_N) * W_mc * ((N : ℝ) + 1) *
          L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
            hexp_EM_ge1 (Real.one_le_exp (by linarith only [hGN_nn]))) (by linarith only [hWmc_ge2])) hN1_ge1)
          (one_le_pow₀ hL1Rxy_ge1)) (one_le_pow₀ hLsmLrem_ge1)) (one_le_pow₀ (by linarith only [hUpoly_ge2]))
      have hm1 := mul_le_mul h100_le_C₀ (mul_le_mul hTz_le hL1R_le2 (by linarith only [hL1R_ge1]) (by linarith only [hTz1_ge2]))
        (mul_nonneg (Nat.cast_nonneg T_z) (by linarith only [hL1R_ge1])) hC₀_pos.le
      have hm2 := le_mul_of_one_le_right
        (mul_nonneg hC₀_pos.le (mul_nonneg (show 0 ≤ (T_z : ℝ) + 1 by linarith only [hTz1_ge2]) (sq_nonneg L1R))) hrest
      have hre : ∀ (a b c d e f g h i j : ℝ),
          a * (b * c) * (d * e * f * g * h * i * j) = a * d * e * f * b * g * c * h * i * j :=
        fun _ _ _ _ _ _ _ _ _ _ => by ring
      dsimp only [H_bound]; rw [hre] at hm2; exact le_trans hm1 hm2
    linarith only [h100, hH_gt]
  have hlarge_z : (5 / 8 : ℝ) * H ≤
      ∑ p ∈ largeValPrimes z T_z, (z.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hpart : ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ) =
        (∑ p ∈ largeValPrimes z T_z, (z.factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ z.primeFactors.filter (fun p => z.factorization p ≤ T_z), (z.factorization p : ℝ) * Real.log (p : ℝ)) := by
      have hcompl : z.primeFactors.filter (fun p => ¬ T_z < z.factorization p) =
          z.primeFactors.filter (fun p => z.factorization p ≤ T_z) := by
        ext p; simp only [Finset.mem_filter, not_lt]
      rw [← hcompl]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    linarith only [hlogz_eq, hpart, hlogz_gt, hsmall_z, hTz_L1R_small, hH_pos]
  have hSz_ne : (largeValPrimes z T_z).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hlarge_z; linarith only [hlarge_z, hH_pos]
  have hMz_ge2 : 2 ≤ M_z := by
    obtain ⟨p0, hp0⟩ := hSz_ne
    have hp0_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp0).1
    have hpos : 0 < M_z := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    exact le_trans hp0_pr.two_le (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hp0))
  have hMz_le_R : M_z ≤ R := by
    have hdvd : M_z ∣ R := by
      dsimp only [M_z, R, rad]
      refine Finset.prod_dvd_prod_of_subset _ _ id ?_
      exact Finset.Subset.trans (Finset.filter_subset _ _)
        (Nat.primeFactors_mono (by exact ⟨x * y, by ring⟩) hxyz_ne)
    exact Nat.le_of_dvd (rad_pos _) hdvd
  set ε : ℝ := (10 : ℝ) ^ 8 * (L3M ^ (3 : ℕ) / L2M)
  by_cases hreg1 : L2M < L2_thresh ∨ 1 / 10 < ε
  · -- **Regime B1**: `exp(C_M * E_M) ≥ M_z^2`, killed by `sum_padic_valEntropy_multiCone_bound` + bootstrap!
    have hMz2_le_exp : (M_z : ℝ) ^ (2 : ℕ) ≤ Real.exp (C_M * E_M) := by
      have h2log : 2 * Real.log ((M_z : ℝ) + 2) ≤ C_M * E_M := by
        have hD3 : (1 : ℝ) ≤ L3M ^ (3 : ℕ) := one_le_pow₀ hL3M_gt1.le
        have hlogM2_nn : 0 ≤ Real.log ((M_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg M_z)
        rcases hreg1 with hlt | hε_gt
        · have hCM2 : 2 * L2_thresh ≤ C_M := hCM_ge2L
          have h1 : 2 ≤ C_M * (L3M ^ (3 : ℕ) / L2M) := by
            rw [show C_M * (L3M ^ (3 : ℕ) / L2M) = (C_M * L3M ^ (3 : ℕ)) / L2M by ring,
                le_div_iff₀ (by linarith only [hL2M_gt1])]
            have hCD : 2 * L2_thresh ≤ C_M * L3M ^ (3 : ℕ) :=
              le_trans hCM2 (le_mul_of_one_le_right hCM_pos.le hD3)
            linarith only [hlt, hCD]
          have := mul_le_mul_of_nonneg_right h1 hlogM2_nn
          dsimp only [E_M]; linarith only [this]
        · have hCM1 : 20 * (10 : ℝ) ^ 8 ≤ C_M := hCM_ge20
          have h1 : 2 ≤ C_M * (L3M ^ (3 : ℕ) / L2M) := by
            have hmul := mul_le_mul_of_nonneg_right hCM1
              (div_nonneg (pow_nonneg (by linarith only [hL3M_gt1]) 3) (by linarith only [hL2M_gt1]))
            linarith only [hε_gt, hmul]
          have := mul_le_mul_of_nonneg_right h1 hlogM2_nn
          dsimp only [E_M]; linarith only [this]
      calc (M_z : ℝ) ^ (2 : ℕ) ≤ ((M_z : ℝ) + 2) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
        _ = Real.exp (2 * Real.log ((M_z : ℝ) + 2)) := by
            rw [show (2 : ℝ) * Real.log ((M_z : ℝ) + 2) = ((2 : ℕ) : ℝ) * Real.log ((M_z : ℝ) + 2) by norm_num,
                Real.exp_natCast_mul, Real.exp_log (by exact_mod_cast (by omega : 0 < M_z + 2))]
        _ ≤ Real.exp (C_M * E_M) := Real.exp_le_exp.mpr h2log
    have hpad := sum_padic_valEntropy_multiCone_bound (S_small := S_small) (S := largeValPrimes z T_z)
      (N := N) (e := e) hx hy hz hxy hxz hyz hrel (Finset.filter_subset _ _)
    dsimp only at hpad
    rw [← hB200_eq, max_eq_right hH_ge2] at hpad
    have hMz_r2 : (2 : ℝ) ≤ (M_z : ℝ) := by exact_mod_cast hMz_ge2
    have hlogMz2_nn : 0 ≤ Real.log ((M_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg M_z)
    have hH_bd : H ≤ 2 * B200 * (M_z : ℝ) * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) *
        (Real.log (1 * H + 2) + (Real.log ((M_z : ℝ) + 2) + 2 * U_poly)) ^ (3 : ℕ) := by
      rw [one_mul]
      have hU_le : Real.log ((M_z : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
          Real.log (W_mc + 2) + Real.log (H + 2) + 4 ≤ Real.log (H + 2) + (Real.log ((M_z : ℝ) + 2) + 2 * U_poly) := by
        have h1 : Real.log (L_sm + L_rem + 2) + Real.log (W_mc + 2) + 2 ≤ U_poly := by
          have h1' : Real.log (L_sm + L_rem + 2) ≤ Real.log (L_sm + L1R + 2) :=
            Real.log_le_log (by linarith only [hLsmLrem_ge1]) (by linarith only [hLrem_le_L1R])
          have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
          have a4 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
          dsimp only [U_poly]; linarith only [h1', a3, a4]
        linarith only [h1, hUpoly_ge2]
      have hU_nn : 0 ≤ Real.log ((M_z : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
          Real.log (W_mc + 2) + Real.log (H + 2) + 4 := by
        have a1 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsmLrem_ge1])
        have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        have a3 : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
        linarith only [hlogMz2_nn, a1, a2, a3]
      have hU3 := pow_le_pow_left₀ hU_nn hU_le 3
      have hpre_nn : 0 ≤ B200 * (M_z : ℝ) * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hB200_ge1]) (Nat.cast_nonneg M_z))
          (by linarith only [hWmc_ge2])) (Real.exp_pos _).le) (sq_nonneg _)
      have h1 := le_trans hlarge_z (le_trans hpad (mul_le_mul_of_nonneg_left hU3 hpre_nn))
      have hnn : 0 ≤ B200 * (M_z : ℝ) * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) *
          (Real.log (H + 2) + (Real.log ((M_z : ℝ) + 2) + 2 * U_poly)) ^ (3 : ℕ) :=
        mul_nonneg hpre_nn (pow_nonneg (by
          have : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
          linarith only [this, hlogMz2_nn, hUpoly_ge2]) 3)
      have hre : ∀ (a b c d e f g : ℝ), a * b * c * d * e * f * g = a * (b * c * d * e * f * g) :=
        fun _ _ _ _ _ _ _ => by ring
      rw [hre]; linarith only [h1, hnn]
    have hrest : 1 ≤ ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by linarith only [hTz1_ge2]) hN1_ge1) (one_le_pow₀ hL1R_ge1)) (one_le_pow₀ hL1Rxy_ge1)
    have hH_le_Hb : H ≤ H_bound :=
      thm126_4_regimeB1_boot_m126 hB200_ge1 hB200_le_80 hlogB200 hC₀_pos hC₀_ge180
        hMz_r2 hWmc_ge2 hGN_nn hLsmLrem_ge1 hUpoly_ge2 hlogWmc_le_U hlogLsmLrem_le_U
        hMz2_le_exp hrest hH_bd
    linarith only [hH_le_Hb, hH_gt]
  -- **Regime B2**: `L2_thresh ≤ L2M ∧ ε ≤ 1 / 10`!
  push Not at hreg1
  rcases hreg1 with ⟨hL2M_ge_th, hε_le⟩
  have hL2M_ge15 : (10 : ℝ) ^ 15 ≤ L2M := le_trans hL2th_ge15 hL2M_ge_th
  have hε_ge : (10 : ℝ) ^ 8 / L2M ≤ ε := by
    have hD3 : (1 : ℝ) ≤ L3M ^ (3 : ℕ) := one_le_pow₀ hL3M_gt1.le
    dsimp only [ε]; rw [div_eq_mul_one_div, show (10 : ℝ) ^ 8 * (L3M ^ (3 : ℕ) / L2M) =
      (10 : ℝ) ^ 8 * (1 / L2M) * L3M ^ (3 : ℕ) by ring]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (one_div_nonneg.mpr (by linarith only [hL2M_gt1]))) hD3
  obtain ⟨_, hlogM_ge, _, hlogM10_le, hM_eps2, heps2_logM⟩ :=
    large_M_exp_dominance_m126 hL2M_ge15 hε_ge
  have hM_pos : (0 : ℝ) < (M_z : ℝ) := by exact_mod_cast (by omega : 0 < M_z)
  have hMz_ge1 : (1 : ℝ) ≤ (M_z : ℝ) := by exact_mod_cast (by omega : 1 ≤ M_z)
  have hMz_r2 : (2 : ℝ) ≤ (M_z : ℝ) := by exact_mod_cast hMz_ge2
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos (by norm_num) (by linarith only [hL2M_gt1])) hε_ge
  have hM20_le_exp : (M_z : ℝ) ^ (20 * ε) ≤ Real.exp (C_M * E_M) := by
    rw [Real.rpow_def_of_pos hM_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_le : Real.log (M_z : ℝ) ≤ Real.log ((M_z : ℝ) + 2) := Real.log_le_log hM_pos (by linarith)
    have h1 : Real.log (M_z : ℝ) * (20 * ε) ≤ (20 * (10 : ℝ) ^ 8) * E_M := by
      have := mul_le_mul_of_nonneg_right hlog_le (by linarith only [hε_pos] : (0 : ℝ) ≤ 20 * ε)
      dsimp only [ε, E_M] at this ⊢; linarith only [this]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hCM_ge20 hEM_nn)
  set H₀ : ℝ := C₀ * (M_z : ℝ) ^ (20 * ε) * Real.exp (520 * G_N) * W_mc *
    ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ)
  have hH₀_le_Hb : H₀ ≤ H_bound := by
    have hrest_nn : 0 ≤ Real.exp (520 * G_N) * W_mc * ((T_z : ℝ) + 1) * ((N : ℝ) + 1) *
        L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (Real.exp_pos _).le (by linarith only [hWmc_ge2])) (by linarith only [hTz1_ge2]))
        (by linarith only [hN1_ge1])) (sq_nonneg L1R)) (sq_nonneg L1R_xy)) (sq_nonneg _))
        (pow_nonneg (by linarith only [hUpoly_ge2]) 3)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM20_le_exp hC₀_pos.le) hrest_nn
    have hre : ∀ (a b c d e f g h i j : ℝ),
        a * b * (c * d * e * f * g * h * i * j) = a * b * c * d * e * f * g * h * i * j :=
      fun _ _ _ _ _ _ _ _ _ _ => by ring
    dsimp only [H₀, H_bound]; rwa [hre, hre] at hm
  have hH_gt_H₀ : H₀ < H := lt_of_le_of_lt hH₀_le_Hb hH_gt
  -- Deduce `H ≤ R` unconditionally from Module 62 (`unconditional_global_sharp_subpolynomial_abc`)!
  have hR_r2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge2
  have hH_le_R : H ≤ (R : ℝ) := by
    have hR_ge_M : (M_z : ℝ) ≤ (R : ℝ) := by exact_mod_cast hMz_le_R
    have hlogR_ge : Real.exp L2M / 2 ≤ Real.log (R : ℝ) := le_trans hlogM_ge (Real.log_le_log hM_pos hR_ge_M)
    have hL2R_ge_th : L2_thresh / 2 ≤ log2R (R : ℝ) := by
      have hL1R_ge3 : 3 ≤ Real.log (R : ℝ) := by
        have hexp : L2M ^ (3 : ℕ) / 6 ≤ Real.exp L2M := cube_div_six_le_exp_m126 (by linarith only [hL2M_ge15])
        have hsq : (10 : ℝ) ^ 30 ≤ L2M ^ (2 : ℕ) := by nlinarith only [hL2M_ge15]
        have hcb : (10 : ℝ) ^ 45 ≤ L2M ^ (3 : ℕ) := by
          rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]; nlinarith only [hsq, hL2M_ge15]
        linarith only [hlogR_ge, hexp, hcb]
      have hL2R_eq : log2R (R : ℝ) = Real.log (Real.log (R : ℝ)) := by dsimp only [log2R]; rw [max_eq_right hL1R_ge3]
      rw [hL2R_eq]
      have h1 := Real.log_le_log (div_pos (Real.exp_pos _) (by norm_num)) hlogR_ge
      rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h1
      linarith only [h1, log_two_le_one_m126, hL2M_ge_th, hL2th_ge15]
    set L2R : ℝ := log2R (R : ℝ)
    set L3R : ℝ := log3R (R : ℝ)
    have hL2R_ge14 : (10 : ℝ) ^ 14 ≤ L2R := by linarith only [hL2R_ge_th, hL2th_ge15]
    have hL3R_eq : L3R = Real.log L2R := by
      dsimp only [L3R, log3R]; rw [max_eq_right (by linarith only [hL2R_ge14] : 3 ≤ L2R)]
    have hL3R_cube : L3R ^ (3 : ℕ) ≤ 64 * L2R ^ ((3 : ℝ) / 4) := by
      rw [hL3R_eq]; exact log_cube_le_64_rpow_m126 (by linarith only [hL2R_ge14])
    have hL2R_qtr : 500 * (C_glob + 1) ≤ L2R ^ ((1 : ℝ) / 4) := by
      have hbase_nn : 0 ≤ 500 * (C_glob + 1) := by linarith only [hCglob_pos]
      have h1 : (500 * (C_glob + 1)) ^ (4 : ℕ) ≤ L2R := by
        have hth : 4 * (500 * (C_glob + 1)) ^ (4 : ℕ) ≤ L2_thresh := hL2th_geC
        have hnn : 0 ≤ (500 * (C_glob + 1)) ^ (4 : ℕ) := pow_nonneg hbase_nn 4
        linarith only [hL2R_ge_th, hth, hnn]
      have h2 := Real.rpow_le_rpow (pow_nonneg hbase_nn 4) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (500 * (C_glob + 1)) 4, ← Real.rpow_mul hbase_nn] at h2
      simpa only [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] using h2
    have hratio : C_glob * (L3R ^ (3 : ℕ) / L2R) ≤ 1 / 2 := by
      have hL2R_pos : 0 < L2R := by linarith only [hL2R_ge14]
      have hprod : L2R ^ ((3 : ℝ) / 4) * L2R ^ ((1 : ℝ) / 4) = L2R := by
        rw [← Real.rpow_add hL2R_pos]; norm_num
      rw [show C_glob * (L3R ^ (3 : ℕ) / L2R) = (C_glob * L3R ^ (3 : ℕ)) / L2R by ring,
          div_le_iff₀ hL2R_pos]
      have h1 : C_glob * L3R ^ (3 : ℕ) ≤ 64 * C_glob * L2R ^ ((3 : ℝ) / 4) := by
        have := mul_le_mul_of_nonneg_left hL3R_cube hCglob_pos.le; linarith only [this]
      have h2 : 64 * C_glob ≤ (1 / 2) * L2R ^ ((1 : ℝ) / 4) := by linarith only [hL2R_qtr, hCglob_pos]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hL2R_pos.le ((3 : ℝ) / 4))
      linarith only [h1, h3, hprod]
    have hglob_H : H ≤ Real.exp (C_glob * Real.log (R : ℝ) * (L3R ^ (3 : ℕ) / L2R)) := by
      rcases hrel with hxyz | hyzx
      · have hc_eq : c_max = z := by dsimp only [c_max]; omega
        dsimp only [H]; rw [hc_eq]; exact hglob x y z hx hy hxy hxyz
      · have hc_eq : c_max = x := by dsimp only [c_max]; omega
        have hR_eq : rad (y * z * x) = R := by dsimp only [R]; congr 1; ring
        have h1 := hglob y z x hy hz hyz hyzx
        rw [hR_eq] at h1; dsimp only [H]; rw [hc_eq]; exact h1
    have hR_rpos : (0 : ℝ) < (R : ℝ) := by linarith only [hR_r2]
    have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by linarith only [hR_r2])
    calc H ≤ Real.exp (C_glob * Real.log (R : ℝ) * (L3R ^ (3 : ℕ) / L2R)) := hglob_H
      _ = Real.exp ((C_glob * (L3R ^ (3 : ℕ) / L2R)) * Real.log (R : ℝ)) := by congr 1; ring
      _ ≤ Real.exp (1 * Real.log (R : ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hratio]) hlogR_nn)
      _ = (R : ℝ) := by rw [one_mul, Real.exp_log hR_rpos]
  -- Apply **Weighted Dyadic Bucketing Dichotomy** (`exists_weighted_dyadic_largeVal_bucket_dichotomy`)!
  set B_dyad : ℕ := max 1 (Nat.clog 2 (⌈H / Real.log 2⌉₊ + 1))
  have hB_ge1 : 1 ≤ B_dyad := le_max_left _ _
  have hvp_lt : ∀ p ∈ z.primeFactors, z.factorization p < 2 ^ (B_dyad + 1) := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hlogp_ge : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hp_pr.two_le)
    have hterm_le : (z.factorization p : ℝ) * Real.log 2 ≤ H := by
      have h1 : (z.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (z : ℝ) := by
        rw [hlogz_eq]
        exact Finset.single_le_sum (fun q hq => mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le))) hp
      have h2 := mul_le_mul_of_nonneg_left hlogp_ge (Nat.cast_nonneg (α := ℝ) (z.factorization p))
      linarith only [h1, h2, hz_le_H]
    have hvp_le_ceil : z.factorization p ≤ ⌈H / Real.log 2⌉₊ := by
      have hdiv : (z.factorization p : ℝ) ≤ H / Real.log 2 := by
        rw [le_div_iff₀ (Real.log_pos (by norm_num))]; exact hterm_le
      exact_mod_cast (le_trans hdiv (Nat.le_ceil (H / Real.log 2)))
    have hle_pow : ⌈H / Real.log 2⌉₊ + 1 ≤ 2 ^ B_dyad :=
      le_trans (Nat.le_pow_clog (by norm_num : 1 < 2) _) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    have hpow_lt : 2 ^ B_dyad < 2 ^ (B_dyad + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hB_le_4L1R : (B_dyad : ℝ) ≤ 4 * L1R := by
    have hL1R_ge10 : (10 : ℝ) ≤ L1R := by
      have hexp : L2M ^ (3 : ℕ) / 6 ≤ Real.exp L2M := cube_div_six_le_exp_m126 (by linarith only [hL2M_ge15])
      have hsq : (10 : ℝ) ^ 30 ≤ L2M ^ (2 : ℕ) := by nlinarith only [hL2M_ge15]
      have hcb : (10 : ℝ) ^ 45 ≤ L2M ^ (3 : ℕ) := by
        rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]; nlinarith only [hsq, hL2M_ge15]
      have hlogR_ge : Real.exp L2M / 2 ≤ L1R :=
        le_trans hlogM_ge (Real.log_le_log hM_pos (by exact_mod_cast (by omega : M_z ≤ R + 2)))
      linarith only [hlogR_ge, hexp, hcb]
    dsimp only [B_dyad]; push_cast
    refine max_le (by linarith only [hL1R_ge10]) ?_
    set N_d : ℕ := ⌈H / Real.log 2⌉₊ + 1
    have hNd_ge2 : 2 ≤ N_d := by
      have h1 : 1 ≤ ⌈H / Real.log 2⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.ceil_eq_zero.mp h0
        have hpos : 0 < H / Real.log 2 := div_pos hH_pos (Real.log_pos (by norm_num))
        linarith only [this, hpos])
      omega
    have hclog_le : (Nat.clog 2 N_d : ℝ) ≤ 2 * Real.log (N_d : ℝ) + 1 := by
      have h1 : 2 ^ (Nat.clog 2 N_d - 1) < N_d := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < N_d)
      have h1r : ((2 : ℝ) ^ (Nat.clog 2 N_d - 1)) < (N_d : ℝ) := by exact_mod_cast h1
      have hlog := Real.log_lt_log (pow_pos (by norm_num) _) h1r
      rw [Real.log_pow] at hlog
      have hpos_c : 1 ≤ Nat.clog 2 N_d := by
        by_contra h0; push Not at h0
        have heq0 : Nat.clog 2 N_d = 0 := by omega
        have hle := Nat.le_pow_clog (by norm_num : 1 < 2) N_d
        rw [heq0] at hle; omega
      have hsub : ((Nat.clog 2 N_d - 1 : ℕ) : ℝ) = (Nat.clog 2 N_d : ℝ) - 1 := by
        rw [Nat.cast_sub hpos_c]; simp
      rw [hsub] at hlog
      nlinarith only [hlog, log_two_ge_half_m126, show (0 : ℝ) ≤ (Nat.clog 2 N_d : ℝ) - 1 by rw [← hsub]; exact Nat.cast_nonneg _]
    have hNd_le_4R : (N_d : ℝ) ≤ 4 * ((R : ℝ) + 2) := by
      dsimp only [N_d]; push_cast
      have hceil : (⌈H / Real.log 2⌉₊ : ℝ) < H / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg hH_pos.le (Real.log_pos (by norm_num)).le)
      have hdiv : H / Real.log 2 ≤ 2 * (R : ℝ) := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num))]
        nlinarith only [hH_le_R, log_two_ge_half_m126, hR_r2]
      linarith only [hceil, hdiv, hR_r2]
    have hlog_Nd : Real.log (N_d : ℝ) ≤ L1R + 2 := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < N_d)) hNd_le_4R
      rw [Real.log_mul (by norm_num) (by linarith only [hR_r2] : ((R : ℝ) + 2) ≠ 0)] at h1
      dsimp only [L1R]; linarith only [h1, log_four_le_two_m126]
    linarith only [hclog_le, hlog_Nd, hL1R_ge10]
  obtain ⟨j₀, hj₀_mem, hdich⟩ := exists_weighted_dyadic_largeVal_bucket_dichotomy
    (a := z) (T := T_z) (B := B_dyad) (ε := ε) hTz hB_ge1 hε_pos hvp_lt hMz_ge2 (by linarith only [hlarge_z, hH_pos])
  set S_j : Finset ℕ := (largeValPrimes z T_z).filter (fun p => 2 ^ j₀ ≤ z.factorization p ∧ z.factorization p < 2 ^ (j₀ + 1))
  set m : ℕ := 2 ^ j₀
  set M_j : ℕ := ∏ p ∈ S_j, p
  have hSj_sub_Sz : S_j ⊆ largeValPrimes z T_z := Finset.filter_subset _ _
  have hSj_sub_z : S_j ⊆ z.primeFactors := Finset.Subset.trans hSj_sub_Sz (Finset.filter_subset _ _)
  rcases hdich with ⟨hMj_big, hmlog_ge⟩ | ⟨hMj_small, hB_Wj_ge⟩
  · -- **Regime B2b (Heavy big dyadic bucket!)**: `composite_base_multiCone_multiscale_sheared_kill` (Thm 126.3)!
    have hSj_ne : S_j.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hMj1 : M_j = 1 := by dsimp only [M_j]; rw [hempty, Finset.prod_empty]
      have hgt1 : (1 : ℝ) < (M_z : ℝ) ^ (ε / 2) := Real.one_lt_rpow (by linarith only [hMz_r2]) (half_pos hε_pos)
      change (M_z : ℝ) ^ (ε / 2) < (M_j : ℝ) at hMj_big
      rw [hMj1] at hMj_big; norm_num at hMj_big; linarith only [hMj_big, hgt1]
    have hMj_le_Mz : M_j ≤ M_z := Nat.le_of_dvd (by omega) (Finset.prod_dvd_prod_of_subset _ _ id hSj_sub_Sz)
    set γ : ℝ := (m : ℝ) * Real.log (M_j : ℝ) / H
    have hγ_ge : (5 / 128 : ℝ) * ε ≤ γ := by
      dsimp only [γ]; rw [le_div_iff₀ hH_pos]
      have h1 := mul_le_mul_of_nonneg_left hlarge_z (by linarith only [hε_pos] : (0 : ℝ) ≤ ε / 16)
      linarith only [h1, hmlog_ge]
    have hγ_pos : 0 < γ := lt_of_lt_of_le (by linarith only [hε_pos]) hγ_ge
    have hγ_le1 : γ ≤ 1 := by
      dsimp only [γ]; rw [div_le_one hH_pos]
      have hlog_prod : Real.log (M_j : ℝ) = ∑ p ∈ S_j, Real.log (p : ℝ) := by
        dsimp only [M_j]; rw [Nat.cast_prod, Real.log_prod]
        intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors (hSj_sub_z hp)).ne_zero
      rw [hlog_prod, Finset.mul_sum]
      calc ∑ p ∈ S_j, (m : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ S_j, (z.factorization p : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_filter.mp hp).2.1)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (hSj_sub_z hp)).one_le))
        _ ≤ ∑ p ∈ z.primeFactors, (z.factorization p : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSj_sub_z fun p hp _ =>
              mul_nonneg (Nat.cast_nonneg _)
                (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
        _ = Real.log (z : ℝ) := hlogz_eq.symm
        _ ≤ H := hz_le_H
    -- Valuation-entropy threshold injection `S_sm_T := S_small ∪ S_le`!
    set T_ve : ℕ := ⌊Real.exp (max 1 G_N)⌋₊
    set S_rem := multiConeRemPrimes S_small 1 N e (x * y)
    set S_le := S_rem.filter (fun p => (x * y).factorization p ≤ T_ve)
    set S_gt := S_rem.filter (fun p => T_ve < (x * y).factorization p)
    set S_sm_T : Finset ℕ := S_small ∪ S_le
    set k_gt : ℕ := S_gt.card
    set k_tot : ℕ := max 1 ((if N = 0 then 0 else 2 * K) + k_gt)
    set L_ab : ℝ := 4 * Real.exp G_N * (L_sm + L_rem)
    set W_ub : ℝ := ((N : ℝ) + 1) * L1R_xy
    have hrem_T_eq : multiConeRemPrimes S_sm_T 1 N e (x * y) = S_gt :=
      multiConeRemPrimes_union_le_eq_gt_m126 S_small 1 N e (x * y) T_ve
    have hktot_ge : (if N = 0 then 0 else 2 * K) + (multiConeRemPrimes S_sm_T 1 N e (x * y)).card ≤ k_tot := by
      rw [hrem_T_eq]; exact le_max_right 1 _
    have hktot_ge1 : 1 ≤ k_tot := le_max_left 1 _
    have hTve_le : (T_ve : ℝ) ≤ 3 * Real.exp G_N := by
      have h1 : (T_ve : ℝ) ≤ Real.exp (max 1 G_N) := Nat.floor_le (Real.exp_pos _).le
      have h2 : max 1 G_N ≤ 1 + G_N := max_le (by linarith only [hGN_nn]) (by linarith only [hGN_nn])
      have h3 : Real.exp (max 1 G_N) ≤ Real.exp 1 * Real.exp G_N := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h2
      have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      nlinarith only [h1, h3, he1, Real.exp_pos G_N]
    have hlog_sm_T : Real.log (coneSmallPart S_sm_T (x * y) : ℝ) ≤ L_ab := by
      have hsm_le := coneSmallPart_union_le_mul_pow_m126 S_small 1 N e (x * y) T_ve
      have hsm_pos : (0 : ℝ) < (coneSmallPart S_sm_T (x * y) : ℝ) := by
        exact_mod_cast (show 0 < coneSmallPart S_sm_T (x * y) from coneSmallPart_pos S_sm_T (x * y))
      have harg : (coneSmallPart S_sm_T (x * y) : ℝ) ≤ ((M_sm : ℝ) + 2) * ((R_rem : ℝ) + 2) ^ T_ve := by
        have h1 : (coneSmallPart S_sm_T (x * y) : ℝ) ≤ (M_sm : ℝ) * (R_rem : ℝ) ^ T_ve := by exact_mod_cast hsm_le
        have h2 : (R_rem : ℝ) ^ T_ve ≤ ((R_rem : ℝ) + 2) ^ T_ve :=
          pow_le_pow_left₀ (Nat.cast_nonneg R_rem) (by linarith) T_ve
        have h3 := mul_le_mul (by linarith : (M_sm : ℝ) ≤ (M_sm : ℝ) + 2) h2
          (pow_nonneg (Nat.cast_nonneg R_rem) T_ve) (by exact_mod_cast (by omega : 0 ≤ M_sm + 2))
        exact le_trans h1 h3
      have hlog := Real.log_le_log hsm_pos harg
      rw [Real.log_mul (by exact_mod_cast (by omega : M_sm + 2 ≠ 0))
            (pow_pos (by exact_mod_cast (by omega : 0 < R_rem + 2)) T_ve).ne', Real.log_pow] at hlog
      have h1 : (T_ve : ℝ) * L_rem ≤ 3 * Real.exp G_N * L_rem := mul_le_mul_of_nonneg_right hTve_le hLrem_nn
      have h2 : 1 ≤ Real.exp G_N := Real.one_le_exp hGN_nn
      dsimp only [L_ab]; nlinarith only [hlog, h1, h2, hLsm_ge1, hLrem_nn]
    have hkgt_DN : (k_gt : ℝ) * (log2R ((R_xy : ℝ) + 2) + Real.log ((N : ℝ) + 2)) ≤ G_N := by
      set D_N : ℝ := log2R ((R_xy : ℝ) + 2) + Real.log ((N : ℝ) + 2)
      have hDN_pos : 0 < D_N := by
        have := log2R_gt_one_m126 ((R_xy : ℝ) + 2)
        have := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
        dsimp only [D_N]; linarith
      have hT_log : max 1 G_N ≤ Real.log ((T_ve : ℝ) + 1) := by
        have hlt : Real.exp (max 1 G_N) < (T_ve : ℝ) + 1 := Nat.lt_floor_add_one _
        have h := Real.log_le_log (Real.exp_pos _) hlt.le
        rwa [Real.log_exp] at h
      have hk_ent : (k_gt : ℝ) * max 1 G_N ≤ E_val :=
        le_trans (mul_le_mul_of_nonneg_left hT_log (Nat.cast_nonneg k_gt))
          (card_gt_mul_log_le_valEntropy_m126 S_small 1 N e (x * y) T_ve)
      by_cases hE0 : E_val = 0
      · have hk0 : (k_gt : ℝ) ≤ 0 := by
          have h1 : (k_gt : ℝ) * 1 ≤ (k_gt : ℝ) * max 1 G_N := mul_le_mul_of_nonneg_left (le_max_left 1 G_N) (Nat.cast_nonneg k_gt)
          linarith only [h1, hk_ent, hE0]
        have hk_eq : (k_gt : ℝ) = 0 := le_antisymm hk0 (Nat.cast_nonneg k_gt)
        rw [hk_eq, zero_mul]; exact hGN_nn
      · have hE_pos : 0 < E_val := lt_of_le_of_ne hE_nn (Ne.symm hE0)
        have hGN_pos : 0 < G_N := Real.sqrt_pos.mpr (mul_pos hE_pos hDN_pos)
        have hkG : (k_gt : ℝ) * G_N ≤ E_val :=
          le_trans (mul_le_mul_of_nonneg_left (le_max_right 1 G_N) (Nat.cast_nonneg k_gt)) hk_ent
        have hsq : G_N * G_N = E_val * D_N := Real.mul_self_sqrt (mul_nonneg hE_nn hDN_pos.le)
        have hmul : ((k_gt : ℝ) * D_N) * G_N ≤ G_N * G_N := by
          have h1 := mul_le_mul_of_nonneg_right hkG hDN_pos.le
          have hre : (k_gt : ℝ) * G_N * D_N = ((k_gt : ℝ) * D_N) * G_N := by ring
          linarith only [h1, hre, hsq]
        exact le_of_mul_le_mul_right hmul hGN_pos
    have hWub_pos : (1 / 2 : ℝ) < W_ub := by dsimp only [W_ub]; nlinarith only [hN1_ge1, hL1Rxy_ge1]
    have hWub_ge : ((N : ℝ) + 1) * Real.log (R_xy : ℝ) ≤ W_ub :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (by omega : 0 < R_xy)) (by linarith)) (by linarith only [hN1_ge1])
    have hm_pos : 1 ≤ m := by dsimp only [m]; exact Nat.one_le_pow j₀ 2 (by norm_num)
    have hm_le_val : ∀ p ∈ S_j, m ≤ z.factorization p := fun p hp => (Finset.mem_filter.mp hp).2.1
    have ⟨hg1, hg2, hg3, hg4⟩ :=
      composite_valEntropy_subcase2b_four_goals (R := R) (R_xy := R_xy) (N := N) (K := K)
        (k_gt := k_gt) (k_tot := k_tot) (M_top := M_z) (T_z := T_z)
        (H := H) (γ := γ) (G_N := G_N) (L_sm := L_sm) (L_rem := L_rem) (U_poly := U_poly) (C₀ := C₀)
        hR_ge2 hRxy_le_R hRxy_ge1 hTz hC₀_ge180 hktot_ge1 rfl hMz_ge2 hL2M_ge15 hε_le
        hlogM_ge hlogM10_le heps2_logM hγ_ge hGN_nn hkgt_DN hLsm_ge1 hLrem_nn rfl hH_gt_H₀
    exact composite_base_multiCone_multiscale_sheared_kill S_sm_T S_j e hx hy hz hxy hxz hyz hrel
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos G_N).le) (by linarith only [hLsmLrem_ge1]))
      hlog_sm_T hWub_pos hWub_ge hktot_ge hktot_ge1 hMz_ge2
      hε_pos hε_le hH_pos hH_le_R hx_le_H hy_le_H hxy_sum hSj_ne hSj_sub_z hm_pos hm_le_val
      hMj_le_Mz hMj_big hγ_pos hγ_le1 hM_eps2 hg1 hg2 hg3 hg4
  · -- **Regime B2a (Small heavy dyadic bucket)**: `sum_padic_valEntropy_multiCone_bound` + `B_dyad ≤ 4 * L1R` + bootstrap!
    have hpad := sum_padic_valEntropy_multiCone_bound (S_small := S_small) (S := S_j)
      (N := N) (e := e) hx hy hz hxy hxz hyz hrel hSj_sub_z
    dsimp only at hpad
    rw [← hB200_eq, max_eq_right hH_ge2] at hpad
    have hMj_le_Mz : (M_j : ℝ) ≤ (M_z : ℝ) := by
      have h1 : (M_z : ℝ) ^ (ε / 2) ≤ (M_z : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hMz_ge1 (by linarith only [hε_le])
      rw [Real.rpow_one] at h1
      exact le_trans hMj_small h1
    have hlogMj_le : Real.log ((M_j : ℝ) + 2) ≤ Real.log ((M_z : ℝ) + 2) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M_j + 2)) (by linarith only [hMj_le_Mz])
    have hlogMz2_nn : 0 ≤ Real.log ((M_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg M_z)
    have hH_bd : H ≤ 10 * L1R * (M_z : ℝ) ^ (ε / 2) * B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) *
        (Real.log (1 * H + 2) + (Real.log ((M_z : ℝ) + 2) + 2 * U_poly)) ^ (3 : ℕ) := by
      rw [one_mul]
      have hU_le : Real.log ((M_j : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
          Real.log (W_mc + 2) + Real.log (H + 2) + 4 ≤ Real.log (H + 2) + (Real.log ((M_z : ℝ) + 2) + 2 * U_poly) := by
        have h1 : Real.log (L_sm + L_rem + 2) + Real.log (W_mc + 2) + 2 ≤ U_poly := by
          have h1' : Real.log (L_sm + L_rem + 2) ≤ Real.log (L_sm + L1R + 2) :=
            Real.log_le_log (by linarith only [hLsmLrem_ge1]) (by linarith only [hLrem_le_L1R])
          have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg T_z)
          have a4 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
          dsimp only [U_poly]; linarith only [h1', a3, a4]
        linarith only [hlogMj_le, h1, hUpoly_ge2]
      have hU_nn : 0 ≤ Real.log ((M_j : ℝ) + 2) + Real.log (L_sm + L_rem + 2) +
          Real.log (W_mc + 2) + Real.log (H + 2) + 4 := by
        have a0 : 0 ≤ Real.log ((M_j : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg M_j)
        have a1 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsmLrem_ge1])
        have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
        have a3 : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
        linarith only [a0, a1, a2, a3]
      have hU3 := pow_le_pow_left₀ hU_nn hU_le 3
      have hsum_le : ∑ p ∈ S_j, (z.factorization p : ℝ) * Real.log (p : ℝ) ≤
          B200 * (M_z : ℝ) ^ (ε / 2) * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) *
            (Real.log (H + 2) + (Real.log ((M_z : ℝ) + 2) + 2 * U_poly)) ^ (3 : ℕ) := by
        have hm1 := mul_le_mul_of_nonneg_left hMj_small (by linarith only [hB200_ge1] : 0 ≤ B200)
        have hWexp_nn : 0 ≤ W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) :=
          mul_nonneg (mul_nonneg (by linarith only [hWmc_ge2]) (Real.exp_pos _).le) (sq_nonneg _)
        have hm2 := mul_le_mul_of_nonneg_right hm1 hWexp_nn
        have hm3 := mul_le_mul hm2 hU3 (pow_nonneg hU_nn 3)
          (mul_nonneg (mul_nonneg (by linarith only [hB200_ge1]) (Real.rpow_nonneg hM_pos.le _)) hWexp_nn)
        have hre : ∀ (a b c d e : ℝ), a * b * (c * d * e) = a * b * c * d * e := fun _ _ _ _ _ => by ring
        rw [hre, hre] at hm3
        exact le_trans hpad hm3
      have hWj_nn : 0 ≤ ∑ p ∈ S_j, (z.factorization p : ℝ) * Real.log (p : ℝ) :=
        Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (hSj_sub_z hp)).one_le))
      have ha : (15 / 32 : ℝ) * H ≤ (B_dyad : ℝ) * (∑ p ∈ S_j, (z.factorization p : ℝ) * Real.log (p : ℝ)) := by
        linarith only [hlarge_z, hB_Wj_ge]
      have hb := mul_le_mul hB_le_4L1R hsum_le hWj_nn (by linarith only [hL1R_ge1])
      have hnn : 0 ≤ L1R * (M_z : ℝ) ^ (ε / 2) * B200 * W_mc * Real.exp (480 * G_N) * (L_sm + L_rem) ^ (2 : ℕ) *
          (Real.log (H + 2) + (Real.log ((M_z : ℝ) + 2) + 2 * U_poly)) ^ (3 : ℕ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (by linarith only [hL1R_ge1]) (Real.rpow_nonneg hM_pos.le _)) (by linarith only [hB200_ge1]))
          (by linarith only [hWmc_ge2])) (Real.exp_pos _).le) (sq_nonneg _))
          (pow_nonneg (by
            have : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
            linarith only [this, hlogMz2_nn, hUpoly_ge2]) 3)
      have hre1 : ∀ (a b c d e f g h : ℝ), a * b * (c * d * e * f * g * h) = a * (b * d * c * e * f * g * h) :=
        fun _ _ _ _ _ _ _ _ => by ring
      have hre2 : ∀ (a b c d e f g h : ℝ), a * b * c * d * e * f * g * h = a * (b * c * d * e * f * g * h) :=
        fun _ _ _ _ _ _ _ _ => by ring
      rw [hre1] at hb; rw [hre2]; linarith only [ha, hb, hnn]
    have hS_ge2 : (2 : ℝ) ≤ Real.log (M_z : ℝ) := by
      have hcb := cube_div_six_le_exp_m126 (by linarith only [hL2M_ge15] : 0 ≤ L2M)
      have hsq : (10 : ℝ) ^ 30 ≤ L2M ^ (2 : ℕ) := by nlinarith only [hL2M_ge15]
      have hcb' : (10 : ℝ) ^ 45 ≤ L2M ^ (3 : ℕ) := by
        rw [show L2M ^ (3 : ℕ) = L2M ^ (2 : ℕ) * L2M by ring]; nlinarith only [hsq, hL2M_ge15]
      linarith only [hlogM_ge, hcb, hcb']
    have hrest : L1R ≤ ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) := by
      have ha : 1 ≤ ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R * L1R_xy ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (by linarith only [hTz1_ge2]) hN1_ge1) hL1R_ge1) (one_le_pow₀ hL1Rxy_ge1)
      have hm := le_mul_of_one_le_right (by linarith only [hL1R_ge1] : 0 ≤ L1R) ha
      linarith only [hm, show L1R * (((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R * L1R_xy ^ (2 : ℕ)) =
        ((T_z : ℝ) + 1) * ((N : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) by ring]
    have hH_le_Hb : H ≤ H_bound :=
      thm126_4_regimeB2a_boot_m126 hB200_ge1 hB200_le_80 hlogB200 hC₀_pos hC₀_ge180
        hL1R_ge1 hMz_r2 hε_pos hε_le hWmc_ge2 hGN_nn hLsmLrem_ge1 hUpoly_ge2
        hlogL1R_le_U hlogWmc_le_U hlogLsmLrem_le_U hS_ge2 hlogM10_le hM20_le_exp hrest hH_bd
    linarith only [hH_le_Hb, hH_gt]

/-! ### Theorem 126.5: 무제곱 계수 + 무제한 제3항 일반화 다중거듭제곱 Fermat–Catalan 정리 -/

private lemma finsupp_sum_apply_m126 {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (p : ℕ) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma nat_prime_dvd_finset_prod_m126 {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at h; exact absurd h hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma div_log_max_three_mono_m126 {x y : ℝ} (_hx : 0 < x) (hxy : x ≤ y) :
    x / Real.log (max 3 x) ≤ y / Real.log (max 3 y) := by
  have hl1 : 0 < Real.log (max 3 x) := Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 3 x))
  have hl2 : 0 < Real.log (max 3 y) := Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 3 y))
  have hcase_ge3 : ∀ {a b : ℝ}, 3 ≤ a → a ≤ b → a / Real.log a ≤ b / Real.log b := fun {a b} ha hab => by
    have hla : 1 ≤ Real.log a := le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) ha)
    have hlb : 1 ≤ Real.log b := le_trans hla (Real.log_le_log (by linarith only [ha]) hab)
    rw [div_le_div_iff₀ (by linarith only [hla]) (by linarith only [hlb])]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith only [ha, hab] : 0 < b) (by linarith only [ha] : 0 < a))
    rw [Real.log_div (by linarith only [ha, hab]) (by linarith only [ha])] at h1
    have h2 : a * (Real.log b - Real.log a) ≤ b - a := by
      have hm := mul_le_mul_of_nonneg_left h1 (by linarith only [ha] : 0 ≤ a)
      have heq : a * (b / a - 1) = b - a := by field_simp [(by linarith only [ha] : a ≠ 0)]
      linarith only [hm, heq]
    have h3 : b - a ≤ (b - a) * Real.log a := le_mul_of_one_le_right (by linarith only [hab]) hla
    nlinarith only [h2, h3]
  by_cases hy3 : y ≤ 3
  · rw [max_eq_left (le_trans hxy hy3), max_eq_left hy3]
    exact div_le_div_of_nonneg_right hxy (Real.log_pos (by norm_num)).le
  · push Not at hy3
    rw [max_eq_right hy3.le]
    by_cases hx3 : 3 ≤ x
    · rw [max_eq_right hx3]; exact hcase_ge3 hx3 hxy
    · push Not at hx3
      rw [max_eq_left hx3.le]
      exact le_trans (div_le_div_of_nonneg_right hx3.le (Real.log_pos (by norm_num)).le) (hcase_ge3 le_rfl hy3.le)

private lemma subpoly_E_mono_m126 {a b : ℕ} (hab : a ≤ b) :
    Real.log ((a : ℝ) + 2) * ((log3R ((a : ℝ) + 2)) ^ (3 : ℕ) / log2R ((a : ℝ) + 2)) ≤
      Real.log ((b : ℝ) + 2) * ((log3R ((b : ℝ) + 2)) ^ (3 : ℕ) / log2R ((b : ℝ) + 2)) := by
  have h1 : Real.log ((a : ℝ) + 2) / log2R ((a : ℝ) + 2) ≤
      Real.log ((b : ℝ) + 2) / log2R ((b : ℝ) + 2) := by
    unfold log2R
    exact div_log_max_three_mono_m126 (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) a]))
      (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + 2 ≤ b + 2)))
  have h2 : (log3R ((a : ℝ) + 2)) ^ (3 : ℕ) ≤ (log3R ((b : ℝ) + 2)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (lt_trans zero_lt_one (log3R_gt_one_m126 _)).le
      (log3R_mono_m126 (by positivity) (by exact_mod_cast (by omega : a + 2 ≤ b + 2))) 3
  have hm := mul_le_mul h1 h2 (pow_nonneg (lt_trans zero_lt_one (log3R_gt_one_m126 _)).le 3)
    (div_nonneg (log_add_two_nonneg_m126 (Nat.cast_nonneg b)) (lt_trans zero_lt_one (log2R_gt_one_m126 _)).le)
  have hre1 : Real.log ((a : ℝ) + 2) * ((log3R ((a : ℝ) + 2)) ^ (3 : ℕ) / log2R ((a : ℝ) + 2)) =
      (Real.log ((a : ℝ) + 2) / log2R ((a : ℝ) + 2)) * (log3R ((a : ℝ) + 2)) ^ (3 : ℕ) := by ring
  have hre2 : Real.log ((b : ℝ) + 2) * ((log3R ((b : ℝ) + 2)) ^ (3 : ℕ) / log2R ((b : ℝ) + 2)) =
      (Real.log ((b : ℝ) + 2) / log2R ((b : ℝ) + 2)) * (log3R ((b : ℝ) + 2)) ^ (3 : ℕ) := by ring
  rwa [hre1, hre2]

/-- 모든 `W ≥ 1`에 대해 `(log(W + 2) + 2)^2 * (log(log(W + 2) + 2) + 2)^3 ≤ exp(64 * E_W)`! -/
private lemma polylog_W_le_exp_64_EW_m126 {W : ℕ} (hW : 1 ≤ W) :
    let L_W : ℝ := Real.log ((W : ℝ) + 2)
    let E_W : ℝ := L_W * ((log3R ((W : ℝ) + 2)) ^ (3 : ℕ) / log2R ((W : ℝ) + 2))
    (L_W + 2) ^ (2 : ℕ) * (Real.log (L_W + 2) + 2) ^ (3 : ℕ) ≤ Real.exp (64 * E_W) := by
  intro L_W E_W
  have hLW_ge1 : 1 ≤ L_W :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ W + 2)))
  have hL2_gt1 : 1 < log2R ((W : ℝ) + 2) := log2R_gt_one_m126 _
  have hL3_gt1 : 1 < log3R ((W : ℝ) + 2) := log3R_gt_one_m126 _
  have hEW_lb : L_W / log2R ((W : ℝ) + 2) ≤ E_W := by
    have hD3 : (1 : ℝ) ≤ (log3R ((W : ℝ) + 2)) ^ (3 : ℕ) := one_le_pow₀ hL3_gt1.le
    have h1 := le_mul_of_one_le_right (div_nonneg (by linarith only [hLW_ge1]) (by linarith only [hL2_gt1])) hD3
    dsimp only [E_W]; linarith only [h1, show L_W / log2R ((W : ℝ) + 2) * (log3R ((W : ℝ) + 2)) ^ (3 : ℕ) =
      L_W * ((log3R ((W : ℝ) + 2)) ^ (3 : ℕ) / log2R ((W : ℝ) + 2)) by ring]
  by_cases hsmall : L_W ≤ 3
  · have hL2_eq : log2R ((W : ℝ) + 2) = Real.log 3 := by dsimp only [log2R]; rw [max_eq_left hsmall]
    have hEW_half : (1 : ℝ) / 2 ≤ E_W := by
      have h1 : (1 : ℝ) / 2 ≤ L_W / Real.log 3 := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith only [log_three_ge_one_m126])]
        linarith only [hLW_ge1, log_three_le_two_m126]
      rw [← hL2_eq] at h1
      exact le_trans h1 hEW_lb
    have hlhs_le : (L_W + 2) ^ (2 : ℕ) * (Real.log (L_W + 2) + 2) ^ (3 : ℕ) ≤ 25 * 64 := by
      have ha : (L_W + 2) ^ (2 : ℕ) ≤ 25 := by nlinarith only [hLW_ge1, hsmall]
      have hb : Real.log (L_W + 2) + 2 ≤ 4 := by
        have h2 : Real.log (L_W + 2) ≤ 2 := by
          have h5e : (5 : ℝ) ≤ Real.exp 2 := by
            have he25 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h2' := pow_le_pow_left₀ (by norm_num) he25.le 2
            rw [← Real.exp_natCast_mul] at h2'; norm_num at h2'; linarith only [h2']
          have hlog5 : Real.log 5 ≤ 2 := by
            have h' := Real.log_le_log (by norm_num) h5e; rwa [Real.log_exp] at h'
          exact le_trans (Real.log_le_log (by linarith only [hLW_ge1]) (by linarith only [hsmall])) hlog5
        linarith only [h2]
      have hnn : 0 ≤ Real.log (L_W + 2) + 2 := by
        have := Real.log_nonneg (by linarith only [hLW_ge1] : 1 ≤ L_W + 2); linarith only [this]
      have hc : (Real.log (L_W + 2) + 2) ^ (3 : ℕ) ≤ 64 := by
        have := pow_le_pow_left₀ hnn hb 3; norm_num at this; exact this
      exact mul_le_mul ha hc (pow_nonneg hnn 3) (by norm_num)
    have hrhs_ge : (25 * 64 : ℝ) ≤ Real.exp (64 * E_W) := by
      have h32 : (32 : ℝ) ≤ 64 * E_W := by linarith only [hEW_half]
      have hcb := cube_div_six_le_exp_m126 (by norm_num : (0 : ℝ) ≤ 32)
      norm_num at hcb
      exact le_trans (by linarith only [hcb]) (Real.exp_le_exp.mpr h32)
    exact le_trans hlhs_le hrhs_ge
  · push Not at hsmall
    have hL2_eq : log2R ((W : ℝ) + 2) = Real.log L_W := by dsimp only [log2R]; rw [max_eq_right hsmall.le]
    have hlogLW_ge1 : 1 ≤ Real.log L_W := le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) hsmall.le)
    have hlog_lhs_pos : 0 < (L_W + 2) ^ (2 : ℕ) * (Real.log (L_W + 2) + 2) ^ (3 : ℕ) := by
      have : 0 ≤ Real.log (L_W + 2) := Real.log_nonneg (by linarith only [hLW_ge1])
      positivity
    rw [← Real.log_le_iff_le_exp hlog_lhs_pos,
        Real.log_mul (pow_pos (by linarith only [hLW_ge1]) 2).ne'
          (pow_pos (by have := Real.log_nonneg (by linarith only [hLW_ge1] : 1 ≤ L_W + 2); linarith only [this]) 3).ne',
        Real.log_pow, Real.log_pow]
    push_cast
    have hlogLW2 : Real.log (L_W + 2) ≤ 2 * Real.log L_W := by
      have hsq : L_W + 2 ≤ L_W ^ (2 : ℕ) := by nlinarith only [hsmall]
      have h1 := Real.log_le_log (by linarith only [hLW_ge1]) hsq
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hloglog : Real.log (Real.log (L_W + 2) + 2) ≤ 4 * Real.log L_W := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log (L_W + 2) + 2 by
        have := Real.log_nonneg (by linarith only [hLW_ge1] : 1 ≤ L_W + 2); linarith only [this])
      linarith only [h1, hlogLW2, hlogLW_ge1]
    have hsq_log : (Real.log L_W) ^ (2 : ℕ) ≤ 4 * L_W := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith only [hLW_ge1]) ((1 : ℝ) / 2))
      rw [Real.log_rpow (by linarith only [hLW_ge1])] at hsub
      have h1 : Real.log L_W ≤ 2 * L_W ^ ((1 : ℝ) / 2) := by linarith only [hsub]
      have h2 := pow_le_pow_left₀ (by linarith only [hlogLW_ge1]) h1 2
      rw [mul_pow, ← Real.rpow_natCast (L_W ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by linarith only [hLW_ge1])] at h2
      norm_num at h2; exact h2
    have h16_le : 16 * Real.log L_W ≤ 64 * (L_W / Real.log L_W) := by
      rw [show 64 * (L_W / Real.log L_W) = (64 * L_W) / Real.log L_W by ring,
          le_div_iff₀ (by linarith only [hlogLW_ge1])]
      nlinarith only [hsq_log]
    rw [hL2_eq] at hEW_lb
    linarith only [hlogLW2, hloglog, h16_le, hEW_lb]

set_option maxHeartbeats 1600000 in
/-- **주정리 126.5 (`unconditional_composite_sheared_squarefree_coeff_multi_power_fermat_catalan_unbounded_third_term`)**:
**임의의 거대 무제곱 계수 $u_{\mathrm{sq}}, v_{\mathrm{sq}}, d$ 및 무제한 소인수 개수 $\omega(w) \to \infty$ 제3항을 갖는
일반화 다중거듭제곱 Fermat–Catalan 방정식**
$$A_0 u_{\mathrm{sq}} \prod_{i=1}^{K_1} x_i^{p_i} + B_0 v_{\mathrm{sq}} \prod_{j=1}^{K_2} y_j^{q_j} = d w^2$$
에 대한 **무조건 부다항식-$W$ + 다항로그 상계**:
- 모든 지수 $p_i, q_j$에 **완전 무관**!
- $E_{\mathrm{val}}(xy) = 0$이므로 $\exp(520 G_N) = 1$ — $u_{\mathrm{sq}}, v_{\mathrm{sq}}$의 소인수 개수 $\omega(u_{\mathrm{sq}} v_{\mathrm{sq}}) \to \infty$와
  거대 소인수에도 **지수적 근기 손실 0**!
- $w$의 소인수 개수 $\omega(w) \to \infty$가 무제한이어도, $W = \operatorname{rad}(w)$는 오직
  $\exp\!\left(C_M \frac{\log(W+2)(\log_3(W+2))^3}{\log_2(W+2)}\right) = W^{o(1)}$에만 등장! -/
theorem unconditional_composite_sheared_squarefree_coeff_multi_power_fermat_catalan_unbounded_third_term :
    ∃ C₀ C_M : ℝ, 0 < C₀ ∧ 0 < C_M ∧
      ∀ {K₁ K₂ A₀ B₀ u_sq v_sq d w N : ℕ}
        (x_b p_e : Fin K₁ → ℕ) (y_b q_e : Fin K₂ → ℕ),
        1 ≤ A₀ → 1 ≤ B₀ → 1 ≤ u_sq → 1 ≤ v_sq → 1 ≤ d → 1 ≤ w →
        Squarefree u_sq → Squarefree v_sq → Squarefree d →
        A₀.Coprime (u_sq * ∏ i : Fin K₁, x_b i) →
        B₀.Coprime (v_sq * ∏ j : Fin K₂, y_b j) →
        u_sq.Coprime (∏ i : Fin K₁, x_b i) →
        v_sq.Coprime (∏ j : Fin K₂, y_b j) →
        d.Coprime w →
        (∀ i : Fin K₁, 1 ≤ x_b i ∧ 1 ≤ p_e i) →
        (∀ j : Fin K₂, 1 ≤ y_b j ∧ 1 ≤ q_e j) →
        (∀ i₁ i₂ : Fin K₁, i₁ ≠ i₂ → (x_b i₁).Coprime (x_b i₂)) →
        (∀ j₁ j₂ : Fin K₂, j₁ ≠ j₂ → (y_b j₁).Coprime (y_b j₂)) →
        (∀ i : Fin K₁, ∀ q, (x_b i).factorization q ≤ N) →
        (∀ j : Fin K₂, ∀ q, (y_b j).factorization q ≤ N) →
        let x : ℕ := A₀ * u_sq * ∏ i : Fin K₁, (x_b i) ^ (p_e i)
        let y : ℕ := B₀ * v_sq * ∏ j : Fin K₂, (y_b j) ^ (q_e j)
        let z : ℕ := d * w ^ 2
        x.Coprime y → x + y = z →
        let R_xy : ℕ := rad (x * y)
        let W : ℕ := rad w
        let W_mc : ℝ := multiConeWeight (K₁ + K₂) N R_xy
        let L_xy : ℝ := Real.log ((R_xy : ℝ) + 2)
        let L_AB : ℝ := Real.log ((A₀ * B₀ : ℝ) + 2)
        let L_sq : ℝ := Real.log ((u_sq * v_sq : ℝ) + 2)
        let L_d : ℝ := Real.log ((d : ℝ) + 2)
        let E_W : ℝ := Real.log ((W : ℝ) + 2) *
          ((log3R ((W : ℝ) + 2)) ^ (3 : ℕ) / log2R ((W : ℝ) + 2))
        Real.log (z : ℝ) ≤
          C₀ * Real.exp (C_M * E_W) * W_mc *
            ((N : ℝ) + 1) * (L_xy + L_d + 2) ^ (2 : ℕ) * L_xy ^ (2 : ℕ) *
            (L_AB + L_sq) ^ (2 : ℕ) *
            (Real.log (W_mc + 2) + Real.log (L_AB + L_xy + L_d + 2) +
              Real.log ((N : ℝ) + 2) + 2) ^ (3 : ℕ) := by
  obtain ⟨C₀, C_M, hC₀_pos, hCM_pos, hmain⟩ :=
    unconditional_composite_sheared_multiCone_valEntropy_unbounded_third_term_abc
  refine ⟨2 * C₀, C_M + 64, by linarith only [hC₀_pos], by linarith only [hCM_pos], ?_⟩
  intro K₁ K₂ A₀ B₀ u_sq v_sq d w N x_b p_e y_b q_e
    hA₀ hB₀ husq hvsq hd hw hsf_u hsf_v hsf_d hcop_A hcop_B hcop_u hcop_v hcop_dw
    hxb hyb hcop_x hcop_y hNx hNy x y z hcop_xy hsum R_xy W W_mc L_xy L_AB L_sq L_d E_W
  have hpx_pos : 1 ≤ ∏ i : Fin K₁, (x_b i) ^ (p_e i) :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun i _ => pow_pos (by have := (hxb i).1; omega) _).ne'
  have hpy_pos : 1 ≤ ∏ j : Fin K₂, (y_b j) ^ (q_e j) :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun j _ => pow_pos (by have := (hyb j).1; omega) _).ne'
  have hx_pos : 1 ≤ x := Nat.mul_pos (Nat.mul_pos hA₀ husq) hpx_pos
  have hy_pos : 1 ≤ y := Nat.mul_pos (Nat.mul_pos hB₀ hvsq) hpy_pos
  have hz_pos : 1 ≤ z := Nat.mul_pos hd (pow_pos hw 2)
  have hcop_xz : x.Coprime z := by rw [← hsum]; exact Nat.coprime_self_add_right.mpr hcop_xy
  have hcop_yz : y.Coprime z := by rw [← hsum, add_comm]; exact Nat.coprime_self_add_right.mpr hcop_xy.symm
  set S_small : Finset ℕ := (A₀ * B₀).primeFactors
  set e_vec : Fin (K₁ + K₂) → ℕ := Fin.addCases p_e q_e
  -- Helper 1: Every `p ∈ multiConeRemPrimes S_small 1 N e_vec (x * y)` divides `u_sq * v_sq` with valuation `1`!
  have hrem_sqfree : ∀ p ∈ multiConeRemPrimes S_small 1 N e_vec (x * y),
      p ∣ u_sq * v_sq ∧ (x * y).factorization p = 1 := fun p hp => by
    have hp_filt := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hp_filt.1
    have hp_not_sm : p ∉ S_small := hp_filt.2.1
    have hp_not_A0 : ¬ p ∣ A₀ := fun h => hp_not_sm (Nat.mem_primeFactors.mpr
      ⟨hpr, dvd_mul_of_dvd_left h B₀, by positivity⟩)
    have hp_not_B0 : ¬ p ∣ B₀ := fun h => hp_not_sm (Nat.mem_primeFactors.mpr
      ⟨hpr, dvd_mul_of_dvd_right h A₀, by positivity⟩)
    have hp_xy : p ∣ x * y := Nat.dvd_of_mem_primeFactors hp_filt.1
    rcases hpr.dvd_mul.mp hp_xy with hpx | hpy
    · have hp_not_y : ¬ p ∣ y := fun h => hpr.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hpx h)
      have hv_xy : (x * y).factorization p = x.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_not_y, add_zero]
      have hp_not_prod : ¬ p ∣ ∏ i : Fin K₁, (x_b i) ^ (p_e i) := fun hprod => by
        obtain ⟨i₀, _, hi₀⟩ := nat_prime_dvd_finset_prod_m126 hpr hprod
        have hp_xi0 : p ∣ x_b i₀ := hpr.dvd_of_dvd_pow hi₀
        have hp_not_usq : ¬ p ∣ u_sq := fun hu =>
          hpr.not_dvd_one (hcop_u ▸ Nat.dvd_gcd hu (dvd_trans hp_xi0 (Finset.dvd_prod_of_mem x_b (Finset.mem_univ i₀))))
        have hv_x : x.factorization p = p_e i₀ * (x_b i₀).factorization p := by
          dsimp only [x]
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
              Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hp_not_A0, Nat.factorization_eq_zero_of_not_dvd hp_not_usq,
              zero_add, zero_add, Nat.factorization_prod (fun i _ => pow_ne_zero _ (by have := (hxb i).1; omega)),
              finsupp_sum_apply_m126]
          rw [Finset.sum_eq_single i₀]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          · intro i _ hne
            have hnot : ¬ p ∣ (x_b i) ^ (p_e i) := fun h =>
              hpr.not_dvd_one ((hcop_x i₀ i hne.symm) ▸ Nat.dvd_gcd hp_xi0 (hpr.dvd_of_dvd_pow h))
            exact Nat.factorization_eq_zero_of_not_dvd hnot
          · intro habs; exact absurd (Finset.mem_univ i₀) habs
        have hxi_ge1 : 1 ≤ (x_b i₀).factorization p := by
          have hne : (x_b i₀).factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (Nat.support_factorization (x_b i₀) ▸ Nat.mem_primeFactors.mpr ⟨hpr, hp_xi0, by have := (hxb i₀).1; omega⟩)
          omega
        apply hp_filt.2.2
        refine ⟨Fin.castAdd K₂ i₀, (by have := (hxb i₀).2; dsimp only [e_vec]; rw [Fin.addCases_left]; omega),
          (x_b i₀).factorization p, hxi_ge1, hNx i₀ p, ?_⟩
        rw [hv_xy, hv_x, one_mul]
        have he_eq : e_vec (Fin.castAdd K₂ i₀) = p_e i₀ := by dsimp only [e_vec]; exact Fin.addCases_left i₀
        rw [he_eq]; ring
      have hp_usq : p ∣ u_sq := by
        dsimp only [x] at hpx
        exact ((hpr.dvd_mul.mp ((hpr.dvd_mul.mp hpx).resolve_right hp_not_prod)).resolve_left hp_not_A0)
      have hv_usq : u_sq.factorization p = 1 := by
        have hle : u_sq.factorization p ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hsq : p * p ∣ u_sq :=
            dvd_trans (show p * p ∣ p ^ u_sq.factorization p by rw [← sq]; exact pow_dvd_pow p (by omega)) (Nat.ordProj_dvd u_sq p)
          exact hpr.prime.not_isUnit (hsf_u p hsq)
        have hge : 1 ≤ u_sq.factorization p := by
          have hne : u_sq.factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (Nat.support_factorization u_sq ▸ Nat.mem_primeFactors.mpr ⟨hpr, hp_usq, by omega⟩)
          omega
        omega
      refine ⟨dvd_mul_of_dvd_left hp_usq v_sq, ?_⟩
      rw [hv_xy]; dsimp only [x]
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hp_not_A0, Nat.factorization_eq_zero_of_not_dvd hp_not_prod,
          zero_add, add_zero, hv_usq]
    · have hp_not_x : ¬ p ∣ x := fun h => hpr.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd h hpy)
      have hv_xy : (x * y).factorization p = y.factorization p := by
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_not_x, zero_add]
      have hp_not_prod : ¬ p ∣ ∏ j : Fin K₂, (y_b j) ^ (q_e j) := fun hprod => by
        obtain ⟨j₀, _, hj₀⟩ := nat_prime_dvd_finset_prod_m126 hpr hprod
        have hp_yj0 : p ∣ y_b j₀ := hpr.dvd_of_dvd_pow hj₀
        have hp_not_vsq : ¬ p ∣ v_sq := fun hv =>
          hpr.not_dvd_one (hcop_v ▸ Nat.dvd_gcd hv (dvd_trans hp_yj0 (Finset.dvd_prod_of_mem y_b (Finset.mem_univ j₀))))
        have hv_y : y.factorization p = q_e j₀ * (y_b j₀).factorization p := by
          dsimp only [y]
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
              Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hp_not_B0, Nat.factorization_eq_zero_of_not_dvd hp_not_vsq,
              zero_add, zero_add, Nat.factorization_prod (fun j _ => pow_ne_zero _ (by have := (hyb j).1; omega)),
              finsupp_sum_apply_m126]
          rw [Finset.sum_eq_single j₀]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          · intro j _ hne
            have hnot : ¬ p ∣ (y_b j) ^ (q_e j) := fun h =>
              hpr.not_dvd_one ((hcop_y j₀ j hne.symm) ▸ Nat.dvd_gcd hp_yj0 (hpr.dvd_of_dvd_pow h))
            exact Nat.factorization_eq_zero_of_not_dvd hnot
          · intro habs; exact absurd (Finset.mem_univ j₀) habs
        have hyj_ge1 : 1 ≤ (y_b j₀).factorization p := by
          have hne : (y_b j₀).factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (Nat.support_factorization (y_b j₀) ▸ Nat.mem_primeFactors.mpr ⟨hpr, hp_yj0, by have := (hyb j₀).1; omega⟩)
          omega
        apply hp_filt.2.2
        refine ⟨Fin.natAdd K₁ j₀, (by have := (hyb j₀).2; dsimp only [e_vec]; rw [Fin.addCases_right]; omega),
          (y_b j₀).factorization p, hyj_ge1, hNy j₀ p, ?_⟩
        rw [hv_xy, hv_y, one_mul]
        have he_eq : e_vec (Fin.natAdd K₁ j₀) = q_e j₀ := by dsimp only [e_vec]; exact Fin.addCases_right j₀
        rw [he_eq]; ring
      have hp_vsq : p ∣ v_sq := by
        dsimp only [y] at hpy
        exact ((hpr.dvd_mul.mp ((hpr.dvd_mul.mp hpy).resolve_right hp_not_prod)).resolve_left hp_not_B0)
      have hv_vsq : v_sq.factorization p = 1 := by
        have hle : v_sq.factorization p ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hsq : p * p ∣ v_sq :=
            dvd_trans (show p * p ∣ p ^ v_sq.factorization p by rw [← sq]; exact pow_dvd_pow p (by omega)) (Nat.ordProj_dvd v_sq p)
          exact hpr.prime.not_isUnit (hsf_v p hsq)
        have hge : 1 ≤ v_sq.factorization p := by
          have hne : v_sq.factorization p ≠ 0 :=
            Finsupp.mem_support_iff.mp (Nat.support_factorization v_sq ▸ Nat.mem_primeFactors.mpr ⟨hpr, hp_vsq, by omega⟩)
          omega
        omega
      refine ⟨dvd_mul_of_dvd_right hp_vsq u_sq, ?_⟩
      rw [hv_xy]; dsimp only [y]
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hp_not_B0, Nat.factorization_eq_zero_of_not_dvd hp_not_prod,
          zero_add, add_zero, hv_vsq]
  -- Helper 2: `E_val = 0`, `R_rem ≤ u_sq * v_sq`, `M_sm ≤ A₀ * B₀`, `M_z ≤ W`, `rad(x * y * z) ≤ R_xy * d * W`!
  have hEval_zero : multiConeValEntropy S_small 1 N e_vec (x * y) = 0 :=
    multiConeValEntropy_eq_zero_of_squarefree_rem fun p hp => (hrem_sqfree p hp).2.le
  have hRrem_le : multiConeRemRad S_small 1 N e_vec (x * y) ≤ u_sq * v_sq := by
    unfold multiConeRemRad
    have hsub : multiConeRemPrimes S_small 1 N e_vec (x * y) ⊆ (u_sq * v_sq).primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1, (hrem_sqfree p hp).1, by positivity⟩
    have hdvd : (∏ p ∈ multiConeRemPrimes S_small 1 N e_vec (x * y), p) ∣ (u_sq * v_sq) :=
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd (u_sq * v_sq))
    exact Nat.le_of_dvd (by positivity) hdvd
  have hMsm_le : coneSmallPart S_small (x * y) ≤ A₀ * B₀ := by
    have hdvd : coneSmallPart S_small (x * y) ∣ (A₀ * B₀) := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hpr hpk
      by_cases hk0 : k = 0
      · subst hk0; exact one_dvd _
      · have hp_dvd_sm : p ∣ coneSmallPart S_small (x * y) := dvd_trans (dvd_pow_self p hk0) hpk
        have hp_mem : p ∈ (x * y).primeFactors.filter (· ∈ S_small) :=
          coneSmallPart_primeFactors_sub (Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_sm, Nat.one_le_iff_ne_zero.mp (coneSmallPart_pos _ _)⟩)
        have hp_AB : p ∣ A₀ * B₀ := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp_mem).2
        have hpk_xy : p ^ k ∣ x * y := dvd_trans hpk (coneSmallPart_dvd (Nat.mul_pos hx_pos hy_pos))
        have hk_le_xy : k ≤ (x * y).factorization p := (hpr.pow_dvd_iff_le_factorization (Nat.mul_pos hx_pos hy_pos).ne').mp hpk_xy
        rcases hpr.dvd_mul.mp hp_AB with hpA | hpB
        · have hnot_y : ¬ p ∣ y := fun hy' => hpr.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpA u_sq) _) hy')
          have hnot_usq : ¬ p ∣ u_sq := fun hu => hpr.not_dvd_one (hcop_A ▸ Nat.dvd_gcd hpA (dvd_mul_of_dvd_left hu _))
          have hnot_prod : ¬ p ∣ ∏ i : Fin K₁, (x_b i) ^ (p_e i) := fun hp' => by
            obtain ⟨i₀, _, hi₀⟩ := nat_prime_dvd_finset_prod_m126 hpr hp'
            exact hpr.not_dvd_one (hcop_A ▸ Nat.dvd_gcd hpA (dvd_mul_of_dvd_right (dvd_trans (hpr.dvd_of_dvd_pow hi₀) (Finset.dvd_prod_of_mem x_b (Finset.mem_univ i₀))) u_sq))
          have hval : (x * y).factorization p = A₀.factorization p := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot_y, add_zero]
            dsimp only [x]
            rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
                Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd hnot_usq, Nat.factorization_eq_zero_of_not_dvd hnot_prod, add_zero, add_zero]
          exact dvd_mul_of_dvd_left ((hpr.pow_dvd_iff_le_factorization (by omega)).mpr (hval ▸ hk_le_xy)) B₀
        · have hnot_x : ¬ p ∣ x := fun hx' => hpr.not_dvd_one (hcop_xy ▸ Nat.dvd_gcd hx' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpB v_sq) _))
          have hnot_vsq : ¬ p ∣ v_sq := fun hv => hpr.not_dvd_one (hcop_B ▸ Nat.dvd_gcd hpB (dvd_mul_of_dvd_left hv _))
          have hnot_prod : ¬ p ∣ ∏ j : Fin K₂, (y_b j) ^ (q_e j) := fun hp' => by
            obtain ⟨j₀, _, hj₀⟩ := nat_prime_dvd_finset_prod_m126 hpr hp'
            exact hpr.not_dvd_one (hcop_B ▸ Nat.dvd_gcd hpB (dvd_mul_of_dvd_right (dvd_trans (hpr.dvd_of_dvd_pow hj₀) (Finset.dvd_prod_of_mem y_b (Finset.mem_univ j₀))) v_sq))
          have hval : (x * y).factorization p = B₀.factorization p := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot_x, zero_add]
            dsimp only [y]
            rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
                Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd hnot_vsq, Nat.factorization_eq_zero_of_not_dvd hnot_prod, add_zero, add_zero]
          exact dvd_mul_of_dvd_right ((hpr.pow_dvd_iff_le_factorization (by omega)).mpr (hval ▸ hk_le_xy)) A₀
    exact Nat.le_of_dvd (by positivity) hdvd
  have hMz_le_W : (∏ p ∈ largeValPrimes z 1, p) ≤ W := by
    have hsub : largeValPrimes z 1 ⊆ w.primeFactors := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hp_z, hv_gt1⟩
      have hpr := Nat.prime_of_mem_primeFactors hp_z
      have hpz : p ∣ d * w ^ 2 := Nat.dvd_of_mem_primeFactors hp_z
      have hnot_d : ¬ p ∣ d := fun hpd => by
        have hnot_w : ¬ p ∣ w := fun hpw => hpr.not_dvd_one (hcop_dw ▸ Nat.dvd_gcd hpd hpw)
        have hv_eq : z.factorization p = d.factorization p := by
          dsimp only [z]
          rw [Nat.factorization_mul (by omega) (pow_ne_zero 2 (by omega)), Finsupp.add_apply,
              Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd hnot_w, mul_zero, add_zero]
        have hsq : p * p ∣ d :=
          dvd_trans (show p * p ∣ p ^ d.factorization p by rw [← sq]; exact pow_dvd_pow p (by omega)) (Nat.ordProj_dvd d p)
        exact hpr.prime.not_isUnit (hsf_d p hsq)
      exact Nat.mem_primeFactors.mpr ⟨hpr, hpr.dvd_of_dvd_pow ((hpr.dvd_mul.mp hpz).resolve_left hnot_d), by omega⟩
    exact Nat.le_of_dvd (rad_pos w) (Finset.prod_dvd_prod_of_subset _ _ id hsub)
  have hR_le : rad (x * y * z) ≤ R_xy * d * W := by
    have hrad_mul_le : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → rad (a * b) ≤ rad a * rad b := fun {a b} ha hb => by
      unfold rad
      rw [Nat.primeFactors_mul (by omega) (by omega)]
      have h1 : ∏ p ∈ a.primeFactors ∪ b.primeFactors, p ∣ (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) := by
        rw [← Finset.prod_union_inter]
        exact dvd_mul_right _ _
      exact Nat.le_of_dvd (Nat.mul_pos (rad_pos a) (rad_pos b)) h1
    have h1 : rad (x * y * z) ≤ R_xy * rad z := hrad_mul_le (Nat.mul_pos hx_pos hy_pos) hz_pos
    have h2 : rad z ≤ d * W := by
      have ha := hrad_mul_le hd (Nat.one_le_pow 2 w hw)
      have hb : rad d ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
      have hc : rad (w ^ 2) = W := by unfold rad; rw [Nat.primeFactors_pow w (by norm_num)]; rfl
      rw [hc] at ha
      exact le_trans ha (Nat.mul_le_mul_right W hb)
    calc rad (x * y * z) ≤ R_xy * rad z := h1
      _ ≤ R_xy * (d * W) := Nat.mul_le_mul_left R_xy h2
      _ = R_xy * d * W := (mul_assoc R_xy d W).symm
  -- Apply Theorem 126.4 at `T_z = 1`!
  have hspec := hmain (N := N) (T_z := 1) e_vec S_small hx_pos hy_pos hz_pos hcop_xy hcop_xz hcop_yz (Or.inl hsum) le_rfl
  dsimp only at hspec
  rw [hEval_zero, zero_mul, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one] at hspec
  have hmax_eq : max x (max y z) = z := by
    rw [max_eq_right (by omega : y ≤ z), max_eq_right (by omega : x ≤ z)]
  rw [hmax_eq] at hspec
  -- Monotone-bound every factor and absorb `L_W := log(W + 2)` into `exp(64 * E_W)`!
  set L_W : ℝ := Real.log ((W : ℝ) + 2)
  have hW_pos : 1 ≤ W := rad_pos w
  have hLW_ge1 : 1 ≤ L_W :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ W + 2)))
  have hLxy_ge1 : 1 ≤ L_xy :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := rad_pos (x * y); omega : 3 ≤ R_xy + 2)))
  have hLd_ge1 : 1 ≤ L_d :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ d + 2)))
  have hLAB_ge1 : 1 ≤ L_AB :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := Nat.mul_pos hA₀ hB₀; omega : 3 ≤ A₀ * B₀ + 2)))
  have hLsq_ge1 : 1 ≤ L_sq :=
    le_trans log_three_ge_one_m126 (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := Nat.mul_pos husq hvsq; omega : 3 ≤ u_sq * v_sq + 2)))
  have hL1R_le : Real.log ((rad (x * y * z) : ℝ) + 2) ≤ L_xy + L_d + L_W := by
    have harg : (rad (x * y * z) : ℝ) + 2 ≤ ((R_xy : ℝ) + 2) * ((d : ℝ) + 2) * ((W : ℝ) + 2) := by
      have h1 : (rad (x * y * z) : ℝ) ≤ (R_xy : ℝ) * (d : ℝ) * (W : ℝ) := by exact_mod_cast hR_le
      have hRxy0 : (0 : ℝ) ≤ (R_xy : ℝ) := Nat.cast_nonneg _
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      have hW0 : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg _
      have h2 : (R_xy : ℝ) * (d : ℝ) * (W : ℝ) + 2 ≤ ((R_xy : ℝ) + 2) * ((d : ℝ) + 2) * ((W : ℝ) + 2) := by
        have ha : 0 ≤ (R_xy : ℝ) * (d : ℝ) := mul_nonneg hRxy0 hd0
        have hb : 0 ≤ (R_xy : ℝ) * (W : ℝ) := mul_nonneg hRxy0 hW0
        have hc : 0 ≤ (d : ℝ) * (W : ℝ) := mul_nonneg hd0 hW0
        have hexp : ((R_xy : ℝ) + 2) * ((d : ℝ) + 2) * ((W : ℝ) + 2) =
            (R_xy : ℝ) * (d : ℝ) * (W : ℝ) + 2 * ((R_xy : ℝ) * (d : ℝ)) + 2 * ((R_xy : ℝ) * (W : ℝ)) +
            2 * ((d : ℝ) * (W : ℝ)) + 4 * (R_xy : ℝ) + 4 * (d : ℝ) + 4 * (W : ℝ) + 8 := by ring
        linarith only [hexp, ha, hb, hc, hRxy0, hd0, hW0]
      linarith only [h1, h2]
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at hlog
    exact hlog
  have hL1R_sq : (Real.log ((rad (x * y * z) : ℝ) + 2)) ^ (2 : ℕ) ≤ (L_xy + L_d + 2) ^ (2 : ℕ) * (L_W + 2) ^ (2 : ℕ) := by
    have h1 : Real.log ((rad (x * y * z) : ℝ) + 2) ≤ (L_xy + L_d + 2) * (L_W + 2) := by
      nlinarith only [hL1R_le, hLxy_ge1, hLd_ge1, hLW_ge1]
    have h2 := pow_le_pow_left₀ (log_add_two_nonneg_m126 (Nat.cast_nonneg _)) h1 2
    rwa [mul_pow] at h2
  have hLsm_le : Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) ≤ L_AB :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : coneSmallPart S_small (x * y) + 2 ≤ A₀ * B₀ + 2))
  have hLrem_le : Real.log ((multiConeRemRad S_small 1 N e_vec (x * y) : ℝ) + 2) ≤ L_sq :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : multiConeRemRad S_small 1 N e_vec (x * y) + 2 ≤ u_sq * v_sq + 2))
  have hLsmLrem_sq : (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
      Real.log ((multiConeRemRad S_small 1 N e_vec (x * y) : ℝ) + 2)) ^ (2 : ℕ) ≤ (L_AB + L_sq) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by have := log_add_two_nonneg_m126 (Nat.cast_nonneg (coneSmallPart S_small (x * y)))
                         have := log_add_two_nonneg_m126 (Nat.cast_nonneg (multiConeRemRad S_small 1 N e_vec (x * y))); linarith)
      (by linarith only [hLsm_le, hLrem_le]) 2
  set U_fc : ℝ := Real.log (W_mc + 2) + Real.log (L_AB + L_xy + L_d + 2) + Real.log ((N : ℝ) + 2) + 2
  have hWmc_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two (K₁ + K₂) N R_xy
  have hUfc_ge2 : 2 ≤ U_fc := by
    have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
    have a2 : 0 ≤ Real.log (L_AB + L_xy + L_d + 2) := Real.log_nonneg (by linarith only [hLAB_ge1, hLxy_ge1, hLd_ge1])
    have a3 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
    dsimp only [U_fc]; linarith only [a1, a2, a3]
  have hU_cube : (Real.log (W_mc + 2) +
      Real.log (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) + Real.log ((rad (x * y * z) : ℝ) + 2) + 2) +
      Real.log ((1 : ℝ) + 2) + Real.log ((N : ℝ) + 2) + 2) ^ (3 : ℕ) ≤
      U_fc ^ (3 : ℕ) * (Real.log (L_W + 2) + 2) ^ (3 : ℕ) := by
    have hlog_in : Real.log (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
        Real.log ((rad (x * y * z) : ℝ) + 2) + 2) ≤
        Real.log (L_AB + L_xy + L_d + 2) + Real.log (L_W + 2) := by
      have harg : Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
          Real.log ((rad (x * y * z) : ℝ) + 2) + 2 ≤ (L_AB + L_xy + L_d + 2) * (L_W + 2) := by
        nlinarith only [hLsm_le, hL1R_le, hLAB_ge1, hLxy_ge1, hLd_ge1, hLW_ge1]
      have hpos : 0 < Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
          Real.log ((rad (x * y * z) : ℝ) + 2) + 2 := by
        have := log_add_two_nonneg_m126 (Nat.cast_nonneg (coneSmallPart S_small (x * y)))
        have := log_add_two_nonneg_m126 (Nat.cast_nonneg (rad (x * y * z)))
        linarith
      have h1 := Real.log_le_log hpos harg
      rwa [Real.log_mul (by linarith only [hLAB_ge1, hLxy_ge1, hLd_ge1]) (by linarith only [hLW_ge1])] at h1
    have hlog3 : Real.log ((1 : ℝ) + 2) ≤ 2 := by rw [show (1 : ℝ) + 2 = 3 by norm_num]; exact log_three_le_two_m126
    have hlogLW2_nn : 0 ≤ Real.log (L_W + 2) := Real.log_nonneg (by linarith only [hLW_ge1])
    have hlin : Real.log (W_mc + 2) +
        Real.log (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) + Real.log ((rad (x * y * z) : ℝ) + 2) + 2) +
        Real.log ((1 : ℝ) + 2) + Real.log ((N : ℝ) + 2) + 2 ≤ U_fc * (Real.log (L_W + 2) + 2) := by
      have h1 : Real.log (W_mc + 2) +
          Real.log (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) + Real.log ((rad (x * y * z) : ℝ) + 2) + 2) +
          Real.log ((1 : ℝ) + 2) + Real.log ((N : ℝ) + 2) + 2 ≤ U_fc + Real.log (L_W + 2) + 2 := by
        dsimp only [U_fc]; linarith only [hlog_in, hlog3]
      nlinarith only [h1, hUfc_ge2, hlogLW2_nn]
    have hnn : 0 ≤ Real.log (W_mc + 2) +
        Real.log (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) + Real.log ((rad (x * y * z) : ℝ) + 2) + 2) +
        Real.log ((1 : ℝ) + 2) + Real.log ((N : ℝ) + 2) + 2 := by
      have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      have a2 : 0 ≤ Real.log (Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2) +
          Real.log ((rad (x * y * z) : ℝ) + 2) + 2) := Real.log_nonneg (by
        have := log_add_two_nonneg_m126 (Nat.cast_nonneg (coneSmallPart S_small (x * y)))
        have := log_add_two_nonneg_m126 (Nat.cast_nonneg (rad (x * y * z)))
        linarith)
      have a3 : 0 ≤ Real.log ((1 : ℝ) + 2) := Real.log_nonneg (by norm_num)
      have a4 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
      linarith only [a1, a2, a3, a4]
    have h3 := pow_le_pow_left₀ hnn hlin 3
    rwa [mul_pow] at h3
  have hEM_le_EW : Real.exp (C_M * (Real.log (((∏ p ∈ largeValPrimes z 1, p : ℕ) : ℝ) + 2) *
      ((log3R (((∏ p ∈ largeValPrimes z 1, p : ℕ) : ℝ) + 2)) ^ (3 : ℕ) /
        log2R (((∏ p ∈ largeValPrimes z 1, p : ℕ) : ℝ) + 2)))) ≤ Real.exp (C_M * E_W) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (subpoly_E_mono_m126 hMz_le_W) hCM_pos.le)
  have hW_abs := polylog_W_le_exp_64_EW_m126 hW_pos
  have hexp_comb : Real.exp (C_M * E_W) * Real.exp (64 * E_W) = Real.exp ((C_M + 64) * E_W) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Nat.cast_one] at hspec
  set E_Mz_exp : ℝ := Real.exp (C_M * (Real.log (((∏ p ∈ largeValPrimes z 1, p : ℕ) : ℝ) + 2) *
      ((log3R (((∏ p ∈ largeValPrimes z 1, p : ℕ) : ℝ) + 2)) ^ (3 : ℕ) /
        log2R (((∏ p ∈ largeValPrimes z 1, p : ℕ) : ℝ) + 2))))
  set L1R_xyz : ℝ := Real.log ((rad (x * y * z) : ℝ) + 2)
  set L_sm_xy : ℝ := Real.log ((coneSmallPart S_small (x * y) : ℝ) + 2)
  set L_rem_xy : ℝ := Real.log ((multiConeRemRad S_small 1 N e_vec (x * y) : ℝ) + 2)
  set U_126 : ℝ := Real.log (W_mc + 2) + Real.log (L_sm_xy + L1R_xyz + 2) +
      Real.log ((1 : ℝ) + 2) + Real.log ((N : ℝ) + 2) + 2
  have h1 : C₀ * E_Mz_exp * W_mc * ((1 : ℝ) + 1) * ((N : ℝ) + 1) * L1R_xyz ^ (2 : ℕ) * L_xy ^ (2 : ℕ) *
      (L_sm_xy + L_rem_xy) ^ (2 : ℕ) * U_126 ^ (3 : ℕ) ≤
      (2 * C₀) * (Real.exp (C_M * E_W) * ((L_W + 2) ^ (2 : ℕ) * (Real.log (L_W + 2) + 2) ^ (3 : ℕ))) * W_mc *
        ((N : ℝ) + 1) * (L_xy + L_d + 2) ^ (2 : ℕ) * L_xy ^ (2 : ℕ) * (L_AB + L_sq) ^ (2 : ℕ) * U_fc ^ (3 : ℕ) := by
    have hWmc_nn : 0 ≤ W_mc := by linarith only [hWmc_ge2]
    have hm1 := mul_le_mul_of_nonneg_left hEM_le_EW (by linarith only [hC₀_pos] : 0 ≤ 2 * C₀)
    have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ W_mc * ((N : ℝ) + 1) * L_xy ^ (2 : ℕ))
    have hm3 := mul_le_mul hm2 hL1R_sq (sq_nonneg _) (by positivity)
    have hm4 := mul_le_mul hm3 hLsmLrem_sq (sq_nonneg _) (by positivity)
    have hU126_nn : 0 ≤ U_126 := by
      have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hWmc_ge2])
      have a2 : 0 ≤ Real.log (L_sm_xy + L1R_xyz + 2) := Real.log_nonneg (by
        have := log_add_two_nonneg_m126 (Nat.cast_nonneg (coneSmallPart S_small (x * y)))
        have := log_add_two_nonneg_m126 (Nat.cast_nonneg (rad (x * y * z)))
        dsimp only [L_sm_xy, L1R_xyz]; linarith)
      have a3 : 0 ≤ Real.log ((1 : ℝ) + 2) := Real.log_nonneg (by norm_num)
      have a4 : 0 ≤ Real.log ((N : ℝ) + 2) := log_add_two_nonneg_m126 (Nat.cast_nonneg N)
      dsimp only [U_126]; linarith only [a1, a2, a3, a4]
    have hm5 := mul_le_mul hm4 hU_cube (pow_nonneg hU126_nn 3) (by positivity)
    have hre_l : ∀ (a b c d e f g h : ℝ),
        2 * a * b * (c * d * e) * f * g * h = a * b * c * ((1 : ℝ) + 1) * d * f * e * g * h :=
      fun _ _ _ _ _ _ _ _ => by ring
    have hre_r : ∀ (a b c d e f1 f2 g h1 h2 : ℝ),
        2 * a * b * (c * d * e) * (f1 * f2) * g * (h1 * h2) =
        (2 * a) * (b * (f2 * h2)) * c * d * f1 * e * g * h1 :=
      fun _ _ _ _ _ _ _ _ _ _ => by ring
    rw [hre_l, hre_r] at hm5
    exact hm5
  have h2 : (2 * C₀) * (Real.exp (C_M * E_W) * ((L_W + 2) ^ (2 : ℕ) * (Real.log (L_W + 2) + 2) ^ (3 : ℕ))) * W_mc *
      ((N : ℝ) + 1) * (L_xy + L_d + 2) ^ (2 : ℕ) * L_xy ^ (2 : ℕ) * (L_AB + L_sq) ^ (2 : ℕ) * U_fc ^ (3 : ℕ) ≤
      (2 * C₀) * Real.exp ((C_M + 64) * E_W) * W_mc *
        ((N : ℝ) + 1) * (L_xy + L_d + 2) ^ (2 : ℕ) * L_xy ^ (2 : ℕ) * (L_AB + L_sq) ^ (2 : ℕ) * U_fc ^ (3 : ℕ) := by
    rw [← hexp_comb]
    have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_abs (Real.exp_pos (C_M * E_W)).le) (by linarith only [hC₀_pos] : 0 ≤ 2 * C₀)
    have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ W_mc * ((N : ℝ) + 1) * (L_xy + L_d + 2) ^ (2 : ℕ) *
        L_xy ^ (2 : ℕ) * (L_AB + L_sq) ^ (2 : ℕ) * U_fc ^ (3 : ℕ) by
      have : 0 ≤ W_mc := by linarith only [hWmc_ge2]
      have : 0 ≤ U_fc := by linarith only [hUfc_ge2]
      positivity)
    have hre : ∀ (p q r s t u v : ℝ), p * (q * r * s * t * u * v) = p * q * r * s * t * u * v :=
      fun _ _ _ _ _ _ _ => by ring
    rw [hre, hre] at hb
    exact hb
  exact le_trans hspec (le_trans h1 h2)

end CompositeShearedMultiConeValEntropyTheorems

end AbcResearch
