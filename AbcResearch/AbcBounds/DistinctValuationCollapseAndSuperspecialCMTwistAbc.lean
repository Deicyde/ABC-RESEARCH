import AbcResearch.Slab.MultiConeArbitrarySplitAndArchimedeanBridgeAbc
import AbcResearch.Slab.ValuationEntropyMultiConePastenBreakthroughAbc
import AbcResearch.Slab.CompositeShearedMultiConeValEntropyAbc
import AbcResearch.Geometry.ExactCMTwistBijectionAndAbcEquivalence
import AbcResearch.Geometry.CMTwistColemanChabautyAndLocalRigidity

/-!
# 모듈 127: 고유-부치 붕괴(Distinct-Valuation Collapse) + 합성 전단 CM 꼬임 높이 돌파 + 초특이 형식군 반-부치 법칙 (`DistinctValuationCollapseAndSuperspecialCMTwistAbc`)

모듈 124–126의 다중-광선 $(D, N)$-유리원뿔, 아르키메데스 교량, 부치 엔트로피 및 합성 전단 무제한 제3항 엔진과
모듈 80–81의 CM 꼬임 곡선 $C_{p, d} : u^2 + 4 d t^p = 1$ 이론 위에, 네 축의 **완전 무조건적 돌파**를
정형화한다 (`sorry`, `admit`, 커스텀 `axiom` 0개):

1. **Part 1 — 고유-부치 주입 보조정리 (`multiConeRemPrimes_empty_of_distinctVals_append`, `multiConeWeight_add_nu_split`, `multiConeWeight_distinctVals_threshold_split`)**:
   - 잔여 소인수 집합 $S_{\mathrm{rem}}$ 위의 서로 다른 $\ge 2$ 소수지수 집합 $V_{\mathrm{dist}}$, 개수 $\nu_{\mathrm{rem}} = |V_{\mathrm{dist}}|$,
     고유-부치 엔트로피 $E_{\mathrm{dist}} = \sum_{v \in V_{\mathrm{dist}}} \log v \le E_{\mathrm{val}}$를 정의한다.
   - 임의의 $T \ge 1$에서 $V_{>T}$의 동적 광선 $v \mapsto D \cdot v$를 덧붙이고 $N' = \max(N, 1)$로 두면
     새 잔여 집합이 항등적으로 공집합($S_{\mathrm{rem}}' = \emptyset$)이 되며,
     `multiConeWeight (K + ν_{>T}) N' R ≤ (multiConeWeight K N' R)^2 * exp(700 * G_dist)`.
2. **Part 2 (Theorems 127.1–127.3) — 고유-부치 `abc` 돌파 주정리**:
   - **정리 127.1 (`unconditional_polylog_bounded_distinct_vals_archimedean_bridge_abc`)**: $T = 1$에서 순수 다항로그 $(\log R)^{O(K + \nu_{\mathrm{rem}})}$.
   - **정리 127.2 (`unconditional_distinct_valEntropy_archimedean_bridge_and_pasten_abc`)**: 아르키메데스 교량 및 Pasten (2024) 비대칭 상계에서 $E_{\mathrm{val}}$을 $E_{\mathrm{dist}}$로 엄격 대체.
   - **정리 127.3 (`unconditional_composite_sheared_distinct_valEntropy_unbounded_third_term_abc`)**: 모듈 126 합성 전단 무제한 제3항 엔진에서 $E_{\mathrm{val}}$을 $E_{\mathrm{dist}}$로 엄격 대체 (+ $T=1$ 순수 다항로그 따름정리).
3. **Part 3 (Theorem 127.4) — 균일 종수 CM 꼬임 $C_{p, d}(\mathbb{Q})$ 유효 높이 돌파 (`unconditional_uniform_genus_cmTwist_distinct_val_composite_height`)**:
   - 모듈 80 + 정리 127.3 결합: 임의의 $p \ge 1, d \ge 1, T_Y \ge 1$ 및 $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t = X/Y > 0$)에 대해
     $R_X = \mathrm{rad}(X)$는 순수 다항로그 $(\log(\mathrm{rad}(2d) R_X + 2))^{O(1 + \nu_2(X) + \omega(\gcd(2d, X)))}$로 붕괴하고
     $Y$는 $M_Y(T_Y)^{O((\log_3 M_Y)^3 / \log_2 M_Y)}$로만 진입!
4. **Part 4 (Theorems 127.5–127.6) — $C_{p, d}$ 위의 높이-2 초특이·비활성 형식군 Coleman 적분 반-부치 법칙**:
   - **정리 127.5 (`cmTwist_superspecial_coleman_half_valuation_law`)**: 모든 $p \ge 3$, $0 \le j \le \frac{p-3}{2}$, $p \mid q + 1$, $k \ge 0$에서
     $v_q\!\left(\binom{2k}{k}\right) \ge \lceil v_q(p k + j + 1) / 2 \rceil$ ($p k + j + 1 < q^2$에서 $q$-분모 0).
   - **정리 127.6 (`cmQuintic_inert_halfChannel_cubic_integrality`)**: $C_{5, d}$ 위의 $q \equiv 2 \pmod 5$ ($j = 0$) 및 $q \equiv 3 \pmod 5$ ($j = 1$)에서
     $v_q\!\left(\binom{2k}{k}\right) \ge \lceil s / 2 \rceil$ 및 $s = 2 \implies v_q \ge 2$ ($5 k + j + 1 < q^3$까지 $q$-분모 0).
-/

namespace AbcResearch

open Nat Finset BigOperators
open scoped Classical

/-! ## Section 1 (Part 1): 고유-부치 주입 보조정리 및 동적 다중-원뿔 가중치 분해 -/

section DistinctValuationInjection

private lemma log_three_ge_one_m127 : (1 : ℝ) ≤ Real.log 3 := by
  have h : Real.exp 1 ≤ (3 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have h1 := Real.log_le_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at h1

private lemma log_two_ge_half_m127 : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private lemma log_two_le_07_m127 : Real.log 2 ≤ 0.694 := by
  linarith only [Real.log_two_lt_d9]

private lemma log_add_two_nonneg_m127 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.log (x + 2) :=
  Real.log_nonneg (by linarith only [hx])

private lemma log2R_gt_one_m127 (x : ℝ) : 1 < log2R x := by
  unfold log2R
  have h : Real.exp 1 < max 3 (Real.log x) :=
    lt_of_lt_of_le (by linarith only [Real.exp_one_lt_d9]) (le_max_left 3 _)
  have := Real.log_lt_log (Real.exp_pos 1) h
  rwa [Real.log_exp] at this

private lemma log_20_le_three_m127 : Real.log 20 ≤ 3 := by
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have he3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) he1 3
    linarith only [he3, hpow, show (20 : ℝ) ≤ (2.718 : ℝ) ^ (3 : ℕ) by norm_num]
  have h := Real.log_le_log (by norm_num) h20
  rwa [Real.log_exp] at h

/-- 잔여 소인수 집합 `multiConeRemPrimes S_small D N e m` 위의 서로 다른 `≥ 2` 소수지수 집합:
    `V_dist(S_rem, m) := {v_p(m) : p ∈ S_rem, 2 ≤ v_p(m)}`. -/
noncomputable def multiConeDistinctVals (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) : Finset ℕ :=
  ((multiConeRemPrimes S_small D N e m).image (fun p => m.factorization p)).filter (2 ≤ ·)

/-- 임계치 `T`를 초과하는 잔여 고유 부치 집합:
    `V_{>T}(S_rem, m) := {v ∈ V_dist(S_rem, m) : T < v}`. -/
noncomputable def multiConeDistinctValsGt (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m T : ℕ) : Finset ℕ :=
  (multiConeDistinctVals S_small D N e m).filter (T < ·)

/-- 잔여 소인수 집합 `S_rem` 위의 **고유-부치 엔트로피**:
    `E_dist(S_rem, m) := ∑_{v ∈ V_dist} log(v)`.
    중복 소수지수를 단 1번만 합산하므로 `ω(m) → ∞`여도 고유 부치 개수만 적으면 작게 유지된다! -/
noncomputable def multiConeDistinctValEntropy (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) : ℝ :=
  ∑ v ∈ multiConeDistinctVals S_small D N e m, Real.log (v : ℝ)

/-- 임계치 `T` 이하의 잔여 소인수를 흡수한 확장 소규모 집합:
    `S_small_T := S_small ∪ {p ∈ S_rem : v_p(m) ≤ T}`. -/
noncomputable def multiConeSmallExpand (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m T : ℕ) : Finset ℕ :=
  S_small ∪ (multiConeRemPrimes S_small D N e m).filter (fun p => m.factorization p ≤ T)

/-- `e : Fin K → ℕ` 뒤에 `V_{>T}`의 동적 광선 `v ↦ D * v`를 덧붙인 확장 광선 함수. -/
noncomputable def multiConeAppendDistinctRays (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m T : ℕ) :
    Fin (K + (multiConeDistinctValsGt S_small D N e m T).card) → ℕ :=
  Fin.append e (fun j => D * ((multiConeDistinctValsGt S_small D N e m T).orderEmbOfFin rfl j))

lemma multiConeDistinctValEntropy_nonneg (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) :
    0 ≤ multiConeDistinctValEntropy S_small D N e m := by
  unfold multiConeDistinctValEntropy
  refine Finset.sum_nonneg fun v hv => ?_
  have hv2 : 2 ≤ v := (Finset.mem_filter.mp hv).2
  exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ v))

lemma multiConeDistinctVals_empty_of_entropy_zero {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m : ℕ}
    (h0 : multiConeDistinctValEntropy S_small D N e m = 0) :
    multiConeDistinctVals S_small D N e m = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hne
  have hv2 : 2 ≤ v := (Finset.mem_filter.mp hv).2
  have hlog_pos : 0 < Real.log (v : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < v))
  have hle : Real.log (v : ℝ) ≤ multiConeDistinctValEntropy S_small D N e m := by
    unfold multiConeDistinctValEntropy
    exact Finset.single_le_sum (fun u hu => Real.log_nonneg
      (by exact_mod_cast (by have := (Finset.mem_filter.mp hu).2; omega : 1 ≤ u))) hv
  linarith only [h0, hlog_pos, hle]

lemma multiConeDistinctValsGt_one_eq (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) :
    multiConeDistinctValsGt S_small D N e m 1 = multiConeDistinctVals S_small D N e m := by
  ext v
  simp only [multiConeDistinctValsGt, Finset.mem_filter, and_iff_left_iff_imp]
  intro hv
  have hv2 : 2 ≤ v := (Finset.mem_filter.mp hv).2
  omega

lemma multiConeDistinctValsGt_card_le_rem_card (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m T : ℕ) :
    (multiConeDistinctValsGt S_small D N e m T).card ≤
      (multiConeRemPrimes S_small D N e m).card := by
  calc (multiConeDistinctValsGt S_small D N e m T).card
      ≤ (multiConeDistinctVals S_small D N e m).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ ((multiConeRemPrimes S_small D N e m).image (fun p => m.factorization p)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (multiConeRemPrimes S_small D N e m).card := Finset.card_image_le

lemma multiConeRemPrimes_card_le_two_log_remRad (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) :
    ((multiConeRemPrimes S_small D N e m).card : ℝ) ≤
      2 * Real.log ((multiConeRemRad S_small D N e m : ℝ) + 2) := by
  set S_rem := multiConeRemPrimes S_small D N e m
  set R_rem := multiConeRemRad S_small D N e m
  have h2pow : 2 ^ S_rem.card ≤ R_rem := by
    calc 2 ^ S_rem.card = ∏ _p ∈ S_rem, (2 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S_rem, p := Finset.prod_le_prod fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ S_rem.card)
    (show ((2 : ℝ) ^ S_rem.card) ≤ (R_rem : ℝ) + 2 by
      have h1 : ((2 ^ S_rem.card : ℕ) : ℝ) ≤ (R_rem : ℝ) := by exact_mod_cast h2pow
      push_cast at h1; linarith only [h1])
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := log_two_ge_half_m127
  have hcard_nn : (0 : ℝ) ≤ (S_rem.card : ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog, hlog2, hcard_nn]

lemma multiConeRemRad_le_rad (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) :
    multiConeRemRad S_small D N e m ≤ rad m := by
  unfold multiConeRemRad rad
  have hsub : multiConeRemPrimes S_small D N e m ⊆ m.primeFactors := Finset.filter_subset _ _
  have hdvd : (∏ p ∈ multiConeRemPrimes S_small D N e m, p) ∣ ∏ p ∈ m.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  have hpos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact Nat.le_of_dvd hpos hdvd

lemma multiConeDistinctValsGt_card_le_two_log (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) {m R : ℕ} (T : ℕ) (hrad : rad m ≤ R) :
    ((multiConeDistinctValsGt S_small D N e m T).card : ℝ) ≤ 2 * Real.log ((R : ℝ) + 2) := by
  have h1 : ((multiConeDistinctValsGt S_small D N e m T).card : ℝ) ≤
      ((multiConeRemPrimes S_small D N e m).card : ℝ) := by
    exact_mod_cast multiConeDistinctValsGt_card_le_rem_card S_small D N e m T
  have h2 := multiConeRemPrimes_card_le_two_log_remRad S_small D N e m
  have hR : multiConeRemRad S_small D N e m ≤ R :=
    le_trans (multiConeRemRad_le_rad S_small D N e m) hrad
  have h3 : Real.log ((multiConeRemRad S_small D N e m : ℝ) + 2) ≤ Real.log ((R : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : multiConeRemRad S_small D N e m + 2 ≤ R + 2))
  linarith only [h1, h2, h3]

/-- **핵심 보조정리 127.1 (`multiConeRemPrimes_empty_of_distinctVals_append`)**:
    임의의 `D ≥ 1`, 임계치 `T ≥ 1`에 대해,
    `S_small_T := S_small ∪ {p ∈ S_rem : v_p(m) ≤ T}`, `N' := max N 1`,
    `e' := multiConeAppendDistinctRays S_small D N e m T`로 확장하면,
    모든 잔여 소수 `p ∈ S_rem` (`v_p(m) > T`)이 동적 광선 `D * v_p(m)`에 중복도 `j = 1 ≤ N'`로 적중하여
    **새 잔여 집합이 항등적으로 공집합(`∅`)**이 된다! -/
theorem multiConeRemPrimes_empty_of_distinctVals_append {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m T : ℕ} (hD : 1 ≤ D) (hT : 1 ≤ T) :
    multiConeRemPrimes (multiConeSmallExpand S_small D N e m T) D (max N 1)
      (multiConeAppendDistinctRays S_small D N e m T) m = ∅ := by
  set V_gt := multiConeDistinctValsGt S_small D N e m T
  set ν := V_gt.card
  set S_small_T := multiConeSmallExpand S_small D N e m T
  set e' := multiConeAppendDistinctRays S_small D N e m T
  ext p
  simp only [Finset.notMem_empty, iff_false]
  intro hp
  obtain ⟨hpf, hp_not_S, hp_not_cone⟩ := Finset.mem_filter.mp hp
  have hp_not_S0 : p ∉ S_small := fun h => hp_not_S (Finset.mem_union_left _ h)
  have hp_not_cone0 : ¬ inMultiRatCone D N e m p := by
    rintro ⟨i, hi_pos, j, hj1, hjN, heq⟩
    apply hp_not_cone
    refine ⟨Fin.castAdd ν i, ?_⟩
    have he'_left : e' (Fin.castAdd ν i) = e i := by
      dsimp only [e', multiConeAppendDistinctRays]
      exact Fin.append_left e _ i
    rw [he'_left]
    exact ⟨hi_pos, j, hj1, le_trans hjN (le_max_left N 1), heq⟩
  have hp_rem : p ∈ multiConeRemPrimes S_small D N e m :=
    Finset.mem_filter.mpr ⟨hpf, hp_not_S0, hp_not_cone0⟩
  have hv_gt : T < m.factorization p := by
    by_contra hle
    push Not at hle
    exact hp_not_S (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_rem, hle⟩))
  have hv_mem : m.factorization p ∈ V_gt := by
    refine Finset.mem_filter.mpr ⟨?_, hv_gt⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hp_rem, rfl⟩, by omega⟩
  have hrange := Finset.range_orderEmbOfFin V_gt rfl
  have hv_in_range : m.factorization p ∈ Set.range (V_gt.orderEmbOfFin rfl) := by
    rw [hrange]; exact hv_mem
  obtain ⟨idx, hidx⟩ := hv_in_range
  apply hp_not_cone
  refine ⟨Fin.natAdd K idx, ?_⟩
  have he'_right : e' (Fin.natAdd K idx) = D * m.factorization p := by
    dsimp only [e', multiConeAppendDistinctRays]
    rw [Fin.append_right e _ idx]
    exact congrArg (D * ·) hidx
  rw [he'_right]
  refine ⟨?_, 1, le_rfl, le_max_right N 1, by ring⟩
  have : 1 ≤ m.factorization p := by omega
  nlinarith only [hD, this]

lemma multiConeRemRad_eq_one_of_distinctVals_append {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m T : ℕ} (hD : 1 ≤ D) (hT : 1 ≤ T) :
    multiConeRemRad (multiConeSmallExpand S_small D N e m T) D (max N 1)
      (multiConeAppendDistinctRays S_small D N e m T) m = 1 := by
  unfold multiConeRemRad
  rw [multiConeRemPrimes_empty_of_distinctVals_append hD hT, Finset.prod_empty]

lemma coneSmallPart_multiConeSmallExpand_le {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} (m T : ℕ) :
    coneSmallPart (multiConeSmallExpand S_small D N e m T) m ≤
      coneSmallPart S_small m * (multiConeRemRad S_small D N e m) ^ T := by
  set S_le := (multiConeRemPrimes S_small D N e m).filter (fun p => m.factorization p ≤ T)
  have hfilt_eq : m.primeFactors.filter (· ∈ multiConeSmallExpand S_small D N e m T) =
      m.primeFactors.filter (· ∈ S_small) ∪ S_le := by
    ext p
    simp only [multiConeSmallExpand, S_le, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpf, hS | hL⟩
      · exact Or.inl ⟨hpf, hS⟩
      · exact Or.inr hL
    · rintro (⟨hpf, hS⟩ | ⟨hrem, hle⟩)
      · exact ⟨hpf, Or.inl hS⟩
      · exact ⟨(Finset.mem_filter.mp hrem).1, Or.inr ⟨hrem, hle⟩⟩
  have hdisj : Disjoint (m.primeFactors.filter (· ∈ S_small)) S_le := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    have hS : p ∈ S_small := (Finset.mem_filter.mp hp1).2
    have hnotS : p ∉ S_small := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.1
    exact hnotS hS
  have hsplit : coneSmallPart (multiConeSmallExpand S_small D N e m T) m =
      coneSmallPart S_small m * ∏ p ∈ S_le, p ^ (m.factorization p) := by
    unfold coneSmallPart
    rw [hfilt_eq, Finset.prod_union hdisj]
  have hle_prod : ∏ p ∈ S_le, p ^ (m.factorization p) ≤ (multiConeRemRad S_small D N e m) ^ T := by
    calc ∏ p ∈ S_le, p ^ (m.factorization p)
        ≤ ∏ p ∈ S_le, p ^ T := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hp_ge1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).one_le
          exact Nat.pow_le_pow_right hp_ge1 (Finset.mem_filter.mp hp).2
      _ = (∏ p ∈ S_le, p) ^ T := by rw [Finset.prod_pow]
      _ ≤ (multiConeRemRad S_small D N e m) ^ T := by
          refine Nat.pow_le_pow_left ?_ T
          unfold multiConeRemRad
          have hdvd : (∏ p ∈ S_le, p) ∣ ∏ p ∈ multiConeRemPrimes S_small D N e m, p :=
            Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
          exact Nat.le_of_dvd (multiConeRemRad_pos S_small D N e m) hdvd
  rw [hsplit]
  exact Nat.mul_le_mul_left _ hle_prod

lemma log_coneSmallPart_multiConeSmallExpand_le {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} (m T : ℕ) :
    Real.log ((coneSmallPart (multiConeSmallExpand S_small D N e m T) m : ℝ) + 2) ≤
      Real.log ((coneSmallPart S_small m : ℝ) + 2) +
        (T : ℝ) * Real.log ((multiConeRemRad S_small D N e m : ℝ) + 2) := by
  set M := coneSmallPart S_small m
  set R := multiConeRemRad S_small D N e m
  have hM_pos : 1 ≤ M := coneSmallPart_pos S_small m
  have hR_pos : 1 ≤ R := multiConeRemRad_pos S_small D N e m
  have hle_nat : coneSmallPart (multiConeSmallExpand S_small D N e m T) m ≤ M * R ^ T :=
    coneSmallPart_multiConeSmallExpand_le m T
  have hRT_ge1 : (1 : ℝ) ≤ (R : ℝ) ^ T := one_le_pow₀ (by exact_mod_cast hR_pos)
  have h1 : (coneSmallPart (multiConeSmallExpand S_small D N e m T) m : ℝ) + 2 ≤
      ((M : ℝ) + 2) * ((R : ℝ) + 2) ^ T := by
    have hcast : (coneSmallPart (multiConeSmallExpand S_small D N e m T) m : ℝ) ≤ (M : ℝ) * (R : ℝ) ^ T := by
      exact_mod_cast hle_nat
    have hpow : (R : ℝ) ^ T ≤ ((R : ℝ) + 2) ^ T :=
      pow_le_pow_left₀ (by positivity) (by linarith) T
    have hM2_nn : (0 : ℝ) ≤ (M : ℝ) + 2 := by positivity
    nlinarith only [hcast, hRT_ge1, hpow, hM2_nn]
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  exact hlog

lemma coneSmallPart_multiConeSmallExpand_coprime_eq {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m z : ℕ} (T : ℕ) (hcop : m.Coprime z) :
    coneSmallPart (multiConeSmallExpand S_small D N e m T) z = coneSmallPart S_small z := by
  unfold coneSmallPart
  congr 1
  ext p
  simp only [multiConeSmallExpand, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hpz, hS | hrem⟩
    · exact ⟨hpz, hS⟩
    · exfalso
      have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hrem.1).1
      have hp_pr := Nat.prime_of_mem_primeFactors hpm
      have hdvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
      have hdvd_z : p ∣ z := Nat.dvd_of_mem_primeFactors hpz
      exact hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_m hdvd_z)
  · rintro ⟨hpz, hS⟩
    exact ⟨hpz, Or.inl hS⟩

lemma coneSmallPart_mul_of_coprime_m127 {S : Finset ℕ} {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : a.Coprime b) :
    coneSmallPart S (a * b) = coneSmallPart S a * coneSmallPart S b := by
  unfold coneSmallPart
  have hpf_ab : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.Coprime.primeFactors_mul hcop
  have hdisj_ab : Disjoint a.primeFactors b.primeFactors :=
    Nat.Coprime.disjoint_primeFactors hcop
  have hdisj : Disjoint (a.primeFactors.filter (· ∈ S)) (b.primeFactors.filter (· ∈ S)) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_ab
  rw [hpf_ab, Finset.filter_union, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpa : p ∈ a.primeFactors := (Finset.mem_filter.mp hp).1
    have hpb : p ∉ b.primeFactors := Finset.disjoint_left.mp hdisj_ab hpa
    have hvb : b.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization b ▸ hpb)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hvb, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpb : p ∈ b.primeFactors := (Finset.mem_filter.mp hp).1
    have hpa : p ∉ a.primeFactors := Finset.disjoint_right.mp hdisj_ab hpb
    have hva : a.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization a ▸ hpa)
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hva, zero_add]

lemma bridgePrimeSum_mono_subset_N {S₁ S₂ : Finset ℕ} {D N₁ N₂ z : ℕ}
    (hS : S₁ ⊆ S₂) (hN : N₁ ≤ N₂) :
    bridgePrimeSum S₂ D N₂ z ≤ bridgePrimeSum S₁ D N₁ z := by
  unfold bridgePrimeSum
  split_ifs with h2
  · refine Finset.sum_le_sum_of_subset ?_
    intro p hp
    obtain ⟨hpf, hnotS2, hnotCone2⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpf, fun h => hnotS2 (hS h), ?_⟩
    rintro ⟨he, j, hj1, hjN1, heq⟩
    exact hnotCone2 ⟨he, j, hj1, le_trans hjN1 hN, heq⟩
  · refine Finset.sum_le_sum_of_subset ?_
    intro p hp
    obtain ⟨hpf, hnotS2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpf, fun h => hnotS2 (hS h)⟩

/-- **핵심 보조정리 127.2 (`multiConeWeight_add_nu_split`)**:
    `ν ≤ 2 * log(R + 2)`인 임의의 `K, N', R, ν : ℕ`에 대해,
    동적 광선 `ν`개 추가 비용이 지수 인자 `exp(700 * ν * (log2R(R + 2) + log(N' + 2)))`로 완벽히 분리된다! -/
theorem multiConeWeight_add_nu_split (K N' R ν : ℕ)
    (hν : (ν : ℝ) ≤ 2 * Real.log ((R : ℝ) + 2)) :
    multiConeWeight (K + ν) N' R ≤
      (multiConeWeight K N' R) ^ (2 : ℕ) *
        Real.exp (700 * (ν : ℝ) * (log2R ((R : ℝ) + 2) + Real.log ((N' : ℝ) + 2))) := by
  set L1 : ℝ := Real.log ((R : ℝ) + 2)
  set L2 : ℝ := log2R ((R : ℝ) + 2)
  set LN : ℝ := Real.log ((N' : ℝ) + 2)
  set L_cn : ℝ := (N' : ℝ) * L1 + 2
  set A_K : ℝ := ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K + 60)
  set B_K : ℝ := (Real.log (4 * (K : ℝ) + 6)) ^ (16 * K + 16)
  set C_K : ℝ := L_cn ^ (2 * K + 1)
  have hL1_nn : 0 ≤ L1 := log_add_two_nonneg_m127 (Nat.cast_nonneg R)
  have hL2_gt1 : 1 < L2 := log2R_gt_one_m127 ((R : ℝ) + 2)
  have hLN_nn : 0 ≤ LN := log_add_two_nonneg_m127 (Nat.cast_nonneg N')
  have hLcn_ge2 : 2 ≤ L_cn := by
    have : 0 ≤ (N' : ℝ) * L1 := mul_nonneg (Nat.cast_nonneg N') hL1_nn
    dsimp only [L_cn]; linarith only [this]
  have hAK_ge1 : 1 ≤ A_K := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hBK_ge1 : 1 ≤ B_K :=
    one_le_pow₀ (le_trans log_three_ge_one_m127
      (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) K])))
  have hCK_ge1 : 1 ≤ C_K := one_le_pow₀ (by linarith only [hLcn_ge2])
  -- 1. Factor `(2^15)^(60*(K+ν)+60) = A_K * (2^15)^(60*ν)`
  have hpart1 : ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * (K + ν) + 60) =
      A_K * ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * ν) := by
    dsimp only [A_K]; rw [← pow_add]; congr 1; omega
  have hpart1_nu : ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * ν) ≤ Real.exp (625 * (ν : ℝ)) := by
    rw [← pow_mul]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (15 * (60 * ν)) := by positivity
    rw [← Real.log_le_iff_le_exp hpos, Real.log_pow]
    push_cast
    have hlog2 := log_two_le_07_m127
    have hν_nn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
    nlinarith only [hlog2, hν_nn]
  -- 2. Factor `L_cn^(2*(K+ν)+1) = C_K * L_cn^(2*ν)`
  have hpart3 : L_cn ^ (2 * (K + ν) + 1) = C_K * L_cn ^ (2 * ν) := by
    dsimp only [C_K]; rw [← pow_add]; exact congrArg (L_cn ^ ·) (by omega)
  have hpart3_nu : L_cn ^ (2 * ν) ≤ Real.exp (2 * (ν : ℝ) * (L2 + LN)) := by
    have hpos : (0 : ℝ) < L_cn ^ (2 * ν) := pow_pos (by linarith only [hLcn_ge2]) _
    rw [← Real.log_le_iff_le_exp hpos, Real.log_pow]
    push_cast
    have hmax3 : 3 ≤ max 3 L1 := le_max_left 3 L1
    have hmaxL1 : L1 ≤ max 3 L1 := le_max_right 3 L1
    have hLcn_le : L_cn ≤ ((N' : ℝ) + 2) * max 3 L1 := by
      have hN_nn : (0 : ℝ) ≤ (N' : ℝ) := Nat.cast_nonneg N'
      dsimp only [L_cn]
      nlinarith only [hmax3, hmaxL1, hN_nn]
    have hlog_Lcn : Real.log L_cn ≤ LN + L2 := by
      have h1 := Real.log_le_log (by linarith only [hLcn_ge2]) hLcn_le
      rw [Real.log_mul (by positivity) (by linarith only [hmax3])] at h1
      exact h1
    have hν_nn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
    nlinarith only [hlog_Lcn, hν_nn]
  -- 3. Split `(log(4*(K+ν)+6))^(16*(K+ν)+16) ≤ (log(8*K+12))^(32*K+32) * (log(8*ν+12))^(32*ν)`
  have hlog8K_ge1 : 1 ≤ Real.log (8 * (K : ℝ) + 12) :=
    le_trans log_three_ge_one_m127
      (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) K]))
  have hlog8ν_ge1 : 1 ≤ Real.log (8 * (ν : ℝ) + 12) :=
    le_trans log_three_ge_one_m127
      (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) ν]))
  have hpart2_split :
      (Real.log (4 * ((K + ν : ℕ) : ℝ) + 6)) ^ (16 * (K + ν) + 16) ≤
        (Real.log (8 * (K : ℝ) + 12)) ^ (32 * K + 32) *
          (Real.log (8 * (ν : ℝ) + 12)) ^ (32 * ν) := by
    have hbase_nn : 0 ≤ Real.log (4 * ((K + ν : ℕ) : ℝ) + 6) :=
      Real.log_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) ν])
    by_cases hKν : ν ≤ K
    · have h1 : Real.log (4 * ((K + ν : ℕ) : ℝ) + 6) ≤ Real.log (8 * (K : ℝ) + 12) :=
        Real.log_le_log (by positivity)
          (by push_cast; linarith [show (ν : ℝ) ≤ (K : ℝ) by exact_mod_cast hKν])
      have h2 := pow_le_pow_left₀ hbase_nn h1 (16 * (K + ν) + 16)
      have h3 := pow_le_pow_right₀ hlog8K_ge1 (show 16 * (K + ν) + 16 ≤ 32 * K + 32 by omega)
      exact le_trans (le_trans h2 h3) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog8ν_ge1))
    · have h1 : Real.log (4 * ((K + ν : ℕ) : ℝ) + 6) ≤ Real.log (8 * (ν : ℝ) + 12) :=
        Real.log_le_log (by positivity)
          (by push_cast; linarith [show (K : ℝ) ≤ (ν : ℝ) by exact_mod_cast (by omega : K ≤ ν)])
      have h2 := pow_le_pow_left₀ hbase_nn h1 (16 * (K + ν) + 16)
      have h3 := pow_le_pow_right₀ hlog8ν_ge1 (show 16 * (K + ν) + 16 ≤ 32 * ν by omega)
      exact le_trans (le_trans h2 h3) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hlog8K_ge1))
  -- 3a. Bound `(log(8*K+12))^(32*K+32) ≤ A_K * B_K^2`
  have hpart2_K : (Real.log (8 * (K : ℝ) + 12)) ^ (32 * K + 32) ≤ A_K * B_K ^ (2 : ℕ) := by
    have hsq : 8 * (K : ℝ) + 12 ≤ (4 * (K : ℝ) + 6) ^ (2 : ℕ) := by
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith only [hK_nn]
    have hlog_le : Real.log (8 * (K : ℝ) + 12) ≤ 2 * Real.log (4 * (K : ℝ) + 6) := by
      have h1 := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at h1; push_cast at h1; exact h1
    have hpow := pow_le_pow_left₀ (by linarith only [hlog8K_ge1]) hlog_le (32 * K + 32)
    rw [mul_pow] at hpow
    have h2pow_le : (2 : ℝ) ^ (32 * K + 32) ≤ A_K := by
      dsimp only [A_K]; rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hBK_sq : (Real.log (4 * (K : ℝ) + 6)) ^ (32 * K + 32) = B_K ^ (2 : ℕ) := by
      dsimp only [B_K]; rw [← pow_mul]; exact congrArg (Real.log (4 * (K : ℝ) + 6) ^ ·) (by omega)
    rw [hBK_sq] at hpow
    exact le_trans hpow (mul_le_mul_of_nonneg_right h2pow_le (by positivity))
  -- 3b. Bound `(log(8*ν+12))^(32*ν) ≤ exp(64 * ν * L2)`
  have hpart2_nu : (Real.log (8 * (ν : ℝ) + 12)) ^ (32 * ν) ≤ Real.exp (64 * (ν : ℝ) * L2) := by
    have hpos : (0 : ℝ) < (Real.log (8 * (ν : ℝ) + 12)) ^ (32 * ν) :=
      pow_pos (by linarith only [hlog8ν_ge1]) _
    rw [← Real.log_le_iff_le_exp hpos, Real.log_pow]
    push_cast
    have hmax3 : 3 ≤ max 3 L1 := le_max_left 3 L1
    have hmaxL1 : L1 ≤ max 3 L1 := le_max_right 3 L1
    have h8ν_le : 8 * (ν : ℝ) + 12 ≤ 20 * max 3 L1 := by
      linarith only [hν, hmax3, hmaxL1]
    have hlog1 : Real.log (8 * (ν : ℝ) + 12) ≤ 4 * L2 := by
      have h1 := Real.log_le_log (by positivity) h8ν_le
      rw [Real.log_mul (by norm_num) (by linarith only [hmax3])] at h1
      have h20 := log_20_le_three_m127
      dsimp only [L2, log2R] at hL2_gt1 ⊢
      linarith only [h1, h20, hL2_gt1]
    have hlog2 : Real.log (Real.log (8 * (ν : ℝ) + 12)) ≤ 2 * L2 := by
      have h1 := Real.log_le_log (by linarith only [hlog8ν_ge1]) hlog1
      rw [Real.log_mul (by norm_num) (by linarith only [hL2_gt1])] at h1
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]; push_cast; linarith only [log_two_le_07_m127]
      have hlogL2 : Real.log L2 ≤ L2 - 1 := Real.log_le_sub_one_of_pos (by linarith only [hL2_gt1])
      linarith only [h1, hlog4, hlogL2, hL2_gt1]
    have hν_nn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
    nlinarith only [hlog2, hν_nn]
  -- 4. Assemble all three parts!
  have hmc_eq : multiConeWeight K N' R = A_K * B_K * C_K := rfl
  have hmc_add : multiConeWeight (K + ν) N' R =
      ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * (K + ν) + 60) *
        (Real.log (4 * ((K + ν : ℕ) : ℝ) + 6)) ^ (16 * (K + ν) + 16) *
        L_cn ^ (2 * (K + ν) + 1) := rfl
  rw [hmc_add, hpart1, hpart3, hmc_eq]
  have hstep1 :
      A_K * ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * ν) *
        (Real.log (4 * ((K + ν : ℕ) : ℝ) + 6)) ^ (16 * (K + ν) + 16) *
        (C_K * L_cn ^ (2 * ν)) ≤
      (A_K * (A_K * B_K ^ (2 : ℕ)) * C_K) *
        (((2 : ℝ) ^ (15 : ℕ)) ^ (60 * ν) * (Real.log (8 * (ν : ℝ) + 12)) ^ (32 * ν) * L_cn ^ (2 * ν)) := by
    have hprod_mid :
        (Real.log (4 * ((K + ν : ℕ) : ℝ) + 6)) ^ (16 * (K + ν) + 16) ≤
          (A_K * B_K ^ (2 : ℕ)) * (Real.log (8 * (ν : ℝ) + 12)) ^ (32 * ν) :=
      le_trans hpart2_split (mul_le_mul_of_nonneg_right hpart2_K (by positivity))
    have hnn1 : 0 ≤ A_K * ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * ν) := by positivity
    have hnn2 : 0 ≤ C_K * L_cn ^ (2 * ν) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_mid hnn1) hnn2
    linarith only [hmul, show
      A_K * ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * ν) *
          (A_K * B_K ^ (2 : ℕ) * (Real.log (8 * (ν : ℝ) + 12)) ^ (32 * ν)) *
          (C_K * L_cn ^ (2 * ν)) =
        A_K * (A_K * B_K ^ (2 : ℕ)) * C_K *
          (((2 : ℝ) ^ (15 : ℕ)) ^ (60 * ν) * (Real.log (8 * (ν : ℝ) + 12)) ^ (32 * ν) *
            L_cn ^ (2 * ν)) by ring]
  have hK_sq : A_K * (A_K * B_K ^ (2 : ℕ)) * C_K ≤ (A_K * B_K * C_K) ^ (2 : ℕ) := by
    have h1 : A_K * (A_K * B_K ^ (2 : ℕ)) * C_K = (A_K * B_K) ^ (2 : ℕ) * C_K := by ring
    have h2 : (A_K * B_K * C_K) ^ (2 : ℕ) = (A_K * B_K) ^ (2 : ℕ) * C_K ^ (2 : ℕ) := by ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith only [hCK_ge1]
  have hnu_exp :
      ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * ν) * (Real.log (8 * (ν : ℝ) + 12)) ^ (32 * ν) * L_cn ^ (2 * ν) ≤
        Real.exp (700 * (ν : ℝ) * (L2 + LN)) := by
    have hm1 := mul_le_mul hpart1_nu hpart2_nu (by positivity) (Real.exp_pos _).le
    have hm2 := mul_le_mul hm1 hpart3_nu (by positivity) (by positivity)
    rw [← Real.exp_add, ← Real.exp_add] at hm2
    refine le_trans hm2 (Real.exp_le_exp.mpr ?_)
    have hν_nn : (0 : ℝ) ≤ (ν : ℝ) := Nat.cast_nonneg ν
    nlinarith only [hν_nn, hL2_gt1, hLN_nn]
  exact le_trans hstep1 (mul_le_mul hK_sq hnu_exp (by positivity) (by positivity))

/-- 임계치 `T := ⌊exp G_dist⌋₊`에서 `ν_{>T} * (log2R(R+2) + log(N'+2)) ≤ G_dist`!
    `E_dist = 0` (`G_dist = 0`)이면 `T = 1`, `ν_{>T} = 0`으로 추가 지수 인자가 정확히 `exp 0 = 1`! -/
lemma distinctValsGt_card_mul_log_le_G {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} (m N' R : ℕ) :
    let E_dist : ℝ := multiConeDistinctValEntropy S_small D N e m
    let L_tot : ℝ := log2R ((R : ℝ) + 2) + Real.log ((N' : ℝ) + 2)
    let G_dist : ℝ := Real.sqrt (E_dist * L_tot)
    let T : ℕ := ⌊Real.exp G_dist⌋₊
    1 ≤ T ∧ (T : ℝ) ≤ Real.exp G_dist ∧
      ((multiConeDistinctValsGt S_small D N e m T).card : ℝ) * L_tot ≤ G_dist := by
  intro E_dist L_tot G_dist T
  have hE_nn : 0 ≤ E_dist := multiConeDistinctValEntropy_nonneg S_small D N e m
  have hL_gt1 : 1 < L_tot := by
    have h1 := log2R_gt_one_m127 ((R : ℝ) + 2)
    have h2 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg N')
    dsimp only [L_tot]; linarith only [h1, h2]
  have hG_nn : 0 ≤ G_dist := Real.sqrt_nonneg _
  have hexp_ge1 : 1 ≤ Real.exp G_dist := Real.one_le_exp hG_nn
  have hT_ge1 : 1 ≤ T := Nat.le_floor hexp_ge1
  have hT_le : (T : ℝ) ≤ Real.exp G_dist := Nat.floor_le (Real.exp_pos G_dist).le
  refine ⟨hT_ge1, hT_le, ?_⟩
  by_cases hE0 : E_dist = 0
  · have hV0 : multiConeDistinctVals S_small D N e m = ∅ :=
      multiConeDistinctVals_empty_of_entropy_zero hE0
    have hVgt0 : multiConeDistinctValsGt S_small D N e m T = ∅ := by
      unfold multiConeDistinctValsGt; rw [hV0]; simp
    rw [hVgt0]; simp [hG_nn]
  · have hE_pos : 0 < E_dist := lt_of_le_of_ne hE_nn (Ne.symm hE0)
    have hG_pos : 0 < G_dist := Real.sqrt_pos.mpr (mul_pos hE_pos (by linarith only [hL_gt1]))
    have hsum_ge :
        ((multiConeDistinctValsGt S_small D N e m T).card : ℝ) * G_dist ≤ E_dist := by
      calc ((multiConeDistinctValsGt S_small D N e m T).card : ℝ) * G_dist
          = ∑ _v ∈ multiConeDistinctValsGt S_small D N e m T, G_dist := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ multiConeDistinctValsGt S_small D N e m T, Real.log (v : ℝ) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hv_gt : T < v := (Finset.mem_filter.mp hv).2
            have hv_real : Real.exp G_dist < (v : ℝ) := by
              have hlt : Real.exp G_dist < (T : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp G_dist)
              have hv_ge : (T : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (by omega : T + 1 ≤ v)
              linarith only [hlt, hv_ge]
            have hlog := Real.log_lt_log (Real.exp_pos G_dist) hv_real
            rw [Real.log_exp] at hlog
            exact hlog.le
        _ ≤ E_dist := by
            unfold E_dist multiConeDistinctValEntropy
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v hv _ => ?_
            exact Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_filter.mp hv).2; omega : 1 ≤ v))
    have hmul :
        ((multiConeDistinctValsGt S_small D N e m T).card : ℝ) * L_tot * G_dist ≤ G_dist * G_dist := by
      have hsq : G_dist * G_dist = E_dist * L_tot :=
        Real.mul_self_sqrt (mul_nonneg hE_nn (by linarith only [hL_gt1]))
      rw [hsq]
      have h := mul_le_mul_of_nonneg_right hsum_ge (by linarith only [hL_gt1] : 0 ≤ L_tot)
      linarith only [h]
    exact le_of_mul_le_mul_right hmul hG_pos

/-- **통합 가중치 흡수 보조정리 (`multiConeWeight_distinctVals_threshold_split`)**:
    `T = ⌊exp G_dist⌋₊`에서 `multiConeWeight (K + ν_{>T}) N' R ≤ (multiConeWeight K N' R)^2 * exp(700 * G_dist)`! -/
theorem multiConeWeight_distinctVals_threshold_split {S_small : Finset ℕ} {D N K : ℕ}
    {e : Fin K → ℕ} {m R : ℕ} (N' : ℕ) (hrad : rad m ≤ R) :
    let E_dist : ℝ := multiConeDistinctValEntropy S_small D N e m
    let L_tot : ℝ := log2R ((R : ℝ) + 2) + Real.log ((N' : ℝ) + 2)
    let G_dist : ℝ := Real.sqrt (E_dist * L_tot)
    let T : ℕ := ⌊Real.exp G_dist⌋₊
    multiConeWeight (K + (multiConeDistinctValsGt S_small D N e m T).card) N' R ≤
      (multiConeWeight K N' R) ^ (2 : ℕ) * Real.exp (700 * G_dist) := by
  intro E_dist L_tot G_dist T
  have hν_le : ((multiConeDistinctValsGt S_small D N e m T).card : ℝ) ≤ 2 * Real.log ((R : ℝ) + 2) :=
    multiConeDistinctValsGt_card_le_two_log S_small D N e T hrad
  have hsplit := multiConeWeight_add_nu_split K N' R
    (multiConeDistinctValsGt S_small D N e m T).card hν_le
  have hG := (distinctValsGt_card_mul_log_le_G (S_small := S_small) (D := D) (N := N) (e := e) m N' R).2.2
  refine le_trans hsplit (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith only [hG]

end DistinctValuationInjection

/-! ## Section 2 (Part 2 — Theorem 127.1): 고유-부치 개수 `ν_rem` 순수 다항로그 아르키메데스 교량 `abc` -/

section DistinctValArchimedeanBridge

attribute [local irreducible] multiConeWeight

/-- **주정리 127.1 (`unconditional_polylog_bounded_distinct_vals_archimedean_bridge_abc`)**:
    **`T = 1` 고유-부치 주입에 의한 순수 다항로그 아르키메데스 교량 `abc` 주정리!**
    - `ω(x * y) → ∞` (잔여 소인수 개수 `|S_rem| → ∞`) AND 모든 지수 `v_p(x * y) → ∞`인 경우에도,
      잔여 소인수 위의 **서로 다른 `≥ 2` 지수 개수 `ν_rem := |V_dist(S_rem)|`**만으로
      **완전 순수 다항로그 상계 `(log R)^{O(K + ν_rem)}`**를 달성한다!
    - 무제곱 잔여 소인수 (`v_p = 1`)는 `ν_rem`에 전혀 기여하지 않는다 (`L_sm + L_rem`으로만 진입)! -/
theorem unconditional_polylog_bounded_distinct_vals_archimedean_bridge_abc :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D N K : ℕ) (e : Fin K → ℕ) (S_small : Finset ℕ) (x y z : ℕ),
        1 ≤ D → 1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ x + z = y) →
        let ν_rem : ℕ := (multiConeDistinctVals S_small D N e (x * y)).card
        let N' : ℕ := max N 1
        let M_sm : ℕ := coneSmallPart S_small (x * y * z)
        let R_rem : ℕ := multiConeRemRad S_small D N e (x * y)
        let R : ℕ := rad (x * y * z)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let L_cn : ℝ := (N' : ℝ) * Real.log ((R : ℝ) + 2) + 2
        let W_dist : ℝ := multiConeWeight (K + ν_rem) N' R
        let P_z : ℕ := bridgePrimeSum S_small D N z
        Real.log ((max y z : ℕ) : ℝ) ≤
          C * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_dist * (L_sm + L_rem) ^ (2 : ℕ) *
            (Real.log ((D : ℝ) + 2) + Real.log ((P_z : ℝ) + 2) +
              Real.log (L_sm + L_rem + 2) + Real.log (W_dist + 2)) ^ (3 : ℕ) := by
  obtain ⟨C, hC_pos, hmain⟩ := unconditional_archimedean_bridge_one_side_collapse_abc 1
  refine ⟨C, hC_pos, fun D N K e S_small x y z hD hx hy hz hcop_xy hcop_xz hcop_yz hrel => ?_⟩
  intro ν_rem N' M_sm R_rem R L_sm L_rem L_cn W_dist P_z
  set S_small_1 := multiConeSmallExpand S_small D N e (x * y) 1
  set e' := multiConeAppendDistinctRays S_small D N e (x * y) 1
  have hν_eq : (multiConeDistinctValsGt S_small D N e (x * y) 1).card = ν_rem := by
    dsimp only [ν_rem]; rw [multiConeDistinctValsGt_one_eq]
  have hrem1 : multiConeRemRad S_small_1 D N' e' (x * y) ≤ 1 := by
    rw [multiConeRemRad_eq_one_of_distinctVals_append hD le_rfl]
  have hbound := hmain D N' (K + (multiConeDistinctValsGt S_small D N e (x * y) 1).card)
    e' S_small_1 x y z hD hx hy hz hcop_xy hcop_xz hcop_yz hrel hrem1
  dsimp only at hbound
  -- Rewrite `K + card V_{>1}` to `K + ν_rem` so `W_dist` matches identically!
  rw [hν_eq] at hbound
  -- Compare `P_z' ≤ P_z`
  have hP_le : bridgePrimeSum S_small_1 D N' z ≤ P_z :=
    bridgePrimeSum_mono_subset_N Finset.subset_union_left (le_max_left N 1)
  -- Compare `L_sm' ≤ L_sm + L_rem`
  have hcop_xyz : (x * y).Coprime z := Nat.Coprime.mul_left hcop_xz hcop_yz
  have hxy_pos : 1 ≤ x * y := Nat.mul_pos hx hy
  have hMsm'_le : coneSmallPart S_small_1 (x * y * z) ≤ M_sm * R_rem := by
    rw [coneSmallPart_mul_of_coprime_m127 hxy_pos hz hcop_xyz,
        coneSmallPart_multiConeSmallExpand_coprime_eq 1 hcop_xyz]
    have hMsm_eq : M_sm = coneSmallPart S_small (x * y) * coneSmallPart S_small z :=
      coneSmallPart_mul_of_coprime_m127 hxy_pos hz hcop_xyz
    have hxy_le : coneSmallPart S_small_1 (x * y) ≤ coneSmallPart S_small (x * y) * R_rem := by
      simpa only [pow_one] using coneSmallPart_multiConeSmallExpand_le (S_small := S_small) (D := D) (N := N) (e := e) (x * y) 1
    rw [hMsm_eq]
    calc coneSmallPart S_small_1 (x * y) * coneSmallPart S_small z
        ≤ (coneSmallPart S_small (x * y) * R_rem) * coneSmallPart S_small z :=
          Nat.mul_le_mul_right _ hxy_le
      _ = coneSmallPart S_small (x * y) * coneSmallPart S_small z * R_rem := by ring
  have hLsm'_le : Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2) ≤ L_sm + L_rem := by
    have hM_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (x * y * z)
    have hR_pos : 1 ≤ R_rem := multiConeRemRad_pos S_small D N e (x * y)
    have h1 : (coneSmallPart S_small_1 (x * y * z) : ℝ) + 2 ≤ ((M_sm : ℝ) + 2) * ((R_rem : ℝ) + 2) := by
      have hc : (coneSmallPart S_small_1 (x * y * z) : ℝ) ≤ (M_sm : ℝ) * (R_rem : ℝ) := by
        exact_mod_cast hMsm'_le
      have hM_r : (1 : ℝ) ≤ (M_sm : ℝ) := by exact_mod_cast hM_pos
      have hR_r : (1 : ℝ) ≤ (R_rem : ℝ) := by exact_mod_cast hR_pos
      nlinarith only [hc, hM_r, hR_r]
    have hlog := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    exact hlog
  -- Monotonicity of RHS in `P_z'` and `L_sm'`
  have hLsm'_nn : 0 ≤ Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2) :=
    log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hLsm_nn : 0 ≤ L_sm + L_rem := by
    have h1 : 0 ≤ L_sm := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have h2 : 0 ≤ L_rem := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    linarith only [h1, h2]
  have hW_ge2 : 2 ≤ W_dist := multiConeWeight_ge_two (K + ν_rem) N' R
  have hW_pos : 0 < W_dist := by linarith only [hW_ge2]
  have hP_r : (bridgePrimeSum S_small_1 D N' z : ℝ) ≤ (P_z : ℝ) := by exact_mod_cast hP_le
  have hlogP_le : Real.log ((bridgePrimeSum S_small_1 D N' z : ℝ) + 2) ≤ Real.log ((P_z : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith only [hP_r])
  have hlogLsm_le : Real.log (Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2) + 2) ≤
      Real.log (L_sm + L_rem + 2) :=
    Real.log_le_log (by linarith only [hLsm'_nn]) (by linarith only [hLsm'_le])
  have hf1 : 1 + L_cn / (D : ℝ) + (bridgePrimeSum S_small_1 D N' z : ℝ) ≤
      1 + L_cn / (D : ℝ) + (P_z : ℝ) := by linarith only [hP_r]
  have hf1_nn : 0 ≤ 1 + L_cn / (D : ℝ) + (bridgePrimeSum S_small_1 D N' z : ℝ) := by
    have hLcn_nn : 0 ≤ L_cn := by
      have : 0 ≤ (N' : ℝ) * Real.log ((R : ℝ) + 2) :=
        mul_nonneg (Nat.cast_nonneg _) (log_add_two_nonneg_m127 (Nat.cast_nonneg _))
      dsimp only [L_cn]; linarith only [this]
    positivity
  have hf2 : (Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2)) ^ (2 : ℕ) ≤
      (L_sm + L_rem) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hLsm'_nn hLsm'_le 2
  have hf3_nn : 0 ≤ Real.log ((D : ℝ) + 2) + Real.log ((bridgePrimeSum S_small_1 D N' z : ℝ) + 2) +
      Real.log (Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2) + 2) +
      Real.log (W_dist + 2) := by
    have a1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have a2 : 0 ≤ Real.log ((bridgePrimeSum S_small_1 D N' z : ℝ) + 2) :=
      log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have a3 : 0 ≤ Real.log (Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2) + 2) :=
      log_add_two_nonneg_m127 hLsm'_nn
    have a4 : 0 ≤ Real.log (W_dist + 2) := log_add_two_nonneg_m127 hW_pos.le
    linarith only [a1, a2, a3, a4]
  have hf3 : (Real.log ((D : ℝ) + 2) + Real.log ((bridgePrimeSum S_small_1 D N' z : ℝ) + 2) +
        Real.log (Real.log ((coneSmallPart S_small_1 (x * y * z) : ℝ) + 2) + 2) +
        Real.log (W_dist + 2)) ^ (3 : ℕ) ≤
      (Real.log ((D : ℝ) + 2) + Real.log ((P_z : ℝ) + 2) +
        Real.log (L_sm + L_rem + 2) + Real.log (W_dist + 2)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ hf3_nn (by linarith only [hlogP_le, hlogLsm_le]) 3
  refine le_trans hbound ?_
  have hm1 := mul_le_mul_of_nonneg_left hf1 hC_pos.le
  have hm2 := mul_le_mul_of_nonneg_right hm1 hW_pos.le
  have hhm2_nn : 0 ≤ C * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_dist :=
    mul_nonneg (mul_nonneg hC_pos.le (le_trans hf1_nn hf1)) hW_pos.le
  have hm3 := mul_le_mul hm2 hf2 (sq_nonneg _) hhm2_nn
  have hhm3_nn : 0 ≤ C * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_dist * (L_sm + L_rem) ^ (2 : ℕ) :=
    mul_nonneg hhm2_nn (sq_nonneg _)
  exact mul_le_mul hm3 hf3 (pow_nonneg hf3_nn 3) hhm3_nn

/-- 보조정리 127.2a: `1 ≤ t`이면 `Real.log t ≤ 3 * t ^ (1/3)`. -/
private lemma log_le_three_rpow_third_m127 {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ 3 * t ^ ((1 : ℝ) / 3) := by
  have ht_pos : 0 < t := by linarith only [ht]
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos ((1 : ℝ) / 3))
  rw [Real.log_rpow ht_pos] at h1
  linarith only [h1]

/-- 보조정리 127.2b (보편 `log^3` 자가부트스트랩):
    `2 ≤ H`, `1 ≤ A`, `2 ≤ C₂`, `H ≤ A * (C₂ + log(H + 2))^3`이면
    `H ≤ 2^20 * A * (C₂ + log(A + 2))^3`. -/
private lemma log_cube_bootstrap_m127 {H A C₂ : ℝ}
    (hH : 2 ≤ H) (hA : 1 ≤ A) (hC₂ : 2 ≤ C₂)
    (hbd : H ≤ A * (C₂ + Real.log (H + 2)) ^ (3 : ℕ)) :
    H ≤ (2 : ℝ) ^ (20 : ℕ) * A * (C₂ + Real.log (A + 2)) ^ (3 : ℕ) := by
  set U : ℝ := C₂ + Real.log (A + 2)
  have hlogA_nn : 0 ≤ Real.log (A + 2) := Real.log_nonneg (by linarith only [hA])
  have hU_ge2 : 2 ≤ U := by dsimp only [U]; linarith only [hC₂, hlogA_nn]
  have hU_pos : 0 < U := by linarith only [hU_ge2]
  set H₀ : ℝ := (2 : ℝ) ^ (20 : ℕ) * A * U ^ (3 : ℕ)
  have hH₀_pos : 0 < H₀ := by positivity
  by_contra hgt
  push Not at hgt
  set t : ℝ := H / H₀
  have ht_gt1 : 1 < t := (one_lt_div hH₀_pos).mpr hgt
  have ht_pos : 0 < t := by linarith only [ht_gt1]
  have hH_eq : H = t * H₀ := (div_mul_cancel₀ H hH₀_pos.ne').symm
  have harg_le : H + 2 ≤ t * ((2 : ℝ) ^ (21 : ℕ) * (A + 2) * U ^ (3 : ℕ)) := by
    have hU3_ge8 : (8 : ℝ) ≤ U ^ (3 : ℕ) := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hU_ge2 3
      norm_num at this; exact this
    have hsub : (2 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) * (A + 2) * U ^ (3 : ℕ) := by
      have h220 : (2 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ) := by norm_num
      nlinarith only [h220, hA, hU3_ge8]
    have h2 : 2 ≤ t * ((2 : ℝ) ^ (20 : ℕ) * (A + 2) * U ^ (3 : ℕ)) := by nlinarith only [ht_gt1, hsub]
    have h21 : (2 : ℝ) ^ (21 : ℕ) = 2 * (2 : ℝ) ^ (20 : ℕ) := by norm_num
    have hnn : 0 ≤ t * ((2 : ℝ) ^ (20 : ℕ) * U ^ (3 : ℕ)) := by positivity
    rw [hH_eq, h21]
    dsimp only [H₀]
    nlinarith only [h2, hnn]
  have hlog_le : C₂ + Real.log (H + 2) ≤ (Real.log t + 12) * U := by
    have h1 := Real.log_le_log (by linarith only [hH]) harg_le
    rw [Real.log_mul ht_pos.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have hlogU : Real.log U ≤ U := by linarith only [Real.log_le_sub_one_of_pos hU_pos]
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht_gt1.le
    have hlog2 := log_two_le_07_m127
    have hsum : C₂ + Real.log (H + 2) ≤ Real.log t + 15 + 4 * U := by
      dsimp only [U] at hlogU ⊢
      linarith only [h1, hlogU, hlog2]
    nlinarith only [hsum, hU_ge2, hlogt_nn]
  have ht13_ge1 : 1 ≤ t ^ ((1 : ℝ) / 3) := Real.one_le_rpow ht_gt1.le (by norm_num)
  have hbase_le : Real.log t + 12 ≤ 15 * t ^ ((1 : ℝ) / 3) := by
    have h := log_le_three_rpow_third_m127 ht_gt1.le
    linarith only [h, ht13_ge1]
  have hlog_nn : 0 ≤ C₂ + Real.log (H + 2) := by
    have := Real.log_nonneg (by linarith only [hH] : (1 : ℝ) ≤ H + 2)
    linarith only [this, hC₂]
  have hcube : (C₂ + Real.log (H + 2)) ^ (3 : ℕ) ≤ 15 ^ (3 : ℕ) * t * U ^ (3 : ℕ) := by
    have h1 : C₂ + Real.log (H + 2) ≤ (15 * t ^ ((1 : ℝ) / 3)) * U :=
      le_trans hlog_le (mul_le_mul_of_nonneg_right hbase_le hU_pos.le)
    have h2 := pow_le_pow_left₀ hlog_nn h1 3
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul ht_pos.le] at h2
    norm_num at h2
    linarith only [h2]
  have hcontra : H ≤ 15 ^ (3 : ℕ) * (t * A * U ^ (3 : ℕ)) := by
    have h1 := le_trans hbd (mul_le_mul_of_nonneg_left hcube (by linarith only [hA]))
    have hre : A * (15 ^ (3 : ℕ) * t * U ^ (3 : ℕ)) = 15 ^ (3 : ℕ) * (t * A * U ^ (3 : ℕ)) := by ring
    rwa [hre] at h1
  rw [hH_eq] at hcontra
  have hAU : 0 < t * A * U ^ (3 : ℕ) := by positivity
  have hbig : 15 ^ (3 : ℕ) * (t * A * U ^ (3 : ℕ)) < (2 : ℝ) ^ (20 : ℕ) * (t * A * U ^ (3 : ℕ)) :=
    mul_lt_mul_of_pos_right (by norm_num) hAU
  have hH₀_rw : t * H₀ = (2 : ℝ) ^ (20 : ℕ) * (t * A * U ^ (3 : ℕ)) := by dsimp only [H₀]; ring
  linarith only [hcontra, hbig, hH₀_rw]

set_option maxHeartbeats 800000 in
/-- **주정리 127.2 (`unconditional_distinct_valEntropy_archimedean_bridge_and_pasten_abc`)**:
    **고유-부치 엔트로피 `E_dist`로 아르키메데스 교량 + Pasten (2024) 비대칭 상계 동시 강화!**
    - 모듈 125의 `E_val(S_rem)`을 **엄격히 작은 고유-부치 엔트로피 `E_dist(S_rem) = ∑_{v ∈ V_dist} log v`**로 교체!
    - `E_dist = 0`(예: 원뿔 밖 잔여 소인수가 모두 무제곱)이면 `G_dist = 0`, `exp(705 * 0) = 1` — **100% 순수 다항로그!** -/
theorem unconditional_distinct_valEntropy_archimedean_bridge_and_pasten_abc :
    ∃ C : ℝ, 0 < C ∧
      (∀ (D N K : ℕ) (e : Fin K → ℕ) (S_small : Finset ℕ) (x y z : ℕ),
        1 ≤ D → 1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ x + z = y) →
        let N' : ℕ := max N 1
        let M_sm : ℕ := coneSmallPart S_small (x * y * z)
        let R_rem : ℕ := multiConeRemRad S_small D N e (x * y)
        let R : ℕ := rad (x * y * z)
        let E_dist : ℝ := multiConeDistinctValEntropy S_small D N e (x * y)
        let G_dist : ℝ := Real.sqrt (E_dist * (log2R ((R : ℝ) + 2) + Real.log ((N' : ℝ) + 2)))
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let L_cn : ℝ := (N' : ℝ) * Real.log ((R : ℝ) + 2) + 2
        let W_mc : ℝ := multiConeWeight K N' R
        let P_z : ℕ := bridgePrimeSum S_small D N z
        Real.log ((max y z : ℕ) : ℝ) ≤
          C * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc ^ (2 : ℕ) *
            Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) *
            (Real.log ((D : ℝ) + 2) + Real.log ((P_z : ℝ) + 2) +
              Real.log (L_sm + L_rem + 2) + Real.log (W_mc + 2) + 1) ^ (3 : ℕ)) ∧
      (∀ (D N K : ℕ) (e : Fin K → ℕ) (S_small : Finset ℕ) (a b c : ℕ),
        1 ≤ D → 1 ≤ a → 1 ≤ b → a.Coprime b → a + b = c →
        let N' : ℕ := max N 1
        let M_sm : ℕ := coneSmallPart S_small (b * c)
        let R_rem : ℕ := multiConeRemRad S_small D N e (b * c)
        let R : ℕ := rad (b * c)
        let E_dist : ℝ := multiConeDistinctValEntropy S_small D N e (b * c)
        let G_dist : ℝ := Real.sqrt (E_dist * (log2R ((R : ℝ) + 2) + Real.log ((N' : ℝ) + 2)))
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let W_mc : ℝ := multiConeWeight K N' R
        Real.log (c : ℝ) ≤
          2 * Real.log ((a : ℝ) + 2) +
            C * W_mc ^ (2 : ℕ) * Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) *
              (Real.log ((D : ℝ) + 2) + Real.log (W_mc + 2) +
                Real.log (L_sm + L_rem + 2) + 2) ^ (3 : ℕ)) := by
  obtain ⟨C₁, hC₁_pos, hbridge⟩ := unconditional_archimedean_bridge_one_side_collapse_abc 1
  -- Constant `K21` for the Pasten half (`R_rem = 21`)
  obtain ⟨K21, hK21_eq⟩ : ∃ K21 : ℝ, K21 =
      Real.exp (6600 * (Real.log (21 : ℝ) * log3R (21 : ℝ) / log2R (21 : ℝ))) := ⟨_, rfl⟩
  have hK21_ge1 : 1 ≤ K21 := by
    rw [hK21_eq]
    have hL21 : 0 ≤ Real.log (21 : ℝ) := Real.log_nonneg (by norm_num)
    have hL2 := log2R_gt_one_m127 (21 : ℝ)
    have hL3 : 0 < log3R (21 : ℝ) := by
      unfold log3R
      exact Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
    exact Real.one_le_exp (by positivity)
  obtain ⟨C_br, hCbr_eq⟩ : ∃ C_br : ℝ, C_br = C₁ * (705 : ℝ) ^ (3 : ℕ) := ⟨_, rfl⟩
  obtain ⟨C_pa, hCpa_eq⟩ : ∃ C_pa : ℝ, C_pa =
      (2 : ℝ) ^ (20 : ℕ) * (2 * K21) * (Real.log (2 * K21 + 2) + Real.log (21 : ℝ) + 1500) ^ (3 : ℕ) := ⟨_, rfl⟩
  set C : ℝ := max C_br C_pa
  have hCbr_pos : 0 < C_br := by rw [hCbr_eq]; positivity
  have hCpa_pos : 0 < C_pa := by
    rw [hCpa_eq]
    have : 0 ≤ Real.log (2 * K21 + 2) := Real.log_nonneg (by linarith only [hK21_ge1])
    have : 0 ≤ Real.log (21 : ℝ) := Real.log_nonneg (by norm_num)
    positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hCbr_pos (le_max_left C_br C_pa)
  refine ⟨C, hC_pos, ?_, ?_⟩
  · -- Part A: Archimedean-Bridge with `E_dist`
    intro D N K e S_small x y z hD hx hy hz hcop_xy hcop_xz hcop_yz hrel
      N' M_sm R_rem R E_dist G_dist L_sm L_rem L_cn W_mc P_z
    set T : ℕ := ⌊Real.exp G_dist⌋₊
    set S_small_T := multiConeSmallExpand S_small D N e (x * y) T
    set ν := (multiConeDistinctValsGt S_small D N e (x * y) T).card
    have hG_nn : 0 ≤ G_dist := Real.sqrt_nonneg _
    have hT_props := distinctValsGt_card_mul_log_le_G (S_small := S_small) (D := D) (N := N) (e := e) (x * y) N' R
    have hT_ge1 : 1 ≤ T := hT_props.1
    have hT_le_exp : (T : ℝ) ≤ Real.exp G_dist := hT_props.2.1
    have hrem1 : multiConeRemRad S_small_T D N' (multiConeAppendDistinctRays S_small D N e (x * y) T) (x * y) ≤ 1 := by
      dsimp only [S_small_T, N']
      rw [multiConeRemRad_eq_one_of_distinctVals_append hD hT_ge1]
    have hbound := hbridge D N' (K + ν) (multiConeAppendDistinctRays S_small D N e (x * y) T) S_small_T x y z hD hx hy hz hcop_xy hcop_xz hcop_yz hrel hrem1
    dsimp only at hbound
    -- Weight bound: `W' ≤ W_mc^2 * exp(700 * G_dist)`
    have hrad_xy_le : rad (x * y) ≤ R := by
      have hxy_pos : 0 < x * y := Nat.mul_pos hx hy
      have hdvd : rad (x * y) ∣ rad (x * y * z) := by
        unfold rad
        refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
        rw [Nat.mem_primeFactors] at hp ⊢
        exact ⟨hp.1, dvd_mul_of_dvd_left hp.2.1 z, (Nat.mul_pos hxy_pos hz).ne'⟩
      have hR_pos : 0 < rad (x * y * z) := by
        unfold rad; exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      exact Nat.le_of_dvd hR_pos hdvd
    have hW'_le : multiConeWeight (K + ν) N' R ≤ W_mc ^ (2 : ℕ) * Real.exp (700 * G_dist) :=
      multiConeWeight_distinctVals_threshold_split (S_small := S_small) (D := D) (N := N) (e := e) N' hrad_xy_le
    -- Small part bound: `L_sm' ≤ exp(G_dist) * (L_sm + L_rem)`
    have hcop_xyz : (x * y).Coprime z := Nat.Coprime.mul_left hcop_xz hcop_yz
    have hxy_pos : 1 ≤ x * y := Nat.mul_pos hx hy
    have hMsm'_le : coneSmallPart S_small_T (x * y * z) ≤ M_sm * R_rem ^ T := by
      rw [coneSmallPart_mul_of_coprime_m127 hxy_pos hz hcop_xyz,
          coneSmallPart_multiConeSmallExpand_coprime_eq T hcop_xyz]
      have hMsm_eq : M_sm = coneSmallPart S_small (x * y) * coneSmallPart S_small z :=
        coneSmallPart_mul_of_coprime_m127 hxy_pos hz hcop_xyz
      have hxy_le : coneSmallPart S_small_T (x * y) ≤ coneSmallPart S_small (x * y) * R_rem ^ T :=
        coneSmallPart_multiConeSmallExpand_le (x * y) T
      rw [hMsm_eq]
      calc coneSmallPart S_small_T (x * y) * coneSmallPart S_small z
          ≤ (coneSmallPart S_small (x * y) * R_rem ^ T) * coneSmallPart S_small z :=
            Nat.mul_le_mul_right _ hxy_le
        _ = coneSmallPart S_small (x * y) * coneSmallPart S_small z * R_rem ^ T := by ring
    have hLsm'_le : Real.log ((coneSmallPart S_small_T (x * y * z) : ℝ) + 2) ≤
        Real.exp G_dist * (L_sm + L_rem) := by
      have hM_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (x * y * z)
      have hR_pos : 1 ≤ R_rem := multiConeRemRad_pos S_small D N e (x * y)
      have hRT_ge1 : (1 : ℝ) ≤ (R_rem : ℝ) ^ T := one_le_pow₀ (by exact_mod_cast hR_pos)
      have h1 : (coneSmallPart S_small_T (x * y * z) : ℝ) + 2 ≤ ((M_sm : ℝ) + 2) * ((R_rem : ℝ) + 2) ^ T := by
        have hc : (coneSmallPart S_small_T (x * y * z) : ℝ) ≤ (M_sm : ℝ) * (R_rem : ℝ) ^ T := by
          exact_mod_cast hMsm'_le
        have hpow : (R_rem : ℝ) ^ T ≤ ((R_rem : ℝ) + 2) ^ T :=
          pow_le_pow_left₀ (by positivity) (by linarith) T
        have hM2_nn : (0 : ℝ) ≤ (M_sm : ℝ) + 2 := by positivity
        nlinarith only [hc, hRT_ge1, hpow, hM2_nn]
      have hlog := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      have hLsm_nn : 0 ≤ L_sm := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      have hexp_ge1 : 1 ≤ Real.exp G_dist := Real.one_le_exp hG_nn
      nlinarith only [hlog, hT_le_exp, hLsm_nn, hLrem_nn, hexp_ge1]
    have hP_le : bridgePrimeSum S_small_T D N' z ≤ P_z :=
      bridgePrimeSum_mono_subset_N Finset.subset_union_left (le_max_left N 1)
    have hW_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N' R
    have hW'_ge2 : 2 ≤ multiConeWeight (K + ν) N' R := multiConeWeight_ge_two (K + ν) N' R
    have hLsm'_nn : 0 ≤ Real.log ((coneSmallPart S_small_T (x * y * z) : ℝ) + 2) :=
      log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have hLsm_nn : 0 ≤ L_sm + L_rem := by
      have h1 : 0 ≤ L_sm := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      have h2 : 0 ≤ L_rem := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      linarith only [h1, h2]
    set U_br : ℝ := Real.log ((D : ℝ) + 2) + Real.log ((P_z : ℝ) + 2) +
      Real.log (L_sm + L_rem + 2) + Real.log (W_mc + 2) + 1
    have hUbr_ge1 : 1 ≤ U_br := by
      have a1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      have a2 : 0 ≤ Real.log ((P_z : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      have a3 : 0 ≤ Real.log (L_sm + L_rem + 2) := log_add_two_nonneg_m127 hLsm_nn
      have a4 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hW_ge2])
      dsimp only [U_br]; linarith only [a1, a2, a3, a4]
    have hlog_W' : Real.log (multiConeWeight (K + ν) N' R + 2) ≤ 1 + 2 * Real.log (W_mc + 2) + 700 * G_dist := by
      have h1 : multiConeWeight (K + ν) N' R + 2 ≤ 2 * ((W_mc + 2) ^ (2 : ℕ) * Real.exp (700 * G_dist)) := by
        have hexp_ge1 : 1 ≤ Real.exp (700 * G_dist) := Real.one_le_exp (by positivity)
        have hsq : W_mc ^ (2 : ℕ) ≤ (W_mc + 2) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by linarith only [hW_ge2]) (by linarith) 2
        have hW2_ge4 : 4 ≤ (W_mc + 2) ^ (2 : ℕ) := by nlinarith only [hW_ge2]
        nlinarith only [hW'_le, hsq, hexp_ge1, hW2_ge4]
      have hlog := Real.log_le_log (by linarith only [hW'_ge2]) h1
      rw [Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_pow, Real.log_exp] at hlog
      push_cast at hlog
      linarith only [hlog, log_two_le_07_m127]
    have hlog_Lsm' : Real.log (Real.log ((coneSmallPart S_small_T (x * y * z) : ℝ) + 2) + 2) ≤
        G_dist + Real.log (L_sm + L_rem + 2) := by
      have hexp_ge1 : 1 ≤ Real.exp G_dist := Real.one_le_exp hG_nn
      have h1 : Real.log ((coneSmallPart S_small_T (x * y * z) : ℝ) + 2) + 2 ≤
          Real.exp G_dist * (L_sm + L_rem + 2) := by nlinarith only [hLsm'_le, hexp_ge1]
      have hlog := Real.log_le_log (by linarith only [hLsm'_nn]) h1
      rw [Real.log_mul (Real.exp_pos _).ne' (by linarith only [hLsm_nn]), Real.log_exp] at hlog
      exact hlog
    have hP_r : (bridgePrimeSum S_small_T D N' z : ℝ) ≤ (P_z : ℝ) := by exact_mod_cast hP_le
    have hlogP_le : Real.log ((bridgePrimeSum S_small_T D N' z : ℝ) + 2) ≤ Real.log ((P_z : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith only [hP_r])
    have hlog_tot :
        Real.log ((D : ℝ) + 2) + Real.log ((bridgePrimeSum S_small_T D N' z : ℝ) + 2) +
          Real.log (Real.log ((coneSmallPart S_small_T (x * y * z) : ℝ) + 2) + 2) +
          Real.log (multiConeWeight (K + ν) N' R + 2) ≤
        705 * Real.exp G_dist * U_br := by
      have hsum : Real.log ((D : ℝ) + 2) + Real.log ((bridgePrimeSum S_small_T D N' z : ℝ) + 2) +
          Real.log (Real.log ((coneSmallPart S_small_T (x * y * z) : ℝ) + 2) + 2) +
          Real.log (multiConeWeight (K + ν) N' R + 2) ≤ 2 * U_br + 701 * G_dist := by
        have a1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
        have a2 : 0 ≤ Real.log ((P_z : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
        have a3 : 0 ≤ Real.log (L_sm + L_rem + 2) := log_add_two_nonneg_m127 hLsm_nn
        have a4 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hW_ge2])
        dsimp only [U_br]
        linarith only [hlogP_le, hlog_Lsm', hlog_W', a1, a2, a3, a4]
      have hexp_ge : 1 + G_dist ≤ Real.exp G_dist := by linarith only [Real.add_one_le_exp G_dist]
      nlinarith only [hsum, hexp_ge, hUbr_ge1, hG_nn]
    have hlog_tot_nn : 0 ≤ Real.log ((D : ℝ) + 2) + Real.log ((bridgePrimeSum S_small_T D N' z : ℝ) + 2) +
        Real.log (Real.log ((coneSmallPart S_small_T (x * y * z) : ℝ) + 2) + 2) +
        Real.log (multiConeWeight (K + ν) N' R + 2) := by
      have a1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      have a2 : 0 ≤ Real.log ((bridgePrimeSum S_small_T D N' z : ℝ) + 2) :=
        log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      have a3 : 0 ≤ Real.log (Real.log ((coneSmallPart S_small_T (x * y * z) : ℝ) + 2) + 2) :=
        log_add_two_nonneg_m127 hLsm'_nn
      have a4 : 0 ≤ Real.log (multiConeWeight (K + ν) N' R + 2) := Real.log_nonneg (by linarith only [hW'_ge2])
      linarith only [a1, a2, a3, a4]
    have hcube_le :
        (Real.log ((D : ℝ) + 2) + Real.log ((bridgePrimeSum S_small_T D N' z : ℝ) + 2) +
          Real.log (Real.log ((coneSmallPart S_small_T (x * y * z) : ℝ) + 2) + 2) +
          Real.log (multiConeWeight (K + ν) N' R + 2)) ^ (3 : ℕ) ≤
        (705 : ℝ) ^ (3 : ℕ) * Real.exp (3 * G_dist) * U_br ^ (3 : ℕ) := by
      have h1 := pow_le_pow_left₀ hlog_tot_nn hlog_tot 3
      rw [mul_pow, mul_pow, ← Real.exp_natCast_mul] at h1
      push_cast at h1; exact h1
    have hsq_Lsm : (Real.log ((coneSmallPart S_small_T (x * y * z) : ℝ) + 2)) ^ (2 : ℕ) ≤
        Real.exp (2 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) := by
      have h1 := pow_le_pow_left₀ hLsm'_nn hLsm'_le 2
      rw [mul_pow, ← Real.exp_natCast_mul] at h1
      push_cast at h1; exact h1
    have hf1 : 1 + L_cn / (D : ℝ) + (bridgePrimeSum S_small_T D N' z : ℝ) ≤
        1 + L_cn / (D : ℝ) + (P_z : ℝ) := by linarith only [hP_r]
    have hf1_nn : 0 ≤ 1 + L_cn / (D : ℝ) + (bridgePrimeSum S_small_T D N' z : ℝ) := by
      have hLcn_nn : 0 ≤ L_cn := by
        have : 0 ≤ (N' : ℝ) * Real.log ((R : ℝ) + 2) :=
          mul_nonneg (Nat.cast_nonneg _) (log_add_two_nonneg_m127 (Nat.cast_nonneg _))
        dsimp only [L_cn]; linarith only [this]
      positivity
    refine le_trans hbound ?_
    have hm1 := mul_le_mul_of_nonneg_left hf1 hC₁_pos.le
    have hm2 := mul_le_mul hm1 hW'_le (by linarith only [hW'_ge2])
      (mul_nonneg hC₁_pos.le (le_trans hf1_nn hf1))
    have hm3 := mul_le_mul hm2 hsq_Lsm (sq_nonneg _)
      (mul_nonneg (mul_nonneg hC₁_pos.le (le_trans hf1_nn hf1))
        (mul_nonneg (sq_nonneg W_mc) (Real.exp_pos _).le))
    have hm4 := mul_le_mul hm3 hcube_le (pow_nonneg hlog_tot_nn 3)
      (mul_nonneg (mul_nonneg (mul_nonneg hC₁_pos.le (le_trans hf1_nn hf1))
        (mul_nonneg (sq_nonneg W_mc) (Real.exp_pos _).le))
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    have hrearr :
        C₁ * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * (W_mc ^ (2 : ℕ) * Real.exp (700 * G_dist)) *
            (Real.exp (2 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ)) *
            ((705 : ℝ) ^ (3 : ℕ) * Real.exp (3 * G_dist) * U_br ^ (3 : ℕ)) =
          C_br * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc ^ (2 : ℕ) *
            Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_br ^ (3 : ℕ) := by
      have hexp_comb : Real.exp (700 * G_dist) * Real.exp (2 * G_dist) * Real.exp (3 * G_dist) =
          Real.exp (705 * G_dist) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hCbr_eq]
      calc C₁ * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * (W_mc ^ (2 : ℕ) * Real.exp (700 * G_dist)) *
              (Real.exp (2 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ)) *
              ((705 : ℝ) ^ (3 : ℕ) * Real.exp (3 * G_dist) * U_br ^ (3 : ℕ))
          = C₁ * (705 : ℝ) ^ (3 : ℕ) * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc ^ (2 : ℕ) *
              (Real.exp (700 * G_dist) * Real.exp (2 * G_dist) * Real.exp (3 * G_dist)) *
              (L_sm + L_rem) ^ (2 : ℕ) * U_br ^ (3 : ℕ) := by ring
        _ = C₁ * (705 : ℝ) ^ (3 : ℕ) * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc ^ (2 : ℕ) *
              Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_br ^ (3 : ℕ) := by rw [hexp_comb]
    rw [hrearr] at hm4
    have hCbr_le : C_br ≤ C := le_max_left C_br C_pa
    have hrest_nn : 0 ≤ (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc ^ (2 : ℕ) *
        Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_br ^ (3 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_trans hf1_nn hf1) (sq_nonneg W_mc))
        (Real.exp_pos _).le) (sq_nonneg _)) (pow_nonneg (by linarith only [hUbr_ge1]) 3)
    refine le_trans hm4 ?_
    calc C_br * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc ^ (2 : ℕ) *
            Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_br ^ (3 : ℕ)
        = C_br * ((1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc ^ (2 : ℕ) *
            Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_br ^ (3 : ℕ)) := by ring
      _ ≤ C * ((1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc ^ (2 : ℕ) *
            Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_br ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_right hCbr_le hrest_nn
      _ = C * (1 + L_cn / (D : ℝ) + (P_z : ℝ)) * W_mc ^ (2 : ℕ) *
            Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_br ^ (3 : ℕ) := by ring
  · -- Part B: Pasten (2024) asymmetric bound with `E_dist`
    intro D N K e S_small a b c hD ha hb hcop habc
      N' M_sm R_rem R E_dist G_dist L_sm L_rem W_mc
    have hG_nn : 0 ≤ G_dist := Real.sqrt_nonneg _
    have hW_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N' R
    have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (b * c)
    have hLsm_ge1 : 1 ≤ L_sm :=
      le_trans log_three_ge_one_m127
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2)))
    have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    set U_pa : ℝ := Real.log ((D : ℝ) + 2) + Real.log (W_mc + 2) + Real.log (L_sm + L_rem + 2) + 2
    have hUpa_ge2 : 2 ≤ U_pa := by
      have a1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hW_ge2])
      have a3 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hLrem_nn])
      dsimp only [U_pa]; linarith only [a1, a2, a3]
    have hrhs_nn : 0 ≤ C * W_mc ^ (2 : ℕ) * Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_pa ^ (3 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le (sq_nonneg W_mc))
        (Real.exp_pos _).le) (sq_nonneg _)) (pow_nonneg (by linarith only [hUpa_ge2]) 3)
    by_cases hsmall : Real.log (c : ℝ) ≤ 2 * Real.log ((a : ℝ) + 2)
    · linarith only [hsmall, hrhs_nn]
    push Not at hsmall
    have hloga_le : Real.log (a : ℝ) ≤ Real.log ((a : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hhalf_logc : Real.log (c : ℝ) ≤ 2 * (Real.log (c : ℝ) - Real.log (a : ℝ)) := by
      linarith only [hsmall, hloga_le]
    set T : ℕ := ⌊Real.exp G_dist⌋₊
    set S_small_T := multiConeSmallExpand S_small D N e (b * c) T
    set ν := (multiConeDistinctValsGt S_small D N e (b * c) T).card
    have hT_props := distinctValsGt_card_mul_log_le_G (S_small := S_small) (D := D) (N := N) (e := e) (b * c) N' R
    have hT_ge1 : 1 ≤ T := hT_props.1
    have hT_le_exp : (T : ℝ) ≤ Real.exp G_dist := hT_props.2.1
    have hL3_21 : 3 ≤ Real.log (21 : ℝ) := by
      have he3 : Real.exp 3 ≤ (21 : ℝ) := by
        have h1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
        have h2 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_natCast_mul]; norm_num
        have h3 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 3
        linarith only [h2, h3, show (2.72 : ℝ) ^ (3 : ℕ) ≤ 21 by norm_num]
      have h4 := Real.log_le_log (Real.exp_pos 3) he3
      rwa [Real.log_exp] at h4
    have hrem21 : multiConeRemRad S_small_T D N' (multiConeAppendDistinctRays S_small D N e (b * c) T) (b * c) ≤ 21 := by
      dsimp only [S_small_T, N']
      rw [multiConeRemRad_eq_one_of_distinctVals_append hD hT_ge1]; omega
    have hgap := c_exp_arch_gap_multiCone_subpoly (S_small := S_small_T) (D := D) (N := N') (K := K + ν)
      (e := multiConeAppendDistinctRays S_small D N e (b * c) T) (u := b) (v := a) (c := c) (R_rem := 21) (M_sm := coneSmallPart S_small_T (b * c)) (R := R)
      hD hb ha hcop.symm (by omega : b + a = c) hL3_21 hrem21 le_rfl le_rfl
    rw [show ((21 : ℕ) : ℝ) = (21 : ℝ) by norm_num, ← hK21_eq] at hgap
    set L_sm' : ℝ := Real.log ((coneSmallPart S_small_T (b * c) : ℝ) + 2)
    set W' : ℝ := multiConeWeight (K + ν) N' R
    set H : ℝ := max 2 (Real.log (c : ℝ))
    have hH_ge2 : 2 ≤ H := le_max_left 2 _
    have hlogc_le_H : Real.log (c : ℝ) ≤ H := le_max_right 2 _
    have hW'_ge2 : 2 ≤ W' := multiConeWeight_ge_two (K + ν) N' R
    have hLsm'_ge1 : 1 ≤ L_sm' :=
      le_trans log_three_ge_one_m127
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by have := coneSmallPart_pos S_small_T (b * c); omega : 3 ≤ coneSmallPart S_small_T (b * c) + 2)))
    have hW'_le : W' ≤ W_mc ^ (2 : ℕ) * Real.exp (700 * G_dist) :=
      multiConeWeight_distinctVals_threshold_split (S_small := S_small) (D := D) (N := N) (e := e) N' le_rfl
    have hLsm'_le : L_sm' ≤ Real.exp G_dist * (L_sm + L_rem) := by
      have h1 := log_coneSmallPart_multiConeSmallExpand_le (S_small := S_small) (D := D) (N := N) (e := e) (b * c) T
      have hexp_ge1 : 1 ≤ Real.exp G_dist := Real.one_le_exp hG_nn
      dsimp only [L_sm', L_sm, L_rem, M_sm, R_rem] at h1 ⊢
      nlinarith only [h1, hT_le_exp, hLsm_ge1, hLrem_nn, hexp_ge1]
    set A : ℝ := 2 * (W' * K21 * L_sm' ^ (2 : ℕ))
    set C₂ : ℝ := Real.log (21 : ℝ) + Real.log ((D : ℝ) + 2) + Real.log (L_sm' + 2) + Real.log (W' + 2)
    have hA_ge2 : 2 ≤ A := by
      have h1 : 1 ≤ W' * K21 * L_sm' ^ (2 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hW'_ge2]) hK21_ge1)
          (one_le_pow₀ hLsm'_ge1)
      dsimp only [A]; linarith only [h1]
    have hC₂_ge3 : 3 ≤ C₂ := by
      have a1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      have a2 : 0 ≤ Real.log (L_sm' + 2) := Real.log_nonneg (by linarith only [hLsm'_ge1])
      have a3 : 0 ≤ Real.log (W' + 2) := Real.log_nonneg (by linarith only [hW'_ge2])
      dsimp only [C₂]; linarith only [hL3_21, a1, a2, a3]
    have hH_bd : H ≤ A * (C₂ + Real.log (H + 2)) ^ (3 : ℕ) := by
      have hlogc_bd : Real.log (c : ℝ) ≤ A * (C₂ + Real.log (H + 2)) ^ (3 : ℕ) := by
        have hre : 2 * (W' * K21 * L_sm' ^ (2 : ℕ) * (C₂ + Real.log (H + 2)) ^ (3 : ℕ)) =
            A * (C₂ + Real.log (H + 2)) ^ (3 : ℕ) := by dsimp only [A]; ring
        have hgap' : Real.log (c : ℝ) - Real.log (a : ℝ) ≤
            W' * K21 * L_sm' ^ (2 : ℕ) * (C₂ + Real.log (H + 2)) ^ (3 : ℕ) := hgap
        linarith only [hhalf_logc, hgap', hre]
      have h2_le : 2 ≤ A * (C₂ + Real.log (H + 2)) ^ (3 : ℕ) := by
        have hlogH : 0 ≤ Real.log (H + 2) := Real.log_nonneg (by linarith only [hH_ge2])
        have hcb : 1 ≤ (C₂ + Real.log (H + 2)) ^ (3 : ℕ) := one_le_pow₀ (by linarith only [hC₂_ge3, hlogH])
        nlinarith only [hA_ge2, hcb]
      exact max_le h2_le hlogc_bd
    have hboot := log_cube_bootstrap_m127 hH_ge2 (by linarith only [hA_ge2]) (by linarith only [hC₂_ge3]) hH_bd
    -- Now bound `A ≤ 2 * K21 * W_mc^2 * exp(702 * G_dist) * (L_sm + L_rem)^2`
    have hA_le : A ≤ 2 * K21 * W_mc ^ (2 : ℕ) * Real.exp (702 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) := by
      have hsq_Lsm : L_sm' ^ (2 : ℕ) ≤ Real.exp (2 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) := by
        have h1 := pow_le_pow_left₀ (by linarith only [hLsm'_ge1]) hLsm'_le 2
        rw [mul_pow, ← Real.exp_natCast_mul] at h1; push_cast at h1; exact h1
      have hm1 := mul_le_mul_of_nonneg_right hW'_le (by linarith only [hK21_ge1] : 0 ≤ K21)
      have hm2 := mul_le_mul hm1 hsq_Lsm (sq_nonneg _)
        (mul_nonneg (mul_nonneg (sq_nonneg W_mc) (Real.exp_pos _).le) (by linarith only [hK21_ge1]))
      have hexp_comb : Real.exp (700 * G_dist) * Real.exp (2 * G_dist) = Real.exp (702 * G_dist) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [A]
      calc 2 * (W' * K21 * L_sm' ^ (2 : ℕ))
          ≤ 2 * (W_mc ^ (2 : ℕ) * Real.exp (700 * G_dist) * K21 * (Real.exp (2 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ))) := by
            linarith only [hm2]
        _ = 2 * K21 * W_mc ^ (2 : ℕ) * (Real.exp (700 * G_dist) * Real.exp (2 * G_dist)) * (L_sm + L_rem) ^ (2 : ℕ) := by ring
        _ = 2 * K21 * W_mc ^ (2 : ℕ) * Real.exp (702 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) := by rw [hexp_comb]
    -- Bound `C₂ + log(A + 2) ≤ (log(2*K21+2) + log 21 + 1500) * exp(G_dist) * U_pa`
    have hlog_W' : Real.log (W' + 2) ≤ 1 + 2 * Real.log (W_mc + 2) + 700 * G_dist := by
      have hexp_ge1 : 1 ≤ Real.exp (700 * G_dist) := Real.one_le_exp (by positivity)
      have hsq : W_mc ^ (2 : ℕ) ≤ (W_mc + 2) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hW_ge2]) (by linarith) 2
      have hW2_ge4 : 4 ≤ (W_mc + 2) ^ (2 : ℕ) := by nlinarith only [hW_ge2]
      have h1 : W' + 2 ≤ 2 * ((W_mc + 2) ^ (2 : ℕ) * Real.exp (700 * G_dist)) := by
        nlinarith only [hW'_le, hsq, hexp_ge1, hW2_ge4]
      have hlog := Real.log_le_log (by linarith only [hW'_ge2]) h1
      rw [Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_pow, Real.log_exp] at hlog
      push_cast at hlog; linarith only [hlog, log_two_le_07_m127]
    have hlog_Lsm' : Real.log (L_sm' + 2) ≤ G_dist + Real.log (L_sm + L_rem + 2) := by
      have hexp_ge1 : 1 ≤ Real.exp G_dist := Real.one_le_exp hG_nn
      have h1 : L_sm' + 2 ≤ Real.exp G_dist * (L_sm + L_rem + 2) := by nlinarith only [hLsm'_le, hexp_ge1]
      have hlog := Real.log_le_log (by linarith only [hLsm'_ge1]) h1
      rw [Real.log_mul (Real.exp_pos _).ne' (by linarith only [hLsm_ge1, hLrem_nn]), Real.log_exp] at hlog
      exact hlog
    have hlog_A : Real.log (A + 2) ≤ Real.log (2 * K21 + 2) + 2 * Real.log (W_mc + 2) +
        702 * G_dist + 2 * Real.log (L_sm + L_rem + 2) + 1 := by
      have h1 : A + 2 ≤ 2 * ((2 * K21 + 2) * (W_mc + 2) ^ (2 : ℕ) *
          Real.exp (702 * G_dist) * (L_sm + L_rem + 2) ^ (2 : ℕ)) := by
        have hprod_ge2 : 2 ≤ (2 * K21 + 2) * (W_mc + 2) ^ (2 : ℕ) *
            Real.exp (702 * G_dist) * (L_sm + L_rem + 2) ^ (2 : ℕ) := by
          have h1 : 1 ≤ (W_mc + 2) ^ (2 : ℕ) * Real.exp (702 * G_dist) * (L_sm + L_rem + 2) ^ (2 : ℕ) :=
            one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hW_ge2])) (Real.one_le_exp (by positivity)))
              (one_le_pow₀ (by linarith only [hLsm_ge1, hLrem_nn]))
          nlinarith only [hK21_ge1, h1]
        have hWsq : W_mc ^ (2 : ℕ) ≤ (W_mc + 2) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by linarith only [hW_ge2]) (by linarith) 2
        have hLsq : (L_sm + L_rem) ^ (2 : ℕ) ≤ (L_sm + L_rem + 2) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (by linarith only [hLsm_ge1, hLrem_nn]) (by linarith) 2
        have hle_base : 2 * K21 * W_mc ^ (2 : ℕ) * Real.exp (702 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) ≤
            (2 * K21 + 2) * (W_mc + 2) ^ (2 : ℕ) * Real.exp (702 * G_dist) * (L_sm + L_rem + 2) ^ (2 : ℕ) := by
          have hm1 := mul_le_mul (by linarith : 2 * K21 ≤ 2 * K21 + 2) hWsq (sq_nonneg _) (by linarith only [hK21_ge1])
          have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.exp_pos (702 * G_dist)).le
          exact mul_le_mul hm2 hLsq (sq_nonneg _) (by positivity)
        linarith only [hA_le, hle_base, hprod_ge2]
      have hlog := Real.log_le_log (by linarith only [hA_ge2]) h1
      rw [Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_exp] at hlog
      push_cast at hlog
      linarith only [hlog, log_two_le_07_m127]
    set M_pa : ℝ := Real.log (2 * K21 + 2) + Real.log (21 : ℝ) + 1500
    have hC2A_le : C₂ + Real.log (A + 2) ≤ M_pa * Real.exp G_dist * U_pa := by
      have hsum : C₂ + Real.log (A + 2) ≤
          (Real.log (2 * K21 + 2) + Real.log (21 : ℝ) + 2) + 4 * U_pa + 1403 * G_dist := by
        have a1 : 0 ≤ Real.log ((D : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
        have a2 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hW_ge2])
        have a3 : 0 ≤ Real.log (L_sm + L_rem + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hLrem_nn])
        dsimp only [C₂, U_pa]
        linarith only [hlog_W', hlog_Lsm', hlog_A, a1, a2, a3]
      have hK_nn : 0 ≤ Real.log (2 * K21 + 2) := Real.log_nonneg (by linarith only [hK21_ge1])
      have h21_nn : 0 ≤ Real.log (21 : ℝ) := Real.log_nonneg (by norm_num)
      have hexp_ge : 1 + G_dist ≤ Real.exp G_dist := by linarith only [Real.add_one_le_exp G_dist]
      have hMpa_ge : 1500 ≤ M_pa := by dsimp only [M_pa]; linarith only [hK_nn, h21_nn]
      have hs1 : Real.log (2 * K21 + 2) + Real.log (21 : ℝ) + 2 + 4 * U_pa + 1403 * G_dist ≤
          M_pa * U_pa + M_pa * G_dist := by
        dsimp only [M_pa]; nlinarith only [hK_nn, h21_nn, hUpa_ge2, hG_nn]
      have hUG : G_dist ≤ U_pa * G_dist := by nlinarith only [hUpa_ge2, hG_nn]
      have hs2 : M_pa * U_pa + M_pa * G_dist ≤ (M_pa * U_pa) * (1 + G_dist) := by
        nlinarith only [hMpa_ge, hUG]
      have hs3 : (M_pa * U_pa) * (1 + G_dist) ≤ (M_pa * U_pa) * Real.exp G_dist :=
        mul_le_mul_of_nonneg_left hexp_ge (by nlinarith only [hMpa_ge, hUpa_ge2])
      linarith only [hsum, hs1, hs2, hs3,
        show (M_pa * U_pa) * Real.exp G_dist = M_pa * Real.exp G_dist * U_pa by ring]
    have hC2A_nn : 0 ≤ C₂ + Real.log (A + 2) := by
      have := Real.log_nonneg (by linarith only [hA_ge2] : (1 : ℝ) ≤ A + 2)
      linarith only [this, hC₂_ge3]
    have hcube_pa : (C₂ + Real.log (A + 2)) ^ (3 : ℕ) ≤
        M_pa ^ (3 : ℕ) * Real.exp (3 * G_dist) * U_pa ^ (3 : ℕ) := by
      have h1 := pow_le_pow_left₀ hC2A_nn hC2A_le 3
      rw [mul_pow, mul_pow, ← Real.exp_natCast_mul] at h1
      push_cast at h1; exact h1
    have hfin : H ≤ C_pa * W_mc ^ (2 : ℕ) * Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_pa ^ (3 : ℕ) := by
      have hm1 := mul_le_mul_of_nonneg_left hA_le (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ))
      have hm2 := mul_le_mul hm1 hcube_pa (pow_nonneg hC2A_nn 3) (by positivity)
      have hexp_comb : Real.exp (702 * G_dist) * Real.exp (3 * G_dist) = Real.exp (705 * G_dist) := by
        rw [← Real.exp_add]; congr 1; ring
      refine le_trans hboot (le_trans hm2 ?_)
      rw [hCpa_eq]
      dsimp only [M_pa]
      calc (2 : ℝ) ^ (20 : ℕ) * (2 * K21 * W_mc ^ (2 : ℕ) * Real.exp (702 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ)) *
              ((Real.log (2 * K21 + 2) + Real.log (21 : ℝ) + 1500) ^ (3 : ℕ) * Real.exp (3 * G_dist) * U_pa ^ (3 : ℕ))
          = (2 : ℝ) ^ (20 : ℕ) * (2 * K21) * (Real.log (2 * K21 + 2) + Real.log (21 : ℝ) + 1500) ^ (3 : ℕ) *
              W_mc ^ (2 : ℕ) * (Real.exp (702 * G_dist) * Real.exp (3 * G_dist)) *
              (L_sm + L_rem) ^ (2 : ℕ) * U_pa ^ (3 : ℕ) := by ring
        _ ≤ _ := by rw [hexp_comb]
    have hCpa_le : C_pa ≤ C := le_max_right C_br C_pa
    have hrest_nn : 0 ≤ W_mc ^ (2 : ℕ) * Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_pa ^ (3 : ℕ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg W_mc) (Real.exp_pos _).le) (sq_nonneg _))
        (pow_nonneg (by linarith only [hUpa_ge2]) 3)
    have hloga_nn : 0 ≤ 2 * Real.log ((a : ℝ) + 2) := by
      have := log_add_two_nonneg_m127 (Nat.cast_nonneg a); linarith only [this]
    have hscale : C_pa * W_mc ^ (2 : ℕ) * Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_pa ^ (3 : ℕ) ≤
        C * W_mc ^ (2 : ℕ) * Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_pa ^ (3 : ℕ) := by
      calc C_pa * W_mc ^ (2 : ℕ) * Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_pa ^ (3 : ℕ)
          = C_pa * (W_mc ^ (2 : ℕ) * Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_pa ^ (3 : ℕ)) := by ring
        _ ≤ C * (W_mc ^ (2 : ℕ) * Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_pa ^ (3 : ℕ)) :=
            mul_le_mul_of_nonneg_right hCpa_le hrest_nn
        _ = C * W_mc ^ (2 : ℕ) * Real.exp (705 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) * U_pa ^ (3 : ℕ) := by ring
    linarith only [hlogc_le_H, hfin, hscale, hloga_nn]

/-- **보조정리 127.2c (`cmTwist_point_exact_abc_decomposition`)**:
    모듈 80의 `cmTwist_rational_point_divisibility_law`를 정밀 확장하여,
    $C_{p, d} : u^2 + 4 d t^p = 1$ ($p \ge 1, d \ge 1, t = X/Y > 0$)의 임의의 유리점으로부터
    서로소 $a + b = c$를 구성하여 다음을 동시에 증명한다:
    1. $u.\mathrm{den} \le c$,
    2. $\mathrm{rad}(a b) \le \mathrm{rad}(2 d) \cdot \mathrm{rad}(X)$, $\mathrm{rad}(c) \le 2 \cdot \mathrm{rad}(Y)$,
    3. `S_small := (2 * d).primeFactors.filter (fun q => ¬ q ∣ X)`에 대해
       `coneSmallPart S_small (a * b) ≤ 4 * d`,
    4. $q \nmid 2 d$인 모든 소수 $q$에 대해 `(a * b).factorization q = p * X.factorization q`! -/
theorem cmTwist_point_exact_abc_decomposition {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    {u t : ℚ} (ht : 0 < t) (heq : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a.Coprime b ∧ a + b = c ∧
      u.den ≤ c ∧
      rad (a * b) ≤ rad (2 * d) * rad t.num.natAbs ∧
      rad c ≤ 2 * rad t.den ∧
      coneSmallPart ((2 * d).primeFactors.filter (fun q => ¬ q ∣ t.num.natAbs)) (a * b) ≤ 4 * d ∧
      ∀ q : ℕ, q.Prime → ¬ q ∣ 2 * d → (a * b).factorization q = p * t.num.natAbs.factorization q := by
  obtain ⟨hA_lt_B, hX_pos, hdioph, hB2_dvd_Yp, hYp_dvd, _, _⟩ :=
    cmTwist_rational_point_divisibility_law hp hd ht heq
  set A : ℤ := u.num
  set B : ℕ := u.den
  set X : ℕ := t.num.natAbs
  set Y : ℕ := t.den
  have hB_pos : 0 < B := u.pos
  have hY_pos : 0 < Y := t.pos
  set s₁ : ℕ := B + A.natAbs
  set s₂ : ℕ := B - A.natAbs
  set g : ℕ := Nat.gcd s₁ s₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd2 : g ∣ 2 := by
    have hsum : g ∣ 2 * B := by
      have h := dvd_add (Nat.gcd_dvd_left s₁ s₂) (Nat.gcd_dvd_right s₁ s₂)
      rwa [show s₁ + s₂ = 2 * B by omega] at h
    have hdiff : g ∣ 2 * A.natAbs := by
      have h := Nat.dvd_sub (Nat.gcd_dvd_left s₁ s₂) (Nat.gcd_dvd_right s₁ s₂)
      rwa [show s₁ - s₂ = 2 * A.natAbs by omega] at h
    have hgcd := Nat.dvd_gcd hdiff hsum
    rwa [Nat.gcd_mul_left, u.reduced.gcd_eq_one, mul_one] at hgcd
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
  let a : ℕ := s₁ / g
  let b : ℕ := s₂ / g
  let c : ℕ := a + b
  have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hg_pos
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
  have hcop_ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hga : g * a = s₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = s₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgc : g * c = 2 * B := by dsimp only [c]; linarith only [hga, hgb, show s₁ + s₂ = 2 * B by omega]
  have hB_le_c : B ≤ c := by nlinarith only [hgc, hg_le2]
  have hdiff_eq : g ^ 2 * (a * b) = B ^ 2 - A.natAbs ^ 2 := by
    have h1 : s₁ * s₂ = B ^ 2 - A.natAbs ^ 2 := by
      have hle : A.natAbs ≤ B := hA_lt_B.le
      zify [hle, Nat.pow_le_pow_left hle 2]
      dsimp only [s₁, s₂]; push_cast [hle]; ring
    calc g ^ 2 * (a * b) = (g * a) * (g * b) := by ring
      _ = s₁ * s₂ := by rw [hga, hgb]
      _ = B ^ 2 - A.natAbs ^ 2 := h1
  obtain ⟨k, hk_eq⟩ := hB2_dvd_Yp
  have hk_pos : 1 ≤ k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk_eq
    exact (pow_pos hY_pos p).ne' hk_eq
  have hk_dvd_4d : k ∣ 4 * d := by
    rw [hk_eq] at hYp_dvd
    have hB2_pos : 0 < B ^ 2 := pow_pos hB_pos 2
    obtain ⟨m, hm⟩ := hYp_dvd
    refine ⟨m, ?_⟩
    have h1 : B ^ 2 * (4 * d) = B ^ 2 * (k * m) := by linarith only [hm]
    exact Nat.eq_of_mul_eq_mul_left hB2_pos h1
  have hmaster : g ^ 2 * k * (a * b) = 4 * d * X ^ p := by
    have h1 : B ^ 2 * (4 * d * X ^ p) = B ^ 2 * (g ^ 2 * k * (a * b)) := by
      calc B ^ 2 * (4 * d * X ^ p) = 4 * d * X ^ p * B ^ 2 := by ring
        _ = (B ^ 2 - A.natAbs ^ 2) * Y ^ p := hdioph
        _ = (g ^ 2 * (a * b)) * (B ^ 2 * k) := by rw [hdiff_eq, hk_eq]
        _ = B ^ 2 * (g ^ 2 * k * (a * b)) := by ring
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos 2) h1).symm
  have hab_dvd : a * b ∣ 4 * d * X ^ p := ⟨g ^ 2 * k, by linarith only [hmaster]⟩
  have hrad_ab : rad (a * b) ≤ rad (2 * d) * rad X := by
    have hsub : (a * b).primeFactors ⊆ (2 * d).primeFactors ∪ X.primeFactors := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ 4 * d * X ^ p := dvd_trans (Nat.dvd_of_mem_primeFactors hq) hab_dvd
      rcases hq_pr.dvd_mul.mp hq_dvd with h4d | hXp
      · refine Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hq_pr, ?_, by omega⟩)
        rcases hq_pr.dvd_mul.mp h4d with h4 | hd'
        · have h2 : q ∣ 2 := hq_pr.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from h4)
          exact dvd_mul_of_dvd_left h2 d
        · exact dvd_mul_of_dvd_right hd' 2
      · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_pr.dvd_of_dvd_pow hXp, by omega⟩)
    have h1 : rad (a * b) ≤ ∏ q ∈ (2 * d).primeFactors ∪ X.primeFactors, q := by
      unfold rad
      have hdvd : (∏ q ∈ (a * b).primeFactors, q) ∣ ∏ q ∈ (2 * d).primeFactors ∪ X.primeFactors, q :=
        Finset.prod_dvd_prod_of_subset _ _ id hsub
      have hpos : 0 < ∏ q ∈ (2 * d).primeFactors ∪ X.primeFactors, q :=
        Finset.prod_pos fun q hq => by
          rcases Finset.mem_union.mp hq with h | h <;> exact (Nat.prime_of_mem_primeFactors h).pos
      exact Nat.le_of_dvd hpos hdvd
    have h2 : (∏ q ∈ (2 * d).primeFactors ∪ X.primeFactors, q) ≤ rad (2 * d) * rad X := by
      unfold rad
      have hmul := Finset.prod_union_inter (s₁ := (2 * d).primeFactors) (s₂ := X.primeFactors) (f := fun x => x)
      have hinter_pos : 0 < ∏ q ∈ (2 * d).primeFactors ∩ X.primeFactors, q :=
        Finset.prod_pos fun q hq =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1).pos
      calc ∏ q ∈ (2 * d).primeFactors ∪ X.primeFactors, q
          ≤ (∏ q ∈ (2 * d).primeFactors ∪ X.primeFactors, q) * ∏ q ∈ (2 * d).primeFactors ∩ X.primeFactors, q :=
            Nat.le_mul_of_pos_right _ hinter_pos
        _ = (∏ q ∈ (2 * d).primeFactors, q) * ∏ q ∈ X.primeFactors, q := hmul
    exact le_trans h1 h2
  have hrad_c : rad c ≤ 2 * rad Y := by
    have hc_dvd : c ∣ 2 * B := ⟨g, by linarith only [hgc]⟩
    have hsub : c.primeFactors ⊆ {2} ∪ Y.primeFactors := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ 2 * B := dvd_trans (Nat.dvd_of_mem_primeFactors hq) hc_dvd
      rcases hq_pr.dvd_mul.mp hq_dvd with h2 | hB
      · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp h2
        exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hq2)
      · have hqY : q ∣ Y := hq_pr.dvd_of_dvd_pow (dvd_trans (dvd_pow hB (by norm_num : 2 ≠ 0)) ⟨k, hk_eq⟩)
        exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq_pr, hqY, hY_pos.ne'⟩)
    have h1 : rad c ≤ ∏ q ∈ ({2} ∪ Y.primeFactors : Finset ℕ), q := by
      unfold rad
      have hdvd : (∏ q ∈ c.primeFactors, q) ∣ ∏ q ∈ ({2} ∪ Y.primeFactors : Finset ℕ), q :=
        Finset.prod_dvd_prod_of_subset _ _ id hsub
      have hpos : 0 < ∏ q ∈ ({2} ∪ Y.primeFactors : Finset ℕ), q :=
        Finset.prod_pos fun q hq => by
          rcases Finset.mem_union.mp hq with h | h
          · rw [Finset.mem_singleton.mp h]; norm_num
          · exact (Nat.prime_of_mem_primeFactors h).pos
      exact Nat.le_of_dvd hpos hdvd
    have h2 : (∏ q ∈ ({2} ∪ Y.primeFactors : Finset ℕ), q) ≤ 2 * rad Y := by
      unfold rad
      have hmul := Finset.prod_union_inter (s₁ := ({2} : Finset ℕ)) (s₂ := Y.primeFactors) (f := fun x => x)
      rw [Finset.prod_singleton] at hmul
      have hinter_pos : 0 < ∏ q ∈ ({2} : Finset ℕ) ∩ Y.primeFactors, q :=
        Finset.prod_pos fun q hq =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).2).pos
      calc ∏ q ∈ ({2} ∪ Y.primeFactors : Finset ℕ), q
          ≤ (∏ q ∈ ({2} ∪ Y.primeFactors : Finset ℕ), q) * ∏ q ∈ ({2} : Finset ℕ) ∩ Y.primeFactors, q :=
            Nat.le_mul_of_pos_right _ hinter_pos
        _ = 2 * ∏ q ∈ Y.primeFactors, q := hmul
    exact le_trans h1 h2
  have hsm_le : coneSmallPart ((2 * d).primeFactors.filter (fun q => ¬ q ∣ X)) (a * b) ≤ 4 * d := by
    set S_sm := (2 * d).primeFactors.filter (fun q => ¬ q ∣ X)
    have hdvd_4d : coneSmallPart S_sm (a * b) ∣ 4 * d := by
      unfold coneSmallPart
      have hcop_X : (∏ q ∈ (a * b).primeFactors.filter (· ∈ S_sm), q ^ (a * b).factorization q).Coprime (X ^ p) := by
        refine Nat.Coprime.pow_right p ?_
        refine Nat.Coprime.prod_left fun q hq => ?_
        have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hq_not_X : ¬ q ∣ X := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).2
        exact (hq_pr.coprime_iff_not_dvd.mpr hq_not_X).pow_left _
      have hdvd_ab : (∏ q ∈ (a * b).primeFactors.filter (· ∈ S_sm), q ^ (a * b).factorization q) ∣ a * b :=
        coneSmallPart_dvd (Nat.mul_pos ha_pos hb_pos)
      exact hcop_X.dvd_of_dvd_mul_right (dvd_trans hdvd_ab hab_dvd)
    exact Nat.le_of_dvd (by omega) hdvd_4d
  have hval_out : ∀ q : ℕ, q.Prime → ¬ q ∣ 2 * d → (a * b).factorization q = p * X.factorization q := by
    intro q hq_pr hq_not_2d
    have hq_not_4d : ¬ q ∣ 4 * d := fun h => by
      rcases hq_pr.dvd_mul.mp h with h4 | hd'
      · exact hq_not_2d (dvd_mul_of_dvd_left (hq_pr.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from h4)) d)
      · exact hq_not_2d (dvd_mul_of_dvd_right hd' 2)
    have hq_not_g : ¬ q ∣ g := fun h =>
      hq_not_2d (dvd_mul_of_dvd_left (dvd_trans h hg_dvd2) d)
    have hq_not_k : ¬ q ∣ k := fun h => hq_not_4d (dvd_trans h hk_dvd_4d)
    have hfact := congrArg (fun n => n.factorization q) hmaster
    rw [Nat.factorization_mul (by positivity : g ^ 2 * k ≠ 0) (by positivity : a * b ≠ 0),
        Nat.factorization_mul (by positivity : g ^ 2 ≠ 0) (by omega : k ≠ 0),
        Nat.factorization_mul (by omega : 4 * d ≠ 0) (by positivity : X ^ p ≠ 0),
        Nat.factorization_pow, Nat.factorization_pow] at hfact
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hfact
    have hvg : g.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_g
    have hvk : k.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_k
    have hv4d : (4 * d).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_4d
    rw [hvg, hvk, hv4d] at hfact
    omega
  exact ⟨a, b, c, ha_pos, hb_pos, hcop_ab, rfl, hB_le_c, hrad_ab, hrad_c, hsm_le, hval_out⟩

end DistinctValArchimedeanBridge

/-! ## Section 3 (Part 4): 높이-2 초특이·비활성 형식군 Coleman 적분 반-부치 법칙 (Theorems 127.5 & 127.6) -/

section SuperspecialFormalGroupHalfValuation

/-- 보조정리 127.3: 홀수 `2 * m + 1`과 `p ∣ q + 1`에 대해 `p ∣ q ^ (2 * m + 1) + 1`. -/
private lemma dvd_pow_odd_add_one {p q : ℕ} (hpq : p ∣ q + 1) (m : ℕ) :
    p ∣ q ^ (2 * m + 1) + 1 := by
  have h1 : ((q : ℤ) + 1) ∣ ((q : ℤ) ^ (2 * m + 1) + 1) := by
    have h := sub_dvd_pow_sub_pow (q : ℤ) (-1) (2 * m + 1)
    have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rwa [sub_neg_eq_add, hodd, sub_neg_eq_add] at h
  have h2 : (p : ℤ) ∣ ((q : ℤ) + 1) := by
    exact_mod_cast hpq
  have h3 : (p : ℤ) ∣ (((q ^ (2 * m + 1) + 1 : ℕ) : ℤ)) := by
    push_cast; exact dvd_trans h2 h1
  exact Int.natCast_dvd_natCast.mp h3

/-- 보조정리 127.4: `p ∣ q + 1`이면 `p`와 `q`는 서로소이다. -/
private lemma coprime_of_dvd_add_one {p q : ℕ} (hpq : p ∣ q + 1) : p.Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd1 : Nat.gcd p q ∣ q + 1 := dvd_trans (Nat.gcd_dvd_left p q) hpq
  have hdvd2 : Nat.gcd p q ∣ q := Nat.gcd_dvd_right p q
  have hdvd_one : Nat.gcd p q ∣ 1 := by
    have h := Nat.dvd_sub hdvd1 hdvd2
    rwa [Nat.add_sub_cancel_left] at h
  exact Nat.eq_one_of_dvd_one hdvd_one

/-- 보조정리 127.5: Kummer 정리에 의한 중심이항계수의 `q`-진 부치 하계.
    `S ⊆ Finset.Ico 1 b`의 모든 원소 `i`가 `q ^ i ≤ 2 * (k % q ^ i)`를 만족하면
    `S.card ≤ multiplicity q (Nat.choose (2 * k) k)`! -/
private lemma card_le_multiplicity_centralBinom {q k b : ℕ} [hq : Fact q.Prime]
    (hb : Nat.log q (2 * k) < b) (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.Ico 1 b)
    (hS_carry : ∀ i ∈ S, q ^ i ≤ 2 * (k % q ^ i)) :
    S.card ≤ multiplicity q (Nat.choose (2 * k) k) := by
  have h2k : 2 * k = k + k := two_mul k
  rw [h2k, multiplicity_choose' (p := q) (n := k) (k := k) (b := b) (by rwa [← h2k])]
  refine Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨hS_sub hi, ?_⟩
  have hc := hS_carry i hi
  omega

/-- **정리 127.5 (`cmTwist_superspecial_coleman_half_valuation_law`)**:
    **$C_{p, d}$ 위의 높이-2 초특이(Superspecial) 형식군 Coleman 적분 반-부치 법칙!**
    모든 `p ≥ 3`, `0 ≤ j ≤ (p - 3) / 2` (`2 * j + 3 ≤ p`), 초특이 소수 `q` (`p ∣ q + 1`, 즉 `q ≡ -1 (mod p)`),
    모든 `k : ℕ`에 대해:
    $$\left\lceil \frac{v_q(p k + j + 1)}{2} \right\rceil \;\le\; v_q\!\left(\binom{2k}{k}\right)!$$
    증명: `s = multiplicity q (p * k + j + 1)`이라 두면, 모든 홀수 `i = 2 * m + 1 ∈ [1, s]`에 대해
    `q^i + 1 = C_i * p`, `a_i = (j + 1) * C_i`가 `2 * a_i ≤ q^i` 및 `k % q^i = q^i - a_i`를 만족하므로
    `2 * (k % q^i) ≥ q^i`가 성립하여 Kummer 정리에 의해 최소 `(s + 1) / 2`개의 올림이 발생한다! -/
theorem cmTwist_superspecial_coleman_half_valuation_law {p j q k : ℕ} [hq : Fact q.Prime]
    (hp : 3 ≤ p) (hj : 2 * j + 3 ≤ p) (hpq : p ∣ q + 1) :
    (multiplicity q (p * k + j + 1) + 1) / 2 ≤ multiplicity q (Nat.choose (2 * k) k) := by
  set s := multiplicity q (p * k + j + 1)
  set b := max (Nat.log q (2 * k) + 1) (s + 1)
  have hb : Nat.log q (2 * k) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hs_le_b : s + 1 ≤ b := le_max_right _ _
  have hqs_dvd : q ^ s ∣ p * k + j + 1 := pow_multiplicity_dvd q (p * k + j + 1)
  set S : Finset ℕ := (Finset.range ((s + 1) / 2)).image (fun m => 2 * m + 1)
  have hS_card : S.card = (s + 1) / 2 := by
    rw [Finset.card_image_of_injective _ (fun m₁ m₂ h => by omega), Finset.card_range]
  rw [← hS_card]
  refine card_le_multiplicity_centralBinom hb S ?_ ?_
  · intro i hi
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    have hm_lt : m < (s + 1) / 2 := Finset.mem_range.mp hm
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    have hm_lt : m < (s + 1) / 2 := Finset.mem_range.mp hm
    set i := 2 * m + 1
    have hi_le_s : i ≤ s := by omega
    have hqi_dvd : q ^ i ∣ p * k + j + 1 := dvd_trans (pow_dvd_pow q hi_le_s) hqs_dvd
    have hqi_pos : 0 < q ^ i := pow_pos hq.out.pos i
    -- `p ∣ q^i + 1`, write `q^i + 1 = p * C_i` with `1 ≤ C_i`
    obtain ⟨C_i, hCi⟩ := dvd_pow_odd_add_one hpq m
    have hCi_ge1 : 1 ≤ C_i := by
      by_contra h0; push Not at h0
      have hC0 : C_i = 0 := by omega
      rw [hC0, mul_zero] at hCi; omega
    set a_i := (j + 1) * C_i
    have h2a_le : 2 * a_i ≤ q ^ i := by
      have h1 : 2 * (j + 1) ≤ p - 1 := by omega
      have h2 : 2 * a_i ≤ (p - 1) * C_i := by
        dsimp only [a_i]
        calc 2 * ((j + 1) * C_i) = (2 * (j + 1)) * C_i := by ring
          _ ≤ (p - 1) * C_i := Nat.mul_le_mul_right C_i h1
      have h3 : (p - 1) * C_i + C_i = p * C_i := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
      change q ^ i + 1 = p * C_i at hCi
      omega
    have ha_pos : 1 ≤ a_i := Nat.mul_pos (Nat.succ_pos j) hCi_ge1
    set u := q ^ i - a_i
    have hu_lt : u < q ^ i := by omega
    set r := k % q ^ i
    have hr_lt : r < q ^ i := Nat.mod_lt k hqi_pos
    -- Show `q^i ∣ p * r + (j + 1)`
    have hdvd_r : q ^ i ∣ p * r + (j + 1) := by
      have hmod : p * k + j + 1 ≡ p * r + (j + 1) [MOD q ^ i] := by
        have hkr : k ≡ r [MOD q ^ i] := (Nat.mod_modEq k (q ^ i)).symm
        simpa only [add_assoc] using (hkr.mul_left p).add_right (j + 1)
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl _)).mp hqi_dvd
    -- Show `q^i ∣ p * u + (j + 1)`
    have hdvd_u : q ^ i ∣ p * u + (j + 1) := by
      have hpu : p * u + (j + 1) = (p - (j + 1)) * q ^ i := by
        have hsub : p * u + p * a_i = p * q ^ i := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : a_i ≤ q ^ i)]
        have hpa : p * a_i = (j + 1) * q ^ i + (j + 1) := by
          dsimp only [a_i]
          calc p * ((j + 1) * C_i) = (j + 1) * (p * C_i) := by ring
            _ = (j + 1) * (q ^ i + 1) := by rw [← hCi]
            _ = (j + 1) * q ^ i + (j + 1) := by ring
        have hmul_sub : (p - (j + 1)) * q ^ i + (j + 1) * q ^ i = p * q ^ i := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : j + 1 ≤ p)]
        omega
      rw [hpu]; exact dvd_mul_left (q ^ i) _
    -- Compare `r` and `u` mod `q^i` via coprimality of `p` and `q^i`
    have hcop : p.Coprime (q ^ i) := (coprime_of_dvd_add_one hpq).pow_right i
    have hru_eq : r = u := by
      have hmod_pr : p * r + (j + 1) ≡ p * u + (j + 1) [MOD q ^ i] := by
        rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hdvd_r, Nat.mod_eq_zero_of_dvd hdvd_u]
      have hmod_p : p * r ≡ p * u [MOD q ^ i] := Nat.ModEq.add_right_cancel' (j + 1) hmod_pr
      have hmod : r ≡ u [MOD q ^ i] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod_p
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hu_lt] at hmod
      exact hmod
    rw [hru_eq]
    dsimp only [u]; omega

/-- **따름정리 127.5a (`cmTwist_superspecial_coleman_coeff_quadratic_integral`)**:
    초특이 소수 `q` (`p ∣ q + 1`)에서 Coleman 계수 `C(2k, k) / (p * k + j + 1)`은:
    1. 모든 `k ≥ 0`에 대해 `padicValRat q ≥ -⌊v_q(p * k + j + 1) / 2⌋`,
    2. 특히 **`p * k + j + 1 < q ^ 2`인 모든 항에서 `q`-진 정수 (`padicValRat q ≥ 0`, 분모 0!)**! -/
theorem cmTwist_superspecial_coleman_coeff_quadratic_integral {p j q k : ℕ} [hq : Fact q.Prime]
    (hp : 3 ≤ p) (hj : 2 * j + 3 ≤ p) (hpq : p ∣ q + 1) :
    -((multiplicity q (p * k + j + 1) / 2 : ℕ) : ℤ) ≤
      padicValRat q ((Nat.centralBinom k : ℚ) / ((p * k + j + 1 : ℕ) : ℚ)) ∧
    (p * k + j + 1 < q ^ 2 →
      0 ≤ padicValRat q ((Nat.centralBinom k : ℚ) / ((p * k + j + 1 : ℕ) : ℚ))) := by
  set n := p * k + j + 1
  have hn_pos : 0 < n := by omega
  have hcb_ne : (Nat.centralBinom k : ℚ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hval_eq : padicValRat q ((Nat.centralBinom k : ℚ) / (n : ℚ)) =
      (multiplicity q (Nat.choose (2 * k) k) : ℤ) - (multiplicity q n : ℤ) := by
    rw [padicValRat.div hcb_ne hn_ne, padicValRat.of_nat, padicValRat.of_nat, Nat.centralBinom_eq_two_mul_choose]
  have hhalf := cmTwist_superspecial_coleman_half_valuation_law (p := p) (j := j) (q := q) (k := k) hp hj hpq
  change (multiplicity q n + 1) / 2 ≤ multiplicity q (Nat.choose (2 * k) k) at hhalf
  rw [hval_eq]
  constructor
  · have hnat : multiplicity q n ≤ multiplicity q (Nat.choose (2 * k) k) + multiplicity q n / 2 := by
      omega
    omega
  · intro hlt
    have hs_le1 : multiplicity q n ≤ 1 := by
      by_contra hge2; push Not at hge2
      have hq2_dvd : q ^ 2 ∣ n := dvd_trans (pow_dvd_pow q hge2) (pow_multiplicity_dvd q n)
      have hq2_le : q ^ 2 ≤ n := Nat.le_of_dvd hn_pos hq2_dvd
      omega
    have hnat : multiplicity q n ≤ multiplicity q (Nat.choose (2 * k) k) := by omega
    omega

/-- 보조정리 127.6: `q % 5 = 2` 또는 `q % 5 = 3`이면 `q ^ 4 % 5 = 1`, 따라서 `q ^ i % 5 = q ^ (i % 4) % 5`. -/
private lemma pow_mod_five_period4 {q : ℕ} (hq5 : q % 5 = 2 ∨ q % 5 = 3) (i : ℕ) :
    q ^ i % 5 = q ^ (i % 4) % 5 := by
  have hq4 : q ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    rcases hq5 with h | h <;> rw [h]
  conv_lhs => rw [← Nat.div_add_mod i 4, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hq4]
  simp

/-- 보조정리 127.7: `Ico 1 (s + 1)` 중 `i % 4 = 1 ∨ i % 4 = 2`인 원소 개수는
    `(s + 1) / 2` 이상이고, 특히 `s = 2`이면 정확히 `2`이다. -/
private lemma card_Ico_mod4_one_or_two (s : ℕ) :
    (s + 1) / 2 ≤ #{i ∈ Finset.Ico 1 (s + 1) | i % 4 = 1 ∨ i % 4 = 2} ∧
    (s = 2 → 2 ≤ #{i ∈ Finset.Ico 1 (s + 1) | i % 4 = 1 ∨ i % 4 = 2}) := by
  have hrec : ∀ n : ℕ,
      #{i ∈ Finset.Ico 1 (n + 1) | i % 4 = 1 ∨ i % 4 = 2} =
        2 * (n / 4) + min (n % 4) 2 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
      rw [hsplit, Finset.filter_insert]
      split_ifs with hcond
      · rw [Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1), ih]
        omega
      · rw [ih]; omega
  rw [hrec s]
  constructor <;> omega

/-- **정리 127.6 (`cmQuintic_inert_halfChannel_cubic_integrality`)**:
    **$C_{5, d}$ 위의 비활성(Inert) 소수 $q \equiv 2, 3 \pmod 5$ 3차-정수성(Cubic Integrality) 및 반-부치 법칙!**
    모든 소수 `q`와 `j : ℕ` (`(q % 5 = 2 ∧ j = 0) ∨ (q % 5 = 3 ∧ j = 1)`), 모든 `k : ℕ`에 대해:
    1. `v_q(C(2k, k)) ≥ (v_q(5k + j + 1) + 1) / 2` (전역 반-부치 법칙),
    2. `v_q(5k + j + 1) = 2 → 2 ≤ v_q(C(2k, k))` (주기-4 올림 패턴 `[1, 1, 0, 0, ...]`),
    3. **`5k + j + 1 < q^3`인 모든 항에서 `q`-진 정수 (`padicValRat q ≥ 0`, 분모 0!)**! -/
theorem cmQuintic_inert_halfChannel_cubic_integrality {q j k : ℕ} [hq : Fact q.Prime]
    (hcase : (q % 5 = 2 ∧ j = 0) ∨ (q % 5 = 3 ∧ j = 1)) :
    (multiplicity q (5 * k + j + 1) + 1) / 2 ≤ multiplicity q (Nat.choose (2 * k) k) ∧
    (multiplicity q (5 * k + j + 1) = 2 → 2 ≤ multiplicity q (Nat.choose (2 * k) k)) ∧
    (5 * k + j + 1 < q ^ 3 →
      0 ≤ padicValRat q ((Nat.centralBinom k : ℚ) / ((5 * k + j + 1 : ℕ) : ℚ))) := by
  set s := multiplicity q (5 * k + j + 1)
  set b := max (Nat.log q (2 * k) + 1) (s + 1)
  have hb : Nat.log q (2 * k) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hs_le_b : s + 1 ≤ b := le_max_right _ _
  have hqs_dvd : q ^ s ∣ 5 * k + j + 1 := pow_multiplicity_dvd q (5 * k + j + 1)
  have hq5 : q % 5 = 2 ∨ q % 5 = 3 := hcase.imp And.left And.left
  set S : Finset ℕ := (Finset.Ico 1 (s + 1)).filter (fun i => i % 4 = 1 ∨ i % 4 = 2)
  have hS_le : S.card ≤ multiplicity q (Nat.choose (2 * k) k) := by
    refine card_le_multiplicity_centralBinom hb S ?_ ?_
    · intro i hi
      have h1 := (Finset.mem_filter.mp hi).1
      have h2 := Finset.mem_Ico.mp h1
      exact Finset.mem_Ico.mpr ⟨h2.1, lt_of_lt_of_le h2.2 hs_le_b⟩
    · intro i hi
      have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      have hi_mod4 := (Finset.mem_filter.mp hi).2
      have hi1 : 1 ≤ i := hIco.1
      have hi_le_s : i ≤ s := by omega
      have hqi_dvd : q ^ i ∣ 5 * k + j + 1 := dvd_trans (pow_dvd_pow q hi_le_s) hqs_dvd
      have hqi_pos : 0 < q ^ i := pow_pos hq.out.pos i
      set r := k % q ^ i
      have hr_lt : r < q ^ i := Nat.mod_lt k hqi_pos
      have hdvd_r : q ^ i ∣ 5 * r + (j + 1) := by
        have hmod : 5 * k + j + 1 ≡ 5 * r + (j + 1) [MOD q ^ i] := by
          have hkr : k ≡ r [MOD q ^ i] := (Nat.mod_modEq k (q ^ i)).symm
          simpa only [add_assoc] using (hkr.mul_left 5).add_right (j + 1)
        exact (Nat.ModEq.dvd_iff hmod (dvd_refl _)).mp hqi_dvd
      obtain ⟨c, hc⟩ := hdvd_r
      have hj_le1 : j ≤ 1 := by rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      have hc_ge1 : 1 ≤ c := by
        by_contra h0; push Not at h0
        have hc0 : c = 0 := by omega
        rw [hc0, mul_zero] at hc; omega
      have hc_le4 : c ≤ 4 := by
        have hlt5 : 5 * r + (j + 1) < 5 * q ^ i := by omega
        rw [hc] at hlt5
        nlinarith only [hlt5, hqi_pos]
      have hmod5 : (q ^ i % 5 * c) % 5 = (j + 1) % 5 := by
        have h := congrArg (· % 5) hc
        rw [Nat.mul_mod] at h
        have hlhs : (5 * r + (j + 1)) % 5 = (j + 1) % 5 := by omega
        rw [hlhs] at h
        simpa only [Nat.mod_mod_of_dvd _ (dvd_refl 5), Nat.mul_mod] using h.symm
      have hqi_mod5 : q ^ i % 5 = q ^ (i % 4) % 5 := pow_mod_five_period4 hq5 i
      rw [hqi_mod5] at hmod5
      rcases hcase with ⟨hq2, rfl⟩ | ⟨hq3, rfl⟩
      · have hqi_ge2 : 2 ≤ q ^ i :=
          le_trans hq.out.two_le (Nat.le_self_pow (by omega : i ≠ 0) q)
        rcases hi_mod4 with h1 | h2
        · rw [h1, pow_one, hq2] at hmod5
          have hc3 : c = 3 := by omega
          rw [hc3] at hc; omega
        · rw [h2, Nat.pow_mod, hq2] at hmod5
          have hc4 : c = 4 := by omega
          rw [hc4] at hc; omega
      · have hq_ge3 : 3 ≤ q := by have := hq.out.two_le; omega
        rcases hi_mod4 with h1 | h2
        · rw [h1, pow_one, hq3] at hmod5
          have hc4 : c = 4 := by omega
          have hqi_ge3 : 3 ≤ q ^ i :=
            le_trans hq_ge3 (Nat.le_self_pow (by omega : i ≠ 0) q)
          rw [hc4] at hc; omega
        · rw [h2, Nat.pow_mod, hq3] at hmod5
          have hc3 : c = 3 := by omega
          have hi_ge2 : 2 ≤ i := by omega
          have hqi_ge9 : 9 ≤ q ^ i :=
            le_trans (show 9 ≤ 3 ^ 2 by norm_num)
              (le_trans (Nat.pow_le_pow_left hq_ge3 2) (Nat.pow_le_pow_right (by omega) hi_ge2))
          rw [hc3] at hc; omega
  obtain ⟨hcard_half, hcard_two⟩ := card_Ico_mod4_one_or_two s
  have h1 : (s + 1) / 2 ≤ multiplicity q (Nat.choose (2 * k) k) := le_trans hcard_half hS_le
  have h2 : s = 2 → 2 ≤ multiplicity q (Nat.choose (2 * k) k) := fun hs2 => le_trans (hcard_two hs2) hS_le
  refine ⟨h1, h2, fun hlt => ?_⟩
  set n := 5 * k + j + 1
  have hn_pos : 0 < n := by omega
  have hcb_ne : (Nat.centralBinom k : ℚ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hval_eq : padicValRat q ((Nat.centralBinom k : ℚ) / (n : ℚ)) =
      (multiplicity q (Nat.choose (2 * k) k) : ℤ) - (s : ℤ) := by
    rw [padicValRat.div hcb_ne hn_ne, padicValRat.of_nat, padicValRat.of_nat, Nat.centralBinom_eq_two_mul_choose]
  rw [hval_eq]
  have hs_le2 : s ≤ 2 := by
    by_contra hge3; push Not at hge3
    have hq3_dvd : q ^ 3 ∣ n := dvd_trans (pow_dvd_pow q hge3) hqs_dvd
    have hq3_le : q ^ 3 ≤ n := Nat.le_of_dvd hn_pos hq3_dvd
    omega
  have hs_le_cb : s ≤ multiplicity q (Nat.choose (2 * k) k) := by
    rcases Nat.le_succ_iff.mp hs_le2 with hle1 | hs2
    · omega
    · exact hs2 ▸ h2 hs2
  omega

end SuperspecialFormalGroupHalfValuation

/-! ## Section 4 (Phase 2 — Theorems 127.3 & 127.4): 합성 전단 고유-부치 무제한 제3항 `abc` + 균일 종수 CM 꼬임 $C_{p, d}(\mathbb{Q})$ 높이 돌파 -/

section CompositeShearedDistinctValAndCMTwist

private lemma multiConeWeight_mono_K_R {K₁ K₂ N R₁ R₂ : ℕ}
    (hK : K₁ ≤ K₂) (hR : R₁ ≤ R₂) :
    multiConeWeight K₁ N R₁ ≤ multiConeWeight K₂ N R₂ := by
  unfold multiConeWeight
  have h1 : ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K₁ + 60) ≤ ((2 : ℝ) ^ (15 : ℕ)) ^ (60 * K₂ + 60) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlogK1_ge1 : 1 ≤ Real.log (4 * (K₁ : ℝ) + 6) :=
    le_trans log_three_ge_one_m127
      (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) K₁]))
  have hlogK_le : Real.log (4 * (K₁ : ℝ) + 6) ≤ Real.log (4 * (K₂ : ℝ) + 6) :=
    Real.log_le_log (by positivity) (by linarith [show (K₁ : ℝ) ≤ (K₂ : ℝ) by exact_mod_cast hK])
  have h2 : (Real.log (4 * (K₁ : ℝ) + 6)) ^ (16 * K₁ + 16) ≤
      (Real.log (4 * (K₂ : ℝ) + 6)) ^ (16 * K₂ + 16) :=
    le_trans (pow_le_pow_left₀ (by linarith only [hlogK1_ge1]) hlogK_le _)
      (pow_le_pow_right₀ (le_trans hlogK1_ge1 hlogK_le) (by omega))
  have hLcn1_ge2 : 2 ≤ (N : ℝ) * Real.log ((R₁ : ℝ) + 2) + 2 := by
    have : 0 ≤ (N : ℝ) * Real.log ((R₁ : ℝ) + 2) :=
      mul_nonneg (Nat.cast_nonneg N) (log_add_two_nonneg_m127 (Nat.cast_nonneg R₁))
    linarith only [this]
  have hLcn_le : (N : ℝ) * Real.log ((R₁ : ℝ) + 2) + 2 ≤ (N : ℝ) * Real.log ((R₂ : ℝ) + 2) + 2 := by
    have hlogR : Real.log ((R₁ : ℝ) + 2) ≤ Real.log ((R₂ : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith [show (R₁ : ℝ) ≤ (R₂ : ℝ) by exact_mod_cast hR])
    have := mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg N)
    linarith only [this]
  have h3 : ((N : ℝ) * Real.log ((R₁ : ℝ) + 2) + 2) ^ (2 * K₁ + 1) ≤
      ((N : ℝ) * Real.log ((R₂ : ℝ) + 2) + 2) ^ (2 * K₂ + 1) :=
    le_trans (pow_le_pow_left₀ (by linarith only [hLcn1_ge2]) hLcn_le _)
      (pow_le_pow_right₀ (by linarith only [hLcn1_ge2, hLcn_le]) (by omega))
  have hm12 := mul_le_mul h1 h2 (pow_nonneg (by linarith only [hlogK1_ge1]) _) (by positivity)
  exact mul_le_mul hm12 h3 (pow_nonneg (by linarith only [hLcn1_ge2]) _)
    (mul_nonneg (by positivity) (pow_nonneg (by linarith only [hlogK1_ge1, hlogK_le]) _))

attribute [local irreducible] multiConeWeight

/-- **보조정리 127.8 (`multiConeDistinctValEntropy_le_valEntropy`)**:
    고유-부치 엔트로피는 항상 전체 부치 엔트로피 이하이다 (`E_dist ≤ E_val`)! -/
lemma multiConeDistinctValEntropy_le_valEntropy (S_small : Finset ℕ) (D N : ℕ) {K : ℕ}
    (e : Fin K → ℕ) (m : ℕ) :
    multiConeDistinctValEntropy S_small D N e m ≤ multiConeValEntropy S_small D N e m := by
  set S_rem := multiConeRemPrimes S_small D N e m
  set V_dist := multiConeDistinctVals S_small D N e m
  -- For each `v ∈ V_dist`, pick a representative prime `rep v ∈ S_rem` with `m.factorization (rep v) = v`.
  let rep : ℕ → ℕ := fun v =>
    if h : ∃ p ∈ S_rem, m.factorization p = v then Classical.choose h else 0
  have hrep_mem : ∀ v ∈ V_dist, rep v ∈ S_rem ∧ m.factorization (rep v) = v := by
    intro v hv
    have hv_img : v ∈ S_rem.image (fun p => m.factorization p) := (Finset.mem_filter.mp hv).1
    obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp hv_img
    have hex : ∃ q ∈ S_rem, m.factorization q = v := ⟨p, hp, hpv⟩
    dsimp only [rep]; simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hrep_inj : Set.InjOn rep (V_dist : Set ℕ) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 := (hrep_mem v₁ hv₁).2
    have h2 := (hrep_mem v₂ hv₂).2
    rw [← h1, ← h2, heq]
  have hsum_img : ∑ v ∈ V_dist, Real.log (v : ℝ) =
      ∑ p ∈ V_dist.image rep, Real.log ((m.factorization p : ℕ) : ℝ) := by
    rw [Finset.sum_image hrep_inj]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(hrep_mem v hv).2]
  have hsub : V_dist.image rep ⊆ S_rem := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact (hrep_mem v hv).1
  unfold multiConeDistinctValEntropy multiConeValEntropy
  change ∑ v ∈ V_dist, Real.log (v : ℝ) ≤ ∑ p ∈ S_rem, Real.log ((m.factorization p : ℕ) : ℝ)
  rw [hsum_img]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
  have hpf := (Finset.mem_filter.mp hp).1
  have hne : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hpf)
  exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m.factorization p))

private lemma subpoly_exp_mono_m127 {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log x * ((log3R x) ^ (3 : ℕ) / log2R x) ≤
      Real.log y * ((log3R y) ^ (3 : ℕ) / log2R y) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hy_pos : 0 < y := by linarith only [hx, hxy]
  have hlogx_ge1 : 1 ≤ Real.log x := le_trans log_three_ge_one_m127 (Real.log_le_log (by norm_num) hx)
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  have hL2x_gt1 : 1 < log2R x := log2R_gt_one_m127 x
  have hL2y_gt1 : 1 < log2R y := log2R_gt_one_m127 y
  have hL2_le : log2R x ≤ log2R y := by
    unfold log2R
    exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
      (max_le_max_left 3 hlog_le)
  have hL3x_pos : 0 < log3R x := by
    unfold log3R
    exact Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
  have hL3_le : log3R x ≤ log3R y := by
    unfold log3R
    exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
      (max_le_max_left 3 hL2_le)
  -- Helper: `u / log u ≤ v / log v` for `3 ≤ u ≤ v`
  have hdiv_mono_ge3 : ∀ {u v : ℝ}, 3 ≤ u → u ≤ v → u / Real.log u ≤ v / Real.log v := by
    intro u v hu huv
    have hu_pos : 0 < u := by linarith only [hu]
    have hv_pos : 0 < v := by linarith only [hu, huv]
    have hlogu_ge1 : 1 ≤ Real.log u := le_trans log_three_ge_one_m127 (Real.log_le_log (by norm_num) hu)
    have hlogv_ge1 : 1 ≤ Real.log v := le_trans hlogu_ge1 (Real.log_le_log hu_pos huv)
    rw [div_le_div_iff₀ (by linarith only [hlogu_ge1]) (by linarith only [hlogv_ge1])]
    have hstep := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [Real.log_div hv_pos.ne' hu_pos.ne'] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep hu_pos.le
    rw [show u * (v / u - 1) = v - u by field_simp [hu_pos.ne']] at hmul
    nlinarith only [hmul, hlogu_ge1, huv]
  -- Show `Real.log x / log2R x ≤ Real.log y / log2R y`
  have hratio_le : Real.log x / log2R x ≤ Real.log y / log2R y := by
    by_cases hy3 : Real.log y ≤ 3
    · have hx3 : Real.log x ≤ 3 := le_trans hlog_le hy3
      have h1 : log2R x = Real.log 3 := by unfold log2R; rw [max_eq_left hx3]
      have h2 : log2R y = Real.log 3 := by unfold log2R; rw [max_eq_left hy3]
      rw [h1, h2]
      exact div_le_div_of_nonneg_right hlog_le (by linarith only [log_three_ge_one_m127])
    · push Not at hy3
      have h2 : log2R y = Real.log (Real.log y) := by unfold log2R; rw [max_eq_right hy3.le]
      rw [h2]
      by_cases hx3 : Real.log x ≤ 3
      · have h1 : log2R x = Real.log 3 := by unfold log2R; rw [max_eq_left hx3]
        rw [h1]
        exact le_trans
          (div_le_div_of_nonneg_right hx3 (by linarith only [log_three_ge_one_m127]))
          (hdiv_mono_ge3 le_rfl hy3.le)
      · push Not at hx3
        have h1 : log2R x = Real.log (Real.log x) := by unfold log2R; rw [max_eq_right hx3.le]
        rw [h1]
        exact hdiv_mono_ge3 hx3.le hlog_le
  have hcube_le : (log3R x) ^ (3 : ℕ) ≤ (log3R y) ^ (3 : ℕ) :=
    pow_le_pow_left₀ hL3x_pos.le hL3_le 3
  have h1 : Real.log x * ((log3R x) ^ (3 : ℕ) / log2R x) = (Real.log x / log2R x) * (log3R x) ^ (3 : ℕ) := by ring
  have h2 : Real.log y * ((log3R y) ^ (3 : ℕ) / log2R y) = (Real.log y / log2R y) * (log3R y) ^ (3 : ℕ) := by ring
  rw [h1, h2]
  exact mul_le_mul hratio_le hcube_le (pow_nonneg hL3x_pos.le 3)
    (div_nonneg (by linarith only [hlogx_ge1, hlog_le]) (by linarith only [hL2y_gt1]))

set_option maxHeartbeats 800000 in
/-- **주정리 127.3 (`unconditional_composite_sheared_distinct_valEntropy_unbounded_third_term_abc`)**:
    **모듈 126 합성 전단 무제한 제3항 엔진에서 `E_val(S_rem)`을 고유-부치 엔트로피 `E_dist(S_rem)`으로 엄격 대체!**
    - 제3항 `z`의 소인수 개수 `ω(z)`·`E_val(z)`에 완전 무관 (`M_z = ∏_{p ∈ largeValPrimes z T_z} p`만 진입).
    - `x * y` 쪽의 잔여 소인수 개수 `ω(x * y)`에 완전 무관하며 오직 고유-부치 엔트로피 `E_dist`만 진입!
    - `E_dist = 0`이면 `G_dist = 0`, `exp(705 * 0) = 1`! -/
theorem unconditional_composite_sheared_distinct_valEntropy_unbounded_third_term_abc :
    ∃ C₀ C_M : ℝ, 0 < C₀ ∧ 0 < C_M ∧
      ∀ {K N x y z T_z : ℕ} (e : Fin K → ℕ) (S_small : Finset ℕ),
        1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ y + z = x) → 1 ≤ T_z →
        let N' : ℕ := max N 1
        let R : ℕ := rad (x * y * z)
        let R_xy : ℕ := rad (x * y)
        let R_rem : ℕ := multiConeRemRad S_small 1 N e (x * y)
        let E_dist : ℝ := multiConeDistinctValEntropy S_small 1 N e (x * y)
        let M_sm : ℕ := coneSmallPart S_small (x * y)
        let M_z : ℕ := ∏ p ∈ largeValPrimes z T_z, p
        let c_max : ℕ := max x (max y z)
        let L1R : ℝ := Real.log ((R : ℝ) + 2)
        let L1R_xy : ℝ := Real.log ((R_xy : ℝ) + 2)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let G_dist : ℝ := Real.sqrt (E_dist * (log2R ((R_xy : ℝ) + 2) + Real.log ((N' : ℝ) + 2)))
        let W_mc : ℝ := multiConeWeight K N' R_xy
        let E_M : ℝ := Real.log ((M_z : ℝ) + 2) *
          ((log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_z : ℝ) + 2))
        let U_poly : ℝ := Real.log (W_mc + 2) + Real.log (L_sm + L1R + 2) +
          Real.log ((T_z : ℝ) + 2) + Real.log ((N' : ℝ) + 2) + 2
        Real.log (c_max : ℝ) ≤
          C₀ * Real.exp (C_M * E_M) * Real.exp (705 * G_dist) * W_mc ^ (2 : ℕ) *
            ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) *
            (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
  obtain ⟨C₁, C_M, hC₁_pos, hCM_pos, h126⟩ :=
    unconditional_composite_sheared_multiCone_valEntropy_unbounded_third_term_abc
  obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : ℝ, C₀ = C₁ * 4 * (705 : ℝ) ^ (3 : ℕ) := ⟨_, rfl⟩
  have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; positivity
  refine ⟨C₀, C_M, hC₀_pos, hCM_pos, ?_⟩
  intro K N x y z T_z e S_small hx hy hz hxy hxz hyz hrel hTz
    N' R R_xy R_rem E_dist M_sm M_z c_max L1R L1R_xy L_sm L_rem G_dist W_mc E_M U_poly
  set T : ℕ := ⌊Real.exp G_dist⌋₊
  set S_small_T := multiConeSmallExpand S_small 1 N e (x * y) T
  set ν := (multiConeDistinctValsGt S_small 1 N e (x * y) T).card
  have hG_nn : 0 ≤ G_dist := Real.sqrt_nonneg _
  have hT_props := distinctValsGt_card_mul_log_le_G (S_small := S_small) (D := 1) (N := N) (e := e) (x * y) N' R_xy
  have hT_ge1 : 1 ≤ T := hT_props.1
  have hT_le_exp : (T : ℝ) ≤ Real.exp G_dist := hT_props.2.1
  have hbound := h126 (K := K + ν) (N := N') (x := x) (y := y) (z := z) (T_z := T_z)
    (multiConeAppendDistinctRays S_small 1 N e (x * y) T) S_small_T hx hy hz hxy hxz hyz hrel hTz
  dsimp only at hbound
  -- `S_rem' = ∅` implies `E_val' = 0` and `R_rem' = 1`!
  have hrem_empty : multiConeRemPrimes S_small_T 1 N' (multiConeAppendDistinctRays S_small 1 N e (x * y) T) (x * y) = ∅ :=
    multiConeRemPrimes_empty_of_distinctVals_append le_rfl hT_ge1
  have hEval0 : multiConeValEntropy S_small_T 1 N' (multiConeAppendDistinctRays S_small 1 N e (x * y) T) (x * y) = 0 := by
    unfold multiConeValEntropy; rw [hrem_empty, Finset.sum_empty]
  have hRrem1 : multiConeRemRad S_small_T 1 N' (multiConeAppendDistinctRays S_small 1 N e (x * y) T) (x * y) = 1 :=
    multiConeRemRad_eq_one_of_distinctVals_append le_rfl hT_ge1
  rw [hEval0, hRrem1] at hbound
  simp only [zero_mul, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one] at hbound
  set W' : ℝ := multiConeWeight (K + ν) N' R_xy
  set L_sm' : ℝ := Real.log ((coneSmallPart S_small_T (x * y) : ℝ) + 2)
  have hW_ge2 : 2 ≤ W_mc := multiConeWeight_ge_two K N' R_xy
  have hW'_ge2 : 2 ≤ W' := multiConeWeight_ge_two (K + ν) N' R_xy
  have hW'_le : W' ≤ W_mc ^ (2 : ℕ) * Real.exp (700 * G_dist) :=
    multiConeWeight_distinctVals_threshold_split (S_small := S_small) (D := 1) (N := N) (e := e) N' le_rfl
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (x * y)
  have hLsm_ge_log3 : Real.log 3 ≤ L_sm :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2))
  have hLsm_ge1 : 1 ≤ L_sm := le_trans log_three_ge_one_m127 hLsm_ge_log3
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hLsm'_nn : 0 ≤ L_sm' := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hexp_ge1 : 1 ≤ Real.exp G_dist := Real.one_le_exp hG_nn
  have hLsm'_le : L_sm' ≤ Real.exp G_dist * (L_sm + L_rem) := by
    have h1 := log_coneSmallPart_multiConeSmallExpand_le (S_small := S_small) (D := 1) (N := N) (e := e) (x * y) T
    dsimp only [L_sm', L_sm, L_rem, M_sm, R_rem] at h1 ⊢
    nlinarith only [h1, hT_le_exp, hLsm_ge1, hLrem_nn, hexp_ge1]
  have hLsum_le : L_sm' + Real.log (((1 : ℕ) : ℝ) + 2) ≤ 2 * Real.exp G_dist * (L_sm + L_rem) := by
    have hlog12 : Real.log (((1 : ℕ) : ℝ) + 2) = Real.log 3 := by norm_num
    rw [hlog12]
    nlinarith only [hLsm'_le, hLsm_ge_log3, hLsm_ge1, hLrem_nn, hexp_ge1]
  have hsq_Lsum : (L_sm' + Real.log (((1 : ℕ) : ℝ) + 2)) ^ (2 : ℕ) ≤
      4 * Real.exp (2 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ) := by
    have hnn : 0 ≤ L_sm' + Real.log (((1 : ℕ) : ℝ) + 2) := by
      have : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) := Real.log_nonneg (by norm_num)
      linarith only [hLsm'_nn, this]
    have h1 := pow_le_pow_left₀ hnn hLsum_le 2
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul] at h1
    rw [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num] at h1
    exact h1
  -- Compare `R_rem ≤ R_xy ≤ R`, hence `L_rem ≤ L1R`
  have hRrem_le_R : R_rem ≤ R := by
    have h1 : R_rem ≤ R_xy := multiConeRemRad_le_rad S_small 1 N e (x * y)
    have hxy_pos : 0 < x * y := Nat.mul_pos hx hy
    have hdvd : rad (x * y) ∣ rad (x * y * z) := by
      unfold rad
      refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, dvd_mul_of_dvd_left hp.2.1 z, (Nat.mul_pos hxy_pos hz).ne'⟩
    have hR_pos : 0 < rad (x * y * z) := by
      unfold rad; exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact le_trans h1 (Nat.le_of_dvd hR_pos hdvd)
  have hLrem_le_L1R : L_rem ≤ L1R :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : R_rem + 2 ≤ R + 2))
  have hL1R_nn : 0 ≤ L1R := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hlog_W' : Real.log (W' + 2) ≤ 1 + 2 * Real.log (W_mc + 2) + 700 * G_dist := by
    have h1 : W' + 2 ≤ 2 * ((W_mc + 2) ^ (2 : ℕ) * Real.exp (700 * G_dist)) := by
      have hexp700 : 1 ≤ Real.exp (700 * G_dist) := Real.one_le_exp (by positivity)
      have hsq : W_mc ^ (2 : ℕ) ≤ (W_mc + 2) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by linarith only [hW_ge2]) (by linarith) 2
      have hW2_ge4 : 4 ≤ (W_mc + 2) ^ (2 : ℕ) := by nlinarith only [hW_ge2]
      nlinarith only [hW'_le, hsq, hexp700, hW2_ge4]
    have hlog := Real.log_le_log (by linarith only [hW'_ge2]) h1
    rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog; linarith only [hlog, log_two_le_07_m127]
  have hlog_Lsm' : Real.log (L_sm' + L1R + 2) ≤ G_dist + 1 + Real.log (L_sm + L1R + 2) := by
    have h1 : L_sm' + L1R + 2 ≤ 2 * Real.exp G_dist * (L_sm + L1R + 2) := by
      have hsum_le : L_sm + L_rem + L1R + 2 ≤ 2 * (L_sm + L1R + 2) := by
        linarith only [hLrem_le_L1R, hLsm_ge1, hL1R_nn]
      nlinarith only [hLsm'_le, hsum_le, hexp_ge1, hL1R_nn]
    have hlog := Real.log_le_log (by linarith only [hLsm'_nn, hL1R_nn]) h1
    rw [Real.log_mul (by positivity) (by linarith only [hLsm_ge1, hL1R_nn]),
        Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith only [hlog, log_two_le_07_m127]
  set U' : ℝ := Real.log (W' + 2) + Real.log (L_sm' + L1R + 2) +
    Real.log ((T_z : ℝ) + 2) + Real.log ((N' : ℝ) + 2) + 2
  have hU_ge2 : 2 ≤ U_poly := by
    have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hW_ge2])
    have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_nn])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have a4 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    dsimp only [U_poly]; linarith only [a1, a2, a3, a4]
  have hU'_nn : 0 ≤ U' := by
    have a1 : 0 ≤ Real.log (W' + 2) := Real.log_nonneg (by linarith only [hW'_ge2])
    have a2 : 0 ≤ Real.log (L_sm' + L1R + 2) := Real.log_nonneg (by linarith only [hLsm'_nn, hL1R_nn])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have a4 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    dsimp only [U']; linarith only [a1, a2, a3, a4]
  have hU'_le : U' ≤ 705 * Real.exp G_dist * U_poly := by
    have hsum : U' ≤ 2 * U_poly + 701 * G_dist := by
      have a1 : 0 ≤ Real.log (W_mc + 2) := Real.log_nonneg (by linarith only [hW_ge2])
      have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_nn])
      have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      have a4 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
      dsimp only [U', U_poly]
      linarith only [hlog_W', hlog_Lsm', a1, a2, a3, a4]
    have hexp_ge : 1 + G_dist ≤ Real.exp G_dist := by linarith only [Real.add_one_le_exp G_dist]
    nlinarith only [hsum, hexp_ge, hU_ge2, hG_nn]
  have hcube_U' : U' ^ (3 : ℕ) ≤ (705 : ℝ) ^ (3 : ℕ) * Real.exp (3 * G_dist) * U_poly ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hU'_nn hU'_le 3
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul] at h1
    push_cast at h1; exact h1
  -- Assemble all factors!
  set K_fix : ℝ := C₁ * Real.exp (C_M * E_M)
  set P_fix : ℝ := ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ)
  have hKfix_nn : 0 ≤ K_fix := mul_nonneg hC₁_pos.le (Real.exp_pos _).le
  have hPfix_nn : 0 ≤ P_fix := by positivity
  have hbd_re : Real.log (c_max : ℝ) ≤
      K_fix * P_fix * W' * (L_sm' + Real.log (((1 : ℕ) : ℝ) + 2)) ^ (2 : ℕ) * U' ^ (3 : ℕ) := by
    have heq :
        C₁ * Real.exp (C_M * E_M) * W' * ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) *
            L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) *
            (L_sm' + Real.log (((1 : ℕ) : ℝ) + 2)) ^ (2 : ℕ) * U' ^ (3 : ℕ) =
          K_fix * P_fix * W' * (L_sm' + Real.log (((1 : ℕ) : ℝ) + 2)) ^ (2 : ℕ) * U' ^ (3 : ℕ) := by
      dsimp only [K_fix, P_fix]; ring
    linarith only [hbound, heq]
  have hm1 := mul_le_mul_of_nonneg_left hW'_le (mul_nonneg hKfix_nn hPfix_nn)
  have hm2 := mul_le_mul hm1 hsq_Lsum (sq_nonneg _)
    (mul_nonneg (mul_nonneg hKfix_nn hPfix_nn) (mul_nonneg (sq_nonneg W_mc) (Real.exp_pos _).le))
  have hm3 := mul_le_mul hm2 hcube_U' (pow_nonneg hU'_nn 3)
    (mul_nonneg (mul_nonneg (mul_nonneg hKfix_nn hPfix_nn)
      (mul_nonneg (sq_nonneg W_mc) (Real.exp_pos _).le))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (sq_nonneg _)))
  refine le_trans hbd_re (le_trans hm3 ?_)
  have hexp_comb : Real.exp (700 * G_dist) * Real.exp (2 * G_dist) * Real.exp (3 * G_dist) =
      Real.exp (705 * G_dist) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hC₀_eq]
  dsimp only [K_fix, P_fix]
  calc C₁ * Real.exp (C_M * E_M) * (((T_z : ℝ) + 1) * ((N' : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ)) *
          (W_mc ^ (2 : ℕ) * Real.exp (700 * G_dist)) *
          (4 * Real.exp (2 * G_dist) * (L_sm + L_rem) ^ (2 : ℕ)) *
          ((705 : ℝ) ^ (3 : ℕ) * Real.exp (3 * G_dist) * U_poly ^ (3 : ℕ))
      = C₁ * 4 * (705 : ℝ) ^ (3 : ℕ) * Real.exp (C_M * E_M) *
          (Real.exp (700 * G_dist) * Real.exp (2 * G_dist) * Real.exp (3 * G_dist)) *
          W_mc ^ (2 : ℕ) * ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) *
          (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by ring
    _ ≤ _ := by rw [hexp_comb]

set_option maxHeartbeats 600000 in
/-- **따름정리 127.3b (`unconditional_composite_sheared_bounded_distinct_vals_unbounded_third_term_abc`)**:
    `T = 1` 고유-부치 주입을 모듈 126 합성 전단 엔진에 직접 적용:
    `x * y`의 잔여 근기 `R_rem`에 대한 지수항이 **완전 0**이며 오직 `multiConeWeight (K + ν_rem) (max N 1) R_xy`
    (순수 다항로그 `(log(R_xy + 2))^{O(K + ν_rem)}`)로만 진입한다! -/
theorem unconditional_composite_sheared_bounded_distinct_vals_unbounded_third_term_abc :
    ∃ C₀ C_M : ℝ, 0 < C₀ ∧ 0 < C_M ∧
      ∀ {K N x y z T_z : ℕ} (e : Fin K → ℕ) (S_small : Finset ℕ),
        1 ≤ x → 1 ≤ y → 1 ≤ z →
        x.Coprime y → x.Coprime z → y.Coprime z →
        (x + y = z ∨ y + z = x) → 1 ≤ T_z →
        let N' : ℕ := max N 1
        let ν_rem : ℕ := (multiConeDistinctVals S_small 1 N e (x * y)).card
        let R : ℕ := rad (x * y * z)
        let R_xy : ℕ := rad (x * y)
        let R_rem : ℕ := multiConeRemRad S_small 1 N e (x * y)
        let M_sm : ℕ := coneSmallPart S_small (x * y)
        let M_z : ℕ := ∏ p ∈ largeValPrimes z T_z, p
        let c_max : ℕ := max x (max y z)
        let L1R : ℝ := Real.log ((R : ℝ) + 2)
        let L1R_xy : ℝ := Real.log ((R_xy : ℝ) + 2)
        let L_sm : ℝ := Real.log ((M_sm : ℝ) + 2)
        let L_rem : ℝ := Real.log ((R_rem : ℝ) + 2)
        let W_dist : ℝ := multiConeWeight (K + ν_rem) N' R_xy
        let E_M : ℝ := Real.log ((M_z : ℝ) + 2) *
          ((log3R ((M_z : ℝ) + 2)) ^ (3 : ℕ) / log2R ((M_z : ℝ) + 2))
        let U_poly : ℝ := Real.log (W_dist + 2) + Real.log (L_sm + L1R + 2) +
          Real.log ((T_z : ℝ) + 2) + Real.log ((N' : ℝ) + 2) + 2
        Real.log (c_max : ℝ) ≤
          C₀ * Real.exp (C_M * E_M) * W_dist *
            ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) * L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) *
            (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) := by
  obtain ⟨C₁, C_M, hC₁_pos, hCM_pos, h126⟩ :=
    unconditional_composite_sheared_multiCone_valEntropy_unbounded_third_term_abc
  refine ⟨32 * C₁, C_M, by positivity, hCM_pos, ?_⟩
  intro K N x y z T_z e S_small hx hy hz hxy hxz hyz hrel hTz
    N' ν_rem R R_xy R_rem M_sm M_z c_max L1R L1R_xy L_sm L_rem W_dist E_M U_poly
  set S_small_1 := multiConeSmallExpand S_small 1 N e (x * y) 1
  have hν_eq : (multiConeDistinctValsGt S_small 1 N e (x * y) 1).card = ν_rem := by
    dsimp only [ν_rem]; rw [multiConeDistinctValsGt_one_eq]
  have hbound := h126 (K := K + (multiConeDistinctValsGt S_small 1 N e (x * y) 1).card) (N := N')
    (x := x) (y := y) (z := z) (T_z := T_z)
    (multiConeAppendDistinctRays S_small 1 N e (x * y) 1) S_small_1 hx hy hz hxy hxz hyz hrel hTz
  dsimp only at hbound
  have hrem_empty : multiConeRemPrimes S_small_1 1 N' (multiConeAppendDistinctRays S_small 1 N e (x * y) 1) (x * y) = ∅ :=
    multiConeRemPrimes_empty_of_distinctVals_append le_rfl le_rfl
  have hEval0 : multiConeValEntropy S_small_1 1 N' (multiConeAppendDistinctRays S_small 1 N e (x * y) 1) (x * y) = 0 := by
    unfold multiConeValEntropy; rw [hrem_empty, Finset.sum_empty]
  have hRrem1 : multiConeRemRad S_small_1 1 N' (multiConeAppendDistinctRays S_small 1 N e (x * y) 1) (x * y) = 1 :=
    multiConeRemRad_eq_one_of_distinctVals_append le_rfl le_rfl
  rw [hEval0, hRrem1, hν_eq] at hbound
  simp only [zero_mul, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one] at hbound
  set L_sm' : ℝ := Real.log ((coneSmallPart S_small_1 (x * y) : ℝ) + 2)
  have hW_ge2 : 2 ≤ W_dist := multiConeWeight_ge_two (K + ν_rem) N' R_xy
  have hMsm_pos : 1 ≤ M_sm := coneSmallPart_pos S_small (x * y)
  have hLsm_ge_log3 : Real.log 3 ≤ L_sm :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ M_sm + 2))
  have hLsm_ge1 : 1 ≤ L_sm := le_trans log_three_ge_one_m127 hLsm_ge_log3
  have hLrem_nn : 0 ≤ L_rem := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hLsm'_nn : 0 ≤ L_sm' := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hLsm'_le : L_sm' ≤ L_sm + L_rem := by
    have h1 := log_coneSmallPart_multiConeSmallExpand_le (S_small := S_small) (D := 1) (N := N) (e := e) (x * y) 1
    push_cast at h1; linarith only [h1]
  have hLsum_le : L_sm' + Real.log (((1 : ℕ) : ℝ) + 2) ≤ 2 * (L_sm + L_rem) := by
    have hlog12 : Real.log (((1 : ℕ) : ℝ) + 2) = Real.log 3 := by norm_num
    rw [hlog12]; linarith only [hLsm'_le, hLsm_ge_log3, hLrem_nn]
  have hsq_Lsum : (L_sm' + Real.log (((1 : ℕ) : ℝ) + 2)) ^ (2 : ℕ) ≤ 4 * (L_sm + L_rem) ^ (2 : ℕ) := by
    have hnn : 0 ≤ L_sm' + Real.log (((1 : ℕ) : ℝ) + 2) := by
      have : 0 ≤ Real.log (((1 : ℕ) : ℝ) + 2) := Real.log_nonneg (by norm_num)
      linarith only [hLsm'_nn, this]
    have h1 := pow_le_pow_left₀ hnn hLsum_le 2
    rw [mul_pow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] at h1; exact h1
  have hRrem_le_R : R_rem ≤ R := by
    have h1 : R_rem ≤ R_xy := multiConeRemRad_le_rad S_small 1 N e (x * y)
    have hxy_pos : 0 < x * y := Nat.mul_pos hx hy
    have hdvd : rad (x * y) ∣ rad (x * y * z) := by
      unfold rad
      refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, dvd_mul_of_dvd_left hp.2.1 z, (Nat.mul_pos hxy_pos hz).ne'⟩
    have hR_pos : 0 < rad (x * y * z) := by
      unfold rad; exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact le_trans h1 (Nat.le_of_dvd hR_pos hdvd)
  have hLrem_le_L1R : L_rem ≤ L1R :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : R_rem + 2 ≤ R + 2))
  have hL1R_nn : 0 ≤ L1R := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hlog_Lsm' : Real.log (L_sm' + L1R + 2) ≤ 1 + Real.log (L_sm + L1R + 2) := by
    have h1 : L_sm' + L1R + 2 ≤ 2 * (L_sm + L1R + 2) := by
      linarith only [hLsm'_le, hLrem_le_L1R, hLsm_ge1, hL1R_nn]
    have hlog := Real.log_le_log (by linarith only [hLsm'_nn, hL1R_nn]) h1
    rw [Real.log_mul (by norm_num) (by linarith only [hLsm_ge1, hL1R_nn])] at hlog
    linarith only [hlog, log_two_le_07_m127]
  set U' : ℝ := Real.log (W_dist + 2) + Real.log (L_sm' + L1R + 2) +
    Real.log ((T_z : ℝ) + 2) + Real.log ((N' : ℝ) + 2) + 2
  have hU_ge2 : 2 ≤ U_poly := by
    have a1 : 0 ≤ Real.log (W_dist + 2) := Real.log_nonneg (by linarith only [hW_ge2])
    have a2 : 0 ≤ Real.log (L_sm + L1R + 2) := Real.log_nonneg (by linarith only [hLsm_ge1, hL1R_nn])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have a4 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    dsimp only [U_poly]; linarith only [a1, a2, a3, a4]
  have hU'_nn : 0 ≤ U' := by
    have a1 : 0 ≤ Real.log (W_dist + 2) := Real.log_nonneg (by linarith only [hW_ge2])
    have a2 : 0 ≤ Real.log (L_sm' + L1R + 2) := Real.log_nonneg (by linarith only [hLsm'_nn, hL1R_nn])
    have a3 : 0 ≤ Real.log ((T_z : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have a4 : 0 ≤ Real.log ((N' : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    dsimp only [U']; linarith only [a1, a2, a3, a4]
  have hU'_le : U' ≤ 2 * U_poly := by
    dsimp only [U', U_poly] at hU_ge2 ⊢
    linarith only [hlog_Lsm', hU_ge2]
  have hcube_U' : U' ^ (3 : ℕ) ≤ 8 * U_poly ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ hU'_nn hU'_le 3
    rw [mul_pow] at h1; norm_num at h1; exact h1
  set P_pre : ℝ := C₁ * Real.exp (C_M * E_M) * W_dist * ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) *
    L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ)
  have hPpre_nn : 0 ≤ P_pre :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      hC₁_pos.le (Real.exp_pos _).le) (by linarith only [hW_ge2])) (by positivity)) (by positivity))
      (sq_nonneg _)) (sq_nonneg _)
  have hm1 := mul_le_mul_of_nonneg_left hsq_Lsum hPpre_nn
  have hm2 := mul_le_mul hm1 hcube_U' (pow_nonneg hU'_nn 3) (mul_nonneg hPpre_nn (by positivity))
  refine le_trans hbound (le_trans hm2 ?_)
  dsimp only [P_pre]
  linarith only [show
    C₁ * Real.exp (C_M * E_M) * W_dist * ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) *
        L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (4 * (L_sm + L_rem) ^ (2 : ℕ)) * (8 * U_poly ^ (3 : ℕ)) =
      32 * C₁ * Real.exp (C_M * E_M) * W_dist * ((T_z : ℝ) + 1) * ((N' : ℝ) + 1) *
        L1R ^ (2 : ℕ) * L1R_xy ^ (2 : ℕ) * (L_sm + L_rem) ^ (2 : ℕ) * U_poly ^ (3 : ℕ) by ring]

/-- 보조정리 127.9: `C_{p, d}` 유리점 역구성에서 `c ∣ 2 * u.den` 및 `largeValPrimes c (p * T_Y) ⊆ {2} ∪ largeValPrimes Y T_Y`까지 포함. -/
private lemma cmTwist_point_exact_abc_with_largeValPrimes {p d T_Y : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    {u t : ℚ} (ht : 0 < t) (heq : u ^ 2 + 4 * (d : ℚ) * t ^ p = 1) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a.Coprime b ∧ a + b = c ∧
      u.den ≤ c ∧
      rad (a * b) ≤ rad (2 * d) * rad t.num.natAbs ∧
      rad c ≤ 2 * rad t.den ∧
      (∏ q ∈ largeValPrimes c (p * T_Y), q) ≤ 2 * ∏ q ∈ largeValPrimes t.den T_Y, q ∧
      coneSmallPart ((2 * d).primeFactors.filter (fun q => ¬ q ∣ t.num.natAbs)) (a * b) ≤ 4 * d ∧
      ∀ q : ℕ, q.Prime → ¬ q ∣ 2 * d → (a * b).factorization q = p * t.num.natAbs.factorization q := by
  obtain ⟨hA_lt_B, hX_pos, hdioph, hB2_dvd_Yp, hYp_dvd, _, _⟩ :=
    cmTwist_rational_point_divisibility_law hp hd ht heq
  set A : ℤ := u.num
  set B : ℕ := u.den
  set X : ℕ := t.num.natAbs
  set Y : ℕ := t.den
  have hB_pos : 0 < B := u.pos
  have hY_pos : 0 < Y := t.pos
  set s₁ : ℕ := B + A.natAbs
  set s₂ : ℕ := B - A.natAbs
  set g : ℕ := Nat.gcd s₁ s₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_dvd2 : g ∣ 2 := by
    have hsum : g ∣ 2 * B := by
      have h := dvd_add (Nat.gcd_dvd_left s₁ s₂) (Nat.gcd_dvd_right s₁ s₂)
      rwa [show s₁ + s₂ = 2 * B by omega] at h
    have hdiff : g ∣ 2 * A.natAbs := by
      have h := Nat.dvd_sub (Nat.gcd_dvd_left s₁ s₂) (Nat.gcd_dvd_right s₁ s₂)
      rwa [show s₁ - s₂ = 2 * A.natAbs by omega] at h
    have hgcd := Nat.dvd_gcd hdiff hsum
    rwa [Nat.gcd_mul_left, u.reduced.gcd_eq_one, mul_one] at hgcd
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
  let a : ℕ := s₁ / g
  let b : ℕ := s₂ / g
  let c : ℕ := a + b
  have ha_pos : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hg_pos
  have hb_pos : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg_pos
  have hcop_ab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hga : g * a = s₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgb : g * b = s₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hgc : g * c = 2 * B := by dsimp only [c]; linarith only [hga, hgb, show s₁ + s₂ = 2 * B by omega]
  have hB_le_c : B ≤ c := by nlinarith only [hgc, hg_le2]
  have hc_dvd_2B : c ∣ 2 * B := ⟨g, by linarith only [hgc]⟩
  have hdiff_eq : g ^ 2 * (a * b) = B ^ 2 - A.natAbs ^ 2 := by
    have h1 : s₁ * s₂ = B ^ 2 - A.natAbs ^ 2 := by
      have hle : A.natAbs ≤ B := hA_lt_B.le
      zify [hle, Nat.pow_le_pow_left hle 2]
      dsimp only [s₁, s₂]; push_cast [hle]; ring
    calc g ^ 2 * (a * b) = (g * a) * (g * b) := by ring
      _ = s₁ * s₂ := by rw [hga, hgb]
      _ = B ^ 2 - A.natAbs ^ 2 := h1
  obtain ⟨k, hk_eq⟩ := hB2_dvd_Yp
  have hk_pos : 1 ≤ k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk_eq
    exact (pow_pos hY_pos p).ne' hk_eq
  have hk_dvd_4d : k ∣ 4 * d := by
    rw [hk_eq] at hYp_dvd
    obtain ⟨m, hm⟩ := hYp_dvd
    refine ⟨m, Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos 2) (by linarith only [hm])⟩
  have hmaster : g ^ 2 * k * (a * b) = 4 * d * X ^ p := by
    have h1 : B ^ 2 * (4 * d * X ^ p) = B ^ 2 * (g ^ 2 * k * (a * b)) := by
      calc B ^ 2 * (4 * d * X ^ p) = 4 * d * X ^ p * B ^ 2 := by ring
        _ = (B ^ 2 - A.natAbs ^ 2) * Y ^ p := hdioph
        _ = (g ^ 2 * (a * b)) * (B ^ 2 * k) := by rw [hdiff_eq, hk_eq]
        _ = B ^ 2 * (g ^ 2 * k * (a * b)) := by ring
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hB_pos 2) h1).symm
  have hab_dvd : a * b ∣ 4 * d * X ^ p := ⟨g ^ 2 * k, by linarith only [hmaster]⟩
  have hrad_ab : rad (a * b) ≤ rad (2 * d) * rad X := by
    have hsub : (a * b).primeFactors ⊆ (2 * d).primeFactors ∪ X.primeFactors := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ 4 * d * X ^ p := dvd_trans (Nat.dvd_of_mem_primeFactors hq) hab_dvd
      rcases hq_pr.dvd_mul.mp hq_dvd with h4d | hXp
      · refine Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hq_pr, ?_, by omega⟩)
        rcases hq_pr.dvd_mul.mp h4d with h4 | hd'
        · exact dvd_mul_of_dvd_left (hq_pr.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from h4)) d
        · exact dvd_mul_of_dvd_right hd' 2
      · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_pr.dvd_of_dvd_pow hXp, by omega⟩)
    have h1 : rad (a * b) ≤ ∏ q ∈ (2 * d).primeFactors ∪ X.primeFactors, q := by
      unfold rad
      exact Nat.le_of_dvd
        (Finset.prod_pos fun q hq => by rcases Finset.mem_union.mp hq with h | h <;> exact (Nat.prime_of_mem_primeFactors h).pos)
        (Finset.prod_dvd_prod_of_subset _ _ id hsub)
    have h2 : (∏ q ∈ (2 * d).primeFactors ∪ X.primeFactors, q) ≤ rad (2 * d) * rad X := by
      unfold rad
      have hmul := Finset.prod_union_inter (s₁ := (2 * d).primeFactors) (s₂ := X.primeFactors) (f := fun x => x)
      have hinter_pos : 0 < ∏ q ∈ (2 * d).primeFactors ∩ X.primeFactors, q :=
        Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1).pos
      calc ∏ q ∈ (2 * d).primeFactors ∪ X.primeFactors, q
          ≤ (∏ q ∈ (2 * d).primeFactors ∪ X.primeFactors, q) * ∏ q ∈ (2 * d).primeFactors ∩ X.primeFactors, q :=
            Nat.le_mul_of_pos_right _ hinter_pos
        _ = (∏ q ∈ (2 * d).primeFactors, q) * ∏ q ∈ X.primeFactors, q := hmul
    exact le_trans h1 h2
  have hrad_c : rad c ≤ 2 * rad Y := by
    have hsub : c.primeFactors ⊆ {2} ∪ Y.primeFactors := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      rcases hq_pr.dvd_mul.mp (dvd_trans (Nat.dvd_of_mem_primeFactors hq) hc_dvd_2B) with h2 | hB
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp h2))
      · have hqY : q ∣ Y := hq_pr.dvd_of_dvd_pow (dvd_trans (dvd_pow hB (by norm_num : 2 ≠ 0)) ⟨k, hk_eq⟩)
        exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq_pr, hqY, hY_pos.ne'⟩)
    have h1 : rad c ≤ ∏ q ∈ ({2} ∪ Y.primeFactors : Finset ℕ), q := by
      unfold rad
      exact Nat.le_of_dvd
        (Finset.prod_pos fun q hq => by
          rcases Finset.mem_union.mp hq with h | h
          · rw [Finset.mem_singleton.mp h]; norm_num
          · exact (Nat.prime_of_mem_primeFactors h).pos)
        (Finset.prod_dvd_prod_of_subset _ _ id hsub)
    have h2 : (∏ q ∈ ({2} ∪ Y.primeFactors : Finset ℕ), q) ≤ 2 * rad Y := by
      unfold rad
      have hmul := Finset.prod_union_inter (s₁ := ({2} : Finset ℕ)) (s₂ := Y.primeFactors) (f := fun x => x)
      rw [Finset.prod_singleton] at hmul
      have hinter_pos : 0 < ∏ q ∈ ({2} : Finset ℕ) ∩ Y.primeFactors, q :=
        Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).2).pos
      calc ∏ q ∈ ({2} ∪ Y.primeFactors : Finset ℕ), q
          ≤ (∏ q ∈ ({2} ∪ Y.primeFactors : Finset ℕ), q) * ∏ q ∈ ({2} : Finset ℕ) ∩ Y.primeFactors, q :=
            Nat.le_mul_of_pos_right _ hinter_pos
        _ = 2 * ∏ q ∈ Y.primeFactors, q := hmul
    exact le_trans h1 h2
  have hM_le : (∏ q ∈ largeValPrimes c (p * T_Y), q) ≤ 2 * ∏ q ∈ largeValPrimes Y T_Y, q := by
    have hsub : largeValPrimes c (p * T_Y) ⊆ {2} ∪ largeValPrimes Y T_Y := by
      intro q hq
      obtain ⟨hq_pf, hq_gt⟩ := Finset.mem_filter.mp hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
      by_cases hq2 : q = 2
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hq2)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
        · have hq_dvd_B : q ∣ B := by
            rcases hq_pr.dvd_mul.mp (dvd_trans (Nat.dvd_of_mem_primeFactors hq_pf) hc_dvd_2B) with h2 | hB
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp h2) hq2
            · exact hB
          have hqY : q ∣ Y := hq_pr.dvd_of_dvd_pow (dvd_trans (dvd_pow hq_dvd_B (by norm_num : 2 ≠ 0)) ⟨k, hk_eq⟩)
          exact Nat.mem_primeFactors.mpr ⟨hq_pr, hqY, hY_pos.ne'⟩
        · have hvc_le_2B : c.factorization q ≤ (2 * B).factorization q :=
            (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hc_dvd_2B q
          rw [Nat.factorization_mul (by norm_num) hB_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp h)),
              zero_add] at hvc_le_2B
          have hvB2_le_Yp : (B ^ 2).factorization q ≤ (Y ^ p).factorization q :=
            (Nat.factorization_le_iff_dvd (pow_pos hB_pos 2).ne' (pow_pos hY_pos p).ne').mpr ⟨k, hk_eq⟩ q
          rw [Nat.factorization_pow, Nat.factorization_pow] at hvB2_le_Yp
          simp only [Finsupp.smul_apply, smul_eq_mul] at hvB2_le_Yp
          have h2p : p * T_Y < B.factorization q := lt_of_lt_of_le hq_gt hvc_le_2B
          have hlt : 2 * (p * T_Y) < p * Y.factorization q := by omega
          have hmul_lt : p * (2 * T_Y) < p * Y.factorization q := by linarith only [hlt]
          have hlt2 : 2 * T_Y < Y.factorization q := Nat.lt_of_mul_lt_mul_left hmul_lt
          omega
    have h1 : (∏ q ∈ largeValPrimes c (p * T_Y), q) ≤ ∏ q ∈ ({2} ∪ largeValPrimes Y T_Y : Finset ℕ), q :=
      Nat.le_of_dvd
        (Finset.prod_pos fun q hq => by
          rcases Finset.mem_union.mp hq with h | h
          · rw [Finset.mem_singleton.mp h]; norm_num
          · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos)
        (Finset.prod_dvd_prod_of_subset _ _ id hsub)
    have h2 : (∏ q ∈ ({2} ∪ largeValPrimes Y T_Y : Finset ℕ), q) ≤ 2 * ∏ q ∈ largeValPrimes Y T_Y, q := by
      have hmul := Finset.prod_union_inter (s₁ := ({2} : Finset ℕ)) (s₂ := largeValPrimes Y T_Y) (f := fun x => x)
      rw [Finset.prod_singleton] at hmul
      have hinter_pos : 0 < ∏ q ∈ ({2} : Finset ℕ) ∩ largeValPrimes Y T_Y, q :=
        Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).1).pos
      calc ∏ q ∈ ({2} ∪ largeValPrimes Y T_Y : Finset ℕ), q
          ≤ (∏ q ∈ ({2} ∪ largeValPrimes Y T_Y : Finset ℕ), q) * ∏ q ∈ ({2} : Finset ℕ) ∩ largeValPrimes Y T_Y, q :=
            Nat.le_mul_of_pos_right _ hinter_pos
        _ = 2 * ∏ q ∈ largeValPrimes Y T_Y, q := hmul
    exact le_trans h1 h2
  have hsm_le : coneSmallPart ((2 * d).primeFactors.filter (fun q => ¬ q ∣ X)) (a * b) ≤ 4 * d := by
    set S_sm := (2 * d).primeFactors.filter (fun q => ¬ q ∣ X)
    have hdvd_4d : coneSmallPart S_sm (a * b) ∣ 4 * d := by
      unfold coneSmallPart
      have hcop_X : (∏ q ∈ (a * b).primeFactors.filter (· ∈ S_sm), q ^ (a * b).factorization q).Coprime (X ^ p) := by
        refine Nat.Coprime.pow_right p (Nat.Coprime.prod_left fun q hq => ?_)
        have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hq_not_X : ¬ q ∣ X := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).2
        exact (hq_pr.coprime_iff_not_dvd.mpr hq_not_X).pow_left _
      exact hcop_X.dvd_of_dvd_mul_right (dvd_trans (coneSmallPart_dvd (Nat.mul_pos ha_pos hb_pos)) hab_dvd)
    exact Nat.le_of_dvd (by omega) hdvd_4d
  have hval_out : ∀ q : ℕ, q.Prime → ¬ q ∣ 2 * d → (a * b).factorization q = p * X.factorization q := by
    intro q hq_pr hq_not_2d
    have hq_not_4d : ¬ q ∣ 4 * d := fun h => by
      rcases hq_pr.dvd_mul.mp h with h4 | hd'
      · exact hq_not_2d (dvd_mul_of_dvd_left (hq_pr.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from h4)) d)
      · exact hq_not_2d (dvd_mul_of_dvd_right hd' 2)
    have hq_not_g : ¬ q ∣ g := fun h => hq_not_2d (dvd_mul_of_dvd_left (dvd_trans h hg_dvd2) d)
    have hq_not_k : ¬ q ∣ k := fun h => hq_not_4d (dvd_trans h hk_dvd_4d)
    have hfact := congrArg (fun n => n.factorization q) hmaster
    rw [Nat.factorization_mul (by positivity : g ^ 2 * k ≠ 0) (by positivity : a * b ≠ 0),
        Nat.factorization_mul (by positivity : g ^ 2 ≠ 0) (by omega : k ≠ 0),
        Nat.factorization_mul (by omega : 4 * d ≠ 0) (by positivity : X ^ p ≠ 0),
        Nat.factorization_pow, Nat.factorization_pow] at hfact
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hfact
    rw [Nat.factorization_eq_zero_of_not_dvd hq_not_g,
        Nat.factorization_eq_zero_of_not_dvd hq_not_k,
        Nat.factorization_eq_zero_of_not_dvd hq_not_4d] at hfact
    omega
  exact ⟨a, b, c, ha_pos, hb_pos, hcop_ab, rfl, hB_le_c, hrad_ab, hrad_c, hM_le, hsm_le, hval_out⟩

set_option maxHeartbeats 800000 in
/-- **주정리 127.4 (`unconditional_uniform_genus_cmTwist_distinct_val_composite_height`)**:
    **균일 종수 CM 꼬임 초타원 곡선 $C_{p, d} : u^2 + 4 d t^p = 1$ 위의 고유-부치 합성-전단 유효 높이 돌파!**
    임의의 $p \ge 5$ (실제로는 임의의 $p \ge 1$), 임의의 $d \ge 1$, 임의의 $T_Y \ge 1$,
    임의의 유리점 $(u, t) \in C_{p, d}(\mathbb{Q})$ ($t = X / Y > 0$)에 대해:
    - 분자 $X = t.\mathrm{num}.\mathrm{natAbs}$의 근기 $R_X = \mathrm{rad}(X)$는
      **단일 광선 $e_0 = p$ + 고유-부치 주입**에 의해 **순수 다항로그**
      `W_X = multiConeWeight (1 + ν_2(X) + ω(gcd(2d, X))) 1 (rad(2d) * R_X)`로 붕괴!
      (특히 $X$가 무제곱이면 $\nu_2(X) = 0$이므로 $\omega(X) \to \infty$여도 `W_X`는 $(\log R_X)^{O(1 + \omega(\gcd(2d, X)))}$!)
    - 분모 $Y = t.\mathrm{den}$은 소인수 개수 $\omega(Y)$·부치 엔트로피 $E_{\mathrm{val}}(Y)$에 완전 무관하며
      오직 `M_Y = ∏_{q ∈ largeValPrimes Y T_Y} q`에 대해서만 부다항식 $M_Y^{O((\log_3 M_Y)^3 / \log_2 M_Y)}$로 진입! -/
theorem unconditional_uniform_genus_cmTwist_distinct_val_composite_height :
    ∃ C₀ C_M : ℝ, 0 < C₀ ∧ 0 < C_M ∧
      ∀ {p d T_Y : ℕ} {u t : ℚ},
        5 ≤ p → 1 ≤ d → 1 ≤ T_Y → 0 < t → u ^ 2 + 4 * (d : ℚ) * t ^ p = 1 →
        let X : ℕ := t.num.natAbs
        let Y : ℕ := t.den
        let R_X : ℕ := rad X
        let R_Y : ℕ := rad Y
        let R_dX : ℕ := rad (2 * d) * R_X
        let R_all : ℕ := 2 * rad (2 * d) * R_X * R_Y
        let ν_X : ℕ := ((X.primeFactors.image (fun q => X.factorization q)).filter (2 ≤ ·)).card
        let ω_gcd : ℕ := ((2 * d).primeFactors.filter (fun q => q ∣ X)).card
        let M_Y : ℕ := ∏ q ∈ largeValPrimes Y T_Y, q
        let W_X : ℝ := multiConeWeight (1 + ν_X + ω_gcd) 1 R_dX
        let E_MY : ℝ := Real.log (2 * (M_Y : ℝ) + 2) *
          ((log3R (2 * (M_Y : ℝ) + 2)) ^ (3 : ℕ) / log2R (2 * (M_Y : ℝ) + 2))
        let L_all : ℝ := Real.log ((R_all : ℝ) + 2)
        let L_dX : ℝ := Real.log ((R_dX : ℝ) + 2)
        let L_d : ℝ := Real.log (4 * (d : ℝ) + 2)
        let U_cm : ℝ := Real.log (W_X + 2) + Real.log (L_d + L_all + 2) +
          Real.log ((p * T_Y : ℝ) + 2) + Real.log (3 : ℝ) + 2
        Real.log (u.den : ℝ) ≤
          C₀ * Real.exp (C_M * E_MY) * W_X *
            ((p * T_Y : ℝ) + 1) * L_all ^ (2 : ℕ) * L_dX ^ (2 : ℕ) *
            (L_d + L_dX) ^ (2 : ℕ) * U_cm ^ (3 : ℕ) := by
  obtain ⟨C₁, C_M, hC₁_pos, hCM_pos, h127b⟩ :=
    unconditional_composite_sheared_bounded_distinct_vals_unbounded_third_term_abc
  refine ⟨2 * C₁, C_M, by positivity, hCM_pos, ?_⟩
  intro p d T_Y u t hp hd hTY ht heq X Y R_X R_Y R_dX R_all ν_X ω_gcd M_Y W_X E_MY L_all L_dX L_d U_cm
  obtain ⟨a, b, c, ha, hb, hcop_ab, habc, hB_le_c, hrad_ab, hrad_c, hM_le, hsm_le, hval_out⟩ :=
    cmTwist_point_exact_abc_with_largeValPrimes (T_Y := T_Y) (by omega : 1 ≤ p) hd ht heq
  have hc_pos : 1 ≤ c := by omega
  have hcop_ac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop_ab
  have hcop_bc : b.Coprime c := by rw [← habc, add_comm]; exact Nat.coprime_self_add_right.mpr hcop_ab.symm
  have hpTY_pos : 1 ≤ p * T_Y := Nat.mul_pos (by omega) hTY
  set S_sm : Finset ℕ := (2 * d).primeFactors.filter (fun q => ¬ q ∣ X)
  let e_p : Fin 1 → ℕ := fun _ => p
  have hbound := h127b (K := 1) (N := 1) (x := a) (y := b) (z := c) (T_z := p * T_Y)
    e_p S_sm ha hb hc_pos hcop_ab hcop_ac hcop_bc (Or.inl habc) hpTY_pos
  dsimp only at hbound
  -- Step 1: Bound `ν_rem ≤ ν_X + ω_gcd`!
  set ν_rem : ℕ := (multiConeDistinctVals S_sm 1 1 e_p (a * b)).card
  have hν_le : ν_rem ≤ ν_X + ω_gcd := by
    have hsub : multiConeDistinctVals S_sm 1 1 e_p (a * b) ⊆
        (((X.primeFactors.image (fun r => X.factorization r)).filter (2 ≤ ·)).image (p * ·)) ∪
        (((2 * d).primeFactors.filter (fun r => r ∣ X)).image (fun r => (a * b).factorization r)) := by
      intro v hv
      obtain ⟨hv_img, hv2⟩ := Finset.mem_filter.mp hv
      obtain ⟨q, hq_rem, hqv⟩ := Finset.mem_image.mp hv_img
      obtain ⟨hq_pf, hq_not_S, hq_not_cone⟩ := Finset.mem_filter.mp hq_rem
      have hq_pr := Nat.prime_of_mem_primeFactors hq_pf
      by_cases hq2d : q ∣ 2 * d
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, ?_, hqv⟩)
        have hq_in2d : q ∈ (2 * d).primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq2d, by omega⟩
        have hq_dvdX : q ∣ X := by
          by_contra hnotX
          exact hq_not_S (Finset.mem_filter.mpr ⟨hq_in2d, hnotX⟩)
        exact Finset.mem_filter.mpr ⟨hq_in2d, hq_dvdX⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨X.factorization q, ?_, ?_⟩)
        · have hv_eq : (a * b).factorization q = p * X.factorization q := hval_out q hq_pr hq2d
          have hvX_ne0 : X.factorization q ≠ 0 := by intro h0; rw [h0, mul_zero] at hv_eq; omega
          have hvX_ne1 : X.factorization q ≠ 1 := by
            intro h1
            apply hq_not_cone
            refine ⟨⟨0, by omega⟩, by dsimp only [e_p]; omega, 1, le_rfl, le_rfl, ?_⟩
            dsimp only [e_p]; rw [hv_eq, h1]; ring
          have hq_inX : q ∈ X.primeFactors := by
            rw [← Nat.support_factorization X]; exact Finsupp.mem_support_iff.mpr hvX_ne0
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, hq_inX, rfl⟩, by omega⟩
        · rw [← hqv, hval_out q hq_pr hq2d]
    calc ν_rem ≤ ((((X.primeFactors.image (fun r => X.factorization r)).filter (2 ≤ ·)).image (p * ·)) ∪
          (((2 * d).primeFactors.filter (fun r => r ∣ X)).image (fun r => (a * b).factorization r))).card :=
          Finset.card_le_card hsub
      _ ≤ (((X.primeFactors.image (fun r => X.factorization r)).filter (2 ≤ ·)).image (p * ·)).card +
          (((2 * d).primeFactors.filter (fun r => r ∣ X)).image (fun r => (a * b).factorization r)).card :=
          Finset.card_union_le _ _
      _ ≤ ν_X + ω_gcd := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  -- Step 2: Compare all quantities monotonically!
  have hlogB_le : Real.log (u.den : ℝ) ≤ Real.log ((max a (max b c) : ℕ) : ℝ) := by
    have h1 : u.den ≤ max a (max b c) := le_trans hB_le_c (le_trans (le_max_right b c) (le_max_right a _))
    exact Real.log_le_log (by exact_mod_cast u.pos) (by exact_mod_cast h1)
  have hrad_abc : rad (a * b * c) ≤ R_all := by
    have hcop_abc : (a * b).Coprime c := Nat.Coprime.mul_left hcop_ac hcop_bc
    have hrad_mul : rad (a * b * c) = rad (a * b) * rad c := by
      unfold rad
      rw [Nat.Coprime.primeFactors_mul hcop_abc, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop_abc)]
    rw [hrad_mul]
    calc rad (a * b) * rad c ≤ (rad (2 * d) * R_X) * (2 * R_Y) := Nat.mul_le_mul hrad_ab hrad_c
      _ = R_all := by dsimp only [R_all]; ring
  have hW_le : multiConeWeight (1 + ν_rem) 1 (rad (a * b)) ≤ W_X :=
    multiConeWeight_mono_K_R (by omega : 1 + ν_rem ≤ 1 + ν_X + ω_gcd) hrad_ab
  have hEM_le :
      Real.log (((∏ q ∈ largeValPrimes c (p * T_Y), q : ℕ) : ℝ) + 2) *
        ((log3R (((∏ q ∈ largeValPrimes c (p * T_Y), q : ℕ) : ℝ) + 2)) ^ (3 : ℕ) /
          log2R (((∏ q ∈ largeValPrimes c (p * T_Y), q : ℕ) : ℝ) + 2)) ≤ E_MY := by
    have hpos_M : 1 ≤ ∏ q ∈ largeValPrimes c (p * T_Y), q :=
      Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun q hq =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos).ne'
    have hx3 : (3 : ℝ) ≤ ((∏ q ∈ largeValPrimes c (p * T_Y), q : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : 3 ≤ (∏ q ∈ largeValPrimes c (p * T_Y), q) + 2)
    have hxy : ((∏ q ∈ largeValPrimes c (p * T_Y), q : ℕ) : ℝ) + 2 ≤ 2 * (M_Y : ℝ) + 2 := by
      have hc : ((∏ q ∈ largeValPrimes c (p * T_Y), q : ℕ) : ℝ) ≤ 2 * (M_Y : ℝ) := by
        exact_mod_cast hM_le
      linarith only [hc]
    exact subpoly_exp_mono_m127 hx3 hxy
  have hL1R_le : Real.log ((rad (a * b * c) : ℝ) + 2) ≤ L_all :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : rad (a * b * c) + 2 ≤ R_all + 2))
  have hL1Rxy_le : Real.log ((rad (a * b) : ℝ) + 2) ≤ L_dX :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hrad_ab 2)
  have hLsm_le : Real.log ((coneSmallPart S_sm (a * b) : ℝ) + 2) ≤ L_d :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : coneSmallPart S_sm (a * b) + 2 ≤ 4 * d + 2))
  have hLrem_le : Real.log ((multiConeRemRad S_sm 1 1 e_p (a * b) : ℝ) + 2) ≤ L_dX := by
    have h1 : multiConeRemRad S_sm 1 1 e_p (a * b) ≤ R_dX :=
      le_trans (multiConeRemRad_le_rad S_sm 1 1 e_p (a * b)) hrad_ab
    exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : multiConeRemRad S_sm 1 1 e_p (a * b) + 2 ≤ R_dX + 2))
  have hWrem_ge2 : 2 ≤ multiConeWeight (1 + ν_rem) 1 (rad (a * b)) := multiConeWeight_ge_two _ _ _
  have hWX_ge2 : 2 ≤ W_X := multiConeWeight_ge_two _ _ _
  have hU_le :
      Real.log (multiConeWeight (1 + ν_rem) 1 (rad (a * b)) + 2) +
        Real.log (Real.log ((coneSmallPart S_sm (a * b) : ℝ) + 2) +
          Real.log ((rad (a * b * c) : ℝ) + 2) + 2) +
        Real.log (((p * T_Y : ℕ) : ℝ) + 2) + Real.log (((max 1 1 : ℕ) : ℝ) + 2) + 2 ≤ U_cm := by
    have h1 : Real.log (multiConeWeight (1 + ν_rem) 1 (rad (a * b)) + 2) ≤ Real.log (W_X + 2) :=
      Real.log_le_log (by linarith only [hWrem_ge2]) (by linarith only [hW_le])
    have hsm_nn : 0 ≤ Real.log ((coneSmallPart S_sm (a * b) : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have hr_nn : 0 ≤ Real.log ((rad (a * b * c) : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have h2 : Real.log (Real.log ((coneSmallPart S_sm (a * b) : ℝ) + 2) +
          Real.log ((rad (a * b * c) : ℝ) + 2) + 2) ≤ Real.log (L_d + L_all + 2) :=
      Real.log_le_log (by linarith only [hsm_nn, hr_nn]) (by linarith only [hLsm_le, hL1R_le])
    have h3 : ((p * T_Y : ℕ) : ℝ) = (p * T_Y : ℝ) := by push_cast; rfl
    have h4 : (((max 1 1 : ℕ) : ℝ) + 2) = (3 : ℝ) := by norm_num
    rw [h3, h4]
    dsimp only [U_cm]
    linarith only [h1, h2]
  -- Nonnegativity of all LHS factors in `hbound`
  have hexp_le : Real.exp (C_M * (Real.log (((∏ q ∈ largeValPrimes c (p * T_Y), q : ℕ) : ℝ) + 2) *
      ((log3R (((∏ q ∈ largeValPrimes c (p * T_Y), q : ℕ) : ℝ) + 2)) ^ (3 : ℕ) /
        log2R (((∏ q ∈ largeValPrimes c (p * T_Y), q : ℕ) : ℝ) + 2)))) ≤ Real.exp (C_M * E_MY) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hEM_le hCM_pos.le)
  have hL1R_nn : 0 ≤ Real.log ((rad (a * b * c) : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hL1Rxy_nn : 0 ≤ Real.log ((rad (a * b) : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hLsm_nn : 0 ≤ Real.log ((coneSmallPart S_sm (a * b) : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hLrem_nn : 0 ≤ Real.log ((multiConeRemRad S_sm 1 1 e_p (a * b) : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
  have hU'_nn : 0 ≤ Real.log (multiConeWeight (1 + ν_rem) 1 (rad (a * b)) + 2) +
      Real.log (Real.log ((coneSmallPart S_sm (a * b) : ℝ) + 2) +
        Real.log ((rad (a * b * c) : ℝ) + 2) + 2) +
      Real.log (((p * T_Y : ℕ) : ℝ) + 2) + Real.log (((max 1 1 : ℕ) : ℝ) + 2) + 2 := by
    have a1 : 0 ≤ Real.log (multiConeWeight (1 + ν_rem) 1 (rad (a * b)) + 2) := Real.log_nonneg (by linarith only [hWrem_ge2])
    have a2 : 0 ≤ Real.log (Real.log ((coneSmallPart S_sm (a * b) : ℝ) + 2) +
        Real.log ((rad (a * b * c) : ℝ) + 2) + 2) := Real.log_nonneg (by linarith only [hLsm_nn, hL1R_nn])
    have a3 : 0 ≤ Real.log (((p * T_Y : ℕ) : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    have a4 : 0 ≤ Real.log (((max 1 1 : ℕ) : ℝ) + 2) := log_add_two_nonneg_m127 (Nat.cast_nonneg _)
    linarith only [a1, a2, a3, a4]
  have hmax11 : (((max 1 1 : ℕ) : ℝ) + 1) = 2 := by norm_num
  have hpTY_cast : (((p * T_Y : ℕ) : ℝ) + 1) = ((p * T_Y : ℝ) + 1) := by push_cast; rfl
  refine le_trans hlogB_le (le_trans hbound ?_)
  rw [show max 1 1 = 1 from rfl]
  rw [Nat.cast_one]
  have hm1 := mul_le_mul_of_nonneg_left hexp_le hC₁_pos.le
  have hm2 := mul_le_mul hm1 hW_le (by linarith only [hWrem_ge2]) (mul_nonneg hC₁_pos.le (Real.exp_pos _).le)
  have hm3 := mul_le_mul_of_nonneg_right hm2 (by positivity : 0 ≤ ((p * T_Y : ℕ) : ℝ) + 1)
  have hm4 := mul_le_mul_of_nonneg_right hm3 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) + 1)
  have hsq1 : (Real.log ((rad (a * b * c) : ℝ) + 2)) ^ (2 : ℕ) ≤ L_all ^ (2 : ℕ) :=
    pow_le_pow_left₀ hL1R_nn hL1R_le 2
  have hsq2 : (Real.log ((rad (a * b) : ℝ) + 2)) ^ (2 : ℕ) ≤ L_dX ^ (2 : ℕ) :=
    pow_le_pow_left₀ hL1Rxy_nn hL1Rxy_le 2
  have hsq3 : (Real.log ((coneSmallPart S_sm (a * b) : ℝ) + 2) +
        Real.log ((multiConeRemRad S_sm 1 1 e_p (a * b) : ℝ) + 2)) ^ (2 : ℕ) ≤ (L_d + L_dX) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by linarith only [hLsm_nn, hLrem_nn]) (by linarith only [hLsm_le, hLrem_le]) 2
  have hcb : (Real.log (multiConeWeight (1 + ν_rem) 1 (rad (a * b)) + 2) +
        Real.log (Real.log ((coneSmallPart S_sm (a * b) : ℝ) + 2) +
          Real.log ((rad (a * b * c) : ℝ) + 2) + 2) +
        Real.log (((p * T_Y : ℕ) : ℝ) + 2) + Real.log (((1 : ℕ) : ℝ) + 2) + 2) ^ (3 : ℕ) ≤ U_cm ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by simpa using hU'_nn) (by simpa using hU_le) 3
  have hpre_nn : 0 ≤ C₁ * Real.exp (C_M * E_MY) * W_X * (((p * T_Y : ℕ) : ℝ) + 1) * ((1 : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₁_pos.le (Real.exp_pos _).le)
      (by linarith only [hWX_ge2])) (by positivity)) (by norm_num)
  have hm5 := mul_le_mul hm4 hsq1 (sq_nonneg _) hpre_nn
  have hm6 := mul_le_mul hm5 hsq2 (sq_nonneg _) (mul_nonneg hpre_nn (sq_nonneg _))
  have hm7 := mul_le_mul hm6 hsq3 (sq_nonneg _) (mul_nonneg (mul_nonneg hpre_nn (sq_nonneg _)) (sq_nonneg _))
  have hm8 := mul_le_mul hm7 hcb (pow_nonneg (by simpa using hU'_nn) 3)
    (mul_nonneg (mul_nonneg (mul_nonneg hpre_nn (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
  refine le_trans hm8 ?_
  rw [hpTY_cast]
  linarith only [show
    C₁ * Real.exp (C_M * E_MY) * W_X * ((p * T_Y : ℝ) + 1) * ((1 : ℝ) + 1) *
        L_all ^ (2 : ℕ) * L_dX ^ (2 : ℕ) * (L_d + L_dX) ^ (2 : ℕ) * U_cm ^ (3 : ℕ) =
      2 * C₁ * Real.exp (C_M * E_MY) * W_X * ((p * T_Y : ℝ) + 1) *
        L_all ^ (2 : ℕ) * L_dX ^ (2 : ℕ) * (L_d + L_dX) ^ (2 : ℕ) * U_cm ^ (3 : ℕ) by ring]

end CompositeShearedDistinctValAndCMTwist

end AbcResearch
